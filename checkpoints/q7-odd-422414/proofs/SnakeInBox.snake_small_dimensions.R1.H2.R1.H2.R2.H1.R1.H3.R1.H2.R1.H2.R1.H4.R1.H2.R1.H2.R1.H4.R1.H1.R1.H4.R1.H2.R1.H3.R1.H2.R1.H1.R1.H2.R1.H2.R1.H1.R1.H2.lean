import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2546919 : Store4 := (node (node (node (node (node (lf 155659) (lf 133603213631667) (lf 120960977617098) (lf 3309941)) (node (lf 14228553877) (lf 102816351084699) (lf 1080992019110232232) (lf 131953878499386)) (node (lf 6509830175) (lf 1663051) (lf 16711884985) (lf 6509830175)) (node (lf 102816082665643) (lf 133605361377491) (lf 3424567) (lf 102816082665643))) (node (node (lf 2885804043) (lf 12685090997) (lf 123709890928797) (lf 102264245534736)) (node (lf 10330573028833030750216) (lf 103916399599773) (lf 130307900154029) (lf 126457662455886)) (node (lf 123705863954589) (lf 14832738507) (lf 136355549806784) (lf 123705863954589)) (node (lf 11611234445) (lf 16443449557) (lf 3342661) (lf 11611234445))) (node (node (lf 10671497359) (lf 101167352135846) (lf 15101272225) (lf 100066161770526)) (node (lf 119859250954395) (lf 1679561) (lf 7852679251) (lf 126458870415456)) (node (lf 30239724216359) (lf 114363102445710) (lf 3375385) (lf 30239724216359)) (node (lf 792729753094504590) (lf 118761685827734) (lf 3490135) (lf 792729753094504590))) (node (node (lf 7674638247921714299016) (lf 106115288719541) (lf 127558852821158) (lf 113261912113206)) (node (lf 10551681742394114621454) (lf 14430101703) (lf 1675403390463148084) (lf 2031736)) (node (lf 3288670247) (lf 132506252353743) (lf 3309861) (lf 3288670247)) (node (lf 132503030849709) (lf 136904298930391) (lf 3457383) (lf 132503030849709)))) (node (node (node (lf 1368201) (lf 1482805) (lf 1810525) (lf 3449251)) (node (lf 3691241495) (lf 102816283967642) (lf 130307900334251) (lf 113262583201856)) (node (lf 2214830097) (lf 129206509478091) (lf 942171) (lf 2214830097)) (node (lf 102266259734699) (lf 133055538446547) (lf 3277117) (lf 102266259734699))) (node (node (lf 95118293082253) (lf 16443220149) (lf 1008927827197264028) (lf 126453501706256)) (node (lf 32437673631771) (lf 1441187618913452080) (lf 131957301805228) (lf 1687630)) (node (lf 123705863938193) (lf 15906513101) (lf 3285391) (lf 123705863938193)) (node (lf 15906250925) (lf 1761367) (lf 3342667) (lf 15906250925))) (node (node (lf 113810124972175) (lf 100617260679318) (lf 194621209395299) (lf 117658348077086)) (node (lf 51129237069837) (lf 1630279) (lf 7718199347) (lf 128658296356966)) (node (lf 1324114368627277863) (lf 53331750412361) (lf 3244315) (lf 1324114368627277863)) (node (lf 96218677297294) (lf 53332287348809) (lf 3244381) (lf 96218677297294))) (node (node (lf 1543675923) (lf 136901614297257) (lf 1908841) (lf 126456051843126)) (node (lf 1288046537603203086) (lf 5436416071) (lf 136355885252788) (lf 1288046537603203086)) (node (lf 7046832169) (lf 132505178579089) (lf 3309863) (lf 7046832169)) (node (lf 106114751783057) (lf 1008925627905638600) (lf 3211625) (lf 106114751783057)))) (node (node (node (lf 1630351) (lf 4094107701) (lf 53332555767837) (lf 3187075)) (node (lf 47832446984211) (lf 35738222026781) (lf 129758144512170) (lf 126456722931776)) (node (lf 53328528777233) (lf 128656686547147) (lf 745531) (lf 53328528777233)) (node (lf 3288703019) (lf 7852466261) (lf 3473729) (lf 3288703019))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 1585320401323098192) (lf 1179664)) (node (lf 50029859659787) (lf 12953559225) (lf 1657386792527724592) (lf 136353804124246)) (node (lf 1008911880453062800) (lf 1695823) (lf 3449251) (lf 1008911880453062800)) (node (lf 1433647) (lf 1540279456911376406) (lf 3539279) (lf 1433647))) (node (node (lf 13892968591) (lf 66524279136309) (lf 16242262243) (lf 131951999451166)) (node (lf 103914386186381) (lf 1468229559387750471) (lf 134156727894226) (lf 131957099724906)) (node (lf 127005338443943) (lf 62128917192781) (lf 3440927) (lf 127005338443943)) (node (lf 35737416622097) (lf 8120901719) (lf 3473761) (lf 35737416622097))) (node (node (lf 3422740499) (lf 4094124075) (lf 13282160193960348811304) (lf 1490998)) (node (lf 87421510402190) (lf 14027399367) (lf 1693419988130267192) (lf 87421510402190)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 3359023) (lf 15637749927)) (node (lf 8855301943827363070096) (lf 6241869899) (lf 3285391) (lf 8855301943827363070096)))) (node (node (node (lf 891803995751956616) (lf 7852236853) (lf 123709890977997) (lf 85771570872336)) (node (lf 118209782210711) (lf 106115557187765) (lf 1941613) (lf 1572928)) (node (lf 6510092321) (lf 6241755211) (lf 2040001) (lf 6510092321)) (node (lf 7315267629) (lf 14564368595) (lf 3178821) (lf 7315267629))) (node (node (lf 25840603750411) (lf 101717107957911) (lf 15101305049) (lf 123155772080156)) (node (lf 120409073885339) (lf 12953460897) (lf 16175145137) (lf 128657491050586)) (node (lf 1482921) (lf 1504246261309030414) (lf 3383707) (lf 1482921)) (node (lf 1360113478899384334) (lf 118761685926086) (lf 3359063) (lf 1360113478899384334))) (node (node (lf 114910844559501) (lf 66524279136297) (lf 1612345848116297766) (lf 131953073193006)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 2007157) (lf 133057014022256)) (node (lf 12282355879) (lf 114912858316945) (lf 3178789) (lf 12282355879)) (node (lf 62126769446953) (lf 8120967257) (lf 3309923) (lf 62126769446953))) (node (node (lf 5570453523) (lf 3959775259) (lf 132506789404841) (lf 119859250413626)) (node (lf 35736342749213) (lf 15638077641) (lf 16712114393) (lf 35736342749213)) (node (lf 12416524425) (lf 12470512453668838203410) (lf 3522863) (lf 12416524425)) (node (lf 11289920815357093109778) (lf 12765561280206010400794) (lf 3506545) (lf 11289920815357093109778))))) (node (node (node (node (lf 17314234378) (lf 102266796671155) (lf 120960977617050) (lf 3252619)) (node (lf 1237015) (lf 103366643826858) (lf 1117020816129196200) (lf 133053390143546)) (node (lf 35736342749201) (lf 58829979639883) (lf 136904835801273) (lf 35736342749201)) (node (lf 129204361732267) (lf 119861130461395) (lf 3473719) (lf 129204361732267))) (node (node (lf 5033287691) (lf 12416622741) (lf 123709890863261) (lf 105562780467216)) (node (lf 1269787) (lf 864795044787683500) (lf 132507057627309) (lf 128656685744206)) (node (lf 106113677910161) (lf 15906480331) (lf 3162371) (lf 106113677910161)) (node (lf 15906218155) (lf 14564368533) (lf 3211591) (lf 15906218155))) (node (node (lf 11745239183) (lf 101167352135830) (lf 15101206689) (lf 102265185058846)) (node (lf 119859250970779) (lf 1745097) (lf 7852679219) (lf 131956428636256)) (node (lf 56628540153895) (lf 113813011087502) (lf 3424537) (lf 56628540153895)) (node (lf 96768768688294) (lf 118211594469526) (lf 3539287) (lf 96768768688294))) (node (node (lf 7674638256168252850316) (lf 136901614297269) (lf 1044962122311188646) (lf 117659958689846)) (node (lf 1288047087694594070) (lf 15503843527) (lf 136905641320661) (lf 1288047087694594070)) (node (lf 3825541159) (lf 123709085573265) (lf 3326245) (lf 3825541159)) (node (lf 106114751783081) (lf 136903762043081) (lf 3506535) (lf 106114751783081)))) (node (node (node (lf 1630345) (lf 3825639475) (lf 53332555817045) (lf 3506553)) (node (lf 5838725143) (lf 1548349) (lf 130307900137643) (lf 117660629778496)) (node (lf 4362346525) (lf 129207314784459) (lf 942139) (lf 4362346525)) (node (lf 128654538801323) (lf 6241820755) (lf 3350935) (lf 128654538801323))) (node (node (lf 112710479126669) (lf 1499191) (lf 995415378645057692) (lf 128652524994576)) (node (lf 50029859676187) (lf 1441187618913452064) (lf 1974385) (lf 123159664394326)) (node (lf 123708011454621) (lf 15906611405) (lf 3293443) (lf 123708011454621)) (node (lf 12684992653) (lf 48934106488855) (lf 3359055) (lf 12684992653))) (node (node (lf 113811198713999) (lf 1515577) (lf 133606435250403) (lf 119857371365406)) (node (lf 51131384569883) (lf 47834058006599) (lf 134706483716307) (lf 131956831289446)) (node (lf 1324114369164148775) (lf 62128917192783) (lf 3326235) (lf 1324114369164148775)) (node (lf 1450033) (lf 66526963769431) (lf 3318163) (lf 1450033))) (node (node (lf 1812111379) (lf 1116998273120764072) (lf 66528037642343) (lf 128655075131446)) (node (lf 87971601793174) (lf 7047094345) (lf 2039929) (lf 87971601793174)) (node (lf 7046897705) (lf 123709085524113) (lf 3162411) (lf 7046897705)) (node (lf 132504104607919) (lf 1117015867454554312) (lf 3342697) (lf 132504104607919)))) (node (node (node (lf 1368215) (lf 3825639445) (lf 53332555702301) (lf 3219847)) (node (lf 47832447049751) (lf 35738221977629) (lf 129758144315562) (lf 128655746220096)) (node (lf 53330676293661) (lf 128657491853515) (lf 1702423338423107642) (lf 53330676293661)) (node (lf 4094009387) (lf 7852499029) (lf 3506497) (lf 4094009387))) (node (node (lf 25840603766799) (lf 1396146674501730326) (lf 1585320401323098144) (lf 86871887822876)) (node (lf 85232590957988797898440714) (lf 12953559201) (lf 1657386792259289136) (lf 1753174)) (node (lf 368681) (lf 43435743043599) (lf 3482023) (lf 368681)) (node (lf 26941189316623) (lf 1540278906820018198) (lf 3162451) (lf 26941189316623))) (node (node (lf 113811198828687) (lf 4362543159) (lf 1892455) (lf 136350046027806)) (node (lf 121508719730843) (lf 118211393167559) (lf 134156727894194) (lf 133056611369066)) (node (lf 12282306727) (lf 62128917192721) (lf 3473695) (lf 12282306727)) (node (lf 62126769446959) (lf 6510288981) (lf 3490145) (lf 62126769446959))) (node (node (lf 5570224147) (lf 4094124059) (lf 13282196222757367775272) (lf 105565599039546)) (node (lf 1318945) (lf 14564270279) (lf 1693419988130136120) (lf 1318945)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 3440943) (lf 12416589993)) (node (lf 1466419) (lf 6241869851) (lf 3375473) (lf 1466419)))) (node (node (node (lf 11342585993) (lf 12416622771) (lf 123709890977949) (lf 86871082516496)) (node (lf 14429905047) (lf 106115557187757) (lf 1639370194860736556) (lf 117661569302606)) (node (lf 53330676293649) (lf 6241787981) (lf 1974497) (lf 53330676293649)) (node (lf 7315365933) (lf 14832804051) (lf 3195205) (lf 7315365933))) (node (node (lf 43432789794827) (lf 101717107859607) (lf 15101305041) (lf 128653330300956)) (node (lf 120409073901723) (lf 869298094524989600) (lf 1085497268139327664) (lf 131956025983066)) (node (lf 1482925) (lf 1504245711217672206) (lf 3244303) (lf 1482925)) (node (lf 1360112928808026126) (lf 972895731106496662) (lf 3408215) (lf 1360112928808026126))) (node (node (lf 114910844690577) (lf 8120639543) (lf 1612345848116068390) (lf 1425454)) (node (lf 8117414155484147122316) (lf 14430052551) (lf 66528306159701) (lf 136355548954736)) (node (lf 127005875364007) (lf 123709085573321) (lf 3195173) (lf 127005875364007)) (node (lf 62126769446929) (lf 123709622509781) (lf 3342691) (lf 62126769446929))) (node (node (lf 3557007381) (lf 103916399648939) (lf 136904835915977) (lf 123157785346106)) (node (lf 53328528793629) (lf 15638143177) (lf 16712114361) (lf 53328528793629)) (node (lf 15637881001) (lf 120410953392339) (lf 3277107) (lf 15637881001)) (node (lf 102816619602099) (lf 121510733439179) (lf 3539313) (lf 102816619602099))))) (node (node (node (node (lf 1171593) (lf 133053122248883) (lf 120960977551514) (lf 3375481)) (node (lf 2080563219) (lf 103366643826842) (lf 1117024664621220008) (lf 136351925076026)) (node (lf 53328528793617) (lf 12175328519691929477130) (lf 1121530463204868280) (lf 53328528793617)) (node (lf 129205167038635) (lf 133055269994707) (lf 3506487) (lf 129205167038635))) (node (node (lf 2885902347) (lf 16443187381) (lf 1008927827197329612) (lf 113259361976336)) (node (lf 17044376608787) (lf 864795044384964764) (lf 131957302051020) (lf 131955220676686)) (node (lf 123705863954577) (lf 13758980237) (lf 3187075) (lf 123705863954577)) (node (lf 12685025453) (lf 16443482325) (lf 3162443) (lf 12685025453))) (node (node (lf 13892722831) (lf 828762948696850582) (lf 1013430876934635680) (lf 105563719991326)) (node (lf 1286173) (lf 1745101) (lf 64329148424243) (lf 136354475212896)) (node (lf 56628540203047) (lf 1712209) (lf 3490073) (lf 56628540203047)) (node (lf 96768768688270) (lf 1777753) (lf 3359067) (lf 96768768688270))) (node (node (lf 7674638256168252850312) (lf 106115288719529) (lf 127558852591782) (lf 119858981978166)) (node (lf 1288047087694594062) (lf 15503909063) (lf 136905641320629) (lf 1288047087694594062)) (node (lf 3825606697) (lf 132505178595473) (lf 3162407) (lf 3825606697)) (node (lf 97318524493969) (lf 136904298930389) (lf 3539303) (lf 97318524493969)))) (node (node (node (lf 1237135) (lf 4094074931) (lf 53332555817037) (lf 3539321)) (node (lf 5838921751) (lf 35738222026805) (lf 129207851638955) (lf 119859653066816)) (node (lf 6509830173) (lf 129207314800843) (lf 876635) (lf 6509830173)) (node (lf 128655344107691) (lf 7852433491) (lf 3375425) (lf 128655344107691))) (node (node (lf 112161729937549) (lf 31339772698647) (lf 1008927826794610844) (lf 131951059927056)) (node (lf 32437673615379) (lf 1441187618913386528) (lf 1657386792527921232) (lf 126458199326806)) (node (lf 1008894837821505680) (lf 15906480269) (lf 3326211) (lf 1008894837821505680)) (node (lf 15906349229) (lf 1540279456911474758) (lf 3440975) (lf 15906349229))) (node (node (lf 11745353871) (lf 35737953558581) (lf 15705358563) (lf 123155906297886)) (node (lf 85837127663781805736280084) (lf 56630151028807) (lf 134706483716275) (lf 136354877866086)) (node (lf 100617059377319) (lf 53331750412305) (lf 3522845) (lf 100617059377319)) (node (lf 35737416622125) (lf 6510288983) (lf 3375457) (lf 35737416622125))) (node (node (lf 3422724115) (lf 1531963) (lf 66527500755017) (lf 131953610063926)) (node (lf 87971601793166) (lf 5436416009) (lf 66528306077753) (lf 87971601793166)) (node (lf 11879653543) (lf 132505178546321) (lf 3244331) (lf 11879653543)) (node (lf 132503030849681) (lf 1794139) (lf 3244397) (lf 132503030849681)))) (node (node (node (lf 1630359) (lf 7852204085) (lf 12839352759550854397980) (lf 3416479)) (node (lf 12282224791) (lf 35738221912093) (lf 1062978719843958954) (lf 131954281152576)) (node (lf 4362346513) (lf 128657491869899) (lf 2040049) (lf 4362346513)) (node (lf 7315234859) (lf 6241820693) (lf 3522881) (lf 7315234859))) (node (node (lf 43432789811215) (lf 1396146124410372118) (lf 1585320401323032608) (lf 102265050841116)) (node (lf 102815008792731) (lf 12953526449) (lf 16175177905) (lf 123159932829786)) (node (lf 160532187676712) (lf 1504246261309063238) (lf 3514795) (lf 160532187676712)) (node (lf 1360113478899417126) (lf 119311441748119) (lf 3293523) (lf 1360113478899417126))) (node (node (lf 1187857) (lf 66524816023607) (lf 57731273252903) (lf 1294366)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 134156727763122) (lf 136355146301546)) (node (lf 127005875314855) (lf 123709085573325) (lf 3490079) (lf 127005875314855)) (node (lf 62125695688721) (lf 66526963769417) (lf 3514795) (lf 62125695688721))) (node (node (lf 3422773267) (lf 3959840811) (lf 136905372803303) (lf 113262180548666)) (node (lf 2214846493) (lf 15638012103) (lf 1693419987324829752) (lf 2214846493)) (node (lf 11879653513) (lf 1728595) (lf 3457327) (lf 11879653513)) (node (lf 63225610018867) (lf 6107586587) (lf 3457393) (lf 63225610018867)))) (node (node (node (lf 13490069641) (lf 12685058227) (lf 121510733455517) (lf 95667175669776)) (node (lf 117659959279767) (lf 106115557187741) (lf 132507057873101) (lf 119860592590926)) (node (lf 88521357631633) (lf 7315529805) (lf 1974465) (lf 88521357631633)) (node (lf 11879686315) (lf 16443416787) (lf 3227973) (lf 11879686315))) (node (node (lf 43433863667727) (lf 100617327796375) (lf 15101304993) (lf 136349911810076)) (node (lf 102265185861787) (lf 696397) (lf 1990771) (lf 136354072559706)) (node (lf 12081004712) (lf 114363102478534) (lf 3490065) (lf 12081004712)) (node (lf 97318524510375) (lf 118761685926038) (lf 3424599) (lf 97318524510375))) (node (node (lf 6493974569610265067656) (lf 66524816023605) (lf 1612345298024710182) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 15503794375) (lf 66528306159669) (lf 1966192)) (node (lf 15503581351) (lf 132505178595529) (lf 3227941) (lf 15503581351)) (node (lf 106114751783085) (lf 136903762043093) (lf 3359079) (lf 106114751783085))) (node (node (lf 5704491029) (lf 103916399648923) (lf 136904835915945) (lf 126456320278586)) (node (lf 2214846481) (lf 14564270217) (lf 16712016089) (lf 2214846481)) (node (lf 1400875) (lf 133605092925651) (lf 3309875) (lf 1400875)) (node (lf 133602945179827) (lf 121510733439131) (lf 3178869) (lf 133602945179827))))) (node (node (node (node (lf 1237129) (lf 133053390684339) (lf 120410617757850) (lf 3424633)) (node (lf 3691175955) (lf 103366643761306) (lf 1925227) (lf 1523770)) (node (lf 53330676293663) (lf 120410416455883) (lf 942187) (lf 53330676293663)) (node (lf 129205167055019) (lf 133055538430163) (lf 3522871) (lf 129205167055019))) (node (node (lf 5033517067) (lf 12685058197) (lf 1008927827197329564) (lf 123154966773776)) (node (lf 17044376608779) (lf 1581121) (lf 131957302050988) (lf 136353267253326)) (node (lf 123708011454623) (lf 14832771277) (lf 3227907) (lf 123708011454623)) (node (lf 11879686285) (lf 14832803989) (lf 3244363) (lf 11879686285))) (node (node (lf 96217938927759) (lf 101167352037526) (lf 1859683) (lf 113260301500446)) (node (lf 33537051025429) (lf 14228750536) (lf 7718330419) (lf 1835104)) (node (lf 1324087980348211239) (lf 53331750412365) (lf 3522841) (lf 1324087980348211239)) (node (lf 96768768655502) (lf 53332287348821) (lf 3391835) (lf 96768768655502))) (node (node (lf 7674638256168252833928) (lf 136902151184567) (lf 127008761233574) (lf 123157516910646)) (node (lf 1288047087694561294) (lf 1646665) (lf 134706483601589) (lf 1288047087694561294)) (node (lf 3288670217) (lf 123709085556881) (lf 3211559) (lf 3288670217)) (node (lf 132503030849705) (lf 136904298930377) (lf 3178857) (lf 132503030849705)))) (node (node (node (lf 1368207) (lf 7852171315) (lf 53332555816989) (lf 3162491)) (node (lf 47830836371475) (lf 35738222026797) (lf 129758144512202) (lf 123158187999296)) (node (lf 35736342732817) (lf 119860593524939) (lf 876603) (lf 35736342732817)) (node (lf 1417261) (lf 6241853525) (lf 3440961) (lf 1417261))) (node (node (lf 112161730035853) (lf 1396146674501828646) (lf 1843297) (lf 136349106503696)) (node (lf 32437673615371) (lf 1441187618644951072) (lf 1657386792527921200) (lf 131955757547606)) (node (lf 1008911880453079196) (lf 8707854109071898132620) (lf 3350935) (lf 1008911880453079196)) (node (lf 15906218125) (lf 1540279456911474710) (lf 3457359) (lf 15906218125))) (node (node (lf 13892837519) (lf 3825655861) (lf 16242229475) (lf 126454441230366)) (node (lf 103914654638235) (lf 56630687948871) (lf 133605898215603) (lf 1884262)) (node (lf 11745435815) (lf 62127843434513) (lf 3359007) (lf 11745435815)) (node (lf 35737416622121) (lf 66526426882121) (lf 3440993) (lf 35737416622121))) (node (node (lf 1812127763) (lf 4094124083) (lf 66527500754985) (lf 136351656640566)) (node (lf 87971601760398) (lf 7047028745) (lf 1693419988130267224) (lf 87971601760398)) (node (lf 12416524455) (lf 132506252353681) (lf 3309867) (lf 12416524455)) (node (lf 8855301943827497320616) (lf 6241869907) (lf 3342701) (lf 8855301943827497320616)))) (node (node (node (lf 1630375) (lf 4094074901) (lf 123709890978005) (lf 3383707)) (node (lf 14429708439) (lf 11658617006051033448476) (lf 129207784521898) (lf 136352327729216)) (node (lf 6509830161) (lf 1679437) (lf 2040033) (lf 6509830161)) (node (lf 4094042157) (lf 7852433429) (lf 3547567) (lf 4094042157))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 1585320401054597152) (lf 105563585773596)) (node (lf 120407194837147) (lf 12953526433) (lf 16175145169) (lf 126458467762266)) (node (lf 1417385) (lf 1504246261309063182) (lf 3547567) (lf 1417385)) (node (lf 1360113478899417102) (lf 118211661586583) (lf 3342675) (lf 1360113478899417102))) (node (node (lf 82209907429036952849072140) (lf 3825655849) (lf 1612345848116297798) (lf 105564793733166)) (node (lf 8117288054694580748428) (lf 13893181639) (lf 133605831098546) (lf 1917034)) (node (lf 15503532199) (lf 132505178595533) (lf 3522847) (lf 15503532199)) (node (lf 62126769446957) (lf 6510288969) (lf 3539297) (lf 62126769446957))) (node (node (lf 5570256915) (lf 3959840795) (lf 132506789404873) (lf 117660227125306)) (node (lf 18144022470673) (lf 14564335817) (lf 16712114409) (lf 18144022470673)) (node (lf 15637815465) (lf 47834460741651) (lf 3506479) (lf 15637815465)) (node (lf 63225610002451) (lf 6107521051) (lf 3482023) (lf 63225610002451)))) (node (node (node (lf 1812062219) (lf 16443154611) (lf 121510733389981) (lf 100065222246416)) (node (lf 10330573028833030750228) (lf 103916399665309) (lf 132507057873069) (lf 123159127523406)) (node (lf 106113677910173) (lf 14027432139) (lf 1843393) (lf 106113677910173)) (node (lf 12684992683) (lf 14832836821) (lf 3293509) (lf 12684992683))) (node (node (lf 9961593105863934074890) (lf 828762948696850582) (lf 15101272273) (lf 1277980)) (node (lf 119857371906203) (lf 178126521466952) (lf 7852679267) (lf 1785946)) (node (lf 1368103) (lf 114363102478478) (lf 3293461) (lf 1368103)) (node (lf 97318524477583) (lf 972895731106496662) (lf 3473751) (lf 97318524477583))) (node (node (lf 7674566190327676371080) (lf 8120705081) (lf 127558852821190) (lf 105565330604086)) (node (lf 1302559) (lf 127008023109831) (lf 66528305913909) (lf 1982578)) (node (lf 15503646887) (lf 114912858284177) (lf 3260709) (lf 15503646887)) (node (lf 97318524526737) (lf 123709622509769) (lf 3424615) (lf 97318524526737))) (node (node (lf 10182981059645553156114) (lf 103916399583387) (lf 1117024664621465768) (lf 128655343566906)) (node (lf 4362346527) (lf 8560262142083443769480) (lf 16712016057) (lf 4362346527)) (node (lf 10994736881380184383498) (lf 133605361361107) (lf 3359031) (lf 10994736881380184383498)) (node (lf 133603213615283) (lf 120410684874907) (lf 3277173) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x195a371c3810771 0x188a32bc1d503b6 0x187632b861d03a6 0xb1a32bc34b0669) (w 0xbc419f46e585ee 0x187425946e78686 0x1bae01981b68dd3 0x153a2eec6170bb9)) (q (w 0x1bb62c6854f8c2e 0x18242b946ef81c6 0x1bce30b858c8de3 0x165237ac359067d) (w 0x1bde15785958a6e 0x1be62ef86090aa1 0x1bee36683d90d81 0x155415785350b25))) (q (q (w 0x1bfe05182848dfb 0x163c380c6090c0d 0x1c1617b83ea8e07 0x15c2383c44b08bd) (w 0x18242e747098c2e 0x1c3621b870b8c0e 0x1732387c46b09dd 0x1c4e07387118a9e)) (q (w 0x1c5635e85110d09 0x13ca38bc6170c09 0x1732303c5310c0e 0x177430247198c2e) (w 0x1c76304858e8e37 0x1c7e2798703055d 0x15c2390c5330bc1 0x1c5c2bf46f38de6)))) (q (q (q (w 0x1c8e18684008e2f 0x1002392c1710909 0x341a047278702 0xd0418f86e48e53) (w 0xd641af82c68e57 0x1cb629b855686b3 0x126c2ae86030bd9 0x175429e472f826a)) (q (w 0x1cc60c381c88a7b 0x5140da473382b2 0x1cde10082428e6b 0xa1a399c0510e65) (w 0x80414147398146 0x1cf60e982ae8e77 0x1cfe2ba85f70aa5 0x19e23a0c5110d69))) (q (q (w 0xd0a3a1c50d0a1e 0x5ec120472b8e56 0x1ba23a2c15508ca 0x40c31346e988d6) (w 0x5742324747820e 0x1d2e1b183408e93 0x3c23a6c12501dd 0x954117474f8132)) (q (w 0xef41d084d08ea3 0x894274475386fa 0xbc417b83c08eab 0x1d6639f80e48eaf) (w 0xaac072828b0dfd 0x14e4299858d0aa6 0x39a29cc5710aea 0x3ba2b8c1010112))))) (q (q (q (q (w 0x49c07746ff856e 0x1d760ad84608eb7 0x1d7e15686ed01cd 0x174a3b0c05301d9) (w 0x1d962c987638baa 0x17dc2d74767886a 0x17de29885808b5f 0x17123b4c7110869)) (q (w 0x1d9c15645c58c2e 0x1dae1ad82c68ecf 0x1daa3b6c2df0679 0x14cc2ba476b8832) (w 0x1dbe2c881b90aeb 0x15fa3b8c355058d 0x1c0c27947738c2e 0x1dde3b9858c8eeb))) (q (q (w 0x14d42c247798466 0x1df62aa82330ef7 0x15442dec6090b79 0x16e23c0c3b10eff) (w 0x1e1630287838c2e 0x8d23c3c5f70aa1 0x15e23c4c5550ef6 0x56c12445378a6e)) (q (w 0x198c1e5866e8af3 0x1e0c2e6478b8cce 0x14d629a85548f1b 0x199c34782550d89) (w 0x1e3e0ee813c8aab 0x14a42bd47918cb6 0x196a294c55f03f2 0x1e463c8879383c6)))) (q (q (q (w 0x158a3cac599057d 0x1732297c1350a5e 0x1d9415645638e12 0x1e6605d80f08f2f) (w 0x3c23cdc1870925 0x112c248479d80a6 0x1e863b782ac8f3f 0x17342d5c6170b55)) (q (w 0x171a3d2c3390f47 0x1e1c07045c78c2a 0x1b3c23a86dc81c3 0x1e9e2ef845a8c2b) (w 0xce43d4c5af0aa5 0x14c629887a68f57 0x1e9e0a8847908c9 0x16023d6c7210b7d))) (q (q (w 0x1e0407346f18de2 0x19fc28886b88f5f 0x56c23246b98e86 0x1ec6148863e8e87) (w 0x146c34b846b0d29 0x1bf407347b38a2e 0x6e439f80e68f6b 0xd5c25184ba8f6f)) (q (w 0xa640fd82828947 0x1eee29985f48f73 0x1ef616182c506e5 0xaba3dfc2e30681) (w 0xc7c18947c183a2 0x101c19083108f87 0xb841a147c58806 0x1f2630284f48f8f)))))) (q (q (q (q (q (w 0xa123e5c3450681 0x148a3e6c21b0442 0xc2ac87cf8c22 0x136c27947d1826a) (w 0x1f561ec84f28fa7 0x1f5e0db86f30559 0x148e29285230005 0x13d2292c0150681)) (q (w 0x63238bc2330e2e 0xe6c216418d833a 0x1f6e05d84028fb3 0xb1a1ddc2c90775) (w 0x96c27947dd86ba 0x1f5612d87d48fbf 0x3ba3f0c14508b9 0x14cc2c147e3809e))) (q (q (w 0x1f9e18683428fcb 0x1fa615787770ea1 0x712299c5330b21 0x14cc2fa47eb830e) (w 0x8c22fac2af0a67 0x1fbe15587ed8eee 0x96c04480e10461 0x67c0d281c481c3)) (q (w 0x1fce0b681c48fe3 0x10022f0c7e50bc1 0x1c7415547e586fe 0x18442d945818b02) (w 0x1c7626c84f28b67 0x1daa2d2c6110b49 0xc34203476b882e 0x19640e8862c8feb)))) (q (q (q (w 0x1fde0d881d30cb3 0xd0232cc61d0cb1 0x96c34b47f98886 0x1ff600980f08ff7) (w 0x3c1a047ff809e 0x200e1c084069003 0x10122efc6090bbd 0x106416348058832)) (q (w 0x202620c8400900f 0x4c405c0170785 0x203e1cf82c6901b 0x20461938757077a) (w 0xcf2409c053067d 0x5c1e0481585a6 0x206617983bc902f 0x7c240dc3210805))) (q (q (w 0xf7c163481d8276 0xb841e1481f87b6 0x208e1ff83bc9043 0x9aa412c3e7058d) (w 0xe6c1634827826e 0x20ae20b88069053 0x178622d85e10465 0x1dc2416c4d909e1)) (q (w 0x14c1a1477186b6 0xc3e78598905f 0x8a42744599857e 0x1f3e22384d28453) (w 0xa22418c2010491 0xa6c14348338402 0x1e5e3cb8432906b 0x109e21382c50851))))) (q (q (q (q (w 0x17e2214c353086d 0xe041de45f98baa 0x20e61d284d0906f 0xcf241dc37f0806) (w 0x20fe3b8883d861a 0xf0a420c3cd0865 0x14a409a48199032 0x210e10784c30a53)) (q (w 0x2116071877f075d 0x211e07187110865 0x38a40dc81b080d 0xbc423248498116) (w 0xc44200484b85f2 0x8c43c380e6909b 0x1dd63ba82aa909f 0x10da428c0bb0509))) (q (q (w 0x21561d888538f1a 0x10da412c3e51049 0x216607288578e22 0xf64386c70d09e9) (w 0xf343c0485b88d6 0xc3a42ec8490116 0x18a42fc2c706f6 0xf0a430c067000a)) (q (w 0x1fcc0e4486385be 0x219628f82a48fe7 0x174a433c0490681 0x80426945d38bf2) (w 0x47405a80ec8bf3 0x2dc07648698092 0xcd2436c11d10d7 0x1702437c4370f46)))) (q (q (q (w 0xa2c143477b8ef6 0x21ce3c3823090e3 0x16e407183f5075d 0x17342cb86170aae) (w 0x1dfc07343f58bae 0x215c0714557875e 0x185e1a584ac8b73 0x10da3c0c78101c5)) (q (w 0x168415f48758692 0x117c00b84608b43 0x15fe38c857e90ef 0x161a2e0c5d50b81) (w 0x541de45878b2e 0x4419e47198772 0x341a14879867e 0x3c243dc82105c2))) (q (q (w 0xd8443c487d802a 0x5c00a824690ff 0x220e1a584b09103 0x221612080130485) (w 0x1802443c09301c5 0xafc270859f0b96 0x222e23584569113 0xeba446c173048d)) (q (w 0x902447c5cf0b7a 0x167415f489184ca 0x224e17184668b3b 0x1c9622f872508cd) (w 0x21e244ac267048d 0xb1c3b888978612 0x202618588089133 0x10c244dc1710901))))))) (q (q (q (q (q (q (w 0xafa44ec3b10f1a 0x87c274459f8b3e 0x13ba44fc4d109ae 0x1e8c21a48a18e16) (w 0x1e9421b48a3866e 0x229604982308f4b 0x123a453c3db0e31 0x4fc12048a9861e)) (q (w 0x13d438182aa9157 0x22be1d08718915b 0xa12458c4170e45 0xb3c32b48b3853a) (w 0x9ec0cf8188916b 0x22e616f83b8916f 0x39245dc25f0ee9 0xb2419c48bd806a))) (q (q (w 0x230612982ae917f 0x1eae01a87ab01c9 0x19623d9c51f0f65 0xe941144659854e) (w 0x14ae29580029187 0xa296c52d0005 0x156409a40038a4e 0x15662ad81348a4f)) (q (w 0x4d22adc55d0269 0x158409a455d8abe 0xafe2cd82be826b 0x150a289c60f0a25) (w 0x17542a245438c12 0x151e2cb85468a8b 0x15922a6c5970a99 0x18442b5455f8c22)))) (q (q (q (w 0x144e30885128ac3 0xafa2acc6130ab1 0x180c00142bf8c26 0x156e301855a8007) (w 0x15722b2c6030b39 0x172c29f455d8be2 0x15ae2e585b48a7f 0x167a295c5cb0a55)) (q (w 0x162c2a545978b96 0x14b62c5852c8a97 0x115a2c5c10110b9 0xb941c1459b8f5a) (w 0x167e14882aa8b3b 0xa24142819f0315 0xab429984b08b6b 0x15f6295857c8b97))) (q (q (w 0x17562798785075d 0x20e22f8c30710f1 0xe7426b46038736 0x1ea4072439d89a6) (w 0xcf2307c33b0c13 0x1eec25846118626 0x1e160bd84848c27 0xabc381c70309e9)) (q (w 0x182630483368f5b 0x1f3a41cc035069e 0xdd420147cf83e6 0x211242ec3af0146) (w 0xb941e148c58116 0x23262ca82aa918f 0x12a22eac08d0ba9 0x233624b88cb8346))))) (q (q (q (q (w 0x2341d748cf891e 0x175612d85d491a3 0x234e2ac85e908e1 0x101246ac3d10c0d) (w 0x10407748d7861a 0x236e04a80ee91b3 0x100246ec0a30809 0x233a46fc3750602)) (q (w 0x14cc25948cf861a 0x20406e48e1855e 0x239600883c291c7 0xfaa473c16b08e1) (w 0x46415548e9858a 0x15ae2b585d891d7 0x123a2ecc44b113d 0x85427048ed8896))) (q (q (w 0x119210ac4ef09ea 0x51c22e48ef85b2 0xcd4011852c828f 0x1cc1bc48f18672) (w 0x16da479c3ad0762 0xec4039837911e2 0xc8c1884073875a 0x13bc47384f291eb)) (q (w 0x15942e4841491cf 0x1274185848e882b 0xcd401183048b93 0x26c46340238672) (w 0x23e617983ea91ef 0x17aa47dc3810e31 0x1d9421945eb8a5e 0x16a247fc2ab11fb)))) (q (q (q (w 0xb7423345a991e2 0x10ca478c15f05bb 0xc84454488f911e 0xf0a480c44b11da) (w 0xf02481c2c90106 0x874102490585ca 0x23a2483c289050e 0x1da407148e98582)) (q (w 0x242626182308ed3 0x2022485c25b10b5 0x117a486c2c5070a 0xdd41d6490f8592) (w 0x123c0c284a89223 0x6141434913892e 0x80412049158536 0x107c20e82c6922f))) (q (q (w 0x125c19588ca9233 0x25c48248cb891e 0x8c2d287949237 0x247616d83c08b4b) (w 0x924123821b040d 0xf0401888be923f 0xf7416348bf81e2 0x12840c4492187c6)) (q (w 0x117a491c48f092e 0x26c482492588f6 0xe7c19386e4924f 0x24a61c284008dcb) (w 0x2152495c2050505 0x1ed2496c1010116 0x112c43b492f806a 0x232614588c89263)))))) (q (q (q (q (q (w 0x1002499c08901c5 0xb1a49ac32b0646 0x8041424937864e 0x13940ff84d49273) (w 0x24f610088849277 0x233c46582c51251 0x25061cc8722927f 0xf020d1c1a30311)) (q (w 0x2342394c2e10e52 0xc3449f48d1879a 0x250e48c8404927f 0x10ca4a0c39f1281) (w 0x50c22c470b8e16 0x1314118414388de 0x251e04980e6928b 0x21ee1c0830d10f5))) (q (q (w 0x13424a4c46908c9 0xc2437a44e389c6 0x1f761ab87dc8deb 0x175a40ac35d1029) (w 0xb5c1a046f78dee 0x20a619088289297 0x12b44a6c5d3086d 0x253e1e58436895b)) (q (w 0x11924a8c2c90f95 0xe1a4a9c15f05c6 0xbec39249558732 0x228421b495788be) (w 0x249616a89249143 0xd4c21485d30965 0x174e04682328853 0x24a2169c2d30dc5)))) (q (q (q (w 0x209641283e10832 0x1212494c089109d 0xb24acc2fb02ee 0x112c392495b864a) (w 0x71c0ae844c8e4b 0x25c078495d830e 0x258617083c092bf 0x258e32e85110cc9)) (q (w 0x19ba37bc6f7086d 0x97c337496587a2 0xf1416487a492cf 0xa223d2c3bd0786) (w 0x112c24b4969830e 0x25b60f481c692d7 0xf044b7c3990e55 0x23fa4b8c82105c2))) (q (q (w 0x6da47fc3d904be 0x2bc29649738de6 0x73c2934975815a 0x10841634977839a) (w 0x73c09a49798846 0x874144497b839a 0xe64268497d850e 0x10c0e343a18742)) (q (w 0x260628d866692ff 0xa1a4c1c1ed0389 0x112c1d04985830e 0x262600b81c8930f) (w 0x722403c39f100d 0x1eba0c6c1c7031a 0x7b40e347af8116 0x2d409080ec9317))))) (q (q (q (q (w 0x263e0298340931b 0xa0a3e4c7830f91 0xc8c187499183fe 0x265624b89938922) (w 0x1eb23d1c7a3066d 0x116a3d6c1d308d6 0x233222dc4f50e36 0xb1a38dc8ed0896)) (q (w 0x112c4c3887705f6 0x7fc27284d2919b 0x3bc00883c089cb 0x261e0a881c291db) (w 0x265e0e2800f0385 0x1806107860109c1 0xd02088c1110c65 0x100a4ccc2e1008a))) (q (q (w 0xf024cdc2c7073e 0x4fc38b499d8026 0x267e22f846708d2 0xef4179881b1335) (w 0x874152499b8786 0x1de63bc82ae9343 0x24da4d1c9550781 0x24de20384050736)) (q (w 0x87c10149a585e2 0xd024d3c4d709a2 0x1c0427847c38f86 0x26ae1c084d69353) (w 0xe04268821f09ad 0x26b60c987d0843f 0xe0410f820309ad 0x26be0ad8246843f)))) (q (q (q (w 0xab23bcc2530ef1 0xf024d8c291021e 0x26ce17088210732 0x74436183650c4d) (w 0x13c46d49b583a6 0x26de02787be91b7 0xa1c14482990409 0x125c0d1848e9373)) (q (w 0x26ee17d84648347 0xcfa4dec2df08cd 0xb1a4d2c343134a 0xc3424b49bf85b2) (w 0x15862b085269383 0xf02460c1d31181 0x10124e1c2fb05ea 0xcac24a49c59196))) (q (q (w 0x12a224ac30b080a 0x4423349c7835a 0xa2c3eb49c9801e 0x27361e283c09397) (w 0xd0a4e7c01508cd 0x25407849d1802a 0x275649188ce93a7 0xe124ebc095048d)) (q (w 0x51436043858736 0x276e140824893b3 0xc8c24b49dd8392 0xf430d43238922) (w 0xcc31249df806e 0xce24efc9df0c8e 0xd3c25949e1859e 0x12b61a584ac93c7)))))))) (q (q (q (q (q (q (q (w 0x10da4ecc9d90ccd 0x27961a587a38f46 0x188a4f3c093075d 0x27a63478645020a) (w 0x1ed2402c30b1009 0x127c24849eb8112 0x27b6049884e893f 0x1a224f7c34b066d)) (q (w 0x271c14349f183a6 0x16b24e3c3230922 0x14c616788b50a62 0x27ce344803d0c89) (w 0xa223c7c1e30f1d 0x13407749f58176 0x27e60c0899693ef 0x27ee269839d0ea9))) (q (q (w 0x119a4fec70b09e5 0xb3c34549ff8896 0x112c230468b8d22 0x280e11082829403) (w 0x28160b9816f0385 0x632503c39b0705 0xa1a504c1c90306 0x280a505c1810fe2)) (q (w 0xd4c3524a038436 0x103c31f4a0d869a 0x28461ec86bc941f 0x216a509c9c30905) (w 0x86c1244a1586a6 0x285608b8a14942f 0x3c237fc00f0dfd 0x2ec50cc097009a)))) (q (q (q (w 0x28760ac82489437 0xa1a50fc1590391 0x201440f4a218176 0x25c00880f09447) (w 0x283e50786be944b 0x19a2513c2cf0cc1 0x61c4ca4a29859e 0x28ae00980ee932b)) (q (w 0x2272516c187092d 0x283c363489d879a 0x28c60ae81c6945f 0x702519c14f12fd) (w 0x7940a781c18086 0xd9c1b582c6946b 0x3400981c686cf 0x28de1a5843486d7))) (q (q (w 0x100a1b6c36d058d 0xbec2424a398172 0x1182281c50302f6 0xf442ea4a3b88fa) (w 0x28f627f82468bab 0xcfa51fc30d067d 0x1212520c3630096 0xf343624a4385f2)) (q (w 0xf643554a4587a2 0x1ac652286b10d57 0x1a6a181c3030dad 0x81c1204a45879a) (w 0x5dc0b881c6948f 0x24ce07a89329493 0x4f2525c2cf10a9 0x1932526c44d02a2))))) (q (q (q (q (w 0x1d1e3a3861b0236 0x1982192c32501b1 0x22c3314a4f807a 0xa44089876694a3) (w 0x1d9e1ef88068523 0x1aaa3a3c74713d1 0x130c30046ab87a2 0x201e04d8a1c8c03)) (q (w 0x2392496c3cd1259 0xf9441249e9801a 0x209608c88fe87cb 0xb3c1a680370671) (w 0xc29d803e91ff 0x1b1c07d863e807f 0xe7427484d28a77 0x2876044865c89d3))) (q (q (w 0x100a520c30d1481 0xc344d24a538812 0x1aa41a6863094ab 0x994130813c94af) (w 0x1aa416786ce94b3 0x2976006824694b7 0x121252fc10d0c6d 0x1b82530c46105ba)) (q (w 0x1242531c6cf08d6 0x17ac2394a658312 0x17ae0ac89d688e7 0x299e313834f0d3d) (w 0x14923a6c0470e99 0xc8c2544a6980a2 0x11ac36a4a6b8922 0xd3452546c98d92)))) (q (q (q (w 0x292e0c389968dab 0xba385c70b09e9 0xa6409e4a6d865a 0x62c3dc4a6f8536) (w 0x8044fd47b98276 0x29ce211881e94e3 0x162253ac1fb0279 0x259433145898aba)) (q (w 0x259615c89968cc7 0x29de05380a50a59 0x29d253cc0b90809 0x29ee14482870542) (w 0x90a53ec0430391 0x29fe009815314ea 0xef41e182f3101d 0x7cc1458282901f))) (q (q (w 0x2a0e17284649503 0x2972542c2cf0765 0x6a42484a5d801e 0x56c1204a8794d6) (w 0x294e1ba8a529513 0x90c123815514e9 0x2a3623584589517 0x191a547c1e3130d)) (q (w 0xb3c0394a91859e 0x2a4e186887880e7 0x23438b4a95868a 0x4f238bc25b07a2) (w 0x4f254bca03140a 0x4f254cc26304d2 0x5143304a9b84ca 0x141c33f4a9d8d42)))))) (q (q (q (q (q (w 0x5142f0467f8a16 0x29460448a508bc3 0x2a7e07e81010c4d 0x1b32550c1450f6d) (w 0x266a551c66f028a 0xbec371499b8702 0xbdc3714aa585ea 0xf438942f185e2)) (q (w 0xf419d4aa7946e 0x8ca555c2cf1553 0x12fc22c4aad8126 0x116426c87ce897f) (w 0x17dc2ef84f10ea2 0x17d44f147cf8e02 0x29c427d85f88beb 0x2abe0c2873a8bf3))) (q (q (w 0x2a6e15882611536 0xe044f4880d0e61 0x2ace00680ea9563 0x74c1564ab581da) (w 0x2ae60468778956f 0x2aee12980ff0555 0x2af624884b5150d 0x2ad407882b714b9)) (q (w 0x1bfc1244abf812a 0x91a37fc0950486 0xcb42544ac194fe 0x2b0e01e869e865b) (w 0x1ed23dbc03d0f6d 0x1a52562c1d10066 0x7ba30ec7f70c3a 0x5d40f747f782e6)))) (q (q (q (w 0x193a563c06300be 0x8dc0e14ac981fe 0x80426a4acb8506 0x94c3f688c0959b) (w 0x209e09d88268fdb 0x18e0d781a900c5 0x2212567c14f038d 0x23aa568c20113f6)) (q (w 0x2af44cb48eb84be 0x16ac4f74ad3830e 0xf561ea887495ab 0x298243ac15d1125) (w 0x1922449c4611492 0x944297464994a2 0x44524425184b2 0x1d740ad846714c2))) (q (q (w 0x2d40908ab484b3 0x235e05c88d68ebb 0x21e2524c0450f7d 0xc34467848f0652) (w 0x2b661a2887895af 0x2b6e52e8159038d 0x2b7605a811f1569 0x21fa56fc0af0a45)) (q (w 0x54451d487f861a 0x127418484929477 0x1274185849295c3 0x278e0ed89e2893b) (w 0x2b8e26b839d0705 0x38a2f8c3550be1 0x216a572c54f04ee 0x2b456f485b8696))))) (q (q (q (q (w 0x2b9e2ba81ba95bf 0x124a574c73f036d 0xdb20d4c19d0352 0xdac4d7436986d2) (w 0x13d41c884e086db 0x884120439189e2 0x15f40fc421d843a 0x15f6389843689c3)) (q (w 0xa14144819f0549 0xc2a480b28e27 0x39c39f81ba8007 0x1cfe02881c68a93) (w 0xde4059854b0b6d 0x71c32d40b380ee 0xc409f81b30a97 0x1d427041b38396))) (q (q (w 0x13860288a3080eb 0x16de0498873110d 0x211214bc589052d 0xcc3af43ef87de) (w 0x128625084928b13 0x29f2518c2cf0fc1 0xd2442a4a7d830e 0x1282165c2cb0792)) (q (w 0x1440e444a1830a 0x16260e8858895d7 0x253a576c61508c9 0x18b2577c6e114ae) (w 0x2bc650686250696 0x2bce35f85090dbd 0x1192423c0ab108d 0x15fc1184af588fa)))) (q (q (q (w 0xa1c0d689a095ef 0x94c04687ee835b 0x6040ef81c495f3 0x293e527864095f7) (w 0x1fea4b3c25312cd 0xf407347fb84a6 0x71a57fc08b15fb 0xb72580c1e5029a)) (q (w 0x103c4234b0382ae 0x14e629c81ba908f 0x23d2309c6130aa5 0x141c36c48f58916) (w 0x220e0e98882960b 0x2c1e51b87650e79 0x2c2620984110b41 0x2c2e0dd86f10ea1))) (q (q (w 0x291a421c0791085 0x92c123415582aa 0x6e41578a47827e 0x10cc1f983ee961b) (w 0x1cf436e43ef87ea 0x35e01580d687eb 0x1ca587c5110d7d 0x1b5a039c5ab0f06)) (q (w 0xa12588c6bf0a1a 0x9543534b1383fe 0x67409e4b158cc2 0x1a0c28786d2833b) (w 0x141c36b467f8cfe 0x19d428786a28d07 0x3ec08286188d47 0x2c5e28786868da7))))))) (q (q (q (q (q (q (w 0x19aa58cc53b0ca9 0x186a335c65d0a1e 0x190a088c6d30222 0x1a1a369c675007a) (w 0x5145734b0f961e 0x142c36f4ae78aa6 0x3dc31c4b1b8d0e 0x2c7e08c8694963b)) (q (w 0xfbe04583cd07dd 0x2c8657f834b10ad 0x1a12591c2cf0d95 0x45c30c4b2587b2) (w 0xf643704b27821a 0x2cae52b84369653 0x2caa596c3cd0d65 0x40430d4b2b9652))) (q (q (w 0x8dc5304b2f822e 0x1a9450a86a09663 0x20250ac6a70c4a 0x35606a80d9074e) (w 0x21221d3c30d0345 0x175c396808b10ba 0x217621b85cd0f06 0x2c84599c51d0db9)) (q (w 0x1b5a590c1010d52 0x21741a28b171526 0xc44d2485d8202 0x2124073830d0146) (w 0x175c58b872d0dae 0x2c8442e84090866 0x2c3c32a81010116 0x143c340485d879a)))) (q (q (q (w 0xf345904b358da2 0x2a6e54d893c9643 0x1efc59bc00d1061 0x28c2dc834502be) (w 0x113409e829b050a 0x2c8454d87b909d2 0x80404583cd0202 0x2ce60d8885d0a32)) (q (w 0x221259dc6830dbd 0xd145244b3d94ea 0x2e415d85b9025a 0xa6c48a81a90146) (w 0x4b6186842f167a 0x24540518ad90b71 0x113c0968261027a 0x147459d830d127e))) (q (q (w 0xf341d481011642 0x2bcc59c885d0116 0x54c448412d9672 0x101c26788ca90bb) (w 0xd1441e4891880a 0x28c2c585b90592 0x404186885d1122 0x162e28e808b079a)) (q (w 0x162c42ecb170dad 0x162e587812d1642 0x55609c8155089d 0x2c8428e893f0cfd) (w 0x9942c581550752 0x24f20aacb0f025a 0x5560aa812d04ca 0x113c1718a5d0fcd))))) (q (q (q (q (w 0xea428e8b3b127e 0x5545908af304ca 0x8f44d5412d825a 0x112c53085d90ea6) (w 0x202c12341558702 0x1d5233fc09b0b17 0x1e9450a4753915e 0x37401489df15e2)) (q (w 0xb6c1f589190746 0x20dc4cd83c3017a 0x1d4c26a813d0472 0xa61c0824b085e) (w 0x1d5416283a51099 0x1acc1c0867e8747 0x5540144753825a 0x99c13082b70562))) (q (q (w 0x134447b844c8053 0x1acc1c080290746 0x4043a982670a3a 0x4b43594029825a) (w 0xe04132867e82ab 0x23ea014c02902aa 0x23dc226889f0742 0x1acc1c0887b0a32)) (q (w 0xa6587812d0052 0xf020aac34b0db9 0x3c4b843a392ae 0x26c0af88308cff) (w 0x1464274844d0ea7 0x80454d87b90d66 0xa609681b10052 0xe8a3aac03d13c9)))) (q (q (q (w 0x290c1a043a385be 0x1ee618689d48f4b 0x15f2405c0291635 0x1a6c2bec03d0696) (w 0x140c231469b8d5e 0xa1411b82e5120a 0x21360af824688c7 0x28c48a845108c5)) (q (w 0x10dc2eb872d01ca 0x1aa401e86dd0696 0x213413082b1027a 0x202c28e86b30136) (w 0x118e080812d0052 0xe1a43dc09b0d65 0x11441cc8705107a 0xb7c1d188630782))) (q (q (w 0x1464231887b0d66 0x1474014812d085e 0x20c04d869a8747 0x118e28e812d0202) (w 0x2cec48a83ff1225 0xe641f583870582 0x7ec09e80170782 0x10bc44282470b16)) (q (w 0x1284489469b889e 0x1b743aa83011676 0x1a6c13086a9027a 0x40423186b30a32) (w 0xa4227880b025a 0x91a231c51d0746 0xe1a33fc09b0cfe 0x26cc4108497061a)))))) (q (q (q (q (q (w 0x4f404d8b3b030a 0x118c359867f04c2 0xa409683a3089e 0x26c56040299016) (w 0xa409b82650d66 0xf02014c80b025a 0x1464594412d85be 0x23e41e140298052)) (q (w 0xb7c39543a3877a 0x19fe59889fa88c7 0x29c2014c0290ca9 0x10a234dcaaf089a) (w 0x1d640db442983aa 0xd141a08af08eb3 0x21ee2888a109017 0x10a631884290db9))) (q (q (w 0x47c04a8a5d01dd 0x26442648858052 0xdc4878338909b 0x18c421486a908d2) (w 0x2bc457785cd0b56 0x112c0d88b0f0f72 0x10bc42686b30d62 0x2c9c28c80290a3a)) (q (w 0x298c21447b9910a 0x2c9c28c84298dba 0x1ee628e87b9110a 0x1ac404c883710f5) (w 0x10bc3dc83c5164a 0x2c6c42e85190052 0x21360af89d68f73 0x129c252832900c5)))) (q (q (q (w 0x129604a88d880c7 0xa43dc84a78246 0x19fe225867e8f73 0x25407580b7161d) (w 0x10a208fc029023e 0x10a6593842f0d62 0x217243dc2b70f71 0x1ee413282670cfe)) (q (w 0xe044f4467f8a3a 0x3ac07780c1110b 0x19fc28e84290132 0x99c014811f10f6) (w 0x2c6c01484a70f72 0x18bc01b86a68183 0x10a60d78a6c823f 0x18720d7c1af0659))) (q (q (w 0x40c2c4432d8362 0x16260818ac4894f 0x211a30ec44b09a1 0x2afc01440fb81f6) (w 0x19fc05d8af28cff 0x1ee605d8ab48cff 0x19fe014867f0181 0xa433f82010dfd)) (q (w 0x444d140298182 0xa436340c193d2 0x2e445940298a3e 0x1bfe548864e8cff) (w 0x2782423c3d10dc1 0x3d431f487b8b5e 0xd3c4f048918caa 0x23e614d8a58915f))))) (q (q (q (q (w 0x47e317811f115d 0x19ea487c15b14c1 0x29aa33bc6770796 0x1eba48ac29b030e) (w 0x18c43548a5b006a 0x19324d1c6b30caa 0x4460888627163a 0x1c624eac37d0e31)) (q (w 0x20261c08809103e 0x1a12508c34b10a9 0x103c35e46778cee 0xa6014865a881f) (w 0xade15c82b715b5 0x24540c38a870575 0xa422782b71676 0x60409e42b78a3a))) (q (q (w 0xad45258b3a8573 0x296215bc029056e 0xadc49e82b10d36 0xdb40fd878e856f) (w 0x2b2a34dc15b0482 0xad41588a590302 0xac601482b70d36 0x7f409e42b79636)) (q (w 0x90234dc1e303ba 0xa415b869b02b2 0x278215bc02915b6 0x1ac44d1469b8696) (w 0xe045874915965e 0x247c28f891513d2 0x10c028804d06d6 0xa415a8159038e)))) (q (q (q (w 0x1c32158c2b70562 0x133c23488f70d62 0x9245978af10e86 0x10c02680510022) (w 0x71c125851f06d6 0x70c52c818308a2 0xac448782b502b6 0x147415b82650052)) (q (w 0xa628f86c70dc2 0x1912132c25f0f59 0x188a158c1010232 0x46433942b5822e) (w 0x1c360be89ca856f 0x1b42487c289050a 0x102444749158a0e 0x223e203840506ea))) (q (q (w 0x1a3633985110d19 0x1aca4a6c94d0965 0x268e1e283cb077a 0x272e0f3814d0385) (w 0xcf2345c68b0d11 0x1024200433d8fba 0xf43544a1586ea 0x109252cc6551493)) (q (w 0x24dc41e4a6b8c06 0x88411f4a6d861a 0x7240b982b89523 0xc2c4914a9b838e) (w 0x9145458206957f 0x12142818139026e 0x26cc1c38820840f 0x1cf40e9876e848b))))))))) (q (q (q (q (q (q (q (q (w 0x1dbe1bd87708a07 0x1922545c307103d 0x20a44654649811a 0x2362414c603113e) (w 0x25c07548d9812e 0x42c08a8618958b 0x26fe4df86e29597 0x3c2476c09711d9)) (q (w 0x2b6e04b8ad9809e 0x197a58bc7fb0cbd 0x19144f986911542 0x4400683c0963b) (w 0x40c07c86189643 0x2cc601a86308c33 0x76c0448253125d 0x4ac09486730c42))) (q (q (w 0x2a7c326412b81e6 0x404325492f965e 0x18dc07a86448c97 0x267e12d899e953f) (w 0x112c19586030855 0x22437746039202 0xb0c2124b2f9576 0x4543134b398582)) (q (w 0xcac5354b3d8232 0x2a9a480c9010896 0x1892535c1010112 0x189634486470206) (w 0x2cfe34780ff0c99 0x1df40714b418562 0x247604d891c9687 0xad659e82b50d1d)))) (q (q (q (w 0x112c16c899d05b9 0x2cf64b382ae85b3 0x18ca58fc34b163d 0x1045654b458216) (w 0x2d125a3c09701de 0x109a54fca9f01fe 0xe6c453443d887a 0x205e40b8830914f)) (q (w 0x1d625a2c3c504c9 0x2ac01e8b4982fa 0x2d1447686550926 0x1b8434c86cf03a6) (w 0x146c36e86a90c7e 0xc84587879b0cb6 0x180c453842b0656 0x2ae21e84271622))) (q (q (w 0x1a62215cb470d31 0x2a7a301c63f01f2 0x1afc21e80ab0856 0x19b2055c4270a3e) (w 0x51430f442b84a6 0x145c055443d8c52 0x7fc15c40ab884e 0x25fa15cc287050a)) (q (w 0xadc33d442782ba 0x229e1728748856f 0x2bd2476c2a10279 0x23f4460497f82a2) (w 0x1a2435286610232 0x2d44af48fd8d3e 0x2d1605a8a1895eb 0x26525a5c1cb132d))))) (q (q (q (q (w 0x61c1418719099e 0xa242678718969b 0x207c5a680d3138e 0x61c05584230a36) (w 0xc843cd40d39622 0xe7c38c4b4d8656 0x2d34212839b8736 0x34e5878b1101a6)) (q (w 0x112c4148a7305b1 0x1f3e12a87ce85b3 0x6e401e875d0ca9 0x74c0a287cf0ae6) (w 0x1b3c33886e114c6 0x196c36e86a90d32 0x34c28d82d9161e 0xb6628f80ab1622))) (q (q (w 0xb64539891d12f1 0x41c29c42d98156 0x2c8457a8655007a 0xfac3548719099e) (w 0x19c4370814504aa 0x5f434c86cf0d8e 0xcac1908493091e 0x2c3c055839b084a)) (q (w 0x2404069865b1672 0x147429ccb1105b2 0x19c453586548ebb 0x102436e86a90d8e) (w 0x2b7432d82d90eba 0x34c0558b0f0a72 0x26c1f588168157 0xb640558b390736)))) (q (q (q (w 0x34e28b80ab961e 0xb6636581450cd9 0x19c408c8253160d 0x1aa434c83eb8d8e) (w 0x2d3432d85150dba 0x10940558409161e 0x14640698b110736 0x158c51b45398156)) (q (w 0x2a6404d87368ac7 0x10941908b0f0942 0x2c4406980ab0736 0x1df457e40ab8a72) (w 0xd40ed87b481a7 0x10960798b468643 0x43e319810f0c35 0x2ada29ccb4b055d))) (q (q (w 0x186408746338dda 0x8f400681c8821f 0x1cde0068a1e8c33 0x192652886490c81) (w 0x18c22cdc59b0759 0xf43d7475d806e 0x1f3e07e86228efb 0x1eda3bfc77f0765)) (q (w 0xd40734817828a 0x240601980e69053 0x20a2060c00d0181 0x23242eb4a1f8e5a) (w 0xd40ed875e9193 0x2bd63b2843694a3 0x3921b6c36d0cb5 0x26c4b04b398dda)))))) (q (q (q (q (q (w 0x27be3d489ee968f 0x29ea5a6c0a901c9 0x2ba40734a7b8172 0x16625a7c03315d3) (w 0x26b21cac39500d6 0x6dc037802502c6 0x14dc07380e50372 0x1f024d6c2110e5a)) (q (w 0x5ac2394b5195ea 0xabc4d682ac88e7 0x1ac07149ad8b2a 0x6e2035c085013e) (w 0x14dc5864a47948e 0x16406e4b0d8b2a 0x376194849280b3 0x196c5a9c1870fe5))) (q (q (w 0x2bd61a58af496ab 0x232a5abc72d01cd 0x17dc5564b5987f6 0xbcc41e4b5b8aa2) (w 0x75437542f785ee 0x2d7605d84048dd7 0x24f456682251535 0x2d863c183ae96bf)) (q (w 0x91a3e1c7c30685 0x56c2334b6382b2 0x6b60d6849296cb 0x3c25b3c77b0761) (w 0x259c58b4b6986d6 0x287e50f85b0962f 0x2dae04480ff0ef1 0x14e2597c0ff165d)))) (q (q (q (w 0x5dc23f4b6d830e 0x2c5658a868888ff 0x2dbe1e8808b075d 0x196a5b8c0ff1091) (w 0x108c06b4b7396da 0x108e37e80e481af 0x1bf609c813b03dd 0x7760c081dd132d)) (q (w 0x74c39e803d12e5 0x2dd60e98b6a92e7 0x14a25bbc3530869 0xd2c21b420d841a) (w 0x2dee0ae8aea96f3 0x235a0b4c16911a5 0xf242d048d39232 0xf3421b45a1878e))) (q (q (w 0xddc2d4802291af 0x1e0c03983ad057a 0x1734288850f0b56 0x1f42011c2cf086e) (w 0x27c0b38197042e 0x1ce05082af00d6 0x4f20b3c0bd0805 0x70c5028217834a)) (q (w 0x99c01442218442 0xdde28c8028857b 0xa60ac88950051 0x16342a787391179) (w 0x70c11081cb055e 0x40c02886a50496 0x10c316804d0ca2 0x2d8c0fd81591536))))) (q (q (q (q (w 0x2452014c0290d2a 0x20c436c8029030e 0xa60ac824902b2 0xa2039c0730555) (w 0x5cc1b54221812a 0xa22d4c13d0052 0xdd4462462d801a 0x1f3436c80a316be)) (q (w 0x19441e880ff0a0e 0x1b4440380950d5e 0x98434a862d0e62 0x8e411d86db0b52) (w 0xaaa130ca990052 0x28c07f85a98dde 0xa0c14486510516 0x8e412580830442))) (q (q (w 0x1a5413081810052 0xa6c413422184ce 0x9840c082830442 0x904110c0290472) (w 0x986014861902b2 0x8845828013122d 0x9840c386d10052 0x88605186ee8053)) (q (w 0x98634282550ce5 0x38a133c1d30369 0x28c1ba82c90efe 0x18b620284010686) (w 0x19463ac82730fad 0x9e4357cb390559 0x1b4601e865104e2 0xcc1a9861301c9)))) (q (q (q (w 0x1b660e986d08c27 0x1b9a377c40914d5 0x26b42eb4739861a 0xf40e98a370fa3) (w 0x225612989ea900f 0x1fa245ec3d104c9 0x3fc49447e984aa 0x2343f648c584a6)) (q (w 0xa0c0518b48922b 0x18cc0724917921e 0x243c48b80a30516 0x13242ea463383a6) (w 0x11ac2f049178986 0x16602d805893d7 0x8ca35ac4350d69 0x2c160448a6b84a6))) (q (q (w 0x251a480c1031201 0x18fa3bfc0930efe 0x101a59cc6c7021a 0x18c23ecc4050fb2) (w 0x2d7e0e581d100ce 0x29425bec9e10d51 0x78409e4a518206 0x7ec4e581c316ff)) (q (w 0x193c08086c083f7 0x1acc52d877c9703 0xcc43638655165a 0x1ab41f786c08efb) (w 0x1aa2356c6b70c9e 0x1b743f383cd0afa 0x1acc15886551676 0x20c10085190a2a))))))) (q (q (q (q (q (q (w 0x5404d823914ba 0x2cea35bc6c7012a 0x80435b865b0e62 0x8e611c8a5d047a) (w 0x2bca11ec52d0b41 0x37211cc2010472 0x145c11c40dd863e 0x1b740e986988473)) (q (w 0x1ade4f886a48b43 0x1ea657e87a91551 0x27c65788a670d85 0x18a2533c4b30db9) (w 0x2bc6348864f094e 0x1952248c1870921 0x2d36343863f169a 0x11ca5c1c7410cf5))) (q (q (w 0x1f3409e447385d6 0x2341d84b8582de 0x25925c4c3cd170f 0x252c44c4965830e) (w 0xc7c1a048998ee2 0x5c4004b8b8686 0x8e611c82469003 0x119400684b70f7d)) (q (w 0x2e360af82e31062 0x236e07988db0e8d 0x3cc46d84a50561 0x5c00a8830971f) (w 0x10dc464873a9723 0xd0c1a2848d1193 0x26c00686b10682 0x2e4e5c8893d0496)))) (q (q (q (w 0x1acc24683cb1191 0x20044b88343068a 0x1a645c98249001e 0x92c10086e1171e) (w 0x2b445c6844d127a 0x1aa43638b910a2a 0x1212464c3770a36 0x1d14232884b09fe)) (q (w 0x2b4622685f88e8b 0x2a642904b8d927a 0x1cec14480bf0542 0x2e343f38ae3091a) (w 0x341a083430e8a 0x804009809b012a 0x1ad254ccb91127a 0x164c2e2876307f2))) (q (q (w 0x3cc1fa83750b1a 0x13ec3f18699159a 0xa8429080bf145e 0xa2450180a3027a) (w 0x24f4125848d0e76 0xc040ac865b02a6 0x804124800f0fce 0x2e341a285f91722)) (q (w 0x3c0af88010686 0x24f41008a990492 0x23b405f44fb9722 0x80412487e302a6) (w 0x240437486528d6b 0x153c3dd86310dba 0xcb4154858d0b22 0x196c57886990cb6))))) (q (q (q (q (w 0x1ad404180950e6e 0x1cec1448a030516 0x8043f3844b091a 0x164649e824b1722) (w 0x16445c6815f0e89 0xd0c3a583450886 0x145c5c882010682 0x13ee49e84fb0bf2)) (q (w 0x1aa22c8c00f166d 0x23241bb859109f6 0x1ad607f864689f7 0x24e4419819f1709) (w 0x1ba610082430492 0xd0213fc27f132d 0xc1c1a1473786b2 0x20823a2c05105c2))) (q (q (w 0x18ca400c09b06f6 0xf2c2194633807a 0x23b601e89ac9193 0x244211cc2390481) (w 0x1344e94901859e 0x248448e49118176 0x9a411c4939858e 0x11ac25f49d382a6)) (q (w 0x23b42fd44bf8e1e 0xb5c02287368bf7 0x1cde49e8b3a8e1f 0x2c4254cc0b91621) (w 0xf42a44acd8176 0xaac47c869895e3 0x3d4424854f0b1a 0x92c32a863f0d66)))) (q (q (q (w 0x25454c828b0e6e 0x1cec41980a30136 0x2b3c09e40f59676 0x4ba47cc5910316) (w 0x18c402e806106de 0x60432d858907ea 0xabc0e588f90342 0x2cec2c8824b0d32)) (q (w 0x62a1b7c8910caa 0xabc09d81cb038e 0x163415e869906de 0x2e444888490a9e) (w 0x92c58886550d66 0x3d439b823b0106 0x1c04d8b3b0b22 0x209a07ac0a3012a))) (q (q (w 0x2a6c2da42bd86ee 0x2cec2c880f50f9a 0x163207ac7370476 0x57c568423b96c2) (w 0x2cec07a88310e6e 0x19cc287869281eb 0x7c063800286df 0x39c035809f04e6)) (q (w 0x165439685470556 0x3fc42283af0b86 0x3d442e40c78116 0x1884287862a81eb) (w 0x18d4287863a8ce7 0x191407b86228c6b 0x2c6207bc10f0c6e 0x3cc14287b90172)))))) (q (q (q (q (q (w 0x18de28f885d1622 0x147c31b829d1671 0x2acc435429d90ba 0x18dc07f86548c6f) (w 0x1a64085863f0172 0xa74588885d01e6 0x127e0c2849e853b 0x225206bc12901ad)) (q (w 0xa0430c463b81fe 0xfbe08083ee8c33 0x201a387c2c30e1d 0x7543094737820e) (w 0x1ab65c086ac8c27 0x81a190c1030641 0x744357420785f6 0xb9422642fb8066))) (q (q (w 0x20c1c089ab0786 0x2cec44380e30d66 0x14431646af853a 0x296c19e85a10cb6) (w 0xffc1fe83b30592 0x113426b839d06ea 0x15442de829d1676 0x24c58880a30d5e)) (q (w 0x2bb2316c0f50ce2 0x18c40e381db0022 0x114c0e5815d084e 0x196c28a85a0900f) (w 0x18b634c862d100e 0x7e41e2806d013d 0x1574359857b11f6 0x65c14981610c5a)))) (q (q (q (w 0x2c140448231055e 0x2cec25e82531576 0x18fc34c826d053a 0x15442fb85430172) (w 0x19c4357854f0b1a 0x2c44051885d01ea 0x13541e2871c8a87 0x522316c38111f6)) (q (w 0xf3c22a816903a6 0xe4403c89e70766 0x15ec2ff856703f2 0x16dc0b0855d0ab2) (w 0x18b43598093155a 0xabc15581970526 0x16342a186e104aa 0x153c38085f70b7a))) (q (q (w 0x18fc33886af0aa2 0x2cec25e80f50d32 0x2e4051826d053a 0x1f7a03ccb1110ba) (w 0xebc1ba84d509b2 0x1c0459d86e1108e 0x28c35785510b7a 0x1e428c8b110126)) (q (w 0xebc42184f28293 0xa14461840282c3 0x2c4442e8b3b09aa 0x22941078074832f) (w 0x251c00f825b0baa 0x170c3968587110e 0x1b840cb837516de 0x9b414e8b3b097a))))) (q (q (q (q (w 0x3d4338814910ba 0x7e628c8698832f 0x3d4338819704a6 0x150e1d48b2c8723) (w 0x150e2a185170d8d 0x65c1c882ab03f1 0x524142828b053a 0xe4642e80f50ce2)) (q (w 0x1576001801f128d 0x16d22a1c543032d 0x196a213c85d084e 0x5242134567807a) (w 0x71a213c0f50ce2 0x28ec526897f0022 0x1a640ea8b328af7 0x15ec32d84a7169e))) (q (q (w 0x1aa22bdc17d027a 0x129c528865b09c2 0xa6428a86990dba 0xa7421386310af6) (w 0x67c14581970126 0x19c40a48289050a 0x28da213c85d01ea 0x29dc1e4803f1612)) (q (w 0x221c4f3801f014a 0x1b1c2a787830ec6 0x1542c685930a2e 0x7c4156875f0362) (w 0xdd431f86dd0dfa 0x24ec14f85150d32 0x217459d81390532 0x72c0cf828b0126)))) (q (q (q (w 0x1b7452886a8807f 0x79c34c863105c6 0x2960f181e512fe 0x3d433881490b69) (w 0x29409e41e390ba 0x67c1458093007e 0x29616a897e807f 0xa74213803f03c5)) (q (w 0x5241448285032e 0xfe42e80f50ce2 0x279a0a4c5950721 0xdd40a485c30a86) (w 0x2cec01f844d09ae 0x217201fc0f50ce2 0xd43bf41498b6a 0x1445674197859e))) (q (q (w 0x229c4ac81c683c7 0x14640ae89e911f6 0x26ac22683810a3a 0x5260a48b3b1622) (w 0x1b843fd89fd0d8d 0x26fc1e28921103e 0x206c2018409074a 0x1134338829d00f2)) (q (w 0xe0426a84d91356 0x3d401f86b31622 0x146437040799676 0xf142a887010fbe) (w 0x52405188fb0d5e 0xe0426a84d900f2 0x2c4459d803f0d66 0x16d201fc0f50ce2)))))))) (q (q (q (q (q (q (q (w 0xfc32a80bb1436 0xaaa03cc85d1622 0x23434c82530476 0xb1c052813c8293) (w 0x24ec3e283a5089a 0x1f6c26b84d51036 0x21440cf818b1676 0xfc32a80bb0512)) (q (w 0x522052c85d1622 0x146428b86c7165a 0xa7405283750516 0xfc32a88510ce2) (w 0x1e4359885d1622 0x211c0a440a581ea 0x1f6c46184d48293 0x195442e88511676))) (q (q (w 0x62e0528b11007e 0xfc32a80bb0b69 0x2da20cfc85d1622 0x52402682990f1e) (w 0x2940c58375033e 0x214414580790d66 0x19c401f86550176 0xa7407a885d1622)) (q (w 0x1e61e880c6807f 0x13840bb80510f49 0x39a052c2e30e92 0x7340b440c793de) (w 0x23220c5c25d0293 0x24c542419f8eca 0xa760d98aac8477 0xb560e880330eb1)))) (q (q (q (w 0x26721c8c3591331 0x26f44e482df08c6 0x3d410086b8884f 0x129e598865481eb) (w 0xdc32a81230c61 0x296c22b44d7807a 0xf3443744578bba 0x71654381c489c3)) (q (w 0x1b1c37087d50ce1 0x15ee12f86848a87 0xac22dacafb0cb5 0x146459f42b18a32) (w 0x60c4cb42b18562 0x16de0b6888c8307 0x1d2181c3030d7d 0x98432e420b8416))) (q (q (w 0x277c196875884c3 0x17fe04480d28bab 0x1932316cb490925 0x96c42d46af9586) (w 0x1c763d886868d73 0x1d9636781450ce1 0xeb23d2c1e716fd 0x9543f747db859e)) (q (w 0x206e08e84a4900f 0xe162028385080d 0xc343b8876b0fc9 0x5c398476b907a) (w 0x210e59186a48fcb 0x211633480930c9d 0x166a423c08d1139 0x10c22cdc6cf14b6))))) (q (q (q (q (w 0x134242dc433163e 0x216c344488d96b2 0x17344208119079a 0x1b1c446844708ae) (w 0x145420485190a2e 0xbe441e86cf08d2 0x2a9435982f510ba 0x13dc23d8b0f1636)) (q (w 0x115e08c869885eb 0x223634a834b0d11 0x296c35983e30dc5 0x2c3c58d82c90e0e) (w 0x115c21a489590ba 0xd2c19c85ab0b9a 0x195244ec6c70dba 0x2c3c079810710d6))) (q (q (w 0x195411680e2820f 0x6cc05180b7055e 0x111c265845d080e 0x177432b83011196) (w 0x17342ca872d0b56 0x1a640838a370bae 0x217458784090dba 0x1e3442041b38062)) (q (w 0x26fc35984571712 0x10b444e81b30d9e 0x141428c85170d8e 0x2c3c28a84091636) (w 0xbd444a82c30582 0x55442341b38d52 0xf9c1f186c70d66 0x225428a84090366)))) (q (q (q (w 0xcea0aac6a905ea 0x101c07883010062 0x22c1ba8655016e 0x1e0c1d883ad0106) (w 0x216c35985cd0b56 0xddc58783c507c6 0x1334455845c8367 0x195c18088cb088e)) (q (w 0x10d42e685ab0bba 0x1b7434c834b020e 0x217428a84091636 0x23c2083c03106ee) (w 0x227408386cf0896 0x1b1c21681b30a0a 0x217428a84091636 0xbd444a82c30582))) (q (q (w 0x55433883770d52 0x1d1c0468768820f 0x297438783450ce2 0x28c05b865510f2) (w 0x132c35985190fea 0x233c16986e70a0a 0x10b4083830d05ee 0xb0c17a85170d8e)) (q (w 0x14542048b1b0582 0x2f2083c85d161e 0x226c09c820313ae 0xe9428284d50902) (w 0x112c16387d906fe 0x55618688cb1232 0x5560aa8327112d 0xc340aa86e510f1)))))) (q (q (q (q (q (w 0x217458785151636 0x16841484155820e 0x84c29341b38d32 0xec06680690a46) (w 0x19545a680a901c6 0x17ac33840698c7e 0x1534155806904a6 0x75c2eb85950e5a)) (q (w 0xa4432d8a3703b2 0x1a640d981130e3a 0x102448c863f0a32 0x1b741a58107161e) (w 0x55435486c70a2a 0x2a5435440698d0e 0x164c3b18a37086a 0x1a64089871d0556))) (q (q (w 0x1b7442e84090a32 0x1b1c48c863f0a2a 0x2c3c41580690496 0x1b1c28c845680d3) (w 0x33607286548153 0x14aa089c031008e 0x3943b4803b010a 0xec43686548077)) (q (w 0x76409a86310226 0x9cc146828f03b6 0x2c1c15582af0cb6 0x16541a5824b161e) (w 0x7e451b85d70e5a 0x10b436386dd0152 0xb0c16085150812 0xee3548069020e)))) (q (q (q (w 0xb2452d86e30d65 0x145c01d4085961e 0x2bc1a8823c8077 0x39421a8433015a) (w 0x16342c9854f0ec6 0x76c02586308227 0x12e39e82af0cb6 0x27b44208ae50b99)) (q (w 0x1a641bb86710c92 0x92c06f81130096 0x1952025c6b30062 0x1b1c054804b009e) (w 0xbdc37382d30a2e 0x1a4083803b061a 0x217458784091636 0xee34385150dba))) (q (q (w 0x1f6a025c34b0d01 0x1b3a034c8b511be 0x16ac3c180691262 0x2c6c3548b790b9a) (w 0xf1442e8b0f0076 0x115c28a86dd09fa 0x1a628b85190d8e 0x1a417b894107d1)) (q (w 0xea442e8b0f0a2e 0x1c9c185892080d3 0xec58d80690d66 0x1b72034c85d161e) (w 0x115c27040a98a2a 0x1b74363834b020f 0x1acc28a85190a2e 0xc0458d806911f6))))) (q (q (q (q (w 0x2c3c42e830d0d52 0x1a458d844b010a 0x44e587885d061a 0xc343548301020d) (w 0x41e3638b0f10ba 0x1acc52d847b1129 0x2c6c587806911f6 0x1b1c1a5810682ab)) (q (w 0x1454083c5170dba 0x269c163837702aa 0x23ec359811309c6 0x1aa41858b1b00d2) (w 0x44e587885d061a 0x1acc28a8519020d 0x554354806911f6 0x2c6c089837f058e))) (q (q (w 0x2c3c42e830d0616 0x2a61a580a8820f 0x18fc1d6810d10a5 0x101420080b706ea) (w 0xf34587892d0caa 0x2a454986a88227 0x1acc3638113068a 0x2c3c42e806911f6)) (q (w 0x145c0838b1b0076 0x248c0ae84668153 0x112c38384750e36 0x24bc42c86548227) (w 0xd141ac8031009e 0x44c042883d0686 0x101420080a306fe 0x1b1c1e682c9020e)))) (q (q (q (w 0x23ec35980a90a2e 0xec587885d00d2 0x1264316403b9636 0x1954082861303aa) (w 0x18c4028804f0cb6 0xd6401886c70dba 0x20f41a1876b067a 0x1692034c85d161e)) (q (w 0xada042c3350632 0x2a634681190e82 0xeb44f38a271089 0x4161d686ff075e) (w 0x1aca083c03b0e29 0x44e1e283cb11f6 0x55616780930bc1 0x1a220d9c1f3007d))) (q (q (w 0x68439d41d78d6a 0x7fc01f41a18356 0x58c22c41d99676 0x146c3a3416b82d6) (w 0x2ddc06480568427 0x15e1a9853d0ec6 0x154a064c10b0c71 0x20a41a6803510f6)) (q (w 0xa3600b87c2847b 0x1eba147c2ed0729 0xd841964291879a 0xa6458942b786c6) (w 0xbd614c899085a7 0xbde22f84fd12ad 0x3621a8c51b1681 0x2dc31b40d9844e))))))) (q (q (q (q (q (q (w 0xd6604a8ad8844f 0x2bca1d2c3770d31 0x2cea1f3c33109f6 0x2cea1f4c33109f6) (w 0x115e19884fb0e66 0x117e0e880331359 0x18c21acc0bb06b1 0x113c24b817d05aa)) (q (w 0x1e1216ac0a30cb6 0x12dc0068a5d147a 0xb8c4a9884b0fce 0x11d6186887902be) (w 0xe1405c810f05a9 0xfa423a8655061a 0xcc427d83a508ae 0x276c24b410f86b2))) (q (q (w 0xe142278017002a 0x13ec18684750fce 0x13ec59d80450662 0x2202087c10f0662) (w 0x13fc11c42d58496 0x43e08783e686b3 0x2bca1f3c37711b5 0x5ec53a40f581ea)) (q (w 0x194a0bdc2470492 0x6bc24743e981fe 0x43c01d41af92b6 0x11d6006852488af) (w 0x297412287e71675 0x26c198803b09f6 0x2d1c280845705c2 0x1f44219424588ae)))) (q (q (q (w 0x9e413882fa88af 0x194a17dc65104f3 0x1d8c46486850ca2 0x194a240c1b70aee) (w 0x9e6317868504f2 0x1e5c22b82710c85 0x9e624082790796 0x193431382fb0cf5)) (q (w 0x115e442897085f7 0xcc459d84fb10b9 0x1f9c16a82aa8903 0x1c742eb804f0b2a) (w 0x102420e8435017a 0x1b1c58d837f0e46 0x24dc400810f074a 0xd941ae83e70fba))) (q (q (w 0x21fc1868879068a 0x2bcc27d8b0e85ab 0xb56240833105aa 0x2cec01f820110b9) (w 0xf9e3f9865a86bb 0x97c1e887030e79 0xe1c41f8520883b 0xb8441089b309f6)) (q (w 0xddc198810f0136 0x26c22b4481848a 0x102446e806888af 0x40c17d82790f7a) (w 0x196432a865b0ed6 0x13c02880110c62 0xc3458d8031008a 0x1482034cb0f1526))))) (q (q (q (q (w 0xe9435980691132 0xddc1228b1b08ae 0xd7416a8481161e 0xdfc458852080d3) (w 0x120458d8b0f00d2 0xd7416a824506ee 0x9e61008ae280d3 0x12ea16ac6ab1175)) (q (w 0x70a17dc3270656 0xc9e0ac818103c2 0x115e4b489a11309 0x20721b5c36b0cb5) (w 0xa1c38e44818272 0x12e423044cd8516 0x13860ae89c9038e 0x273a27fc7311621))) (q (q (w 0x76c47045018026 0x27240ae88928a47 0xabc14e89468a4b 0xa762ca872d0b0e) (w 0x3c229ec5c313cd 0x1536026815913ba 0x1a4a2f0caf50e79 0x2752309c62b03b6)) (q (w 0x13c23143dd87ba 0x16dc10d819c8c57 0x18b60de85eb0492 0x1e3c0e282f5089d) (w 0x7160c387eb03d6 0x18be33387170d89 0x17fa1f4c3e90d2d 0x7cc49445ff84b6)))) (q (q (q (w 0x2542a6463784b6 0x2cec3fa8af28ca3 0x1a360278a548cb3 0x1bac3ac80570aed) (w 0x21ca02bc03303aa 0x1a4e044893304b6 0x2d4235ac08915f9 0x1b8e08c825f07b2)) (q (w 0xec2372c0150fcd 0x228a375c2cf0796 0x101c20183010812 0x4c00687308dff) (w 0x1c3e12d82328e07 0xce238ac3d1170d 0x7c05943ab8756 0x15e610d85788167))) (q (q (w 0x16063a882550b01 0xc3417080510685 0x1d0627e89588e67 0x17341d88951086d) (w 0x1d462a8854f0b7a 0x5b60bb816d08c9 0x2a5a0bbc15d14f9 0x70c5448283034a)) (q (w 0x1574071476b82b6 0x153604c854c8abb 0x16c23c2cb2101e1 0x3ac45f80f3161a) (w 0xe1c38c478d8132 0x1f464ff86de8f1f 0x1b7a3f9c0f311b1 0x233447d47f59356)))))) (q (q (q (q (q (w 0x207646c8b269003 0x208630f80350cc1 0x1b04361846b0c5d 0x6e2317c6c513b2) (w 0x17dc0a08aad02ca 0x5962a985750aa2 0x1b7436781d51541 0x239407840338066)) (q (w 0xcfe1b0833e83ab 0x1b0e0558aa51055 0xc8201ac035115d 0x69447148298116) (w 0x3fc30d41a7834e 0x296c445461b822a 0x20fe36786b30dc2 0x139e2ec84e70c39))) (q (q (w 0x1b7a3cfc79f0dbd 0x7f436f43818702 0x7fe0ff86de83fb 0x1b7a269c4d30dbd) (w 0x135436f44d189a2 0x112e22586de89ab 0x1b7a228c4bd08a1 0x132c36f44cf899e)) (q (w 0x81625e82048997 0x1b7a1c3c4bd070d 0xdfc36f437d86fa 0xe2625e838886ff) (w 0x1b7a100c2010dbd 0x12f422748039006 0x20ee41d86de889f 0x1b7a420c89f0dbd)))) (q (q (q (w 0x176436f48319062 0x1c1e38386de8bb3 0x1b7a1cec39d0dbd 0x12f44864845927a) (w 0x1c9639286de908f 0xf921d0c3a10dbd 0x12f449f43e5897a 0x87e10f86de90a7)) (q (w 0x1b7a42dc4bd123d 0x139436f471b8e36 0x21b625e89b889cb 0x1b7a439c8cd0dbd) (w 0x29c436f487993f6 0x13a627486de90f7 0x1b7a43fc9310dbd 0x1cec36f489391f6))) (q (q (w 0x22564d386de8e77 0x1b7a44bcab10dbd 0x20dc36f4899955e 0xbc617886de906f) (w 0x1b7a44dc99b0dbd 0x2b8c36f45f98bf2 0x227e4b586de913b 0x2c6a30ec61d0dbd)) (q (w 0x202436f48a3897a 0x30625e80c09013 0x1b7a103c4bd040d 0x1d4c36f40ab8156) (w 0x1c9e39386de8ea7 0x1b7a15cc2b90dbd 0x20cc36f48a7937e 0x22ae25e892a9067))))) (q (q (q (q (w 0x1b7a457ca010dbd 0x1ba436f44fb89f6 0x22c625e89068dd3 0x2bca45dc4bd12a9) (w 0x164436f48bf897a 0x230e5c886de8b23 0xe12271c4e30dbd 0x44c36f4385897a)) (q (w 0x6860d086de8227 0x1b7a169c2d30dbd 0x12f432c42f585ea 0xf761ee86de8cb3) (w 0x1b7a13cc2790dbd 0x12f43c74885910a 0x1e3e40086de897b 0x1b7a361c6c30dbd))) (q (q (w 0xddc09844e789ce 0x2ec02684fe8dbf 0x133c14148019432 0x2c441458995119b) (w 0x263c36386990f2e 0x3cc0e581bd00b6 0x113414084d280b7 0x4c402d87eb132e)) (q (w 0x20341e284f91176 0x20040ae8017133a 0x2ec5a28517145e 0x13404b80ef1432) (w 0x14e412a86e080b7 0x10cc2eb8595030e 0x3cc3638b110d32 0xf142a6867100b6)))) (q (q (q (w 0x13404b80ef0882 0x5c4ce8a190176 0x5c4ce8441145e 0x3bc50c80bb168a) (w 0x1b1202dc04d012e 0x16c27f41bd881e 0x16e0268a190176 0x16c4b28acd1431)) (q (w 0x16e026809701de 0x1f12207cb290d8d 0x1d8c21b44f98702 0x15363c480e889ff) (w 0x11ce2588473095d 0x2c5a257c34b10dd 0xf3442b4127824e 0xc2c53c478995fe))) (q (q (w 0x20062258ad28f2f 0x2d020dec1bd0c79 0xbcc4dd463d8a3a 0x32608c80c885e7) (w 0x3260648a5f0d1d 0x134a31cc1090c71 0x1c5a244c2810912 0x197c348871788d6)) (q (w 0x210242bc6950d2e 0xf861d0838107c2 0x7222bfc57f1191 0x1a7a46dc04d02ba) (w 0x95415548dd948a 0x1a0c0c388da91bf 0x1c7434c48f98cb6 0x67e0cf88de91f7)))))))))) (q (q (q (q (q (q (w 0x28e2483c19502fd 0x1f241d7490d8836 0x1f3e30d87ce923f 0xb1a491c3130685) (w 0x2e2c228884b06fe 0x3423387e708ea 0x19c401986309257 0x276034809c8067)) (q (w 0x24c604e837d0721 0x24bc04180330ca9 0x4c3e889310cb6 0x1ca41be83b70fba) (w 0xce04e83b500d2 0x22fc0198703161d 0xed608086428067 0xedc019800d0fcd))) (q (q (w 0x1a0c1c04033813a 0xcc5888033013a 0x190e3b783408067 0x190c1a083551245) (w 0xcc04e83b7001a 0x1dbe45f837c8c87 0x343f383410ee2 0xcc04e83b70c86)) (q (w 0x274204ec0970067 0xe24221876107fe 0xede0198053013a 0x12340c3820309d1) (w 0x72441787c30902 0x14c00980150e7e 0xd8c28f85170066 0x1dc41db837f06c2)))) (q (q (q (w 0x1dc41bf8b0e876f 0x1d861bf8b108c87 0x1d94084877910ad 0x2634392863f0c62) (w 0x145c3b0804f002a 0xdf435986430ce2 0xd841b1835b0106 0xcc3b8851f056e)) (q (w 0xe22084c3b70cb6 0xcc55a80970176 0x42445184430212 0x281a084c06908ea) (w 0x42436342b787f6 0xdf60a2877886c7 0x19c42e6878311a1 0x541a0834511ae))) (q (q (w 0xd8c04e86b3009e 0x276034803306ea 0xc4a1b1c25b123d 0x24ac23383890896) (w 0x2e2c1a180970026 0xc4e019804f002a 0x28bc3de8869161d 0x1ac43fd84310a3a)) (q (w 0x116412584690a0a 0x161c39085cd0466 0x23442e185bf0f06 0xd1436781450d8e) (w 0x1f9c0e483830cb6 0x113c226848d0996 0xd0c4b78375088e 0x1af42358362876f))))) (q (q (q (q (w 0x7cc44e43638d76 0x6f41fc43fb8462 0xfec12d8107016a 0x170c2c380a306c6) (w 0x1b3c1d785bb0b8e 0x41e1b285190d62 0x18c405a81170c71 0x3cc0768107161e)) (q (w 0x32443480a8820f 0x20c1c48107056a 0x274338810906ea 0xc0403486b3009e) (w 0x3b2054c033012e 0xc4c1db80a907fe 0x25c23a83430d66 0x20c009804f002a))) (q (q (w 0x19c407981090066 0x2aa019c069013a 0x276162841f070e 0x2a634185c9117d) (w 0x1c3a083c1d910b9 0x13642684109811a 0x27c14780a0837b 0x29fc11c41d98636)) (q (w 0x4b2147c13b04c6 0x2484096c8b90066 0x112c2e4878e8627 0x2044041876886c7) (w 0xe26234882c870f 0xe9a1dbc44b15ad 0xe8421343fb8896 0x25c21d0c44b025a)))) (q (q (q (w 0x2b4c341441f80a2 0x2afc1634427889e 0x132e100803e8863 0x23da268c1250949) (w 0xd141c345058702 0x2ec37443878812 0x171e0f381c68b77 0x4f231cc03110d5)) (q (w 0xa3e147864393a6 0x267416183830bb1 0x146c28b82f70e4a 0x2982161c7d10896) (w 0x112c2548137002e 0xc8c3cf851b05ef 0xe0e28b844b0586 0xb0c28b859d0bb1))) (q (q (w 0xb1417188a88b3b 0xb0e161844b0b3a 0x122c162851b0e35 0xb0e2ce83830586) (w 0x7ba0a8c1510b8d 0x19521c1c861034a 0x19c40e586990c76 0x304002859100ce)) (q (w 0x2b1c05a80b90062 0xe0c09c81370546 0x146c094802b0362 0x238c37e88608183) (w 0x6c4094851b0182 0xf02060c02b058a 0x230c14786b10136 0x19521c1c3c5030a)))))) (q (q (q (w 0x240426a448b8f02 0x4f42f182250b82 0x92409f815308ba 0x1acc167848b0106) (w 0x9e4223844b0d5a 0x3d40c288450402 0x22fc27d83771682 0xf40e587588917)) (q (w 0x122429086550976 0x4f45098705044a 0xf041e181530732 0x122c04d87530492) (w 0x28c5a084fb0706 0x230c422817d0402 0x196c0c288bf051e 0xe0e1bb80f5030e))) (q (w 0x195403287cf0ba9 0x1fdc0048441087e 0x26c28d82490782 0x16440be820100d2) (w 0x61445f88c3108a 0xddc07a81870cb6 0x493 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3320675157441081655306),(17,2312449739784081361135499582332960),(20,1080966727188471920),(25,14161666199),(26,100949475365900790123454481),(29,2039994),(31,1917106),(37,8855274878243026100282),(43,279803767063804708592002768913),(44,66498631664601462463430801),(45,118210050777247),(49,8855504637145870639246),(52,1695927),(53,86448526675474819022315539),(57,53174921293816300060066955866075742218),(58,4206118886174890352650),(60,36573326849134052174659615),(66,6774587279018832520536411041497158),(78,8154429270511809306781),(82,1117024664487059631),(84,132506319429747),(85,995415378846400626),(89,282277532887434866873424109583),(96,37389000043940650892276168560812892207),(99,279803768244540444497489870862),(100,123158188490785),(102,1288116356994252814),(105,195611453197918226425913270294),(106,6936786507619185672332),(107,8301958157414907936913),(108,66497598520821549844570252),(110,129206643695786),(112,36572035410388216220696590),(122,15705260215),(123,864778000343892001),(125,3579078226246335963158),(130,846820507706706249576388157522),(131,1917109),(132,1396182410777255974),(135,117661637238967),(136,1008893188419747873),(137,986354846498824281),(143,55500299371676765250809424672625123375),(147,9150598470542459920441),(149,4564002723181297032928555589623839),(150,127008090284239),(154,222104838832168),(161,13208413748962376736809),(163,886453927976544622506295017512),(164,277330306866150151540777033775),(168,1085494515534733454),(170,257522661221303457866307723295),(176,511841506800300719987525046715560516452374),(178,86743637538542289527496718),(179,8117553796211801309340),(180,33853797224871843798065196),(181,1612345298024603689),(182,127006882013353),(187,1058472918575866001),(189,8597025012095827361942),(193,129204428857517),(197,2454448892348718271449158518186031),(198,1053944579131490446),(203,255041945254986797511415685137),(206,98967926169768),(207,299610809352780439751368302624),(208,842273747243212914),(209,1058470170803519662),(211,66498742309037108775616669),(212,129206173704365),(214,581892876302411263828397621402),(215,8855495625549374685325),(217,1916979),(222,124258907758706),(224,792729753094504593),(226,8671005648673207345294),(234,968389379277144214),(235,927847086958428193),(236,5679304972469131455717317518999562),(238,106115422871725),(241,113811266068649),(252,2039872),(253,72844680538322124993282214),(254,100617462112370),(255,102816485367922),(256,102816619585650),(258,100067639189619),(259,5030631863352923613366808732680307),(261,4206118888923669422090),(262,34456636623030742931537938),(265,1085473073916936225),(266,113652751966364216383438932),(267,103915929870504),(270,103916131229862),(271,8338914727845095194738),(272,1445740694684819478),(275,120407261962397),(276,136355885252797),(284,1121499123901980838),(285,103366957998188231465033759),(286,255044967754003262176997064721),(290,16711803063),(292,557138912068532346436843716634),(296,1842038771873669164),(300,9150666051479267631279),(304,9150449853955188408377),(306,36574175471422335386771488),(307,11142342363015744405542),(316,8338910223695779127410),(319,851283145722814619),(326,1053962173465026702),(327,136901748514988),(328,3579060201952288956430),(331,2250764014361208225820),(334,130869429999517199419834399),(344,136904231338017),(346,123158188392481),(347,121510397894859),(348,6936818041063652671602),(350,136351858483373),(351,216059672625224),(353,1058472921126355058),(357,3579060206902842753046),(361,869297544567668850),(362,67707741649882112420446240),(364,8855473083357954695207),(366,127008761258150),(376,986406529921523826),(377,127008157278374),(378,869297544567799922),(379,614090803779540657958492364914),(381,1085495068377850032),(385,128657490829387),(393,1121523315238363340),(400,34155069282441684479819793),(401,129207784546474),(402,66498484158208914712928410),(403,1085470326815842477),(406,1080969473349263407),(414,1085484072322023622),(415,1085491219147604110),(424,132504037343265),(428,1121524412870746278),(430,1917111),(433,8892389116448727556210),(435,123709286916241),(436,132505379938449),(437,11812397102),(438,1040432681274703918),(439,128655746875456),(443,1581239),(446,31132238179530654429216790),(447,120410819158130),(448,120410953375858),(449,67707889521109118257184923),(450,986405979695562867),(451,547234484875516184432147161114),(452,1693488165703065656),(456,118211728760977),(458,3431436710865887469578),(461,14832820437),(462,124259109585010),(464,1058472920455176306),(465,9150593985088197378198),(466,1499200),(467,8670987648569691291822),(469,100948589850123809736286222),(474,837756398619541537),(475,8855495628301308387442),(477,972895731106103367),(490,12987052816778052313120),(494,136903627808882),(496,8338941751643963318386),(498,9187491979034602586227),(499,93469830922286),(500,1116998271308333089),(501,67706561022219404790210607),(503,53332421566495),(506,11806997106822568337440),(509,71032915284523648158122098),(519,16644833369),(522,3431499767861029175324),(526,36574175475925385258328096),(527,118211392954518),(529,19647110820264355939172366),(530,968361341528580129),(531,126456387985523),(532,15906078861),(533,1080963973643771961),(536,71032730817085660781297838),(542,8486322008206566809616),(549,129208120270962),(551,15436898419),(552,15705333875),(555,71031476294353117611524250),(557,36573843430029008950460454),(559,15975173127648921772049),(561,8523373161384681005198),(569,7464223873909382567510261274902572),(570,13960339607),(575,1117024664621465777),(576,1080969475833340048),(584,1062978719843836079),(586,8670987648569556943002),(590,1085496717511073962),(591,1085496717980688557),(592,1058458625931436205),(593,8892375592454766067885),(594,100616052662417),(595,86871082917903),(598,34156139369260888915304480),(599,34155733468823776722993184),(606,981903480452710515),(607,931039112868091517959456620582),(613,128655411306610),(614,765697708895248445),(615,124808731189362),(616,123707340349585),(617,134155586650226),(618,134154512908402),(619,869283244070526991),(624,132506655146159),(625,1121520566325100658),(626,1121520564580032626),(627,9150643533480057020530),(628,1117016964482875506),(636,8634062633025789968498),(637,102816619053134),(639,1932097572362125344),(640,15503999127),(641,34154552733070276633559054),(642,1040451924875731058),(649,1751962934324183098),(657,34155991687204313848086545),(658,1117024664487215279),(659,213308745809960),(660,34456525915544702910005266),(661,27179237386),(662,27447672842),(663,224853617901608),(664,279805884750272098667825020966),(665,3023169),(666,3514655),(667,3547439),(668,11806704430571753766944),(669,123155771564063),(670,15938383244286520385567),(671,3318037),(673,1693489814367027316),(674,3514649),(675,3547417),(676,14206428078128464511811598),(677,96768164479022),(678,16624574865262352122691598),(679,3383583),(682,9150593972441799458873),(683,26599578134303431016497166),(684,216057524879400),(685,218256548134952),(686,47521726481594169395975817953554907154),(687,3186983),(688,164380478373928),(689,11179235868758369755168),(690,218258695880776),(691,95662813470735),(693,2908499),(696,1288082823433150478),(698,3481903),(700,8523229028602338467990),(701,1116994966531817529),(702,279803768576604364068803043350),(703,11474419802734741610528),(704,36572404390318332344320032),(707,3547447),(708,2398328957001978265617),(709,968389380955103382),(712,102816619290738),(714,3547457),(715,222656742391880),(716,378344154972962826),(717,69520835154827789103456338),(719,11806208973589243494429),(720,131954280636463),(722,6774587278111916776881606179225670),(724,19647258430245742634549270),(725,3383631),(727,3481935),(729,3187027),(730,842268247806033966),(731,100617193595030),(732,29319698112917294823981078),(733,8080516178031087370354),(734,3449175),(736,3514711),(738,3383643),(740,1085496717980950733),(741,34156139261156903793066016),(745,1396163716999208998),(748,9150643533480191475826),(750,3383655),(751,3449191),(752,279803768576604373966018437152),(757,101167352111263),(760,123709756661965),(762,279805883864684250897179738129),(763,3449143),(764,1017916332539568242),(765,111526321737773554688327711),(767,36572920876629999223046175),(768,222109201236019),(769,105563585519647),(771,1896081971361808440),(772,24181431311140196295327758),(775,23879015370781403396653070),(776,8634058125577939419334),(777,8633940996796946661425),(778,136904834941030),(779,13577312604388730871887),(780,6899906540717217112215),(781,86871082803233),(782,1099007517198532722),(786,7600923336367873310753),(789,8523373161384681005215),(790,6752305564330484818070),(791,614090803521236674385374011439),(793,463043376061025054576750100511),(794,128655343976476),(795,6604479344181648809998),(796,986376289995956239),(797,292764215570325518),(798,132506184826913),(801,1121499123834847404),(804,117659959279639),(805,981871586695659553),(808,102816619552927),(811,12322934001327489499206),(812,115462613713011),(817,1117010367546597430),(821,128655344189494),(825,128655343878160),(827,9150593984536695742522),(831,986394433817034909),(833,1917043),(837,8486466157489234174016),(838,1058466322848145562),(841,4464359791307088175130),(845,100949475365906288218857486),(849,128656686399566),(853,123159664599129),(855,8265069173412978876431),(856,136354475982937),(858,10551893424772149936159),(859,8855365002462174257199),(860,36574175471427284128686112),(865,8597196169775274377330),(868,9150639029324163661929),(872,23878683279857277890461727),(873,7600896314764337471503),(874,255044967790932804960025493521),(876,34155069282443334821085215),(879,1008906932650737808),(881,4464548958986394001425),(882,1058466322848080014),(883,113813011112078),(884,842273745968218226),(885,103367622153040725921095702),(886,2629919),(887,66797320934761518516789279),(888,2548015),(889,2629935),(890,1058459725644046478),(891,29319698112935438443741216),(892,2941215),(893,1117019166458298457),(894,1080969475833340078),(895,542281211494560396289652293646),(896,3449209),(897,129205167054999),(899,1058473471284658290),(900,3383599),(901,36573843403009611417452576),(902,57128054056024804384047118),(904,2892063),(905,7084391996402779259034),(906,1540297598853234743),(907,4464621029226292109350),(908,14497276114),(910,102265050898493),(911,36574286084320138245832736),(912,3481959),(913,1058466873409683663),(914,74962256311735308865028210),(915,990912328974811250),(916,118761685909711),(917,977397681265098894),(918,3547423),(919,4021867631414115401768),(920,1058448728514674830),(921,1058466323385409711),(922,11142297321521979711530),(923,34155733486838174628306975),(924,1058466322848489614),(925,846779546565165170),(926,11806425149669892284448),(927,113811266068646),(928,131957033476273),(929,1044962120432017583),(930,986406529787338927),(931,1008911880251637793),(932,127558852591791),(933,1013423728900579470),(934,1013406134097330321),(935,968374535870169230),(936,710640149700285549333606301718),(938,279803768576604378913216659487),(939,118211527385238),(941,1013416029701980302),(942,79170139185167),(943,19647258394216945615552526),(945,3514721),(946,126456051392551),(947,1013431426891849943),(948,29319845686869884500394006),(949,8523238035801391882410),(950,1040449725382910154),(951,119861197578451),(952,123709286916303),(953,3383607),(954,36574286084320138514333728),(955,2629943),(956,2398324453952576552982),(957,2810167),(958,69521499733043386402594848),(959,26297162157928485549760526),(960,26599578080260235488083990),(961,3383639),(962,972895727683584150),(963,2547999),(964,29319661219454987001921567),(965,9150593984536427307062),(966,294039691734152220993784279180682342031374),(968,106114953125934),(969,106114751733806),(970,213310893555784),(971,8670960626971792859293),(972,986391133402873998),(973,1062978718233223343),(974,932341340804694166),(975,1062978720179241074),(976,19647258394225192422604814),(977,29319698112943136232964110),(978,132503232192687),(979,1085494517078286505),(980,23879015370789649801011222),(981,24181431293125797785845777),(982,299615645461891771489036132384),(983,3247018808625517027342),(984,85766269542459),(985,123702105399360),(986,19647110820264355939139598),(987,23878056036510077672480790),(988,120409073909919),(989,3481969),(991,127007553347726),(992,11806208971939372072977),(994,1053962723422486682),(995,118211393175694),(996,1544801199621603384),(997,113812742193233),(998,102816753819802),(1000,1058472919313989746),(1001,13872496542212319518776),(1002,1693419988130209847),(1003,19647258394225192691040270),(1004,8265127745504016564378),(1005,12618036865563303231567),(1007,1693419988130136119),(1008,13208332681418425950255),(1009,113810192195734),(1010,1058455326389821582),(1011,1058466322848465038),(1012,36572404367797585294180384),(1013,1058448728581857422),(1014,34154552728568326877610006),(1015,19647258430258388293386262),(1016,103915594293390),(1017,118208171483169),(1018,1017933926738837618),(1020,1013423728900710542),(1022,91819892490382),(1023,113810661957786),(1024,1058472918575865970),(1025,986406529451376754),(1026,1058469622188712090),(1027,36572404390318332344270870),(1028,1058469622188793970),(1029,8855328947281171587153),(1030,14430126247),(1031,995413729243398294),(1033,936862535503962271),(1034,1085485721589465289),(1035,255039526407083772286255489046),(1036,118211594494102),(1037,100615985537169),(1038,7932820615057130659873),(1039,123709622509772),(1040,7600878292668978028559),(1041,8080646800015419990166),(1042,544988887400325180),(1043,136352328261805),(1044,34155364493402208095952913),(1045,123709890977992),(1048,842273746773524594),(1049,842273747041992818),(1050,869297544030929050),(1051,986407080079573106),(1052,34155069322960886986653713),(1053,1017933926604423282),(1054,1058466322915647686),(1055,108208011476515446938542178),(1056,1117016966630621298),(1057,8855473096552094556231),(1058,102816686727282),(1059,8670983144970533838963),(1060,1288077324331507738),(1061,127007620407462),(1062,127005942538399),(1063,16926990841650492131688462),(1064,986391685037965471),(1065,72544220164526320643596403),(1066,29319698144468883111936022),(1068,29319698112917294823981070),(1069,837770147146154099),(1070,1917114),(1071,7933050324479871901896),(1072,936845490254913676),(1073,1040449725517127830),(1074,1013413832088191132),(1075,936862535235395729),(1076,932347937874485393),(1078,7121285485649173102707),(1079,29319698112943136233275424),(1080,102815746965565),(1081,1058472920589369458),(1082,127008761307311),(1083,15571149026),(1084,1117016964818419826),(1085,9150602976892477169778),(1086,109412078534798),(1087,129208187412594),(1088,13356171447),(1089,111225344855148633803726895),(1090,120410952818802),(1091,10551929453568162258970),(1092,4317051569790144544820),(1093,13208413754460270772294),(1094,8855365002463449587776),(1095,542278793642921171429886263318),(1096,10604478497),(1097,120411020517490),(1098,1017928976990388338),(1099,8670956121171934175346),(1100,8670816494190054449266),(1101,986406526230118514),(1102,1017933376915914866),(1103,1058472919582457970),(1104,36574286156395326617550880),(1105,1523827),(1106,11437373169657520209951),(1107,69823546729544850863652978),(1109,6936818044912748806259),(1110,36573843362462369485094944),(1111,1058473471284396146),(1112,842273197286178931),(1113,869297544366366874),(1114,100949475365906288218857546),(1115,103915862737067),(1117,119861331779699),(1118,36574175471421785630957600),(1119,1785971),(1120,11806425149669825175584),(1121,109413957820530),(1122,292764215704543246),(1123,127008023134358),(1124,12987052816778924843040),(1125,1080993118353596618),(1126,8375772172352155369586),(1127,8855495625552529318092),(1128,1540284404713799735),(1129,8670956116774760177821),(1130,1896081971361800248),(1131,1585320400987488288),(1132,118208238706833),(1133,127005338452127),(1134,1008923978100318286),(1135,11806461178467179749408),(1136,34155991687204313848217632),(1138,118211594076303),(1139,931039717331005828323848421448),(1140,136354476007629),(1141,1441218407722131516),(1142,130869134851607621483626527),(1143,1044962121573015718),(1144,127008761258167),(1145,846853145309220565352855535686),(1146,130305953980587),(1147,127008023134391),(1148,1040434328931033134),(1149,105565599793213),(1150,4868332964280764831693917704011823),(1151,100949106403997718168330257),(1153,118211593429015),(1154,127008090284182),(1155,10994750418568285085706),(1156,11437508310082001494038),(1157,36574175471427284195794976),(1158,1013430326775996573),(1159,463043377573595008880301309966),(1160,986391135013691551),(1161,8855495625551522644155),(1162,34155364430346315352104992),(1163,544998782669348915),(1164,121510733349021),(1165,127008090284191),(1166,118761685852343),(1168,136903762043084),(1170,1121523315976560841),(1171,127008090284215),(1172,2066283061724913590286),(1174,436896997980028959),(1175,123155906691105),(1177,1288059732078338074),(1178,130306826453197),(1179,986403230916870298),(1180,1121514518943989943),(1185,986399382491603098),(1186,93696068076206599713513494),(1187,10551929453568162258958),(1188,127006881923177),(1189,114363102470286),(1190,34155991763778153507848224),(1191,12987052816778589241376),(1198,8375664079363223412878),(1199,118208171557006),(1200,118761685901462),(1201,119859251167286),(1203,136351656190009),(1204,1058448728716075162),(1206,869290946491195534),(1208,118211392749710),(1209,279798327561762288056119066655),(1210,224854087557147),(1211,1747432393037717551),(1212,123709890822301),(1213,1819489987075645487),(1214,102816485294234),(1215,1121523314097250473),(1216,132503365746742),(1217,1085463728873414798),(1218,1058449279075868826),(1219,1040428282691272873),(1220,109413152407694),(1221,1085463728604979342),(1225,8670987648019868508330),(1226,8670987648019868377263),(1227,11812593834),(1228,118211460325521),(1231,69823804902845404135481366),(1232,864795044317855900),(1233,945838393240854617),(1234,986402131404865678),(1236,1896081971361939512),(1239,1040432681274695830),(1240,11806208973588706598929),(1242,67707557569739948162424879),(1243,127007553347743),(1248,1058470171944542378),(1249,128107534688406),(1250,8855495625552529277082),(1251,8855495625550381531290),(1252,15503999119),(1253,1085468127255675049),(1254,118210788769881),(1260,8486511180284925698087),(1264,12322888959833724805134),(1265,13577312602188029632529),(1266,34155733468823776722681870),(1267,12617969311018801094687),(1268,14430126223),(1269,299615645461810701747874029590),(1270,26296202859679909463449614),(1272,1080987069696835665),(1273,7600923336362504347663),(1274,986391134678106271),(1275,96218006151318),(1276,102816149790893),(1278,36574286124867380446691360),(1281,102816753819818),(1282,101716571013289),(1284,837765749569536142),(1285,842269349196808334),(1286,1080977166776803345),(1287,119857237205085),(1288,279803768576640410460558196758),(1290,120410079993939),(1291,833266548525547670),(1294,837769590141607959),(1295,12359674331350228451345),(1296,986391685037899935),(1297,8670983144970735247514),(1298,118210855952538),(1300,8486321976872633163830),(1301,91819959640206),(1302,1058470170803527855),(1303,123159933321309),(1304,108202661326189092844003375),(1305,96768768680081),(1306,96218677321873),(1307,12987016787981905813536),(1308,990912328639144093),(1309,1121523315976298665),(1311,1058466322915647630),(1312,8670983144970063831185),(1313,1117024664621293736),(1315,91280651564806763794784270),(1316,113252852031503),(1317,129205167063215),(1319,7600878300365559554063),(1321,120406858768467),(1322,1058466322848104590),(1323,113259362132049),(1324,113260301246479),(1325,126457662332999),(1326,12349530255),(1328,9150666051479267508390),(1329,136354877808745),(1330,8707921672960638042284),(1331,1657456611247652912),(1332,114363102257303),(1333,1396151622304055318),(1334,8670956116774760267930),(1335,106115557187752),(1337,1013431426757615773),(1338,842273747646120104),(1340,990912328102273181),(1341,8080516178031825715357),(1342,1058448728514674833),(1343,842274297670369447),(1344,102815746203699),(1345,127558852731046),(1348,1040432681274720431),(1349,8302021240799134081227),(1350,13208413754460270772262),(1351,1040437628540108969),(1352,6973693518111768363158),(1353,129207314809039),(1354,129207314800721),(1355,842274846889312426),(1358,8486430115490425069607),(1359,105563720744993),(1361,9150620988537844391975),(1363,279803768724178316658479456278),(1364,12322780866295170981919),(1365,100949106358957323512569887),(1366,11437373169657520111647),(1370,10738720922),(1371,11806425149670160719904),(1372,3210026233041032364064),(1373,1441187618913443871),(1374,129207784317098),(1375,8670987648569557074094),(1376,842274297670369430),(1378,118208238706842),(1380,1035914782559445025),(1381,85771571175457),(1383,96768768680078),(1385,129207784399023),(1386,15237519564973598654478),(1387,1080993118353580239),(1388,113810125045910),(1389,118211392823450),(1390,106115422740637),(1391,213858971279387),(1392,1085496716705767594),(1395,10588894999310626013198),(1396,14508844018487257410486286),(1397,113811198918822),(1399,106394622638968621897539616),(1400,23878019120503932116525078),(1403,1589801458478759958),(1404,3210026235790281293856),(1406,10551893420373096783894),(1408,824254950418817166),(1409,127008761258153),(1412,1837521980522823709),(1413,299601136580997818180438376462),(1414,1072111387911702669827462397966),(1415,1786042),(1416,1917146),(1418,9150512907648506642489),(1419,136352328237113),(1420,123155906789409),(1422,38219483530618670629929661365341126678),(1424,14497276047),(1426,1116994968679555130),(1427,85771571437601),(1428,16643792985),(1429,12987624833858474352672),(1430,14362091609),(1431,292766964819157018),(1434,131957100331120),(1436,15033663521),(1438,11807033199941621514272),(1440,123158188507169),(1441,16926990787607296603275286),(1445,11745443889),(1449,1058448728514699406),(1450,1058448728111824942),(1451,1950076232918024206),(1453,10588822942266880737311),(1454,990912328102273183),(1455,62870046208643023126274095),(1457,101167352111254),(1458,1040455772025577647),(1459,1400667868462891030),(1461,292764215570382879),(1462,96722736381154319414001696),(1464,1288077326546100250),(1465,96722736381093845670412320),(1466,4169256924873861939231),(1468,12987016787981637378080),(1469,127007485976746),(1470,12323352839391906758670),(1473,123159933567072),(1474,842274846687944858),(1476,1540284404713701431),(1477,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546919,get4 s2546919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc04586f901d1 0x1acc32a86dd007a 0xb0c034851b09f6 0x22fc13c844701ea) (w 0xa3c05183830492 0x3d40c3865b030a 0x20c2c486988493 0x92c418865b0c62)) (q (w 0x2d4c0b9817900ba 0x4f42c8884502a6 0x34414f82a10caa 0x3d4124873b019e) (w 0xddc05a80b9117e 0x3460ef81c0819f 0x91c156861910e1 0x153c125858d0482))) (q (q (w 0xc40e580e50846 0xe940c387310386 0x109c451417982b6 0x92654882828383) (w 0x1a0c0e081791145 0x13cc26e81688383 0x130c4d4427989ea 0x224407280e10aa2)) (q (w 0x106440287970146 0x22fc370840f04b6 0xe0e32a88a30d06 0x168c2d782d10b49) (w 0xf4c2b882bf0aa6 0x145c363834b07ae 0x142418b83830c2a 0x1aa422983a90a0e)))) (q (q (q (w 0x11a432a83c5025a 0x17dc48484f0857f 0x106c22242d18e02 0x154407380f31122) (w 0x1b84207825b05a2 0xafc163847b1096 0x119432d8469007a 0x195433880830e06)) (q (w 0x249c482837b0026 0x22fc38c82e51236 0x4b435486831146 0x1bbc32a42bf878a) (w 0x201404b84050d8e 0x22fc1bd82c70616 0x1aa41dc83838d06 0xf1445f801514da))) (q (q (w 0x113c569865b0dba 0xe664518683057e 0x147c1d4c1010d8d 0x21b40be854907a7) (w 0x195401e8b750d32 0x1b7433888a3012e 0xb0446786a90106 0x196c0a288bf0732)) (q (w 0x228c341844f15a6 0xe6633882bf0d9e 0x1e121ebc3c50779 0x158c0dd4427878a) (w 0x5f436384091632 0x125440284051286 0xf0416d82c70616 0xf142138655007a))))) (q (q (q (q (w 0x5141eb837b0dba 0x1a0c2278ad30cb6 0x19c415f86cf1146 0x258435443d7917e) (w 0xe661e2839907ae 0xc8a1ebc9330c7d 0x154c2ba81bb02fa 0x514227868307ae)) (q (w 0xf448982bf0d9e 0x196c45f8ad70d52 0x1a0c15f844f15a6 0x28c1e288231146) (w 0x228c05d86550172 0x14645314427917e 0x2dd42ef84590d32 0x3a42a68551098e))) (q (q (w 0x1aa401e84270106 0x28c05d865515ae 0x2b4c32d81450732 0x228c34188bf0dba) (w 0x19c415f86cf089e 0x17fc28a86e081d3 0x1f9c0a286a91122 0x1c0c00a800d0cb6)) (q (w 0x2e415f86cf0d06 0x22fc45180bb0caa 0xffc1dd860e8733 0x6ec0be84970602) (w 0xf407285530aea 0x28b21ddc0a3028a 0x146c29d44279046 0xefc1bd833c887f)))) (q (q (q (w 0xeec35482e1061a 0xe64213865b087e 0x228c05c80bb0caa 0x1a0c33886cf078a) (w 0xe6615f844f117e 0xef21ddc3470869 0x273416d82c706f6 0xf1415f844f0b92)) (q (w 0x22c21dfc8bf0d06 0x34a213c683030e 0x1a6221fc0ff04a6 0x1aa421f84418a3a) (w 0x3404b8a550caa 0x196c0a283bf0106 0x1b3c4518399084e 0x22fc34180e90ce2))) (q (q (w 0x190c20740e9857e 0x1f3418588050942 0xf041bd8881058e 0x1a0c04d891d0e32) (w 0x22fc1e280e91146 0x2a42d084228733 0x2204163803d0496 0x7041e0837b0cb6)) (q (w 0x3e404d891d0e32 0x33c05d863f0caa 0x1a6435483990146 0x113c074837700d2) (w 0x228c45f83c5057e 0x168452383f481d3 0x14ba15fc3770d32 0x108c26e81cd039e)))))) (q (q (q (q (q (w 0x3942a8870109e6 0xf542198b0904be 0x146c28a86c70dc2 0x15d42c685cd057e) (w 0xf407285530a9e 0x3e404d81c10cb6 0x33c05d863f0caa 0x228c07488bf0146)) (q (w 0x1a435483770d32 0x7060c28a7e81f3 0x168428a825f0dc1 0xddc34c84cd0f42) (w 0x26c12381c1027e 0x228c07c86830496 0x54e0a98a7a857f 0x26c12381c1057e))) (q (q (w 0x228c34188bf0496 0x250c18582c6857f 0x23dc0af82f306f6 0xd1c19b42f3924e) (w 0x163426d85ab082a 0xa2c1558775104a 0x16dc25d88f5050e 0xf7c13586dd0d8e)) (q (w 0x24743ab89c30f5a 0x24e416386e105ce 0x1a6428483010616 0x26c06286a906ee) (w 0xafc03482f30d9e 0x1f3445f868301d2 0x27f2179c0f91146 0x73c14b86e10432)))) (q (q (q (w 0x2c340e689390556 0x1b1c21985d70b2a 0x142c204809d0836 0x26c06283770d32) (w 0xdec07482bf00d2 0x7040a9409d917e 0xe6c2014153848e 0x274202439986f6)) (q (w 0x54c1cc82f3080e 0x228c34188bf0136 0x6b4341409d81f2 0x146c3ec41539146) (w 0x5ec2db86dd05f6 0x5f40c2813d12e6 0x1f34389823702a6 0xddc34c88a30d06))) (q (q (w 0x22fc20280690d52 0x91c0e08152835b 0xddc34181ad0486 0x1d5c1b841539146) (w 0x16dc25d839906d2 0x1f345c2813d02f6 0x25cc36e8ac10a36 0x228c0be818511ea)) (q (w 0x54c18583770d32 0xf415f809d0136 0x22fc07c80690d52 0x2d7c3eb41ad8d06) (w 0x217c097817f05fa 0xf041e1856f103e 0x29c16483450a56 0x2bf4554833700de))))) (q (q (q (q (w 0x16342a785ab01ca 0x2684155818f0356 0x6b41448287099a 0x26c0a983010616) (w 0x142c2838683117e 0x3e41bb86991146 0x27431f82bf01be 0x1be03486a9007a)) (q (w 0x1ba053c3670889 0x1be1bb869901fe 0x207c318834f0f19 0x201409286dd0b42) (w 0x1a6434188bf0a36 0x3ac03486a906ee 0x19543a780310132 0x1b7a097c0f900de))) (q (q (w 0x3cc04e812f0082 0x2643a780eb0062 0x1be07c806f0caa 0x70c50281a503e1) (w 0x56453e8b6303f6 0x61c4b489850136 0xddc07c806f0cb6 0x228a037c8a30d06)) (q (w 0x3e6037809d9162 0x3fc35a86ed1575 0x54e28f8698825f 0x279459784410db9) (w 0x196c3638b19007a 0x27a438c8731103e 0x19c407488a3101a 0x1aa4185830100de)))) (q (q (q (w 0x195434188bf061a 0x28c05c80bb07fe 0x22fc451828b01f2 0x130c38087de81f3) (w 0x1ad4070818f8aa2 0x196c58c86e1007a 0x1c64398881f1242 0x2e41ff880d13d2)) (q (w 0x1bc33880e90146 0x1a0c18686a90616 0x228c07c8a210caa 0x228c07c8287117e) (w 0x4bc54088c481c3 0xa6c45540f9807a 0x1a6428e84a90276 0x25c32d865501f2))) (q (q (w 0x1ce41e086a90e06 0x2c841bd82c705b6 0x124c03786710e32 0x22fc45180e10d06) (w 0x24cc0c7869281f3 0x2e405d863f0caa 0x4be45188bf0146 0x3e449086e11162)) (q (w 0x228c037867101d2 0x12c45a5865a81f3 0x174442c87bb007a 0x1b1c58c8b790696) (w 0x1b820d5c6550146 0x6ac28b812f825e 0x10145ae8a930d52 0x37419586dd0f2e))))))) (q (q (q (q (q (q (w 0x1bc33880e9093a 0x38434184930932 0x37607c88bf1146 0x295c56e86e30d31) (w 0x1b1c3ec86e10c62 0x2b6421c89210082 0x289404b83c101e2 0x61c32d80bb16ba)) (q (w 0x37434188a3117e 0x10cc2618af681c3 0x96c044810113fa 0x1ad40c7884e81f3) (w 0x22441a186a9007a 0x1b1c40f841b1642 0x196c074825b01f2 0xb6c2028409030e))) (q (q (w 0x101c1bd82c70112 0x37434188a3117e 0x38432a806f0ce2 0x1b7439b86c681f3) (w 0x1b9c28b869911fa 0xf8c28c8b210a2a 0x102416380f90dc2 0x3a4203840506f6)) (q (w 0x22fc0c3865b00de 0x195406e86831146 0x4b435440f981c2 0x1b744898633089e) (w 0x146428a86990c06 0x1a0c0c3865b1242 0x22fc05c80e10caa 0x37445180f90502)))) (q (q (q (w 0x63e1bd82c681c3 0x3a407c80e1025d 0x1b1a070c06f0ce2 0x4be34c80f98a3e) (w 0x20c44886330afa 0x228c0c3865b01d2 0x1b7432a80dd0d06 0xf5c57386ce8357)) (q (w 0x19c401e81ab120a 0x61c32d817d00de 0x195406e86831146 0x28c05c82810a2a) (w 0x22fc59087c70d52 0x10145ae80dd1146 0x123a0d5c8a3117e 0x1b741c18905089e))) (q (q (w 0x61c32d806f0ce2 0x2c843e386a90582 0x228c45f871907fa 0x6ac19580dd0d06) (w 0x1aa20d5c51501c2 0x6dc5bc80310e56 0x16342c987090ec6 0x1a642d081191182)) (q (w 0x3a422782e50a32 0x196c0be806f0ce2 0xb1434188a3030e 0x6ac45f83e50d8e) (w 0x37407085150dba 0x2a7c2fd8654835b 0x2d7434c85a11106 0x232c28c84990f2e))))) (q (q (q (q (w 0x6b456b86a9091e 0xf9436385150dba 0x22fc0c3865b0356 0x38406e86831146) (w 0x2a425f86dc8357 0x177c3808453089e 0x126c12885ee8153 0xd2c30b84b30332)) (q (w 0x44405180cc835b 0x234c5368031009e 0x6b4354872b0722 0x8d427680830782) (w 0x19c428384c3045e 0xc5c16282c100de 0x17cc2bb85350bee 0x2a436782e50e12))) (q (q (w 0x3840d586e10ae6 0x1a0c45188bf01d2 0x147c36e85430d8e 0x1c040d5806f0a3a) (w 0x39c32a40a98ae6 0x234c018804f0222 0x1aa4096872b0722 0x1b1c27a81ad045a)) (q (w 0x147428f84690dba 0x51436782e508ca 0x14d42f980a9027e 0x15cc2bb87090e02) (w 0x1bc33880e90a0e 0x1a0c45f81870cb6 0xc5c16282c101ba 0x228c0d586e101c2)))) (q (q (q (w 0x15e02b86548153 0xe4402786310222 0x1b1c172812d0e56 0x66439740cd8c7e) (w 0x2284256894d09ba 0x2b12088c34b0a0e 0x4440798b190176 0x81433f80cd0d52)) (q (w 0x121436e86c70272 0x119428e851f08d2 0x5040a286cf05ca 0x1bc33880e9027e) (w 0x22fc0c3865b02fa 0xb1416080dd0d06 0x6ac37080e1062e 0x236432a40cd9146))) (q (q (w 0xdc01e84d70c62 0x6ec01887c70d52 0x196c0be80a9019a 0x37434188a3030e) (w 0x27f42618b0a8153 0x102436380f30062 0x25c40280eb01e2 0x5f407480bb16ba)) (q (w 0x228c45f81870cb6 0x95407080dd0d06 0x1bc33880a90d32 0x181a066c1ab0dc2) (w 0x6ec58585730986 0x33432a411184aa 0x19c40748111007a 0x61c32d817d00de)))))) (q (q (q (q (q (w 0x1b8434188a301ba 0x33605486990356 0xf432a80bb12bd 0x10407841118062) (w 0x2ec0ccc0970273 0x237c5848296835b 0x195407f843307aa 0x14bc28d86c7035a)) (q (w 0x11e4318813d0412 0x6dc2d081d1039a 0x165429b87630222 0x11a427a860d0c16) (w 0x51436782e508ca 0x142c066813f0282 0x196c0c2817d01d2 0x1a0c45188bf030e))) (q (q (w 0x2a434c825501ba 0x6ac370806f0ce2 0x1b7402b86c6819b 0x13c31887470c7e) (w 0xe44469833d06aa 0x1aa41708a930686 0xb0416280a9019a 0x196c0be88bf01c2)) (q (w 0x1a0c45180dd030e 0x1aa439686b480af 0x51423386ce8153 0x2242a440cd827e) (w 0x16c419d82c9019a 0x5f403786710152 0x196c01e848d0602 0x1aa445180dd030e)))) (q (q (q (w 0x1a0c45f8057061a 0x3fc0a940a98202 0x1ea416480cc81c3 0x1b1c04480e10a92) (w 0x5f403786710152 0x196c01e848d0602 0x1aa445180dd030e 0x1a0c45f8057061a)) (q (w 0x1e8c0208a5680df 0xc34354830101d2 0x3cc078868300ae 0x22fc45180bb01d6) (w 0x2c82054c06f0caa 0x3c405486c7103e 0x1bc32a80bb0616 0x22fc34188a300ae))) (q (q (w 0x2ec04b80f10062 0x22fc451806f0caa 0x1be05e840480af 0x2d4c505897d0279) (w 0xc3440140a9830e 0x3761b28998819b 0x3a61de839f0745 0x82a088c18f101d)) (q (w 0x251c11a8aad003e 0x5063968587110e 0x186c31180fd0c89 0x54e1f786c681fb) (w 0x63e3b285d30ce1 0x6ae206840b1111 0x18fc086810b025d 0x3cc05a8ac4835b))))) (q (q (q (q (w 0x3fc09741c1961e 0x6b40e086550202 0x72c1548698825f 0x1b740e1828b0a3a) (w 0x196c53181870506 0x63c27a813f03e6 0x161c30281090462 0x2342e187830b2a)) (q (w 0x1acc52d83d10e2a 0x8ac5878b11025e 0x19520c7c6e104b6 0x42c07f863f044e) (w 0xf4c32a41ad81e6 0x6b434c80f3044e 0x18fc08680f88383 0x6b60d686990382))) (q (q (w 0x18c428b8869031d 0x1a6408581150c7e 0x2c3c45f82c30a3e 0x1a620c7c1ad1622) (w 0x43408c863f15ba 0x6b4587818f0d8e 0x19540708152831f 0x1afc09786b3031e)) (q (w 0x4543e040e1835a 0x54e1618b10822b 0x112c457838909a5 0x8cc0f9813f007e) (w 0x63e2fb87010462 0x6b65888381118d 0x61409e84e511d1 0xc8c3e88157161e)))) (q (q (q (w 0xb0c225890510e6 0x55e17283c30702 0x7060f984d909a5 0x221c01880a30151) (w 0x1e1c0714209928e 0x270c477422d8462 0x4c17287d0846f 0x8640b4424382ae)) (q (w 0x866225803e82d3 0x42208ac2530229 0x1bb44a34109828a 0x33c419425191be) (w 0x202422683e0852f 0x100c3b388928537 0x69e09d81a68553 0x128a15fc1010f11))) (q (q (w 0xec29042e58906 0xbee1c0840285e7 0x8c43e981f70b31 0xbf601b87a283ef) (w 0x6da0c6c18d0cb5 0xb9218bc1d1006e 0x62428a81370352 0xb041ab8ae10eda)) (q (w 0x28c21141898612 0x144c4bb42e5921e 0x2fc15583ed0526 0x153c067858d0c7e) (w 0x37c34380a301ca 0x33e01e83770d32 0x33c374809b0ef9 0x37c229844d090e)))))))) (q (q (q (q (q (q (q (w 0x33e217868709f6 0xb9406782190d9d 0x1a64100824b0bf2 0x1a1c27d803d06ee) (w 0xb92067c687108a 0x145c2d086e104be 0x80406786c70a36 0x13ec01e83770d32)) (q (w 0x3fc34c40cf8d0e 0x33c32d421986ee 0x9ac3438a03030e 0x1a1c418816f06ee) (w 0xfe4199845c85cb 0x14dc2e285dd0376 0x1a42eb85cd0d52 0x2ca426a843306ea))) (q (q (w 0x4f4501822502fa 0x28bc0ac865b057a 0x19542dd80b50d7e 0x80422586cf05ca) (w 0x5bc09f887b088e 0x1a1c37480a31062 0x132c343416f885e 0x2a5c0d2827e857b)) (q (w 0x196c0c3828312d2 0xaf43438201019e 0x4943ae8502819f 0x146c32d80ef0dba) (w 0x1b1c0ac859109f6 0x254418816f027e 0x1a1c15e80cf0caa 0x33e12583770d32)))) (q (q (q (w 0x4943638a2f0869 0x176030805d068a 0x18c40e880370f41 0x196c004813f00ba) (w 0x25435487eb1062 0x8044fa82450b22 0x17614b83770d32 0xc43f5856709f5)) (q (w 0x1d8c02e865501ca 0xaac2c685930a9e 0x20cc14581a50146 0xddc34c81851132) (w 0x9a409e803f0342 0x211412580cf04c6 0x1ba202ec20104da 0x17410c8655012a))) (q (q (w 0x2d4085863e819f 0x17410c8655019e 0x1b5202ec3770d32 0x234067c6b3165a) (w 0xec358410b8d66 0x10bc2d585cd086e 0x686569865a82df 0x1ba422f844f0d06)) (q (w 0x20c05185b102de 0x129c11e87ab13c2 0x114c1a680550caa 0xddc34c86b3059e) (w 0x235a100c10b0ce2 0x86635985ab0b9a 0xc043cc8a2d0605 0x278419a865b0062))))) (q (q (q (q (w 0x174227821911fe 0x1acc1678453069a 0x866100810b0ce2 0x5640e4862d038d) (w 0x23fc4f0865b0062 0xd34041821902de 0x80408586710d66 0x251427940cf819e)) (q (w 0x46c37b410b84aa 0x188a02ac05514ae 0x1a4434a8645006a 0x5be021898a8237) (w 0x6a424282c1061d 0x146c2db817b0a2e 0x16440e1844f08ca 0x440ac8995030e))) (q (q (w 0x8065878051001a 0x1aa431888290db9 0x297432a824b0d66 0xddc44286990a36) (w 0x804028804d0086 0x866006815910b6 0x272c0fd82490279 0x195211ec159064e)) (q (w 0xa1c22780a302f2 0x29ec0d280f715a6 0x16440268a05027a 0x34100823d0902) (w 0x61c0e1804306ee 0x3652e81590432 0x71c12381730279 0x91c0ac8a09142e)))) (q (q (q (w 0x3de0ac800d0e62 0x56400687311145 0xb415180d482f3 0x2e2c3fc80c30902) (w 0xd2016c7e70e96 0x19543678631143e 0x2c0407e86a90dba 0x5645048377027a)) (q (w 0x90201ac51b0d66 0x56401a81fd10f2 0x2dc43d940358a2e 0x1cb432a86cf0b36) (w 0x11141e283af0b86 0xdd420280590146 0x88c58784d50836 0x7f40948241044a))) (q (q (w 0x100202cc3770902 0x9042678b0f0836 0x3560ac81c702e6 0x35409e821d00b1) (w 0xb401a8447091a 0x28240e381c906ee 0x1cc435980950106 0x5e43e8851b001a)) (q (w 0x3dc04d8159002a 0x10e417f882a805b 0x1234587806f0876 0x20c0e48731006a) (w 0x146c23f809b000e 0x1f4428b800d038e 0x2540168159002a 0x1e034817901ee)))))) (q (q (q (q (q (w 0x10ca006c09b12e1 0x1e0c3b183af14a6 0xa016c58d0b26 0xe52001c01f00d6) (w 0x10cc21b82ed081a 0x15143b180a1013e 0x8c4116801f0b0a 0xd604481011252)) (q (w 0x10cc21b80b103b1 0x151429a876301c6 0x180202cc0890202 0x1b41cb807f0a7e) (w 0x1ae1078101013e 0x103417581f700e9 0x38c21984370162 0x15042a3854f0bae))) (q (q (w 0x1f5427a820f00d6 0xd402c860b0b0a 0xd61ec81010112 0xa4202cc44b1129) (w 0x210c38a406b859e 0x1be044822c80db 0x1ba03ac72d01c5 0x15e44d7406f84b6)) (q (w 0xd607d803480ff 0x2c60e5897b06d9 0x195206ac7430cb5 0x51411740f78202) (w 0x3cc113881c81f7 0x135207bc0f7025e 0x196a094c2250436 0x3dc07c40a5814a)))) (q (q (q (w 0x3e6378823281ef 0xf0a097c51f125d 0x6b20bcc3c11176 0x109434c415782ae) (w 0x3dc07980eb016a 0x15c0ab41ad812e 0x6b458741d9812e 0xf6c2268840835b)) (q (w 0x6b414d883683ef 0x76402b87f3056a 0x6320d6c0f7012e 0x207c40480fd0182) (w 0xbec40688851126 0x6b407b8a9f1472 0x6b407b8b410702 0x6345398b40831b))) (q (q (w 0x6b407b8a9f1126 0xac06c80d6831b 0x63602b818c81b3 0xbfc39484bd0d85) (w 0x10844bc82db003a 0x3cc5a080fd088a 0x2a7c0c681ad01ee 0x35a00ec1ad01ee)) (q (w 0x196c37e80c10102 0xf6c02f80670086 0x146c07e802b14e6 0x3cc5a0801d103e) (w 0x17e0d680f7153e 0x1cc418a8063065d 0x7bc09e80d90186 0x240028861034e))))) (q (q (q (q (w 0x146c4cc805f0036 0xf6c40f8a730056 0x745a08a9f01fa 0x6b407b80f3031a) (w 0x1c641bd876e800b 0x3dc07e836707b6 0x672002c005035a 0x6e0e381c902e6)) (q (w 0x3dc0d680051681 0x760f6865a800b 0x55a015c11d11b1 0x161c118405f8106) (w 0x19e136885c80c7 0x1ec177831b1111 0x10cc3ef84f500fa 0x181404f80a1086e))) (q (q (w 0x16143b985450ec6 0xfc34181f30462 0x196a03dc3d904b6 0x77432d407d83c2) (w 0x2860c0865a813f 0x196a060ca0b0cb5 0x2bf432d40c392fe 0x366292865a81af)) (q (w 0x39c13980cb0165 0x18341c5872d1092 0x136427982d513fa 0x97c03c83750c3a) (w 0x63c2e740798116 0x18e03185c28167 0x196a065c2090cb5 0x1bb410440f78a72)))) (q (q (q (w 0x196a0b9c65b16da 0x82406b40a98152 0x16f408583ae81af 0x196a085c7010bee) (w 0xdfc27141819002 0x6761298230831b 0x69e47985b30f29 0x26ba0d6c1e113f1)) (q (w 0x77c0c141c78036 0x77604986708307 0x176a0f0cb5b128d 0x71a0f6c4490a5a) (w 0x138203fc15b00fe 0x4b433b41c78896 0x1fc32d41ef878a 0x7f6225825880ff))) (q (q (w 0x165c47383931191 0xd241a387010b9a 0x39442c85510a9e 0x25dc2ac85e915be) (w 0x114c125825d0162 0x7340e783cb007a 0x1c0423882148163 0xb1c2c784df05ce)) (q (w 0x1dd42f385fd0a4e 0x9cc56f883b0556 0x80622584530146 0x13cc27a81690555) (w 0x153c1a487010b1a 0x80407288590aa2 0x1b440e781cd0162 0x71c32d803d0796))))))) (q (q (q (q (q (q (w 0x12ac34384530dc2 0xd8c359844b0b92 0x221a058c8a3161e 0x163c2a888df04e6) (w 0x1b843388255031e 0x1acc05881dd02d3 0x1a1c4518b0f06c6 0x196a058c6c70a42)) (q (w 0xf2c03c41c7838e 0x2c3c1f682430d66 0x228c058869f0d4e 0x2c6049810a80f3) (w 0x228c2258875074d 0x1e634c8b0f00f2 0xadc2ec410b8a36 0x73e22584171196))) (q (q (w 0x298417b813714c9 0x68c185815f0fa2 0x42c09bc1fd0896 0x162085c8a3161e) (w 0x63c2c7405986fe 0x14f2100c8df03fb 0x4ac222829d078a 0x18841b3820111f6)) (q (w 0x1a0432e82610642 0x73c0b486750d0a 0x16428d85d906ea 0x112c10f86b303ba) (w 0x1e458788a30216 0xd8445187248217 0x42c549835b05c6 0x1e634c8b0f00f2)))) (q (q (q (w 0x18c2085c0df1682 0x2afa081c0790206 0xd9c22288730a4a 0x3cc09b80590206) (w 0x42c54f841b0a36 0x112c58780df00f2 0x19ea03cc6991146 0x196a081c6851192)) (q (w 0x1024081410b96ca 0x153c1ba85cd02ce 0x4ae06f80e70aae 0x11d20b3c89b0d65) (w 0xf1405185b9068a 0x229a0b4c083025a 0x73e20b84190ece 0x1c9a0eec07910b9))) (q (q (w 0x73e09681cf1516 0x14bc2cb8b090775 0x18c209ac293026a 0x26c44d4201819e) (w 0x85620488248413 0x16bc3908aab028d 0x1f6c2cd85bf08de 0x100c20283750602)) (q (w 0x176c2b48449042a 0x1acc4ba852b14b6 0x143c05182090226 0x8ac13980ad015e) (w 0x2b603486a90d9e 0x2b4057c51b0d8d 0x1c29040ad8dc2 0x1aa40a3c6d90cb6))))) (q (q (q (q (w 0x1a405686dd10ba 0x1a1c58788a303ba 0x20c0498166815b 0x1b8433882550fde) (w 0x1a1c13b8273015a 0x2b645180a3161e 0x8b20b3c41f0cb5 0x183a10ac5a904de)) (q (w 0x246416487270602 0x26c05e88190786 0x1aa41c080df0412 0x28543ed40bd80d2) (w 0xc0405781131192 0x2f435982cf0c1e 0x15442a785bd0b9a 0x1a435486cf01ca))) (q (q (w 0x196c0ac898a815f 0x2bc01884a714b2 0x2be03486a901be 0x1aa405781470db9) (w 0x1a434386e110ba 0x2c3c05688a303ba 0x2f61e28892815f 0x2a544a7414796f2)) (q (w 0x954044821483bb 0x2bc34386e10ce2 0x10c32d40ad815a 0x38c051888e8087) (w 0x3fc0568698815f 0x12c33a40ad8d32 0x82601d80ac8097 0x169c19c82cd0ac9)))) (q (q (q (w 0x31c2a983050b5e 0x57c541421581ce 0x2f605e85b88433 0x55a10dc25b031d) (w 0x20c04986b31146 0x2174225852482af 0x9d411a421d8a3a 0xb7421841bb8376)) (q (w 0x112c02c81bb027e 0x196c1bb850f0dae 0x6ec10d86848377 0x15442a985f70aea) (w 0x87432d8afd007a 0x1aa40ab8b0f1146 0x55e1bb86710a32 0xfea10dc711015d))) (q (q (w 0xddc4b1866b043a 0x88e28c88a302ae 0x55c28783fb0dad 0x228c10e42259146) (w 0xfc0838202847b 0x24c1bb80af061a 0xba418d84148407 0xec4081894f0716)) (q (w 0x153c2de85cd13ce 0xfb406282030aa2 0x1a1421786b30126 0x1d44018812a8207) (w 0x2172095c42f0126 0x40c09580af061a 0x10bc11e822503de 0x88c359809302ae)))))) (q (q (q (q (q (w 0x2d5a057c51f0d8e 0x10cc23185d70062 0x5a417d8409073e 0x218c041812d078a) (w 0x73c36381038702 0x2c3c4518157015e 0xf2c10d40af8a32 0x2352095c30d03ba)) (q (w 0x155c4278551098a 0x55e12d8093128e 0x21720b4c3b50cf5 0x228c28c821d07f6) (w 0x161c0dd41ef961e 0xdd44f385c30a6e 0x37c52c86b11082 0x1acc1bb86710126))) (q (q (w 0x196c45180af000a 0x112c0f780590076 0x6ee1bb88a300ce 0x6ec288864b1705) (w 0x14920ddc0af01be 0x6ec033844b0a32 0x172416341bb9146 0x6ea0f7c44b00b2)) (q (w 0x2bc06f81690a3a 0x26241a140af8a3e 0x6ee049812a82d3 0x1b3c36e86b90dc1) (w 0x2bc06682038d52 0x12bc354421b8076 0x223c095830114b6 0x1acc01d86b10dc2)))) (q (q (q (w 0x24c36e80a3015e 0x2c3c051821b0d66 0x1b1c338850b00ce 0xe1c391421b86ee) (w 0x51c16486a9107a 0x153c2ef85cd1116 0x1b8404480e30aa2 0xe0422386cf0dba)) (q (w 0xec0578377043e 0x1bac09586a8828f 0x1acc01d86cf0dc2 0x221c2a885bd015e) (w 0x2c3c0a386b30126 0x142c10d86710d8e 0x1b1c080806706ee 0xddc50e40678a3a))) (q (q (w 0x82c119410180ce 0x7e00f8145046a 0x2c3c09587330d65 0xec342867b0202) (w 0x1ae433a414780ce 0xec3428681028e 0x197433d80af0cfa 0x51e42e837700ce)) (q (w 0x82e22783a7117d 0x3342f280a300e9 0x4ac22386b308b2 0x96c01a4075874e) (w 0x39a01ac685164a 0x1cb42c380e3003e 0x1d401a8678803f 0xec342867b0416))))) (q (q (q (q (w 0xd633e865b028a 0xc6401383f10429 0x15f42a480c7071e 0x19d402586d3154e) (w 0x37c2438101006a 0x1a14340846b0cf6 0x51c32d81450076 0x19c33e83770cba)) (q (w 0x19ec1da885d015e 0x147c28e806701be 0x12e0228a54806b 0x1b92033c7cb11ad) (w 0x2c3c42e87e3009e 0x21203ac0350caa 0xf1c1a58a37059e 0x11c4b640858792))) (q (q (w 0x31e01a8654815f 0x3362e185870211 0x146436380750405 0x14044e480ee80eb) (w 0x228c03a80df8896 0x1dec38a4075818e 0x147403a41018212 0x1d61bb867110ba)) (q (w 0x204a0a3c3770ce1 0xe9c24788cf0652 0x4b437d4203861a 0x204c32d420b878a) (w 0x1b3c48586e0842b 0x86c1a986308437 0x1d406381230dba 0x10dc04680b28437)))) (q (q (q (w 0xf6412d8a0d0d66 0x1b843188203043e 0x19542258123161e 0x228c03a83770436) (w 0x21743638519006a 0x1d6046807a806b 0xd2059c20b0d61 0x7a432d40358a3a)) (q (w 0x5360a6865a83d3 0x196a0c3c1870cb5 0x14432d415982b2 0x5760ae865a80a3) (w 0x196a0a7c14f0cb5 0x13432d42038e92 0x70e0e1865a809b 0x196a0f3c1e70cb5))) (q (q (w 0x72432d41eb83d6 0x56e0ad865a8393 0x196a023c0470cb5 0x14c32d41bf837e) (w 0x7960f2865a80a7 0x196a0efc1df0cb5 0x6c445b420b8fe2 0x8763d3865a8437)) (q (w 0x196a111c79b0cb5 0x6c40d1422592ba 0x8f64c3865a8347 0x196a120ca350cb5) (w 0x265432d4245932e 0x986398865a8493 0x196a139c79d0cb5 0x260c32d42778bd6))))))))) (q (q (q (q (q (q (q (q (w 0xa4e534865a8523 0x196a14dc74d0cb5 0x225c32d429d959e 0xaae54b865a8547) (w 0x196a12cc2590cb5 0x2bac32d42b79482 0xb060d883a6857b 0x196a166c9cb0cb5)) (q (w 0x28ec32d42b98572 0xb6e4c2865a85ab 0x196a172c9690cb5 0x124432d40298052) (w 0xba6525865a85cf 0x196a175c6190cb5 0x244432d42ed96f6 0x9fe13f865a85df))) (q (q (w 0x196a17bca890cb5 0x1d1432d41fb83f6 0x78e0f1865a85f7 0x196a17fc7a50cb5) (w 0x1f9432d43039466 0xc264c5865a860b 0x196a0e2c1c50cb5 0x194432d430f88ae)) (q (w 0xc6639f865a862b 0x196a18dc7030cb5 0x1dac32d417782ee 0x6b60d6865a8643) (w 0x196a191c8db0cb5 0x54432d405b80b6 0x346068865a82a3 0x196a0c4c1b10311)))) (q (q (q (w 0x2a3c32d401b8036 0x5be0b7865a8363 0x196a193c9f70cb5 0x2bc32d4007800e) (w 0x5a60b4865a815f 0x1aca0c1c1830cb5 0x11c5154329800a 0x1c5c36e40af815e)) (q (w 0x18c2197c6e10657 0xcba08bc6c7022e 0xca407980af028a 0xd408b80c7006a) (w 0x2be28c851d0d9e 0x37a08bc0f31569 0x2bc079885d1146 0x147c0a38035018e))) (q (q (w 0xd40568654806b 0x4243bd806c815b 0x1d8c0ee406d8d96 0x31e01a8520815f) (w 0x28ba0a3c0350d31 0x167c0cf8593015e 0x2be12a863f0f62 0xcbe02980b714a9)) (q (w 0x237c2c9811309fd 0xcbc10a871d068a 0x4443934113861a 0xc3404b8189102a) (w 0x16543e086308223 0x77405b85d70096 0x1a1c08886b3015e 0x2b44518b0f0226))))) (q (q (q (q (w 0x12e0a38255018e 0x177411989030fc1 0x18c2057c1450ee6 0x152c0b781cb00aa) (w 0xf0c4d188e5002e 0x2c3c45180970702 0x47421484ba80ab 0x116c032806108d2)) (q (w 0x11c184813f0012 0x8c3188345003a 0x1acc35880cf14b6 0x1b3c35488a300aa) (w 0x23ec01586308013 0x2bc2c688df0f82 0xd410f8381088e 0x2c3c45182550456))) (q (q (w 0x1963c181a680ab 0x67c3ba858d0726 0x2c2a057c25511be 0x9bc138811d0c72) (w 0xd1c1a480af11f6 0x33c52d80230c62 0x51402a86b30d62 0x2c3c1f686870012)) (q (w 0x12c45186a90d9e 0x95406380ad006a 0xde2004c6c7028e 0x1124048838d0ad6) (w 0x28c41d883ad09e6 0x1dcc39085c10c0a 0x51a011c5830b0a 0x1b8436380090232)))) (q (q (q (w 0x12e34587148013 0x15638a83d10f91 0x188423581db0be9 0x24633e86810cea) (w 0x1c434081ed1519 0x6e411982750042 0x1c240a287350fd2 0xabc2c685dd0ee6)) (q (w 0xd14291407184aa 0x14c15b8a3f0c62 0x152029c147161e 0x20243594055859e) (w 0x11ac02986a900aa 0x95458788a30dba 0x1c2029c51b028e 0x51c45186dd03a6))) (q (q (w 0x121c36780530a36 0x2b2a029c0ad0012 0x1aa2038c32f056e 0x954235807100aa) (w 0x1b3c58781470dba 0x2b402983290012 0x1c5a02ac0090a36 0xca436786dd028a)) (q (w 0x2428d805500a6 0xb1a004c03b0dc2 0x12415a40538dea 0x15618683848093) (w 0x227a038c36510cd 0x71c06c40af9326 0x178435440cf8896 0x1b1c35983cb0dba)))))) (q (q (q (q (q (w 0xb04587411184aa 0x90c22581470222 0x1b8400488a3019e 0x7bc23b88768223) (w 0x228c0888b0f0896 0xb72088c22b0012 0xc2c4e482c70ffa 0x1642ec81a307fe)) (q (w 0x195406781110586 0x24225803500f2 0x13ca088c8a30456 0x161c380822f0382) (w 0x22ba089c5d70b9e 0x1b1a0b7c13f08d2 0x6260a381110232 0x17640d183ff1569))) (q (q (w 0x33c0c482c300b2 0x1954225811101e6 0x8ac01a80791146 0x11ca004c03b0012) (w 0x24841dc403b8932 0x59c17082fb0066 0x1e602382b480b3 0x18aa004c00910b9)) (q (w 0x446189812d058a 0x19545c580310c75 0x626088831305be 0x19c2038c2c900e1) (w 0x19c20cfc00900d2 0x25c4b841a78012 0xd417941b9809e 0x71e10486548383)))) (q (q (q (w 0x24203fc04d00fd 0x2460cf86850af6 0xd40e341db8a16 0x77628b81c0838f) (w 0x7be01a800706dd 0x7ba104c0950535 0x71c0d382090122 0x14cc4d842158382)) (q (w 0x18d4364861313c6 0xd428786730d46 0x484113421f833e 0x7bc10f82148243) (w 0x69c00381210412 0x2cd20f7c1c1038e 0x240f7866d000e 0x2c3c0e085170382))) (q (q (w 0x69c26881c683df 0x76e0a381db0382 0x7da104c19f0d51 0xe0404c88371012) (w 0x16ac45e811e83ef 0x2ada08fc19f0b1a 0x1b3c0f7811f0f62 0x1acc0a380910412)) (q (w 0x76c268812103ee 0x1b740e081c7034e 0x24658781c10a2e 0x2440e081370585) (w 0x7740d388a310ba 0x47e01a8b410123 0x2b409bc0f30949 0x70600480910ce2))))) (q (q (q (q (w 0x2445658121161d 0x2b406381470382 0x2b428b811e815b 0xd409b82b4818f) (w 0x31c28b80090ce2 0x146c048c091015a 0x19c440d8035056a 0x226a004c1c70012)) (q (w 0x206c10040ad8132 0x67c35486c70d9e 0x69c05b88a3015a 0x21bc36340ad838e) (w 0xc0403083450d52 0x209c2db8727005e 0x9ac09880e911d2 0x4a4164800b01de))) (q (q (w 0xf142c583c311ca 0xd404c88370702 0x228c0cf81c7034e 0x11b4032400b815a) (w 0x22b42c684130822 0xf2c12f88eb104a 0x1b8431f86c70d9e 0x1acc47d814714b6)) (q (w 0x67c45180350016 0x146c58780ad07da 0x23c4163400b8122 0x217422585c91076) (w 0x2c0d38091016e 0x1fa017c1c71146 0x6f2030c1c7012a 0x92c078877507fe)))) (q (q (q (w 0x21340d180951392 0x2174370844b0796 0x23ec03081470d8e 0xd428286b3005e) (w 0x71c0d3800b1146 0x2e048851b161e 0x2c01a80c90012 0x1b3a004c0910a36)) (q (w 0x1454004400b8402 0xbe13680098122 0xd6004844f0341 0x1e4c030c14f0385) (w 0x61c04f82f5027a 0xd434c80658012 0xc34028816880ff 0x1482048c009030e))) (q (q (w 0x1aa203fc07f054e 0x1bfc36340998122 0xc402184cf13e2 0x2404880a905ca) (w 0x12c40cd8134815b 0x17cc5b982ad02d6 0xf242ca85df0b9a 0x16c42d685ab078e)) (q (w 0xb3c1a58657095e 0xa2c46640b78012 0x126425485cb126a 0x6840c382230352) (w 0x1b3a063c0090396 0xd2c0638301016e 0x240e581a1088e 0xa8c35986c70dba))))))) (q (q (q (q (q (q (w 0x2b412280b90c7e 0x1a640d081870132 0x2401a807f0a32 0x2e402180a88133) (w 0x146404c8a9f0e8e 0x2203fc00900fe 0xa64004409983fe 0x2de14f8008815b)) (q (w 0x22063c1850011 0x2e400440e9830e 0x2ee05d80088173 0x2208fc2810011) (w 0x2d4004412184fa 0x4a61418008816b 0x2209ac2870011 0xa240044137850a))) (q (q (w 0x5a6017817e828f 0x22050c0a10011 0xa84004416b84f6 0x616418800882ff) (w 0x220c3c2250011 0x1394004419b938e 0x68e5108008833f 0x220d3c8350011)) (q (w 0x98400441a98492 0x3060608008837b 0x220e0ca030011 0x1cec00441c794ea) (w 0x776537800883b7 0x220f7c2a30011 0x16d400441f78556 0x80615c800883ff)))) (q (q (q (w 0x22104cadd0011 0x20cc004421594f2 0x88e4558008843f 0x22112c2db0011) (w 0x29ec004422785ca 0x9863dc80088493 0x22135c8b30011 0xb9c00440298052)) (q (w 0x9be174800884db 0x22138cb550011 0x27c004427596e6 0x9ee1758008813f) (w 0x220b0c02f02c1 0xbbc004427d89f6 0x9fe13f80088503 0x2211cc2390011))) (q (q (w 0xbc29441fb83f6 0xa1624f80088507 0x22143c8510011 0xc1400442899186) (w 0xa7e16980088533 0x22150c2f50011 0x684004417b82f6 0x7160e280088343)) (q (w 0x22151c30f0011 0xc5400442ab86b2 0x43e0878008855f 0x2215ac31b0011) (w 0xbc2ae417782ee 0xae61908008856f 0x22160c97d0011 0xbc48342c593ea))))) (q (q (q (q (w 0x6b60d6800885a7 0x2216dc90d0011 0x23e4004405b80b6 0xb963cb800885c3) (w 0x220c0c1810011 0xa5c004428f851e 0xb9e3cc8008852f 0x502054c0a90011)) (q (w 0x32c0044141805e 0x17602e80088197 0x22001c02f0005 0x5cc00440d781ae) (w 0x5ce017820c8013 0x4f200fc02f003d 0x306060802f87ce 0x28c018820d8582))) (q (q (w 0x1a0a174c887128e 0x1e4c0f142eb80fe 0xbbe050829f027a 0x1fc01f811f0a42) (w 0x115436742f385d6 0x12cc15b80770766 0x1cb40a087830f76 0x3142eb85cd0ba2)) (q (w 0x102421684350ed2 0x6440580330806 0x269418382c705ae 0x195401f8093023e) (w 0x79433886dd0d8e 0x53c35981cb02ea 0x4f4028805903c6 0xfb4179819f031a)))) (q (q (q (w 0x284175807f089a 0x1fd408f84f88033 0x3160f2830280b3 0x195452d834b1259) (w 0x1acc36e86c70d52 0x113400c80590283 0x1d4200cc2eb00fe 0x1acc1748093079a)) (q (w 0xd040ff837305e2 0x14400b802f1716 0x19c43638655057a 0x64175807f020e) (w 0x2241a580bc802f 0x28c36386a90caa 0x1fc36e867109f2 0x5c0a0801705d6))) (q (q (w 0x660708670802f 0x1440064017802e 0xd7400b400d821e 0x53411c401780fe) (w 0x79c0f1402f84d2 0x1b3411d86a680ff 0x4143c583cb0ca6 0x3a401f40bd8d66)) (q (w 0x5060748682821f 0x1cb433889470ca9 0x65c313414d8b86 0x199c32686c10d3e) (w 0xdd4359814d017a 0xa743e280590062 0x80417f80c500fe 0x47c0b581410132)))))) (q (q (q (q (q (w 0x5c074844d021e 0x9b425a824480b3 0x1fe02c8017089e 0xab432f88870c89) (w 0x1a3a05ec5950e5a 0x199c32685550012 0x1acc05e85d715de 0x72c0f5801d03de)) (q (w 0x51c14580a304fe 0xbfc12240098252 0x24403f80090132 0x1a0c004c059002e) (w 0xbfc030813c803b 0x2400e803f0132 0x18f400b81ad00b2 0x2c3544009802e))) (q (q (w 0x145400b400b8d8e 0x56411f40098012 0x4a415281c1056a 0x924122807d038e) (w 0xd741bb80e9059a 0xc62004c009002e 0x22fa00bc051051a 0x144060401d8012)) (q (w 0x47c01f40598582 0xaf4028828c80c3 0x2f6090803e80ff 0x2c4400e80650a41) (w 0xfbc35f401d8012 0xad432a81670d66 0x1960048b110012 0x10d40188ad50b99)))) (q (q (q (w 0x28c1fb83f30152 0xa641e040c18696 0x2242dc410f9642 0xad40874121878a) (w 0x1aa41a580c10242 0x19433886dd0d7e 0x2145bc40c18012 0xfc445a40858d3a)) (q (w 0x1b3c04286a9146e 0x153c2d785cd0dba 0x30435980cb0aa6 0x121c03280090ce2) (w 0x28c01880a880cb 0x2c42042c0e301ce 0xac4004865500ca 0x21200ec6c7003a))) (q (q (w 0x9d42c6854f0112 0x19c428e869904aa 0x145432a86e1003a 0x10c1484065803a) (w 0x147403287470183 0x24588801d01d2 0x113c00681a8803b 0x2fa006c01d0012)) (q (w 0x3a4006821f052e 0x2407a801d0012 0x2841474009803a 0x2ec074809c801b) (w 0x7645f80090d06 0x1b1a032c04d0151 0x72c3588b3d005a 0xbbc041869906d6))))) (q (q (q (q (w 0x16c359805904e6 0x2fe004801d0176 0x18a071c05b0d61 0xb9c58b88d10106) (w 0x1acc3e28375009a 0x7cc05d806500b6 0x17345bc86dd0a3a 0x296c1ba83ad0f06)) (q (w 0x38c35488410ce2 0x16c359883b007e 0x7405d8065089a 0x7636380bf0012) (w 0x3cc05fc04d01d9 0x2405d801d01c7 0x9542ca80f6803b 0x1b8446486990bae))) (q (q (w 0x28bc0e286c701d2 0x19c403280b5009a 0x74004805b0d66 0x38c032c01d1622) (w 0xad458840e38012 0x2d4593804701de 0x194079801d01c6 0x2200ec6c70012)) (q (w 0x1a6200ec01d055e 0xfc28c81f3033a 0x161c05d82730106 0xa4c1a284350bae) (w 0x19c401984030812 0x2ec00e809104e6 0xf3450840658012 0x20c52d86a90dba)))) (q (q (q (w 0x19402682e70a2a 0x2402d86b3003a 0x4fc55c40658d8e 0x1a6402681cb037a) (w 0x19c40748519048a 0x16c359801d1622 0x2fa032c0650012 0x3cc00480918176)) (q (w 0x146403c40e380ca 0x2403280f301da 0x34409e4079803a 0x227408f82410026) (w 0x3bc15a844d033e 0x3cc02d8b27008e 0x7403280e3117e 0x1b1c0048079016a))) (q (q (w 0x4f40d28244808f 0x3413188bf03b6 0x11c140802f04ee 0x272004c009003a) (w 0x252c163400d8282 0xdfc201401d8ee2 0x14400e402f882e 0x76004802f0be2)) (q (w 0x11e00483810551 0xa8c0d084cf05b5 0x3c0e18791034a 0x2a411382250582) (w 0x46a028c00901d2 0x8a426940658b5e 0x1134017813700f3 0x346006800900a2)))))))) (q (q (q (q (q (q (w 0x296c33884a70efd 0x4f406286550d52 0x1f141ba80d10132 0x11c35980510142) (w 0x1a62062c00d003a 0x19543388093100e 0x4d40f9828b0a3e 0x1acc06286e1028e)) (q (w 0x11e004800d008e 0x22fa062c51f0011 0x5ac03c40d1808e 0x3a40238b1080f3) (w 0x2a400781c281c7 0x19458a40ef81c6 0x32c4f682510aa6 0x7944f486b30caa))) (q (q (w 0x6fc09e82bd0ce2 0x133c28f80ef034a 0x2405480310342 0x51c0f982c10dc2) (w 0x34407181350516 0x2428d80471622 0x113c55e8244808f 0xa92032c1410d06)) (q (w 0x79409e40a98902 0x221c41040cb8306 0x2cf434c40d181ca 0x224042854f0b1a) (w 0x9bc0e586710caa 0x184042c0090a3e 0x1bc33840e3808e 0x2f409481f30dc2)))) (q (q (q (w 0x11c04280e30146 0x79407e40478caa 0x5fc042c13d00df 0x32c07e40b7816e) (w 0x91405b81290132 0x3a401a851f153e 0x1a0c01ac0470012 0x2640428016817b)) (q (w 0x74050851f113a 0xd4226800500b2 0x5e05e8009008e 0x2e444e811f00fd) (w 0x2f400b80c5153e 0xd42268047000a 0x1e41928310802f 0x16bc52d833a80b3))) (q (q (w 0x11141e281050b7e 0xc4021831f0c4a 0xc0402c820d0622 0x106c16d821506ea) (w 0xca40798009005e 0x5c0628a9f089a 0x2c4402380bd006a 0x2e45884017806a)) (q (w 0xd400b80c5153e 0x5e0048517008e 0xd6041804d05cd 0x296c0f980630e29) (w 0x49c01a803f0dc2 0x7402886710122 0x16c35980090176 0x1a6200ec065002e))))) (q (q (q (q (w 0x8bc3b9858d04ea 0x7c4105812903e6 0x6f409f827101d2 0xa6c3ad8b170a36) (w 0x19c4122804d056a 0xd600b800901d2 0x7601a801d1621 0xfa01ac04b0d2d)) (q (w 0x2fc00b4047844e 0xc9a025c01d01e6 0x12c05d8b11056a 0x145c00b801d01e6) (w 0x1c00440178012 0xd7400b4009802e 0x77c0e340098012 0x2ec45f401783ca))) (q (q (w 0x133c3e28b10803b 0x240a080a501b2 0x274025c04701d2 0x166037823c80a3) (w 0x2c5c32a89290ce1 0x69c018804703e6 0x5b202dc04b041a 0x16c09e823d0022)) (q (w 0x14410680470132 0x77202dc0090096 0x16409e40638362 0x16c0318a9f02fe) (w 0x12c0288099026a 0x782023c009008e 0x4410e404b84aa 0x5ac100805182a2)))) (q (q (q (w 0x34074803f0012 0x5740e1400d808e 0x11c00682c105fe 0x3a4030800d8012) (w 0x1661768008808f 0x5b4242405b808e 0xad40ae82370406 0x2a4056879080c7)) (q (w 0x2bbc3634065834a 0x1954068854f0b9a 0x1aa441c863080df 0x124c18086550dba) (w 0x4ec03788470952 0x18c35980650446 0x5dc0ae81c90022 0x28c00480b9048a))) (q (q (w 0x3602d8047001a 0x16e04f80ad0279 0x36341800d117d 0x44031c4b90405) (w 0x196122815d0392 0x360048047001a 0x16c15d81e9025d 0x240d8809f03ee)) (q (w 0x2dc111405b81e6 0x2412281770902 0x11c02d8a9f00b6 0x84a02dc683001a) (w 0x3402d851d0182 0x27c09e400d808e 0x16e00481b10542 0x192432a884f0ce1)))))) (q (q (q (w 0x4a40f98031162e 0x4f43a081a51642 0x44240816d08ca 0x57412281c90086) (w 0x24006804700b6 0x72402180fc80df 0x16c004806f02ba 0x22006c047001a)) (q (w 0x36023800d00ca 0x4d40d281f714b9 0x11440de80e90386 0x24006815b04b2) (w 0x119423488e0808f 0x44125874713e2 0x11c13d8247000e 0xae40e58017057a))) (q (w 0x114407481bd0386 0xa40ad83a506ee 0x1e004800d04b2 0x964003844b06b9) (w 0x3c009001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,47525580146855570429609247446923436047),(2,1761313),(3,136355549265966),(4,1884206),(5,8486511197884494512160),(6,136351656951854),(12,1490977),(13,833264898251276334),(14,10671579251),(15,1072090532207275337998464704534),(17,28409287425890310251487321304264585782441577734191),(21,118208171581585),(22,794823699591872109683300106262),(23,1013430326977052786),(25,14161666199),(26,6937198172229487595758117332713527),(29,7464513553994379998260925821222956),(31,1917106),(33,9731956782),(36,8265073695708532564001),(37,299607786041963093164753674254),(38,10671480878),(40,132506654679086),(41,8670924591577368240270),(42,8670956120623520366707),(43,1761395),(44,13892927534),(46,1499250),(47,127008022347799),(48,15704875163),(49,1085494517078302766),(51,106393109969924681183715360),(52,1695927),(53,31133418915283601339965454),(54,594280739692213928630862405679),(56,1085481320321261639),(57,53174921293816300060066955866075742218),(58,70726624996418640733798429),(61,70726624996401047004225558),(62,132503030833198),(76,12148170866),(78,100066967896179),(80,11611234350),(83,8302025743848803926161),(85,995415378846400626),(87,71032915316054894205812850),(88,1042382087327481035551121268767),(89,1117015866782564441),(90,10671595675),(92,14698127515),(93,14698143899),(97,1121523314097201198),(99,15772000427),(100,123158188490785),(102,12655011426750351990831),(103,1117021915707228206),(104,708163968866211079652318109722),(105,195611453197918226425913270294),(106,1044962120432017454),(107,708172730073229160141054795798),(108,1117024664487215150),(110,132505581248657),(111,1058472916763795570),(112,450593),(116,15771983918),(124,1364621477110136854),(125,11437445227251558137903),(126,105563720646689),(128,4464575984432784531503),(129,571994494771501847447356047391),(131,1917109),(132,11437526317885521584175),(133,1040455772025577518),(136,1121523315238363295),(137,874053976508912225204654497830),(138,1441187618577834001),(139,10671570977),(149,4766908537161725260207902129643542),(150,127008090284239),(154,12617859226),(155,12617924762),(156,87421510402193),(160,11476557870),(161,13208413748962376736809),(163,11946770586),(164,277330306866150151540777033775),(169,127008694288498),(170,257522661221303457866307723295),(171,299616249371394747493540683790),(173,127005875298350),(174,15503515694),(176,62480652685583583982843168605641965590),(178,86743637538542289527496718),(180,1342130966025822218),(182,127006882013353),(183,1058472913676345383),(185,4206132396423546994706),(188,981902929555538035),(189,1049439330035351702),(192,129208119345198),(194,100616455241842),(195,1022413883913125934),(196,75264155635160443638964272),(197,2454448892348718271449158518186031),(199,127247965455200005283831830),(204,118208171557009),(205,1080993118353178778),(207,136904365744242),(209,120409141100703),(213,35365286518277006391050292),(215,8855495625549374685325),(217,1916979),(220,14430101663),(221,4766908537161725260207903673155615),(225,96768433111086),(228,93469629595694),(231,8523409192380924551282),(234,968389379277144214),(235,927847086958428193),(236,15503909023),(240,26296202859673312393682958),(246,513468638280433674),(251,101716369686574),(252,2039872),(253,8892154900677513232430),(254,97024819964834275916177430),(257,127558852591662),(258,100067639189619),(259,5030631863352923613366808732680307),(260,12953313437),(262,93468824289326),(267,103915929870504),(268,127558852731063),(269,103915862712367),(272,1445740694684819478),(273,846776797584769139),(278,16926990841650492131721238),(284,136901547188390),(289,129208120172658),(290,11812552750),(304,14698152095),(306,36574175471422335386771488),(307,11142342363015744405542),(309,106114818744474),(316,62476170258213150600719049684406378540),(318,12281856078),(321,4206091864026900660242),(322,132506923581613),(323,120409141166239),(324,13356163186),(335,106115020046450),(341,136904835522726),(351,3579060207453001343007),(352,12148097178),(353,1058472921126355058),(354,120408470012063),(357,3579060206902842753046),(360,127243907144476693860114454),(361,1342132619454013450),(362,1121523315976249390),(364,8855473083357954695207),(366,127008761258150),(368,127004264259630),(370,1058466873409642653),(371,120407194779790),(379,1040432681274720302),(382,240186966941230172021448769553),(395,11142189240628413808657),(401,127005002817582),(404,704545),(405,8854982147566184357926),(406,1080969473349263407),(415,1085491219147604110),(424,132504037343265),(430,1917111),(437,11812397102),(443,1581239),(446,31132238179530654429216790),(448,120410953375858),(450,986405979695562867),(462,124259109585010),(464,1058472920455176306),(466,1499200),(468,15032655903),(469,100948589850123809736286222),(475,8855495628301308387442),(494,136903627808882),(500,1116998271308333089),(501,67706561022219404790210607),(503,53332421566495),(506,11806997106822568337440),(519,16644833369),(526,36574175475925385258328096),(529,19647110820264355939172366),(533,1080963973643771961),(542,8486322008206566809616),(544,1974336),(549,129208120270962),(551,15436898419),(552,15705333875),(569,7464223873909382567510261274902572),(570,13960339607),(576,1080969475833340048),(615,124808731189362),(617,134155586650226),(627,9150643533480057020530),(628,1117016964482875506),(636,8634062633025789968498),(640,15503999127),(641,34154552733070276633559054),(659,213308745809960),(661,27179237386),(664,279805884750272098667825020966),(667,3547439),(674,3514649),(675,3547417),(676,14206428078128464511811598),(679,3383583),(683,26599578134303431016497166),(685,218256548134952),(687,3186983),(688,164380478373928),(698,3481903),(702,279803768576604364068803043350),(703,11474419802734741610528),(704,36572404390318332344320032),(707,3547447),(708,2398328957001978265617),(714,3547457),(720,131954280636463),(727,3481935),(734,3449175),(736,3514711),(740,1085496717980950733),(750,3383655),(752,279803768576604373966018437152),(763,3449143),(772,24181431311140196295327758),(776,8634058125577939419334),(791,614090803521236674385374011439),(795,6604479344181648809998),(797,292764215570325518),(804,117659959279639),(812,115462613713011),(817,1117010367546597430),(833,1917043),(838,1058466322848145562),(845,100949475365906288218857486),(853,123159664599129),(855,8265069173412978876431),(856,136354475982937),(858,10551893424772149936159),(859,8855365002462174257199),(860,36574175471427284128686112),(889,2629935),(896,3449209),(899,1058473471284658290),(900,3383599),(901,36573843403009611417452576),(902,57128054056024804384047118),(906,1540297598853234743),(911,36574286084320138245832736),(914,74962256311735308865028210),(918,3547423),(924,1058466322848489614),(926,11806425149669892284448),(938,279803768576604378913216659487),(943,19647258394216945615552526),(945,3514721),(946,126456051392551),(953,3383607),(954,36574286084320138514333728),(955,2629943),(956,2398324453952576552982),(957,2810167),(960,26599578080260235488083990),(961,3383639),(975,1062978720179241074),(983,3247018808625517027342),(986,19647110820264355939139598),(987,23878056036510077672480790),(989,3481969),(991,127007553347726),(992,11806208971939372072977),(994,1053962723422486682),(1000,1058472919313989746),(1008,13208332681418425950255),(1011,1058466322848465038),(1014,34154552728568326877610006),(1023,113810661957786),(1026,1058469622188712090),(1035,255039526407083772286255489046),(1042,544988887400325180),(1053,1017933926604423282),(1054,1058466322915647686),(1056,1117016966630621298),(1062,127005942538399),(1065,72544220164526320643596403),(1066,29319698144468883111936022),(1073,1040449725517127830),(1074,1013413832088191132),(1079,29319698112943136233275424),(1081,1058472920589369458),(1086,109412078534798),(1087,129208187412594),(1090,120410952818802),(1091,10551929453568162258970),(1094,8855365002463449587776),(1095,542278793642921171429886263318),(1101,986406526230118514),(1102,1017933376915914866),(1106,11437373169657520209951),(1110,36573843362462369485094944),(1111,1058473471284396146),(1119,1785971),(1120,11806425149669825175584),(1122,292764215704543246),(1128,1540284404713799735),(1134,1008923978100318286),(1140,136354476007629),(1142,130869134851607621483626527),(1162,34155364430346315352104992),(1163,544998782669348915),(1170,1121523315976560841),(1171,127008090284215),(1172,2066283061724913590286),(1179,986403230916870298),(1187,10551929453568162258958),(1188,127006881923177),(1191,12987052816778589241376),(1203,136351656190009),(1209,279798327561762288056119066655),(1216,132503365746742),(1231,69823804902845404135481366),(1242,67707557569739948162424879),(1243,127007553347743),(1248,1058470171944542378),(1250,8855495625552529277082),(1252,15503999119),(1260,8486511180284925698087),(1266,34155733468823776722681870),(1269,299615645461810701747874029590),(1270,26296202859679909463449614),(1272,1080987069696835665),(1273,7600923336362504347663),(1287,119857237205085),(1288,279803768576640410460558196758),(1297,8670983144970735247514),(1300,8486321976872633163830),(1303,123159933321309),(1313,1117024664621293736),(1316,113252852031503),(1319,7600878300365559554063),(1322,1058466322848104590),(1323,113259362132049),(1325,126457662332999),(1329,136354877808745),(1331,1657456611247652912),(1333,1396151622304055318),(1353,129207314809039),(1358,8486430115490425069607),(1359,105563720744993),(1361,9150620988537844391975),(1370,10738720922),(1371,11806425149670160719904),(1372,3210026233041032364064),(1380,1035914782559445025),(1387,1080993118353580239),(1388,113810125045910),(1389,118211392823450),(1396,14508844018487257410486286),(1400,23878019120503932116525078),(1404,3210026235790281293856),(1406,10551893420373096783894),(1409,127008761258153),(1416,1917146),(1419,136352328237113),(1420,123155906789409),(1422,38219483530618670629929661365341126678),(1424,14497276047),(1429,12987624833858474352672),(1430,14362091609),(1436,15033663521),(1438,11807033199941621514272),(1440,123158188507169),(1441,16926990787607296603275286),(1459,1400667868462891030),(1461,292764215570382879),(1466,4169256924873861939231),(1468,12987016787981637378080),(1470,12323352839391906758670),(1476,1540284404713701431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1184085801502f5 0x56c07480a108a2 0xbda00bc009001a 0x70c0fd807d03ee) (w 0x34003815b002e 0x18c1b540178012 0x1c00b81850512 0x1e004800d02b6)) (q (w 0x7c424081a50445 0x10c00880c30a32 0x5040ae81c90386 0xfa006c0070012) (w 0xb8c58887c5099e 0x28409e82d50186 0x240068181000e 0x70c0618216802f))) (q (q (w 0x4d4106815d0022 0x5e0048007002e 0x24006818100c1 0x11e02c8029802e) (w 0x1662a987bb14cd 0x1acc02c80d10ca9 0x27c423484fd1642 0x72c00880430406)) (q (w 0x11c0ae82450392 0x145c00b80a30052 0x145c5a08009000e 0x60408380070a32) (w 0x1c28a8009001a 0x4415580d4801b 0x1c11c82630036 0x1e004800d02b6)))) (q (q (q (w 0x3c40c3801502d9 0x28409e804d01b2 0x2419180070012 0x604083400d800e) (w 0x1c004800d05c2 0x6040308322801b 0x24006801585c2 0xb84003400d800e)) (q (w 0x13443e40178012 0x24006813d0186 0x60408380a1000e 0x241918009002e) (w 0x240038015000e 0x284028813c801b 0x1c191800d0012 0x145406781070012))) (q (q (w 0x1e004800d002e 0x1a0c2278ad7117d 0xf2c3aa86a88013 0x1b8435986dd0d8e) (w 0x22fa006c30100ae 0x195458c800d138a 0x240038865089e 0x81409b826b018e)) (q (w 0x66a004c5190d06 0x263418009089e 0x3633880fb0d9d 0x298c354825502a9) (w 0x19c432a86cf0d32 0x15c37086b30dba 0x94304401595ae 0x543414017804e))))) (q (q (q (q (w 0x1c00ac44f117e 0x1584169401b8012 0x24c40b4027832a 0x168432a86cf0d52) (w 0x15c3598ad70ce2 0x1c341844f117e 0x145c5a040298012 0x2400d80290087)) (q (w 0x16bc4e08b7c8013 0x251c2a4855302fa 0x1b8200dc093028a 0x15c35986990096) (w 0xf452a86a88053 0x22fc00380290062 0xa628e85150d06 0x19543678007028a))) (q (q (w 0x2600c80090ce2 0x24c0be8af10d51 0x15c35982c115ae 0x5140148683117e) (w 0x1c22780090d9e 0xd42004c6710caa 0x14c2014c0090a3a 0x298c3548301028a)) (q (w 0x1b1c42989c50d9e 0x146428f88bf0dba 0x10c00a4047889e 0x19c41948005008e) (w 0x1a0c00380290012 0xd14018801a8013 0xb2452d883d0fce 0x16f411a84c90766)))) (q (q (q (w 0x51444385510bee 0x1b3c32a86710126 0x1c45f80570d66 0x1a0c00480a3089e) (w 0x13c41e781488013 0x130c0fa86db09e6 0x24c4f687b50e7a 0x153c2c685510e02)) (q (w 0x223415f4015928e 0x149c2af814a8037 0x2ba40b1825d0326 0xa63db87b50ebe) (w 0x15bc0a5813302d1 0x108c012852b0ad2 0x960e989730a06 0x9c24d831d002d))) (q (q (w 0x64c2ad84730bda 0x1cf455b81b7049a 0x15d42c686a90b42 0x153c0b286dd0f76) (w 0x5e15389470aa6 0x7e400b80570d65 0x1c243845309d6 0x1b1c3588b78802f)) (q (w 0x173434c851f0d52 0x1acc4a3854f0dba 0x9e004801700ae 0x1b8435982550029) (w 0x1c00b802700ae 0x5632a800908a6 0x5e37083d102ad 0x522013c4410029)))))) (q (q (q (q (q (w 0x1ed416883cf03ea 0x1b8412a80b113da 0x1acc04989470aa2 0x12ac229800700ae) (w 0x5400480270a2a 0x19540038a490caa 0xec24940158d06 0x954126817d0326)) (q (w 0x168455b873d036e 0x146400b40278d32 0x1eec2ba858d004e 0x1c4a385530a9e) (w 0x22fc18686dd08a6 0x5e02b86b30d06 0xc4013c2e30fcd 0x5445f8683002e))) (q (q (w 0x6ec37040098012 0x146c28a86b30d8e 0x5400488bf00ae 0x2633886550d06) (w 0x26c49382070431 0x92c012401582be 0x57c041808f048e 0xaac10c40178052)) (q (w 0xd2c15f402582be 0x1b7436380070d52 0xddc29080250d66 0x145c00a40258012) (w 0x10e1d28008802b 0x1b84354803d002d 0x1c0e984530456 0x1acc02186dd090e)))) (q (q (q (w 0x240128517002a 0x16c434d40158caa 0x1b1c359803d11da 0x1b7435486990b42) (w 0x241bb80070d9e 0x5e28b8057002a 0x1acc34c8a630839 0x5c00386dd0dc2)) (q (w 0x54004837700ae 0x145400ac6830caa 0x13bc0c584f2802f 0x155c2a884c10e02) (w 0x22c01e82cb01ce 0x1acc25583a508a6 0x1c02b86ab0d8e 0x22c01440258dc2))) (q (q (w 0x114c11586e1004a 0x15c35983a5007a 0x2400a8017000e 0x5e35480150a36) (w 0x1b3c02b806b0d65 0x146c3638007007a 0x195400b80150d52 0x64004c00900d2)) (q (w 0x195400480ff074a 0xb1438681368013 0x12341c288be802b 0x140200cc9c9002f) (w 0x27400c80f1002e 0x5e341800900ae 0x19c4596808d1421 0x1acc35486c714b6))))) (q (q (q (q (w 0x5c00481990dba 0x5c02b800a8033 0x2e004801d0032 0x2134596824b0bc1) (w 0x15c34c86a90d8e 0x2c00480070dba 0xc04596886e8017 0x1acc1c2834b059e)) (q (w 0x15c35486c70d9e 0x7400588bf0dba 0x94c1fa400b8012 0x2b640198658802f) (w 0x2400e800b0012 0x2c08b80088017 0x9605a80c88033 0x2e00580090032))) (q (q (w 0x6dc145817d0345 0x662ca8537156e 0xa607980251569 0x29aa019c5150015) (w 0x181413c4043953a 0x8c459e8773039a 0x23448b82cb005a 0x1b8434c86710d52)) (q (w 0x1acc2558047962e 0xcc00580570d62 0x12e45f8453000e 0x1b840238a5b0201) (w 0x12c25588bf0ce2 0x2c02b86b10d66 0xce36380070066 0x1aa43188a5705f9)))) (q (q (q (w 0xe1418080478d62 0x1c02b80950272 0xcc00580090a2a 0x22fa005c6c7117e) (w 0x2c004804f14aa 0x2e004801d0d06 0x240128009022e 0x124076400b8016)) (q (w 0x1b1a012c02501e6 0x11e1808033808e 0x48c020c04101d9 0x22fc02383848093) (w 0x1c02480570a32 0x2400e80090016 0x11c02a88be808f 0x2400e868300ae))) (q (q (w 0x241048b38808f 0x102005c0470016 0x1bcc18b4041824a 0x1aa43388631022a) (w 0x2c02080070d32 0x11e004809d02fa 0x2b64076844308e9 0x2c0048047009e)) (q (w 0x2c845118178808f 0x12600480f10016 0xeb427a894914b5 0x163c26087830e02) (w 0x7443e0871f0b1a 0x1a64318825f07a2 0x10402486e10d66 0x3c4007801115b2))))))) (q (q (q (q (q (q (w 0x2c0238517012a 0x4634180070012 0x42005c51f0015 0x74004800b022e) (w 0x51406940098012 0x197c34486910112 0x2a745ba400b8c8a 0xf402140118d6a)) (q (w 0x16343da8773149e 0x1a2200ec73d03a6 0x1ed200dc68f0036 0x1b7432481d31492) (w 0x1eec01d879e808f 0x154c0be81930422 0xf457e8ae90ebe 0x1c0e984530012))) (q (q (w 0x12612986608077 0x11c024803b0855 0x1acc32a80070036 0x2d0400482430c92) (w 0x6a01dc4eb0a2a 0x6e5a086b3008e 0x1a5c06b818f0aa1 0x2432a865f0d12)) (q (w 0x4f423c887e808f 0x112c14284e70093 0x1cb42a380728097 0x155c2e180390b2a) (w 0x11c0258375075e 0xec58b86b10036 0x1acc32a80071682 0x6e00482430c92)))) (q (q (q (w 0x74c36d818f0cd9 0xf457e87b50aa2 0x1cf201dc009000e 0x1a9433086a703fa) (w 0x195400380470076 0x21cc053403b8012 0x2e420d82e51076 0x112c0798a9f01fa)) (q (w 0xea023c0090586 0x145c58b80470a36 0x90c35986490036 0x1d94281401b8012) (w 0x44330403b807a 0x1cf42c6854f0076 0x1c00d800b0caa 0x19c2008c6dd1682))) (q (q (w 0x4434c803b84a6 0x34c0a286ce8023 0x22433840478ce2 0x1aa400380470097) (w 0x14544b340478caa 0x1a645a08011008e 0x40b440118036 0x156c11a856d0506)) (q (w 0x15442a481910bee 0x93c35a8145163a 0x1a4400582570112 0x191432f868913e6) (w 0xb62000c0070012 0x7433880d30a36 0x1ada005c0070096 0x198454e8b6b0a36))))) (q (q (q (q (w 0x4400080070016 0x2e32a84870036 0x4005851712cd 0x600884870036) (w 0x2e34880cd0069 0xb3c4f5851b00d9 0x2c5c1f4800b1592 0x19c40eb86490a2e)) (q (w 0x4400080050652 0x2402e80070036 0x2e0d987ec8003 0x19c401f81f31189) (w 0x400386a9007a 0x41ae86550d32 0x4600482428003 0x6e05d80971135))) (q (q (w 0x1814119816f09e9 0x2e242e187830b0e 0xf34225899f0592 0x1d943bc8670803b) (w 0x74c0028083006b 0x51c018870c808f 0x13600380f1026e 0x13e05a8a2f07d5)) (q (w 0x86c09881af01b5 0x2040cd8139018e 0x75402684cf0132 0x74c1ee800501d6) (w 0x2ac00386990dba 0x13c00480010036 0x1b7434c8007008e 0x24000801b0022)))) (q (q (q (w 0x2c0c09e40478d52 0x20ec18580c7058e 0x112c4e2819b033e 0x2cb4016404f8012) (w 0x4643598007156e 0xa1c14580bb0d32 0x3e413340518002 0x14433389d904a6)) (q (w 0x400382c502fa 0x28a442a40518d32 0x1c1a583cd0fda 0x1fb433340558d66) (w 0x1440f9811700aa 0x405d80070d32 0x2de2028c6dd0106 0x1acc1a580550756))) (q (q (w 0x74c00c85d70b62 0x199a00cc00701e6 0x1340f98019122a 0xc4359800703a6) (w 0x2ec07580f305ce 0x434c80510dba 0x46401688c08033 0x198446e86a5011a)) (q (w 0x2ec02780190d3e 0x11c3598699000e 0x11f443f40198002 0x112c0cf80c7027a) (w 0xd2016c44b015e 0x1a6408c800703a6 0x23433840358d8e 0x6401686dd006a)))))) (q (q (q (q (q (w 0x148400480470d66 0x2c4405d84f88033 0x2400c8001005b 0xf3401d85e08033) (w 0xa436e86c70d52 0x1acc00386990002 0x17c00540198032 0x1c00280090cce)) (q (w 0xee28a8018806b 0x10cc015c02b145d 0x16140e887630c62 0x11e00282330ef2) (w 0x22b4107846d0355 0x1363ba8581104a 0x13e0ea84cf026d 0x1774006814302e5))) (q (q (w 0xa542eb85cd0b0e 0x2d4507863f0866 0x240038447009e 0x361458671000a) (w 0x44c219802b1655 0x20c043804d001a 0x1b8435f840f008e 0x1b3c3388009000a)) (q (w 0x6c00880070eca 0x2401686c70012 0xec58b86990002 0xb1c23b887e800b) (w 0x112c05d883b0b92 0x2d9c118400d8012 0x227404c80488023 0x242258285001a)))) (q (q (q (w 0x4241678022801b 0x1c34f86c50d82 0x296c1d840238012 0x23411985850b82) (w 0x1acc58b80070eca 0xec002800d0d62 0x3633880010032 0x98431f811d0065)) (q (w 0x234447807b0602 0x1c35886c70dc2 0xa401d86b30176 0x19c40008005001a) (w 0x52002c00d1622 0x8cc0f9843d006e 0x2ec00382310086 0x1d940e98ab8801b))) (q (q (w 0x145c00240158dba 0x4c00782e68033 0x2014163844b05ba 0x3e00480bb005e) (w 0x23459e87770019 0x458b8699065a 0x1acc05d8041000e 0x6400780090036)) (q (w 0x1428d8001000a 0x7b45318458801b 0x6d428180870042 0x17743b286cf0ef2) (w 0x74c39e858d0e12 0x1c16184870dba 0x1434c851b0012 0x360068019162e))))) (q (q (q (q (w 0x32007c0f304c1 0xc5a006c67101c2 0x160c0be86310aea 0x23414582310346) (w 0x1a640d986a915f2 0x1acc00c8b17022e 0x400680bb0082 0x4e3388005000e)) (q (w 0x1b7444d80830015 0x1a6400480130ce2 0x2ec003800d022e 0x6002851b0002) (w 0x6000800d1621 0x6000800900b9 0x191434781031621 0x18444428340800b))) (q (q (w 0x164c3b18437068a 0x23a4002873d006a 0xf1416f80070dba 0xcc413e8b17025a) (w 0x189a002c0090002 0x1c2c4810301ba 0x241c088630106 0x9f40c48670801b)) (q (w 0x1a640e980090662 0x4e00080070dba 0x1c00cc00b0db9 0x19c400483b70043) (w 0x1a64004833104fa 0xcc413e80130c92 0x14a014c0090002 0x18ec0f98031073a)))) (q (q (q (w 0x1b7431881d30fda 0x2400382530b12 0x19941f786668057 0xb0c49286990056) (w 0x192435986550896 0xcc413e80130052 0xa458880090002 0x88400b40138a2a)) (q (w 0xc345498007126e 0xc4196863a802f 0x1c00b873906be 0x2daa00bc0011526) (w 0x19c400381d30eca 0x24198827d0053 0x4c34c86dd0002 0xdf432740138caa))) (q (q (w 0x1b740e980290c82 0x4a015c0070c92 0x3400240138a2a 0x4c58b83a1039e) (w 0x24000833104fa 0x272401340058d32 0x26d2006c0090896 0x1efc28d8345129e)) (q (w 0x173c4628b3d0062 0xfc0c781f30b1e 0x9f400380210dc2 0x3433880090662) (w 0x2c5c00286b30c92 0x4198827d0026 0x2c42002c6990012 0x1482006c0090742)))))))) (q (q (q (q (q (q (w 0x4f2013c0090586 0x1c1c3e8809902e2 0x9c14282e3113a 0x2c4400480010896) (w 0x40098005001a 0x37431840058caa 0xa436e80070b12 0x4c0028699162e)) (q (w 0x24000833104fa 0x4198827d0096 0xf440b0400d8012 0x2a8c0e687010b7a) (w 0x7843da855102ca 0x1e02013c94713da 0xcfc05182c90d62 0xc343598a550fce))) (q (q (w 0xa401880268053 0x1acc58b8007002e 0x24000833104fa 0x199c19f866c802f) (w 0x187c0958265008a 0x5c334866f0cc6 0x2c5c2c486b3061a 0x24000833104fa)) (q (w 0x1dc0f64017800e 0xd0416483b30fc2 0xc401c85c30bca 0x9c00f8b4306ca) (w 0x9f436787650c62 0x1c2c480090662 0x19941f789808053 0x121c00b802b0052)))) (q (q (q (w 0x3432486b3000a 0xcc413e8013162e 0x5e34c80090002 0xb24363876300cd) (w 0x2294008851b0b0a 0x9c1e881f30062 0x1c01086e1007e 0x19c4004833104fa)) (q (w 0x343598649002e 0x4c0028699162e 0x24000833104fa 0x195434c80ff0caa) (w 0x134c27b88ae800b 0x1fb43bc81f3027e 0x24225800703a6 0x1acc28a86dd011a))) (q (q (w 0x1c0468018801b 0x1acc28a8699001a 0x9f400286710222 0x3600480010662) (w 0x1f4425b81711485 0x244db82e30e0e 0x1b7425b84648023 0x2c4db82e30ffe)) (q (w 0x1c58880bb011a 0x4434c81d90d66 0x9f4002800d0ce2 0x2e00480010662) (w 0x1aca006c0bb0d19 0x2c00380150372 0x24198827d0ce2 0x4634c8001000a))))) (q (q (q (q (w 0x2ec56d40138a2a 0x6e400240159622 0x1c438a40178002 0x16140e885c10c62) (w 0x1b8404681090ef2 0x5c35986cf0eca 0x2c0098005000e 0x24000833104fa)) (q (w 0x9f433880110d32 0x2e00480010662 0x2c012800f02a5 0x4600080050012) (w 0x1400585170049 0x146c19540138002 0x1c37086cf0eca 0xcc413e86710652))) (q (q (w 0x1400580250012 0x600980110002 0x1a9c36d857d0d89 0x7435787ae800b) (w 0x1c4cf825b0592 0x2e004844b0caa 0x1984336857d0ccd 0x192435880050016)) (q (w 0x1474121851f0d66 0x2400385190caa 0x2002c00106ee 0x96c069400b8a32) (w 0x2243b286a90dc2 0xddc002800b000e 0x1ae432640118002 0x44323864f0ca6)))) (q (q (q (w 0x428e86dd000a 0x41bb86710016 0x2002c0010a3e 0x18dc01f40118a3e) (w 0x19c4003803d0dc2 0x41bb800b000a 0xd02002c6550d52 0x2724383872505f2)) (q (w 0x146428e844b05c6 0x151400140138012 0x8b403d85510b0a 0x2240c789290462) (w 0x1b1c286825b03e6 0x4c36b86e1007e 0x146428f84530166 0x195400480050002))) (q (q (w 0xe00083770ce2 0x22427a801f0c19 0x1b84235825b07b2 0x2c00386c70d9e) (w 0x428e86dd0006 0x1954000851f0012 0xe00083770ce2 0x1b1c12d808d0039)) (q (w 0x2412186b30dc2 0x96c1ec870a800b 0x1b8451786c708d6 0x6c28e86dd0d9e) (w 0x1400080090412 0x18a2009c0030016 0xc401b80ed0246 0x5e35086cb13ca)))))) (q (q (q (q (w 0xdd411a877b11a1 0x20ec274884103e6 0xacc55a4019811a 0xa7c00c848d0346) (w 0x5c0a280090176 0x223c1808001000e 0x147400180bb011a 0x1ac400086b3000a)) (q (w 0x8a00bc00b0026 0x121c00b86c504b6 0x4c35886b3000a 0xc00683ed0016) (w 0x1b1c2bf8108801b 0x3436786e1145e 0x1c00280130d66 0x2c00080030412))) (q (q (w 0x1b8403a863e800b 0xb2006c6b30d8e 0x2c002800d002a 0x400480030412) (w 0xddc33880010a3e 0xea432a40038002 0x16000851f0006 0xc079800901bd)) (q (w 0x4343174009800a 0x1c28c851d0c7e 0xc00282090652 0x44004800106ee) (w 0x1400780028003 0x11622 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h67 h69 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2546919 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1274,(R (R Z2323 u111 111) u125 125),Z3848⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1490,(R Z2696 u114 114),Z4061⟩,⟨(R u12 Z784 12),Z1852,(R u128 Z3116 128),(R u12 Z784 12)⟩,⟨Z1051,Z2102,Z3575,Z1051⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1325 82),Z2368,Z3902⟩,⟨(R u12 Z590 12),Z1534,Z2789,Z4108⟩,⟨Z807,(R u98 Z1936 98),(R u128 (R Z3316 u126 126) 128),Z807⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3641,(R u82 Z1108 82)⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1389 u95 95) u123 123),(R u128 Z2480 128),Z3964⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1735 98),(R u61 Z2918 61),Z4135⟩,⟨Z922,(R (R Z2009 u111 111) u119 119),Z3432,Z922⟩,⟨(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3722,(R Z1176 u95 95)⟩⟩,⟨⟨Z402,Z1421,(R (R Z2642 u119 119) u123 123),Z4038⟩,⟨(R Z745 u31 31),(R u67 Z1790 67),(R (R Z2990 u50 50) u62 62),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u18 Z971 18),Z2045,Z3495,(R u18 Z971 18)⟩,⟨Z1212,Z2255,Z3789,Z1212⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1288,Z2329,Z3861⟩,⟨(R u12 Z518 12),(R (R Z1499 u95 95) u125 125),Z2733,Z4067⟩,⟨(R u12 Z788 12),Z1881,(R u63 (R u61 Z3136 61) 63),(R u12 Z788 12)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2116 u73 73) u97 97),Z3602,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R Z2379 u126 126),Z3912⟩,⟨Z621,(R (R Z1628 u31 31) u64 64),(R (R Z2805 u114 114) u126 126),(R (R Z4113 u62 62) u126 126)⟩,⟨Z818,(R u98 Z1943 98),Z3324,Z818⟩,⟨(R u82 Z1115 82),Z2170,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨Z335,(R (R Z1393 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3970⟩,⟨Z680,Z1746,(R u61 Z2931 61),Z4153⟩,⟨(R (R Z940 u3 3) u17 17),Z2016,Z3445,(R (R Z940 u3 3) u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2228,Z3745,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z408 1),Z1429,Z2647,Z4044⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1800 34),(R (R Z3017 u114 114) u126 126),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z983 18),Z2053,Z3505,(R u18 Z983 18)⟩,⟨Z1216,(R Z2271 u76 76),Z3794,Z1216⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u18 Z1299 18),Z2342,Z3866⟩,⟨Z528,Z1503,(R (R Z2748 u119 119) u125 125),Z4073⟩,⟨Z792,(R (R Z1901 u69 69) u97 97),(R u63 (R u61 Z3140 61) 63),Z792⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3617,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),(R (R Z3917 u62 62) u126 126)⟩,⟨Z633,(R u128 Z1645 128),(R (R Z2883 u55 55) u64 64),Z4122⟩,⟨(R Z829 u76 76),Z1958,Z3333,(R Z829 u76 76)⟩,⟨Z1129,(R (R Z2195 u47 47) u59 59),Z3688,Z1129⟩⟩,⟨⟨(R u67 Z345 67),Z1398,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3977⟩,⟨Z705,(R (R Z1770 u3 3) u33 33),(R (R Z2959 u123 123) u125 125),Z4158⟩,⟨Z950,Z2025,Z3463,Z950⟩,⟨Z1190,(R u12 Z2233 12),Z3761,Z1190⟩⟩,⟨⟨(R u1 Z420 1),(R u61 Z1456 61),(R Z2670 u50 50),(R (R Z4049 u62 62) u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2059,Z3536,(R u82 Z1000 82)⟩,⟨Z1234,(R u61 Z2284 61),Z3823,Z1234⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u18 Z1306 18),Z2357,Z3896⟩,⟨Z557,Z1527,Z2753,(R (R Z4078 u62 62) u126 126)⟩,⟨(R u12 Z796 12),(R u34 Z1910 34),(R u128 (R u127 Z3297 127) 128),(R u12 Z796 12)⟩,⟨(R u18 Z1089 18),(R u98 Z2145 98),Z3632,(R u18 Z1089 18)⟩⟩,⟨⟨Z314,Z1370,(R u128 Z2473 128),Z3952⟩,⟨Z654,(R u128 Z1652 128),(R u128 Z2903 128),Z4128⟩,⟨(R u82 Z907 82),(R (R Z1983 u47 47) u55 55),Z3341,(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3716,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z395,Z1403,(R (R Z2616 u55 55) u59 59),Z4030⟩,⟨Z721,Z1780,Z2965,Z4162⟩,⟨(R u67 Z960 67),Z2041,Z3488,(R u67 Z960 67)⟩,⟨Z1200,(R u12 Z2242 12),Z3773,Z1200⟩⟩,⟨⟨(R u1 Z426 1),(R u61 Z1467 61),Z2680,Z4055⟩,⟨Z780,(R u98 Z1837 98),(R u128 Z3109 128),Z780⟩,⟨(R u82 Z1010 82),(R Z2089 u33 33),Z3543,(R u82 Z1010 82)⟩,⟨(R Z1260 u17 17),(R Z2298 u47 47),Z3831,(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R Z1282 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R Z2697 u114 114),Z4062⟩,⟨Z785,Z1866,Z3117,Z785⟩,⟨Z1053,(R (R Z2112 u73 73) u97 97),Z3577,Z1053⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),Z2370,Z3903⟩,⟨Z618,(R Z1548 u126 126),Z2795,Z4109⟩,⟨Z811,(R u98 Z1937 98),Z3317,Z811⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3644,(R u82 Z1109 82)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1390 u95 95) u123 123),(R u128 Z2481 128),Z3965⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1736 98),(R u61 Z2919 61),Z4137⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z3434,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3724,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z403,Z1424,(R Z2644 u123 123),Z4039⟩,⟨(R (R Z747 u31 31) u47 47),(R u67 Z1791 67),Z2994,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2046,Z3496,(R u18 Z972 18)⟩,⟨Z1213,Z2257,Z3791,Z1213⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u18 Z1290 18),Z2330,Z3863⟩,⟨(R u12 Z519 12),Z1500,Z2736,Z4068⟩,⟨(R u12 Z789 12),Z1886,(R u63 (R u61 Z3137 61) 63),(R u12 Z789 12)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2122 34),Z3613,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z288,Z1341,(R Z2380 u126 126),Z3913⟩,⟨Z622,(R (R Z1629 u31 31) u64 64),Z2859,Z4115⟩,⟨Z819,(R u98 Z1948 98),Z3325,Z819⟩,⟨(R u82 Z1119 82),Z2179,Z3680,(R u82 Z1119 82)⟩⟩,⟨⟨Z336,Z1394,Z2525,Z3971⟩,⟨Z681,Z1751,Z2946,Z4154⟩,⟨(R (R Z941 u3 3) u17 17),Z2019,Z3449,(R (R Z941 u3 3) u17 17)⟩,⟨Z1182,Z2229,Z3756,Z1182⟩⟩,⟨⟨(R u1 Z411 1),(R Z1446 u76 76),Z2652,Z4045⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1811 34),Z3071,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z985 18),Z2055,Z3517,(R u18 Z985 18)⟩,⟨Z1217,(R Z2275 u76 76),Z3800,Z1217⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u18 Z1302 18),Z2344,Z3868⟩,⟨Z531,Z1512,(R (R Z2750 u119 119) u125 125),Z4074⟩,⟨Z793,(R (R Z1903 u69 69) u97 97),(R (R u61 Z3149 61) u62 62),Z793⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),Z3618,(R u18 Z1081 18)⟩⟩,⟨⟨Z308,(R (R Z1366 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3940⟩,⟨Z643,(R u128 Z1648 128),(R (R Z2884 u55 55) u64 64),(R (R Z4123 u62 62) u126 126)⟩,⟨(R u18 Z890 18),Z1971,Z3335,(R u18 Z890 18)⟩,⟨Z1135,(R (R Z2196 u47 47) u59 59),Z3697,Z1135⟩⟩,⟨⟨Z346,(R u12 Z1400 12),Z2594,Z3979⟩,⟨Z707,Z1777,(R (R Z2960 u123 123) u125 125),Z4159⟩,⟨(R u67 Z951 67),Z2031,Z3464,(R u67 Z951 67)⟩,⟨Z1191,(R u12 Z2236 12),Z3762,Z1191⟩⟩,⟨⟨(R u1 Z421 1),(R u61 Z1457 61),(R Z2671 u50 50),Z4050⟩,⟨Z777,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z777⟩,⟨(R u82 Z1007 82),Z2063,Z3539,(R u82 Z1007 82)⟩,⟨Z1235,(R u61 Z2286 61),Z3826,Z1235⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u82 Z1316 82),Z2359,Z3897⟩,⟨(R u67 Z558 67),Z1528,(R (R Z2778 u50 50) u62 62),Z4103⟩,⟨Z797,(R u34 Z1916 34),(R u128 (R u127 Z3298 127) 128),Z797⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3633,(R u18 Z1094 18)⟩⟩,⟨⟨Z315,Z1375,(R u128 Z2475 128),Z3956⟩,⟨Z660,(R Z1653 u95 95),(R Z2908 u119 119),Z4129⟩,⟨(R u82 Z910 82),(R (R Z1984 u47 47) u55 55),Z3385,(R u82 Z910 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2218 u111 111),Z3718,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z399,(R u12 Z1404 12),(R (R Z2619 u55 55) u59 59),(R (R Z4033 u62 62) u126 126)⟩,⟨Z722,(R u67 Z1781 67),Z2968,Z4163⟩,⟨Z961,Z2042,Z3489,Z961⟩,⟨Z1202,Z2250,Z3774,Z1202⟩⟩,⟨⟨(R u12 Z471 12),Z1478,Z2681,Z4056⟩,⟨Z781,(R u98 Z1839 98),(R u128 Z3110 128),Z781⟩,⟨(R u82 Z1011 82),Z2091,Z3559,(R u82 Z1011 82)⟩,⟨Z1262,Z2307,Z3832,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1285 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨(R u12 Z513 12),(R (R Z1496 u95 95) u125 125),(R Z2699 u114 114),Z4063⟩,⟨Z786,(R Z1877 u33 33),(R Z3121 u123 123),Z786⟩,⟨Z1058,(R (R Z2114 u73 73) u97 97),Z3578,Z1058⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),(R Z2376 u126 126),Z3906⟩,⟨Z619,(R Z1552 u126 126),(R (R Z2800 u114 114) u126 126),Z4110⟩,⟨Z812,(R u98 Z1938 98),Z3318,Z812⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3661,(R u82 Z1113 82)⟩⟩,⟨⟨(R u67 Z333 67),(R Z1391 u123 123),(R Z2483 u111 111),Z3966⟩,⟨Z671,(R u98 Z1739 98),Z2922,Z4139⟩,⟨Z935,Z2011,Z3437,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3733,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z404,Z1425,(R (R Z2645 u119 119) u123 123),Z4040⟩,⟨(R (R Z748 u31 31) u47 47),(R u67 Z1792 67),Z2995,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z981 18),Z2047,Z3498,(R u18 Z981 18)⟩,⟨Z1214,Z2261,Z3792,Z1214⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u18 Z1293 18),Z2331,Z3864⟩,⟨(R u12 Z522 12),Z1501,Z2745,Z4069⟩,⟨(R u12 Z790 12),Z1892,(R u63 (R u61 Z3138 61) 63),(R u12 Z790 12)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2125 34),Z3614,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1349,(R Z2381 u126 126),Z3914⟩,⟨Z630,(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z4118⟩,⟨(R Z825 u76 76),(R u98 Z1950 98),Z3327,(R Z825 u76 76)⟩,⟨(R u82 Z1120 82),(R (R Z2191 u47 47) u59 59),Z3683,(R u82 Z1120 82)⟩⟩,⟨⟨(R u67 Z343 67),Z1395,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3972⟩,⟨Z694,Z1752,Z2947,Z4156⟩,⟨Z948,Z2020,Z3458,Z948⟩,⟨Z1184,(R u12 Z2230 12),Z3758,Z1184⟩⟩,⟨⟨(R u1 Z414 1),Z1447,Z2655,Z4046⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1812 34),Z3086,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z997 82),Z2056,Z3521,(R u82 Z997 82)⟩,⟨Z1218,Z2276,Z3813,Z1218⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u18 Z1303 18),(R Z2354 u62 62),Z3875⟩,⟨(R u67 Z555 67),Z1514,(R Z2751 u125 125),Z4075⟩,⟨(R u12 Z794 12),(R (R Z1904 u69 69) u97 97),(R u128 (R u127 Z3295 127) 128),(R u12 Z794 12)⟩,⟨(R u18 Z1083 18),(R u34 Z2135 34),Z3619,(R u18 Z1083 18)⟩⟩,⟨⟨Z309,(R (R Z1367 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3945⟩,⟨Z647,(R u128 Z1650 128),(R u128 Z2900 128),Z4124⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1979 u47 47) u55 55),Z3337,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2200,Z3704,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1401,Z2604,(R (R Z3980 u62 62) u126 126)⟩,⟨Z718,Z1778,(R (R Z2961 u123 123) u125 125),Z4160⟩,⟨Z952,Z2039,Z3465,Z952⟩,⟨Z1192,Z2240,Z3763,Z1192⟩⟩,⟨⟨(R u1 Z423 1),(R u61 Z1465 61),Z2678,Z4053⟩,⟨(R u12 Z778 12),(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),(R u12 Z778 12)⟩,⟨(R u82 Z1008 82),Z2064,Z3540,(R u82 Z1008 82)⟩,⟨Z1239,(R u61 Z2295 61),Z3829,Z1239⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u82 Z1319 82),Z2362,Z3900⟩,⟨(R (R Z561 u73 73) u76 76),Z1529,Z2782,Z4104⟩,⟨Z805,(R u34 Z1917 34),(R u128 (R u127 Z3299 127) 128),Z805⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3635,(R u82 Z1103 82)⟩⟩,⟨⟨Z320,Z1381,(R u128 Z2477 128),Z3959⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1723 34),Z2912,Z4131⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2005 u111 111) u119 119),Z3397,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1156,(R (R Z2219 u111 111) u123 123),Z3719,Z1156⟩⟩,⟨⟨Z400,Z1407,(R (R Z2620 u55 55) u59 59),Z4034⟩,⟨Z723,(R u67 Z1782 67),Z2969,(R (R Z4164 u62 62) u126 126)⟩,⟨(R u67 Z962 67),Z2043,Z3491,(R u67 Z962 67)⟩,⟨Z1210,Z2252,Z3784,Z1210⟩⟩,⟨⟨(R u12 Z472 12),Z1479,Z2682,Z4059⟩,⟨(R u12 Z782 12),(R u98 Z1840 98),(R u128 Z3114 128),(R u12 Z782 12)⟩,⟨Z1023,Z2093,Z3560,Z1023⟩,⟨Z1265,Z2309,Z3842,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1286 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3860⟩,⟨(R u12 Z515 12),(R (R Z1497 u95 95) u125 125),Z2700,(R (R Z4064 u62 62) u126 126)⟩,⟨Z787,Z1880,(R u63 (R u61 Z3135 61) 63),Z787⟩,⟨Z1064,(R (R Z2115 u73 73) u97 97),Z3579,Z1064⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1331 82),(R Z2378 u126 126),Z3909⟩,⟨Z620,Z1606,(R (R Z2801 u114 114) u126 126),Z4112⟩,⟨Z813,(R u98 Z1942 98),Z3321,Z813⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),Z3665,(R u82 Z1114 82)⟩⟩,⟨⟨Z334,(R (R Z1392 u95 95) u123 123),Z2488,Z3969⟩,⟨Z677,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u61 Z2930 61),(R (R Z4140 u62 62) u126 126)⟩,⟨(R (R Z938 u3 3) u17 17),Z2013,Z3439,(R (R Z938 u3 3) u17 17)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2224,Z3735,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1427,(R (R Z2646 u119 119) u123 123),Z4041⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,Z3001,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z982 18),Z2052,Z3500,(R u18 Z982 18)⟩,⟨Z1215,Z2266,Z3793,Z1215⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u18 Z1297 18),Z2333,Z3865⟩,⟨Z525,Z1502,(R (R Z2747 u119 119) u125 125),Z4070⟩,⟨Z791,(R (R Z1900 u69 69) u97 97),(R u63 (R u61 Z3139 61) 63),Z791⟩,⟨Z1076,(R u34 Z2128 34),Z3616,Z1076⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1363 u31 31) u59 59),Z2435,Z3916⟩,⟨Z632,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4120⟩,⟨(R Z826 u76 76),Z1955,Z3328,(R Z826 u76 76)⟩,⟨(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3684,(R u82 Z1121 82)⟩⟩,⟨⟨(R u67 Z344 67),(R u12 Z1397 12),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3975⟩,⟨Z700,Z1763,Z2958,(R (R Z4157 u62 62) u126 126)⟩,⟨(R u67 Z949 67),Z2021,Z3460,(R u67 Z949 67)⟩,⟨Z1187,Z2231,Z3760,Z1187⟩⟩,⟨⟨(R u1 Z417 1),(R u61 Z1454 61),Z2656,Z4048⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1815 34),(R (R Z3092 u59 59) u64 64),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z998 82),Z2057,Z3524,(R u82 Z998 82)⟩,⟨Z1230,(R u61 Z2282 61),Z3817,Z1230⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u18 Z1305 18),Z2356,Z3881⟩,⟨(R u67 Z556 67),(R Z1525 u62 62),(R (R Z2752 u119 119) u125 125),Z4077⟩,⟨(R u12 Z795 12),Z1905,(R u128 (R u127 Z3296 127) 128),(R u12 Z795 12)⟩,⟨(R u18 Z1087 18),(R u34 Z2137 34),Z3620,(R u18 Z1087 18)⟩⟩,⟨⟨Z310,Z1369,(R (R Z2460 u47 47) u64 64),Z3946⟩,⟨Z648,(R u128 Z1651 128),(R u128 Z2902 128),Z4127⟩,⟨(R u82 Z906 82),(R (R Z1982 u47 47) u55 55),Z3339,(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2211,Z3706,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z377,(R u12 Z1402 12),(R (R Z2615 u55 55) u59 59),Z4019⟩,⟨Z719,(R u67 Z1779 67),(R (R Z2964 u123 123) u125 125),(R (R Z4161 u62 62) u126 126)⟩,⟨(R u67 Z953 67),Z2040,Z3467,(R u67 Z953 67)⟩,⟨Z1197,(R u12 Z2241 12),Z3764,Z1197⟩⟩,⟨⟨(R u1 Z424 1),(R u61 Z1466 61),Z2679,Z4054⟩,⟨Z779,(R u98 Z1836 98),(R u128 Z3108 128),Z779⟩,⟨(R u82 Z1009 82),Z2068,Z3542,(R u82 Z1009 82)⟩,⟨Z1251,(R u61 Z2296 61),Z3830,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1323 82),Z2364,Z3901⟩,⟨(R u12 Z588 12),Z1532,Z2783,Z4105⟩,⟨Z806,(R u98 Z1932 98),(R u128 (R u127 Z3300 127) 128),Z806⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3639,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z323 u3 3),(R Z1388 u95 95),(R u128 Z2478 128),(R (R Z3960 u62 62) u126 126)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u61 Z2917 61),(R (R Z4132 u62 62) u126 126)⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),Z3418,Z917⟩,⟨Z1161,(R Z2220 u123 123),Z3721,Z1161⟩⟩,⟨⟨Z401,(R u12 Z1413 12),(R (R Z2641 u119 119) u123 123),Z4035⟩,⟨Z724,Z1789,Z2981,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u67 Z963 67),Z2044,Z3493,(R u67 Z963 67)⟩,⟨Z1211,Z2254,Z3787,Z1211⟩⟩,⟨⟨(R Z484 u2 2),Z1481,(R Z2695 u114 114),Z4060⟩,⟨(R u12 Z783 12),Z1850,(R u128 Z3115 128),(R u12 Z783 12)⟩,⟨(R Z1048 u17 17),Z2096,Z3572,(R Z1048 u17 17)⟩,⟨Z1268,Z2320,Z3847,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
