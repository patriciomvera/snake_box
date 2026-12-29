import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128654538260526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 5436448843) (lf 1892535)) (node (node (lf 14026924173) (lf 128657222615126) (lf 14026924173) (lf 14026924173)) (lf 106114751783081) (lf 14832804051) (lf 3440943)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 6510338139) (lf 3539297)) (node (lf 12953329817) (lf 11806492703664571351072) (lf 129758144512170) (lf 10469621788))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 8633913990596238000266) (lf 8707854109071898132620) (lf 1056833)) (node (node (lf 5570224147) (lf 16107044960) (lf 5570224147) (lf 5570224147)) (lf 63225878454323) (lf 53332287348821) (lf 3309881)) (node (lf 85232590831888008332066826) (lf 9150418326558640242840) (lf 106390194929471084095471648) (lf 3457393)) (node (lf 1876137) (lf 811075) (lf 1080994218402152652) (lf 12885426206))) (node (node (node (lf 2885902347) (lf 119859653066816) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 62128917192777) (lf 3383707)) (node (node (lf 86321931657363) (lf 16644882534) (lf 86321931657363) (lf 86321931657363)) (lf 8929061901273685835922) (lf 51133398278219) (lf 3293509)) (node (lf 103914386186381) (lf 103366643826842) (lf 1908965) (lf 3383707)) (node (lf 96218610196615) (lf 56630687883271) (lf 132506722107568) (lf 12482723875))) (node (node (node (lf 13758603405) (lf 2031683) (lf 13758603405) (lf 13758603405)) (lf 96768768655502) (lf 133605361377491) (lf 3473695)) (node (lf 47832446984199) (lf 1499191) (lf 53332555816989) (lf 3342675)) (node (lf 10551960966121102950414) (lf 4094009373) (lf 136905372803303) (lf 119856968712216)) (node (lf 11879653543) (lf 8560262142083443769480) (lf 2007157) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 7315529805) (lf 16712016057)) (node (node (lf 14027202701) (lf 14630518874) (lf 14027202701) (lf 14027202701)) (lf 132504104607919) (lf 16443482325) (lf 3211569)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 6376087639) (lf 3424615)) (node (lf 811043) (lf 106115557171361) (lf 1941613) (lf 10469810204))) (node (node (node (lf 7305658333200028598407) (lf 117660227125306) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 43435743043599) (lf 3162371)) (node (node (lf 10134659219) (lf 15436914790) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3506491)) (node (lf 102814874558603) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 1026919682631073954) (lf 1745097) (lf 1974385) (lf 14630469662))) (node (node (node (lf 11476770955) (lf 126456722931776) (lf 11476770955) (lf 11476770955)) (lf 26941189349391) (lf 1728595) (lf 3277077)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094107701) (lf 12765570287955624935450) (lf 3162443)) (node (lf 121508719730829) (lf 1548349) (lf 57731273482279) (lf 3506559)) (node (lf 127005338427527) (lf 5436416071) (lf 63228563054643) (lf 1335374))) (node (node (node (lf 25840603750411) (lf 827470) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688749) (lf 1089988771796639890) (lf 3178789)) (node (lf 100615582834823) (lf 30239992635415) (lf 6510321749) (lf 3490135)) (node (lf 35736342749213) (lf 103916399665309) (lf 132506789159081) (lf 126454038577176)) (node (lf 12416589993) (lf 58829979639883) (lf 136905641320629) (lf 2031651)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 14027432139) (lf 7315628093)) (node (node (lf 936845489046913160) (lf 128657491050586) (lf 936845489046913160) (lf 936845489046913160)) (lf 16174686381) (lf 48934106587159) (lf 3359031)) (node (lf 32437673631771) (lf 106115288703129) (lf 6376054815) (lf 3309929)) (node (lf 1859747) (lf 106115490054320) (lf 7315742765) (lf 131951865233436))) (node (node (node (lf 13490135177) (lf 15369453626) (lf 13490135177) (lf 13490135177)) (lf 11879686315) (lf 12322848423588720590862) (lf 3260675)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 136903762043081) (lf 3408193)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 1089997568963535010) (lf 3449251)) (node (lf 56628540153895) (lf 125358554317000) (lf 13577380161132188991568) (lf 15435874334))) (node (node (node (lf 13624270987) (lf 16644571200) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 63228026216531) (lf 3277083)) (node (lf 47830836387863) (lf 12416622771) (lf 120960977617050) (lf 3359055)) (node (lf 8117414157133615939724) (lf 4362575931) (lf 1612345298024710182) (lf 10200834072)) (node (lf 8486322024707295297670) (lf 7047094345) (lf 1666395090623021106) (lf 14631067738))) (node (node (node (lf 43432789794823) (lf 16107044942) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446957) (lf 6241820755) (lf 3309861)) (node (lf 31338296188951) (lf 1396146124410372118) (lf 6510321693) (lf 3391835)) (node (lf 53330676293663) (lf 864795044787683500) (lf 58830516477995) (lf 16644243480)) (node (lf 15637749897) (lf 99739700883462732043010058) (lf 2040051) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 15906513101) (lf 1711438234393477180)) (node (node (lf 1204243) (lf 827488) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 12617996333166656798742) (lf 3522871)) (node (lf 50029859659795) (lf 136902151184553) (lf 53332555735073) (lf 3244397)) (node (lf 1417379) (lf 869298094524989600) (lf 110016382146554406048989228) (lf 1335326))) (node (node (node (lf 1006739467) (lf 133053390143546) (lf 1006739467) (lf 1006739467)) (lf 11879686285) (lf 62127843434573) (lf 3449251)) (node (node (lf 14161436819) (lf 2031845) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 136903761928345) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 103916399583387) (lf 860261) (lf 3391869)) (node (lf 56628540137479) (lf 43435608825863) (lf 132507057856689) (lf 2031646))) (node (node (node (lf 1207006484530044938) (lf 1876035) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 792729753094504590) (lf 102157552558725185994768402) (lf 3522845)) (node (lf 47832446984211) (lf 12685090997) (lf 1810525) (lf 3244369)) (node (lf 18144022421519) (lf 35738221977629) (lf 62129454243913) (lf 102264782405656)) (node (lf 7046766631) (lf 15638077641) (lf 16309313715) (lf 15435874339))) (node (node (node (lf 11745222795) (lf 14362083414) (lf 11745222795) (lf 11745222795)) (lf 11216124835161333661736) (lf 5973385237) (lf 3162411)) (node (lf 101715094462601) (lf 31339772813337) (lf 121510666338508) (lf 3375457)) (node (lf 10625612834976808796184) (lf 35738222010417) (lf 1630361895557480490) (lf 95667980976156)) (node (lf 58827026571307) (lf 129207314768011) (lf 1990887) (lf 11677728814))))) (node (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 6241755211) (lf 1761463)) (node (node (lf 14027071631) (lf 131955757547606) (lf 14027071631) (lf 14027071631)) (lf 11879702697) (lf 14832836821) (lf 3457327)) (node (lf 7969714099905612644488) (lf 11511025036863824265240) (lf 6510338135) (lf 3162467)) (node (lf 319523) (lf 11806492703664571285536) (lf 129758144315562) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 16644489270) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 44535523139655) (lf 8657969249)) (node (node (lf 3422773267) (lf 16241279072) (lf 3422773267) (lf 3422773267)) (lf 32439284424723) (lf 53332287348809) (lf 3326265)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 106390194929471083827036192) (lf 3482023)) (node (lf 1482925) (lf 630857) (lf 1080994218402152620) (lf 548894))) (node (node (node (lf 5033385995) (lf 12885688384) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 12396716465226540220488) (lf 3178765)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 51133398212635) (lf 3342661)) (node (lf 121508719763613) (lf 103366643761306) (lf 1941733) (lf 3408255)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 1990771) (lf 12483584058))) (node (node (node (lf 112711552966797) (lf 14362001486) (lf 112711552966797) (lf 112711552966797)) (lf 96218677297294) (lf 120410953375891) (lf 3490079)) (node (lf 84023517546404981246148614) (lf 31339772796967) (lf 6241869909) (lf 3359063)) (node (lf 10551960965571011592206) (lf 106115557187765) (lf 132506789404841) (lf 10201333784)) (node (lf 12416524455) (lf 1663051) (lf 7852679253) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 5436448781) (lf 1121530463204868280)) (node (node (lf 14027202721) (lf 14630559834) (lf 14027202721) (lf 14027202721)) (lf 16174686383) (lf 14832803989) (lf 3244337)) (node (lf 1269787) (lf 106115288719513) (lf 6376087631) (lf 3457383)) (node (lf 1368227) (lf 106115557105825) (lf 7584194667) (lf 15369207836))) (node (node (node (lf 10268778631) (lf 119859250413626) (lf 10268778631) (lf 10268778631)) (lf 4094042157) (lf 12322848423588720623686) (lf 3187075)) (node (node (lf 10403094675) (lf 15704342629) (lf 10403094675) (lf 10403094675)) (lf 92487031301390908245950482) (lf 12691760790363645214744) (lf 3522875)) (node (lf 120407060603019) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 1368103) (lf 1876169) (lf 62129722695729) (lf 786462))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 50033618231379) (lf 3326229)) (node (node (lf 1237015) (lf 16644964464) (lf 1237015) (lf 1237015)) (lf 3825639445) (lf 12765570287405265141786) (lf 3195211)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 1612345848116297798) (lf 3539327)) (node (lf 8486322024707362447522) (lf 5973286983) (lf 1666395641519816786) (lf 14362001443))) (node (node (node (lf 43432789794827) (lf 1876046) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622121) (lf 1089990970954113170) (lf 3195173)) (node (lf 118207768879239) (lf 1396146674501828646) (lf 53332555767837) (lf 3539287)) (node (lf 53328528793629) (lf 103916399599773) (lf 9150666052579048063176) (lf 128653061865496)) (node (lf 11879653513) (lf 50033081278475) (lf 136905641074869) (lf 2031779)))) (node (node (node (node (lf 1543626759) (lf 119858981978166) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 14832738507) (lf 1711438234930479196)) (node (node (lf 936845490254889100) (lf 131956025983066) (lf 936845490254889100) (lf 936845490254889100)) (lf 12953460905) (lf 48934106488855) (lf 3408183)) (node (lf 50029859676187) (lf 136902151184565) (lf 6375989279) (lf 3342697)) (node (lf 434221) (lf 106115490054304) (lf 7584194637) (lf 133051376877596))) (node (node (node (lf 13490266249) (lf 126456320278586) (lf 13490266249) (lf 13490266249)) (lf 12684992683) (lf 12322848423038629232654) (lf 3293443)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 119311441666201) (lf 3506497)) (node (lf 981870491076804746) (lf 1414163272302936090) (lf 1089999767986790562) (lf 3187075)) (node (lf 30239724199943) (lf 1630279) (lf 13577380161132188991536) (lf 15704342558))) (node (node (node (lf 11476885643) (lf 639043) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 50033618214931) (lf 3293467)) (node (lf 47832447000599) (lf 12685058227) (lf 120960977551514) (lf 3457359)) (node (lf 8117414157133615890572) (lf 4094124085) (lf 15638257831) (lf 10939990040)) (node (lf 1384489) (lf 7047159881) (lf 16443662547) (lf 786467))) (node (node (node (lf 43433863536647) (lf 16241279054) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446953) (lf 7852433491) (lf 3326245)) (node (lf 48932092846103) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3490139)) (node (lf 53328528777241) (lf 851282596235411612) (lf 1630362445917470794) (lf 10469228572)) (node (lf 8560118009301034123400) (lf 99740291179273090748661770) (lf 2040039) (lf 11677581358)))) (node (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 14027432077) (lf 25636634718)) (node (node (lf 1543675923) (lf 1876064) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 12617996332616565440534) (lf 3178809)) (node (lf 32437673615371) (lf 136902151184537) (lf 53332287299617) (lf 3309933)) (node (lf 1482915) (lf 581699) (lf 132507057873101) (lf 11677319198))) (node (node (node (lf 1812062219) (lf 16644522042) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 53331750412361) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 1117012018962530504) (lf 3195205)) (node (lf 85837127663781805736230924) (lf 102816351084699) (lf 893029) (lf 3416479)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 132506990739664) (lf 11677319203))) (node (node (node (lf 10537246859) (lf 15435874371) (lf 10537246859) (lf 10537246859)) (lf 96768768688294) (lf 102158438002440724053245970) (lf 3359007)) (node (lf 30238650327047) (lf 12685058197) (lf 53332555817045) (lf 3162451)) (node (lf 17044242358287) (lf 4362575925) (lf 62129454243881) (lf 105563317338136)) (node (lf 3825606697) (lf 15638143177) (lf 16309182643) (lf 15436374118))) (node (node (node (lf 11745222791) (lf 14362124374) (lf 11745222791) (lf 11745222791)) (lf 106114751783085) (lf 7852499029) (lf 3244331)) (node (lf 101715094446217) (lf 35737953558569) (lf 121510666338460) (lf 3408225)) (node (lf 10805813401) (lf 35738222010401) (lf 130307900137643) (lf 100066027552796)) (node (lf 58827831877675) (lf 119860459298954) (lf 1990871) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 133052584837166) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 7315497035) (lf 1117025763931635894)) (node (node (lf 14027202703) (lf 133055269191766) (lf 14027202703) (lf 14027202703)) (lf 132503030849705) (lf 16443449557) (lf 3522863)) (node (lf 7969822190145161576596) (lf 11511056563710483300376) (lf 6510338127) (lf 3309923)) (node (lf 352291) (lf 11806492703664302850080) (lf 1062978719843958954) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 105565599039546) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 44535523139599) (lf 8657969217)) (node (node (lf 5570256915) (lf 2031712) (lf 5570256915) (lf 5570256915)) (lf 63225878470707) (lf 53332287348761) (lf 3359035)) (node (lf 102814874558611) (lf 33539064487979) (lf 1859683) (lf 3391859)) (node (lf 1876141) (lf 11953940565911115726914) (lf 1067481769849749676) (lf 639006))) (node (node (node (lf 5033517067) (lf 12885729344) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 16174948557) (lf 3244303)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 12765570287955625001034) (lf 3211591)) (node (lf 103914386137229) (lf 846779546229620890) (lf 2007269) (lf 3441023)) (node (lf 100617059360903) (lf 126458200129735) (lf 64329148555315) (lf 12885426211))) (node (node (node (lf 918828892453707914) (lf 14630469710) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 133605361344659) (lf 3522847)) (node (lf 100615582834835) (lf 31339772796951) (lf 6241869901) (lf 3424599)) (node (lf 1318945) (lf 106115557187757) (lf 136905372803273) (lf 10201374744)) (node (lf 11342766217) (lf 50033081294923) (lf 7852679221) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 7315628109) (lf 7852630109)) (node (node (lf 792721504878035080) (lf 15369715802) (lf 792721504878035080) (lf 792721504878035080)) (lf 12953460909) (lf 9003002018649834406036) (lf 3277107)) (node (lf 17044376608787) (lf 136902151184567) (lf 6376087583) (lf 3506535)) (node (lf 1400995) (lf 106115288670369) (lf 62129722712109) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 12483035194) (lf 92919001325703) (lf 92919001325703)) (lf 3288702989) (lf 100948774286038799349235726) (lf 3195139)) (node (node (lf 12013707411) (lf 15705350250) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3350935)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 30239724216359) (lf 1745101) (lf 62129722499121) (lf 827422))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 63227757764691) (lf 3211543)) (node (node (lf 17044108140563) (lf 16644980850) (lf 17044108140563) (lf 17044108140563)) (lf 7852204085) (lf 121510733439131) (lf 3244363)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 8486285992611741450374) (lf 7047028807) (lf 1666395641519816754) (lf 14362632278))) (node (node (node (lf 43433863536651) (lf 15435874382) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688745) (lf 1744981) (lf 3227941)) (node (lf 963870385950048390) (lf 1396146674501828630) (lf 6510321741) (lf 3211609)) (node (lf 35736342749209) (lf 106115557138589) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 15637815465) (lf 58829174300683) (lf 1117027414004498644) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 12214599734) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 15906480331) (lf 1711438234930479164)) (node (node (lf 936845490254889096) (lf 133055537627226) (lf 936845490254889096) (lf 936845490254889096)) (lf 132504104607913) (lf 12617996333166656897094) (lf 3424567)) (node (lf 32437539397651) (lf 136901614280857) (lf 53332555800657) (lf 3391851)) (node (lf 10773348927599370633250) (lf 106115489988768) (lf 7584194605) (lf 16644276252))) (node (node (node (lf 900812294652502150) (lf 128655343566906) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 1712209) (lf 3326211)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 136903762043033) (lf 3522881)) (node (lf 1286173) (lf 1414162721943142426) (lf 1876069) (lf 3219847)) (node (lf 56628540203047) (lf 47834058006599) (lf 13577380161132188794928) (lf 16107044894))) (node (node (node (lf 13624369291) (lf 14362001475) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 63227757748243) (lf 3391773)) (node (lf 30238650327059) (lf 12148170901) (lf 990912328639266970) (lf 3490127)) (node (lf 18144022454295) (lf 4094124077) (lf 15504007335) (lf 95667712540696)) (node (lf 3288670247) (lf 14027399367) (lf 16443662515) (lf 1335392))) (node (node (node (lf 43433863667727) (lf 2031694) (lf 43433863667727) (lf 43433863667727)) (lf 11215908654132681343016) (lf 6241853525) (lf 3162407)) (node (lf 84122774184073) (lf 1515577) (lf 121510733455517) (lf 3342685)) (node (lf 53330676293661) (lf 864795044384964764) (lf 1630362445917470762) (lf 10469269532)) (node (lf 1400875) (lf 99740291233316286277107722) (lf 2040023) (lf 117659421818926)))) (node (node (node (node (lf 10134560903) (lf 128655075131446) (lf 10134560903) (lf 10134560903)) (lf 8633913991695816810658) (lf 15906611405) (lf 1056881)) (node (node (lf 1812127763) (lf 15435874400) (lf 1812127763) (lf 1812127763)) (lf 32439284441139) (lf 972895731106496662) (lf 3211577)) (node (lf 50029859659787) (lf 136901614182553) (lf 106390194929471084095537232) (lf 3285391)) (node (lf 1417385) (lf 614467) (lf 132507057873069) (lf 12214255646))) (node (node (node (lf 2885804043) (lf 12885540928) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 62128917192783) (lf 3514795)) (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 8929061901273753084066) (lf 977398781112287384) (lf 3227973)) (node (lf 86322065875085) (lf 846779546229620890) (lf 958565) (lf 3506557)) (node (lf 88859811084653856798556166) (lf 47834057990151) (lf 132506990739632) (lf 12214255651))) (node (node (node (lf 112711552835723) (lf 16107044931) (lf 112711552835723) (lf 112711552835723)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 3408159)) (node (lf 47830836371463) (lf 16443220149) (lf 53332555817037) (lf 3277139)) (node (lf 10551960966121102983190) (lf 4362575917) (lf 13282128667113555558440) (lf 10201186328)) (node (lf 7046832169) (lf 14564270217) (lf 133605898215603) (lf 15704342563))) (node (node (node (lf 9597722761) (lf 15369683030) (lf 9597722761) (lf 9597722761)) (lf 11879702701) (lf 7852433429) (lf 3309867)) (node (lf 119307280490633) (lf 35737953558553) (lf 121510666272924) (lf 3490145)) (node (lf 106113677893785) (lf 35737953509409) (lf 129207851638955) (lf 102265050841116)) (node (lf 32438747488267) (lf 128656552321162) (lf 1990839) (lf 15369355310))))) (node (node (node (node (node (lf 1335431) (lf 16644423726) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 6241787981) (lf 16712114409)) (node (node (lf 11879424137) (lf 16644751446) (lf 11879424137) (lf 11879424137)) (lf 12953460911) (lf 14564368533) (lf 3178801)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 6510338079) (lf 3342691)) (node (lf 417827) (lf 106115557171377) (lf 129207784521898) (lf 10469769244))) (node (node (node (lf 13355901063) (lf 12482887738) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 44535523106831) (lf 8657838145)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 63225610002451) (lf 53332287332377) (lf 3391803)) (node (lf 120407060603027) (lf 33539064487963) (lf 63229100089443) (lf 3424627)) (node (lf 1876149) (lf 1679561) (lf 1080994217999302828) (lf 14362001438))) (node (node (node (lf 9597722763) (lf 15369502784) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 16174948553) (lf 3178773)) (node (node (lf 117110136316053) (lf 16644915306) (lf 117110136316053) (lf 117110136316053)) (lf 4094074931) (lf 12765570287955625000986) (lf 3342663)) (node (lf 121508719730837) (lf 102816283967642) (lf 1892455) (lf 3473791)) (node (lf 127005875364007) (lf 126457260597382) (lf 64329148424243) (lf 639011))) (node (node (node (lf 1171471) (lf 786510) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 981902380739747986) (lf 3293473)) (node (lf 118207768879251) (lf 31339772698647) (lf 6241869853) (lf 3473751)) (node (lf 18144022470681) (lf 106115557187741) (lf 136905372803241) (lf 15369175064)) (node (lf 15637749927) (lf 58829174317131) (lf 13724904574675183108148) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 12214452278) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 7315496973) (lf 7852630077)) (node (node (lf 936836692953890952) (lf 126458467762266) (lf 936836692953890952) (lf 936836692953890952)) (lf 132504104607917) (lf 1761367) (lf 3309875)) (node (lf 17044376608779) (lf 136901614297241) (lf 6376054863) (lf 3178857)) (node (lf 1466531) (lf 869298094524989600) (lf 7315742797) (lf 128653330300956))) (node (node (node (lf 11342651529) (lf 12483076154) (lf 11342651529) (lf 11342651529)) (lf 7315267629) (lf 12322848423588720623630) (lf 3227907)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 119311441764505) (lf 3375425)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 1053968771944571042) (lf 3252619)) (node (lf 56628003282983) (lf 1876181) (lf 62129454063665) (lf 1875998))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 63228026200147) (lf 3244315)) (node (lf 30238650343447) (lf 7852236853) (lf 120960977617098) (lf 3342667)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 1612345848116068390) (lf 10200793112)) (node (lf 8486322021408760414342) (lf 5973352521) (lf 1666395641519685682) (lf 14630469667))) (node (node (node (lf 25840603750407) (lf 15704342606) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 5973385299) (lf 3260709)) (node (lf 1253401) (lf 1396146674501730326) (lf 53332555702301) (lf 3359067)) (node (lf 53328528793625) (lf 106115557073053) (lf 1925227) (lf 133051108442136)) (node (lf 15637881001) (lf 58829979607051) (lf 1117027413064843444) (lf 105564793733166)))) (node (node (node (node (lf 4764852231) (lf 12214640694) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 14832771277) (lf 1711438234930348092)) (node (node (lf 936845490254872712) (lf 16644784218) (lf 936845490254872712) (lf 936845490254872712)) (lf 16174686377) (lf 12617996333166656897046) (lf 3506487)) (node (lf 32437673615379) (lf 106115288604825) (lf 53332555800609) (lf 3457387)) (node (lf 1384611) (lf 106115221553312) (lf 7315497005) (lf 286750))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 53331750412365) (lf 3350935)) (node (node (lf 14161240211) (lf 2031717) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 136903762026649) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 827491) (lf 3375485)) (node (lf 56628003266567) (lf 56630151028807) (lf 13577380161131920359472) (lf 16241279006))) (node (node (node (lf 13624500363) (lf 786499) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 63228026183699) (lf 3490077)) (node (lf 47830836371475) (lf 16443154611) (lf 120410617757850) (lf 3539279)) (node (lf 18144022454287) (lf 4094124061) (lf 1908841) (lf 100065759117336)) (node (lf 3825541159) (lf 14564335817) (lf 16309313747) (lf 1876003))) (node (node (node (lf 9961593105863866925062) (lf 119861129461846) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11216124826914795126824) (lf 7852466261) (lf 3309863)) (node (lf 101715094462613) (lf 35737953558581) (lf 121510733389981) (lf 3318163)) (node (lf 53330676293657) (lf 1581121) (lf 1630362445917274154) (lf 10940022812)) (node (lf 32438747504683) (lf 129207314784459) (lf 2039991) (lf 119858445107246)))) (node (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 8633859947400709554314) (lf 14832738445) (lf 1056865)) (node (node (lf 3422740499) (lf 15704342624) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 1777753) (lf 3277113)) (node (lf 50031738740763) (lf 7084382990303170461848) (lf 106390194929471084095537184) (lf 3375473)) (node (lf 1482921) (lf 680003) (lf 132507057627309) (lf 12482723870))) (node (node (node (lf 5033287691) (lf 117660629778496) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 62128917192781) (lf 3547567)) (node (node (lf 10182981059645284720658) (lf 133056342933606) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929043885775664726162) (lf 1794139) (lf 3260741)) (node (lf 103914386186389) (lf 103366643826858) (lf 1876195) (lf 3359103)) (node (lf 100617059377319) (lf 56630151012359) (lf 132506990543024) (lf 12215148598))) (node (node (node (lf 11611119757) (lf 16241279043) (lf 11611119757) (lf 11611119757)) (lf 96768768688270) (lf 120410819158163) (lf 3440927)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 6510321755) (lf 3293523)) (node (lf 10551960966121102983182) (lf 4362575901) (lf 13282160193960214593576) (lf 117657945423896)) (node (lf 7046897705) (lf 15638012041) (lf 1099011914909499570) (lf 15704809578))) (node (node (node (lf 11879440525) (lf 126458199326806) (lf 11879440525) (lf 11879440525)) (lf 132503030849709) (lf 14564368595) (lf 3326251)) (node (lf 119309428007061) (lf 31339772715033) (lf 121510263619740) (lf 3514795)) (node (lf 12953329821) (lf 11806492703664571351088) (lf 129758144512202) (lf 105563585773596)) (node (lf 58827831894059) (lf 1679437) (lf 1892567) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x233e21e85050855 0x196a468c3d70761 0x234e357865b8e82 0x1aba340c7310d01) (w 0x47c0ae48d58e82 0x20ec280817111af 0x1ad246cc8970f72 0x18f435946b58c7e)) (q (w 0x20b246dc663070a 0x12cc1d848dd823e 0x5c428385228967 0x223c08f883291bf) (w 0x238e32d86f891c3 0x1cfc30d48e582c2 0x1d0437c46418c82 0x1be43a0873e91cf))) (q (q (w 0x148c475c61b11d3 0x1a963a086a491db 0x1544385c63b0e15 0x23c620888d091df) (w 0x23ce39f87410e3d 0x98a47ac63f0cc9 0x6d412748f7842a 0x23ee137838491f3)) (q (w 0x1d2a47ec7490c35 0x1996332861b0c7e 0x23fe34187230cc1 0x1e7a480c34f0f21) (w 0x57a481c79b042a 0x7fc1284905823e 0x63c15d800e920f 0x242e1a8837e9213)))) (q (q (q (w 0x24360b780cf02c1 0x1bf2487c7cd001d 0x244e35989118dfe 0xe5a48ac7230da5) (w 0x1bfc36a4917852a 0x18e631c86948dab 0x1ac2471c8e30a41 0x3a358c7390e76)) (q (w 0x1bba48cc1270256 0x246e37c86ef8e82 0x1974353c73b0d4d 0x1f0c48c882a923b) (w 0x1f463e8800e9233 0x246409681250252 0x1f563ea800e9233 0x1b0a3e1c7c3001d))) (q (q (w 0x247e33983a50c6e 0x12ca3a2c7450c35 0x71c12d44af895e 0x248631d86828967) (w 0x1abc348c7410d21 0x18f434b492385de 0x249e33182ef124b 0x1b8a372c7310dc9)) (q (w 0x18e432f46e38e82 0x198c49282f09253 0x1efe3df800e9257 0x186c34187230e8d) (w 0x1a12496c2530d07 0x9ec1ca46858c7e 0x24c637186f8925f 0x422499c73b0e71))))) (q (q (q (q (w 0x18f433149358636 0x1a7439a866a8cc7 0x1bf4290469d832a 0x1f340d4463d8c7a) (w 0x1ae41d247cd90fa 0x65431b8672926f 0xe9416586c30c6f 0xe44118833e8ce7)) (q (w 0x244c1c1493986ca 0x24f614483909277 0x1b4249fc6a70d25 0x1bc2368c6f90e82) (w 0x158443f47418e76 0x187c45249419106 0x251631188a49287 0xe52340c6810d29))) (q (q (w 0x51c0644947851e 0x2a4064c2db0916 0x1fcc289879a8917 0xe0c46a873e9293) (w 0x252e1af88d58c36 0x25364208451109d 0xc0a46dc8db02c1 0x3a181c8b70d3a)) (q (w 0x149c3d947c98f92 0x2546293889e929f 0x254e3c381131111 0x255612988ff02c1) (w 0x15b20e6c18b0399 0x255e2df85bd07b2 0x25660df828104c1 0x20cc3d881110f19)))) (q (q (q (w 0x1d2637f874892b7 0x232a4aec66502c1 0xf6c2e04945928a 0x18ec390495f87ae) (w 0x1542c185328c77 0x1e1c27388888a67 0x150c20c85a68e43 0xd5c0ff833292c3)) (q (w 0x1eac289886692c7 0x1c9e398872692cb 0x126024804f0119 0x16924b3c5890b79) (w 0x7bc2e085bd0832 0x14143d249698342 0x223a4b2c9650a0e 0x1a4a4b5c813036a))) (q (q (w 0x150c2d246938e76 0xb4416c83408b4b 0x25be340825492db 0x19a44b8c7330c51) (w 0x8044b9c1950002 0x1cec392497583f2 0x25de0ff82548e4b 0x25e646085ff110d)) (q (w 0x25e42f985f510fd 0x25ee2fa888492f3 0x17ec443497d8be2 0x22124bfc97d119a) (w 0x20824c0c8110bfa 0x26064c086030bf6 0x18a631586290001 0xa94197893f05e1)))))) (q (q (q (q (q (w 0x24fe11882208c57 0xe420e5c18b0395 0x6740cf829506e6 0x20ec0ff88069307) (w 0x18fe31f86aa930b 0x1aae43185f510e9 0x14c24c3c1b50aa1 0x161a4c4c1910a7e)) (q (w 0x229202ac05300aa 0x1442c3498b8bea 0x85412f498d809e 0x7ae0f58106931f) (w 0x26462fb85f51021 0x264e2f985f10a61 0x14c62fe86010a61 0x1c5a4cac12f09a1))) (q (q (w 0x8dc12f47178e46 0xa9419849978466 0x266e0ff85769333 0x23238ac73b0e29) (w 0xa0c130499d8526 0x25e4293897e933f 0x268e31f832e9343 0x1b6e35c87330db5)) (q (w 0x1862364c7330d91 0x162c2da49a58b16 0x1c263988708934f 0x93a4d4c4830761) (w 0x1a4c37846818d02 0x2124293884a8d27 0x26ae38b85768de3 0xe523a9c753001d)))) (q (q (q (w 0x1ae24d6c39705b2 0x1ae61d2800112e2 0x25c614e82a312e5 0x3a4d7c2dd0bdd) (w 0x7a41904197832e 0xec2190c3950726 0xae41a349b187b2 0x26ce1b283428573)) (q (w 0xbc248fc91f0329 0x14fc29746818d02 0x68401983b08a5f 0x24ee49d851e8067) (w 0x13ee27d83ad09f9 0x104e26b841309a1 0x13f628880d102b9 0x1d0a4dac8eb0a3d))) (q (q (w 0x186c26289b78e82 0x140430f84df1373 0x131c34982ec9377 0x1ae2349c451054a) (w 0x5824dec3e507d6 0xe024dfc2ed1252 0x16f24e0c62106be 0x162c2b949c3852a)) (q (w 0x271e2b085c0938b 0x272624c89310a45 0x1ae24e5c17d0725 0x1322225c4530896) (w 0xcfa4e6c3e90226 0x57216bc2d705ba 0x137c26449cf8222 0x131c48d851e93a3))))) (q (q (q (q (w 0x18d435686ce9237 0x16c24e9c00107e6 0x1d124eac5590882 0x1a5617686950e62) (w 0x572398c9250dd1 0x24a417649258cca 0x275e14c87ee9253 0xe5a4ecc43d0b61)) (q (w 0x187c3fc49db8526 0x186c3a486e893bb 0x186a4efc4990e93 0x13c44da49e18e86) (w 0x279626f89b493c7 0x1d0a4f3c3671395 0x186c39cc7390e76 0x1b0c1d247438c26))) (q (q (w 0x277e06f89de8d87 0x18624f4c7370c29 0x239c28e46b18d62 0x1bfc374473f8e7e) (w 0x186c39c86188dd3 0x239e31f874a8e73 0x1a624f5c61b066a 0x5dc4da46998d6e)) (q (w 0x1bfc39e861893db 0x1cf628f86fd8dfa 0x5724f7c69905e1 0x23cc30d49f181be) (w 0x1af635e83a491e7 0x24c624c89310a39 0x186a360c6c10749 0x7642af49f38a1a)))) (q (q (q (w 0x186a4fac54b0aa2 0x1b6c1d2473f8e7e 0x275e0b889d68db7 0x135a379c6ff0de5) (w 0x239c30d49f78262 0x1d1e3a3861a91cf 0xbb2369c6d30e46 0x15c1fd472381be)) (q (w 0xcc24fcc5810afe 0x23a429049fb91ce 0xe42474c4df13e6 0x26dc26349f38692) (w 0xd9c1a049b78c36 0x27fe1dd842a93fb 0x14ba500c3bb119d 0x62c0e8452f8322))) (q (q (w 0x17b62a285ec83a3 0x86a15fc18f057d 0x63410e421b831a 0x8860c68220843b) (w 0x73a10fc18d043d 0x63c16041cf8316 0xaf60c782bc8583 0x15aa2f7c5450bdd)) (q (w 0x150c2d3456b8a82 0x16862a185a08b4f 0x15b22d1c5430b45 0x6444c9456d8a82) (w 0x24fe0c6893e9327 0x26ba298c1910a61 0x61410349af8912 0x237e31388de840f))))))) (q (q (q (q (q (q (w 0xfca1fac39d07e9 0xe741f843f3873a 0x8260c2820887e3 0x157a2aec5390ab9) (w 0x14f42f3455f8a72 0xab60c382ac8bcf 0xaa2155c1870555 0x60c0dd42a9830e)) (q (w 0x166629d85988377 0x116222ec39f08b9 0xe7c22d4459873e 0x8160c2820488b7) (w 0xf0a0dec1830379 0x62429543c38736 0x14a60c485288a57 0x2432296c1890a59))) (q (q (w 0x143446b490d8a0e 0x274628089d091af 0x274a181c7e90605 0x64429949d3873a) (w 0x25d60c289748a67 0x26f24e4c5031391 0x189c49d49bd873a 0x279628089e49277)) (q (w 0x24c2225c39f0895 0x140448d49318a06 0x246e310894a8a03 0x2474c50711d1) (w 0x18d400046338c66 0x18b631680008c6b 0x2317c62f0001 0x19a40ca40018c62)))) (q (q (q (w 0x19a633581948c63 0x652335c66d0329 0x19c40ca466d8cde 0x19be35d83a4832b) (w 0x186a1d2c6bf0749 0x1cec32a461b8e96 0x195e37f86568cab 0x1c0a32cc6b70cb1)) (q (w 0x1ccc33a46718e66 0x19e639986788ceb 0x18b235bc7350d95 0x1cd4334462d8e6a) (w 0x19be39a866e8cd3 0x19aa317c72f0c5d 0x1cbc35e466b8e5e 0x638e80008d77))) (q (q (w 0xe92336c71d0cd9 0x1bdc32943a58e3a 0x199e37b86668ca7 0x18ca35ec6f70dbd) (w 0x1bdc36046338dee 0x192e356864a8d7f 0x1a8a33fc6ad0cfd 0x1ab431a46a38d5a)) (q (w 0x62e0c5800e8c6b 0x3a0cdc19b001d 0x63400741918322 0x63e0c7800e831b) (w 0x3a0ccc199001d 0x1f6c00746ad8f32 0x1b2e3f3800e8d83 0x3a36fc7e3001d))))) (q (q (q (q (w 0x1fac00746f78eee 0x3e3ef800e8dff 0x6a2003c0070351 0x340d4400b8016) (w 0x6a61d0852a801b 0x14b2294c3a10a51 0x14dc0d4452b8742 0x14a629b85288353)) (q (w 0x26ba295c5370a55 0x1884485452d8a8a 0x1c7628889f08e07 0x2792029c0530a65) (w 0x14444ef45338c3e 0x1a4e28486928e5f 0x10ca399c61f11d1 0x2454265849b02b6))) (q (q (w 0x1d143a387410dca 0xfa44ff473593c2 0x2c003818e8e77 0xd04119821e8e97) (w 0x2405b8777868e 0x1f6e32086ae8f33 0x1a3a3efc8f30b69 0x1c5c3a347e38c66)) (q (w 0x1f9e4008803138a 0x58406e80d70c69 0x23a61ae86368fd7 0xe12358c6b10705) (w 0x18d4370490b8fb6 0x247e0fd891e9297 0x1f7a4d7c2f513e5 0x112426847df8b16)))) (q (q (q (w 0x26f24efc4970216 0x1ad41c049e588ae 0x1f6e3ed838093e3 0xe524f9c5c70c2d) (w 0x27fe1b381510112 0x125a501c2350b4d 0x840c54a0581a6 0x282635f8710940f)) (q (w 0xe52505c0d71379 0x16c2506c28f06ca 0x162c2d84a0f91e6 0x284e08584d09423) (w 0x10ac22483e3099d 0x23f437286d50936 0x16742de4a158e8a 0x44c27384c6942f))) (q (q (w 0x1b6e36d845a9433 0x14724dcc3e91371 0x244424a84c50846 0x278447e86e50e82) (w 0x1c435c4a1b8e8a 0x1cfe21e873e943b 0xe0250dc4511435 0x1c642cc4a1f82ee)) (q (w 0x288614c83948e33 0xec2511c5290b99 0xa642e04a25888a 0x12640098432944f) (w 0x100c2154a29877a 0x4c31a4a2b880e 0x28b6218842b007e 0x1162154c2e50551)))))) (q (q (q (q (q (w 0x28be2e685cb014e 0x28c62cd83f70afd 0xe5a519c36d0015 0x28de0bf8a358532) (w 0x10c4215803f07e9 0x103420185729473 0x28f631b87129477 0xafa51fc06b0d71)) (q (w 0xd1c1a18a4185a6 0x238e471815c9487 0xd0a522c6af0709 0x292610c8a478252) (w 0x292e26980b708d1 0x26f2526c35111a9 0xeec24a4a4f81ba 0x131408c8a4e94a3))) (q (q (w 0x1e62529c4c70936 0x122c08447998172 0xd0a245c393020e 0x134a52ac3650422) (w 0xff42694a5787c6 0x13dc27a83b094b3 0x161c20e8a0294b7 0x19ec1034a038afe)) (q (w 0x1b2449b4a5d8cd6 0x18f447e4a5f9472 0x2826504855c8c7b 0x1482530c60d0ae5) (w 0x1bf627883570dfa 0x298e22a80d70935 0x113421d8437147d 0x298c24a842b0866)))) (q (q (q (w 0xec2514c3bb1452 0x201a256c4b1095a 0x128428e44b18be6 0x12dc1d84a3f89d2) (w 0x284c38e44b78972 0x285424d851b0892 0x17dc3f680df0e5e 0x1b943fb88070776)) (q (w 0x12e647e86630e8a 0x1fd2509c31b072d 0x201c25c8a158bea 0x12c43ff879b0ff2) (w 0x12840358a1c8973 0xeec5318a290866 0x234250ec4370876 0x2572468c483082e))) (q (q (w 0x287424c84250a36 0x1fb43fa80df0776 0x1fc43fd85f70bea 0x1b9440288070f76) (w 0x1ffc3a389150e8a 0x51c0844a298962 0x296c018831b0732 0x275c3bc87550fde)) (q (w 0x5940b5816f02e2 0x13643fe8a290a42 0xe6647e8911100e 0x147c1d889d712bd) (w 0x24441cc849f0906 0x12c44c48a3111fa 0x122a1ccc4d90ffa 0x1fbc52d80310636))))) (q (q (q (q (w 0x5bc0b887790eaa 0x2444290816502d6 0x10f439f88fd093e 0x201c3fe83991006) (w 0x1e6c25c84d90ff2 0x292c26743998fee 0x12e61a883808917 0x17323aac3510705)) (q (w 0x18dc10285e50542 0x19fe3dd87fb0cfe 0x1b0c27485e30c25 0x16d4112855b0cfe) (w 0xf9c4ea85750b62 0x1f9c21e858b07da 0x149c3f887fb1006 0x1c9c32087370e3e))) (q (q (w 0x20044f087150e8a 0x108c5308a2e8cff 0x10aa3bcc9f50776 0xeec37486d5143a) (w 0x6ec31986768fcf 0x12641f681d90032 0x152c2a88a630e5e 0x1fc43fd83bb0fce)) (q (w 0x6ee37485270f76 0x128435f871113e9 0x1f9c0dd83e70946 0x1eec3f887fb0776) (w 0x16a43848a150a4e 0x1ffc33f88fd0e8a 0x200440288070962 0x6ee3cd87f90732)))) (q (q (q (w 0xcfc1a180b5057d 0x1c431a86ce8733 0x298c2188a3900d6 0x19e410243e78776) (w 0x1c9c2e544b18c62 0x4644de467f8e8a 0x1bcc52984c7077a 0x23f44dd879b0dd2)) (q (w 0x128c22887bb0ff6 0x6ec26f8a1b0942 0x201c50a87f9100a 0x1e6e01781068377) (w 0x29423ddc44f13c9 0x16fa3a4c74908a2 0x33c0ae47e7886a 0x105e20b83b08fdf))) (q (q (w 0x6ea3fbc43d1421 0xe420ddc8070be2 0x19a434447f986ca 0x129450247fb84ee) (w 0x1ffe05883408ffb 0x134a400c5e10c15 0x9cc31b480394b6 0x37c0b0495f84e2)) (q (w 0x275e18683929377 0x1cae35f872b0bcd 0x186430982cf08ee 0xe9c1d684ba93cb) (w 0x28461018578940b 0x125a394c6e90e51 0xdb40a54a1588a2 0x287606982ee9437)))))))) (q (q (q (q (q (q (q (w 0xcca0ddc1bb0fe5 0x27740dd47f38c7e 0x9d634482748377 0xa341ca46698cd2) (w 0x102c23c86728d13 0x4e409b81db045a 0x19ce0b8879c88f3 0x9824eec215068d)) (q (w 0xd5c30c4a29850e 0x292e03a880e945f 0x294608b811b0c69 0xd6c1c082cd0c2d) (w 0x99c135863094a7 0x46408e863294c3 0x99c135819494cb 0xd0c169834694cf))) (q (q (w 0x3400587be94d3 0x1702535c0071032 0x1ec1304a6d8516 0x29c6145825e94df) (w 0x97a539c2150685 0x24fc1314a7584fe 0x16243f3493f84c2 0x14bc2ef86048fcf)) (q (w 0x29e615a833e94ef 0x161c2c0841507f5 0x29ae40c8a6a87f7 0x29ee3ce816f1029) (w 0x29f61498317072d 0xdb453fc3110725 0x2a0e1b683929503 0x208a542c62711f9)))) (q (q (q (w 0x29aa543c4a51322 0x54a544c36f06da 0x73a055c1510156 0x10f440741e783ce) (w 0x2a360e1825a9517 0x2a3e1a180b5067d 0x2a46188831714d5 0xdd2549c68504a1)) (q (w 0x2a5e11b8a9585a6 0x63a491c9230709 0x120420b4a998162 0x185220bc4d709a6) (w 0x89c4b94a9b8b22 0x2a7e1098a42953b 0x2a860c6818b04c5 0xafa491c2fd1245))) (q (q (w 0x2a8e1a1834706c6 0x2a960db81af12e5 0x1532553c6790c61 0x1c942e74aa98aae) (w 0x2ab6342824e9557 0x25ca557c2a505d5 0x1fe24b9c3a10a6e 0x10742c247f9851e)) (q (w 0x169a2c2c3f709a6 0x12042694ab1847e 0x11a2559c9f708d2 0x6d444e4ab58902) (w 0x10d42ab85c0956f 0xa741a9832e9573 0x2af629385cc9577 0x2afe2c084150b0d))))) (q (q (q (q (w 0x10c24a4c9490375 0x1a0c12a4ac18776 0x2b0e03a895c8d07 0x125a55bcab71029) (w 0x5bc3d34ac581be 0x1d840b787a8958f 0x1e9408887809593 0x4443c84acb904e)) (q (w 0x147a566c8370f6a 0x16742c04acf89e2 0x26fe06f89be95a3 0x10ba569c61d0b61) (w 0x188c4ec4ad5887a 0x1604558834293b3 0x268c30d4ab1957e 0x1e8256bc3511347))) (q (q (w 0x19f256cc83d00ea 0x213a56dc2050c66 0x1c3654add850e 0x1a56fc8b50016) (w 0x1f0a570c28104f6 0x1f0e418800b000e 0x1c0c6818b04b5 0x1ebc0054ae38016)) (q (w 0x2b9e3d7800695cb 0x2b965738ae50d59 0x97c12d804d140d 0x1f0e00687c2940f) (w 0x2b8a573ca8f140d 0x2b9c1a14ae3801a 0x2b92574c20b15cf 0x1692572c7af001a)))) (q (q (q (w 0x2bae2de85c10832 0x20fa576c0b909ad 0xcfa577c8490776 0x78c12d42d985b2) (w 0x265c1a14af183d2 0xb4416c4af38416 0x2bd61f4842a85b3 0xff626b841307f9)) (q (w 0x1e1257bc2bf0681 0x203a57cc4df09e2 0x149c40d4afb8776 0x25420d806495fb) (w 0xd8c1c94065811a 0xfac1f2844a95ff 0x2c06143839687d7 0x97a581c02f0201))) (q (q (w 0x2c1e1098b0580f2 0x161a1fdc21507f5 0x17e453b4b09842a 0xd8c5788ae294ef) (w 0x2be43904b0b86ca 0x2be618c83968e43 0x29ba586c58b0f65 0x6345728a6f8382)) (q (w 0x62a587c20b0426 0x97c12d807b00f2 0x1e43564b0f961e 0x1ec12c4b1180f6) (w 0x982589c2830382 0x2b4258ac01f004a 0x10f42904b17841a 0x98402782209633)))))) (q (q (q (q (q (w 0x78c0ce8af11637 0xa5c5724b1d83d2 0xc40814b1f8522 0xb1404f82a89643) (w 0x2c8e2b085bc8553 0xfa447e86d5085d 0x10d431e4b258a16 0x2ca61f484c8964f)) (q (w 0x283a595c4470761 0x15d2507c61d0b16 0x137c3d44b2d83fe 0x187c3108842965f) (w 0x189c17e890a9663 0x23bc3a3490b82ee 0x129445248ef8a4e 0x2cd64438b338ee2))) (q (q (w 0x2cde3ae84a510c5 0x2ce644f84a50ed5 0x2cee3b784a51145 0x96a59ec2870721) (w 0x17dc3dc4b3f809e 0xdbc1b68ae49683 0x2cfe59f82609687 0x2d1618c831315c9)) (q (w 0x1fba5a3c56715d5 0x134439047ef82ce 0x188c3694b4989b2 0x248402282508da7) (w 0x137c364874707ea 0xe7451f851d126e 0x16d429c859311d6 0xed447986230b6e)))) (q (q (q (w 0x1414369842f0862 0x28222c9c43d0c46 0x1b2629c839b076a 0x1b4e18d83670725) (w 0x23ae21e87df0b25 0x23ce14a828f14d5 0x29aa504ca8b103d 0x422545c28d0526)) (q (w 0x12dc18a8b4b8186 0x264e29f8992969b 0x2a42298c53f0a61 0x5f45404a918616) (w 0x29f60c08a7c9503 0x1d52369c17d0da5 0x18744d347558c42 0x1d2e006874a934f))) (q (q (w 0x2b125a7c61d1349 0x142450a4ac58a22 0x28561068a748a13 0x2732029c53f00a5) (w 0x142c39d49cd8a16 0x28662868a188e77 0x241251fc503147d 0x144453149058a1a)) (q (w 0x26ee28889ba94c7 0x25ca542c5071509 0x188c58c49738312 0x287e3138a1e9633) (w 0x1caa36dc39f0db5 0x188c3fb472b8a7a 0x1d2628587488fef 0x2d1a56dc18515b5))))) (q (q (q (q (w 0xeec3644b47833a 0x2d360d38b4c8d93 0x294a39fc6230e7d 0x60c5524a538c42) (w 0x1fae28887ea954b 0x1cd24f6c62713d9 0x144c1f347358a26 0x23ae30e88ea87cf)) (q (w 0x28fa4eac62313a9 0x140c3fe4a3f8c3e 0x2b562828ad48ffb 0x2a7a58cc5051631) (w 0x5fc4ff4a9f8012 0x1cfe282873e93ff 0x1bf24dcc50b1371 0x188452646fd8c3e))) (q (q (w 0x2b5e3108ad6949b 0x2352281c50311d5 0x191403b48eb869e 0x20c43e14b518c5e) (w 0x2d4e26c84d08f87 0x8825aac5270a99 0x2d5e12d8b3f046a 0x153a1d3c3a70b49)) (q (w 0x6ac13045a58776 0x150c2de4b5980ce 0x18040e64b5b8a82 0x6fc4ab41cd833e) (w 0xe9c2b64b5d838e 0x15b621e87a4874f 0x16042bf80570435 0x157651e855c8437)))) (q (q (q (w 0x28f62c08abf0b4d 0x2c5afc00d1541 0x2d8613d828115c2 0x1c005800d0dfd) (w 0x142443c4b639172 0x132a5b2c8a31112 0xfa42bc4b6787d2 0x2dae04185c096d3)) (q (w 0xd25b6c21515cd 0xd8c571403587be 0xa641c843df86ca 0x172e22885ca96df) (w 0x6421b0c3610329 0x14fc003800b001a 0x2dce157874a96e3 0x2dd63c984e71129))) (q (q (w 0x1145bbc2270961 0xa041c84b79830a 0x2bb41a04b7b8632 0x7244c44aed825e) (w 0x2dfe1438ae696fb 0x2e06087810d0c69 0xe4a5c1c12d09a5 0xa4c5724b858302)) (q (w 0xe4c1cb836506c6 0x5940ba87a1170f 0x2e2e1fc89f69713 0x2dca5c6c3bb0f49) (w 0x2e3e1a3834306d6 0x7145c8c07b04c5 0x2e560bf83949727 0xe4202cc0590275))))))) (q (q (q (q (q (q (w 0x1ec3564b978526 0x2e6e4af86c29733 0x173a5cecb150d59 0x1e413147298e52) (w 0x2c161458b04973f 0x2e8651e823b0b01 0x2baa5d1c28b04c1 0xf8c26b43a7874e)) (q (w 0x2d4e2248b52974b 0x1d3a5d3c2811519 0x1dcc0b98b89062e 0xd941b18ae506ce) (w 0x2ea60978a069713 0x2c9a5d5c083072d 0x2c9e278861f12ca 0x1eac5c483670ee6))) (q (q (w 0x16fc2c48738975b 0x187c4b28349175a 0xa541b3877309e2 0x1eac1b2836315ca) (w 0x187c2b6863c8e73 0x1eac27889651712 0x1ce43da83670ee6 0x1ce610a8ba68adb)) (q (w 0x2dc25c4c2a505d9 0x1d4a5d6c2d915e2 0x1c3b3800b001a 0x1c00747538ece) (w 0x2ebe456800d0016 0x6325d8c20b151d 0x1f225d9c00d000e 0x21ac006800b000e)))) (q (q (q (w 0x21b40da880e976b 0x2ee6293888e976f 0x2eee43383e91111 0x1d7a5decb5b15c5) (w 0x20725dfc0df019e 0x1f525e0c80903fe 0x1f56005800d000e 0xc010822104bd)) (q (w 0x2f16089877c9787 0x2efc3ab80d11021 0x1f5644d87d4977f 0x2c00680070d81) (w 0x3456f46c19152 0x2b7e0da89549153 0x2392556caad0c35 0x1d1a472cb1900ea))) (q (q (w 0x1d42194bc78c3a 0x37c1774bc98776 0x93c01e8a9c9797 0xbd41c74bcd84a6) (w 0x24ae06f892a979f 0x2f463d5807510cd 0xe025e9c26f0705 0xbc25eac2fd02da)) (q (w 0x1041034bd78546 0x6525ecc32f0662 0x2f6e29e81d7059a 0x2cc45eec96511f9) (w 0x2f8603a895497bf 0x17b25f1c61d1141 0x18427c4485890a 0x2d9227cc14f0296))))) (q (q (q (q (w 0x6b41294b658dd2 0x20740da88ba97cb 0x2cb25f3c253120e 0xa1c1ca4be98b16) (w 0x90411d809297d7 0x2fb60e082608483 0x218a5f7c9650c81 0x10f443c4bf1887a)) (q (w 0x5c43d34bf390c6 0x1afa5fac83f10f2 0xd6c4744bf789d2 0x2fe621f86c291d3) (w 0x15da5fdc23f15cd 0x257c3964bfd83ea 0x300601e820897ff 0x300e27684e90d85))) (q (q (w 0x2ffe1668bff0bcd 0x94a602c3f90b0d 0x2fda600c24f1802 0x9bc3fa4bf789da) (w 0x302638281a8980f 0x6f2605c2b30681 0x4944874c0d8032 0x304603a8862981f)) (q (w 0x218a609c4651329 0x85c12f4c15876e 0x30661a4838e982f 0x1e0a60dc7170ae9) (w 0xd241b38b4f09e2 0x307e4b28a4c983b 0x2b5a610c11b0c51 0x19ac38c4c2392ca)))) (q (q (q (w 0x2c8c11a8aea8e33 0x162c60d8bc6984b 0x1fce3f9861a984f 0x30a6142827f0f99) (w 0x1f6e28381710fb5 0x155c4b34c2b90f2 0xd443108c2a92cf 0x30b62f888869857)) (q (w 0x30ae3d38c2b107d 0x894335867b17b1 0x2b5c0b8863f149a 0x21ec4b288790c36) (w 0xbdc1a886210f96 0x1e9c41f8c2b05f6 0x30b44088885054a 0x1b7422c4c2f848a))) (q (q (w 0x17342e8866d0bc6 0x1c940fd8117023e 0x18844f08ad713f6 0x544ae466d86a2) (w 0x45c4b980db05e2 0x5c434c820303f6 0x186c56b89fb0cda 0x1f2c43d896510f2)) (q (w 0xbdc15283510c42 0x30b44428c2b05f6 0x20a441f8811185e 0xb94492466d8f4e) (w 0x187c43c4ad793f6 0x30be18b87cc9857 0x2a041ca839706de 0x170c4bf4c3182fa)))))) (q (q (q (q (q (w 0x30d60d5825a9867 0x1f3261bc2871729 0x30c4540828104f6 0x19c0d582589873) (w 0x2efc4868c3b85e2 0xcbc61c81f50ebe 0x23d434c863f0f06 0x187c4fd861b0222)) (q (w 0x2214152896510f2 0x20a43d382871022 0x21e430f8694987b 0xa1c1c882f512ca) (w 0xd5c3c18c39177e 0xa943d38c3d0692 0x30cc4148811110a 0x36c314466d8cda))) (q (q (w 0x9760fa825c9873 0x26c00983cf0d71 0x185c205803908fa 0x57c0ae851f0a42) (w 0x244439b8139026e 0x1aa435286570cc6 0xd5c08884f10662 0x3b201cc61f0a0e)) (q (w 0x10fc5cd409b8182 0x79e01081e68273 0x18c2205c1f51869 0x19c12f447d8cea) (w 0x1bc06d81608ceb 0x198c08b811b0c52 0x23545428ad714c2 0x1f6a352c1710fb6)))) (q (q (q (w 0x2932352c6a505ee 0x1a9443c4ad784de 0x1f2c43d885512ca 0xd4431087f51022) (w 0x19b441487a7107e 0x15441e6855e8d4b 0x17942e64b9b8a9a 0x18cc38381950a52)) (q (w 0x6cc0d6809d0c6a 0x30d61528aaf1712 0xe5a618c2651861 0x30fe0bf8c3d85ea) (w 0x310612a815b05e1 0x3082621c17f071d 0x9945f24c21822e 0xc6c314838f0c62))) (q (q (w 0x1d7c06a80db02ca 0x2154486816302be 0xca460887cb10f6 0x18c25f2c34906a6) (w 0x6cc0d68c459842 0xcbc55d8c4106aa 0x18fc34c868513d6 0x30c41294c478c36)) (q (w 0x266408887830d0a 0x30c63d3861b0c7e 0x18cc3838bdb1445 0x6d40d98c3514a2) (w 0x3044486875f1862 0x23f43318999022e 0x1c9c30d863f0d32 0x7fc0fb81fd0e8a))))) (q (q (q (q (w 0x1e9c30f82a5188e 0x2f9442a887b0f96 0x1a1462381fd03ee 0xa9447e861b0cc6) (w 0x187c44385f1110a 0x21ec42a896510f2 0x19b43fa88110f96 0x19b63d386a51052)) (q (w 0x25c2352c0d51871 0x7dc0fe81b3035a 0x2f9618983929447 0x268a618c4df0c2d) (w 0x1a431949a383fe 0x7dc1274c3580de 0x31265df87a69873 0x12aa3edc6270fb5))) (q (q (w 0x2caa255c66f0dda 0x17dc44346ed888a 0xcba625c66d1657 0xa443e64c4d83fe) (w 0x149c6134291852e 0x2d765ae825a989f 0x3082628c5270ba1 0x9540af895d0032)) (q (w 0x248447e866300ea 0x1c4c5cd4c538e8e 0x299a62bc63718ab 0xfa44cd4c59986a) (w 0xab63f182ac9337 0x2baa3f1c4df112d 0x84c5234c5b8416 0xd1c1198374948f)))) (q (q (q (w 0x2c6443a4c5d8682 0x18bc327812298bf 0x193e03a88748247 0x23fe0b088ff04a9) (w 0x31861dd88ef118d 0x318e5358567103d 0x6ac12582610375 0xab2632c26500ce)) (q (w 0x2d1a156c1870146 0x2a4c30d4c67842a 0x37c494871c9527 0x31a61dd89869253) (w 0x48a635c2f70c61 0x2e42636c06b00e2 0x8dc5914b91842a 0x10ec4e44b23847e))) (q (q (w 0x10c24e4c3b50946 0x23b44ae86d50926 0x114450c4c6f91fa 0x292e525879c9433) (w 0x123c5df80d30e9d 0x31ce03a816098e3 0x9bc46a4c7581a2 0x2ece0058bb298ef)) (q (w 0x131a63ccb810d85 0x4ca248c6f30922 0x24b2099c00d0016 0x1244492492d836a) (w 0x1ae2248c9b511fa 0xeec4774c7b887e 0x22d44544c7d836a 0x233463088c09153))))))))) (q (q (q (q (q (q (q (q (w 0x31fe1af879098c3 0x244e58c891311f5 0x32063a58bb3068d 0x13ae27784eb0d85) (w 0x2492277c11f0921 0x198c5424c83823e 0x57c1948a92990b 0x2b2c3f94a93990a)) (q (w 0x21dc06f8812990b 0x322608c86b8990f 0x124431e811918f5 0x132263dc4a10946) (w 0x278431e87410802 0x83c1a14c8b89ba 0x303e0948c0e991b 0x232647c435011d))) (q (q (w 0x3b40824c91805e 0x32564748c029927 0x53264bc11f1011 0x231a64cc4f5018a) (w 0x189c5494985930a 0x19340714a9382e2 0x1936061810481c7 0x314a64dc2c50605)) (q (w 0x198c530815f0652 0x5c43138a851526 0x1caa542c34b00ea 0x25bc1784a9387a2) (w 0x314e166861492df 0x27ea63bc62518ed 0x10f43ef4c9d854a 0x246e0ba891a993f)))) (q (q (q (w 0x1eee26487bb098d 0x15422d2c1b50b49 0xad41a04ca18776 0x329601e86329947) (w 0x329e1b5836915c9 0x32a6437858b10e1 0x1f32655c8d10299 0x3437b4cad86d2)) (q (w 0x23b237bc00b000e 0x1b7a657c4a30876 0x1b7e0058007001a 0x32c615284510ba1) (w 0x23ae313817511d5 0x32ce2de823f15d5 0x53265ac4df1121 0x23211ec371047a))) (q (q (w 0x1a74182423b8476 0x135626c84d486e3 0x31ec4da469d87c6 0x32de22686b898f7) (w 0x27323bfc16b0efd 0xfbc26549cd89c2 0x8c45d943ef823a 0x21d265cc1ed0463)) (q (w 0x5ac3be4c6198c2 0x32f60da8b549977 0x284a5c2c3491709 0x4444b14cbf8532) (w 0x258e41d87950f72 0x330641b81ff1185 0x28d2661c3650d11 0x1d43cf4cc58302))))) (q (q (q (q (w 0x150c5d94cc7904e 0x5ac4e74cc9947a 0x33361fc81969997 0x2132667cb430725) (w 0x1d6a668c76d02ee 0x1d3a669c17102de 0x1f420bbc17102ee 0x1f46006800b000e)) (q (w 0x33560b7828d0ea5 0x335e0b7816b0e99 0x335c3a781730ee5 0x1b7e45886de99b3) (w 0x20ea66dc3bb1179 0x1f4266ec897023e 0x13c43ca47d1911a 0x3386278878099bf))) (q (q (w 0x2be2671c4f10f21 0xe5a672c29302fe 0x33a61498ce782fe 0x33ae43a843d1195) (w 0xc2448b4ced8a42 0x33c626f873e99df 0x2e56146836f1729 0x33ce0bf828d071d)) (q (w 0x277a67ac36d1151 0x3443a289250dca 0xdbc1b687d093bf 0x28860bf8a208fa3) (w 0x33de1c88a3706e5 0x5bc4da84d913bd 0x2b0c43249df894a 0x344252816f0a66)))) (q (q (q (w 0x17745014cf993be 0x2b2a2eec4d309ae 0x2b2e0b0815d00ea 0x33da67dc43d11d9) (w 0x33de0ce819f052a 0x6740cf8373172d 0x33ce1b78cf299fb 0x7ca674cce919f9)) (q (w 0xdbc5194cfd8ace 0x258e4b188c69467 0x2caa67fc43d19c5 0x33e667c8b2b8c06) (w 0x10fc22084a70d85 0x261462788ca9a03 0x313e46688c1118e 0x161a621c3671885))) (q (q (w 0x5fc0a74d038432 0x33e667c8b409a0b 0x6522b1c56315d5 0x6045094d0784d2) (w 0x1d4c1b68cd89a13 0xe4c1cb823719d2 0x28cc1c74d0b82ca 0x2a0c3a94a3382fa)) (q (w 0x2dc4664821a9a1b 0x258a664c36d06de 0x9941c748e791ce 0x33cc6748d0c92c7) (w 0x13c43a64ce982fe 0x342c6748b35136a 0x1d46428cc699d3 0x186c0fa868504a2)))))) (q (q (q (q (q (w 0xd2466482651742 0x29f46628393072e 0x180c2988ce90302 0x321667c82450bee) (w 0x239c1228a37189d 0x180464285fd0bee 0xc343b848e79682 0xc3667c88e70616)) (q (w 0x239e4e788d70f09 0x313e67c85f70ee1 0x317a642c58b0e85 0x33146754cc999be) (w 0x279c2fb8cdf0c7a 0x313e627830b061a 0x335c3b8836713ad 0x279c3ca49d782ca))) (q (q (w 0x5ac4eb830b0bee 0x275e1868cf9189e 0x1bda4edc18113b5 0x280c24546f78f16) (w 0xe3a627c3ad07ee 0x2e1a66bc36702fa 0x275c3a7830b0302 0x220a186ccf9061a)) (q (w 0x224a4ebc76d094a 0x2ce44404b87969e 0x1d6425288289673 0x1d3425287829053) (w 0x168420c824099d3 0xdbc4a342418b46 0xd60f880348833 0x31c20f8c18317b5)))) (q (q (q (w 0x143c56045a185c2 0x251e2858af48b47 0xfba560c5071995 0x143c5e443ef8a1a) (w 0x2bd62898be08a1b 0x334a312c62511f5 0x2d6c4ab48fb99aa 0x157629c855c92af)) (q (w 0x2dda258c1850961 0x14444df4b77830a 0x1c6629d87188a23 0x31d24dfc1871445) (w 0x141c4714a238a1e 0x141628288e48a0f 0x25c201cc16b0071 0x189c48948e3830e))) (q (q (w 0x144e2898ac28c4f 0x30c2287c50f18f9 0x142c59448e58c3e 0x1f7e30e87de9227) (w 0x1eea4b8ca31189d 0xeb452c450b8a16 0x11a61fe84690902 0x227a3ddc2351765)) (q (w 0x5fc3c34a598b16 0x2ca65c687b09587 0x273a5c6c51310cd 0x7341794bc981a2) (w 0xc245b141cd85a6 0xdb41b78b6297b7 0xd941b18b6297c3 0xd941b188a89863))))) (q (q (q (q (w 0xd9c0968342989f 0x31d61b687d498e3 0xe3a63ec30d1149 0x17dc63e4ccb86da) (w 0x3356149838e98fb 0x201a675c23f1479 0x25742b64cf98502 0x342e19b82f30196)) (q (w 0x2cfc12d80670442 0x5944a481bf12b2 0x31f467c8391033a 0x5fc1b942218612) (w 0x25240df825b042a 0xc241c8819d033e 0x886149822118fa 0xc2663e8b3d1291))) (q (q (w 0x22944da817f19bd 0x594184830b166a 0xc2e66488ca8613 0x22945f086410df2) (w 0x886184822102ca 0x342a5f0cc61110d 0x6fc4ac825b00ce 0x31f40dd8b5b07be)) (q (w 0xe2c1c4822102ca 0xe9c4ab49598612 0x229466f873c874f 0xd240b289570b12) (w 0x25644c18b350716 0x5fc11083090712 0x2d8a110c1810c02 0xa041c98307860e)))) (q (q (q (w 0xc261408c3104f6 0xe541cb836517b5 0x8844a48309135a 0xa04183430998fa) (w 0x337c4d2430784f6 0x232c39b88a5118e 0xd244c485810c82 0x8cc2598233047e)) (q (w 0xa1c4d6839506e6 0xe4c1b68b628967 0x9ec14084b3060e 0xe5c1b78bda860f) (w 0x12cc18389ad072a 0x88463e89490612 0xa244d68bbc860f 0x2d72184ccef0376))) (q (q (w 0xe540dd823f0466 0xc1c18481a5051e 0x1ee20ddcc7d0442 0x1dc441d87951792) (w 0x17f40dd4221910e 0xc1e1b7892e8377 0xcc2184c1670f0d 0x1cf61ab84b38222)) (q (w 0x6ea497c28704b5 0x17421041bb8c06 0xd240fa832e80bb 0x256658d825a92af) (w 0xe5a110c6650441 0x6ac49f46658502 0x260e1058bb2927f 0x28f24d2c079182d))))))) (q (q (q (q (q (q (w 0x10f42d14b1b831a 0x334c0bb87a096bb 0x2bbe577883c977b 0x312a5e4c1710f69) (w 0xadc0c64bdb8c06 0x40260bc3430682 0x1e82630c0c102f6 0x85c602477f8efe)) (q (w 0x30160bd814a842f 0x31f610a82b7068d 0x1dfc0ba81710ee5 0x20f40b887a48eff) (w 0x21240b887b09993 0x21045b3883c99df 0x4c6524b679096 0x327c43a4ca5832a))) (q (q (w 0xd243ca8a49118e 0x232c1378c771236 0xd2460b491b900e 0x232c403891b18ee) (w 0x232c56b88069237 0x6ec428891b1076 0x327e26f8c5e9237 0x9640df8b8f19bd)) (q (w 0x99443a80791632 0xd2432088d50df2 0x6ec42888b90686 0x337e48d82131196) (w 0x190437c8c9f1195 0xbcc0df800c993f 0x1dc418180e50586 0x180c3dc888713be)))) (q (q (q (w 0xe04138827305ea 0xd1c1a4820b11aa 0x1abc64f8897182e 0x232c45c82e10c82) (w 0x1bfc15b81bb10a2 0x280248dc91b19be 0x23f436a8caf1416 0x190437c8b1909b6)) (q (w 0x241400988751656 0x1fa444b87b911b2 0x198c0dd8851116e 0x230448d883b11fa) (w 0x314c1c049df9196 0xd442c5895f1417 0x28ac3618a5f149a 0x1cdc3578caf0776))) (q (q (w 0x11d421e88fd0daa 0x33ec32086f91632 0x277c25f887517b6 0x214445b88610fd2) (w 0x20ec46588c10376 0x37463d46419236 0x21843f48887124a 0x225c2708603116e)) (q (w 0x4a409887b90f2a 0x190401b810b1196 0x110425188ec9237 0x35c26d86b893bf) (w 0x1ee446c84ef01ba 0x21843f488971916 0x198c01b810b116e 0x293641d89df11fa))))) (q (q (q (q (w 0x305e13882731935 0xd3c47589fb0fb6 0x4ac3dc879509fa 0x221c47e8663149a) (w 0x2144301883b0216 0x190448d82e10376 0x124444344fd9196 0x225c27086030923)) (q (w 0x49409787b90f2a 0x190427e86ff0216 0x11441a582aa89c3 0xf426587f313d6) (w 0x1b0c3478635007e 0x241406e84db0d7e 0x1bcc3dc88d90922 0x23f464589df0cc6))) (q (q (w 0x22dc43087e9110e 0x225c41d80990216 0x214446582e10c06 0x190427e86ff0376) (w 0x3bc60b449189c2 0x88447587db13f6 0x20ec3ca834f0f72 0x138424881270c06)) (q (w 0x232c17084fd0dfe 0x190408581bb10a2 0x12460b887b88443 0x8860dd88510442) (w 0x732270c3bb10e5 0x114462841cd92da 0x8540c7834689fb 0x26e43d9464198fa)))) (q (q (q (w 0x6fc12d48d98f4a 0x5ec08248eb850a 0x15a401983e09237 0x1ecc48987a48067) (w 0x277e2938b688ad3 0x29363d78171108d 0x326404980311449 0x2c1402d80790092)) (q (w 0x115465b40498516 0x305e2898874944b 0x32bc1f284a1126d 0x18a443a850d0e92) (w 0x221c60b80d701ba 0xdc45b88610fd2 0x230447e86d5119a 0x1ee40b888970c06))) (q (q (w 0x201c0dd88510dfe 0xf8c286887487cb 0x1bfc30188871566 0x230440388fd0daa) (w 0xa8422685ce982f 0xc0c20086c3059a 0x14346378caf0fd6 0x22dc43087e901a2)) (q (w 0x1d43a287270daa 0x2cac47e866318e6 0x1f6c46a81db04ce 0x305c41d8875150a) (w 0x22dc43087e905c2 0x6ec42887b902e2 0x230440386ff006e 0xf962fe83e5119a)))))) (q (q (q (q (q (w 0x26940fa89df118d 0x278438a828b160a 0x1bfc460889710ea 0x1436466822107ca) (w 0x1c4c31480150fd5 0xeec4fa8a630e1e 0x1fa44438be1195e 0x198c29388b710c2)) (q (w 0x1d1438488fd0dd2 0x21d446688c71182 0x262428682170c06 0x21443dc81710b52) (w 0xf9437f80370376 0x126a01bc5fd0442 0xeec2508735149e 0x1ba42288749195e))) (q (q (w 0x233443a8b2b11fa 0x5c446088b70fd2 0x2640dd88510f72 0xde2fe8897006e) (w 0x98413181e91305 0x240988ab287cb 0x173e0d58b3e8a1b 0xeb61d684150915)) (q (w 0x10562a085430b75 0x209a245c4631329 0x1f6e3d287810e7a 0x2c6a2d0c5a11891) (w 0x2d3a0ccc1910332 0x162c2bb480786be 0x2204403888291fb 0xc7c30548078f06)))) (q (q (q (w 0x69c0d085450a82 0x260e5c38890863f 0x202a4d2cb570b7d 0x1e8456c884915be) (w 0x23643d44a4f92ca 0x2a16664886691b3 0x2ace44f81711095 0x2b7e3d481711081)) (q (w 0x2f92559cab30f65 0x5a43c24b1b86da 0xa5457c4b2b8f52 0x25940da868296af) (w 0x2b7e56f88888d07 0x16fc2b3859d15c9 0x1d44a4459d8b82 0x2f864d687d4970f))) (q (q (w 0x2d5c20c8b1b0fa9 0x2c3658687b4982f 0x228231ec9650c79 0x162c4cd4a5994b2) (w 0x219421e88929337 0x199618b86649893 0x1eaa628c3e91389 0x1dfc421878702d2)) (q (w 0x1e9421e87b48eff 0x31be137837e98a7 0x3342480c9011099 0xa4c57c4c7b887a) (w 0x208c08987ee98fb 0x25943b887950f72 0x326e03a86829933 0x327e15a820b0e95))))) (q (q (q (q (w 0x1e7a2b1c19d0ac5 0x327c1a04caf82e2 0x24243bb4c9f8686 0x16c02f821e8eef) (w 0x2094657882c996f 0x332630f8866995f 0x2a32668c1250321 0x4a46684a8d8506)) (q (w 0x4a409287c899a3 0x33e61a48c3699bf 0x63266bc31719ad 0x50c04b4d0b8426) (w 0x22f40da881e9a1b 0x207c64d87b49a1f 0x187c5f14c9b917a 0x344607b814a97c7))) (q (q (w 0x344e4b2892718e5 0x34563c881751141 0x2052248c4911149 0x25944db46738ce6) (w 0x5764b2815c936f 0x12520b0c96502c1 0x2594291449592ca 0x147e4b2851e8a47)) (q (w 0x58a0afc96502bd 0x2594264416392ca 0x131e4b284c68993 0x1482262c9650989) (w 0x259428e452192ca 0x12664b284988a3b 0x125a24dc9650935 0x2594265449792ca)))) (q (q (q (w 0x10be4b2842e8997 0x10b2218c9650861 0x2594215442d92ca 0x10ce4b284328857) (w 0x25524aec96512b9 0x259446d495592ca 0x26d64b289b491b7 0x273a49dc9651275)) (q (w 0x259434a49cf92ca 0x186e4b2861a8d2b 0x27823a2c9650e89 0x25943a349e192ca) (w 0x28e64b28a388e8f 0x27aa516c9651459 0x259449249eb92ca 0x28ae4b28a2a924b))) (q (q (w 0x297a37ec9650df9 0x25944764a5f92ca 0x283e4b28a0e91db 0x19fa477c96511dd) (w 0x25944f6467f92ca 0x242e4b2890a93db 0x1d0a3f7c9650fdd 0x25944fd474392ca)) (q (w 0x2f1e4b28bc693f7 0x268a613c965184d 0x25943ef49a392ca 0x2b5e4b28ad68fbf) (w 0x311a46ac96511a9 0x25945564c4792ca 0x13be4b284ee955b 0x3192496c9651259)))))))) (q (q (q (q (q (q (q (w 0x25946454c6592ca 0x1fce4b287f29917 0x31da676c96519d9 0x259464e4c7792ca) (w 0xc364b2830c993b 0x23fa642c9651909 0x259447348ff92ca 0x2b3e4b28ace91cf)) (q (w 0x278a565c9651595 0x25940dd49e392ca 0x2d9e4b28b668377 0x33ea110c9650441) (w 0x25946414cfb92ca 0x31ce4b28c729907 0x2f7201bc965006d 0x6d44aa49658de6))) (q (q (w 0x345e374849892ab 0x16865df85a10f39 0x73a5dfc3bb0935 0xc4c5714d198042) (w 0x79c12f4d1b8632 0x235c5e241e784b6 0x255443f4bc582ba 0x32024aac7a71022)) (q (w 0x82c3e641338266 0x347610582429903 0x347e25384a90d85 0x16d2690c07510e5) (w 0x1be438f8521081a 0x34843db440d887e 0x349621e88729a47 0x172693c0750861)))) (q (q (q (w 0x1374290405d8b3e 0x13645a74d29886e 0x34b614588c89a57 0x18d2697c11102bd) (w 0x10c31a40cd819a 0x34c6290842f1806 0x1eda5c7c12d171d 0x29435c4d3382e2)) (q (w 0x75c1274d3588e2 0x640eb8a9c9a6f 0x94c128809d0082 0x23d4342816102be) (w 0x23a45054a9d8592 0x1482505cc030c6e 0x77c2ae46d18da2 0xe1454e83829a73))) (q (q (w 0xd2c1bf4a9d8d6a 0x7f4319819505ee 0x9440d681b303ee 0xdfe35a868504a6) (w 0x23a69dcbef0df1 0x34f607a80c50dda 0xdb40a0899d1151 0x34840b1499d86de)) (q (w 0x1edc0658bdd0cc6 0xe5a69fc6230216 0x213c56e808d01f2 0x33cc14988a89a83) (w 0x3d407b80c3011a 0xa6469f88c89a87 0x3e45194d3f909e 0x201469f808d005e))))) (q (q (q (q (w 0x22d402d804d1a82 0x22a2519c76f109e 0xa4c0848d3f8622 0x2340a988d1051a) (w 0x350645a8d43011e 0xb7a678ccf110e5 0x225409682c1090a 0x2d34084849f19e2)) (q (w 0xa4c46488a90622 0x18402f899d0532 0x34fa242c793027a 0x12141c78d3f862e) (w 0x744ce8d4100be 0x28cc365801f01d2 0x1e4c3b7884f015e 0x267611488e2890b))) (q (q (w 0xccc2648619007e 0x1bbc49981630662 0x1be437d88f50c7e 0x47c26f851d0e02) (w 0x12ec23f84d1112a 0x42424f84b707ae 0x3ac4108095086a 0x22d400880e9003a)) (q (w 0x187c065885f1166 0xfc00b899c803b 0xcc419984c90c32 0x18fc377893302c6) (w 0x1c0437c86fb11ea 0x47c26f851d1262 0x20842688885112a 0x2cc0738435093e)))) (q (q (q (w 0x1b2c04a810901ca 0x74c30f801d005e 0xdb40a281491152 0x310c1c788390692) (w 0x16c065885f1166 0x7602f8d3f00c2 0x15bc43980750b25 0x2c41608aa3196e)) (q (w 0x12bc44285ed05be 0xc34682849f0906 0x30c1b68b4d1696 0x201446488a90c46) (w 0xa1c14c8293010e 0x18469f801d04ca 0x1e4c3db88b500be 0x22a41498c90803b))) (q (q (w 0x350c0a5836f06da 0x42200ec793003a 0x266a072c14d11a2 0x2f1c46288950e2e) (w 0x2014439858309a6 0x13c02888c912c2 0x32436586ed00f2 0x25c07280a9018a)) (q (w 0x2f72054c01f116a 0x3960b180c98cc6 0x2cc2688895023e 0x2a402381490d96) (w 0xdb4454802f0c3e 0x32c621838f1072 0x11e69f801f00ce 0xa4c45480c31435)))))) (q (q (q (q (q (w 0x33ca023c04700fe 0x11c02f836f1a22 0x1dbc3c98485003a 0x5943db816f02d6) (w 0x225200ecd33109e 0x1bb420b88c919e2 0x25c24f83d711e2 0x22a4149802f020e)) (q (w 0x34fc45a80c50186 0xbc67a4047972a 0x34fc02381010296 0x33544544047972a) (w 0x34fc06181450153 0x21c66588a881d3 0x11c0748101005e 0x5ac3c98b951a7e))) (q (q (w 0x34cc42781650f6e 0x2a044544047803a 0x3a669f8101005e 0x3a409f80c30151) (w 0x5ac3c98b951a7e 0x74699884f02ca 0x1eda00ec7b7008e 0x7600e876f02de)) (q (w 0x2782023c08902a5 0x3f404b40a99266 0x1fca074c061029a 0x7445140eb83ea) (w 0x3f60ff89ea803b 0x23a2160c22b0c6d 0xc361c2838103aa 0xcce09780b307f9)))) (q (q (q (w 0x26da20bc3491a55 0x149c463447f88a2 0x1b5c47a815e890b 0x2c0038b5e8b07) (w 0xe622f6ca150b27 0x15c28646d785b2 0x14c453b421f843e 0x5b451145318bbe)) (q (w 0x160e2c1842e91e3 0x26a10ec21f0439 0x7cc0848107004a 0xa5c18e802f0bea) (w 0x291204dc5670bee 0x24b4404421f97de 0x131a14bcbe71066 0x114424d493188a2))) (q (q (w 0x239c5e2882a92c3 0x15fc20889f891cf 0x15fe13f8ae88823 0x266e2e687270e89) (w 0x1d1a4cec4d90a41 0x1ba424d49f98c76 0x286e55589e0942b 0x138c26583ef1911)) (q (w 0xef41da874109ca 0xfa439a89e11372 0x14f429b867e876b 0x6140c4857887df) (w 0xfbc1cd83b489c7 0x1c5427184510e6a 0x58a1dac3e913c2 0x10a424d43ef80ea))))) (q (q (q (q (w 0x30da271c4cb02c6 0xad45be44e586ce 0x2c2c1cb4a339722 0x291610a828915ce) (w 0x221a4f8c9f10c35 0xac04a4a778be6 0x303c6054aa380f6 0x5cc43c4aab921e)) (q (w 0x2ba63c183170ebe 0xc443af8ac710f1 0x312c0b283630726 0xe5c1b38ae8958f) (w 0x2b1c3e68293072a 0x2b1e0b28c4b1986 0x2fd24d5c9ab0e8d 0xbd44f84ac7958e))) (q (q (w 0x232574cac70202 0x196c357838304ca 0x2ba4065801f02ba 0x2cc441f87cd005a) (w 0xdac1b4813f0282 0x1e9c563834906ce 0x147a09fcc0f0216 0x127c43c814189be)) (q (w 0x4b443b810915d3 0x196c37c8c0f005a 0x42c3d380cb02ba 0x312c4f38b31158e) (w 0x1d42f989549617 0xa0c3fa8863110e 0x2b1c3d3808d04ca 0x303c00f802d027a)))) (q (q (q (w 0x25566258b0b0196 0x198c4aa831717bd 0x1e9c56380cb02ba 0x2b1c57449558216) (w 0x221a574c6f91662 0x2d7e0838b0b863a 0x4b443b865b15d2 0x25546258c0f005a)) (q (w 0x2f16117861896fb 0x294c0ca835d0706 0xfc35a89330c66 0x137c4e887010df6) (w 0x2ba437788790282 0x3545858107093e 0x20fc5be815f02ba 0x21543e5887b1662))) (q (q (w 0x4408587a7158e 0x303c01681d31022 0x312c096887712aa 0x255618b89e6805b) (w 0x279e4418291012d 0xb662589550059 0x30c09e823b0f99 0x7542e382ea8477)) (q (w 0x1b74318838508b6 0x1a94239835d05ea 0x186411d81010002 0x35401f861314a6) (w 0x1ad449980670196 0x1bec0af815d0992 0x196c34886ef0e02 0x137c57481410a02))))))) (q (q (q (q (q (q (w 0x21543e5887b093e 0x21dc08587a7158e 0xb44088011025a 0x21e46258c0f0056) (w 0x116e2c4883f1662 0x19c065823b0205 0x42c563815f02ba 0x9ac55189488477)) (q (w 0x23a417d838504ca 0x10d41e784010d86 0x18640a0852108de 0x131e26f84c9098e) (w 0x25409e801f0205 0x220a280c02b012e 0x1be426345c7980e 0x196c3a089330d5e))) (q (q (w 0x162422d823b0cba 0x2b1c42a87cb10f6 0x4b443b810b0f4e 0x303c015802d1022) (w 0x20fc59888791896 0x7c64785068477 0x19c647445b8196 0x196c488815f0a42)) (q (w 0xbd41c286af0d66 0x4f426f845b020e 0x4b443b810b158e 0x57222dcc0f0056) (w 0xbd4065838511a6 0x2b1c22d81090206 0x116e607802b0216 0xe1435989110281)))) (q (q (q (w 0x20fc5988ac705ea 0x196c57444c7893e 0x1e9c56380cb02ba 0x312c09688770216) (w 0x1a9417d86308c27 0x274435a803f070a 0x1c041ad815f02ba 0x50449d865b0dde)) (q (w 0x1f3411184df15d2 0x131c30981010186 0x1f2c43d845b093e 0x42c3d38ac710aa) (w 0xb4408812d10ee 0x21e46258c0f0056 0x171a0a0c83f1662 0x1f3404b8d1d0dda))) (q (q (w 0x21f406280c3027a 0x4f61328c0f0056 0x18422dc4b7110d 0x57c033808d098f) (w 0x1e9c5638ae90cb6 0xac09688770216 0x504132887d181e 0x137c28345c79896)) (q (w 0x40c28080cb086a 0x504132813d0b8e 0x2b1c598883f0476 0x4b443b810b0f4e) (w 0x303c015802d027e 0x1f3209ec8791896 0xb409e8b951502 0x4f61b58cac805b))))) (q (q (q (q (w 0x32aa09fc17b0059 0x2c2c08440818102 0x3040768b5e8283 0x8ee0bd802f0282) (w 0x5ec11d801f16bd 0x3a422d423b805e 0x10f426c88830522 0x1c04291851f086a)) (q (w 0x21543e5887b153a 0x21e40bd8ac710fa 0x255441f8b31033e 0x140624f813f0cda) (w 0xf6c08080c50975 0x2042e044bb83de 0x5ec25d81f301fe 0xc7467e40ff805e))) (q (q (w 0x994137888301fe 0x843fa88630a02 0xbc43e807b003e 0x4fc3368955107e) (w 0x111404b40ff80ce 0x21f422d844580c2 0x12ee11d802f02f6 0x131e11d887d098d)) (q (w 0x1ad403c8bd30fe9 0x3043808349032e 0x234404088df02a2 0x220c2638097086a) (w 0x5ec563887d0976 0x20fc598802f10f2 0x127c09f866d12aa 0x2063d3823b01fe)))) (q (q (q (w 0xa0c3fa850110c5 0x19c11d808104ca 0x2fc429140818f4e 0x25545988879158e) (w 0x304454e40ff8cda 0x1f2c43d80ff0e02 0x20fc5988ac710aa 0x9943d3866d12aa)) (q (w 0x2bda07fc2830fea 0x2f4c1a488870be2 0x20fc598866d158e 0xbd408480c10477) (w 0x12ee41f8ac70c4a 0x70401480f703e5 0xec40cb83d907aa 0x25240a080c50182))) (q (q (w 0x1ad40cf887d0976 0x20fc21a88df0e02 0x18422d866d12aa 0x3fc04a808d00b6) (w 0xbc43c817b10fa 0x3fe04087a7027e 0x25221ecc87d08b5 0x78c0658c7307ca)) (q (w 0x23d41ec81090206 0x237c06288630e02 0x111404a84350dda 0x21f407f88830522) (w 0x67c43c817b158e 0x19b44aa883f005e 0x50207fc0810f4e 0x3fc24f802f02f6)))))) (q (q (q (q (q (w 0xec41ea80288283 0x23402d8061032e 0x5ec07b81e903c6 0x3de06080c5005e) (w 0x2340f980611361 0x1abc32d8c7283c7 0xa0c3fa823b10c6 0x32c076802503c6)) (q (w 0x1bb444180f7020e 0x67c0bd8ac710fa 0x4fc017866d12aa 0x3fc24f80810f4e) (w 0x3de0a080c1018a 0x65c1d8802707c1 0x7b402d8061020e 0x3dc04a808f03d2))) (q (q (w 0x127c0a080c50182 0x5ec43e808101fe 0x127c4da4027805e 0x25b40a78b4b09b2) (w 0x30c336813d158e 0x21f41a08c9f057e 0x5ec5f58b3110f2 0x143368027027a)) (q (w 0x2060bd802d0056 0x291c1a18aab1901 0x4f40bd802d0102 0x189a040c66d004e) (w 0x323448740f785ea 0x4f402f814b0182 0x5ec016866d004e 0x52c02d8aaa81ff)))) (q (q (q (w 0x5ec01687cd0186 0x3fc3368027027a 0x1f345a6888681ff 0x52c20f805f0283) (w 0x19b4013813d029e 0x3fc015817b005a 0x220c282886283c7 0x17c0a88d3d09b2)) (q (w 0x32c0f180c30f9a 0x1e9c43c8ac710fa 0x1fd43368027027a 0x78e0bd8081005a) (w 0x220c43180f7107d 0x2344376828d020e 0x544047808d09b2 0x31406187cd00be))) (q (q (w 0x3de0bd8ac710fa 0x52c081841f08b5 0xac0f180f7029e 0x4f443c887d01fe) (w 0xb43fa866d004e 0x502016c17b0102 0x52c20f805f00fa 0x303c07680c1029e)) (q (w 0x9c09e817b003e 0x26d2040c02d0cda 0x404188849f1662 0x17c03e87cd0206) (w 0x2b1c0a7814b09b2 0x9c09e887902f6 0x1f6040802d0cda 0x20621a843d13cd))))) (q (q (q (q (w 0x9bc04b86ed1105 0x14843808a9d04ca 0x1ec3fa88630102 0x21543e5887b0056) (w 0x2060338ac710fa 0x204487804f0685 0x13645ca8b31107e 0x30c3e6805f02a2)) (q (w 0x4fc03e80c50182 0x9c09e87a7005a 0x9e336817b10f2 0x1d7a016c3670685) (w 0x9ec573407d804e 0x1f32040c20b06ca 0x1d1a076c36306ca 0x2fbc4f440f78e2e))) (q (q (w 0x2e5a07fc58b0c3a 0x2fcc3ef41038632 0x1f43c1413d9102 0x235410f835f05fa) (w 0x21e203ec811158e 0x346412d413f983a 0x840e8414184be 0xa4c07683928043)) (q (w 0x340429041d1872e 0x1bc5c08bf883c7 0x249431e83cf094e 0x1e0c27889e312ba) (w 0x5fc3af85a10c46 0x19b40e8818110f2 0x2b1c42a87cb10f6 0x1f20e8c7a70fea)))) (q (q (q (w 0x74441f826f1662 0x2e415f41d18fea 0x8ee0c08cc283db 0x344a148c311185d) (w 0x204456387a70b42 0xa4411d866c87ab 0x16844ae423b83a2 0x1874563824b0f4e)) (q (w 0x4f2148c7f50476 0xc641898bb30422 0x17e414886d7110e 0x21f440881b510fe) (w 0x4f633681d10fea 0x8ec09e83d510c5 0x4f60e882f50fea 0xe240768af9110d))) (q (q (w 0x744336813d070e 0x8ee137821e827b 0xbd430e813d107e 0x4f656387f503a2) (w 0x21e40e8c43d0a45 0x2212148cac7093e 0x2cc45f74387985a 0xf664c98a3c87ab)) (q (w 0xe6411b8a770281 0x8541ec81a3033a 0x221c336813d0b52 0x25e44d08aa887b3) (w 0x2fdc43c43e18c16 0x16d42d9819507a2 0x321430a837906ba 0x1d1438483e10bc2)))))))))) (q (q (q (q (q (w 0x21ec1ec88810b16 0xbd459888550f96 0x204417b82fb110e 0xf5439b871f107e) (w 0x218a1c3c3870b86 0x1be459883870522 0x9c2d0429187aa 0x270434c878305de)) (q (w 0xa445f786af0c36 0x20445638b31107e 0x30740c08bea8523 0xbbc2d0838790f2) (w 0xa4409e88110cda 0x1cdc44087450c72 0x307459e43d597de 0xf5443c82f51102))) (q (q (w 0x19b409e8bef0e6e 0x26221eac61d0522 0x8540768a3d0e72 0x8546198b7f0102) (w 0x4f42d4829107aa 0x85449742918cda 0xa440d5866d027a 0x168439b838687ab)) (q (w 0x2b1c30e892517de 0xf54440866d027a 0x221a1c3c10b0f4e 0xe1c43e8c9f16f6) (w 0x21fa1ecc66d027a 0x162c2ba852714ee 0x221430e87470e2e 0xe1c1a181f507b2)))) (q (q (q (w 0xe1e1ea88810cda 0xe1c1ea813f1101 0x4fe30e80a90cda 0xe1e3c184f1100d) (w 0x148a0f1c1e313d9 0x78c50584410952 0x242c186827304e2 0x162c013875f05fa)) (q (w 0x21543e5887b070e 0xa442d48811158e 0x15bc09f883f1662 0x21e439b86f90d5e) (w 0x78e09f8b3117de 0x1e9c10f82e712b9 0x85412d8265158e 0x22040d588f700ce))) (q (q (w 0x4fc598883f03c6 0x2044336813d0522 0x4fe2a38978827b 0x78e2de8bfb15d5) (w 0x97c5788bab0b81 0xa46144814103ce 0x21e425b890b0ebd 0xb6416b85b90c16)) (q (w 0x99443e8abf0b02 0xb8c5cd42d79852 0xbec47485cd0e26 0x87c46a870b0e4e) (w 0x220429387470e8a 0x21fc56387cb10f6 0xc3410a82d6861b 0xe1e443888304ca))))) (q (q (q (w 0x10bc1eac6d517b9 0x161c21a83e310c6 0x97c5a385c100ce 0x4f4441814103ce) (w 0xba40b087a687b3 0x1c9c2a685cd18ca 0x1d142ab88f50e16 0xc34293861b0e8e)) (q (w 0x854105888115d6 0x2cc441f838707b2 0x19b44428811158e 0x4fc43f813d1106) (w 0x3b41c8430d910e 0x8541058b471a36 0xa46148828910fa 0x220c3368887061a))) (q (q (w 0x19b2186c13f027a 0xa4609e88830522 0x163c31b8c150d85 0x15342ba81b10b22) (w 0x155c38587170a96 0x220457585270e8e 0xf640fa82150416 0x21543e5887b0cda)) (w 0x21fc09e88831022 0xa4459885e30bca 0x387910e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(14,16241279009),(16,1035927981531652239),(19,963870386352758870),(22,869297543829495962),(25,596752388752168830615831494825),(26,128103306305670),(27,614087780763781117068073500769),(28,247617326743437667335059791901),(35,66498631664601462664831124),(36,4888625281333112410565649596883083),(41,1090000867430719627),(42,129207784136843),(44,47193029763942231168648881861938020362),(46,72845898136035275971076235),(50,53199082463666751589662856),(62,7896026189054385594416),(64,106115422871725),(77,75264524574524633112617113),(84,3121280),(85,8117414157133615882380),(100,2351232),(102,1012654900665982928595003195398),(113,118477903405421912725274630),(114,576477796478664718),(116,4462667441652123926060145388503193),(117,770185909051547674),(118,7896075762192170156118),(123,2973824),(126,4722848400468722704410),(127,63779258589244),(129,136902151209129),(145,1825580289944514897476308764278790),(153,68916815340722098231640220),(156,153824247165813226898073070772647151149090),(158,117659958911062),(159,1892438),(160,8486322025807343861928),(174,1288047087694594070),(175,1288047087694594062),(176,1288047087694561294),(177,1288046537603203086),(187,83569393803297),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,1080993112984207494),(205,99515601338502),(212,194621209362531),(221,136352395354240),(222,10847144907794660253702),(229,1035927981531660455),(230,467997858884264306003884032134),(231,1035927981128999046),(232,106390195001530327132397600),(241,72846414752945833545949354),(243,8597218666330316988586),(245,65288783458239154064924822),(246,1089987120515678387),(248,1819518574713471015),(258,10994520702001000833034),(259,10994736874783114616842),(260,10994736881380184383498),(267,1058470171944280203),(269,8707921672960638042284),(270,73148646149317538956542123),(271,576496490189815840),(272,74962256289190918019350625),(280,1026919682966642856),(285,4722875425365424463904),(286,4462605538907061055616509398958228),(288,1080994218401595534),(302,792729752825872427),(314,14462535611105562427432),(328,75264118737161007863816278),(331,6125867125761287662362824324538382),(340,1378133375638200343),(341,11289920813158069854226),(342,282270278373146871828672757766),(348,1094477526070542490),(350,1089973376620331187),(351,1089971177462849682),(352,123616354679158742884614178),(363,2776770848469431096447165289276796769550213175),(364,102816753819818),(385,74955503988154381854113816),(387,869290946961080477),(388,702614320642777113),(389,12987624852550977331232),(390,73148350978876769347469398),(399,9187509991782166741144),(400,74960522106096258303393944),(409,8634062617628936134794),(432,122105197404640455812202525),(440,247607352773352924822072737816),(447,4828285576670432177931104467669742351640838158),(451,4665513822421887946347362860818518),(460,8929070911221921120426),(466,14794739153262386675778),(467,74962293200719305290121384),(470,8929291605748087439565),(474,38689869460740280534294559),(481,12027664488512367419398),(490,2744448),(495,68915893012529460567990440),(499,31243321878943707634555287773012210295862385197087),(501,2028466291749516073564784185065478),(503,10551893420373029634070),(504,12175256455500821782538),(505,12175328513094859710474),(506,12175328519691929477130),(509,8670987648018593210506),(510,1053962723422060682),(517,96768767647783),(518,124524082295749764014538784),(520,1062978719844090065),(521,120410617782426),(522,16175112400),(523,1711489367120158827),(524,1085473624679514269),(533,1504246261309063238),(534,12322785372643846045710),(535,1504246261309063182),(536,1504246261309030414),(537,1504245711217672206),(546,8892253978219376779400),(549,2028466291749516060052333485178886),(556,12470404365078758055954),(558,12470512453668838203410),(564,73148646149317537614151818),(572,212523165492200682788326650029407069528578917757329434),(574,10884029392041627942946),(575,4722884447410435317786),(578,1117021358166696035),(581,990912328974688403),(584,16643530785),(586,1540279456911474758),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(597,247614909629780805311978291224),(598,1121521666105204940),(599,1026940026482163865),(600,247605539200129040543652315146),(601,11584825526706189361181),(603,1121521666105114777),(604,11806492703664504242208),(610,1558296054712647754),(612,1558296054712582170),(613,1558295504352788506),(618,986403780672307293),(624,1089933788899369031),(625,57496048109911269118111202800784588822),(626,106115422871709),(629,123314123386407213708361757),(631,316941969902793790093026131999),(636,65894279435249244284600468),(637,14832844956),(638,111829881547431942942285874),(641,279803768576640410459081924622),(643,316941969902744220258676195350),(644,12618090910408166268950),(645,57491443542417847953778846112267059206),(646,8929210537655118815371),(647,316947410622438421332469669935),(648,26296202859679909463449614),(649,4722722293080878473238),(654,12987084341976316444752),(655,12987084341976316444704),(656,12987084341976316379168),(657,12987084341976047943712),(660,194620672491619),(661,194621209395299),(662,136355885326525),(663,15705358563),(664,74962403921718345767469234),(665,53332421574688),(686,31738066224962816010682402),(687,1621357445551554600),(689,1085496168560328873),(692,12766200791903456444442),(693,1117024664621465800),(694,106115557187614),(703,1085470876840091821),(705,24181431311140196295327758),(706,8670987648569556943002),(713,8412526041763293757582),(716,13429734148749316948012),(718,75264524660114467851730974),(720,117659959230487),(721,12322888959833724805134),(722,108202698242195238399959087),(723,131957301805228),(741,13651113095330339184727),(743,96768768434215),(750,73451099037210425460940954),(755,1675403390463148084),(758,72846451628415734097707150),(759,136355885252788),(781,3539072),(786,11806425149669892284448),(788,14351864145614343323654),(789,34758831188952051322503190),(790,14499438098204019736582),(791,14647012050793696149510),(792,14315123789751604543522),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,3449143),(797,3481969),(798,576514084792041504),(799,3547451),(800,71031291808897980798419078),(805,3350805),(806,65288783476248604570755222),(807,136342596214799),(809,3318043),(810,3416349),(811,3514653),(812,3547421),(813,3383583),(817,3514655),(818,869290946692645017),(819,3318049),(820,247607352588871974385875222562),(821,14647165183078376472610),(822,117660227911766),(823,14499591248083033849922),(824,3187043),(825,100059920646177),(826,96768768688143),(828,3186987),(831,576524531696156754),(832,16624574910307145563291670),(833,4722830383870988599310),(834,3547439),(836,106115489964192),(840,3383607),(841,2332704912893443004169322554933270),(842,576491542320398358),(844,3547447),(846,986403777450582091),(849,3350841),(850,117570471175457090184601610),(851,3416379),(853,704590),(854,80273610948638),(856,38689611138754958726660128),(858,3547457),(859,3219787),(860,2028448957264014187361744988487686),(861,14647165200672710262850),(862,3318099),(863,14942313105852063088706),(864,1035926881885814886),(865,15052993570294320398402),(868,31737512876698645807292456),(869,1089951383434608754),(872,12359895043470191624224),(873,1121502422637977753),(874,3514703),(877,282280555275775397087943393298),(879,1080962878159519856),(881,3383639),(882,3449175),(884,3514711),(886,132506453704913),(888,8634112159971199967296),(889,3514715),(891,810742502202245148),(894,3984933613069542883357),(895,136349240868998),(897,1441187618846343216),(900,3449191),(901,3481959),(906,3416427),(907,3481963),(908,277331515939561726010775109666),(910,10551929453568162258970),(912,14631010397),(913,11437373169657520209951),(914,3416435),(915,3449203),(916,1544798451580682290),(917,35365286459720864111280180),(919,4722762847470307696671),(920,2810167),(921,436899197002973215),(922,316940156329556390618482655263),(924,8671010152272834715817),(925,100949254004974105169363023),(926,1414162721943052317),(927,508960090381549647),(929,70376529690716),(930,3440768),(931,3473536),(932,38689869442725882091987023),(933,1026919683100868776),(937,810742502202212376),(938,1441187618846277664),(955,73450877460084016599351430),(956,152227352245898735853327412978559865067728970633107162663909711944),(959,12886179873),(972,1053958323832209555),(973,7969822195093433688214),(989,1067478468093370536),(991,819735405792378934),(993,837768498281513018),(996,80273610948686),(998,963869287847886934),(1000,8043649714780571410522),(1002,98967590600800),(1005,1414232548045340722),(1007,62129588273200),(1009,136354072371293),(1011,132502963200081),(1013,8296213655892576140887563882840074),(1015,10551785325185745502233),(1017,576493741612023834),(1019,13577312603838975057999),(1020,1085473625619234989),(1021,277328793864097632646026559522),(1022,12618009843415447429145),(1023,846779544618852499),(1024,1121523865061097589),(1025,8412701696994047139994),(1044,7896044216647773003834),(1108,1089970077414260850),(1127,12322934001327489499206),(1128,125359158403281),(1130,576496490458251296),(1131,10551947470165694996502),(1132,8634058081589755789342),(1133,316932297167877614730114940942),(1134,837722313356206107),(1135,12986944725439260139551),(1136,8486484160886587252763),(1137,2028404386284037923462673126735878),(1138,1711431636585504828),(1139,86446239720617418101612566),(1140,15089887047995372142626),(1141,1085468127255675049),(1142,576514084523606048),(1143,4722884455657577693222),(1144,86441406191734919298015257),(1145,8892199938323725557814),(1146,3547423),(1147,1058448728514674830),(1148,11142297321521979711530),(1149,54408192786748712834834463),(1150,1630365194696343594),(1151,14206428078128464511811598),(1152,8855301932278463569979),(1153,1058439924568932382),(1154,10551947470165694996494),(1155,11142315338119512449038),(1156,1094477525801844870),(1158,10551974489564368805902),(1159,963850593868234838),(1160,3514721),(1161,12765628834750780792858),(1162,3481935),(1163,1085473625417785504),(1164,707150362641645626),(1165,7969822188495894134932),(1166,2580767),(1167,145657470096019569166547312004427082432546),(1168,3481903),(1169,316932297130984129881297854486),(1170,576478346570055702),(1171,1292563883072208918),(1172,26296202859679909463449626),(1173,10588822941716789379103),(1174,4722830383871055749134),(1176,12765664863547799822362),(1177,3416445),(1178,75263602133733207933354120),(1179,14315123807345938333762),(1180,869297544769192109),(1182,1085473625686343855),(1183,8633913992243559088167),(1184,9187528005075795230806),(1185,2031745),(1186,16644964481),(1187,12322906976431257542726),(1188,1425454),(1189,12507189738243388162054),(1190,8929206021953145167936),(1191,1053905541636317214),(1192,1053905541636317280),(1193,981870487116439579),(1195,1414234198319259698),(1196,8633913992795529773222),(1197,1035930179346415643),(1198,576478346570022926),(1199,123616834470152191827386402),(1200,12618090910408099020822),(1201,869298094524858417),(1202,2842752),(1203,132502963200105),(1204,8892384587557446713513),(1205,8486484158686758821927),(1206,102816753819802),(1207,16624574905800796888285198),(1208,8929282601847367581901),(1209,29922832695026112912244742),(1210,2170465435547780508135207559380998),(1211,11142315338119445266446),(1212,835670),(1213,136905438937174),(1214,16711041110),(1215,933974),(1216,7651115062),(1217,114856808354507317928738876),(1218,1117021362932006955),(1219,13208332681418425950255),(1220,16242229475),(1221,1761376),(1222,129207784038539),(1223,1058448728581857422),(1224,16710811702),(1225,2040035),(1226,990912328639144083),(1227,103915594293390),(1228,11585073225236054728730),(1229,576524531696156722),(1230,12987503193784427610144),(1231,96218610188430),(1233,4722848401019082522671),(1234,72846414644858892733243558),(1235,1657386792460615728),(1236,1026942225639637192),(1237,576520133112578090),(1238,106115020226720),(1239,106114683740217),(1241,869297544030929050),(1242,576514084792107040),(1243,576511335945879578),(1244,4722848418613416312911),(1245,10551929453568162258958),(1246,2028466290842674116885172300431366),(1247,247607957310063223079140941863),(1248,1441187618644819997),(1249,1085497268139204777),(1250,1630365194696540234),(1251,1121528813870252208),(1252,38689205287875036433350678),(1253,869298094524833945),(1254,104576031436796394391986205),(1255,10551803340134145040406),(1256,1558298803491651610),(1257,262466865186225991416331452422),(1258,13577312604388663763017),(1259,8855401009271242760281),(1260,13577312604388730871887),(1261,106115221495961),(1262,1058448728716075162),(1263,109412029908202684592807978),(1264,3408000),(1265,576514084523212829),(1266,63140926230495745020704593117195075650),(1269,576493191252230170),(1271,1950088878576943126),(1272,576496490458316832),(1273,114852675747837181495312435),(1274,891425031278863905493223014470),(1275,986403780672577675),(1276,3022976),(1277,576493741612089370),(1278,869297544366366874),(1279,8117508750869745868954),(1280,100949475365906288218857546),(1281,1080993118353596618),(1282,136354006221005),(1283,792729753094414482),(1284,1080963972637270070),(1286,1085473625619144864),(1287,62129588469840),(1288,13355924648406880313355),(1289,1121502421899804825),(1290,1932092074401251350),(1291,1085496718383251629),(1292,12765664862997775114269),(1293,576524531696025650),(1294,11437373169657520111641),(1295,11806353092076122865689),(1296,132504104698013),(1297,86441406191725022686732313),(1298,19109680895795185690677187267669344262),(1299,132506722107585),(1300,106114617491598),(1301,1504253408134668358),(1302,8296332496021207130562548075782162),(1303,14020102016151365050397),(1304,1085496717980950733),(1305,71032767566441576284938375),(1306,132504104665248),(1307,132504104665245),(1308,827043686533867342118183862342),(1309,1630361895557636173),(1310,1080993118353195178),(1311,1585320400987529296),(1312,1089975025887764626),(1313,8929066404872709161106),(1314,72846451628422881728651424),(1315,846779546028187787),(1316,1058449279075721355),(1317,100059182391311),(1318,125906967076897),(1319,569510453225519528251844984854),(1320,123615100291544634567647238),(1321,14020966698481915174944),(1322,1058452027854921882),(1323,120960977158219),(1324,131957099700320),(1325,1026942225773822109),(1326,2150183021712667094620374800023562),(1327,454634856505781752285016908601761049657410),(1328,117269494144196338226946082),(1329,12618090908207934595091),(1330,122407096840658888262115334),(1331,122105197422654854925770786),(1332,102816485294234),(1333,819754099772031030),(1334,132506722107567),(1335,96768768680071),(1336,132502896590990),(1337,1058449279075868826),(1338,1085463729074946190),(1339,15503900758),(1340,1094478076094881962),(1341,100059182276633),(1342,12953395353),(1343,869298094323531929),(1344,106115020071065),(1345,869295895300276381),(1346,12885540897),(1347,819708464468508697),(1348,7121294492848293650486),(1349,869294795721678902),(1350,127005338452137),(1351,103366643761299),(1352,869296444452053046),(1353,289712427452832603640900894772),(1354,864795044317855900),(1355,864795044317896860),(1356,98416425255046),(1357,14020102020550418202669),(1358,589390329183402365469699661432475378507790),(1359,8929066404873044705419),(1360,788210208669253766),(1362,2089335797133173826439968242941962),(1363,11031603344631304355874),(1366,576487143736950822),(1367,11437499272096421175334),(1368,8855495625550381531290),(1369,128655746220065),(1370,1089992620221554834),(1371,1035927976296177703),(1372,132502963167313),(1373,1414162722278776874),(1374,13651113095330943262770),(1375,129207784546474),(1376,10551974491763392094230),(1377,106113677393948),(1378,12617969311018801094687),(1379,14362001441),(1380,981868288160776225),(1381,86445058993828788485480470),(1382,1080966175620202523),(1383,12987084341976047550493),(1384,1085496717980573866),(1385,1657386792527921232),(1386,12322934001327489499150),(1387,508942495980576800),(1388,105557411618831),(1389,163425616307353245215308726278),(1390,1089968428347703360),(1391,119859653066785),(1392,8412584591307564245127),(1393,8412526042313250930856),(1394,98967590600734),(1398,986399381686542483),(1399,1035945574924869696),(1401,842269349196808334),(1402,23878056036510077672480790),(1405,819711762869313590),(1406,8486321992267675230262),(1407,869297544769216672),(1408,106115221545120),(1409,6789163015433339715732),(1410,132502896590987),(1411,102816149790859),(1412,1058470170803527855),(1414,131957099700254),(1415,6899893028269067485214),(1416,96217066496030),(1417,96218677321863),(1418,96768768532615),(1419,1085496717980590253),(1420,12987016787981905813536),(1421,1121502422235349149),(1422,1053944579802652841),(1423,132503232192542),(1424,7969898751338826875028),(1425,1121528813870096557),(1426,4722848418062922276878),(1427,114905474924573),(1428,126449676247070),(1429,981870486714064929),(1430,13355929156955920621615),(1431,119853277749278),(1432,1572993),(1433,136349643120727),(1434,136353804386393),(1435,963853889651286094),(1436,1053959970750283865),(1437,1089954680358510679),(1438,106115490054319),(1439,96768768655499),(1440,1499166),(1441,869298643206905886),(1442,1121502422503882782),(1443,1121528814071316649),(1444,115459191160925),(1445,65288783476248604570755208),(1446,75263159357832243644145800),(1447,1711429987989159996),(1448,193138595101796551330866741254),(1449,120406858768467),(1450,13208386729564038815782),(1451,1121528811319795872),(1452,96768767614991),(1453,16175112368),(1454,100949475365906288218857486),(1456,8412584591307564245134),(1457,136351522848936),(1458,129666223359703027364331542),(1459,104580717454782197068726298),(1460,13355924648408021327914),(1461,1085495065357590671),(1462,1058449279075877039),(1463,132504104698040),(1464,124806650757288),(1465,8412557571359201657000),(1466,1089990967061004381),(1467,247606446115881703097323814922),(1468,247610677466957843638193053736),(1472,123615100178952994481725446),(1473,990912328102273181),(1474,106115221364797),(1475,95662813470735),(1476,11437499272096421175318),(1477,1058466323049701515),(1478,4722798854274543771670),(1479,68916852234211894783967389),(1480,1058448728514674823),(1481,100617059385479),(1482,12953428125),(1484,788210208736362526),(1485,108816532138533191453835302),(1486,6494042126903478927390),(1487,96218677297291),(1488,1080993118353236138),(1489,132502896558222),(1490,120410617364555),(1491,1040437628540108969),(1492,8080516174183870578843),(1494,8375664084311025746090),(1495,1053941280395296874),(1496,846779546028318867),(1497,1026919682631098536),(1498,98967590600782),(1499,1035927975088218151),(1500,8486484121854260568154),(1501,119853948862539),(1502,105563317608481),(1503,12618036865013211848726),(1504,8633913996085943459883),(1505,70729023428980979902242951),(1506,14020102007353124462637),(1507,3473521),(1508,1080925489730166817),(1509,11437373169657520111647),(1510,3367548648892260790728930442054176270729756678),(1511,869298093987987513),(1512,6442835983),(1514,96718788228420168440864793),(1515,11437247068317056942099),(1516,777516413555760094553181634604),(1517,12483747926),(1518,3506304),(1519,3506368),(1520,7121235940555579719776),(1521,1966209),(1522,1121502422705283232),(1524,13355951674954057474095),(1525,106115489980576),(1526,792729753027199111),(1527,3383424),(1531,14942313113000029519938),(1534,1630397080600928330),(1535,2373324208112046637570628149190690),(1536,747805852612901954708832616486),(1537,15052993577442286829634),(1538,6936682921528952782988),(1540,222109000056931),(1542,10847144907794660253719),(1545,1094495670428459155),(1547,9187564022331163779168),(1548,869295894964731965),(1549,1914089222441812010),(1551,35738087718944),(1552,117570471193471488694116358),(1553,35738087735338),(1554,75264524655624065786445995),(1555,62129588420650),(1557,14362353750),(1558,16309207126),(1560,1116998823145070760),(1562,122406174417886809864421391),(1563,106115489980573),(1564,11142099159290017587238),(1565,767576023550124882096065527823),(1566,106114684551225),(1567,106114684526649),(1568,6288294709540321106910483858055195),(1570,16616688732437931716369072554770653190),(1571,21269676336944938004379873687386734623),(1572,1080983763846643793),(1573,14362820694),(1574,11585037196439035723823),(1575,8929093430319905046642),(1576,13355951674954057736271),(1577,131947905556510),(1578,123323641973908741550309414),(1579,59485224696296469153607600217912557602),(1580,16616688747293212372292601788047179791),(1581,72846414752945833545949355),(1582,7084391996402779259034),(1583,12987624782728029503520),(1584,6789108968389319221384),(1585,75264229273503114548084790),(1586,3288653839),(1587,75264524443924093216317609),(1588,108202661326189092844003375),(1589,960671696029278924051612762146),(1590,14955417426364607916704153666395979791),(1591,96718788444595699669467183),(1592,986394433816969373),(1593,10551893420373096783894),(1594,7121294487350735511648),(1595,508942496047685664),(1596,16617053857906804222867422093791944710),(1597,72542633411202530060918817),(1598,136902151053472),(1599,1080949679992610877),(1601,4722776342873476685846),(1602,576524531562012764),(1603,8043744286519219970071),(1605,4722803382066446860314),(1609,4381530368342877992106098368331910),(1610,2028481148842970340628111674376226),(1611,6863008500583537827867),(1612,10552654602935479763035),(1613,594280738806801738289658585130),(1614,4722884429816101527578),(1616,13208332681419566997542),(1617,1094478076094881946),(1618,16616688715104353277841031299877453839),(1619,851283145185796126),(1620,131957099700302),(1623,105565598990369),(1624,111829881506892948957519927),(1625,1085496168627544240),(1626,1053962166686457949),(1628,1049464069583937707),(1629,6862891410292029530143),(1630,108203104088588605979025455),(1631,1121528811319722137),(1632,8855491099955487432747),(1633,106115422855328),(1634,132504104665241),(1635,102258474082319),(1636,1056846),(1638,8670956114573656211590),(1639,7121271967153038532638),(1640,1022419930287661190),(1641,864774697848676383),(1643,7121285482350571135129),(1644,85772108308513),(1645,8855473044873370263623),(1646,1117012566837813275),(1647,842259452384034894),(1648,85768417288270),(1649,1080949679992873053),(1650,136902151053469),(1651,106115221553309),(1652,7895909108658951888924),(1653,8855504637700055998634),(1654,106394622792082213135155232),(1655,1035933474257379361),(1657,106115221528733),(1659,1085473625552126121),(1660,106114617417789),(1661,4722875442959758254112),(1663,8855139770255010308175),(1665,1058470170803527819),(1667,1000289707586574404256400736290),(1668,136902151110809),(1669,842269349062525062),(1670,66800826230520022209495176),(1671,8855473083357954695207),(1673,195611453197918226425913270294),(1674,1080949679992610849),(1675,1932092624492609558),(1677,75264044855604722401665196),(1679,123314123386405014953541657),(1680,1089933785140813839),(1681,133048557756431),(1682,1089933789570539601),(1683,12322785372643577421855),(1684,106390194929469433955590176),(1686,1089968428347703408),(1687,10551803340134145040398),(1688,2158003661704296463564790914520678909493696955043098509318),(1690,16617236416925606785221221818539524102),(1691,11142090152090762821673),(1692,31738066224965565326655522),(1693,2891904),(1695,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235438b860f0ae9 0x85444085270e8e 0xf6643f8ac703ea 0x183c2b98b790ae9) (w 0x87c46a871705f6 0xb5c44085270e8e 0x20fc1c3826507b2 0x179444382911662)) (q (w 0x21ec09f887f061a 0x19b41918811158e 0x914442813d1106 0xa4653b8988827f) (w 0x99403e413f827e 0x23a450f42d78b82 0x9c3af82fd1a3e 0x21ec27684f10f06))) (q (q (w 0x9ac40888550f96 0x1abc03e88790fea 0x21e4476863d17de 0xc3609f8435158e) (w 0x21dc3c1812d13fd 0xc3441f84df09e2 0x19b443c863d09b2 0x221a186c435158e)) (q (w 0x1f3407683910626 0x3b42b3888681db 0xe1e14c85c101db 0x32c3af802b0051) (w 0x243c17582f105fa 0x99c4b98099054e 0x19c036807304d6 0x72c161824f0a9a)))) (q (q (q (w 0x1f340da8683078a 0x159c4a085610aca 0x220c4088557110e 0x1a643428885027a) (w 0x218c3a3870b0c36 0xa641f813f0fea 0x8441c3883f05ae 0x220c33681f50432)) (q (w 0x12320e5c30d027a 0x12dc06385eb09f6 0xd43e683b1004e 0x11ac04885670aca) (w 0x26341fc804b110e 0x170401480030012 0xc3443e807d04ca 0x161c09e888315a2))) (q (q (w 0x20fc14881cb157e 0x17141bc82ea804f 0x1afc20387430c32 0x1cdc1248a67085e) (w 0x1b5430d869917de 0x11b41db807d17ba 0xec4161854f0a9a 0x25042b287cd036a)) (q (w 0x21ec2ab88870ace 0x21f440888550f96 0x1c2c442813d1106 0x20fc09f87f50e8e) (w 0x218c41f802705ae 0x4f44418ad1061a 0x16242c383e3157e 0x9e14881cb0b02))))) (q (q (q (q (w 0x289c014c5b901d9 0x72c5688581004e 0xa4409e88830cda 0xa644414027861a) (w 0x8d41cc4035827a 0x16fc01481a3047e 0x4f444180350b82 0x221a014c66d061a)) (q (w 0x20442ab8cbd1282 0x1c2c3fa8885027a 0x20fc16b813f0e8e 0x220c01388810052) (w 0x9e615830d027a 0x119a014c3e91355 0xd624084cd016e 0x57a013cc2d004d))) (q (q (w 0x316c0f1404b8192 0x2464a68b6680fb 0x2de22883e90995 0x31e409880f103a) (w 0x1ea43d980b70f6d 0x2a430c40ed8f4a 0x4f620083f08153 0x4fe25084a30d85)) (q (w 0x8c20e5c3d50e75 0x78e1ca839303d2 0x8c630f84f10c79 0xeec148cd1717b9) (w 0x2a61a880a885af 0x2282186c5f71195 0x2cc44f0438782e2 0xf665958840878b)))) (q (q (q (w 0x1e5207bc0f70af1 0x26ea1f0c85102d2 0xf9641087b7003a 0x107e449811f106d) (w 0x229222dccd31085 0x14b426844678be2 0x17c42ea85d30682 0x12064f7861a88d7)) (q (w 0x2292246c5f11285 0x9fc4a444bb8be6 0x119e23388a2898f 0x93a266c2a513d5) (w 0x247439e424f84de 0x12643988b8889f7 0x126c237845c8a03 0x11ec2f345058932))) (q (q (w 0x1cdc1a880a90c2a 0x31140af452d97de 0x36c17b82fb069a 0x257410f88d511ea) (w 0x15e61bb8b310c36 0x1a94198834b0c61 0x3084635458f82b6 0x238c2c789250d2a)) (q (w 0xddc598861b0c7e 0xbec03580710b1f 0xe0c1c28579069a 0xddc5988bef0d5e) (w 0x4bc3cc83fc8af3 0x2bc3ff45c78012 0xa3c14a88a88ba7 0x17ae0678c828bab)))))) (q (q (q (q (q (w 0x23da309c17b1641 0x189e10a825f03c2 0x182a336c9930b01 0xb440f146b3893e) (w 0xf744d446d78726 0x52a1eec101020a 0x22c02346ef824a 0x22e03a8432808f)) (q (w 0x1d2a398c181012d 0x23ac12d873b84fe 0x149c4cd4741855e 0x1e0e21e87de8ebf) (w 0x1da2394c729092d 0x1f2e3d8889d02de 0x1d8c3d5816d08b5 0x254444e416d977a))) (q (q (w 0x1ffe5c687aa8feb 0x1ecc3d287f70f69 0x26d45a98496900f 0x269a408c7450dca) (w 0xeec4b0485584de 0x21de55e889090c7 0xe0a43cc9d71141 0x1eaa43ec84d18fe)) (q (w 0x1d43d8487f965e 0x234e526889a910b 0x34ba485c2150b01 0x2412487c0670192) (w 0x187c3d540c98192 0x13be26f84ee920b 0x267a48ec3d11a71 0x21b2497c0670386)))) (q (q (q (w 0xf342d8493b80ea 0x34c24c49418792 0x13ec4e7494d894a 0x6ee4a181ba89f7) (w 0x212c424875f109d 0xce45d4475f9662 0x4bc09886ca92a3 0x25862b385c092ab)) (q (w 0x33023ddc5430f75 0xc5c1c7499b84de 0x844568499f8526 0x267e0c0899e9343) (w 0x12e24d4c61f159d 0x188c0e844b98c42 0xeb620e83ac83a3 0xcca206c6230819))) (q (q (w 0x61452e43338012 0x26c630e8c849357 0xca4f1c61f13c5 0x5ec04d40338752) (w 0x279e1cf8d348137 0x2892074c17b01d1 0x2cc443e439f873e 0x1260bd804890fb)) (q (w 0xe0a4f4c61f1a61 0x2a24f6c3771662 0x188c67d40a98c42 0xce22380328c43) (w 0x1a024c12b0091 0x177a095c3170622 0x37c5df446b88d6 0x2a040be81e28c47))))) (q (q (q (q (w 0x282e1aa8a9a93ff 0x287e335868b04f1 0x1bf20ddc5f70375 0x1d8a37ec43d0b16) (w 0x189a184ccd90612 0x1f2a512c3fb131a 0x22740b28cef0cca 0x29765d0825e949b)) (q (w 0x10442df8cb90b75 0x204a53bcabf0b36 0x33b254dc761019e 0x8f40a74aa39a76) (w 0x2aa60be8306847b 0x1e94432811f104d 0x83610681409557 0x249255ec87f0c79))) (q (q (w 0x2afe40a8763019e 0x1ea443f89650ad1 0x227c52c80288ad3 0x2b3e5f1888910ce) (w 0x5bc573c0cf12b9 0x2bae16282ac95d3 0x214236dc46f0db5 0x33c3ae4af18922)) (q (w 0x39e0738c6095ef 0x21c255ecabd0f55 0x219257cc7b500ea 0xa1439d4b0b89be) (w 0x2c861dd84948e77 0x2ad62698ab509ad 0x21c21b0c2c906c1 0x37c3d84b2b99b6)))) (q (q (q (w 0x31ec28e4b5f9036 0x10f441e4b678a3e 0x10f441b4b79909a 0x2586142896096f7) (w 0x297e201839d14bd 0x12545628afb16bd 0x125624a8b29092e 0x147c291843b1805)) (q (w 0x300c5e2827695f7 0x18c213bc43b087a 0x76c30c8a53045e 0x26aa5bec3830702) (w 0xcc41978041044a 0x11e61e784789357 0x18dc05f822d0275 0x8b61d286c30c92))) (q (q (w 0x9f613e828315c9 0x1ee2324c56d133d 0x17cc3dc4b7f863a 0x127c16b87b1171b) (w 0x39c08480cb0f4e 0x2cc40178b7f18c2 0x594324877f0182 0x39e13e8b0f0f4a)) (q (w 0x2c3e0b2839502d9 0x1eac0b6836719b1 0xa1c0b64b0f961e 0x33643d54b0f961e) (w 0xd8c1b28ae496ff 0x19261438649072a 0x39e587819f01cd 0x59458786490efd))))))) (q (q (q (q (q (q (w 0x1ab45198ba0972f 0x2a3c145827d067e 0x9144818b6d1492 0x14643d549038646) (w 0xdec3ef8b4f1467 0x40406582ed06fa 0x1d1401589330c72 0xb443ce86ad13c2)) (q (w 0x59414d82af0566 0xabe06187a11662 0x1ea43d980290f49 0xcfc1a081f5025a) (w 0x2cc43da8b0d055e 0x240c3d981650c92 0x2e5c0738ca7148e 0x4b42b442af961e))) (q (q (w 0x15a63248b310216 0x1841598b9d07b9 0x52c1a0896d029e 0x30c157828b0ad2) (w 0x240c58787af02ca 0x39c5cb8ca7148e 0x15fc5cc8240855f 0x82c02f82431762)) (q (w 0x291c157827d15ca 0x39c653890302ca 0x30437740e7972e 0x9f61f4842e8483) (w 0x242157c58b15a5 0x1fca048cb3112ca 0x26bc4cc456983fe 0x18e432e86a71712)))) (q (q (q (w 0x1c422546498cbe 0x325c40946ef80d6 0x240e13785b48f5f 0x13aa4b2c16b1149) (w 0x237e29088df0946 0x18c24d7c31315fd 0xbdc17d8a611872 0x7f40368682948f)) (q (w 0x2b4e06c8bd69493 0x102620084090ae5 0x2c3e0ef81d70a99 0x1d0a53bca3114ed) (w 0x149c4194b978c3e 0x2bf440e4b99906a 0x2e760ff88f895fb 0x10ca2afc7130abd))) (q (q (w 0x19f41044bab8daa 0x2efe48489dc977b 0x2da402083bf0d71 0x10241e48457089e) (w 0x26e429389130866 0x1c5c48a83e904fa 0x9f65ee86f30e8e 0x55c21883cb0a39)) (q (w 0x2f7431e89151222 0x328a35cc43b0e8e 0xd8c53c4bc586c6 0x27ec4df87f294f3) (w 0x27e64fc85b6937f 0x222c45985cb10f5 0x2d922e5c53d0a6e 0x1ed243dcbdd11da))))) (q (q (q (q (w 0x2b5c4504387870e 0x10740a84b65905a 0x2a2031c0630486 0x54660f863d0b5a) (w 0x90e4ee8a9514e5 0x18542da82c90581 0x107667585808583 0x241c47c8c351811)) (q (w 0x1a0c0d44a9583fe 0x18c40ca8671186a 0x2fa454a826904da 0xdbc0064a9583fe) (w 0xe2c1ef4bd386da 0x297453c89888717 0x8544c7828916c2 0x2d862f9814094bb))) (q (q (w 0x2f5e1198b2303cd 0x1f725f3c5f5004d 0x2fa60c2818916d2 0x26b450681ef15c5) (w 0x18f20f7cb5b072e 0x14b25f8c61f09be 0x257c2e2852d8e5a 0x162c55d85751846)) (q (w 0x186c31f8bc70e2e 0x14b25f9c35101fe 0x554176452d92be 0xbdc14e84b913f6) (w 0xd4430d86990d6a 0x1cf408f84f297eb 0x1b0c15289990882 0x18fc4af852d0dea)))) (q (q (q (w 0x2a420383510c36 0x2a4c2d944f397ea 0x15d46118bf30b8a 0x2f1c38b863b1576) (w 0x3fc23d861b0c7e 0x162c054840706a2 0x1bd41e8891e8deb 0x1f7c2d982fb080e)) (q (w 0x1ad45e3863b0e06 0xd4407f847b0c36 0x21d21e8c58b0152 0x15c636a85710856) (w 0x18cc21880130931 0x130405283f108b2 0xf4c2b885d1138a 0x21843f486c3079a))) (q (q (w 0x2f7437486d5116e 0x27843928bc70e2e 0x3fc23d85a9128a 0x80c2c580a906a2) (w 0x130637086cf1076 0xe8c51d85270ab9 0x2f1c38b85af0982 0x162c296895f0152)) (q (w 0x65441d85a9128a 0x22dc13987e904e2 0x283c27987b88747 0x14b415289990746) (w 0x21843f483d117e6 0x251430d863f116e 0xd4407f847b0b52 0x20ec463858b0152)))))) (q (q (q (q (q (w 0xe8c5fa87b88747 0xe8e41d85a9128a 0x2daa03cc0790dfd 0x2e845b644c183ce) (w 0x2e42279c215083a 0x5a435845718392 0x14c1af87b70b12 0x6444aa879316ea)) (q (w 0x262430e857119a2 0x14e10a8343151e 0x1ce4627828716d9 0x25fa0b4c4f31312) (w 0x228c30f89b51676 0x18ee30f88a28b5f 0x313a358c5f3117d 0x330c69f839313b6))) (q (q (w 0x2b9c41046f58302 0x1bd43db876f0376 0x5bc451473d8c76 0x1bd439e87b70ede) (w 0x288237ac8051a46 0x4b44fe473d86ce 0x17562ea8396923f 0x187c0dd8ae91041)) (q (w 0xf2c49b494580ea 0x2c6469384750806 0x1d421e862115aa 0x2a0469f85d492ab) (w 0x5f44aa88c90832 0x57c6978c210f26 0x198c36a891101b6 0x1dbc00e8bdd12ba)))) (q (q (q (w 0x187c3db8075128a 0x2084459885f0fca 0x201437a88390376 0x287220cc8731146) (w 0x208445f82fd036a 0x1a642fb85f312fe 0x213c59888050c36 0x1756466876f0832)) (q (w 0x1bd626c8a5715a9 0x132e49280a10995 0x9bc30d8d211539 0x2014459885f0fca) (w 0x1064427801d1662 0x1bcc08c84ca8edf 0xd244f844cb97ba 0x3a425b88cc928b))) (q (q (w 0x217c54e8265116a 0x42c45987e50c36 0x198c402807502be 0x21cc47684350baa) (w 0x2444451851f09b2 0x213c00e8b3117ba 0xbd44a240e98832 0x22a24a2c105029e)) (q (w 0xec4011805f0066 0xac2228095012e 0x1082011c17b116a 0xbc1d888a90b3e) (w 0x24c04b80510062 0x30c01186cb00b6 0x3a44a280c1018a 0x23b428f843509b2))))) (q (q (q (q (w 0x1dbc46488a3116a 0x99428980cb1222 0x1f9430d885f153a 0x1d40af810b1166) (w 0x213c00e880510e6 0x10645988bdd0cc6 0x172019c5d502f6 0xec44548063028e)) (q (w 0x13c0288031005e 0x1b2c02d8093012e 0x31406186ed0046 0x8e0bd88b50182) (w 0x23a427c846d0d85 0x18f435c8349086e 0xbd426c8a5b13e2 0x8c3098105128a))) (q (q (w 0x22d40bd8033093e 0x1dbc46488a30baa 0x9ac13285130196 0x1f9430d885f153a) (w 0x1d40af810b1166 0x213c00e880510e6 0x10645988bdd0cc6 0x2f41ac80588047)) (q (w 0x1b0c2758a670c86 0x10dc5c086330c52 0x22c21783c90036 0x43c04e826700ea) (w 0x185c23b822c8067 0x1ae421b8a5306be 0x134c26c89b50c7a 0x44c44a803307c6)))) (q (q (q (w 0x42c04e80230f26 0x144c54e815f04d6 0x24cc357887300ea 0x186c32b86630daa) (w 0x1f945ee89e117de 0x2cc440288b310be 0x213c00e88a301de 0x10ba011c5d50832)) (q (w 0x13441f184d90da2 0x2674267403389ae 0x160c32d83e30df2 0xce019810b02be) (w 0x8c44f8865708f1 0x13e2788bdd13c6 0xe0a011c0230f6d 0x2c6421e85b50c22))) (q (q (w 0x2c1c464826515ba 0x1be438f806714e2 0x21cc5f7895d0d5e 0x1edc30f80cb003a) (w 0x213a02cc0230426 0xcf41a48c4f0706 0x9940f080251532 0x42c033825f04c6)) (q (w 0x2fbc492895d0d5e 0x17630f80cb0046 0x34a44dc844b0db5 0x137c1e7887300e2) (w 0x1f9444a87330a66 0x2fbc37c88c51166 0x187c492895d0076 0x1b2c04c8333003a)))))))) (q (q (q (q (q (q (q (w 0x18e3db80cb00b2 0x8c4398b191a59 0x187c5f786f9003a 0x10ec1db89468127) (w 0x1c1407b89370352 0x136c26188730c52 0x225408c84dd14ca 0x2314459885f0fca)) (q (w 0x2f630f8bdd0daa 0x232446a8289109d 0xf8c2bb858b0c22 0xec26c80bd09a6) (w 0x257404987170216 0x2c541328747124a 0x32c01180630022 0x1740fa88c50c3e))) (q (q (w 0x17600e87b700b2 0x96012801f11ed 0x1b2c54c80af13b9 0x8c02c805d004a) (w 0x3ac12f40599146 0x1edc08883570046 0x17641c863b0f26 0x9940118c1f15b9)) (q (w 0x17641c805d02ca 0x1e4c3db8165121d 0x17641c805d0c76 0x138a031c43d0461) (w 0x10c2049c45301ae 0x349446440bd8926 0x3a656e8022818b 0x2f6310843d0179)))) (q (q (q (w 0x347a075c01d17e1 0x17cc46640cd819a 0xbd440082c0828f 0xf9406f8c6505de) (w 0x25f42fb88210f6e 0x1d1431c88b30fca 0x198c5f787370e3e 0x187c476849f17ba)) (q (w 0xb344f8422d803a 0xb064af88e901fe 0x300c2ab858b0459 0x217c31e88ed07a6) (w 0x1c7c4d38a0f03ba 0x7430f88c517de 0x233219ec8cd1166 0xa7431b855b0d62))) (q (q (w 0x5a4410883917b2 0x165446a884f0376 0x22cc3f285b50c22 0x1c7c00e8023048a) (w 0x16a44f086a717de 0x8b446643598ade 0x155c1ac81dd0b56 0x2fdc33e8c03067a)) (q (w 0x187c00e863d10be 0xa745ec422d9166 0x6ec0b488211072 0x5a62b78023048a) (w 0x262410a8ba91561 0x20845ec86011072 0x213c4f882f7058a 0x1a9c00e824502d2))))) (q (q (q (q (w 0x5a6011856f13c2 0x754466854d0d61 0x184411781690c6e 0x14ac11685b10b6e) (w 0x2fdc60187050cfa 0x1c24459885f0fca 0x18f45f7871f0e8a 0x22542d4861f003a)) (q (w 0x3ae19e856f01d6 0x128c0b4c97b1199 0x187c00e88ed01d6 0x22fc27089f481d7) (w 0x1c1438885f30a56 0x217c25188cd17ee 0x23b43a287091166 0x3ac30f801d0c7a))) (q (q (w 0xab20b4c1690ade 0xbc400882c51842 0x9840d581cf1796 0x37c38e80670076) (w 0x208449b87b707ca 0x51c4be85f70946 0x8c459885f0fca 0x15846124147803a)) (q (w 0x18e45a38146845b 0x11d45ee86630e8a 0x5a407588c911da 0x187c00e863d09da) (w 0x51e0be866481d7 0x2312075c0eb1199 0x1b0c33c8359134e 0x16dc20683d3126e)))) (q (q (q (w 0x22cc42f82891192 0x11d45f7871f0046 0x7430f88ed0c7a 0x32520b4c0eb04ca) (w 0x17dc251882105f6 0x22cc42f87e512fa 0x5a442788d5043e 0x18f40758265119a)) (q (w 0x3ae30f801d11da 0x162c462805309e5 0x217c464840d13ca 0xd2439b80231166) (w 0x1abc3aa883911aa 0xf3c00e861f17de 0x246a029c0eb0a2a 0x16bc2bf88a90186))) (q (q (w 0x10d4011805312c2 0x1e4c10f82f50692 0x20e402c88d506be 0x187c5f786af0eaa) (w 0x3ac28a849f003a 0x2ff44624053919a 0x4b41f18a730686 0x225426c86111706)) (q (w 0x20e40298533136a 0x8c1af87550f26 0x1d1c38b8bef0d5e 0x7430f88d50692) (w 0x22fc1dd897c80a7 0x10d40298265138e 0x9da02cc0eb10e6 0x18a431a822b0d0e)))))) (q (q (q (q (q (w 0x2574021801912e6 0x1b2c3db809902be 0x10cc3dd807b0586 0x319412d8b3f04c2) (w 0x153c2a581ab03aa 0x22fc2ab887300b2 0x25844e385bf0b82 0x914459885f0fca)) (q (w 0x1cdc3a28709003a 0x198c3a3891517de 0x3ac21a861f17ba 0x2334011805304ca) (w 0x17200cc0eb018a 0x26b449e8a370716 0x79c11a87bb1a36 0x17044b089c70b7e))) (q (q (w 0x3140dd8023116a 0x213c07580e9086a 0x141200cc8cd0032 0x64451401d8dc2) (w 0x8e2dc81e68033 0x7d426984170685 0x162c4e2857507c6 0x1661ea894680a7)) (q (w 0x1d8202ec52718a1 0xd5c4fd40c58226 0x102c19740e98c3a 0xa9434c863f155e) (w 0x44e2fc801881d7 0x128c28d83eb0855 0x1b541dd82d70936 0x24da0b4cbdd0dd2)))) (q (q (q (w 0x1d8a115c4db09ba 0x91c197417782ee 0x311a13bc2a5155e 0xa8c54a433d83fe) (w 0x1a1438b82a5053a 0xd6630d8747067a 0x1dc21c1c5fb0031 0x5dc3ad816517ca)) (q (w 0x339447d839487ab 0x6ec1ea832102ca 0x5dc3ad81650e9e 0x55434a43d58ec6) (w 0xbd41c182a5193a 0xd9c3ac83490e9e 0xa4c1cb81bb0eae 0xf541b7836d0ea6))) (q (q (w 0x5dc3ad81650c3e 0x5563b18cd90ec6 0xb7a0bbc61f0ec5 0x34c40f43d58626) (w 0x187c44f43e58eda 0x102e30f882c87d7 0x1f5220bc3eb03fe 0x2d5c4d784198c3e)) (q (w 0x2f8c4a18b31141a 0xa6c19f4431882e 0x112e30f889c888b 0x112a229c61f1131) (w 0x11b64a181b50be6 0x2cc423cc36316dd 0x2bd466444cf97c6 0x74c335868b04f2))))) (q (q (q (q (w 0xbc416284cf0832 0xddc3fc846d05de 0xfac0fc81851662 0x105c22985a902ca) (w 0xfae31c843117c6 0xbd41c4844505d9 0x105c598863907d6 0x10621c4c43103ea)) (q (w 0x31cc66443eb86c6 0x10c40b283890cbe 0x6ec30f88148713 0x17d44a144179662) (w 0x105c1c480df004e 0xe264828b310376 0xfae598836507d5 0x10c620b80df1209))) (q (q (w 0x2414222c0751991 0xc240b78c1688a7 0x2cc422988ff02ca 0x250c2f9844b036a) (w 0x105c0bb80cf0712 0xc6c6624389920a 0xe2659889430712 0x62236c64902b9)) (q (w 0x13762e484cf8be2 0x2ae21c4c38917c5 0x94c2d185a504ca 0x1b9c34289150e16) (w 0xeec24c81b50dd6 0x2cc41478a1689c3 0x24542d18cc889c7 0x10d422289bb0cc2)))) (q (q (q (w 0x9c482841702ca 0x17cc2258b310376 0x2cc416e841916ae 0xc641898418888b) (w 0x138c5b784f99662 0x141659883890c0e 0x106414a84450b81 0x181c271850505ba)) (q (w 0xa562fa8b310712 0x166c4b884110b75 0x1a0414d83d485bb 0x69c1d88431090e) (w 0x9941eb81f507d6 0x16ec336821b0832 0x6d412289c30b7a 0x182c20b85f30896))) (q (q (w 0x264c16e81bb004e 0xa5427c85f50be2 0x13821eac3891662 0x17cc2258cc908a6) (w 0x12dc0bb80d3093e 0x264c16e83d50a86 0x9c30583890be2 0x6ec14a84f90bea)) (q (w 0x33120bbcb31082e 0x2b2a14acb3109f2 0xe4434b836d0cc6 0x86c15285b905e2) (w 0xe241228b310816 0x11e420b844b036a 0xc2210dc4191662 0x241410d81651506))))))) (q (q (q (q (q (q (w 0x10c414a84191662 0x17d44c98019004e 0x17cc0bb85670be2 0x5de59881bb09f2) (w 0xe241c8823315a1 0x264c5988177051e 0xe240bb84e30c12 0x32ca0bbc94317c6)) (q (w 0x50210dc39503de 0x6ec260428f9646 0x5dc4a4828904be 0xa564a185f31662) (w 0xe545ab828f09f1 0x250c0dd8295072e 0x5dc4a48b310512 0x6e4471428f97c6))) (q (q (w 0x8cc68d42958362 0xa3c4a18397072a 0x2524598828916b6 0x18242de42dd82ee) (w 0x8cc49e8289046a 0x2cc40bb8949051e 0x18aa11ac94317c6 0x1aa433189bb16b2)) (q (w 0xa3c0fa82a5065e 0x5dc4a48b310512 0xb7420b80df02ca 0x102c63383ea85bb) (w 0x642fa802705ba 0x13e41c88349091a 0xa2414781bb046a 0x2f8c0bb89491662)))) (q (q (q (w 0x2c1a0bbc9051286 0xae45cf81cf03c2 0x2c9444b42358006 0x2292147c177118e) (w 0x2c4c61842dd887a 0x1a6461d895c8713 0x25fa1eac1770c36 0x235413283d501be)) (q (w 0x1ee41a481770b86 0xd0c1a3829b1046 0x2c4c5b143d58572 0x21441ea83e106d6) (w 0xe243dc834314d2 0xd1c11a89090686 0x8d45c98a40846b 0x1bfa1c4c343000a))) (q (q (w 0x1fea1eac389151e 0x235402e85e503a6 0xdac4288af116c6 0x22944e68795005a) (w 0x9143f488b70f72 0x8a45ee86f30692 0x21d45b483e90ae6 0x230411a80190a4e)) (q (w 0x74e0bb87470e2e 0x232c13e873b0ce9 0x22dc430805d0c1a 0x1c9c2e688b90fd2) (w 0xfa42b9829b0e8a 0x5dc3a387170a4e 0x1bfc15981d284fb 0x149c2e683d50712))))) (q (q (q (q (w 0x1c9c11a80191182 0x74e0bb829b0e8a 0x231c0e983fd112d 0x74e1c486ff0172) (w 0x221c24584d90c31 0x189c03384330776 0xf8c2c4823f16c6 0x74c58483fb1216)) (q (w 0x2f745f786d50e6e 0x8d44c488c110ea 0xd241c486ff0566 0x232a0e9c17707aa) (w 0x17b4279423f960a 0x9f4463898d144a 0x262444b88751172 0x8d4460801914d2))) (q (q (w 0x1a744e2427d83a6 0x112411f8389969e 0x1c9c39b87170ba2 0x149c3a28bef0e8e) (w 0xd2413e8217118e 0x230414d81d30686 0x5dc11a89890032 0x26e4306867e83a7)) (q (w 0xfa43a387170ae6 0x74c1a3423582ee 0x189c5798b6283a7 0x26ea11fc21514d2) (w 0x17fc1f088871256 0x6ac0e388230f72 0x30c411b836b04b6 0x29a41a181d316c6)))) (q (q (q (w 0x19c10a83470536 0x2a340e941c7847e 0x57a0e3c215038e 0x1e545ee866312ca) (w 0x19c03d86ff024a 0x71c3dc804d0216 0x25944ae41c782ee 0x221c4fe80df0f2a)) (q (w 0x208c09784630172 0x241fe81770376 0xbcc4114237825e 0x5dc1c089bb05ea) (w 0x95c357866315e2 0xd1c5f78bdd0692 0x118c05c88870682 0x8dc42883fd0666))) (q (q (w 0x1ee40338009025e 0x1e211bc177038e 0x8de11b807980f6 0xa2c57881ef144d) (w 0xb7446541ef82ca 0x19c147843503de 0x7be0e3823710ea 0x24dc4dc846f1369)) (q (w 0x6c08e86290456 0x2454331843302be 0x2f744ae843b086e 0x2184033828f0e8e) (w 0xfa43dc87e9116e 0x71c4638237112e 0x7bc03c809910ea 0x235203cc8a502ee)))))) (q (q (q (q (q (w 0x20dc42689011a2a 0x1cdc4f941c782ee 0x5dc5f789fb136e 0x5dc03a804a83df) (w 0x116c18383088097 0xa1c509423782ca 0x209c3c18836847f 0x5dc6374257906a)) (q (w 0xa3e0bb89f884fb 0x25ba16ec22f0e31 0xf560c281870306 0x26aa049c1190125) (w 0xf5e0ed82a505ee 0x1334152824d0901 0xa943ed43e182ee 0x3a21f5ca4b198e))) (q (q (w 0x1ed46638a4b054a 0x18fc1f580750ee6 0x2c6c0dd89af0c36 0x10f45e840e982ee) (w 0x2abc0ca81df051e 0xd5c197824d03ee 0x1dcc07481150c66 0x1ed43d687a30f2e)) (q (w 0xfac036807300ea 0x186c31c863f1636 0x26bc66382a50e8a 0x5dc0dd8a4b0586) (w 0x1ed4031877281d3 0x5fc0b281158f4a 0x103463c43eb97a2 0x2fbc49284a70952)))) (q (q (q (w 0x1d74067817713c6 0x21a43e388710f02 0xfac03a806f10a6 0x5940bf818117a2) (w 0x6ec14c8a4b01d2 0xfae00c80e984ca 0xfac43a80750f71 0x102e230801887d7)) (q (w 0x62208c5fd0031 0x17a400c42b5856a 0x10662ef8018882f 0x62218c9090031) (w 0x176400c44458bae 0xe160bb83848897 0x148a15fc5c3057d 0x5dc28f445382ee))) (q (q (w 0x1186232801888b7 0x16d2232c5db0031 0x5dc30c447982ee 0x121e0bb85b28903) (w 0x1482245c1770c29 0x5dc28e448d82ee 0x12a60bb8616894f 0xaf2260c5c30c09)) (q (w 0xaec00c42bd8b86 0xe060bb83808577 0x236a270c17712b9 0x170c4c444e382ee) (w 0x14160bb89b489f3 0x1cba28ec1770d29 0x5dc39a451f82ee 0x148e0bb8bee8a43))))) (q (q (q (q (w 0x1d122a7c1770c35 0x5dc4f0456182ee 0x160e0bb8bdc8aff 0x26e22cac1770e8d) (w 0x5dc4f5459f82ee 0x16c60bb89248b5f 0x1d222d9c17713c9 0x5dc47645b582ee)) (q (w 0x16e60bb89228b6f 0x23ba2e4c5c3153d 0x5dc31e45d582ee 0x141e0bb85068baf) (w 0x27ea2ecc1770e85 0x5dc5ea45db82ee 0x17a60bb89a28bbf 0x311a2f6c17711a9))) (q (q (w 0x304c00c45f182ee 0x17ee0bb8aac8bf3 0x144a2fec1771259 0x5dc645451382ee) (w 0x181e0bb87f28c0b 0x143a304c1771391 0x5dc64e450f82ee 0x17762ee80188c1b)) (q (w 0x882309c177145d 0x5dc641422182ee 0xeb62e183ac8c2b 0x143201bc177006d) (w 0x5dc341450d8b86 0x18662e18a408c2f 0x236230dc177136d 0x5dc64d461d82ee)))) (q (q (q (w 0x18ae3bb80188c3f 0x2a7231dc1771a51 0x5dc23f463d82ee 0xae615c801888ff) (w 0x11a210ec5c30439 0x170c1cc44698b86 0x87e0bb821e8733 0xa5a1bfc17706fd)) (q (w 0x14c400c429782ee 0x13360bb84cc8a63 0xb5a2f5c1770bd5 0x5dc1da42d782ee) (w 0x3de0bb80f6876b 0x3b2014c1770051 0x5dc0e540ed8b86 0x190e0bb88108397))) (q (q (w 0xa42072c17701c9 0x5dc277429182ee 0x19260bb87fe89df 0x250232bc5c30ebd) (w 0x170c521466b82ee 0x19fe0bb8a1a8ceb 0x282a235c46b0031 0x170c55a468182ee)) (q (w 0x2462e180908d07 0x2d9a345c1771545 0x5dc4f8469582ee 0x3f60bb80fc8d3b) (w 0x2bea064c1770191 0x5dc46f46b182ee 0x1b2e0bb8abc8d73 0x2df2368c177157d))))))))) (q (q (q (q (q (q (q (q (w 0x5dc52446db82ee 0x1bae5e280188dcf 0x15a237fca790031 0x5dc4df456982ee) (w 0x8ee0bb823a8e33 0xf420a8c17702a1 0x170c2e543d182ee 0x665df80188b97)) (q (w 0x7b2397c1771205 0x5dc29641ed8b86 0x13e0bb804e8a5b 0x1cce0bb85c310f5) (w 0x132a019c1770065 0x5dc16044cb82ee 0x1660bb80588583 0xcf20b4c17702d1))) (q (q (w 0x5dc1ac433d82ee 0xd662e183ea82ef 0xd34196822513d9 0xbec17b82e50c62) (w 0x20da196c63f0d6a 0x2d9442143eb9202 0x86e144821a8b87 0x1a7239ac19d12d1)) (q (w 0x10d4246474385fa 0x16542938c1a8e8b 0x1d26436886f0e8f 0x1c5c0148bb90ae9) (w 0x1714245475f8b2a 0x20d42ea88328edf 0x11e448e84868eef 0x20cc65e88088f03)))) (q (q (q (w 0x110409c4793906a 0x202c15286568273 0x212c65e880a8f6f 0x188441347bb9092) (w 0x14723edc837105a 0x207c17e87e5854a 0x1eca3f9c84d0eda 0x3f23fcc78f02d6)) (q (w 0x1c40b147ff854a 0x5ce0b989e29003 0x1412402c621101d 0x1dec2788811893e) (w 0x20e60b5879c9043 0x208640a877b1042 0x1582427c621103d 0x21ce284885f8dca))) (q (q (w 0x1d5c405831b0725 0x205243dc16f02e2 0x1cc2408c4d91022 0xdb45448a8b005e) (w 0x21ec3ab880b0292 0x2084408816f02e2 0x2064468879d102a 0x20e440a47319046)) (q (w 0x292c28148118ef6 0xa1c40f87ed101e 0x9c339880b0532 0x2064084849f095e) (w 0x140e40a826502ca 0x2a2c41cc6731015 0x140c44ac0c310f7 0x594047809500c2))))) (q (q (q (q (w 0xe3c41c45039022 0x5164088165028a 0x51408484b71045 0x22420d81651032) (w 0x106e1b68a8a8113 0x42446880471072 0x225440881651032 0x5942818089011a)) (q (w 0x29f454440479022 0x214339880b071e 0x2160b28811008e 0x59404b841b1809) (w 0x29f45e940899022 0x202c044807f071e 0x20643df80af0ce6 0x40400f80851022))) (q (q (w 0x53203fc04702ca 0x1fc02d804d0e62 0x11c40881650212 0x5940a28096808f) (w 0x30c43d8047010a 0x2a42023c811008e 0x19cc405804d972a 0x20e2023c811008e)) (q (w 0x12242f7405b9512 0xbc02d881080ff 0x23d42a7405b808e 0x42c52580e4810b) (w 0x21c143814b0fda 0x32c07c80f5071e 0x5943ce86731016 0x226023881100b6)))) (q (q (q (w 0x202c398804d0209 0x59440880890ce6 0x3ec545838e809b 0x22640881650186) (w 0x17c0438a91071d 0x202c044804d02a6 0x594023805b0ce6 0x29ec3ab40479022)) (q (w 0xd4434e4047808e 0x2f2c557879e809b 0x2261358c5680b7 0x2360ce820b0281) (w 0x129a04bc5970901 0x303417540f5887e 0x3243ce40f985da 0x42207dc8091026))) (q (q (w 0x2b920a2c12b0056 0xf84072414b8cca 0x1e140b58888829b 0x6b4136825285db) (w 0xf860ac86a50c62 0x106e29481f10b99 0x208a244c4cf1045 0x168416b45038be6)) (q (w 0x17cc24f80271036 0x203c40c84b7095a 0x11c40244ad9046 0x2bf22cbc815093e) (w 0x12b42928a310a06 0x127c40a85331026 0x14962cb881f008e 0x207428187791035)))))) (q (q (q (q (q (w 0x1c542b087270e12 0x2fdc38885250afe 0x203c21d83a50dba 0x205c2db85330b2e) (w 0x11c24f850509d2 0x203425683ff102a 0xfdc2cd842087ff 0x165c40f806107fe)) (q (w 0x16dc40984d9086a 0x11c24f85330a0a 0xfde25688151042 0x53c16a80ad057d) (w 0xb4c15e42d58682 0x203c427881485a7 0x2cdc43343ff808e 0x15c40c883fa8843))) (q (q (w 0x12b63f188a48323 0x15fa273c4e71261 0x165e5a785259266 0x17cc25282d70d81) (w 0x6940d081a71136 0x1d9c069886b0ece 0x15142a0860b0636 0x17be1f1842a8b37)) (q (w 0x4e2339c2f50d65 0x22c422d85b709d2 0x9943058b5b093e 0x17b437c82f505ee) (w 0x14d42a285230d3a 0x226c42c87d70a82 0x87a09cc5f71032 0x10d413285b70ce6)))) (q (q (q (w 0x15042a285bb16b6 0x1d1a29ac89b0a86 0x9bc47c45bb8b16 0x16ec456890b1292) (w 0xe640fa85351162 0x1a141a483511062 0x150c29f854f0272 0x6942f986c1099e)) (q (w 0x17dc40c81a70342 0x16dc24f859a8273 0x6942fa87cd1136 0x17dc40c81a1034e) (w 0x21aa09cc139108e 0x14d644d88b1087a 0x22e409c8435082a 0x331429a84a68273))) (q (q (w 0x1be444d878b09e2 0xc6c305849f0a46 0x10562a285411172 0x112414483891161) (w 0x13f42e88949111a 0x16044568527173a 0x1834197810b03ea 0x10543698831054a)) (q (w 0x284c1c982650692 0x5942a1853f0636 0x1f342f986c10272 0x1a142fb88190bea) (w 0x1584393854f0c7e 0x133c2bf89330e2a 0x6940d081a71172 0xc7a09cc13911a6))))) (q (q (q (q (w 0x206409c84bd0b36 0x22e42fa85f70f9a 0x6940d083ab034e 0x8a41044139875e) (w 0x69634c854e8343 0x160a0d3c3670729 0x5bc3ac431f942a 0xc5c48b43898f3e)) (q (w 0x4e45548ae28757 0x105609c8a76875f 0x12ba1d8c1390761 0x4e400644af8272) (w 0x2e09c800a801b 0x296a003c139000d 0x4e425b44bd8272 0x14d609c874a896f))) (q (q (w 0x2b8a29fc13915c1 0x4e45b945418272 0xf7e09c83de8a87 0x200a2a2c1391765) (w 0x4e4024459b8272 0x19ce09c86ec8093 0x4ca2c9c1390b25 0x4e468d41338272)) (q (w 0x1bb609c8b8e8d67 0x78a398c1391489 0x4e41ee41e38272 0x1d0609c874087bb) (w 0x4aa3a5c13913fd 0x4e439d412b8272 0xe2e09c838a8e77 0x29723b3c13917a5)))) (q (q (q (w 0x4e436b47798272 0x4e609c81448daf 0x6ec5a3822d039d 0x73e14a82ee828b) (w 0xe5c1c9828118e9 0x4443684295860e 0x1e1c1b2882d0da3 0x9ec1838237072a)) (q (w 0xc4c18d83190faa 0x18323c2c1bb06ee 0x1f36416878b8222 0x1e1c3ea8363099e) (w 0xa54140827b0692 0x20543c283970726 0x1e1645287ab0376 0x16c431c811b039d))) (q (q (w 0x23441685610a3a 0x205444c8857113a 0x249c0b041cf8446 0x29d412d80670356) (w 0x1d8c06781cf045a 0x205417a86b30636 0x1e140b287ab0376 0x1e2c3c341cf8512)) (q (w 0x20b43ea836d099e 0xd24659838b17ae 0x20545a381cf127a 0xa243c287ab0376) (w 0x1cd41d341cf914a 0xe3435988a4845b 0x6ec1c6808d0f0a 0x262c013438d8f0a))))))) (q (q (q (q (q (q (w 0x106239ac8151376 0xcdc68585bb08c2 0x19c12f8bed03ea 0x178439086630e6a) (w 0xd9c07f85970b06 0x1eac1c883490716 0x73c450878502ca 0x6ec44e852f113e)) (q (w 0x73e25d8287071a 0x2b0a1c5c1810ec5 0x198c4168165139e 0x33c1c5438d8b06) (w 0x73c0dd8815071a 0x1e1a0e7c7850f56 0x6ec0bf81810da2 0x252c22e438b82ca))) (q (q (w 0xb5c18f846f014a 0x16c401d80710776 0x11ec5ff40a589c2 0x3fc2cb869d0bda) (w 0x2aa4540814a871b 0x694175414b82fa 0x2c4414d82590356 0x2d141058bb1067e)) (q (w 0x1e74143839105ea 0x9663cf856d0376 0x214a20cc2e7043d 0x1e8c1ce839b0116) (w 0x17cc430408b8daa 0x51c54083ae88bb 0x12f4093814e828f 0x12e41eb8754875f)))) (q (q (q (w 0x10d4536447b86a2 0x165448a88530856 0x12ee2ab839d0736 0x152c297c70b0b29) (w 0x216c1d0839b0976 0x22c38644bb88ba 0x6d41cd83a10aa2 0x117442d84bb0fe2)) (q (w 0x1b5446788568117 0x22c42e839d0736 0x12ca045c58310a6 0x17dc430434f869e) (w 0x62a045c08b101a 0x71410b8641025e 0x1ac08e815e8317 0xe6e33985be842f))) (q (q (w 0x1d8c3d580cf0b61 0x246048883e873b 0x17441d984490939 0x2a845c343a18a96) (w 0xece03387c90d5a 0x164a22ec885176d 0x8543138af314d2 0x8360ce820c8967)) (q (w 0x2baa25dc9e7092d 0x26ec1788bcb0076 0x22c47a86990e3a 0x106440b863c8aa3) (w 0x144c03a82530306 0x22c2ca89210a9e 0x1cc03686288833 0x10435246278116))))) (q (q (q (q (w 0x1542320c08b0096 0x153c10f806f0496 0x1f62368c0df09c2 0x1c360c181891942) (w 0x16211fc181047d 0x22c28a822b0796 0x19c08584b28a2b 0x2132390c9bb0e3a)) (q (w 0x1b545ef4735870e 0x8441cc47559a4e 0xfac34e478586d6 0xe4450478b909a) (w 0x1e443da88af0fc2 0x4bc0938837054a 0x34ba3d1c81f0116 0xa8411281db194a))) (q (q (w 0x181c3c581c70cc6 0x1f842c185b10bb6 0x1e4441b87b5115e 0x22c4268d1507d6) (w 0x42c04c81bb0822 0x1e8c0e3c127025e 0x1e2e06f85b087d7 0x1ed408583831106)) (q (w 0x71e1f581c7103e 0x1e443da816b1141 0x71e09381c707d7 0x1e8e3da816f1141) (w 0x71c1f289d70c85 0x1b7a3e4c3831106 0x2d3408481e90472 0x5ec0188095011e)))) (q (q (q (w 0x19c56684bd0182 0x175c27085b1086a 0x37c3da84b709b2 0xe0c44188a10f6a) (w 0x11840e3841309a2 0x23e40f88a10f92 0x5c442680311269 0x1db445084b70182)) (q (w 0x1ed41f587a3097a 0x1344209808f02ca 0x10444658461038e 0x11ac2be8346811f) (w 0x135c04780050862 0xff400481c708c2 0x23e23081c70012 0x16da030c0611809))) (q (q (w 0x21e404ac291084e 0x220c3b680d109c2 0x232a084c8a102e2 0x8f427b83dd061e) (w 0x1a9c1a7879102f6 0xa6c0e387b50afe 0x140048a99015a 0x6ec42682b1106e)) (q (w 0x5ec27d879083d3 0xfac27d423982ca 0x40401883af0f22 0x2a64056829b0472) (w 0x37c3da80050012 0xb4c15e82d10f6a 0x23c41b81e9103e 0x17cc68740319106)))))) (q (q (q (q (q (w 0x158431c88cb05e2 0xf9440f829b1292 0x1a520f4c8830062 0x8e626c88a110f2) (w 0xb440f48b3d0fe5 0x20dc16982bd07ca 0x7a60188883011e 0x1be40dd823909a1)) (q (w 0x21c405c81c70a46 0x232a018c1e90062 0xc601881e98bea 0xbc40f881b90c65) (w 0x8e604580df0e46 0x94417a816512c5 0x1ed457c87231376 0x158433189210c72))) (q (q (w 0x8544a485830b2a 0x207c14d81f5066e 0x2e400483fd056e 0x37c270423d838e) (w 0x1ed457c83eb0563 0x1ce427c42bd9292 0x8f401682bd0b02 0x23c52a86df0b4e)) (q (w 0xadc40f84130566 0x71c05c800907fa 0x6745b088ca847b 0x1ed215ec375152e) (w 0x50c5d683dd0212 0x29cc27982bd0f0a 0xac20a1c84d0826 0x252415ec7b515f2)))) (q (q (q (w 0x2b4047814305a7 0xadc40f82b3132a 0x21341c383fd10e2 0xc40f48883047a) (w 0x140048a990172 0x8541694143838e 0x8f442683870286 0x241fe82b7103e)) (q (w 0x220c01881c70172 0x247c426403183d2 0x50e3da83eb02e2 0x24844bb8c590bf5) (w 0x1d9a11ec08b0b2a 0xb4e0be89cb0cca 0xd020a1c1431141 0x187a187c1c70062))) (q (q (w 0x17fc301834703ea 0x31721a7c871038e 0x207c3b681bb0182 0xd3c44180df1446) (w 0x144c06580bb05b6 0x160c331830f0f6a 0x2ee0a181c710e2 0x2ec4a489dd07f9)) (q (w 0x26ea05dc1c70012 0xd9c0a1c81f07d6 0x232a16dc7b50376 0x67c1ba8c61063a) (w 0x2cc017c02f033a 0xb6c42688f10eda 0x25243da830f15f2 0x2ec231888313ba))))) (q (q (q (q (w 0x71c43885830cc6 0x7341b48142833b 0x220c059830f000a 0x160c33180bb08c6) (w 0x252457c87b5038e 0x1b7c10883468287 0x71c4ee819d0286 0xd941b58c5c833b)) (q (w 0x8942bb41cd8346 0x76c3fd84290b22 0x21f412289c109c2 0x50c426879107d6) (w 0x1b7c161836306d2 0xc3c45787e1039a 0x165438b85230d5e 0x207c06f849b1186))) (q (q (w 0x11243da819d061a 0x1ba405d84631106 0x50e0e388710b06 0xaf4270892f1291) (w 0x1db20cec7b501be 0x247c426802f0bbe 0x2cac0a1819d07d6 0xc3440f80df0936)) (q (w 0x112418783490f6a 0x2ec23188830166 0x160c37485230d5e 0x149c461402f8062) (w 0x21404a890c8063 0x5bc42681bb103e 0x1db4084887901a2 0x228444187b510e2)))) (q (q (q (w 0xeec51585d68167 0x19dc09f81bd086e 0x1c404a86330c6a 0x144c2d884e10236) (w 0x2ee04585830daa 0xe3a068c349065d 0x232a084c25b12ae 0xb4c4a48d0f0be6)) (q (w 0x75c05d8171109a 0xbd456082f10f22 0x158428e86630c72 0x22bc3f080990b06) (w 0xb8405988a110e2 0x23c0178837054a 0xbe3da888301be 0x207c30085f70441))) (q (q (w 0x7a400288a1005e 0x1b6410b8442805f 0x136c11586bb0d4a 0x22c4ba408f8116) (w 0x2ee045862e8167 0x18ca000c08b0001 0x22c31a41438116 0x71e04587ea833b)) (q (w 0x1afa0e6c08b0749 0x22c49b42bd8116 0xb6e04586c285a7 0x18a2187c08b0cdd) (w 0x22c316431d8116 0xdae0458a2c869f 0x1caa1c3c08b0b65 0x22c1f343a58116)))))))) (q (q (q (q (q (q (q (w 0xf960458a64875f 0x2b6a1f3c08b14a1 0x22c55243eb8116 0x110e0458b808863) (w 0x2f32230c08b17ed 0x22c601446b8116 0xe60458038897b 0x30d226bc08b0be1)) (q (w 0x22c35244db8116 0x13ee04588e289ef 0x13aa2bec08b1841 0x22c09144eb8116) (w 0xab604582ac8247 0x18f22d3c08b18d9 0x22c68f45b38116 0x17c604589e88bbf))) (q (q (w 0x163a1bfc08b06fd 0x22c2bc458f8116 0x12ae04584aa8af3 0x2d4209fc08b027d) (w 0x22c35846298116 0x18be04586b88c5b 0xf42319c08b0e31 0x22c02743d18116)) (q (w 0x5de0458176809f 0x8aa31ac08b1929 0x22c066422b8116 0xcf6045833c819b) (w 0x2921f0c08b07c1 0x2f24426408b8116 0x153c34c82ee814b 0x207c4a48d0f0c7b)))) (q (q (q (w 0x1a5614d851c8cdf 0x2a22352c42502bd 0x6ec47946b18376 0x1aee1848b7e8d73) (w 0xc8235fcbc312b1 0x1bc0ce43218376 0x1b6619482508d87 0x112418f46df93da)) (q (w 0x1eac11887728e33 0x1ce615382f08e57 0xfaa205c40b09a1 0xfa45b485730452) (w 0x14be2978b548ecf 0xdac3c2ca2b027d 0x279a3d1c0d90926 0x121a3e4c3c9080e))) (q (q (w 0x148c2fd871f0a92 0x1f5e03d8ba28a93 0x218c1dd8a630b4d 0x1fae1f68a108b4f) (w 0x1fb619780410661 0xb962ed82e50b61 0x51a3f8c31d0c61 0x10f401941478512)) (q (w 0x11fe28b847e8067 0x5660ac81570a12 0x148425184a11379 0xeec2da84510126) (w 0x160c37986e90cc6 0xd7c02785ec8127 0x14260d585d4809f 0x160a3f9c10b02bd))))) (q (q (q (q (w 0x34e2401c3bb1756 0xa2c4a4480587a6 0xbd40d582ea901b 0xd240fa839104b6) (w 0x1a5c3548999066a 0xa1c4a44335854a 0xfc22b89d28d53 0x1f1c58589d10c36)) (q (w 0x175a30dc5830de6 0x1b5421b842f0806 0x46418e44038b06 0x57c038850a9023) (w 0x210408f88248a17 0x16c4047850a9033 0xf2c18e822a811f 0x130c215842f002e))) (q (q (w 0x38a115c2170232 0x2fc440940e3869e 0x10ec21e808e8987 0x160c3798663086e) (w 0x142e2d9854e811f 0x1ee2410ccbb0f3d 0xbc2418c77102de 0x1a641528aaf01e2)) (q (w 0x2d146728cce81e3 0x20c466c8839972a 0xf82423c16502de 0x1334342835303fa) (w 0x11c0a6854f0c1a 0xd5430643e18376 0xf860dd804707c2 0x18c20aac84702a9)))) (q (q (q (w 0x7f42e6831d0a7a 0x211e0c282a503ee 0x181c0fb81fd09f5 0x7f62a7863f0662) (w 0xe0a427c36716d9 0xbd414a48538fca 0x213c41683830fca 0x1eac0e78287019e)) (q (w 0x6ec02381650d76 0x2f8214ac1550ec6 0x2f44072484f972a 0x5540b2884e90af) (w 0xe3c6798c74909f 0xd9c429882c90b3 0x33c17a83190642 0xe5c0cf87630f56))) (q (q (w 0x5540dd804702ca 0x1784245419f909e 0x17864f7854e8643 0x5941cb484f956e) (w 0x18f655b863c90a7 0xa4c3ea89af1149 0x6ec31e485b851a 0x7dc318463d9292)) (q (w 0xa941f084d70afa 0x3c21f0c1bb008e 0x133c1f0854f0366 0x6ec02382ff114a) (w 0x1eac44c87d30ec6 0xb0c14a89491142 0x18f2078c155105a 0x20b407887e50226)))))) (q (q (q (q (q (w 0x1eac3ea80cf10b6 0x67c14c8293051a 0x1d8c0dd804702ca 0x3c635d829502aa) (w 0x3920aac34f0d89 0x2d8a0cfc14d198e 0x17d45408a7d172a 0x5ac3ea429581e2)) (q (w 0x1a241a7c6f715ca 0xa540788165133e 0x3c418d87b887c3 0x1a2614683968c7b) (w 0xdca31ec63d02ca 0xf8414a863d0ada 0xd3c53e80f086e7 0x1f343c3463d852a))) (q (q (w 0x5ac68487948d8b 0xa341b9829501e2 0x18f41b286c50c7a 0xd2414a81bb008e) (w 0xdce1c1837307c2 0x3c41b9831110a5 0x5ac2fa879487c3 0x2f44129463d852a)) (q (w 0xd5c2a786330d0a 0x22643c3882d0222 0x9940dd80470c7a 0xf841438949052a) (w 0xf862fa87b8852b 0xdcc1888aff052a 0x2272078c0f102ca 0xdec3f2429599de)))) (q (q (q (w 0x3c457843738c1a 0x2c144a440f18bea 0x10ec23b83a48c67 0x14cc47281ef14a6) (w 0x18141a884df17e2 0x148c357857f1266 0x142e137850a83df 0x18f63b5816f0f65)) (q (w 0x291c0fb82e3065d 0xdec1bf86270c62 0x1a141be82fb05ee 0xdbc53e8bae85c7) (w 0x21ba1b6cab306da 0x127c26c836f8e7e 0x42c1f7886e86ff 0x198c3d9837f029e))) (q (q (w 0x2d2c08085830196 0xa6404389491186 0xc44061838f050e 0x267c0b2805f175e) (w 0x324a02fcab306da 0x21e67981bb0272 0x1364043849f06dd 0xa6406188c302a6)) (q (w 0x594679838f175e 0x2acc1b6899f01e2 0x2e545d7408780be 0xdb44cf80870622) (w 0x1fc29840879566 0xbd418d83110d26 0xd426c81bb103a 0x105a01acc050216))))) (q (q (q (q (w 0x127c50282df10e6 0x33cc1ee8105175e 0x1ecc44880df006a 0x20d409380b5015e) (w 0x30412080ab180a 0xdb44cf805f010e 0x20740788ac702ca 0x1fe431e8ab30376)) (q (w 0x17e2f988c6806b 0x231a03fc4490cfd 0x1b341fa40878bea 0x18c43740ab8176) (w 0x25c0e640af8f1e 0xc141b8869f06aa 0x2d616684a8812f 0x1ca204bc0970592))) (q (q (w 0x30622685e30942 0x37c01a860910dd 0x6ec40e80871102 0x75c2f041018f66) (w 0x3bc2928101012e 0x20d415280c106ee 0x1ecc043888101be 0x1f7445581bb103a)) (q (w 0x37c41a82a50a3a 0x22043d981bb103a 0x8fc4a44101810e 0xf9c093c06f020b) (w 0x220445587dd027e 0x279a09cc7b3010e 0x53e22983c9002e 0xec06f8501158a)))) (q (q (q (w 0x244437489290a22 0x54e15287230d2e 0x24a40a98139118d 0xd445587dd0a22) (w 0x6ec40e8835054a 0x13b404388810f66 0x4e438e41538202 0x1ecc0dd881d006a)) (q (w 0x2140438881118e 0x4e608084ed106a 0x1264229842710dd 0x197c32d86e50df2) (w 0x53c24c41cd806a 0x160c3748911158a 0x4e40e6871d0236 0x21c44080df006a))) (q (q (w 0x20d445587dd0f66 0x40427681bb103a 0x12641e484528273 0x53e27684bd027e) (w 0x20740dc805f1175 0xd4c31b405f8376 0x17c1f3899906aa 0x1be417881d7029e)) (q (w 0x196c35386390dca 0x4e44dd865d0cbe 0x20d4152810102a6 0x37c01a88ab0fba) (w 0x6ec40e80871102 0x1b4c463405f8f66 0xb2409b410180be 0xbc40eb83050596))))))) (q (q (w 0x197432a80df1252 0x4e638e865f0c72 0xa7c05f8b85026d 0x192c3518139054e) (w 0x197432a80ef06ee 0xc6c0dd881d0e3a 0x33144614137918e 0x4dc09f4139887e)) (q (w 0x141c250831b0272 0x1e3c4d484f1118e 0x1c7432d86f90202 0x220406f80351156) (w 0x21c3d981bb103a 0x203 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(12,71031291772857637833588850),(14,1010262439420710375717817466898),(16,1035927981531652239),(17,72846525437937515333279914),(18,1058448728514551943),(19,14362787926),(20,486447589735653418),(22,869297543829495962),(23,131956093378672),(24,8855491060922825105507),(25,542281209981927381692559122446),(26,128649974784033),(27,74961887300266249642098785),(28,30226724424455897108176925),(35,12214255649),(36,8892317028064202793099),(37,355810211233259546),(38,35738087784480),(39,30226724451468698645143578),(41,940943845724080294948726726754),(42,129207784136843),(44,481935193277063238),(45,93698613726890970654892070),(46,109412029935226482185691215),(47,70729281728421909656060001),(48,7564011833272860614804),(49,508960089508675613),(50,53199082463666751589662856),(60,136351992635535),(62,8892384613396708196527),(63,116006262300722),(64,106115422871725),(66,287),(67,15705235562),(68,3991985854153201052113576856492454261295464482),(69,2312449737668424247267662166745110),(70,8486344547104082747565),(71,156546506101198065766588267816342144671770),(72,70730204191747825176412186),(73,19109741775214669460946880811434762246),(74,29319698144468330805903375),(75,517245814935963455138320525822348105105432),(77,9187564034976151478425),(82,1080969471202172961),(84,59379802447931),(85,262470491963684835303855570950),(87,8633778850167461257248),(89,264949393471234821048244518918),(90,1711418439962665013),(91,104576326629737570555781146),(93,1787947744971800582),(94,826978101976098343806891646990),(96,4243188033951512281110),(98,8043464980325101428760),(99,856725237389530740534217719834),(100,409860003831472142),(102,16617317561419300461217300369379508230),(104,1414234190802993194),(113,212942008510136900825406062598),(114,17044175241230),(115,102816081518622),(116,75262753529471965063405583),(117,1072109273214080734491128037431),(118,104580717454739866206322714),(120,1761313),(122,12987016787981905887309),(123,58830449360938),(124,767611684168065468537604784168),(125,8043618185727237685262),(126,481917599077490714),(127,63779258589244),(128,70729281579782230627852314),(129,136902151209129),(130,136902150922286),(132,6369154516018870414313640757256242),(137,1892466),(138,1080949678985707550),(145,222846737750257574251306500102),(147,9187347827550159233031),(149,869296444452053127),(153,8043622688235273388188),(156,579414275845445302659198885965),(158,12175256457150223441930),(159,15052993577442018517068),(160,8486322025807343861928),(161,1823976541990764550),(162,616566985978696676300192800902),(163,1085473624813707417),(165,869290945887281182),(166,34758794277445106609111062),(168,4169401060404111040544),(170,1472695771055865862),(172,846785747067592254316488155151),(174,1288047087694594070),(175,1288047087694594062),(176,1288047087694561294),(177,1288046537603203086),(180,17115838926879030924528188660329398278),(182,12886147105),(185,53332219764761),(187,279806791333785190817274806303),(197,71032730817071915745009831),(198,94018043199622),(199,98416089710726),(200,71032915280009052676046986),(202,14905419600110310195234),(203,92918531571846),(204,1080993112984207494),(205,99515601338502),(206,1841990940500246534),(207,56219293610941029929926678),(208,10994750418568285085706),(210,311),(211,869297544232173725),(212,194621209362531),(221,1581239),(222,10847144907794660253702),(227,1012721393541430119660534218762),(229,3948067152569081397327),(231,128655813894240),(232,12987016787981637378080),(233,9150620991290315456666),(241,869298094256513184),(243,8597218666330316988586),(244,16107888752),(245,65288783458239154064924822),(246,950359589014364275),(247,29319808788896281274875930),(248,1819518574713471015),(254,247606143921333798935885725702),(258,10994520702001000833034),(259,10994736874783114616842),(260,10994736881380184383498),(262,8671005642625155195053),(267,10551947481160811274251),(269,8892384591956231446688),(270,70730241085226080816947315),(271,35737886392352),(272,9150666050926625734753),(277,30512035821975053840924863109280808301809214152731),(278,74962293200719305894133932),(280,53331682918429),(282,4243233075995502854223),(283,6457139632101057110047),(284,421969577030705656456758333513648002187274),(285,508942495779250208),(286,145657469710611690690499720103245050535954),(287,136902151102617),(289,71031476294353117611524250),(295,11142342363015744405542),(299,8855491099954480889904),(300,1121502421831860254),(302,792729752825872427),(314,14462535611105562427432),(315,6369444173129812637842476311650351),(318,11806425149670160793647),(327,62129386946608),(328,48384350666774),(330,126456722931745),(331,747786514375157185341655736334),(340,1378133375638200343),(341,11289920813158069854226),(342,34456525915544701768908806),(343,1657386792460812368),(344,391843406298734606),(346,102816485367922),(348,842273747041992818),(349,102816350888050),(350,1824012830304206920),(351,819754100241612915),(352,8295785334684867015603541810364448),(361,1747451636638908488),(362,544750443698991235197847158899),(363,463919145969901590),(364,102816753819818),(365,1837523629186318408),(366,277331515939561726011110653986),(369,4828538746751685027472768763911684393686802450),(370,18136064266755552825303066),(374,981870486713802783),(385,74955503988154381854113816),(387,869290946961080477),(388,85772107784223),(389,12987624852550977331232),(390,16107626608),(391,1769969634775760968),(398,1751918947952836614),(399,47834259308566),(400,208923651833916),(406,589433529093262897542433812401564720250903),(409,1053962721878532243),(410,1059735010793124028277760385050),(414,264949393729525270725957795871),(423,810742502202245153),(428,7121258461298937946127),(432,122105197404643204591271965),(437,1012735900393213761052850970642),(440,247607352773352924822072737816),(441,34759015656392787813941270),(448,1441187618913452064),(449,1761394),(450,1441187618644951072),(451,940868888227695156322321924168),(452,837753100084658209),(453,869283245211475999),(454,282284485059524443425921581088),(460,6936818044912748806259),(461,132506990575792),(462,684599923609698330),(463,2332724718724998253256490438705158),(464,61484056442545548688442607980019204146),(465,9150639005134907514935),(466,4317051569790144544820),(467,74962293200719305290121384),(469,1085473624411078809),(470,1067473522573025395),(471,3813882065300745560858799776979029577131376671),(472,14228750536),(473,80273610948623),(474,4243233072146943696927),(481,12027664488512367419398),(482,3408064),(488,2292177234606589662122797491945506),(490,247723820377620494),(491,427413762655321143917864083924467887513646),(492,981890282352754721),(495,7121294495597609738408),(496,1761310),(498,14942272545964605792262),(499,15089702383366206349318),(501,17531121683048928624328710),(503,10551893420373029634070),(504,12175256455500821782538),(505,12175328513094859710474),(507,119309226369078),(509,8670987648018593210506),(510,1053962723422060682),(511,131953609867318),(513,436892599731879950),(516,1630361895557537869),(517,990912328974418034),(518,15200626076826045120544),(520,1499250),(521,120410617782426),(522,1085496717980836020),(524,55009039670789640770813983),(525,67133519155187911042231414372339908647),(526,1080993118353334442),(527,8855419042361449373723),(528,117657945448526),(533,1504246261309063238),(534,12322785372643846045710),(535,1504246261309063182),(536,255045873156951779398740230154),(537,1504245711217672206),(545,15089589791726120427526),(546,15235440754),(549,15235178610),(556,12470404365078758055954),(557,1585320401323098144),(558,8486321985116822626319),(560,1824012831176761416),(562,14161436786),(563,933984),(564,70730241085215083955568755),(565,411077715827796721407849408258558233034758),(566,3914940843157395123115444261830678),(572,1657386792527724592),(573,53175488792770430800164233905019666464),(574,10884029392041627942946),(575,34760196392147388622708762),(576,208914457788476),(578,1117021358166696035),(579,1657386792527921200),(580,12214747190),(581,208914994790460),(582,1585320401323032608),(584,16643530785),(586,12618608874393092939858),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(595,1585320401323098192),(597,30226429398166602210934808),(598,16644784221),(599,119311441690777),(600,247605539200129040543652315146),(601,1058448728514576526),(603,136903761952921),(604,1441187618846343200),(605,3813563557349565451057300626683036591835922438),(606,1837523630058872904),(608,1117019165787865203),(609,8043600124601229033504),(610,1558296054712647754),(611,132503030833198),(612,1558296054712582170),(613,409868250168680467),(614,517946396431958042),(615,2039922),(618,986403780672307293),(619,247605841542282424690913067039),(621,14942074387581001416719),(622,136895842115635),(624,17594266599438),(625,19647110820264355939139598),(626,106115422871709),(627,12765664862997775097882),(629,15052993577442286829597),(631,3579078225698459222047),(633,1080993118353318063),(635,14351814606019314769930),(636,15436898419),(637,247605841542286926641138581510),(638,111829881547431942942285874),(641,15503638582),(642,53332488683552),(644,752164366870962246),(645,279804674422274725315143262222),(646,8080637785668265795699),(647,34760565381070958293868591),(648,26296202859679909463449614),(649,355810211233259542),(650,960673812940915499691307376719),(654,30790016974870),(655,396364600662482975),(656,27506272499040244306853919),(657,413),(660,194620672491619),(661,194621209395299),(662,2312474501909855695448258338234402),(663,517972787999858726),(665,53332421574688),(666,98968060395688),(671,869293696008708231),(672,810744701695393960),(673,842273747646120104),(674,98967590625448),(676,34156139364758386114945066),(679,432),(680,71946777681972486200700469567958466566),(686,31738066224962816010682402),(687,1837530227665338408),(688,420),(689,1085496168560328873),(692,481918149437284378),(693,1117024664621465800),(694,106115557187614),(696,1058472918575865991),(700,2028436574538595664740951072702495),(702,14351832620417824284678),(703,416),(705,428),(706,8670987648569556943002),(711,1115125743146102711470055765401584230054576134),(713,810744151738220686),(714,424),(715,62129588371516),(716,13429734148749316948012),(717,986399382491603098),(718,75264524660114467851730974),(719,481935743771099215),(720,117659959230487),(721,12322888959833724805134),(722,108202698242195238399959087),(723,3813583975953095399874167421898407295639011343),(727,32438948806682),(728,17594266632214),(729,8782530966035846037480816169443342),(730,4243215057748501389391),(731,53332220182560),(732,19647073926779507122053142),(733,517976086736068650),(737,8855301948770064130080),(739,1053962721878720659),(740,6899902034917157068915),(741,1666451723256750181),(743,96768768434215),(745,103366643605651),(746,517972787932479526),(747,53332488618016),(748,7785513052),(749,32989308665882),(750,72544220132991775053922418),(751,15052993577442018426905),(755,1675403390463148084),(756,481918149437308975),(757,3357573164031870754841),(758,35738154827808),(759,1504313881341321286),(760,32156760381857084095158364855278560131699448070150),(764,990912327095312498),(765,26391433527334),(766,463901001410535438),(770,436899196801646618),(771,32989308600346),(772,3579060206902842753046),(774,517946946456313882),(777,1711427238203187229),(778,409860003831472150),(779,463901001343385614),(780,851280397144834163),(781,36223795624715985616012513331898343430),(782,1053962165746810910),(783,72544035498868367010684970),(784,508960090113040416),(785,103366957998188231465033759),(786,11806425149669892284448),(787,14351922699557398528015),(788,23575750736072334127480838),(789,70729060313450380912541810),(790,123323420558933362301591584),(791,67797767440828522424378891775988981789),(792,14315123789751604543522),(793,132502560792622),(794,247617327739620402358680616994),(795,15089887040847405711394),(796,3449143),(797,12986944727088460570656),(799,3547451),(800,7890052946971171092316472484290583),(801,66194370657973198062354454),(804,52779712512022),(806,65288783476248604570755222),(807,136342596214799),(809,3318043),(811,70730646814484620961644594),(812,3547421),(813,3383583),(817,3514655),(818,869290946692645017),(819,3318049),(820,247607352588871974385875222562),(821,1657386792527667271),(822,136905037275306),(823,72544035498902454085812246),(824,3187043),(825,16174973137),(826,6899902032168378056819),(828,3186987),(831,63779392602162),(832,1711431637256331309),(833,8080637785666051260531),(834,3547439),(836,106115221528736),(837,1117024655493529632),(840,3383607),(842,98410049232918),(844,3547447),(846,35738154893344),(849,3350841),(850,86441184830811531334901786),(851,3416379),(852,12953460782),(853,704590),(854,80273610948638),(856,869298643206905910),(857,9187347845152077373612),(858,3547457),(859,3219787),(860,1085473625149415478),(861,10470228001),(862,3318099),(863,8633913992795529773191),(864,1035926881885814886),(865,123614399202678192780468234),(868,31737512876698645807292456),(869,119852136398878),(872,2312410116030310727779912348074015),(873,1121502422637977753),(874,3514703),(875,869298094189404320),(876,91276150149420264703877134),(877,7870515857364460345852436593000480),(879,6491118808599484406086204083363854),(881,3383639),(882,3449175),(883,3800385095994014294027),(884,3514711),(885,869297544567668850),(886,8080516178031825715357),(887,16617195862012035674647215643683971087),(888,8634112159971199967296),(889,3514715),(890,827010140613364059372920627214),(894,34156102444237646553415709),(895,869297544567799922),(897,1441187618846343216),(900,3449191),(901,3481959),(902,1612415116274950179),(906,3416427),(907,3481963),(908,116004315774998),(910,10551929453568162258970),(912,708172733763010338040922243103),(913,11437373169657520209951),(914,3416435),(915,3449203),(917,85767275937822),(919,13577312604387119996975),(920,8892389095555858817184),(921,65894352893423178737778710),(922,131954281152545),(924,11437499269896189689875),(925,1085466478256726191),(926,132504104689821),(928,72844680538322124993282214),(929,292766964819165209),(930,1585381974309830688),(931,517973337956999210),(932,8634112117639532363818),(933,869298093652418713),(937,810742502202212376),(938,7083910055710064762911),(943,69521277926230652866912298),(947,60149737269758787654810196241998233606),(951,14020043469356679004211),(955,70730646787462470421659686),(956,8671005648673207345294),(959,12886179873),(960,7464206541237453734074509424951330),(961,508965588275159088),(962,8276050092462848744593839612354630),(965,391843406298734618),(969,7261682063565781206096727329161263),(972,1053958323832209555),(973,7969822195093433688214),(977,454633859523945113938808465196839636058135),(983,8043618185727237677083),(987,579425458704555253046377447483),(989,7261682063566002567025611843829807),(991,819735405792378934),(993,837768498281513018),(996,2028471242300673572443619741220870),(997,126454038577185),(1000,8043649714780571410522),(1002,98967590600800),(1003,132502896558215),(1005,1080966171056357408),(1007,62129588273200),(1009,136354072371293),(1011,132502963200081),(1013,13355924648407215857675),(1014,1414163272303001611),(1015,10551785325185745502233),(1016,247603725516224686323537100806),(1017,1288114707726852110),(1018,1053968764360220768),(1019,13577312603838975057999),(1021,277328793864097632646026559522),(1022,12618009843415447429145),(1023,4243233054552609906714),(1024,10551893411576601034759),(1025,463918595677175822),(1026,31738066301526758991953954),(1027,13577884630810639474718),(1030,16174686254),(1032,117571393418083533951418374),(1036,8043645209524696244251),(1040,837755299107913761),(1044,7896044216647773003834),(1048,136349643186209),(1052,1121502420826038302),(1059,503637012683250568798615480422418822086662),(1063,69519949675059811975553046),(1066,13577312603837364183087),(1067,432371404831408150),(1068,58337459990950886927212640),(1071,343),(1073,103367400792108542871592982),(1081,517963990832963606),(1083,916146359274931756155043266610),(1086,96722920871102612439957536),(1087,14630494238),(1127,12322934001327489499206),(1131,10551947470165694996502),(1134,837722313356206107),(1136,8486484160886587252763),(1139,86446239720617418101612566),(1140,15089887047995372142626),(1141,1085468127255675049),(1146,3547423),(1148,11142297321521979711530),(1149,54408192786748712834834463),(1150,1630365194696343594),(1151,14206428078128464511811598),(1155,11142315338119512449038),(1157,1062978719843836079),(1158,10551974489564368805902),(1160,3514721),(1161,12765628834750780792858),(1162,3481935),(1164,707150362641645626),(1167,986394433817034909),(1168,3481903),(1177,3416445),(1180,869297544769192109),(1181,1035883992542601231),(1182,1085473625686343855),(1183,8633913992243559088167),(1188,1425454),(1190,12618009843414642122777),(1191,1053905541636317214),(1192,8080525187430506422427),(1193,981870487116439579),(1197,1035930179346415643),(1199,123616834470152191827386402),(1202,136341656690717),(1203,132502963200105),(1205,8486484158686758821927),(1206,102816753819802),(1209,29922832695026112912244742),(1211,11142315338119445266446),(1212,835670),(1216,7651115062),(1217,114856808354507317928738876),(1218,1117021362932006955),(1219,13208332681418425950255),(1222,129207784038539),(1223,1058448728581857422),(1224,16710811702),(1225,2040035),(1226,990912328639144083),(1227,103915594293390),(1229,72544183090809514660061227),(1231,106115489931417),(1232,1085496717980688557),(1234,72846414644858892733243558),(1237,52174349017582079009859655311515041832),(1238,106115020226720),(1239,1121502422638174368),(1240,63779258589276),(1241,869297544030929050),(1245,10551929453568162258958),(1248,1441187618644819997),(1249,1085497268139204777),(1250,1630365194696540234),(1254,104576031436796394391986205),(1256,1558298803491651610),(1258,13577312604388663763017),(1260,13577312604388730871887),(1261,106115221495961),(1262,1058448728716075162),(1263,109412029908202684592807978),(1270,1441187618913386528),(1274,891425031278863905493223014470),(1275,986403780672577675),(1278,869297544366366874),(1280,100949475365906288218857546),(1281,1080993118353596618),(1283,792729753094414482),(1284,1080963972637270070),(1286,1085473625619144864),(1287,62129588469840),(1289,1121502421899804825),(1292,12765664862997775114269),(1295,277328794306833002863205351458),(1299,132506722107585),(1300,106114617491598),(1301,1504253408134668358),(1305,51132726779934),(1306,132504104665248),(1307,132504104665245),(1308,827043686533867342118183862342),(1309,1630361895557636173),(1310,1080993118353195178),(1311,1585320400987529296),(1315,64473683330876377718920003313610309666),(1317,100059182391311),(1318,1035924132904878113),(1319,569510453225519528251844984854),(1321,14020966698481915174944),(1322,1058452027854921882),(1324,131957099700320),(1327,454634856505789181738788928763192979030086),(1328,117269494144196338226946082),(1329,12618090908207934595091),(1331,122105197422654854925770786),(1332,102816485294234),(1333,819754099772031030),(1335,96768768680071),(1336,132502896590990),(1337,1058449279075868826),(1338,1085463729074946190),(1342,12953395353),(1343,869298094323531929),(1344,106115020071065),(1345,869295895300276381),(1346,12885540897),(1347,819708464468508697),(1352,869296444452053046),(1357,8043600154838469697559),(1363,11031603344631304355874),(1365,119859250315291),(1367,11437499272096421175334),(1368,8855495625550381531290),(1369,128655746220065),(1371,1035927976296177703),(1373,1414162722278776874),(1378,12617969311018801094687),(1379,14362001441),(1380,981868288160776225),(1383,1080992568059887658),(1385,11437373171306787553299),(1386,12322934001327489499150),(1387,508942495980576800),(1388,105557411618831),(1391,119859653066785),(1394,98967590600734),(1398,986399381686542483),(1399,1035945574924869696),(1400,16644571169),(1401,842269349196808334),(1403,684590028005040151),(1404,131948911910927),(1406,8634112154473641828406),(1408,106115221545120),(1409,6789163015433339715732),(1414,131957099700254),(1415,1612345298024603689),(1418,96768768532615),(1419,1085496717980590253),(1420,12987016787981905813536),(1422,1053944579802652841),(1423,132503232192542),(1424,12618036865563303231567),(1427,114905474924573),(1428,126449676247070),(1430,13355929156955920621615),(1431,119853277749278),(1433,136349643120727),(1434,136353804386393),(1436,1053959970750283865),(1440,1499166),(1441,869298643206905886),(1443,1121528814071316649),(1444,115459191160925),(1447,1711429987989159996),(1449,120406858768467),(1450,13208386729564038815782),(1451,1121528811319795872),(1452,96768767614991),(1454,100949475365906288218857486),(1455,1035927976699158551),(1457,136351522848936),(1461,1085495065357590671),(1463,132504104698040),(1464,124806650757288),(1467,247606446115881703097323814922),(1468,1080969470195408960),(1469,8855274878243026100282),(1473,990912328102273181),(1476,11437499272096421175318),(1477,1058466323049701515),(1478,1892382),(1483,63778922963036),(1484,8634112156672665083962),(1485,108816532138533191453835302),(1486,91277847448039477437923375),(1489,132502896558222),(1490,120410617364555),(1491,1040437628540108969),(1492,8080516174183870578843),(1494,8375664084311025746090),(1495,1053941280395296874),(1498,98967590600782),(1499,1035927975088218151),(1501,119853948862539),(1502,14905446625006609326090),(1504,8633913996085943459883),(1509,11437373169657520111647),(1511,869298093987987513),(1512,6442835983),(1517,12483747926),(1519,3506368),(1523,16711598166),(1524,1630431714076123171),(1525,106115489980576),(1528,53332421509152),(1536,747805852612901954708832616486),(1547,9187564022331163779168),(1548,869295894964731965),(1551,35738087718944),(1553,35738087735338),(1555,62129588420650),(1563,106115489980573),(1566,106114684551225),(1567,106114684526649),(1568,6288294709540321106910483858055195),(1572,1080983763846643793),(1573,14362820694),(1574,11585037196439035723823),(1577,131947905556510),(1578,123323641973908741550309414),(1579,59485224696296469153607600217912557602),(1583,12987624782728029503520),(1585,75264229273503114548084790),(1588,108202661326189092844003375),(1592,986394433816969373),(1593,10551893420373096783894),(1595,508942496047685664),(1598,136902151053472),(1603,8043744286519219970071),(1612,10552654602935479763035),(1616,13208332681419566997542),(1620,131957099700302),(1623,105565598990369),(1624,111829881506892948957519927),(1625,1085496168627544240),(1626,1053962166686457949),(1630,108203104088588605979025455),(1631,1121528811319722137),(1633,106115422855328),(1634,132504104665241),(1635,102258474082319),(1638,8670956114573656211590),(1640,1022419930287661190),(1643,7121285482350571135129),(1646,1117012566837813275),(1647,842259452384034894),(1648,85768417288270),(1649,1080949679992873053),(1650,136902151053469),(1651,106115221553309),(1652,7895909108658951888924),(1659,1085473625552126121),(1660,106114617417789),(1663,8855139770255010308175),(1665,1058470170803527819),(1667,1000289707586574404256400736290),(1669,842269349062525062),(1670,66800826230520022209495176),(1671,8855473083357954695207),(1673,195611453197918226425913270294),(1687,10551803340134145040398),(1691,11142090152090762821673),(1692,31738066224965565326655522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd041b189db175d 0xbc209bc29b1272 0x196c34889bb002a 0xd8405a414f81be) (w 0x1c8c17881d7060a 0x18e415e80b581be 0x26ec246865f0272 0x53c39b81270df2)) (q (w 0x1b4c3c78443026e 0x1f7425084a3118e 0x20741bb80351156 0x22043d980ef0376) (w 0x404085808700be 0x5c0ce41378d46 0x2b1424c803b08aa 0x1be447a86e31376))) (q (q (w 0x53e06f845b0e02 0x4dc0a9c31b118d 0x207401a87dd029e 0x21c44087b30376) (w 0xd428241378202 0x4ec2078480829f 0xa7c1a080bf0692 0x191c34d80b50536)) (q (w 0x26ec093831d0286 0x23d432c86991266 0x4e424687010df6 0x4340a784a1027e) (w 0x231c369878f021e 0x22ac3ee813702a6 0x6ec40e8377006a 0x17c44087b301de)))) (q (q (q (w 0x2d6080810b010e 0x1e3c0be836705a9 0x42c05a84d909e2 0x133c0dd805f0202) (w 0x42c321405f918e 0x2fe03883e6816b 0x1a64033893f05e1 0x2ce2080c54f09c2)) (q (w 0x21ba043c05f010e 0x34c2f988bb05ae 0x1dac0dd881d1102 0x231c2fa808700be) (w 0x5400b85d480bf 0x10402180f6810f 0x49e15282f081a7 0xdaa09bc1db1a6d))) (q (q (w 0x252206bc0d70926 0x82c4a440818102 0x4ee57989488273 0x6d463484dd05e1) (w 0x25604a84e0829f 0x25220a9c8311149 0x12cc4a441cd8e42 0x1ee41da88748417)) (q (w 0x12ea120c897118e 0xf2400b803b080e 0x16c427085050dd2 0x1ccc44485830522) (w 0xaf643987cf1116 0x16dc43487c70f91 0xec00b80950a0a 0x1ba424b85b109c2))))) (q (q (q (q (w 0xb5614882cb8b06 0x1ba443382cb0931 0x2272165c58305ae 0xb2e165886d012a) (w 0x1d0a00bc0170c51 0x16d43d442df8c6a 0xd863d387b10f4a 0xa421b5c2d710cd)) (q (w 0x227a148c2cb1652 0x9ec106405f80be 0x10c401420d8376 0x2c841cf806b02be) (w 0x1b9448a8a2b0876 0x14142db80dd11ea 0xb5c2a785610b2a 0x50c33b427b8776))) (q (q (w 0x237444441bd837a 0xdbe1bc83d686db 0x49a18ac3150c99 0x28ac1d7412781be) (w 0xdfe58c843d0776 0x10f425084a314bd 0x1f6c50083bb1632 0x20dc4198827105e)) (q (w 0xf2613d880e875f 0x37c40b80df0f7a 0x23613f808c87af 0x9fe06b87851631) (w 0x14ba148c3d70521 0x7d40d5874712ce 0xf760a18a6687af 0x1a9c29186af08f5)))) (q (q (q (w 0x60c12a43f58afe 0x1c740634407830a 0x19941438540818f 0x8ce1198540881f) (w 0x227c20bc3510719 0x109e3e988991142 0x1e8443f83510b2d 0x231c21e81ca889b)) (q (w 0x21d444b88cb1182 0xa2e145839a88a7 0x1dec40e86fd103d 0xf421cdc80f1012) (w 0x37c244445b8a5a 0x124e045887488f7 0x12663f484979182 0x3e2250c2cd0915))) (q (q (w 0x35c09f40f988fa 0x11f606f849881af 0x12a6295819d0e0d 0x94a259c25f1291) (w 0x132225dc2551336 0x312a264c5d7084a 0x141e06f85018706 0x149615584db0d1d)) (q (w 0x312a295c4f70c61 0x14ec24345318bfe 0x13b424645b58a72 0x177c316448d886e) (w 0x123418086370bc3 0x18a615083030603 0x81c31ec1430cf9 0x10ec1dc842c840f)))))) (q (q (q (q (q (w 0x1c140a1846100e2 0x11241f185d10a52 0x15bc26c84d109a6 0x22dc2b783f48773) (w 0x1904523442d9046 0x1a7461182e70d0a 0xd4421685130a9e 0x1fa443a8823054a)) (q (w 0x44c300883b116e 0x10b6246813e85cf 0x16c403886f907ce 0x25627080950a46) (w 0x9cc03580710b1d 0x13462bc84e104e2 0x21422c7c0750a15 0x5c445242e785ce))) (q (q (w 0xb9e42882e70c8f 0x232a325c0df0129 0x4fc316464d98be 0xbdc0fd87fa8cab) (w 0x12e42f48c2303b6 0x208c152857906a2 0x16a445b87e91076 0x148c35788c710ea)) (q (w 0x232a32cc60105ce 0x196430088230746 0x44c428864705ce 0x196606d81608747) (w 0x1f8205ac0b50b61 0x16c232ec183049e 0x67205fc4e1017e 0x2fe05f80db01aa)))) (q (q (q (w 0x232a32fc32b05e1 0x22dc3f488750b1e 0x101c2be8a608ccb 0x312a33bc15f0dbe) (w 0x1d7c3a4440b8816 0x97612e89488cfb 0x15f4349c06b02bd 0x1a741a5863109ee)) (q (w 0xdbc138827301b6 0x180c411857909a2 0x21d4332837f1896 0x20ec46087e9116e) (w 0x198c29186f91196 0x18fc2c186e90daa 0x47c0f7436f8a9e 0x229441d889710ea))) (q (q (w 0x6ac6508c4a8ccb 0x2f6a34bc2f30c06 0x1fa445b80cb012a 0x17944d5469f90ea) (w 0x1c2434b829b0b9a 0x153c31f85610e4e 0x171416e848a8d2f 0x7d447542dd9356)) (q (w 0xb0c1508b631846 0x2c5c34f869705ba 0x16a42b784f9048a 0x22dc2a7863f0e6e) (w 0x21d424688c10fd2 0x76c17a83510df2 0x307c29186af0972 0x294c5a9867e85bb))))) (q (q (q (q (w 0xc0418185e50542 0x252402582670216 0x12e460f81db05ba 0x1abc45b87e910ea) (w 0xb8429187370df2 0x144c3208a6085bb 0xa941fa82f71846 0x1fa441184b9183e)) (q (w 0x21d429186af116e 0x15bc332883b05ba 0x18c216ec8a50746 0x137c1b745c58afa) (w 0xe8c41d88cb02a2 0xb7645282dd0ade 0x22dc34086290b99 0x16442ba436f8fd2))) (q (q (w 0x1794181462983f6 0x1fa445b836f0602 0xa84218823c8607 0x15a42f4811b022e) (w 0x1fa445b8949130a 0xc0c43a423d918e 0x76c2b0872705c2 0xa8660f83510d3a)) (q (w 0xa8441182f70ff5 0x76c314823d048a 0x1a7448887370e2a 0x148c29383c5183e) (w 0x1fa446088c70b06 0x20ec1a885a9116e 0x12f211ec3a305ba 0x2d3c160858b13aa)))) (q (q (q (w 0x1fa446088c71196 0x148c39b871f116e 0xd4460f84b903b6 0x20ec11e85230d5e) (w 0x8f645282dd0746 0x8be0fd822f0ae9 0x972150c2250ff5 0x8f4428425d84ca)) (q (w 0x10f41158b18847b 0x200c0ad808a8457 0xb7611e84108583 0x2292145c28b1291) (w 0x1a72019c8cb0066 0x47c16e882305ca 0xb9641d8351112e 0x1b6a03dc07b1291))) (q (q (w 0xc7409184d906be 0x10c04e80dd09a6 0x12fc160808b07c6 0x42c29187370d5e) (w 0x100402180aa8583 0x2ae06e85a30866 0xc0e29e853b0915 0x230441180df0925)) (q (w 0xe0c62584bf0fd2 0x8f417283a305ba 0x160c37984c8847b 0xb7626f883d0192) (w 0x8f6578823d10a1 0x1ac053819d0039 0x198c0b188010936 0x17cc11e401d8dd2))))))) (q (q (q (q (q (q (w 0x1a1420385b2814f 0x1f84457808e82c7 0xb96624841f10e2 0x209a139c2730709) (w 0xabc51c435f96f6 0x1adc18783cb07a6 0x9ce17d8272855f 0x8f2187c0710cb1)) (q (w 0x85c18e436f8bee 0x198c28a83bf0996 0x16dc02c85d707d2 0x209c1af88350b06) (w 0x16641787c11066 0xc3c2fa80931895 0x20cc41588271012 0x160c331882f0f82))) (q (q (w 0x1d417b86768127 0x204c1fa830f0972 0x148c357888b10ca 0x153c34285830cc6) (w 0xe8e2fa8c4a870b 0x4c30281ef0c35 0xe1430a80c9023e 0x29c11e856f0126)) (q (w 0x7be11e84cf06de 0xe8a049c0930479 0x1bcc331811f018e 0xe16049823d0b06) (w 0x17d462584550471 0x1fac11788770ba2 0x22442bc82a50a4e 0x1f3c44588651026)))) (q (q (q (w 0x18e40498385111e 0xf1438a85610e4e 0x7bc1b780a7047a 0x12e2049c23d099e) (w 0x1abc03584f7065a 0x148c2a786150192 0x219c444836d102a 0x24c41687d31132)) (q (w 0x280c269409386de 0x3741f386548193 0x1f844578095091a 0x8be09f827a83df) (w 0x160c36a80bd09c1 0x22c13f8620817b 0x20cc41b835f0776 0x1b5429186f9105e))) (q (q (w 0x1584384870d0b06 0xe7c21b862e84f7 0xc7c03585a7033a 0x1c7418784a314c6) (w 0xa441dd80df1376 0x1f0441988271012 0x198c29186f9105e 0xfd213fc5830dd2)) (q (w 0xc0c04a431f9156 0x148c39b80df06a2 0xf9c349819c865b 0x25409f8a6301ba) (w 0x205c14883bb091a 0x1be4386832d1036 0x160c37486630a46 0x972196c5610e12))))) (q (q (q (q (w 0x308c03381ab176e 0xa944dd8127183e 0x312c13f832d101e 0x158433186390bea) (w 0xdbc11e80a70b06 0x62461387dc84bb 0x123406b427f830a 0x1ef41ff8a09012a)) (q (w 0x1be440788171012 0x2562c186d50a46 0x35e23a82df0955 0xb7e11e825d099d) (w 0x6f2196c0951895 0x1f420dec1d70306 0x235c4738c3719ca 0x2a6c299876286df))) (q (q (w 0x25221c2c49f096a 0x37c29843bf839e 0x1dd40a387508803 0x6ac51444338fc2) (w 0x18e4033894905e2 0xa942b084e10a26 0x100643a84011076 0x44a21bcce10a09)) (q (w 0xe43a644018802 0xbc201cc7650ea2 0xa945c48117037a 0x10062f98400837b) (w 0x17cc20081bb1045 0x122e3588c368803 0x1e1a249ca911989 0x2c02264cb33028e)))) (q (q (q (w 0x2a04207451582ca 0x211a183c165060e 0x1c9c12889070a52 0x103e2a786850ac2) (w 0x99412380d1071d 0x14a416685cc81a3 0x1c1c0688907081e 0x49c0d981ad07ce)) (q (w 0x1a1431f82f507aa 0x55c08b86390e4e 0x67c2b0854f0a3a 0x37c0b28547054a) (w 0x3c456381bb008e 0x17cc41d419f8802 0xa1c084419f833e 0x18fc17a81270356))) (q (q (w 0x15842a7851d0c72 0x11c06f8165054a 0x91e0788ac70376 0x1f0a207c4011076) (w 0xc641898b89046e 0x18e428a82f50636 0x37c1bb840f0ac2 0x3c456381bb008e)) (q (w 0x67e0cf89490802 0x7dc0a187070835 0x1fb4197811707ce 0x1c9c152860d189a) (w 0x60c2a7863f0ac2 0x55c36c44018366 0x5940688401029a 0xbd42a7863f0d0a)))))) (q (q (q (q (q (w 0x49c15280df0a3a 0x3c456385610c72 0x227a068c1bb008e 0x6ac0844035806a) (w 0x18e428e82f105ea 0x4262a7863f0ac2 0x44a0a6c2f51831 0x2f04613419f833e)) (q (w 0x100657e881d103e 0x60c0da88a70679 0x103e15287ff1882 0x158431c81ff0802) (w 0x49a200c54f0d0a 0x11c068841b836a 0x3460dd80f1158e 0x17c0cf81bb0801))) (q (q (w 0xcb61c1832c8803 0x6ec4a488150802 0x15d645381768a63 0xbc4193830309f5) (w 0x2e740da826d04d2 0xc9e08d827f0aea 0x1a842bcc4a50609 0x136c32181371576)) (q (w 0xc9c3f088a10cde 0x17c0ff81bb06ee 0x158431c85230e6e 0x37c2a7863f0d0a) (w 0x1bc38e81170216 0x25242c186631376 0x9b413484fa864f 0x312c19385308b47)))) (q (q (q (w 0x67c4a484010706 0x15d62ba88bc864f 0x18160ff861707aa 0x6d41328bcf05dd) (w 0xd242ba861b973a 0x55c07e8569030e 0x1a142b086390c0a 0x6ec02381650a9e)) (q (w 0xc9c2bac04701be 0x67c0dd83831896 0xc9e4a4840100be 0x107c3e7888b02ed) (w 0x1c742804605823e 0x160c33186050a03 0x2524200805f0a62 0x15d45634327864e))) (q (q (w 0x6ec4a4832701e2 0x1352193c05f033e 0xf8c2e88b4f0892 0x16ec4e2832b0652) (w 0xcb4085881b15fa 0x207c19381cf00be 0x158439385230e6e 0x6ec0cf857f0e2a)) (q (w 0x1d5c50988228803 0x1234066828702fe 0x80c40783ff0736 0xc9c0e7805f0b76) (w 0x207c3de88171036 0x67c29186f90376 0x57c196839b8026 0xc9c0e784010b62))))) (q (q (q (q (w 0xcb60dd85830cc6 0x284167855b0fe1 0xcc42e885cd0742 0x18fc2b087270e12) (w 0x2602167c0cb0a9e 0xc9c0e784ef0736 0xcb4409861501f6 0x8fc46040fb8376)) (q (w 0x1162196c19f0ed2 0xcc62e885cd08e6 0xf9c370832d0a4e 0x1c9c06f80db019e) (w 0xa9408b811f0ac2 0x7ec3a3432d84fe 0x149c2e681f10b1a 0xbc400a8143037a))) (q (q (w 0x9fc19684e11712 0x15843938639048a 0x6f615281170236 0x18a42e682390745) (w 0x22f43f088cb0a4e 0x1c9c31c82a5037a 0x67c2bf87150ac2 0x23020dec1170236)) (q (w 0xe6e0cf832d899e 0x13642eb843f070d 0x15dc29b83e309a6 0x1c542918737184e) (w 0x3fa1c3c58b0afe 0xcac19481fb0472 0x46c2b08639070e 0x37c32184a3022e)))) (q (q (q (w 0x73c02f827f0216 0x7ec0f7887083f7 0x6f41c18c4b0736 0x1be419381cf00be) (w 0x15da0dec0fb0a46 0x175c58c8329027a 0x1be436784bd1306 0x15fc38a85230e6e)) (q (w 0x337209ec58b1116 0x4f41f380db06de 0x107c3e7858b13aa 0x47c08d81bd11c2) (w 0x1c7c19381cf00be 0x3ec2c186630a46 0x149c4bc413d833e 0x80c00086dd0662))) (q (q (w 0xe0c15284cd030a 0x312c2b08727097e 0xe142568504837b 0x173429e82cf093e) (w 0x133429382270406 0x1584393860d054a 0x7ee2d880cf01b6 0x191425e8b1900ed)) (q (w 0xe0a03bc0bb033a 0x17c0dd827f03f6 0xb941c141fb839e 0x25e40fd889317e2) (w 0x312c06a80db037a 0x17c09e871d0b62 0x160c3318327039e 0x8dc3a940fb81f6)))))))) (q (q (q (q (q (q (q (w 0xddc18d83190626 0xc1c3ca413d8a2a 0x5bc0b5813d02a6 0x3ee19380fb039e) (w 0xa9443683b91631 0x229c08b811b0216 0x148c37c88bd0fb2 0x158439385830daa)) (q (w 0x23840dd881b0736 0x3ec0cf889d033e 0x7d467c832e82a7 0x1e542a7863f054a) (w 0x1da0dec1110bea 0x60c00a88690946 0x26ec0938a010522 0x46c12281bd1896))) (q (q (w 0x148c37c8153022e 0x18e42c186d50cc6 0x83451e81bb0ac2 0x13e408580c907c6) (w 0x312a0dec0fb033e 0x6f443881ef03d2 0x225a0dec5230df2 0x7a608f81bd0bea)) (q (w 0x49c251801500ed 0x312c64382bd1376 0x107c3e7888b03d2 0x46c08f8245037a) (w 0x198c29186f9022e 0x6ec2b086390b06 0x233c1e58076837b 0x203c1ff8ad500e2)))) (q (q (q (w 0x207c3d780c907c6 0x1b540de88170f7a 0x13e429185830df2 0x3ec122819f0376) (w 0x32608b811b0216 0x133c1c1847d1895 0x7a608f819f037b 0x32426788230192)) (q (w 0x6c455740c98376 0xe3c2be863105ea 0x5fc187834906aa 0x219c55d832f050e) (w 0x1f4c44c8a3d03ea 0x205415281110f0e 0x198c10684f90376 0x18fc2b086390b06))) (q (q (w 0x22c43341b18a9e 0x6c41c18c4b01be 0x6ec06488150fa6 0x54c08f80fb033e) (w 0xf411382068117 0x183426680d5030a 0x17d441140c98026 0x2540dd8c4b02a7)) (q (w 0x160c331815f0192 0x15bc122808b0b62 0x312a04ac1bb01f6 0x2542d8838308f6) (w 0xe0a04ac08b0376 0x198c625815f0192 0x20542c185b101be 0x9142b781bb012a))))) (q (q (q (q (w 0x16c2045c08b01f6 0x2edc17840958a0e 0x1fc01941b18a26 0x76c4b982cd10ea) (w 0x185c2fe8aaf03ee 0x1b841988529036a 0x101c1f385f50e0e 0x15bc08d811702b6)) (q (w 0x12fc2a786850e4e 0x6c406f8c4b01b6 0x158431c82a501f6 0x6ec0cf808b1292) (w 0x2ed407488748067 0x267c17a838f051a 0x1d741a48aaf0302 0x12c0af860d176e))) (q (q (w 0x6ec0d880cf0066 0x18e42c186631292 0xa940cf808b0ac2 0x99420e838e8067) (w 0x7d417a81810bfa 0x3104557815b1536 0x47c470896b05e2 0x158431c89490376)) (q (w 0x67c27c854f0d0a 0xfcc4e8407f854a 0x17d44658897081a 0x61412480bb0d9a) (w 0x35406d80691896 0x16c40af871d099a 0x15bc019807f0096 0x198c291894901f6)))) (q (q (q (w 0xce04585830de6 0x21c419585a311f1 0x1bc0d8886d10d2 0x46c28384e10a26) (w 0x153c34285610c72 0x160c331850103df 0x6260c484a883f7 0x25240dd803303f5)) (q (w 0x2162019c19f0116 0x161413284af0f36 0x56c3c381f50bfa 0x42c088807f1882) (w 0xe2c2a7868501f6 0x2abc17a84f9113a 0x213c06787630196 0x2adc0938c4b054a))) (q (q (w 0x158431c81bb1292 0x12c433407f833e 0x2524019807f03f7 0x6ec0f7407f8116) (w 0xcc03f81fb033e 0x2c62019c08b1292 0x1ebc4078a4b0dea 0x203a03fc9490216)) (q (w 0x1b5403f81ef8096 0x252429185830df2 0x252203fc1bb103e 0x20520fdc1bb03de) (w 0x6ec019808b00fe 0x1fe14381088067 0x22e4a481a501a1 0x2d7443a4203848e)))))) (q (q (q (q (q (w 0x160c36a80f1158e 0x133c0ab88c11196 0xeec00e8108840f 0x5943f48875050e) (w 0x11c0788ac701be 0x7646085830376 0x80c26784bf040e 0x185a103c19f0066)) (q (w 0xe6c11bc1b50cbe 0x11c56380df02ae 0x158431c89490406 0x6ec01980f1040e) (w 0x1a845878304848f 0x2b4c14e84db0312 0x1f1c5db82f105de 0x18e40dd837710da))) (q (q (w 0x198c1f785610e12 0x394034806f0b06 0x2524123824981be 0x15bc0b78203040e) (w 0x3c4563819f01f6 0x81e0dd8033008e 0xa94068807f1291 0x37c0ab823680ff)) (q (w 0x119a068c0f1158e 0x80e01982070406 0x2b1c06f816500fd 0x3c42b08639008e) (w 0x225a03fc1bb0066 0x8dc5648949047e 0x37c0ab811f11c2 0x18e41018047158e)))) (q (q (q (w 0x6ec01980f10ac2 0x20040b44207833e 0x2b1c3f488b710ea 0x23042c1866301e2) (w 0x3c456380df003a 0xbba00ec1bb008e 0x7d40d58607029a 0x158431c825f04c2)) (q (w 0x76267801c829b 0x81c00e82491291 0x67c07d856f00fe 0x6ec02380f1158e) (w 0x53200ec03302de 0x6ec0238165050e 0x2c3c27d414d80ce 0xbbc2fd818903ee))) (q (q (w 0x1bc03485a30546 0x5344a4884f156e 0x1fc07286390e12 0x2274450836d0ac2) (w 0x15bc101801d1132 0x2b1c06f819f01f6 0x6ec019804701e2 0x256c0a38768803b)) (q (w 0xf9c37083310a4e 0x37c06d80cf0866 0x444152819f0b52 0xbc2019c117023e) (w 0x1c9c01981010b9e 0xa9414485610c72 0x1fe0dd84888067 0x19c53881f50b5d))))) (q (q (q (q (w 0xcc19a866302be 0x122a019c289054a 0x1d1a07dca37163a 0xf5c538414d92ce) (w 0x1dec69780671746 0x206c2c1866301f6 0xa240cf81bb0066 0x1afc0a287948067)) (q (w 0xbd449e8a37132e 0x2e8c53881ab05de 0x1584270863900ce 0x25408885070512) (w 0x17c00e803300fe 0x18e40ff840e8067 0x67c2a786850ac2 0x2d434d857880ff))) (q (q (w 0xbbc2be81db1896 0x1f1c5ce8383053a 0x21b455581b1176e 0x158431c81bb06ee) (w 0x198c639854f0d0a 0x141c270806f0b06 0x1fc280819f00fe 0x2d64a485830cc6)) (q (w 0x25240dd8a4b12ed 0x8bc06680e281f7 0x1b3c1f885130c5a 0x47c08d811707ce) (w 0x148c37c87bd102e 0x7fc40d8747080a 0x6dc0f7819f0376 0x153c07b868501f6)))) (q (q (q (w 0x206c4a481ff15fa 0x3360dd819f016a 0x64c1aa82ab0bd1 0x6bc343868f04f2) (w 0xa5c4bb857d0286 0x206c1bb815b01ba 0x312c08b811b0f7a 0x67c2a786850706)) (q (w 0x31cc40740dd8376 0x6ec2c1866301ba 0x33405a89490b52 0xb1c292815e81bb) (w 0x15a42d88663013e 0x33406e858301fa 0xcc4a480b50f7a 0xce00e81bb00be))) (q (q (w 0x18e42708b5905e1 0x60401c40b58ac2 0x50201ccc3717d6 0x3ac0fa82f519ee) (w 0x6ec01c8349065e 0xa9431f8289033e 0xa2415280b5019e 0x6f401cc54f003a)) (q (w 0x57a066c11f033e 0x11b419a86630192 0x33401c80948193 0x3360dd81528073) (w 0x206c06683c91895 0x2a1c3de8817033e 0x4443bd81470eae 0x740dd84890376))))))) (q (q (q (q (q (q (w 0xe406640dd8072 0x6ec24985a0819b 0x83400e80cd0b62 0x3740cf80390066) (w 0x11bc23885048073 0x654166867f08b2 0x17f455781f703b6 0x14dc29481b50c2e)) (q (w 0x50c38386e10662 0x36c0ad840707ce 0x45c08d811f054a 0x1a142b087270c72) (w 0x6c44a440cd8a9e 0x37406f80cc81bb 0x25242b785610c72 0xbd45b740cd854a))) (q (q (w 0xd240af824d155e 0x133430686630c72 0x6ec06685830ac2 0x7401980391292) (w 0x133c24c4033833e 0x7a206ecc4b033e 0xcc28385b10066 0x38e24789908067)) (q (w 0x38c62581c7045d 0x203c52584031046 0x198c3de88170236 0x7bc4a4881b0b06) (w 0x11ec06e40e39292 0x38c08f83831896 0x6ec0cf80390066 0xe401981fa81bb)))) (q (q (q (w 0x1fc4a4403381ba 0x6ec40a805f039e 0x1d8c06780b48073 0x6ec40a8289028e) (w 0x18c42c484a080ff 0x7dc55781db0b02 0x18e42fe81f50652 0x2f4427b84d70e6e)) (q (w 0x213c55b85230ac2 0x46c3c3807f1292 0x22743e988990222 0x2054152819f09f2) (w 0x7401980390376 0x91414480c880ff 0xe42b781bb102a 0xe603f801d0066))) (q (q (w 0x5f414c899f10b1 0xd5c557878705ea 0x176c1ce86390692 0xe44a48ab70ac2) (w 0x205400e82a500fe 0xe60cf80330376 0x1fe2708bd11291 0xe0c59a836b1895)) (q (w 0x67c44e8147099e 0x3260dd88150a0e 0x4443c3850700fe 0xcc0dd8815003a) (w 0x25440a407f8072 0xe403f80330376 0x59414481088067 0x11c0788ac701be))))) (q (q (q (q (w 0x11c152808b0376 0xe600e80330376 0x26b458e82330281 0x6ec1448515072a) (w 0x18a203fc165033e 0x1a1c38382790352 0x6b40d9857d07ce 0x3441ea825112ee)) (q (w 0x2b1c06f837702ae 0x158431c81ff008e 0x15fc38a854f0d0a 0x21b2045c1bb01e2) (w 0x15a41f783490c36 0x198c31c86850116 0x25242c185610a9e 0x742d4805f00fe))) (q (q (w 0x2b1c06f819f02ca 0xcc0dd804701e2 0xb5c3ae408b8072 0x15045268317166a) (w 0x145409e820d135a 0x2b1c06f81650512 0x2560dd804701e2 0x158431c80d10659)) (q (w 0x2544a481bb008e 0xe4045819f02de 0x7f206ec033003a 0xbd4587838f0692) (w 0xa6456982ef0312 0x6ec4368869176e 0x1a42b087090c72 0x594072807500de)))) (q (q (q (w 0x11c0788ac701be 0x252406e80e38376 0xe4045856f012a 0xcc00e819f02de) (w 0x186c1a486068073 0x18e434281ff01a2 0x73c2b0854f1292 0x2b1c06f816500be)) (q (w 0x22740dd804701e2 0x32460b84c08117 0x342064c19f0376 0x1e1c0648949034a) (w 0x11c0b2801d0222 0xe444e81bb01e2 0xdaa064c19f0066 0x83435981670992))) (q (q (w 0x37c1448515012a 0x6ec02380f1158e 0xa940714095913a 0x32404a8949109e) (w 0x37c01c808b0ade 0xcc0788ac7008e 0x7600e819f0376 0xabc112855b04e9)) (q (w 0x20bc12b85bb0fee 0x1b54291871f106a 0xd7c41388370b06 0x1f6c58c84751476) (w 0x20b41bb882700b2 0x15fc38a85230df2 0x20cc41a8b99106e 0xce122819f003a)))))) (q (q (q (q (q (w 0x1364415827b0815 0x209c3108b190456 0x148c37c87c1105e 0x20dc2c186d50cc6) (w 0x133c41d40398216 0xcc01c4059803a 0xe600e819f105a 0x1c7462580330705)) (q (w 0x160c33188090072 0xf0a019c01d0376 0x37c06d80d502aa 0xa9c14f80b28073) (w 0x1384178806f0117 0xe8a04ac5610c72 0x20ec2dd809501be 0x20d441787930ab6))) (q (q (w 0x20240da85610e12 0x3260cf88330376 0x3240dd85071011 0x7441b80331292) (w 0x37616282ac81a3 0xbc4177806f00d2 0x32406885b109c2 0x20cc0198949036a)) (q (w 0x6ec2b086391012 0xce00e8837033e 0x2524064c23f1075 0x16ec1e080b281a3) (w 0x1ddc2ad82a7053e 0x20bc0da879305e2 0x18e441a88091066 0x16406885610e12)))) (q (q (q (w 0x3c4563838901be 0x6ec40488370066 0xce0cf801d105a 0x9e2068c0dd05dd) (w 0x7e432081dd0d0e 0x209c66386170bfa 0x20cc3e083770f26 0x16a42b08709106a)) (q (w 0x20240cf80590066 0x269206ec1bb003a 0x1140ce40e3964e 0x175c3a3857309d6) (w 0x17042de84350b12 0x1ddc5aa83cd0aae 0x51c3be80e30356 0x1d6406e89490512))) (q (q (w 0x20bc06d80cf01aa 0x20b440488330f82 0x1c542b08709106a 0x2e6401981bb0afe) (w 0x11600e819f00b2 0x6ac0fa814d16a9 0x2524144826104be 0x1142708067198e)) (q (w 0x1c2441a883300b2 0xcc0cf801d0ac2 0x37661e82ee808b 0x37c4a48299036a) (w 0x5940788ac700fe 0x158431c8033008a 0x6ec404819f1066 0x3441784033803a))))) (q (q (q (q (w 0x11601d81b500de 0x10411281431779 0x36c0ad86170bfa 0x331c0af407f81aa) (w 0x15bc41987c100fe 0x67c2c186630066 0x34600e81bb1012 0x202406780c90eb1)) (q (w 0x3444a4801d0376 0x57c0218ad48193 0x17d441d406b80d6 0x8ac1d780d19896) (w 0x3242d888270fb6 0x15bc41687c1105e 0x148c37c88370066 0x742c186d50cc6))) (q (q (w 0x331c0824033833e 0xe244138b5d1076 0x1b5401980f1158e 0x67c41988370b06) (w 0x342019c01d105a 0x740dd880901be 0x312c4148ac48193 0x20ec5cd85f509ba)) (q (w 0x604388875905fe 0xe5c413830f0286 0xa9c0d582ef05ea 0x1f0414480b504c2) (w 0x16441688091066 0x1ba433180330b52 0x158438486390b06 0x16c4270803b00ce)))) (q (q (q (w 0x67c0dd801d0192 0x164663894880b3 0x16600e80c909c2 0x6d42b0863901b9) (w 0xc1c06f89490532 0x3c456388210712 0x20cc019805902ca 0x20b40dd8809033e)) (q (w 0x1140b0401d803a 0xce47a869902ba 0x312a022c93d1291 0x52c2fa874f094a) (w 0x2d0a02cc01d0f72 0xe4c1cb874f03d6 0x2abc06582f501e6 0x1644a481b505e2))) (q (q (w 0x153c34c879f054a 0x1884395849f003a 0x1e943d887b518a6 0x1d3a02cc01d0f56) (w 0x312c594894d197e 0x160c37487b90bea 0x16405ac01d0f56 0x32662986ca80b3)) (q (w 0x743dc40d18f56 0x164071c5f301bb 0x3ae256864c80b3 0x2d742518087073d) (w 0x28ec2e885f51896 0x188458c894f0fd6 0x1e943d887b5054a 0x1b543d687970f3e))))))))) (q (q (q (q (q (q (q (q (w 0x158439385831222 0x1ee2079c57f0e2a 0x1e7402c801d099e 0x184a02cc01d0376) (w 0x3f62c580fb89e2 0x314c02c817f0e55 0x3ea084c01d0f56 0x5fc3b9872b0fce)) (q (w 0x1e7c29187370532 0x16600e80590212 0x17442248ba501ed 0x1eaa07dc5610e4e) (w 0x252202cc01d00b2 0x8544a44109837e 0x47e0e289488223 0x25220a2c1c91291))) (q (q (w 0x96c4a441478382 0x53613089488297 0x25220a9c2851291 0x98c4a441558512) (w 0x586109894882b7 0x25220b3c2811291 0xa0c4a4417d8386 0x64e12287988313)) (q (w 0x25220cfc5c91291 0x281c4a441a58a7e 0x6f61fd8948835f 0x25220dfca711291) (w 0xf7c4a441c1962a 0x7165d689488387 0x25220e3cba91291 0x1244a441c991d6)))) (q (q (q (w 0x73e5f589488093 0x25220f4c2450c55 0x91410e41e783ce 0x7de2c9894883d7) (w 0x25220fdca731291 0x1acc4a441fd93ba 0x81e27289488407 0x2522106c7311291)) (q (w 0x5044a442139216 0x8612280208283 0x171a03ec07d1291 0x25444a44215848a) (w 0x8ae4c78948843b 0x2522117c7411291 0x39c4a4423394ea 0x8de39d894881cf))) (q (q (w 0x252211fca6f1291 0x13cc4a440198032 0x9263bc8948848f 0x2522121c2431291) (w 0x8c4a44025804a 0x9362b889488047 0x25220e9c1d31291 0x342c4a4407980f2)) (q (w 0x236046894884af 0x25220c8c1911291 0x9644a4421b8436 0x62e0c5894884b3) (w 0x2522080c1011291 0x1f5c4a4425b974e 0x33612280cc84bf 0x252209ec13d1291))))) (q (q (q (q (w 0x3c456342458a2a 0x67425e809684c3 0x2abc569855b0ab2 0x9140da85a500e6) (w 0x28fc01f874f0636 0x314c5ae8a01129a 0x1e5c1bb87a51652 0x1cdc37c87b10f5a)) (q (w 0x1b942a786990a46 0x160c36a85610e12 0x133c3da82610f56 0x37402c801d0f3e) (w 0x16602c8165016a 0x1b941dd894d0ee1 0x2d6130856110ea 0x6ec3ce80e300b1))) (q (q (w 0x8f43dc401d803a 0x9940a64059803a 0x38e56982e281bb 0x2b4c0c280e108d5) (w 0xc940da88f905e2 0x14f429b85cc848b 0x2b4c070831c84c7 0xa540da805a84eb)) (q (w 0x18f202dc261003a 0x6141138209013e 0xbac177803d0026 0x6d42fe88f9155e) (w 0x2aba13cc26f04fa 0x60c2e240e381c6 0x26ec093871d002a 0x20b412e879e802b)))) (q (q (q (w 0x12a13dc01d104a 0x743d0883d019a 0x2b5c3da40cd85c2 0x3843f6831c84fb) (w 0xa0652382f115a6 0xa0e424841b0f41 0x5a2049c09301a1 0x1e845ae80df00e2)) (q (w 0x9844228843109a 0x912038c5830daa 0x87c47c82c905f6 0x153c34c86850bda) (w 0x20f432587a082d3 0x9c1fa87c51086 0x158439382630bea 0x9ec152856f05c2))) (q (q (w 0x25a122c059003a 0x30428b84a303ae 0x37c28f81270e46 0x3bc13088430f42) (w 0x1a64291873702da 0x158439382630a9e 0x55c5194097854a 0xf8c05488030856)) (q (w 0x7d42c085870b12 0x25c1a88c230c1a 0x158436a87090e1a 0x2a141dd82a50b06) (w 0x9141308295195e 0xb7204bc4f9003a 0x210c3d088411032 0x432840a9803a)))))) (q (q (q (q (q (w 0x1fb406c80e10242 0x153c31f851d0bb6 0x16404b84ce8183 0x740668842812f) (w 0xbc2066c27b012e 0x12e43738a4704ea 0x1e5c3d887a5036a 0x1a6434285230d5e)) (q (w 0x37c0d841578a9e 0x1a642fa802702ae 0x33417080590a9e 0x1c9c13d82a504c6) (w 0x2092066c0970ac2 0x153c34c801d0506 0x74657415784c2 0xb8c0da8ad2848b))) (q (q (w 0x16c14a8a850f2e 0x153c31f8699003a 0x1c9c152826304c2 0x55c0b882450ac2) (w 0x38a02dc0cd012e 0x1f4c44c8867156e 0x9840ab805b105a 0x18fc34c82e1019a)) (q (w 0x16426780970a9e 0x7540c180f880b7 0x87c557834d0696 0x98c2a786990d3a) (w 0x25e15285610e4e 0x1ee2066c5ff004d 0x38e00e805b05ce 0x1a6431f82770e05)))) (q (q (q (w 0x121a07cc3510d6a 0x32bc13d415784de 0x17cc07141d5803a 0xf2c51c405b80b6) (w 0x2fa071c6cf05b6 0x1b542a788f500d6 0x37c08042758b06 0x3cc3d9410180b6)) (q (w 0x3ce02c805b0f56 0x24341805702b5 0x404033810b0356 0x37c270871d024e) (w 0x9c0ea82a501e6 0x1a6447a82e10bea 0x2a2004c0590a9e 0x7400481d50126))) (q (q (w 0xdc408d83728013 0x1c8c0c181d70472 0x153c34c80df024e 0x1c9c152826304c2) (w 0xdf406040578ac2 0x1ed43cb835107a2 0x18a42f280570f42 0x1734658857f0e2a)) (q (w 0x149c2e8845504c6 0x98415285610e4e 0x1dfc0b6813501de 0x245598295048a) (w 0x2012004c05b003a 0xd6c5bb409384e2 0xc601888bc8153 0x11540ec81b90fe1))))) (q (q (q (q (w 0x17442f285d50a96 0x1edc57786290fd6 0x212441e884b0de2 0x1c5438482e10f8a) (w 0x1c9c15282630afe 0x16ac59640f38ac2 0x212c37887bb173a 0x4061708849109a)) (q (w 0x6d45ce8379155d 0x209208dc2a50bd2 0x153c342801d0202 0x15fc38a85610e12) (w 0x209a080c00900b6 0x261c4e284bb0852 0x2e6441a8837036a 0x1c242a786851066))) (q (q (w 0x16c2bf87150ac2 0x230a093c1010012 0x404004805b15ae 0x7fc61141ab824e) (w 0x9820ebc2a50373 0x3e41a881b50502 0x75c3ee88bb0356 0x40409382a504c6)) (q (w 0x1a6431f87270012 0x16c2a785610d0a 0x2fc1e984bc8013 0x27640e88b1900d6) (w 0x1c7c37c8843107a 0x1b542a788f50a46 0x162c42687c50b06 0x74426884b0f42)))) (q (q (q (w 0x1c9c0ea82a504c6 0x14aa05fc05b0ac2 0xd4426882710fda 0x1f4c450886707a2) (w 0x153c31f801d05be 0x158439382a504c6 0x201c04981d08203 0x1e5c3da87a5183e)) (q (w 0x242a381010f56 0x16c291871f0df2 0x16c18f82fb05ee 0x75405f8547012e) (w 0x29c3d040938012 0x12fc2264097803a 0xf441be87230182 0x1a6413080ff0bca))) (q (q (w 0x158439382630a9e 0x6141a8877f026a 0x25c39a82a51846 0x2402d801d006a) (w 0x1e82049c093048a 0x2114426884b02ee 0x24c00e88250f8a 0x110469c409780b6)) (q (w 0x21540ab82f706ba 0x20dc2c5862518ee 0x1abc2a387c1106a 0x2404b85230e3e) (w 0x7404985c300b6 0x1f8419e88c28013 0xa9413e826315ae 0x24c2b087270012))))))) (q (q (q (q (q (q (w 0x1972004c09700b6 0xd743c040a7830a 0x199c0bc40bf8b16 0x91400440ff929a) (w 0x240dc80348203 0xa94049805b012e 0x11dc2f340098202 0x283a049c9b10a0a)) (q (w 0x18d422085b707a6 0xd6c474872d0126 0x20bc3e0882d071a 0x1abc139801d104a) (w 0x7441280090a46 0x91402d8835106e 0x25e00e82de8127 0x9d427483d305b5))) (q (q (w 0x188458c87f7091a 0x21143e28093107a 0x1be4421884b109a 0x7402d85230e3e) (w 0x19a2080c01d0f42 0x165c2ad835306aa 0x146c28b8a0f0fbe 0x49c577851e824f)) (q (w 0x213442287c50126 0x3c413088431096 0x74424805b0202 0x1572093c01d0f42) (w 0x128c2cb835306aa 0x1b220abc2610a2e 0x55c28f84a709da 0x1e0c3fb8a3f03ba)))) (q (q (q (w 0x1f14049883d16f2 0x984421884b109a 0x404291871f0df2 0x49c2a3801d00b6) (w 0x3fa093c01d0f42 0x9a44b981950782 0x1524569803f04da 0x1a6413081b50c2e)) (q (w 0x3fe2c186e90a9e 0x26c407a84730749 0x1ff44a6866b08c2 0x1c143338179094a) (w 0x2aec2bb80ff0352 0x18fc374871501fa 0x309c37c871f0e6e 0x153c2c1857f02ee))) (q (q (w 0x7fc08082610a46 0x212c421858b024e 0x743e28845109a 0x3d602d80930012) (w 0x16b42db80e31951 0x105c27484df09da 0x9fc0a8852d12be 0xc0c2c186d5183e)) (q (w 0x38e1a885230e6e 0xbdc07180970f69 0xd4402d80090d3a 0x2421380f50126) (w 0x25e07a805b0126 0xdf4296829d0181 0x165c28c84df0fbe 0x5d40b8827f0b16))))) (q (q (q (q (w 0x148c39b83510606 0x29601a80a504c2 0xbdc14e87230f55 0x22644508a5908b6) (w 0x153c34c80a50fa6 0x240498261006a 0x25c00e80f500b6 0x7e413388f88013)) (q (w 0xc741bc87ec8127 0x9c0708ad302d2 0xbc43ee8a470bea 0x1a1417081b50236) (w 0x98c2a7863f0d32 0x25e2b08727054a 0x162430887450b7d 0x2d1c0a081f50e8e))) (q (q (w 0x1abc1c0821f04ca 0x2f9a052c5230df2 0x38615282e10e46 0x1af42d8811708b1) (w 0x540ca80cf0bd6 0x17440708b0f06e2 0x1e842f185e50c52 0x212c32b88490de2)) (q (w 0x153c34c88f50f8a 0x98c2bf87150e12 0x562b08727054a 0x307c61181850541) (w 0x5402682f705f6 0x1c9c15282630b52 0x2400e827b0ac2 0x22200ac05900b6)))) (q (q (q (w 0x1abc1c0821f06b6 0x1362b087090a46 0xbdc044c2fb18ad 0x20cc0da8093009a) (w 0x20bc41a88251732 0x242d4801d0f82 0x1584384854f0d0a 0x183c596400980b6)) (q (w 0x212c32b86f10bd2 0x386152857f0e2a 0x75c45d809701f1 0x16400a800901c2) (w 0x2602d801d0a9e 0x194c0904015848a 0x3042ea860d03e2 0x1fac1dd835100ae))) (q (q (w 0x3cc2f284550e1a 0x18a42e685d1150a 0x149c27e813501de 0x7414a877f02da) (w 0x2401a826101e2 0x1c542b087270e12 0x54152805b0afe 0x56267823c8013)) (q (w 0x2602c8009099d 0x2600485f300b1 0x205202bc2c9017d 0x74405879d04ba) (w 0x16e02c85f70012 0x2400e80150f39 0x11a00ac05b0822 0x16400480150bee)))))) (q (q (q (q (q (w 0x5624685e08013 0x2200ec43710cd 0x1fcc35640598646 0x91a02dc0090cea) (w 0x177204bc00909f2 0x51c00c81fd07f2 0x2dc40b3814b038e 0x91c08880810dfe)) (q (w 0x2fe04b88510012 0x4b4132877f0bd9 0xcfc1a38349043a 0x30600483770222) (w 0x2fc060844b048d 0x133a05fc009012e 0x230204bc0bf012e 0x5ac07340bf8b76))) (q (q (w 0x38605f88ca8183 0x38e44e8a590e8d 0x3860fa80e1118d 0x22077cc710011) (w 0x1e5418580c18182 0x148c37c83bf01de 0x1e52079c09701c2 0x21d4452812d00c6)) (q (w 0x2407081d315e2 0x38604b80f31196 0x22079c16f0279 0x18c3c640f5840e) (w 0x7d407cc5bb10da 0x414486876c81fb 0x1e4407b8231084a 0x3f440f88710062)))) (q (q (q (w 0x153c47a81f501ea 0x25c1df80f300be 0x3d602c80e104b2 0xd1c0cf81ed07f9) (w 0x1da07ec00914d2 0x1dec3c4807781aa 0x21a403b40ff8026 0x4c07f8063101e)) (q (w 0x1104118878c80c7 0xf42c5806313aa 0x1c7c37c80f9030a 0x4143b640638a46) (w 0x16c4031881f019e 0x3bc07e810b02be 0x17c1df80f301ea 0x25c2a788f504b2))) (q (q (w 0x1ec2031c05901c2 0x227a03bc7b50b76 0xacc00440e381c6 0x3fe15a800881eb) (w 0x22080c3630011 0x844004411786d2 0x48610c80088237 0x22088c1110011)) (q (w 0x4bc00441278262 0x4b60968008825f 0x22098c33b0011 0xd9c00441298252) (w 0x4960928008827b 0x220a0c33f0011 0xd1400441518686 0x5a61a0800882af))))) (q (q (q (q (w 0x8220bac3470011 0x164102417780b2 0x4e609c800882f3 0x220b0c1610011) (w 0xaec004419586ca 0x6ae15b80088353 0x220dcc3370011 0xce400441d1841e)) (q (w 0x75e02c891883ab 0x220ecca0d0011 0x295400441938326 0x7fe4ca800883e3) (w 0x22102cab10011 0x67c004420793ee 0x82602c83ea833f 0x22107c9b30011))) (q (q (w 0x16415441bd837a 0x4ee09d80088423 0x2210cc96d0011 0x150c004421f85b2) (w 0x8f65c580088473 0x12c2122c6d30011 0x70c004425d80b2 0x9a657680088387)) (q (w 0x22136c0591801 0x71400442758ada 0x71e0e38008838b 0x48a13bc5f90011) (w 0x330c004412380b2 0x9f6286800884f7 0x2213fccdf0011 0x335c004428199a2)))) (q (q (q (w 0x7a60f480088507 0x22142cb830011 0xae400442879a06 0x4ce09980088513) (w 0x22148c3990011 0x7f400441fb83f6 0xa5e199800883fb 0x2214ec6ed0011)) (q (w 0x27f4004402d805a 0x83610680088543 0x22109c2130011 0x854004407d80fa) (w 0xa8e2e98008842b 0x22040c0810011 0x8ac004421d843a 0x8be11780088457))) (q (q (w 0x22152c6750011 0x39c00442a99342 0xaae39e800881cf 0x22156c6eb0011) (w 0x91c00440198032 0x9261248008848f 0x22157c91f0011 0x9400442438486)) (q (w 0x9361268008804b 0x22029c0530011 0x74c00442b3935e 0xad6534800883a7) (w 0x2203cc0790011 0x1640d0425784ae 0x23604680088343 0x220c8c1910011)))))))) (q (q (q (q (q (q (w 0x86c00441a7834e 0x96602c82588437 0x220c5c18b0011 0x1642a8420b8416) (w 0xae602c86d0856f 0x1d9a004c1cd0011 0x1642d341cd80b2 0xb0602c82c08577)) (q (w 0xca03fc05900fd 0x164054403380b2 0xa141db85ee80b3 0x8c4246878f01ae) (w 0x188458c843d09b2 0x22ec455827306fe 0x230c3ee87b310de 0x12fc425881d113e))) (q (q (w 0x245429186f90d5e 0x25c2c186e90b2a 0x136414240a980c6 0x1d242bb8b1907c6) (w 0x148c37c80f90b16 0x1a9206bc5950e2e 0x136415385d70246 0x4d4096828501f6)) (q (w 0x153c47a830f097e 0x3e607b83ed07c6 0x270452982fb0ff5 0x3e43c88ce310fa) (w 0x22f401887470b22 0x1f84457884d10e2 0x1cdc35780d7103e 0x2a407180770a46)))) (q (q (q (w 0x1de0fa8063012e 0x1cd401a85bb0529 0x18c04b81f500ee 0x11e42f68b7880ef) (w 0x1c7c2c68225044e 0x2bf42e840a98a46 0x27e06a809f0142 0x2a601e80a90411)) (q (w 0x23d440a871d17cd 0x2a406b40e38a9e 0x4c09680e3015e 0x27c2a788f502be) (w 0x1c9c07e810b0b62 0x13c3c840138ac2 0x1f84457884d1142 0x35e08a87aa8153))) (q (q (w 0x42c09680a90026 0x384031807701fa 0x149c0294013812e 0xd43bf8295025a) (w 0x1c5c03180130e6a 0x25c29185950e6e 0x1c5c47e88c68027 0x62411f40538b2a)) (q (w 0xadc0c1849680c7 0x1ee42a784bf01be 0x136413b818d0022 0x1de29186f90c9a) (w 0x1f4c43382c10e39 0x1eac44e88991086 0x208c47a8077077e 0x5841c180270a9e))))) (q (q (q (q (w 0x4c26780970026 0x76310801c8153 0x35a070c0130705 0x74c085812d0e3a) (w 0x9c2a7882311ea 0x57408285a081af 0x38e2a788f504b2 0x2a407084cf01ad)) (q (w 0xa0c3ca40a98026 0x151424a81671666 0x4e41fe82ad0892 0x7540e740d782c2) (w 0x217c130816501ae 0x2a404b83bf0182 0x37c38c40d78026 0x4b407383bb07fa))) (q (q (w 0x35c3bf8295150a 0x25c023826102c2 0x3043ca40d78152 0x2bc41df80ef01c3) (w 0x2a6054809701ae 0x35e12c80f3077d 0x4e00984cf0151 0x140b0860308d1)) (q (w 0x2fc05740a98442 0x7d418680a9025a 0x4c04b88a50822 0x2a603d815a812f) (w 0x25c4528221023e 0x2bc400985f70026 0x4c2fb80130376 0x230431188748027)))) (q (q (q (w 0x25e01388230f72 0xe9a057c0630a89 0x18c08880bf901a 0x1ba404b8463031a) (w 0x2341fe84490b06 0x3e608881610026 0x2fa027c04f0f41 0x634009808d00c6)) (q (w 0x3e40888161025e 0x2fe24288c080c7 0x5040ba880d0439 0xdd40a48d0c81f3) (w 0x83412140fb944e 0x3ec339808309ea 0x340ff814b03ca 0xa9415a80b9046e))) (q (q (w 0x71a041c20b03f6 0x3e404180fb901a 0x13e410980238046 0x4160318013011a) (w 0x27b4405871d0f41 0xa1a08ac6b511ea 0x64666823d088a 0x14d40a581af028e)) (q (w 0x3e407f81a9046e 0x18c009808d020a 0x4c07d80fc81f3 0x153a07cc0f900c6) (w 0x9c1328155022a 0xe0c1a4821d0216 0x81a07dc14102ea 0x51c0cb805108ca)))))) (w 0x8dc29a814b0966 0x3e407d80ff0352 0x146009808d00c6 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,86446866464004036719018015),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,131956832165934),(10,123323420558933361697226777),(11,23576673127328011427897354),(12,8670663344861400154158),(14,702623670787047456),(16,1035927981061693487),(17,40047800885997995896367887556008632366),(18,129202750808110),(19,14362787926),(20,486447589735653418),(22,106114281873562),(23,131956093378672),(24,8855491124144945102947),(25,1072090532207275337998464704534),(26,15704342561),(27,74961887300266249642098785),(28,193140409412957761349448032266),(34,1085473625686343726),(35,12214255649),(36,8892317018168329592878),(37,355810211233259546),(38,152463616219509778683433253341292476514336),(39,475399201809897881571814514714),(40,9150621008882970247200),(41,1117021358032240682),(42,129207784136843),(43,7464206540935222315204597556576290),(44,30225543841840180532412426),(45,5801219808203412024130663837073422),(46,109412029935226482185691215),(47,15705055338),(48,7564011833272860614804),(50,53199082463666751589662856),(53,827030388608137522873677111307),(56,4868253704984684006090576585048097),(59,337599989490940981495616522205826816335904),(60,16644169774),(61,9597673518),(62,1085496168627437614),(63,262474420197709230964178378775),(64,12953428014),(65,328071252490222161479583707369408606134318),(66,287),(67,517972787932028935),(68,3991985854153201052113577040986919344934273058),(69,2332742053813524032056022133964806),(70,1085493966248714286),(71,156546506101198065766588267816342144671770),(72,70730204191747825176412186),(73,91277847448042775972798509),(74,156547669236452464418905822690118446866454),(75,12618689965583121170514),(77,9187564034976151478425),(79,916146359717950851494646571027),(82,22747306789301114039193924812469421107117891633184),(83,1360219033223684131),(84,93469629538350),(85,30510028758989411291672900727860142936095195283470),(87,810742502403399726),(89,264949393471234821048244518918),(90,9150269664334656757793),(91,104576326629737570555781146),(93,1787947744971800582),(94,34155733464320174276730894),(95,1117021365884313699),(96,53329401225245),(98,8043464980325101428760),(99,57494912166266087438690674832132268058),(100,1080983763846168606),(102,15503638614),(104,131956025327646),(105,58830448975883),(107,1121524963028090913),(110,91268994965550),(112,1116978476004786209),(113,75263528346769000541454362),(114,17044175241230),(115,3087278110),(116,75262753529471965063405583),(117,12987624852555138080800),(118,104580717454739866206322714),(119,120409476645021),(120,1761313),(121,9187347796764840435743),(122,12148170899),(123,58830449360938),(127,12148170866),(128,12953559221),(129,136902151209129),(132,100616656707630),(136,15771983918),(137,1892466),(139,12685058205),(141,15772000427),(143,100616522227758),(144,15771984011),(145,27202085446041802861789190),(146,10537361555),(147,14698111115),(148,10537361547),(149,869296444452053127),(150,14698127515),(151,14698111123),(152,12013887643),(153,981883686357368988),(155,1360118426701742121),(156,11611234350),(157,95118091730990),(158,12953559197),(159,15052993577442018517068),(160,12617924778),(161,1823976541990764550),(162,127004801294382),(166,96768164479022),(167,59489240974877389944358554225391034390),(168,12617859226),(169,132503030800430),(170,132504104607790),(171,103366039781530),(172,846785747067592254316488155151),(173,93469629595694),(175,1288047087694594062),(176,11476754478),(177,1072086299564922611997035716622),(179,106114751733806),(180,12617924762),(182,12886147105),(185,53332219764761),(186,11946770586),(187,1342130966025822218),(188,1342097980676988938),(190,127004935774254),(197,8670987648568080523310),(199,98416089710726),(200,8671010166013978296366),(201,128657021624367),(202,12953559213),(204,1080993112984207494),(205,99515601338502),(206,1841990940500246534),(207,819739803905843246),(208,1342132619454013450),(210,869293696008380462),(211,106114684551325),(212,12013690994),(213,12282388627),(215,792727003308638254),(216,6288116484558243265869659035131926),(220,12685041835),(221,1581239),(222,1058470171876868142),(223,132502560817198),(224,96767157788718),(225,869298643743866926),(226,1022418831782789166),(227,986385086827159598),(228,1085468126920122414),(229,3948067152569081397327),(230,7342497225312352008637223834566662),(232,11611234443),(233,1117019162834845742),(234,12684976283),(235,86322065752154),(236,132504104575136),(241,869298094256513184),(243,8597218666330316947502),(244,8633769856713981050927),(245,70730241085224981237751855),(246,950359589014364275),(247,6714858063050825785370),(248,129205569691802),(251,810742502202130478),(254,129204562903086),(255,120960977617043),(257,9187347845152077348910),(258,1080993118353178778),(261,129202952192046),(262,1085496715765874734),(263,106114483306650),(264,168229104672791),(266,128657558495279),(267,10551947481160811274251),(268,12416622746),(269,1085496166010060846),(271,12416622762),(272,9150666050926625734753),(277,129204428587054),(278,74962293200719305894133932),(279,8892154900677513232430),(280,53331682918429),(281,1085462629361762350),(282,4243233075995502854223),(284,100617327837352),(285,508942495779250208),(288,1117021365079007319),(290,136902150955161),(291,131957167767598),(292,1058472369222434862),(294,129208119517230),(295,11142342363015744405542),(299,94018043166766),(301,1040437628204556334),(302,30225064158939170161885194),(303,132502292324398),(304,704545),(305,203417369485362),(308,120410080772243),(310,91284894117780385517895718),(313,11806425149669825126432),(314,12953559070),(316,435612943369210359391100203294945976967215),(317,12953428128),(318,986405979695439987),(319,86322065752142),(320,124805107114118),(324,100616723710066),(325,132506990575662),(327,62129386946608),(328,846776797584769139),(330,126456722931745),(331,128657558528147),(334,986388935117963421),(336,106114818744474),(337,12617703571),(338,819748601005752435),(340,132506923581613),(341,16174817437),(342,106115020046450),(343,120409476710557),(344,391843406298734606),(345,136902151151776),(346,12148097178),(348,282276625491972282262648782879),(349,465525387689586840804066620640471646650383),(350,539806538902922684068173963286),(351,819754100241612915),(357,8485898638504505892886),(361,1747451636638908488),(362,3579064714897765163030),(363,463919145969901590),(365,1837523629186318408),(374,981870486713802783),(384,479134189942218013732409561801003679088665),(388,85772107784223),(390,16107626608),(391,10551893424771143294983),(394,75263602079690012673384598),(398,1751918947952836614),(400,208923651833916),(408,916177787546131378791088799762),(423,810742502202245153),(428,7121258461298937946127),(432,8486484176280622923806),(448,1441187618913452064),(449,1761394),(454,282284485059524443425921581088),(467,74962293200719305290121384),(469,1085473624411078809),(470,1067473522573025395),(472,14228750536),(473,80273610948623),(474,4243233072146943696927),(479,128655813247022),(481,12027664488512367419398),(482,3408064),(492,981890282352754721),(494,2028401908288117789427740214116358),(496,1761310),(498,14942272545964605792262),(503,10551893420373029634070),(507,119309226369078),(510,1053962723422060682),(515,166029410197518),(516,1630361895557537869),(518,15200626076826045120544),(520,1499250),(521,120410617782426),(522,1085496717980836020),(524,55009039670789640770813983),(528,117657945448526),(534,1010265461218782104524931325984),(535,1504246261309063182),(536,255045873156951779398740230154),(545,15089589791726120427526),(553,74962256307231160688975959),(558,8486321985116822626319),(563,933984),(564,70730241085215083955568755),(565,411077715827796721407849408258558233034758),(575,34760196392147388622708762),(576,208914457788476),(582,1585320400450592800),(584,16643530785),(589,1540278906820018198),(597,30226429398166602210934808),(598,16644784221),(601,96768432914478),(603,136903761952921),(608,1117019165787865203),(609,8043600124601229033504),(610,1558296054712647754),(611,132503030833198),(613,409868250168680467),(615,2039922),(621,14942074387581001416719),(624,17594266599438),(625,19647110820264355939139598),(627,12765664862997775097882),(635,14351814606019314769930),(636,15436898419),(641,15503638582),(642,53332488683552),(644,752164366870962246),(645,279804674422274725315143262222),(647,34760565381070958293868591),(648,26296202859679909463449614),(649,355810211233259542),(654,30790016974870),(655,396364600662482975),(656,27506272499040244306853919),(657,413),(660,194620672491619),(661,2028377149487147582856308617043978),(663,517972787999858726),(665,53332421574688),(666,98968060395688),(674,98967590625448),(679,432),(687,1837530227665338408),(688,420),(689,1085496168560328873),(693,1117024664621465800),(705,428),(711,279804674938864631319263182879),(714,424),(716,13429734148749316948012),(717,986399382491603098),(718,75264524660114467851730974),(719,481935743771099215),(720,117659959230487),(728,17594266632214),(729,8782530966035846037480816169443342),(730,202317723639856),(731,53332220182560),(732,19647073926779507122053142),(733,517976086736068650),(741,1666451723256750181),(746,517972787932479526),(747,53332488618016),(748,7785513052),(751,15052993577442018426905),(758,35738154827808),(760,32156760381857084095158364855278560131699448070150),(765,26391433527334),(766,463901001410535438),(772,3579060206902842753046),(779,463901001343385614),(780,851280397144834163),(782,1053962165746810910),(783,72544035498868367010684970),(784,508960090113040416),(786,11806425149669892284448),(787,14351922699557398528015),(790,123323420558933362301591584),(792,14315123789751604543522),(793,132502560792622),(794,247617327739620402358680616994),(795,15089887040847405711394),(796,3449143),(797,12986944727088460570656),(803,136343804190751),(804,52779712512022),(807,136342596214799),(813,3383583),(814,11142914320168420458531),(817,3514655),(822,136905037275306),(824,3187043),(828,3186987),(830,70730646931577661048053802),(833,8080637785666051260531),(834,3547439),(836,106115221528736),(837,1117024655493529632),(840,3383607),(842,98410049232918),(846,35738154893344),(852,12953460782),(853,704590),(858,3547457),(860,1085473625149415478),(861,10470228001),(862,3318099),(864,1035926881885814886),(865,123614399202678192780468234),(869,119852136398878),(874,3514703),(875,869298094189404320),(877,7870515857364460345852436593000480),(884,3514711),(887,16617195862012035674647215643683971087),(888,8634112159971199967296),(889,3514715),(901,3481959),(906,3416427),(907,3481963),(908,116004315774998),(910,10551929453568162258970),(914,3416435),(915,3449203),(917,85767275937822),(919,13577312604387119996975),(922,131954281152545),(924,11437499269896189689875),(931,517973337956999210),(932,8634112117639532363818),(933,869298093652418713),(938,7083910055710064762911),(951,14020043469356679004211),(959,12886179873),(961,508965588275159088),(965,391843406298734618),(977,454633859523945113938808465196839636058135),(989,7261682063566002567025611843829807),(991,819735405792378934),(997,126454038577185),(1002,98967590600800),(1009,136354072371293),(1015,10551785325185745502233),(1016,247603725516224686323537100806),(1018,1053968764360220768),(1025,463918595677175822),(1030,16174686254),(1032,117571393418083533951418374),(1052,1121502420826038302),(1066,13577312603837364183087),(1067,432371404831408150),(1073,103367400792108542871592982),(1140,15089887047995372142626),(1146,3547423),(1148,11142297321521979711530),(1149,54408192786748712834834463),(1151,14206428078128464511811598),(1158,10551974489564368805902),(1160,3514721),(1161,12765628834750780792858),(1168,3481903),(1177,3416445),(1181,1035883992542601231),(1191,1053905541636317214),(1193,981870487116439579),(1202,136341656690717),(1209,29922832695026112912244742),(1212,835670),(1219,13208332681418425950255),(1222,129207784038539),(1225,2040035),(1231,106115489931417),(1238,106115020226720),(1245,10551929453568162258958),(1249,1085497268139204777),(1250,1630365194696540234),(1254,104576031436796394391986205),(1258,13577312604388663763017),(1263,109412029908202684592807978),(1270,1441187618913386528),(1274,891425031278863905493223014470),(1284,1080963972637270070),(1292,12765664862997775114269),(1295,277328794306833002863205351458),(1305,51132726779934),(1306,132504104665248),(1317,100059182391311),(1319,569510453225519528251844984854),(1321,14020966698481915174944),(1328,117269494144196338226946082),(1331,122105197422654854925770786),(1333,819754099772031030),(1342,12953395353),(1343,869298094323531929),(1345,869295895300276381),(1346,12885540897),(1347,819708464468508697),(1363,11031603344631304355874),(1369,128655746220065),(1371,1035927976296177703),(1383,1080992568059887658),(1386,12322934001327489499150),(1388,105557411618831),(1391,119859653066785),(1394,98967590600734),(1400,16644571169),(1403,684590028005040151),(1404,131948911910927),(1406,8634112154473641828406),(1409,6789163015433339715732),(1414,131957099700254),(1415,1612345298024603689),(1420,12987016787981905813536),(1423,132503232192542),(1428,126449676247070),(1431,119853277749278),(1434,136353804386393),(1440,1499166),(1443,1121528814071316649),(1444,115459191160925),(1447,1711429987989159996),(1451,1121528811319795872),(1455,1035927976699158551),(1457,136351522848936),(1461,1085495065357590671),(1464,124806650757288),(1478,1892382),(1483,63778922963036),(1485,108816532138533191453835302),(1498,98967590600782),(1501,119853948862539),(1509,11437373169657520111647),(1512,6442835983),(1519,3506368),(1523,16711598166),(1524,1630431714076123171),(1528,53332421509152),(1567,106114684526649),(1577,131947905556510),(1578,123323641973908741550309414),(1579,59485224696296469153607600217912557602),(1585,75264229273503114548084790),(1593,10551893420373096783894),(1595,508942496047685664),(1598,136902151053472),(1603,8043744286519219970071),(1612,10552654602935479763035),(1620,131957099700302),(1625,1085496168627544240),(1626,1053962166686457949),(1630,108203104088588605979025455),(1648,85768417288270),(1650,136902151053469),(1651,106115221553309),(1652,7895909108658951888924),(1663,8855139770255010308175),(1667,1000289707586574404256400736290),(1671,8855473083357954695207),(1673,195611453197918226425913270294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7f40f380830031 0x12440681bf00f6 0x8340b6877f025a 0x594009808d0222) (w 0xff41dd871880c7 0x12407380df150a 0x5b43bf8295025a 0x98402380630436)) (q (w 0x126009805102ca 0x23408880230cd9 0x8e0248013099e 0xec2027c04f0ee5) (w 0x1f42b2828b075a 0x67c23483fd08be 0x14640684cf0bea 0x18e01180490026))) (q (q (w 0x1efc1dd850904bd 0x1c745af881d101e 0x1f62a788f50b62 0x1e5c3d6804f0f55) (w 0x49c09780e300fa 0x9c031810b025a 0x12400984cf0bea 0x4b4028404f8046)) (q (w 0x8c02780d70efe 0x62a011c0130092 0x7f4144822f09f2 0x47c17940498222) (w 0xdd410f819b004a 0x71c26382390282 0xa740248127025e 0x960dd81110392)))) (q (q (q (w 0xe9c116810905e5 0x180c23481ab052e 0x17dc012813902c2 0x104440685f703a6) (w 0xbca024c0230026 0x95c08f81c1045a 0x4bc0d781390262 0x8c01285f70092)) (q (w 0x4e009880d0026 0x8e18883170a89 0x130a012c5bb1035 0x1be407540499412) (w 0xd3a027c0130a46 0xb410786bb14fa 0x4445674051856a 0x277c407406383ea))) (q (q (w 0x21c203ec81b1026 0x20e45e889313be 0x92202ac0550379 0x9842298af100f2) (w 0x13e4528013009e 0x35e02a819f0379 0x13dc01c870f13e9 0x3e626581cc81c7)) (q (w 0x894169867902f1 0x162c3c184e913aa 0x123458c806b0b76 0x222c449888f1122) (w 0x1be42a788f510ca 0x160c36a85230e3e 0x3f6654874881f7 0x3f421e80831185))))) (q (q (q (q (w 0x126c21280168107 0x26ec08c811d098a 0x9c063845101be 0x137c04181850bea) (w 0x1bcc38b80fb17e2 0x165402488f50dd2 0x324123854f0b06 0x13c00984cf09f2)) (q (w 0x9c0428008802f 0x1f140388a848013 0x3cc0b8829515be 0x5c023804f0026) (w 0x91a00bc01701ce 0xe32027c04f1326 0x7343fa8acf00b2 0x2eec10b830f0996))) (q (q (w 0x23d438b827310ce 0x153c2ca88430d6a 0x2054027889f077e 0x1f4c44c87ab1142) (w 0x16600980171112 0x14841e784390ddd 0xeec0e582d71006 0x13c44f88671776)) (q (w 0x222402c826101be 0x1eac44e88990fa6 0x4c00b88151142 0x13e27c80d6802f) (w 0x92410681e716d5 0x2202cc11102aa 0x1ee4411804f0706 0x4c02784cf0026)))) (q (q (q (w 0x1ec14080188013 0x1dfc31981bf037a 0x44402780590012 0x972004c0170026) (w 0x70c02240198b22 0x1160aa8b470406 0x13e29e853b172d 0x166228844f0955)) (q (w 0xb4a038c4570399 0x167c237843b1022 0xc3c10b863b1226 0x21d4463853317e2) (w 0x225c45b87e90fc6 0x148c37c854f11ea 0x1ee441185830de6 0x1ee45280090026))) (q (q (w 0xaec4fa84430e25 0xc3c1dd85270c12 0x223c4488c871376 0x1ba440988650f9e) (w 0x1c9c2e585950e16 0x23d401380c70ac2 0x17d42c186f30a9e 0x8d2041c4cf0b52)) (q (w 0x212c10b830f00e2 0x153c47a883d0de2 0x672038c5950e2e 0x4fc0698119010e) (w 0x102435580c71376 0x21bc293853317e2 0x23d443687c710d2 0x1c5c2c186f30a9e)))))) (q (q (q (q (q (w 0x21626780830b2a 0xd742ec859f0b31 0xb6c36d85e3089e 0xf940ce831d0e36) (w 0x13c21d808f0232 0x18ec18784df17e2 0x1c40428be9042e 0x153c47a86b50b52)) (q (w 0x1c5c29187370df2 0x23402284cf0b2a 0x294c00c404f8106 0x85c26f8b0f0ae6) (w 0x202c03e80a507d2 0x206c40e8afd101e 0x1ad4041804f102e 0x148c39b854f11ea))) (q (q (w 0x133c2ca87170e16 0x16200cc08d008a 0x1414246843b05fa 0x1b2c3d080a50c3a) (w 0x1ecc3d48b2f0f4a 0x643ce87ad0f62 0x11426785230df2 0x2eec07c4019811a)) (q (w 0x227c3fa8217061e 0x20543d5888910ce 0x165447a87170032 0x4c03d84cf0a9e) (w 0x119a00cc009002e 0x147c37488630a36 0x39c1dd858301be 0xa5456f8a850396)))) (q (q (q (w 0x98402380350436 0x5c004801902ca 0x263410540098026 0x4c27c81bd00aa) (w 0x3e200bc0090822 0x21d405f83e900d6 0x160c36a854f11ea 0x4418685950e2e)) (q (w 0x2c6200cc8970442 0x32400c886f196a 0x2bc418685230df2 0x4940cd40198376) (w 0x2d8c08f80358252 0x7240ad81d30466 0x277c4e681f50f2a 0x230444b8875118e))) (q (q (w 0x160c37987b900f2 0x4c00c85950e2e 0x104445280170012 0x2600485f70012) (w 0x12cc0ad81e103ed 0x1eca009c2b50276 0x224200bc7b10b76 0x66449888f0b76)) (q (w 0x186415f82d10721 0x1ea45868028808b 0x207a014c7b30f4a 0x1ed2012c81d004a) (w 0x2bc12b4017802e 0xed445d404f8272 0x6600c80fd10c6 0x5f40b380670299))))) (q (q (q (q (w 0x9d441185451376 0x38202cc1390202 0x1e52038c3bf055e 0x7f41df80c10542) (w 0x17fc013805900f7 0x19c06e407d82d2 0x1ee442889bb0bda 0x13a041c5830cc6)) (q (w 0x1f4041877f022e 0x5142c186631046 0x5a41a485ff004e 0x33203ec00904ae) (w 0x198c0b4800900b2 0x1fc202cc07b0b06 0x22dc3f4806b061e 0x232c0ed82f704e2))) (q (q (w 0x1a742f688a510ea 0xd243dc88511046 0x2642c186d50cc6 0x2bc40b4805900fa) (w 0x11202cc17500b2 0x1682035c0590d52 0x19c270899f0bfe 0xa40be8167029a)) (q (w 0x2e407a83fd0a8a 0x4e408881f500d6 0x2402c81b902c2 0x3fc0d4804e8053) (w 0xa602c8029009f 0x6e401481650dad 0xf8c029402980b2 0x3ac2348269005e)))) (q (q (q (w 0x160c48885ff114a 0x6e40b081f50012 0xa4578811100b2 0x4a014c059009e) (w 0xa6014801380f2 0x32cc2a980790299 0x14e0a98562809f 0x24088880d009d)) (q (w 0x97a027c1690052 0x3d402cc257028a 0x2401480530a8a 0x4c088804f0272) (w 0x1ee43c588228027 0x242ff80270053 0x22027c0130216 0x44403840538bfe))) (q (q (w 0x19e096877f0262 0x1d8401186a919cd 0x3040b781590f2a 0x8e03182610272) (w 0x8c048817100c5 0x19c07680df01ca 0x11c2c186e90de6 0x42c02780f104c2)) (q (w 0x162011c1110026 0x8c0098009025e 0x14c12080268047 0x8e0888023009f) (w 0x44a029c0c1077d 0x662011c0090046 0x9340098127025e 0x4045b840598012))))))) (q (q (q (q (q (q (w 0x1e40ad40638102 0x8c02c80550aaa 0x16a02ac0090026 0x51405440598766) (w 0x160c331805900b7 0x4c004812f024e 0x31c06640598046 0x164009810b0012)) (q (w 0x1542c186f30cc6 0x19c07680cc80cf 0x15402c85830de6 0x156009810b0012) (w 0x15440680790455 0xa42027c059009e 0xe3a01ac035027a 0x91c0e280630d52))) (q (q (w 0x594004825b0102 0x494094819080ab 0x1543bf8009025a 0x15602780230026) (w 0x6bc0d2821f1505 0x1e5201ac125006a 0x594011803500a6 0xd60098055009e)) (q (w 0x75c13f80b7001d 0x3e08581250252 0x39409781270765 0x39c27380df07b2) (w 0x984085800f0f2a 0xd402d85830de6 0x8c009800900aa 0x86a007c04f008e)))) (q (q (q (w 0x4940d74035841a 0x3c01a877f101a 0x8c009804f02ca 0x2430080090226) (w 0x4e1898390801f 0x2600485f3001d 0x78a007cc99112d 0x198c007802382fe)) (q (w 0x46c006899f0b06 0x8c467f8ce0806b 0x2f4430b404f8d16 0x13c44e881500a7) (w 0x14c44e404f8f2a 0x9d4027804702d6 0x13e0fa80090f2a 0x14e15f81690542))) (q (q (w 0x13c011c13d0045 0x2cd400e88a4809f 0x120c1d483c7093a 0xbc0ff841309fe) (w 0x8c00280350d76 0xa8c08d800d133e 0x14c027816903da 0x22ec2c5867c800b)) (q (w 0x3f430f80750c2e 0x140128017042a 0x160fa800900a6 0x254c67484a50189) (w 0x59413a82bd0b62 0xa4c63e85a10722 0x9c18c8ce514fa 0x144c21082d4803b))))) (q (q (q (q (w 0x17d401385a10c92 0xe4413a816514fa 0x151463e83190526 0x8e00280090236) (w 0x11a201ac2f50d29 0xf8c2fa821504fa 0x22ec2c585770cfa 0x3f430f80750c2e)) (q (w 0x9400b85950e2e 0x240fa80050046 0x8e27c8204800b 0x604581404f800a) (w 0x2b4058800f062e 0xa940ba8535042a 0x160c331802d041e 0x3e0028009009e))) (q (q (w 0x72017cb4f005d 0x17c5a4802f0bea 0x64c1a485230e6e 0xa4415281750a6a) (w 0x3c011802d041e 0x1172002c009000a 0x9bc127825111f2 0x138403f815e801f)) (q (w 0x542011cad9003b 0x2a9c136402d83ea 0x2a9c0d0402f844e 0x11ac2f6404f8452) (w 0x21243e2802280a7 0x8e5ef86630ade 0x3e2ca8921001d 0x8c63b8349005a)))) (q (q (q (w 0x202c525850a80ab 0x16e3de881700b3 0x19e40bb405580aa 0xd6c318803d00c7) (w 0x9cc127825306ba 0x1e840da826f18ee 0x1e5c3d687b10f3a 0x1654357892100aa)) (q (w 0xcc202ac56f0a46 0x67402e829f0dc2 0x36c06f80390166 0x156c1008095013e) (w 0x6d42dd85d50ab2 0x211442587bb0de2 0x165438588490f8a 0x15e02b88ba80bb))) (q (q (w 0xd2402b802d11f1 0x9bc63b823b014e 0x2484291871f00ba 0x1c9438a805b0b2a) (w 0x108c3d2405b878a 0x253c2ea8855138a 0x1e743d987a1036a 0x1c5438f805b0f62)) (q (w 0x15602a83c50a46 0x16e14f82f705d5 0x1f842b78af90039 0x22402640678f6a) (w 0xc601888c30126 0x1c2c31c805b00ce 0x16542b086631242 0x22f4687884d17be)))))) (q (q (q (q (q (w 0x1543f088af103e 0x341a026c0050012 0x185c2fd813709b6 0x1560da85951242) (w 0x154035c1f502e9 0xbc414d82a7053e 0x1f1442281b51796 0x37c2b086391092)) (q (w 0x1e655b800880e3 0xbc4127829b00d5 0x37c038817100f2 0x1654490804704c2) (w 0x1ae00485610c72 0x13c3978a330901 0x94c1bd82fb007a 0x9e4137805b049e))) (q (q (w 0x1eb43d887a1036a 0x11c2b7806b0f2e 0x1abc1e289330e6a 0x165449085230e3e) (w 0x13e00485610c72 0x156c17883c10115 0x1eec0da85bb0baa 0x1ae42488451096)) (q (w 0xa9c03780b31565 0x93c178825305f6 0x16d403c8bcb00b6 0x37c035826f02e2) (w 0x1c7c02382610012 0x165438589210a46 0x1752035c5610c72 0x1ec43d981b51652)))) (q (q (q (w 0x984004804f00d6 0x140268735008e 0x14bc29c80b2800b 0x7404f80db04d6) (w 0x160c33184e10bfa 0x158431c805b0e4e 0x193c30b404d830a 0x193c00e405b8012)) (q (w 0x15bc004805b030a 0x208c46085830cc6 0x101c00e405b8f72 0x165449085830cc6) (w 0x9540208176803b 0x8040ce8c548083 0x185c04f80db03ba 0x158439384e10bfa))) (q (q (w 0x165438581b50a9a 0x2fc463864f00e3 0x230400485a90fd2 0x164401f87f080f3) (w 0x185c3a380f7010e 0x1e603c87b8807f 0x16e002805b1046 0x270c5cd85890edd)) (q (w 0x7d42a281370ace 0x5a40ba87110692 0xbc4051829b09b6 0x9c06f871d1796) (w 0x198c0da85a90bea 0x248429187370b06 0x158431c85950e16 0x1f606f8be680f7))))) (q (q (q (q (w 0x158431c81b505e2 0x77c5e5407f8012 0x15345cd83cd0786 0x14a040c1b5130e) (w 0x14dc56c82fb14c2 0xc7438886c70102 0x16a403d84db033a 0x1d4490806900de)) (q (w 0xa7c153856f003a 0x1c2c03e82ef00fe 0x6d42b086390b2a 0x14e03f81870012) (w 0x160c33189bb17cd 0xaa400480531276 0x14e27c800500b6 0x10d41f1842f0f49))) (q (q (w 0x9940fa859d0b0e 0x1ee3d885fd0c2e 0x16dc2fa87a3004d 0x167421a8bd10bae) (w 0x1eb43cb87a5163e 0x14c2c186d500f6 0x2427c800500b6 0x5d42bd859a80f7)) (q (w 0x10d4223872b0d96 0xa6c58f859d0b7a 0x158431c807b05e2 0x1ec457281b50ace) (w 0x13e400482a900a6 0x1c2029c00500b6 0x2484203801d0a4e 0x2cc01f40718b2a)))) (q (q (q (w 0xbc405182c5161e 0xf3407185b105de 0x1f1c2938cbd0baa 0x1d4034886f10d2) (w 0x16a40da807100de 0x158431c85950e16 0x26ec4bc403f8012 0x24ec01f85830cc6)) (q (w 0x2f9a01fc009007e 0x253c4c3807b9652 0x1654385803f0f62 0x1402d800900a6) (w 0x16241a48320807f 0xc644e183910c16 0x6c2f840538d72 0x10d43aa8815076e))) (q (q (w 0x2740b182650b82 0x198c2a784e102be 0x202c2c189110daa 0x203c52587bd102e) (w 0xaa45358c6300a6 0x148c39b879d0b52 0x202c0ca81688107 0xa6c10882c70702)) (q (w 0x88c21885e50b9a 0x1c9c29186af102e 0x6dc000868d0ac2 0x16cc40540018f7a) (w 0x318c5a3805304ca 0x205c3de85a914d6 0x7740ce855e80a7 0x14bc129801b079a)))))))) (q (q (q (q (q (q (q (w 0x4029401b8baa 0x57c04f80d30036 0xfdc3de85a909c2 0x1cdc2c186630a9e) (w 0x1c9c2ca89210a46 0x207457e881b0ac2 0x1e741fb80831496 0x2402d803f1036)) (q (w 0x287a000c00509f2 0xdf40ed8225108a 0x2a1201fc5fd0c2e 0xe5c01f405380ea) (w 0x5942d485fd04ca 0x28d4542403f85ea 0x61c14f803f00ea 0x6d417782f105ea))) (q (q (w 0x98402380df02ca 0x16e00485610c72 0x7643608b571181 0x594002805b052a) (w 0x3c4260405b8002 0x5b425b809a8107 0x20c20a8b570efe 0x59427c82a915ca)) (q (w 0x1ecc28787a48107 0x16c3d88083010b 0x240008261008e 0x1f1c02a4001800a) (w 0xbac17880d510e2 0x18e400e81b500ea 0x110c2ef40058ac2 0x1e343f78173081a)))) (q (q (q (w 0x5fc1328769113a 0x230415980130302 0xb0c00287d9117a 0x4042c186630a46) (w 0x442b0872704c6 0x23e41328390800b 0x3d40c780050f62 0x5a40fa81210536)) (q (w 0x408082b50432 0x15bc00485951242 0x3e0078022800b 0x22f42c1866300cd) (w 0x415a81f5001e 0x18c2007c0050012 0xbc127402380c6 0x9bc63b862505f6))) (q (q (w 0x1ec43da87a1036a 0x1400787970f5a 0x148c35780010586 0x15bc00485951242) (w 0x1dec5438172800b 0x6040bf8757102a 0x207c02c88230566 0x143de88170f3a)) (q (w 0x17a002c0090002 0x7d415a400f8b76 0x2304465800f005f 0x99407485fc801f) (w 0x177a02ac1010026 0x243401d810d0d86 0x1e343f78173081a 0x229c45e8769113a))))) (q (q (q (q (w 0x6040bf80550fb2 0x3c159801304ca 0x160c33185230202 0x163c01c8094801f) (w 0x1c9c38b805d0ab6 0x14e410081850ac2 0x16543858cbd079a 0x8a01cc1b50baa)) (q (w 0x16d4113803900d2 0x29c17d824f009a 0x1741378c770c4a 0x2484291871f0d5e) (w 0x158439385950e2e 0xc44264023836a 0x6d401187e1115e 0x165438589210586))) (q (q (w 0x31dc02b86248047 0x1f6445e884904de 0x1c7c357800f0046 0x2842e8400f8a46) (w 0x21c05982a705e2 0x1e84137824f0bfa 0x32f42ad87b900aa 0x1ed43d9894f036a)) (q (w 0xb0c00787ad0f62 0x18e42ca870b1242 0x92007c5610e4e 0x207c02c8101005a) (w 0x3c3de88170f3a 0x160008009000a 0x942007c1b50bf5 0x112011c5951242)))) (q (q (q (w 0x4040b480f50532 0x21b2012c0050002 0x21243d880090832 0xf94198402d804a) (w 0x26ec0af80d505d2 0x1af40d9824b09c2 0x158439385830cc6 0x136c27b87388063)) (q (w 0x18e4018825500d2 0x14a42ca85611242 0xb45338a610ce2 0x15bc00082c30012) (w 0x21243d888a70fb2 0xb6000802f004a 0x1b1c389876f0101 0xa9c0ab819d0692))) (q (q (w 0x16042c4807f0536 0x13e4007818503ea 0x165438585230e6e 0x1d403785610c72) (w 0x242b7801d00d2 0xe656c80088063 0x136c27b82a70361 0x1f1c4348a6714c2)) (q (w 0x416180310072 0x18e401280050b52 0x7403480750ac2 0xc6004856f005a) (w 0x21d201cc0d50e71 0x15bc00e80750062 0x3a00ec009005a 0xc6004802f805e)))))) (q (q (q (q (q (w 0xa9c17880d917cd 0x7d430b87a50c4e 0xb0c0188a61056a 0x158431c81b50002) (w 0x1eb43cb8009005a 0x1ee4012801d0f42 0xa64009401d803a 0x292c0b140258202)) (q (w 0x1e7440b80251016 0x4a016c0090a9e 0x200c01340318202 0x10c4021880f0bea) (w 0x10440d88170012 0x15bc270815f013a 0x165449085830cc6 0x99c33c8a4b0012))) (q (q (w 0x994018880b14c2 0x1400082c3005a 0x743ce88170f7a 0x7600e88230012) (w 0x7e410081ad0a55 0x2484011825309c2 0xb0c004893b0b2a 0xc52016c8a70fb2)) (q (w 0x43c25a878d02f6 0x33c27b80270ed2 0x13844dd815f0196 0xee3ec85830cc6) (w 0xec125803909b5 0xc44248a6714c2 0xb0c03c802d04ca 0x158431c80050002)))) (q (q (q (w 0x1ec445387d90012 0x212a016c01d1176 0x5dc012822713da 0x1b1c38980810a4e) (w 0x1d405d819d0cf6 0x6d42d4803900de 0x1752012c03d030a 0x17f401287b300f6)) (q (w 0x148c3578001001e 0x158431c85950e16 0x1e4004802d036a 0xc72012c005003a) (w 0x25cc5cd870f0f8e 0x1a456c826b04ce 0xe4038806f00ea 0x165438585a90586))) (q (q (w 0xe60da85610c72 0x1e84135826718ad 0xe43cb87ad129e 0x1e401282650062) (w 0x142d480010586 0x6d400e85950e16 0x10c2012c009005a 0x138410081f9013e)) (q (w 0x1654490802304a6 0x10c2016c5610e4e 0xc400d880b04ce 0x205c3de85a90586) (w 0x27c069882304ca 0x292c270815f005a 0x24842c186630586 0x205c2b087270b2a))))) (q (q (q (q (w 0x207457e879d1036 0x24002801d004a 0x8641c940058002 0x14c2fe401d8202) (w 0x1ec2012c009052a 0x11c0048025005e 0x40028165003a 0x61c56c803e804b)) (q (w 0x18e45e582f106fa 0x37c14a81b50ac2 0x11c13082c30012 0x40028165003a) (w 0x18425b8314805b 0x1dfc08b80c30f72 0x18e417780cb0b42 0x1e840da837d0ac2))) (q (q (w 0x2400e802d0f62 0x11c07881650002 0x230200ec025000a 0x8641c78265001e) (w 0xad40fa81010566 0x11c0b28001009e 0x96004801d000a 0x62016c10102a1)) (q (w 0x7d40f5801701be 0xa5400bc1a3005a 0x7401285830dd2 0x140788261008e) (w 0x1aa00cc0090002 0x9842c186e9002e 0x14023800101e2 0x214004801d004a)))) (q (q (q (w 0x160c37480170e6a 0x40788261003a 0x11c00480250032 0x12c4364001800a) (w 0x408580090f62 0x87c1ac8390800b 0x40400785fd03ea 0x12c57b400f8012)) (q (w 0xbd418882ef0f72 0x3c13283910026 0x140da85610c72 0x404000810b0012) (w 0x3e0f7879c800b 0x40858009000a 0x16c403e864e800b 0x242c1866302be))) (q (q (w 0x2ed2009c0010216 0x21d400bcc7d04f6 0x14067875d0302 0x408585b10096) (w 0x42c025880f0012 0x1ee200cc0090002 0x75408d85450206 0x7413a8290803b)) (q (w 0x1600080050032 0x200c00cc3e1004d 0x185c0fa858707c6 0x243d887a509f2) (w 0x53c24d401d8026 0x1eac216862c804b 0x1eb43cb80d9033a 0xb401287b8805b))))))) (q (q (q (q (q (q (w 0x643d287b11652 0x1e9400e806d00e6 0x1ba4488870b0c72 0x4c5ef85950ac2) (w 0x2400780050012 0x62002c0010216 0x6d43d985d51652 0x2400280130f62)) (q (w 0x61432e87c4800b 0x42c002800e8027 0x332002c0090002 0x145c680050562) (w 0x662f98004801f 0x6443a401d8f72 0x74007800900ea 0x5e1598016801f))) (q (q (w 0x1200cc0491029 0x1804002c00f0a06 0x763018004801f 0x2b6442180bd107d) (w 0x12012c84d107a 0x163c43a402d8bee 0x148c38f826f0b6a 0x9434280131196)) (q (w 0x140dd802d0a9e 0x18d2009c01d0012 0xa3c2eb855b07a6 0x1e5c6298c770c42) (w 0x3c3d887a50f5a 0x4c3d087b504de 0x1eac00480050376 0x23a41c040138026)))) (q (q (q (w 0x54133826b0602 0x9635786f9003b 0xb400281bb10a1 0x2741dd80aa805f) (w 0xc430188868063 0x2403a856f097e 0x294c00883dc8063 0x22dc45284ad006e)) (q (w 0x16cc0188897042e 0x160c36a8663116e 0x101c29187370d6a 0x230404e810b0d0a) (w 0x153c03a85130096 0x1a72008c8750012 0xd6c34785cd0422 0x6dc21881430bca))) (q (q (w 0x16cc06982670036 0x22dc46388c1017e 0x1d420385610e4e 0x12c04e854f0d0a) (w 0xbc00888750a26 0x14004802d001e 0x1ee2002c0130b52 0x48a002c005005a)) (q (w 0x10c1de86830132 0x10f456a875507c6 0x3c43bf8843026a 0x42c25f87c504c2) (w 0x20f456c884d07de 0x3e2c186d50cc6 0xabc077813d0dad 0x25943ca401182ca))))) (q (q (q (q (w 0x11c06f800f0022 0x2400282610be6 0xbb450c8794801f 0x99461f401184c2) (w 0x7d414d80230a3a 0xfbc08580510542 0x160c33180df00ea 0x2144008887504c2)) (q (w 0x3c2c186f3008e 0x3e2f98009000a 0x1400785f30c8d 0x59413d834e801f) (w 0xa3447d87d48023 0xacc0088245034e 0x17cc428401382ca 0x29f44d680108037))) (q (q (w 0xaac0b283090532 0x3e00780050036 0x1400785f30921 0x37c56c80e4801f) (w 0x1d400b88748037 0x11c06f816501ca 0x42c004800504c2 0x215a00bc00f0002)) (q (w 0x11c06f801b02e2 0x42c004800504c2 0x3e00b800f0002 0x3c0dd85f715e1) (w 0x31f4009400f800a 0x3c5c6401382ca 0x1ea423f8360802f 0x984078810b025a)))) (q (q (q (w 0x6c5a080008037 0x3c00b877f0f56 0x31f40084001800a 0x59441c81650566) (w 0x3c00087b9002f 0x160898001800a 0x212406781b51a25 0x1d6c3d0880b107a)) (q (w 0x6e0008410801f 0x8e3ae82fd101d 0xe0a016c5130011 0xbf43ce402f8002) (w 0x18dc00a40318e9e 0x293c47f86f9044a 0xbe406781b50cb6 0x2124007890d05fe))) (q (q (w 0x202c41e875b15b2 0x1e843e288451086 0x229c00e400f82da 0x344c55b81b50ed2) (w 0x1be4357807509c6 0x1d5a00acc730cb6 0x5440b8815003a 0x248435786f9080e)) (q (w 0x138c63986610cb6 0x1a44012401580ea 0x203a00ec5b905de 0x2400080150572) (w 0x1ec40da801c802b 0x1d3c3d287ab0f3a 0x2400a87970f5a 0x8c0168030802b)))))) (q (q (q (q (q (w 0xbc01385a1002a 0x14004816d001e 0x4267400f8036 0x1384019893a802b) (w 0x762a780010012 0x5459a82cb0f71 0x6ec01780270b42 0x83a011c005001e)) (q (w 0xd40a0402583a2 0x4c00b402d8726 0x1f2c05a88a48027 0x4c0dd8047000a) (w 0x72007c00f0046 0xbc009c02701be 0xbc0098018802f 0x5c411401381a2))) (q (q (w 0x543dc8015000a 0x5457840178036 0xab40054019802e 0x2e00c8001024e) (w 0x7cc08383db0ad5 0x3c0048021003e 0x19200dc0190376 0x1c149801b19ce)) (q (w 0x604001802b0256 0x662001c00f0032 0xc53e800d0016 0x3c00081f1055a) (w 0x40453f40078032 0x60453e8011001b 0x4b4008c00f0032 0x1400a80070037)))) (q (q (q (w 0xaac0084007802e 0x1e00c8017000e 0xa6c3d58bd10a21 0x83c0b482f500ee) (w 0x42c0ca8689004a 0x9c41180090052 0x3c0c080150706 0x640dd8001000a)) (q (w 0x7a453e800a8023 0xab400880038006 0x9c00480290216 0x1400780150706) (w 0x640dd80070002 0xff422480968017 0xe0c2c186e9004a 0x1400380150002))) (q (q (w 0xab400180190376 0x1400780150012 0x6c00c80070002 0xa641d340018016) (w 0x5400083ab03b2 0x640078181000e 0x9ec0994001800a 0x6041228c7d0566)) (q (w 0x4ca001c00f0032 0x60453e827b001a 0x4a003c00f0032 0x640dd80050002) (w 0x641558006800b 0x1e00080068013 0x1ee406f874b0059 0x9840238007027a))))) (q (w 0x6040018009000a 0x400c81bb001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h31 h55 h59 h60 h61 h62 h72 h79 h95 h97 h103 h112 h123 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4029,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,(R u34 Z1906 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u72 Z383 72),Z4119,(R u72 Z383 72),(R u72 Z383 72)⟩,Z1213,(R u98 Z2148 98),Z3539⟩,⟨Z612,Z1406,(R u63 Z2385 63),Z3764⟩,⟨(R u72 Z820 72),(R Z1629 u31 31),(R (R Z2748 u119 119) u125 125),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1074,Z1955,(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨(R u1 Z421 1),(R Z4137 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1242,Z2224,Z3586⟩,⟨Z640,Z1444,Z2459,Z3829⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),(R Z2800 u126 126),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4069,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),Z2028,Z3341⟩,⟨⟨Z486,(R Z4156 u60 60),Z486,Z486⟩,Z1287,Z2281,Z3639⟩,⟨Z705,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z949,Z1766,(R (R Z2910 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4099 u60 60),(R u72 Z288 72),(R u72 Z288 72)⟩,(R (R Z1180 u95 95) u119 119),Z2102,Z3464⟩,⟨Z532,Z1341,Z2333,Z3706⟩,⟨(R Z749 u31 31),(R u62 Z1520 62),Z2678,Z3930⟩,⟨(R u82 Z997 82),Z1850,Z2965,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R u34 Z1917 34),(R u123 Z3106 123)⟩,⟨⟨(R u72 Z395 72),(R Z4124 u112 112),(R u72 Z395 72),(R u72 Z395 72)⟩,Z1217,(R u98 Z2160 98),Z3546⟩,⟨Z617,Z1425,(R u63 Z2394 63),Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),Z1644,Z2753,Z3953⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R u18 Z1083 18),Z1971,Z3317⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1256,Z2241,Z3595⟩,⟨Z652,Z1455,Z2511,Z3840⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),Z2859,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4073,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1132,Z2064,Z3417⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1299 18),(R Z2300 u61 61),Z3661⟩,⟨Z717,Z1500,Z2598,Z3885⟩,⟨Z962,(R u34 Z1800 34),Z2932,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z314,(R Z4106 u103 103),Z314,Z314⟩,Z1186,(R Z2114 u97 97),Z3488⟩,⟨Z546,Z1355,(R u62 Z2341 62),Z3722⟩,⟨Z780,Z1532,Z2692,Z3934⟩,⟨(R u82 Z1007 82),Z1866,Z2995,(R Z4013 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1058,(R u98 Z1932 98),(R u62 Z3197 62)⟩,⟨⟨(R u72 Z402 72),Z4128,(R u72 Z402 72),(R u72 Z402 72)⟩,(R u72 Z1224 72),Z2174,Z3572⟩,⟨Z621,Z1432,(R u63 Z2401 63),Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1654 u95 95) u128 128),(R u62 Z2762 62),Z3957⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4058,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1103 82),(R Z1983 u55 55),Z3323⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,Z2257,Z3615⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),(R Z2538 u97 97),Z3861⟩,⟨Z926,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2880 u55 55),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4077 u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3446⟩,⟨Z519,(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3680⟩,⟨Z721,(R u62 Z1504 62),(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨Z969,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨Z318,(R Z4110 u103 103),Z318,Z318⟩,Z1197,(R u34 Z2122 34),Z3495⟩,⟨Z571,(R (R Z1367 u31 31) u59 59),(R u62 Z2345 62),Z3735⟩,⟨Z787,(R Z1548 u126 126),Z2719,(R Z3938 u60 60)⟩,⟨(R u82 Z1012 82),Z1874,(R u127 (R u123 Z3045 123) 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R u98 Z1943 98),(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z406,(R Z4133 u112 112),Z406,Z406⟩,(R u72 Z1228 72),(R Z2195 u59 59),Z3579⟩,⟨Z631,Z1438,Z2450,Z3813⟩,⟨(R u82 Z902 82),(R Z1658 u128 128),Z2776,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1114 82),Z2014,Z3333⟩,⟨⟨(R u65 Z452 65),(R Z4150 u60 60),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,Z2269,Z3632⟩,⟨Z695,Z1481,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z937,Z1753,Z2898,(R (R Z3979 u60 60) u79 79)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4088,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R Z1176 u95 95),Z2086,Z3458⟩,⟨Z528,(R u82 Z1325 82),Z2329,Z3691⟩,⟨Z729,Z1512,Z2653,Z3924⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),(R u123 Z2953 123),Z4005⟩⟩,⟨⟨⟨(R u72 Z329 72),(R Z4115 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,(R Z1208 u8 8),(R u34 Z2132 34),Z3517⟩,⟨Z599,Z1397,(R (R Z2376 u112 112) u126 126),Z3758⟩,⟨(R Z798 u8 8),Z1617,(R (R Z2726 u55 55) u61 61),Z3943⟩,⟨Z1027,Z1898,(R u127 (R u123 Z3055 123) 127),(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u34 Z1910 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u72 Z388 72),Z4120,(R u72 Z388 72),(R u72 Z388 72)⟩,(R u72 Z1214 72),(R u98 Z2154 98),Z3540⟩,⟨Z613,(R Z1418 u60 60),(R u63 Z2388 63),Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1630 u31 31),(R (R Z2750 u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4048 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z1959,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z423 1),(R Z4138 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1247,Z2228,Z3587⟩,⟨Z643,Z1447,Z2460,Z3830⟩,⟨(R u82 Z910 82),(R u34 Z1719 34),(R Z2801 u126 126),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4070 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,(R Z2034 u8 8),Z3372⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,Z1288,Z2285,Z3641⟩,⟨Z713,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3882⟩,⟨Z950,Z1768,Z2912,Z3986⟩⟩,⟨⟨⟨Z293,(R Z4103 u103 103),Z293,Z293⟩,(R (R Z1181 u95 95) u119 119),Z2103,Z3465⟩,⟨Z536,Z1343,(R u62 Z2335 62),Z3716⟩,⟨(R Z750 u31 31),Z1527,Z2680,(R Z3931 u112 112)⟩,⟨(R u82 Z998 82),Z1852,(R u62 Z2971 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,(R u34 Z1918 34),(R Z3123 u128 128)⟩,⟨⟨(R u72 Z399 72),Z4125,(R u72 Z399 72),(R u72 Z399 72)⟩,(R u72 Z1218 72),(R u98 Z2161 98),Z3547⟩,⟨Z618,Z1426,(R u63 Z2396 63),Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),Z1646,(R u62 Z2755 62),Z3954⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4055,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u18 Z1087 18),(R Z1979 u55 55),Z3318⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1259,(R Z2247 u60 60),Z3596⟩,⟨Z653,Z1464,Z2512,Z3848⟩,⟨Z917,(R u98 Z1737 98),Z2872,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,Z2065,Z3420⟩,⟨⟨Z512,(R Z4163 u60 60),Z512,Z512⟩,(R u18 Z1302 18),(R Z2302 u61 61),Z3663⟩,⟨Z718,Z1501,(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨Z965,(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨Z315,(R Z4107 u103 103),Z315,Z315⟩,Z1187,(R Z2116 u97 97),Z3489⟩,⟨Z547,(R (R Z1363 u31 31) u59 59),Z2342,Z3724⟩,⟨Z781,Z1534,Z2694,Z3935⟩,⟨(R u82 Z1008 82),Z1867,Z3007,(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4040,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R u98 Z1936 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u72 Z403 72),Z4129,(R u72 Z403 72),(R u72 Z403 72)⟩,(R u72 Z1225 72),Z2179,Z3574⟩,⟨Z622,Z1433,(R u63 Z2402 63),Z3800⟩,⟨(R u18 Z894 18),(R (R Z1655 u95 95) u128 128),(R u62 Z2767 62),Z3958⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4059,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u82 Z1107 82),(R Z1984 u55 55),Z3325⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2258,Z3618⟩,⟨(R Z666 u79 79),(R (R Z1471 u31 31) u61 61),(R Z2539 u97 97),Z3866⟩,⟨Z934,Z1746,(R Z2881 u55 55),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4079 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3447⟩,⟨Z522,(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨Z723,(R u62 Z1507 62),(R u123 Z2629 123),Z3921⟩,⟨Z970,(R u34 Z1813 34),(R u123 Z2941 123),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z319,(R Z4111 u103 103),Z319,Z319⟩,Z1200,(R u34 Z2125 34),Z3496⟩,⟨Z575,(R Z1388 u95 95),Z2351,Z3739⟩,⟨Z790,(R Z1551 u126 126),(R (R Z2721 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨Z1021,Z1875,(R u127 (R u123 Z3049 123) 127),(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,(R u98 Z1944 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4134 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R Z2196 u59 59),Z3581⟩,⟨Z632,Z1439,Z2453,Z3816⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),Z2782,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4063 u60 60),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2016,Z3335⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1280,(R Z2270 u112 112),Z3633⟩,⟨Z697,Z1490,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z938,Z1763,(R (R Z2906 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4091,(R u72 Z275 72),(R u72 Z275 72)⟩,(R (R Z1177 u95 95) u119 119),Z2088,Z3460⟩,⟨Z529,(R u82 Z1331 82),Z2330,Z3697⟩,⟨Z735,(R u62 Z1513 62),Z2654,Z3925⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R u123 Z2954 123),Z4006⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4116,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1210,(R u34 Z2134 34),Z3521⟩,⟨Z605,Z1399,(R (R Z2378 u112 112) u126 126),Z3759⟩,⟨(R u72 Z814 72),Z1618,Z2736,Z3944⟩,⟨Z1032,(R (R Z1900 u97 97) u103 103),(R u127 (R u123 Z3056 123) 127),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,(R u34 Z1911 34),(R u123 Z3068 123)⟩,⟨⟨(R u72 Z389 72),Z4121,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1215,(R u98 Z2157 98),Z3543⟩,⟨Z614,(R Z1420 u60 60),(R u63 Z2390 63),Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1631 u31 31),(R Z2751 u125 125),Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),Z1962,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z4139 u60 60) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1248,Z2230,Z3589⟩,⟨Z650,Z1452,Z2488,Z3835⟩,⟨(R u82 Z912 82),(R u34 (R Z1729 u2 2) 34),(R Z2804 u126 126),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4071,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,(R u72 Z2053 72),Z3385⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,(R u18 Z1290 18),(R Z2297 u61 61),Z3644⟩,⟨Z714,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3883⟩,⟨Z960,(R (R Z1793 u97 97) u103 103),Z2921,Z3987⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4104 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,Z2109,Z3467⟩,⟨Z541,Z1344,(R u62 Z2337 62),Z3719⟩,⟨Z777,Z1528,Z2690,Z3932⟩,⟨(R u82 Z999 82),Z1854,(R u62 Z2972 62),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u34 Z1922 34),(R u62 Z3194 62)⟩,⟨⟨(R u72 Z400 72),Z4126,(R u72 Z400 72),(R u72 Z400 72)⟩,(R u72 Z1222 72),Z2166,Z3559⟩,⟨Z619,Z1427,(R u63 Z2398 63),Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),Z1649,Z2757,Z3955⟩⟩,⟨⟨⟨Z175,(R Z4056 u112 112),Z175,Z175⟩,(R u18 Z1088 18),Z1980,Z3319⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,Z2252,Z3613⟩,⟨Z654,(R Z1468 u31 31),Z2513,Z3849⟩,⟨Z922,(R u98 Z1739 98),Z2875,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1141,Z2067,Z3424⟩,⟨⟨Z513,(R Z4165 u60 60),Z513,Z513⟩,(R u18 Z1303 18),Z2309,Z3665⟩,⟨Z719,Z1502,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z966,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z316,(R Z4108 u103 103),Z316,Z316⟩,Z1189,Z2117,Z3491⟩,⟨(R Z564 u79 79),(R (R Z1364 u31 31) u59 59),(R u62 Z2343 62),Z3726⟩,⟨Z783,Z1538,Z2697,Z3936⟩,⟨(R u82 Z1009 82),Z1868,(R Z3012 u126 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4041 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R u98 Z1937 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R u72 Z404 72),Z4130,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1226,(R Z2191 u59 59),Z3575⟩,⟨Z624,Z1436,Z2446,Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1656 u95 95) u128 128),(R u62 Z2768 62),(R Z3959 u60 60)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4060,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2011,Z3327⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2259,Z3619⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),Z2541,Z3868⟩,⟨Z935,Z1751,(R Z2883 u55 55),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4081,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),Z2080,Z3452⟩,⟨Z524,(R u82 Z1322 82),(R Z2327 u125 125),Z3686⟩,⟨Z725,(R u62 Z1509 62),(R u123 Z2635 123),Z3922⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),(R u123 Z2942 123),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z320,(R (R Z4112 u60 60) u103 103),Z320,Z320⟩,(R Z1203 u8 8),(R u34 Z2128 34),Z3498⟩,⟨Z593,Z1394,Z2362,Z3749⟩,⟨Z793,(R Z1552 u126 126),(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z1023,Z1877,(R u127 (R u123 Z3050 123) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1071,(R u98 Z1948 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u1 Z417 1),(R Z4135 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1236,(R Z2218 u111 111),Z3582⟩,⟨Z633,Z1440,Z2456,Z3823⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),Z2783,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4067 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),Z2019,Z3337⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,Z1283,(R Z2271 u112 112),Z3635⟩,⟨Z702,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z940,Z1764,(R (R Z2907 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨Z283,Z4095,Z283,Z283⟩,(R Z1178 u119 119),Z2089,Z3462⟩,⟨Z530,(R u82 Z1332 82),Z2331,Z3703⟩,⟨(R Z747 u31 31),(R u62 Z1515 62),(R Z2671 u60 60),(R Z3928 u103 103)⟩,⟨(R u18 Z983 18),(R u98 Z1840 98),Z2958,Z4007⟩⟩,⟨⟨⟨(R u72 Z380 72),Z4117,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u72 Z1211 72),(R u34 Z2137 34),Z3524⟩,⟨Z606,Z1400,(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨Z815,Z1623,Z2745,Z3945⟩,⟨Z1037,(R (R Z1901 u97 97) u103 103),(R u127 (R u123 Z3057 123) 127),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,(R u34 Z1916 34),(R u123 Z3099 123)⟩,⟨⟨(R u72 Z391 72),(R Z4122 u60 60),(R u72 Z391 72),(R u72 Z391 72)⟩,(R u72 Z1216 72),(R u98 Z2158 98),Z3545⟩,⟨Z616,Z1421,(R u63 Z2392 63),Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),Z1643,(R (R Z2752 u119 119) u125 125),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4053 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),Z1965,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1251,Z2236,Z3591⟩,⟨Z651,Z1453,Z2499,Z3837⟩,⟨(R u82 Z914 82),(R u98 Z1735 98),(R Z2805 u126 126),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,(R u72 Z2056 72),Z3412⟩,⟨⟨Z501,(R Z4160 u60 60),Z501,Z501⟩,(R u18 Z1293 18),(R Z2299 u61 61),Z3651⟩,⟨Z716,(R (R Z1499 u95 95) u125 125),Z2594,Z3884⟩,⟨Z961,(R (R Z1795 u97 97) u103 103),Z2922,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z300,(R (R Z4105 u103 103) u112 112),Z300,Z300⟩,Z1184,(R Z2112 u97 97),Z3473⟩,⟨Z542,Z1349,(R u62 Z2339 62),Z3721⟩,⟨Z778,Z1529,Z2691,Z3933⟩,⟨(R u82 Z1000 82),Z1855,(R Z2989 u60 60),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4038 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,(R u34 Z1924 34),(R u62 Z3195 62)⟩,⟨⟨(R u72 Z401 72),Z4127,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1223,Z2170,Z3560⟩,⟨Z620,Z1430,(R u63 Z2399 63),Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1653 u95 95),(R u62 Z2761 62),Z3956⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4057,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u18 Z1089 18),(R Z1982 u55 55),Z3321⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2253,Z3614⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),(R Z2537 u97 97),Z3854⟩,⟨Z924,(R u98 Z1742 98),Z2878,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3445⟩,⟨Z518,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨Z720,Z1503,(R (R Z2619 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z967,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨Z317,(R Z4109 u103 103),Z317,Z317⟩,Z1191,(R u34 Z2119 34),Z3493⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),Z2344,Z3733⟩,⟨Z784,Z1540,Z2700,Z3937⟩,⟨(R u82 Z1011 82),Z1872,(R Z3017 u126 126),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R u98 Z1942 98),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R u72 Z405 72),(R Z4131 u60 60),(R u72 Z405 72),(R u72 Z405 72)⟩,(R u72 Z1227 72),(R Z2193 u59 59),Z3578⟩,⟨Z630,Z1437,Z2448,Z3806⟩,⟨(R u82 Z901 82),(R (R Z1657 u95 95) u128 128),(R u62 Z2773 62),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,(R u82 Z1113 82),Z2013,Z3328⟩,⟨⟨(R u65 Z450 65),(R Z4149 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2265,Z3620⟩,⟨Z694,Z1478,(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z936,Z1752,(R Z2884 u55 55),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4085 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,Z2083,Z3456⟩,⟨Z525,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨Z726,(R u62 Z1510 62),Z2647,Z3923⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R u123 Z2952 123),Z4002⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4114,(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1205 u8 8),(R u34 Z2131 34),Z3505⟩,⟨Z594,Z1395,Z2364,Z3756⟩,⟨Z796,Z1606,(R (R Z2724 u55 55) u61 61),Z3942⟩,⟨Z1025,Z1886,(R u127 (R u123 Z3051 123) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1072,(R u98 Z1949 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u1 Z420 1),(R Z4136 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,Z2223,Z3585⟩,⟨Z634,Z1441,Z2458,Z3826⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2795,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),Z2025,Z3339⟩,⟨⟨(R Z483 u2 2),Z4155,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1285,Z2276,Z3637⟩,⟨Z703,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3880⟩,⟨Z948,Z1765,(R (R Z2909 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4097,(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R Z1179 u95 95) u119 119),Z2097,Z3463⟩,⟨Z531,Z1337,(R u62 Z2332 62),Z3704⟩,⟨(R Z748 u31 31),(R u62 Z1516 62),(R Z2673 u60 60),Z3929⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),(R Z2963 u125 125),Z4008⟩⟩,⟨⟨⟨(R u72 Z382 72),Z4118,(R u72 Z382 72),(R u72 Z382 72)⟩,Z1212,(R u98 Z2145 98),Z3525⟩,⟨Z607,Z1402,(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨(R u72 Z817 72),(R Z1628 u31 31),(R (R Z2747 u119 119) u125 125),Z3946⟩,⟨Z1038,Z1905,(R u127 (R u123 Z3061 123) 127),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
