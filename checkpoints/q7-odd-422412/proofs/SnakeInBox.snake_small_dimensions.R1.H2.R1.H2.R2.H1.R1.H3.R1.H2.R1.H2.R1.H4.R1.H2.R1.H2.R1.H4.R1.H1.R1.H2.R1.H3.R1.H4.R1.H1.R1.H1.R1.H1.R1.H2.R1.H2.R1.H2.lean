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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 1679561) (lf 59930565173323)) (node (node (lf 43433863536647) (lf 11677319203) (lf 43433863536647) (lf 43433863536647)) (lf 8707709976289488486540) (lf 14832738507) (lf 7852679253)) (node (node (lf 118207768879251) (lf 133053390143546) (lf 118207768879251) (lf 118207768879251)) (lf 8929043885775664726162) (lf 16443482325) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 133057014022256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 32439015923739) (lf 121510263619740) (lf 3490127))) (node (node (node (lf 4765048839) (lf 102264782405656) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 98531217785703672605851654) (lf 7584194667)) (node (node (lf 936836692953890952) (lf 1335392) (lf 936836692953890952) (lf 936836692953890952)) (lf 1450033) (lf 12322848423588720590862) (lf 7852597305)) (node (node (lf 6789122479188201341064) (lf 1876035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443220149) (lf 53332287348809) (lf 3440943)) (node (lf 53330676293663) (lf 35738222026781) (lf 12986944728738600517664) (lf 3391835))) (node (node (node (lf 1006739467) (lf 95667980976156) (lf 1006739467) (lf 1006739467)) (lf 90068884532266470469812234) (lf 13490512009) (lf 62129722695729)) (node (node (lf 14161191059) (lf 117659421818926) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 50033618231379) (lf 3162371)) (node (node (lf 50031738707987) (lf 14362124374) (lf 50031738707987) (lf 50031738707987)) (lf 12282290327) (lf 51133398278219) (lf 3211577)) (node (lf 1466531) (lf 103916399599773) (lf 1876195) (lf 3457383))) (node (node (node (lf 13624369291) (lf 1335326) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 120410282221707) (lf 64329148555347)) (node (node (lf 1237015) (lf 12214640694) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 1089988771796639890) (lf 3244303)) (node (node (lf 51131384569883) (lf 15704342624) (lf 51131384569883) (lf 51131384569883)) (lf 4362543129) (lf 53332555817037) (lf 3195205)) (node (lf 56628003282983) (lf 106115557105825) (lf 1044962122311188646) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1876181) (lf 1630362445917470794)) (node (node (lf 11745222791) (lf 12482723875) (lf 11745222791) (lf 11745222791)) (lf 26941189316623) (lf 15906513101) (lf 958549)) (node (node (lf 963853893275631750) (lf 119859653066816) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094074931) (lf 48934106587159) (lf 3309861)) (node (lf 18144022421519) (lf 1414162721943142426) (lf 6510338079) (lf 3260753))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 117661167575174) (lf 7584194637)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 62127843434573) (lf 206715971502136)) (node (node (lf 7969822190145161576584) (lf 16241279043) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772698647) (lf 5973401625) (lf 3211569)) (node (lf 10625756967207516209176) (lf 4094124061) (lf 63229100089443) (lf 3375457))) (node (node (node (lf 5033287691) (lf 10469531676) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 14564270217) (lf 1657386792527921200)) (node (node (lf 12013756563) (lf 15369355310) (lf 12013756563) (lf 12013756563)) (lf 12953460909) (lf 50033618214931) (lf 3260675)) (node (node (lf 102814874558603) (lf 131955757547606) (lf 102814874558603) (lf 102814874558603)) (lf 31339772813337) (lf 12765570287955624935450) (lf 3506491)) (node (lf 1384611) (lf 851282596235411612) (lf 1892455) (lf 3211625))) (node (node (node (lf 10537246859) (lf 12885426206) (lf 10537246859) (lf 10537246859)) (lf 7315267629) (lf 128656552321162) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 6241820755) (lf 3490073)) (node (node (lf 86322065875085) (lf 15436914790) (lf 86322065875085) (lf 86322065875085)) (lf 101717107974297) (lf 6241869901) (lf 3342661)) (node (lf 56628003266567) (lf 106115490054304) (lf 62129454243881) (lf 3424627)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 7046766631) (lf 56630151028807) (lf 130307900137643)) (node (node (lf 14026924173) (lf 1335363) (lf 14026924173) (lf 14026924173)) (lf 1360113478899384334) (lf 8707854109071898132620) (lf 1990887)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 12617996333166656897046) (lf 3260711)) (node (lf 10551960966121102950414) (lf 103366643826858) (lf 6376054863) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 15369175064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026571307) (lf 5973286983) (lf 132507057873069)) (node (node (lf 3422740499) (lf 16107044899) (lf 3422740499) (lf 3422740499)) (lf 11215908654132681343016) (lf 62128917192781) (lf 7852630077)) (node (node (lf 17044376608779) (lf 827470) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501730326) (lf 6510288969) (lf 3309875)) (node (lf 12953329817) (lf 4362575901) (lf 1053968771944571042) (lf 3514795))) (node (node (node (lf 9597722763) (lf 10469769244) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 58829979623499) (lf 132507057660081)) (node (node (lf 46732801187861) (lf 133052584837166) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 102158438002440724053245970) (lf 3350935)) (node (node (lf 120409073868939) (lf 15369715802) (lf 120409073868939) (lf 120409073868939)) (lf 4362543159) (lf 120960977617098) (lf 3350935)) (node (lf 1482921) (lf 35738222010401) (lf 56631493189671) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 14630469662) (lf 112711552966797) (lf 112711552966797)) (lf 12684992683) (lf 6241755211) (lf 16443662515)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 102816485367955) (lf 7852499029) (lf 3522845)) (node (node (lf 121506572230797) (lf 16108003440) (lf 121506572230797) (lf 121506572230797)) (lf 106115288703129) (lf 6510321741) (lf 3162443)) (node (lf 88859811120682653817520134) (lf 581699) (lf 7584161833) (lf 3408249)))) (node (node (node (node (lf 2617368583) (lf 10200834072) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 47834057990151) (lf 1062978719843958954)) (node (node (lf 14026907785) (lf 14362632278) (lf 14026907785) (lf 14026907785)) (lf 96768768688294) (lf 43435743043599) (lf 1892535)) (node (node (lf 101715094462601) (lf 639043) (lf 101715094462601) (lf 101715094462601)) (lf 12685090997) (lf 972895731106496662) (lf 3244331)) (node (lf 35736342749213) (lf 102816283967642) (lf 53332555800609) (lf 3473751))) (node (node (node (lf 11342651529) (lf 133051108442136) (lf 11342651529) (lf 11342651529)) (lf 58827026554891) (lf 7047159881) (lf 1067481769849749676)) (node (node (lf 5570453523) (lf 100067235512366) (lf 5570453523) (lf 5570453523)) (lf 11879702701) (lf 16174948557) (lf 208914994790460)) (node (node (lf 50029859659795) (lf 16107044942) (lf 50029859659795) (lf 50029859659795)) (lf 101717107859607) (lf 119311441764505) (lf 3424567)) (node (lf 417827) (lf 106115557187765) (lf 827491) (lf 3309923))) (node (node (node (lf 10403045515) (lf 128653330300956) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 58829979607051) (lf 132506990543024)) (node (node (lf 99516339658901) (lf 12214452278) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 133605361377491) (lf 3547567)) (node (node (lf 981886983751221386) (lf 133055537627226) (lf 981886983751221386) (lf 981886983751221386)) (lf 35737953542169) (lf 990912328639266970) (lf 3506497)) (node (lf 1876149) (lf 1441187618913452064) (lf 1612345298024710182) (lf 3285391))) (node (node (node (lf 43432789794827) (lf 15435874334) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 5436448781) (lf 133605898215603)) (node (node (lf 47832446984199) (lf 15369453626) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 14295916693) (lf 3473695)) (node (node (lf 121508719730829) (lf 131956831289446) (lf 121508719730829) (lf 121508719730829)) (lf 1531963) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 100616656707719) (lf 630857) (lf 132506789159081) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3416479) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 1745097) (lf 59930565173291)) (node (node (lf 43433863667727) (lf 11678277678) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 15906480331) (lf 7852679221)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (lf 8929061901273685835922) (lf 14832803989) (lf 3195173)) (node (lf 8117414157133615890572) (lf 1414163272303001642) (lf 6510338139) (lf 3539279))) (node (node (node (lf 9597689991) (lf 105563317338136) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 98531217821732469624815622) (lf 62129722712109)) (node (node (lf 936845490254889100) (lf 1876003) (lf 936845490254889100) (lf 936845490254889100)) (lf 35737416622125) (lf 12322848423038629232654) (lf 7852466233)) (node (node (lf 7969714099905612644488) (lf 15435874371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9002857885867424759956) (lf 6510288983) (lf 3457327)) (node (lf 53328528777241) (lf 4362575931) (lf 12986944728738600452128) (lf 3490139))) (node (node (node (lf 2885787659) (lf 100066027552796) (lf 2885787659) (lf 2885787659)) (lf 102816082665643) (lf 14564335817) (lf 62129722499121)) (node (node (lf 10403111059) (lf 119858445107246) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 63227757764691) (lf 3187075)) (node (node (lf 85232590957988797898440714) (lf 15369683030) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 828762948696850582) (lf 51133398212635) (lf 3326265)) (node (lf 1859747) (lf 106115557138589) (lf 1908965) (lf 3506535))) (node (node (node (lf 13624500363) (lf 11677319198) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 129206375243915) (lf 64329148424243)) (node (node (lf 17044108140563) (lf 15369420854) (lf 17044108140563) (lf 17044108140563)) (lf 63225610002451) (lf 1089990970819895442) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 16107044960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825541145) (lf 6510321755) (lf 3227973)) (node (lf 56628540153895) (lf 106115288670369) (lf 1908841) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 125358554317000) (lf 1630362445917470762)) (node (node (lf 95667109314694) (lf 12483584058) (lf 95667109314694) (lf 95667109314694)) (lf 25841409253391) (lf 14027432077) (lf 958517)) (node (node (lf 963870385950048390) (lf 12885688384) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094107701) (lf 48934106488855) (lf 3326245)) (node (lf 17044242358287) (lf 103916399648939) (lf 6376087639) (lf 3342673))) (node (node (node (lf 13355835527) (lf 119856968712216) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 126457260597382) (lf 7584194605)) (node (node (lf 1543675923) (lf 15436374118) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 53331750412361) (lf 206715971371064)) (node (node (lf 7969822190145161560200) (lf 14362001486) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30239992635415) (lf 6510288981) (lf 3244337)) (node (lf 10805813401) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3408225))) (node (node (node (lf 2885902347) (lf 10469621788) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 8560262142083443769480) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 126455514972206) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 63227757748243) (lf 3285391)) (node (node (lf 120407060603019) (lf 133055269191766) (lf 120407060603019) (lf 120407060603019)) (lf 3825655861) (lf 12765570287405265141786) (lf 3522875)) (node (lf 1417379) (lf 864795044384964764) (lf 57731273482311) (lf 3309929))) (node (node (node (lf 112711552835723) (lf 548894) (lf 112711552835723) (lf 112711552835723)) (lf 7315365933) (lf 1053962173263995018) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 133053121708086) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 7852433491) (lf 3244315)) (node (node (lf 103914386186389) (lf 15704342629) (lf 103914386186389) (lf 103914386186389)) (lf 106115288719529) (lf 6241869853) (lf 3162439)) (node (lf 56628540137479) (lf 106115489988768) (lf 7047274569) (lf 3506547)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 43435608825863) (lf 129207851638955)) (node (node (lf 14027071631) (lf 639011) (lf 14027071631) (lf 14027071631)) (lf 1360112928808026126) (lf 44535523139655) (lf 1990871)) (node (node (lf 84628054252200188107210760) (lf 128655746220096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622771) (lf 12617996333166656798742) (lf 3309863)) (node (lf 10551960965571011592206) (lf 103366643826842) (lf 6376054815) (lf 3342675))) (node (node (node (lf 10268778631) (lf 126454038577176) (lf 10268778631) (lf 10268778631)) (lf 58827831877675) (lf 7047028807) (lf 132507057627309)) (node (node (lf 5570224147) (lf 16107462768) (lf 5570224147) (lf 5570224147)) (lf 11216124826914795126824) (lf 62128917192777) (lf 7852499005)) (node (node (lf 32437673631771) (lf 1876046) (lf 32437673631771) (lf 32437673631771)) (lf 1396146124410372118) (lf 53332287234073) (lf 3326259)) (node (lf 1335331) (lf 4094074909) (lf 1089997568963535010) (lf 3539297))) (node (node (node (lf 10403029131) (lf 10469810204) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 58829979639883) (lf 132506990739664)) (node (node (lf 10182981059645284720658) (lf 102266795671606) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16174686377) (lf 102158438020455122562727954) (lf 3449251)) (node (node (lf 981870491076804746) (lf 126458467762266) (lf 981870491076804746) (lf 981870491076804746)) (lf 31339772715033) (lf 990912328639266970) (lf 3375425)) (node (lf 1876137) (lf 35738221944865) (lf 1612345848116297798) (lf 3457387))) (node (node (node (lf 918828892453707914) (lf 786462) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 7315497035) (lf 16309313747)) (node (node (lf 30238650327047) (lf 119859250413626) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 7852433429) (lf 3359007)) (node (node (lf 121508719763613) (lf 16241279077) (lf 121508719763613) (lf 121508719763613)) (lf 106115288604825) (lf 53332555702301) (lf 3195211)) (node (lf 100617059377319) (lf 614467) (lf 108807456308923179341512744) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 56630151012359) (lf 129758144315562)) (node (node (lf 14027202701) (lf 14630469667) (lf 14027202701) (lf 14027202701)) (lf 96768768688270) (lf 12322848423588720623686) (lf 1761463)) (node (node (lf 119309428007063) (lf 14362001475) (lf 119309428007063) (lf 119309428007063)) (lf 12416622741) (lf 1777753) (lf 3309867)) (node (lf 53328528793629) (lf 1548349) (lf 53332555735073) (lf 3490135))) (node (node (node (lf 13490135177) (lf 10469228572) (lf 13490135177) (lf 13490135177)) (lf 58827831861259) (lf 99135754527527676485877768) (lf 1080994217999302828)) (node (node (lf 10134659219) (lf 105564793733166) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 16174948553) (lf 208914994659388)) (node (node (lf 32437673615371) (lf 16241279054) (lf 32437673615371) (lf 32437673615371)) (lf 100617327796375) (lf 119311441666201) (lf 3473719)) (node (lf 811043) (lf 106115557187757) (lf 860261) (lf 3342691))) (node (node (node (lf 11476787339) (lf 131951865233436) (lf 11476787339) (lf 11476787339)) (lf 8633913991695749628042) (lf 99739700883462732043010058) (lf 132506722107568)) (node (node (lf 117108525703317) (lf 117659958689846) (lf 117108525703317) (lf 117108525703317)) (lf 63225610018867) (lf 120410953375891) (lf 3383707)) (node (node (lf 1286173) (lf 827488) (lf 1286173) (lf 1286173)) (lf 4362543157) (lf 120410617757850) (lf 3522881)) (node (lf 1026919682631073954) (lf 1441187618913386528) (lf 128108608643239) (lf 3375473))) (node (node (node (lf 43433863536651) (lf 15704342558) (lf 43433863536651) (lf 43433863536651)) (lf 12684992653) (lf 7315628109) (lf 1099011914909499570)) (node (node (lf 84022336846697872777953286) (lf 126456320278586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 133603213598867) (lf 14832836821) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 133056342933606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064487979) (lf 121510733455517) (lf 3359055)) (node (lf 127005875314855) (lf 696397) (lf 1080992019110461640) (lf 3187075))))) (node (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 1876169) (lf 59930564976683)) (node (node (lf 9961593105863866925062) (lf 12214255651) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 26941189349415) (lf 13758980237) (lf 7852679253)) (node (node (lf 118207768879239) (lf 12885540928) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 1761367) (lf 3227941)) (node (lf 18144022454295) (lf 1414163272303001626) (lf 6510338135) (lf 3211601))) (node (node (node (lf 10134560903) (lf 10201096216) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 127008023060679) (lf 7315742797)) (node (node (lf 936845490254889096) (lf 1335397) (lf 936845490254889096) (lf 936845490254889096)) (lf 62125695688749) (lf 1712209) (lf 7047159865)) (node (node (lf 7969822190145161576596) (lf 15704342595) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 53332287348761) (lf 3522863)) (node (lf 53330676293661) (lf 4094124085) (lf 12986944728738332016672) (lf 3244381))) (node (node (node (lf 1812062219) (lf 102265050841116) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 15638077641) (lf 62129454063665)) (node (node (lf 12013723795) (lf 11677728814) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 63228026200147) (lf 3195139)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 12765570287955625001034) (lf 3359035)) (node (lf 434221) (lf 106115557073053) (lf 1941733) (lf 3539303))) (node (node (node (lf 7453250302387237781643) (lf 12214255646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 129207314768011) (lf 63228563054643)) (node (node (lf 17044108140551) (lf 126456051843126) (lf 17044108140551) (lf 17044108140551)) (lf 63225878437907) (lf 1744981) (lf 3211543)) (node (node (lf 85837127663781805736280076) (lf 16241279072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94298575369917379513745432) (lf 53332555816989) (lf 3260741)) (node (lf 30239724199943) (lf 869298094524989600) (lf 7584161895) (lf 3359091)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 1630279) (lf 1630362445917274154)) (node (node (lf 9597722761) (lf 12885426211) (lf 9597722761) (lf 9597722761)) (lf 1360113478899417126) (lf 15906611405) (lf 134706416615636)) (node (node (lf 1253401) (lf 12885729344) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 47834326425623) (lf 3162407)) (node (lf 10551960966121102983190) (lf 103916399583387) (lf 6376087631) (lf 3162451))) (node (node (node (lf 11208417415) (lf 10201333784) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 1646665) (lf 110016382146554406048989228)) (node (node (lf 1812111379) (lf 15704342563) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 62127843434569) (lf 206715166064696)) (node (node (lf 1269787) (lf 14630469710) (lf 1269787) (lf 1269787)) (lf 1396146674501828646) (lf 53332287332377) (lf 3162419)) (node (lf 106113677893785) (lf 4362575925) (lf 106994141352965631956762658) (lf 3440993))) (node (node (node (lf 5033385995) (lf 117658213859356) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 1663051) (lf 1657386792259289136)) (node (node (lf 14161436819) (lf 128654538260526) (lf 14161436819) (lf 14161436819)) (lf 16174686381) (lf 63228026183699) (lf 3293443)) (node (node (lf 120409073885339) (lf 14630518874) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 121510733439131) (lf 3244349)) (node (lf 1482915) (lf 1581121) (lf 57731273482279) (lf 3342697))) (node (node (node (lf 11611119757) (lf 639006) (lf 11611119757) (lf 11611119757)) (lf 7315234829) (lf 128657491845258) (lf 1666395090623021106)) (node (node (lf 30238650327059) (lf 105565599039546) (lf 30238650327059) (lf 30238650327059)) (lf 102816619602099) (lf 6241853525) (lf 3375389)) (node (node (lf 121506572230805) (lf 15705350250) (lf 121506572230805) (lf 121506572230805)) (lf 106115288719513) (lf 6510321749) (lf 3211591)) (node (lf 88858040197222780681601030) (lf 106115221553312) (lf 7047274537) (lf 3252619)))) (node (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 3288670217) (lf 56630687899719) (lf 129758144512202)) (node (node (lf 14027202703) (lf 1335374) (lf 14027202703) (lf 14027202703)) (lf 97318524510375) (lf 44535523139599) (lf 1990839)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (lf 12685058227) (lf 12617996332616565440534) (lf 3326247)) (node (lf 1318945) (lf 103366643761306) (lf 6375989279) (lf 3359063))) (node (node (node (lf 11342520455) (lf 128653061865496) (lf 11342520455) (lf 11342520455)) (lf 32438747488267) (lf 5973352521) (lf 1080994218402152652)) (node (node (lf 3422773267) (lf 16241279011) (lf 3422773267) (lf 3422773267)) (lf 11216124835161333661736) (lf 12396716465226540220488) (lf 7315628093)) (node (node (lf 50029859676187) (lf 15435874382) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957911) (lf 6510288921) (lf 3359031)) (node (lf 319523) (lf 4094009373) (lf 1089999767986790562) (lf 3162467))) (node (node (node (lf 11476770955) (lf 15369207836) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 50033081278475) (lf 132506990739632)) (node (node (lf 86321931657363) (lf 105565330604086) (lf 86321931657363) (lf 86321931657363)) (lf 16174817457) (lf 118211795902611) (lf 3482023)) (node (node (lf 981886983818403986) (lf 128657491050586) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825655849) (lf 120960977617050) (lf 3408193)) (node (lf 1482925) (lf 35737953509409) (lf 1612345848116297766) (lf 3244397))) (node (node (node (lf 1171471) (lf 827422) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 6241787981) (lf 16309313715)) (node (node (lf 47830836371463) (lf 12483035194) (lf 47830836371463) (lf 47830836371463)) (lf 102816619585683) (lf 14564368595) (lf 3408159)) (node (node (lf 103914386137229) (lf 16242221170) (lf 103914386137229) (lf 103914386137229)) (lf 864792845495992488) (lf 6510321693) (lf 3244363)) (node (lf 96218610196615) (lf 680003) (lf 132506789404873) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 95667712540696) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 56630687883271) (lf 129207784521898)) (node (node (lf 14027202721) (lf 14631067738) (lf 14027202721) (lf 14027202721)) (lf 96768768655502) (lf 100948774286038799349235726) (lf 133056343752886)) (node (node (lf 101715094446217) (lf 14630469699) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 53332287348821) (lf 3326251)) (node (lf 35736342749209) (lf 35738222026805) (lf 53332287299617) (lf 3539287))) (node (node (node (lf 13490266249) (lf 10469269532) (lf 13490266249) (lf 13490266249)) (lf 90067113590792198824411146) (lf 14027399367) (lf 1974385)) (node (node (lf 10403094675) (lf 11677491246) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 131955422757064) (lf 208914457788476)) (node (node (lf 50029859659787) (lf 119861129461846) (lf 50029859659787) (lf 50029859659787)) (lf 12282388647) (lf 119311374647496) (lf 3506487)) (node (lf 1368227) (lf 106115557187741) (lf 893029) (lf 3359079))) (node (node (node (lf 13624270987) (lf 133051376877596) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 99740291233316286277107722) (lf 1085497268139327664)) (node (node (lf 954862087250813074) (lf 119858981978166) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878454323) (lf 133605361344659) (lf 3178765)) (node (node (lf 33537319477275) (lf 1876064) (lf 33537319477275) (lf 33537319477275)) (lf 3825639449) (lf 1810525) (lf 3547567)) (node (lf 1368103) (lf 1441187618644951072) (lf 15638257831) (lf 3441009))) (node (node (node (lf 25840603750407) (lf 16107044894) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 7315496973) (lf 2007157)) (node (node (lf 84023517546404981246148614) (lf 128655343566906) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6863008549520194945170) (lf 16443449557) (lf 3522847)) (node (node (lf 8117288054694580748428) (lf 131957099724906) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064487963) (lf 121510733389981) (lf 3440975)) (node (lf 100617059360903) (lf 827477) (lf 1049465172316979368) (lf 3219847))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1745101) (lf 58830516477995)) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (lf 26941189349391) (lf 14832771277) (lf 7852679221)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 3825639475) (lf 48934106587207) (lf 3260709)) (node (lf 18144022454287) (lf 1414163272302936090) (lf 6510338127) (lf 3244369))) (node (node (node (lf 10134610055) (lf 10201186328) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 118210990497927) (lf 7315742765)) (node (node (lf 936845490254872712) (lf 1876131) (lf 936845490254872712) (lf 936845490254872712)) (lf 35737416622121) (lf 53331750412365) (lf 206715971502168)) (node (node (lf 7969822186296669536392) (lf 16107044931) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772796951) (lf 5973401673) (lf 3178801)) (node (lf 53330676293657) (lf 4094124077) (lf 1859683) (lf 3318163))) (node (node (node (lf 2885804043) (lf 105563585773596) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 15638143177) (lf 1657386792527921232)) (node (node (lf 14161207443) (lf 11677769774) (lf 14161207443) (lf 14161207443)) (lf 16174686383) (lf 63228026216531) (lf 3227907)) (node (node (lf 120407060603027) (lf 128657222615126) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 12765570287955625000986) (lf 3391803)) (node (lf 10773348927599370633250) (lf 864795044787683500) (lf 2007269) (lf 3178857))) (node (node (node (lf 1207006484530044938) (lf 12482723870) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 3288702989) (lf 119860459298954) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 128655075131446) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 5973385299) (lf 3277079)) (node (node (lf 85837127663781805736230924) (lf 15435874405) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288719541) (lf 6241869909) (lf 3293509)) (node (lf 56628540203047) (lf 106115490054320) (lf 62129454243913) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 2751782921) (lf 47834058006599) (lf 1630361895557480490)) (node (node (lf 11879440525) (lf 12886237248) (lf 11879440525) (lf 11879440525)) (lf 1360113478899417102) (lf 15906480269) (lf 134705476960436)) (node (node (lf 48932092846103) (lf 15369502784) (lf 48932092846103) (lf 48932092846103)) (lf 4094074901) (lf 12617996333166656897094) (lf 3211559)) (node (lf 10551960966121102983182) (lf 102816351084699) (lf 6376087583) (lf 3277139))) (node (node (node (lf 13355901063) (lf 10201374744) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 5436416071) (lf 132507057873101)) (node (node (lf 1812127763) (lf 15704809578) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 62128917192783) (lf 7852630109)) (node (node (lf 17044376608787) (lf 786510) (lf 17044376608787) (lf 17044376608787)) (lf 1396146674501828630) (lf 5973385241) (lf 3277107)) (node (lf 12953329821) (lf 4362575917) (lf 106994141370980030466244642) (lf 3490145))) (node (node (node (lf 5033517067) (lf 119857237147676) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 50033081294923) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 131953073193006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460905) (lf 102157552558725185994768402) (lf 3326211)) (node (node (lf 120409073868947) (lf 14630559834) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 121510733373595) (lf 3326269)) (node (lf 1417385) (lf 35738222010417) (lf 57731273252903) (lf 3359083))) (node (node (node (lf 13758603405) (lf 14362001438) (lf 13758603405) (lf 13758603405)) (lf 11879686315) (lf 5436448843) (lf 16443662547)) (node (node (lf 47830836371475) (lf 12482887738) (lf 47830836371475) (lf 47830836371475)) (lf 100617462112403) (lf 7852466261) (lf 3490077)) (node (node (lf 103914386186381) (lf 16107044965) (lf 103914386186381) (lf 103914386186381)) (lf 101717107875993) (lf 53332555767837) (lf 3424585)) (node (lf 88859811084653856798556166) (lf 869298094524989600) (lf 7584161865) (lf 3375481)))) (node (node (node (node (lf 1543626759) (lf 10200793112) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 56630687948871) (lf 129758144512170)) (node (node (lf 11879424137) (lf 14362001443) (lf 11879424137) (lf 11879424137)) (lf 792729753094504590) (lf 44535523106831) (lf 1892567)) (node (node (lf 101715094462613) (lf 133053792796736) (lf 101715094462613) (lf 101715094462613)) (lf 12148170901) (lf 14564384979) (lf 3162411)) (node (lf 18144022470681) (lf 846779546229620890) (lf 53332555800657) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 58827831894059) (lf 7047094345) (lf 1080994218402152620)) (node (node (lf 5570256915) (lf 16241680498) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 12396716473473078755400) (lf 208914994790492)) (node (node (lf 32437673615379) (lf 15704342606) (lf 32437673615379) (lf 32437673615379)) (lf 12416639155) (lf 5973286937) (lf 3408183)) (node (lf 352291) (lf 95507501207548606221221916) (lf 1876069) (lf 3228003))) (node (node (node (lf 13624254603) (lf 126454307012636) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 58829174300683) (lf 1085497268139327664)) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 120410819158163) (lf 3514795)) (node (node (lf 981886983818403978) (lf 131956025983066) (lf 981886983818403978) (lf 981886983818403978)) (lf 3825655833) (lf 120960977551514) (lf 3440961)) (node (lf 1876141) (lf 1441187618913452080) (lf 1612345848116068390) (lf 3309933))) (node (node (node (lf 25840603750411) (lf 1875998) (lf 25840603750411) (lf 25840603750411)) (lf 12685025453) (lf 7315529805) (lf 16309182643)) (node (node (lf 47832447049751) (lf 12483076154) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 14832804051) (lf 3440927)) (node (node (lf 121508719730837) (lf 128658296356966) (lf 121508719730837) (lf 121508719730837)) (lf 833265998702641304) (lf 6241820701) (lf 3293515)) (node (lf 127005338443943) (lf 811075) (lf 132506789404841) (lf 3506553)))) (node (node (node (node (lf 4764917767) (lf 100065759117336) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 792721504878035080) (lf 786467) (lf 792721504878035080) (lf 792721504878035080)) (lf 96218677297294) (lf 12322848423588720623630) (lf 7852597337)) (node (node (lf 119307280490633) (lf 786499) (lf 119307280490633) (lf 119307280490633)) (lf 12685058197) (lf 5973401685) (lf 3359023)) (node (lf 53328528793625) (lf 35738222026797) (lf 12986944728738600517712) (lf 3359067))) (node (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 14564270279) (lf 62129722695761)) (node (node (lf 12013707411) (lf 11677581358) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 1728595) (lf 3129438)) (node (node (lf 50031738740763) (lf 14362083414) (lf 50031738740763) (lf 50031738740763)) (lf 12282388631) (lf 1794139) (lf 3522871)) (node (lf 1400995) (lf 103916399665309) (lf 958565) (lf 3424615))) (node (node (node (lf 11476885643) (lf 286750) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 129207314784459) (lf 1990771)) (node (node (lf 954862087519248530) (lf 12214599734) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284424723) (lf 981902380739747986) (lf 3244301)) (node (node (lf 51129505521691) (lf 15435874400) (lf 51129505521691) (lf 51129505521691)) (lf 4362543145) (lf 53332555817045) (lf 3178821)) (node (lf 30239724216359) (lf 106115557171361) (lf 15504007335) (lf 3457393))) (node (node (node (lf 43432789794823) (lf 16241279006) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 14027432139) (lf 958579)) (node (node (lf 100615582834835) (lf 131953878499386) (lf 100615582834835) (lf 100615582834835)) (lf 8929061901273753084066) (lf 14564368533) (lf 3277089)) (node (node (lf 8117414157133615939732) (lf 133056611369066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064422427) (lf 121510666338508) (lf 3457359)) (node (lf 127005875364007) (lf 11953940565911115726914) (lf 1925227) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x260e25785870935 0x26161f883f70ba5 0x261e0da81bb0ba9 0x1ef24c4c4430815) (w 0x202437947bd9012 0x1c824c5c7530de7 0x17944af47218fea 0x263e29a8832931b)) (q (w 0x20243a949918bca 0x258c29a88369327 0x1d6e36c875a932b 0x263c4af499787ba) (w 0xf7436b8758931f 0x1fd43f949998df6 0x1f724cec7571337 0x23d23eec7f30fea))) (q (q (w 0x14ec205499f827e 0x1c7e404871e9343 0x1fce3f987f50f59 0x16924d1c6ab0b4a) (w 0x1a9a4d2c1a10b12 0x4fc47d49a78bca 0x1bcc3d449a992a6 0x1afa4d6c1911357)) (q (w 0x1fba36dc6db100e 0x20243d449af9012 0x26ce40488069363 0x26de35f89b58f52) (w 0x20243a249b98b4a 0x26ee36a87c08e8b 0x26cc3f749bd8bb2 0x1aa24dfc6bf1367)))) (q (q (q (w 0x26bc39a49c18fde 0x270e23f8988935f 0x271640388090fb5 0xa7a4e3c6d90df9) (w 0x79c14649c9849a 0x273615583dc9397 0x204a4e7c8110d7d 0x1bf637e86bf0db2)) (q (w 0x274639187e10df1 0x219a4e9c3a110b5 0x24f24eac863049a 0x25324ebc5830b0a) (w 0x275e4eb893f0b16 0xa3a4ecc13f031d 0x1a9432649db846e 0x70417d801093bb))) (q (q (w 0x1cb63fd872c93bf 0x27860e382e90e02 0xf5a4f1c3510659 0xe9435c49e58746) (w 0x1f7432449e78d16 0x27a631085e50d5a 0x27ae0cf80e70321 0xe0c4f6c7450ea5)) (q (w 0x27be0d083a307b2 0x1d8a4f8c1ad1215 0x15e41ff87a50fda 0x200440187aa8af3) (w 0x27ce44c80108f4b 0x1eba4fac36f0241 0x27e63ac89f78f62 0xfb24fdc7e10efd))))) (q (q (q (q (w 0x1ec43c049fd85a2 0x1b4e36987388f03 0x1d524ffc9ab0b45 0x42500c8011006) (w 0x1e7a501c1470296 0x28163d4879f9012 0x1bd43a3c8030e8d 0x222c50188f2940f)) (q (w 0x227644e80109407 0x280c0a681450292 0x223e44780109407 0x42450c8a10021) (w 0x1b443b4488b9116 0x1afa504c70b07fe 0x14e44d0480d901a 0x282e0ff82989343))) (q (q (w 0x2312506c6d50e45 0x552507c8c10b0a 0x420aac1570016 0x202439a4157914e) (w 0x229e4d783308e6b 0x1d4a508c99d0d55 0x28561988a138e6a 0x1bec19886d70e79)) (q (w 0x1e5e3fa8796942f 0x286e2898a198dee 0x1fbc3cac8090f29 0x287e36986f6943b) (w 0x203a443c8870021 0x1c8e35f87230fc2 0x1b643924a218522 0x288e15b83ea8e4b)))) (q (q (q (w 0x2896483835111b5 0x289e46f852311b5 0x2002514c7950f51 0x1b5c37d4a2b9006) (w 0x237c1a8890a8df7 0x1b5c3d785a2945b 0xee415e81da8daf 0x23c44a188991182)) (q (w 0x1b2c3974a2f84ee 0x76a365c70705d6 0xffa383c9431132 0x1b4438548998ebe) (w 0x9bc1c846d1838e 0xf6a385c3bb07ce 0x92c4504a3193f2 0x93414c4a33918a))) (q (q (w 0x28de16283e6946b 0x1dea51cc7470e6d 0x200c3d0477b9012 0x28f64fd86f89477) (w 0xfaa390c7210e71 0x5dc06f4a3f8596 0x64206fc31f0a06 0x16544314a419436)) (q (w 0x131c4a94a43917e 0x264c4034a4592f6 0x245a4c9c6bf07b6 0x175a523c909098e) (w 0x26640c84a498bca 0x220e44180109333 0x21ea44ac8950021 0x293643f8a4b8b52)))))) (q (q (q (q (q (w 0x2532527c5a912c1 0x642528c851026a 0x80a529c29113a2 0x11142fe4203837a) (w 0xa7252ac6590caa 0x215a52bc1f3057a 0x296647d88790266 0x642408c7b11021)) (q (w 0xbb41c84a5b8dfa 0x102429e4a5d8772 0x111c32d4405880a 0x1b543ef4a5f8886) (w 0x298629188c08fbf 0x298e428856b1299 0x2996138827d0c35 0x299e2e284890c75))) (q (q (w 0xe1a3e7c8090f9d 0xdda534c3a9046e 0x24ba535c1cf03aa 0x1fa2536c8730b2a) (w 0x16c04f47e98fea 0x19544b1405580aa 0x1f9640487e494df 0x18e2404c61f0ca9)) (q (w 0x8a432d86550912 0x161c4364a7183a6 0xf62536ca6d0b12 0x79c4a94a739402) (w 0x1f3c3ff4a7591ba 0x1cde40187368f9f 0xf2253bc2290895 0x1fbc3564a798632)))) (q (q (q (w 0x29f62e2863894f7 0x29fe34b869312f5 0x29fc4a286911295 0xc4c18c839294ff) (w 0x1fc651587f09503 0x1b02390c7210525 0xc3808a838ff6 0x8c411c8a85838e)) (q (w 0x2a262f186a8950f 0x1f9a545c5350d55 0x8dc14947e79006 0x2a3e1cd86b8951b) (w 0x252a548c3511225 0x23aa549c8db0d2a 0x2a4e549869b0d26 0x1b0636186c10005))) (q (q (w 0x95c1dd826f07cd 0xd5c198425b84b6 0x2a5633f866a8d87 0x2a5e19889af0d59) (w 0xf6254cc26f04b1 0x6fc14f4a9b8736 0xf241f34a9d837a 0x2a7e0e781d105a2)) (q (w 0x2a8645c83511175 0x205a551c0630ab5 0x1b643a54aa586ae 0x1d2e1ab8a8a8db3) (w 0x16ca545c1e70bb1 0x1ada553c1c30b82 0x1b5439d4aa98aea 0x17c030861c8dab))))) (q (q (q (q (w 0x2aae30f86168e77 0x2592556c61f0d71 0x1872557c6930cfe 0xf72558c05b00ba) (w 0x1fcc3564ab386a2 0x2ade126829a956b 0xcb2112c2250251 0xd444344a399472)) (q (w 0x1a5434c85b29573 0x268408085189577 0x2afe0a78554957b 0xa6a3e9c7e10fa5) (w 0x812560c27104ee 0xa6c14f821b005a 0x1b5636a87c09587 0x18323e0c2e10709))) (q (q (w 0x200c3e84ac5846e 0x2b1e167809e8fa3 0xe0a564c2bf0539 0x187c3294acb8db2) (w 0x1e363fd878c959b 0x1fec3b84acf8ebe 0x2b4632d89148ee3 0xe62569c6210d79)) (q (w 0x18843254ad5845a 0x1efe3fa87be95af 0x102a453c8a70d51 0x89c2fe4ad989f6) (w 0x1e8256dc6530cb2 0x187448947378e6e 0x2b7629486aa8f43 0x244a56fc2d70731)))) (q (q (q (w 0x1f6a570c9110b52 0x1b541984ae38e6a 0x1f4c30646d58bae 0x206e40d801095cb) (w 0x2b9e1f6831907d5 0xffc0018a830ebd 0xb6416f8a848ebf 0xc86190868e9507)) (q (w 0xdda0e4c1c90021 0x2ba61f583e90446 0xe62575c4450815 0xeec1ca4aed85ee) (w 0x282650481c695df 0x102a2d8c5c10b61 0x168201ec1d3007a 0x1ec43f14a319462))) (q (q (w 0x1b2e36581c68fc7 0x13cc23e826d1411 0x1aec35e835b06be 0x1ffc1ec816302ca) (w 0x1552376c7530dda 0x632240c55b0902 0x1aaa578c59301d2 0x19fc4d9c6bf1366)) (q (w 0x2bd64db85a095e7 0x151457bca3b1015 0x160c2b18af98d7e 0x1a4c34b85b295f7) (w 0x151c39b832e8b67 0x1d7a39bc4c705c2 0x1bb257ec44f08aa 0x1bb60cc83b1026a))))))) (q (q (q (q (q (q (w 0x4cc5788a07070d 0xcbc50f819095ff 0x2c0e1d883d89603 0x18e2508ca1107b1) (w 0x18843044639891a 0x2c1e0d683e8960b 0x2c2626484c10ebd 0x2c2e2d083d10d55)) (q (w 0x1522586c1330319 0x2c2c35d4b0f8ac6 0x1682585c5230cfe 0x1eba502c547140a) (w 0x12cc32347af8fc6 0x1fd440645e78bce 0x63239cc32f0e72 0xb5445d46fd8dfa))) (q (q (w 0x2c4625786468fc7 0x286e07b8a1b0319 0x1692589c06900c9 0xb3c1f64b158956) (w 0x2c662ae8af4962f 0x1e6a58dc21b0405 0x144c408c6bf1022 0x2c7e40586be963b)) (q (w 0x2bd2590c57515e9 0xef45834b238ac6 0x2004401880a964b 0x1adc401c6bf1003) (w 0x1da63b483fe9017 0x218c58ec0f71639 0x2ca63ff86b8964f 0x167a500ca010d79)))) (q (q (q (w 0x1e6a403c8071362 0x200435e479b8f62 0x1b6440949b18d7e 0x2cb635f83891657) (w 0x1cfa597ca611189 0xd5c39c473f8eba 0x2cbc5934b3181d6 0x22fc20b8a0f1182)) (q (w 0x1a5434988b91182 0x2c9e0d38af4941f 0x1ae2599c3450d51 0x232a400c6bf1002) (w 0x1cfc1994a0f941e 0x283e3488a0e966b 0x63259bc1a110c5 0x271435f4b3981ee))) (q (q (w 0x2cee2f285d2938b 0xffa59ec195014d 0xcc05047638ec6 0x144c514859e967f) (w 0x1d9e3b383fe9453 0x1a9a5a0c58f0d7d 0x201c35f4b438fe6 0x2b3e56783fe900f)) (q (w 0x1e8a3f1c1a10fc5 0x5442ad47a38f62 0x2d1e0748862968b 0x1afa595cb2b0d7d) (w 0x1dfc3f0880f901e 0x1f8607b832e8eff 0x185c30a806308cd 0x2cae59583849693))))) (q (q (q (q (w 0x158c5a089b50b45 0x2d061cd83e6936b 0x2bde35f8af70a8d 0x126a5a5c3bd0725) (w 0x70c2d84b4d882e 0x81e0de82068b63 0x16d2346c5c70d19 0x70418045b58386)) (q (w 0x94e0df82528603 0x96212ac1bf04a9 0x6fc12b4259837e 0x8160de820484af) (w 0xbfa181c1c10605 0x70417e42ff8382 0x1a3e2e3868e85fb 0x18ea2fdc5c30bf5))) (q (q (w 0x171431a463b8b8a 0x18de2e286368c6b 0x2a622fec5c30bf9 0x70c55d4a99837e) (w 0xc8628083209577 0x8fa2d9c1c30b65 0x16ec2f9423f836e 0x108e1f884228be7)) (q (w 0x116a22ec3f308b9 0x6dc120445b87e6 0xbae0dc82ea8483 0xb9a174c1b905d1) (w 0x6d40f642e78372 0x18b62de862c83db 0x133a269c3f509a5 0xfd426844cf87ea)))) (q (q (q (w 0x8f60db823c89a3 0x7ba0f8c1b503e1 0xfc421041ef836a 0x107e1f8841e8843) (w 0x16aa2d6c1bb0b59 0x6ec2d745ab8376 0x27ae2c489ea8b5f 0x96a587c583161d)) (q (w 0x2a74561425b837e 0x27860dc89e0953b 0x2bf2543c1b7150d 0x160c5914ac387e6) (w 0x2c261fa8b0895fb 0x2812514c5851451 0x16244da4a058b06 0x1b363668002936b))) (q (q (w 0xa367c6cf0005 0x1b1c00146c58d8a 0xe36480028d8f 0x71a364c701038d) (w 0x1c140e347018e06 0x71e38481c68e07 0xffa382c76107fd 0x1dbc21d43ff8eca)) (q (w 0x1afe40986be8877 0x1ba221dc7f50875 0x1ec437746e98f62 0x1bc63ae86f08ddf) (w 0x1daa384c7fb0f69 0x1fec386475d8ff6 0x1c5e3fd87168e1b 0x1b123b0c7fd0ee5)))))) (q (q (q (q (q (w 0x1ff438046c58ffa 0x1c163fe87048e03 0x1b1a3b2c7ed0f6d 0x1fb438146c78fda) (w 0x1d8e3f687628e07 0x1e22388c7d90e21 0x1f64001476b8fb2 0xffe3ec83fe8007)) (q (w 0x1e423b7c7a70eed 0x1e9c36647738f4e 0x1d9e3d387668d9b 0x1c7238ac7510e29) (w 0x1d44399471d8ea2 0x1d0e3a887428e67 0x1b3a3a7c7510e9d 0x6f400846cf8ea2))) (q (q (w 0x7360e68010837b 0x420e1c1c30021 0x6fc00841b38366 0x7060e08010837f) (w 0x420e5c1cb0021 0x229400847519122 0x1e2643080108eef 0x423c8c8ab0021)) (q (w 0x22cc00847a7916e 0x1ed641f80108f63 0x76a008c8af0021 0x340ed40098012) (w 0x3e00781da801b 0x16aa0edc3f70b59 0xfdc2d745ab87ee 0x76e2dc81da8b5b)))) (q (q (q (w 0x16b22d5c5b90b55 0x17042da45ad8b72 0xc862e383208b5f 0x2bfa2dac5931671) (w 0x164c58e47b7832e 0x1cde2c587368fb3 0x1fb6293851f0ecd 0x152c28a818b0945)) (q (w 0x203c51d879713f6 0x2d323facb1f101a 0x17f432d47fb88a6 0x1ff653e8279039e) (w 0x192435c83cf0d51 0x1b6c3ef8a2b0fde 0x7021e7c80f163e 0x2822409c00d0012))) (q (q (w 0x17b4504483f886a 0x17c12b48618bd6 0xe4c13882569123 0x2c06588a58732) (w 0x22be36d87529157 0x1cc2459c9c50c95 0x287428848b78d9a 0x28f40c74a1d8d56)) (q (w 0x9e453e4a3d8946 0x203a57fc6530cb6 0x23344678b050fa6 0x3d407786ce963b) (w 0xebc3684b238322 0x1064207875e9673 0x2d3e51d8b1e969b 0x1e4a5a8c8af07b9))))) (q (q (q (q (w 0x244414b538d9e 0xb2c441c00d001e 0xfa41f5837306e2 0xd145a04b559192) (w 0x22ce31088b29683 0x4b45abc4bf0aa9 0x2b0a5adc51116b3 0x151c2a48b5d899a)) (q (w 0x149c3af4b5f8b1a 0x2d8e3ad83d896c3 0x28725b2c7ff0d75 0xd141f44a1d81d6) (w 0x22be45783d896cf 0x151433386010d6d 0x26c1f54b699456 0x18ea5b5c3bd0302))) (q (q (w 0x9945044b6d84ea 0x1ae44f385ef0be2 0x1f6c3ff86470c96 0x2dc601481bc96df) (w 0x2b0a50ec3571439 0x2dd620c8b73881e 0x2dde31687670fad 0x1f242f94b7984d6)) (q (w 0x18a45044b7b8e02 0xeec1f54b7d8c56 0x27143234b7f8596 0x2e0e31086469703) (w 0x151a5c2c6310ca9 0xe4a5c3c1350ad6 0x2c1a5c4c12d05ae 0xa841f54b8b86da)))) (q (q (q (w 0x220e4648882971b 0x2be25c7cacf09a1 0x6c2114af988a6 0x201e25788068847) (w 0x1a9c5c8c2190be5 0x61c4314b939366 0x27dc2a4849f0b46 0x2c7c4e78a3b0f02)) (q (w 0x69c1ec4b9588a6 0x193410986a8972f 0x17942d54b998be2 0xc2418586690d52) (w 0x1d9c3dc8b99038e 0x1adc35d862b0c52 0x28ac3ef85310a56 0x203c40387e91336))) (q (q (w 0x12bc33f880d163e 0x283e50788d09737 0x2e6c5cec6210d6d 0x2c7c51585630cfe) (w 0x2e7e44088bd118e 0x19541f785e31665 0x1f8e0d087e31176 0x2cce59b8b551175)) (q (w 0x187c1cd87e310c5 0x266c33f86b70d76 0x1f8e58f8a2b101a 0x1adc35d826b0c59) (w 0x1d8c3ea867f166f 0x231c3f185a3094e 0x2c7c51588cf117a 0x2d7a3f1c52b0a62)))))))) (q (q (q (q (q (q (q (w 0x4d437e818f002e 0x6540d5884110c6 0x18b25afc881118e 0x2a845444ba18faa) (w 0xe6c34d865316aa 0x19fc35b86bb0c3e 0x28ac406899b119e 0x1f8c5ca84a5163e)) (q (w 0x14ac29a881d16be 0x1bec5cf8a610a62 0x1f8e4e789f70f46 0x1a9c35b85e31599) (w 0x28ac406899b0cfe 0x27dc2cf84a5163e 0x2e7c46787e3139e 0x2a2616a83ea8fc7))) (q (q (w 0x2d223f1c5630fc5 0x12e42054acd8802 0x1964222865496bf 0x1f8e3f18a0e888b) (w 0x108e24f84230935 0x7b25cac2d50cb5 0x1ab410780150652 0x17ac21d84a10bae)) (q (w 0x231c38883ff0956 0x7b64cd87bf117a 0x22ec5838b471039 0xc2c3b381c7075e) (w 0xd1410c85eb0736 0x19fc57986a70d72 0x21040f6878f09a6 0x231c30f85750ae2)))) (q (q (q (w 0x28ac4cd8881117a 0x13a44e78781163e 0x1e5c28785130166 0x126a107c417101a) (w 0x194a21dc47508e2 0x129456d47118976 0x1b3a464c5c91192 0x128424d8049002e)) (q (w 0x2d1c38888c8968f 0x2984289850f0166 0x22f444088c1082e 0x1a9c2f185eb0ed2) (w 0x7b43c784d30cfe 0x13a4059820f0876 0x266c3c0850f0a26 0x105c40689cf0f2e))) (q (q (w 0x23043f188bd118e 0x2cc26941ed94c2 0x218a107c50f0a26 0x2d1c3c947118312) (w 0x143c28980b309a6 0x232c34888d090c7 0x20344cd8b929193 0x12825c9c7050f92)) (q (w 0x103c2d285130e22 0x15c433f8b930956 0x230445e88c71192 0x1e5c0f6863d14c2) (w 0x273c4fb8781101a 0x2b3c10741ed8ada 0x1a9c5c886aa8e23 0x220e1e188829723))))) (q (q (q (q (w 0x2e7e32582650d71 0x19a418381c70c56 0x17bc3b387b90b56 0x19fc5798b990d4e) (w 0x28ac406899b0fd2 0x2e8e40787df163e 0x2e9632386af0d4d 0x231c2ff8ba3141d)) (q (w 0xeda507c881117a 0x2dbc1ea830b04ca 0x2dbe33f8af30d72 0x97c0e389e70479) (w 0x76c58e860b08ae 0x2334310864b16de 0x220445e88c7141e 0x2c7c51587d10db6))) (q (q (w 0x1ee4467880f0fbe 0x1d9c38c874d0bca 0x2e942f885ef0ec6 0x231c2ba85710ada) (w 0x1f7c406899b117a 0x273c4fb85a5101e 0x29840f688cf095e 0x199c05c84ce83db)) (q (w 0x117c30a44578cd2 0x1a5c0f6462f8c5e 0x1ae413483da941f 0x2c761ad81c7075e) (w 0x6bc5d2c2d507d9 0x166c58e88bb174f 0x15d44208881118e 0x12422e4b1d868a)))) (q (q (q (w 0x16a45d4c4a10936 0x1e3458e84570b96 0x1d8c3b388990eea 0x19fc35385ed0bd6) (w 0x1d6c45e88c715e6 0x20344cd87e90d7e 0x273c3c08b1f1456 0x233c58ec56d0ae2)) (q (w 0x231c25584af1726 0x19fc2b68571117a 0x283c58e88ca9727 0x7b434988d10a0a) (w 0x2dbc3254a0f8fc6 0x2e8c3b186210e9a 0x283c46789a70bde 0x19fc3538b930b4a))) (q (q (w 0x15c42b6869311a2 0x220445e88c70aea 0x1b6c0f685050fc6 0x2c7c515880d1336) (w 0x203c3ef89cf13ee 0x283e34b88ca8e9b 0xb44165888316a9 0x1a6c55081ad07da)) (q (w 0x2ea42e586a9068a 0x1dd42cb8a0f0b52 0x14ac45e88c70ec6 0x15c429a881d0a62) (w 0x21062ba88410cfe 0x71c1a5869b1171 0x179432386a90c56 0x21044678b99141e)))))) (q (q (q (q (q (w 0x266c3c087df08ae 0x20344e7880f0fd2 0x19fc3b388990f1a 0x220445e88c70ae2) (w 0x165c29585310a0a 0x11ec23886089083 0x1f8c42081ec9107 0x7b434988d10e9a)) (q (w 0x22ec16a83ee83db 0x2c2c1a283ef8736 0x654579867f0d76 0x2bd44cd8a2b13ee) (w 0x23044068b1f139e 0x1d360f68807119e 0xf441f748419192 0x28ac4d986bb068a))) (q (q (w 0x1c421f7c195163e 0x210420b83ef0d12 0x23043f188bd118e 0x2bd43a68807119e) (w 0x129c255880d0f2e 0x7b44e789f70b3e 0x19fc34988d08e23 0x201c4678af507de)) (q (w 0x16821f7c71103da 0x2cda388c6bb0f4a 0x2cca3a6c7670fae 0x1d3425385a3032a) (w 0x14c445e88c70bfe 0x18f429a881d0a56 0x1d3633f86bb0736 0x16a43128acf08ad)))) (q (q (q (w 0x27dc35b874d119a 0x2c7c4e787e91456 0x19fc34b88cb101a 0x14c445e88c711a2) (w 0x7b4349852b0a46 0x1d361f787e314c2 0x22f446385ff1735 0x1d3446781ed1102)) (q (w 0x19fc5ce47d791a2 0x23443eb88cd0fc7 0x233c0f68b1f1456 0xfbc53086930e9a) (w 0xfbe01c822a83db 0xe543a6c3150601 0x27fc0c647d78732 0x21063a983dc903b))) (q (q (w 0x944440c1490729 0x155c06584e09177 0x23261d18992918f 0x143a4ffc0f51585) (w 0x1a8c35d4a0f882e 0x1bb62b586ec94c3 0xf5a455c0cd1155 0x1a245be835f055e)) (q (w 0x2a8635e86bb0d16 0x2b3e1dd82490729 0x12a4585c6290c8d 0x155425f866a963b) (w 0x2cde22685569667 0x23125aac4690aad 0x15ec20541ed83da 0x12345b64b6f8afa))))) (q (q (q (q (w 0x8fa5b6c6150c3a 0x226238cc7030e32 0x19aa5c9cba90ee2 0x1b5c4e74b9b85ca) (w 0x132c07785148daf 0x15b428e859e973b 0x13ec24389889747 0x231e46385509313)) (q (w 0xf625d5c1af07d1 0xe8c1ed4bad8746 0xe540648300975f 0x1fa43334bb18722) (w 0xe40944bb3901a 0x2d762628b5c976b 0x204640884c7141d 0x1aea507c4a50cb1))) (q (q (w 0x39c0c64a7394e6 0x2ee6243840a976f 0x27a5ddc4af1705 0xeec1f34bbd80da) (w 0xacc3808728977f 0x2f0e06283929783 0x19a25e2cb6f0aad 0x33a343c68705b6)) (q (w 0x19fc35d40d781ae 0x1fce3f985a0978f 0x2f2615682af0da1 0x2f2e2f681e30ba9) (w 0x6425e6c663065d 0x120c3294bcf81ee 0x1b2405a86c097a3 0x1004203853c97a7)))) (q (q (q (w 0x2f5e30f865697ab 0x1ff25ecc4470a79 0x2f4457f47fd8906 0x1ff63fe8ada95ff) (w 0xb9a5e8c2fb0731 0x1fbc3534bdb8e5e 0x2d0e5a185a497bb 0xf723f5c79b0fd5)) (q (w 0x1d4c2d286ad0c8a 0x203436d89f71336 0x1ebc3264bdf939e 0x2f8626385108f5f) (w 0x19325f1c4c70a1d 0x19fc5084be58bca 0x2f9e1e1817a9423 0x2fa617387330ed1))) (q (q (w 0xe1a0f6c1ed117d 0x1ca415848bf8db2 0x1ca616483ea8563 0x2fae345868916f9) (w 0xe525f6ca2d0d51 0x6844324bef8496 0x2fce126839897e3 0x1af25fac2c30539)) (q (w 0x8b414d4bf78752 0x17bc2f88b7c97f3 0x28065008bae97f7 0x2bd25fec08311b1) (w 0x4ec3674bff8a6a 0xeb41ec4c01826e 0xc3435d4c0386b6 0x1b22602c3ad07b2))))))) (q (q (q (q (q (q (w 0x1b32603c2a3054e 0x71a604c139027a 0xe62605c2a3054e 0x221a606c395062a) (w 0x303e471800f001a 0x303a608c56311bd 0xb1c32d4c0f8012 0x30562ee82989827)) (q (w 0xa6a60bc0890539 0x9341ca4c19858e 0x307615d829a9837 0x2a6614e8a99053d) (w 0x307e2ab80cb0aa1 0xfaa520c0e91481 0x187c5074c21832a 0x16c433d869c941f))) (q (q (w 0x309617983909847 0x187430b848308cd 0x303e4718c0e984f 0x30a6432819f11bd) (w 0x30ae167837307d9 0xf0c616c37107d1 0x30c617d8392985f 0x303a619c3c307d1)) (q (w 0x60a61ac3c50786 0x81205ec181017a 0x266c4d34c378442 0x30ee25788d89873) (w 0x303a61ec1f70531 0xe4261fc3bb0772 0x303a620c3950192 0x63a621c37106e6)))) (q (q (q (w 0x19a2622c1350b1e 0xaec52a4c4785c2 0xc541e54c49839e 0x285650a83dc9897) (w 0x2ee2626c0c50381 0x2ee62ad855709ee 0x2a12627c6270d71 0x92c3eb4c5184c2)) (q (w 0x6fc0de829e98a7 0x28561a78a1498ab 0xe1262bc0d50249 0xee41804a399472) (w 0x2a1262cc3950732 0x186a62dc1e903c2 0x1b2262ec44d0c3e 0x1f9c3354c5f8e2e))) (q (q (w 0x318e392828c98c3 0x2a12632c2e10659 0x2efa633c3f70b72 0x1b7c0334c698596) (w 0x9f431d46df8d8e 0x31b633f86a898d7 0x13dc2ab4c6f9336 0x1ae2638cb4509c2)) (q (w 0x13dc27047f18fe2 0x31d60f3895e98e7 0x31de25285e30cb5 0x31e616c83a50705) (w 0x19a263dc6210d71 0x120c30e4c7d8b52 0x290c0f64c7f8c2e 0x320620b84a09487))))) (q (q (q (q (w 0x296a391c7230525 0x31d446f4c838106 0x3216590885a98eb 0x21ba643c0f70a21) (w 0x4cc4254c89833e 0x216a645c8ef10da 0x323647f887d0266 0x185a647c5750b41)) (q (w 0x3dc5804c918c62 0x3256257849e9927 0x31fc30b8c6b0729 0x2b2e56586be98d7) (w 0x20c4344c978746 0x1b3438d4c99920a 0xb0c48b4c9b847a 0x3400487a6993b))) (q (q (w 0xadc0044c9f92ea 0x244454ca1857a 0xa62651c8f9001a 0x3400481bf037a) (w 0x329e43b800c994b 0x1e22654c8770011 0x2dc2653cca9194e 0x2dc614d829900b2)) (q (w 0x2dc2651c00f1945 0x3c6524ca99882 0x32a66548394994b 0x3c6534cab8486) (w 0x1fc43544ca790ee 0x34007888e8fe3 0x29f2656c90f0012 0x32be32a865b0912)))) (q (q (q (w 0x241a3f9c7f30d55 0x3342ad4cb18a46 0x244420b89069967 0x32de3488693196b) (w 0xa6265cc3190721 0xe5265dc223043a 0x32e265ec2431582 0x14d44154cb98626)) (q (w 0x1b443dd81da997f 0x330e229849a9983 0x11a62ad848108d1 0xe4a662c5631409) (w 0x213a663ca810602 0x24ea664c5630aea 0x105c46c4ccb8cfe 0x333e2d488e4999b))) (q (q (w 0x27c052848b00e5 0x334e1dc83e899a3 0x335622a844f1611 0xa6a66bc2c307d9) (w 0x336e1258cd9810e 0x309a66ec2c307c9 0x1a446114c27849a 0xee465d8ca49847)) (q (w 0x33245314cdf8776 0x93434885b094c7 0x30c40658c410cf6 0x3386310887a9863) (w 0x338e14c824d195d 0x329c672c1f5182d 0x339e121824b037e 0xa6404480870379)))))) (q (q (q (q (q (w 0x1e22673cce70536 0xa72674c089010e 0x3242675c027005a 0x11d441f4ced848a) (w 0x191c13282130616 0x20fe32486b90d6e 0x1194677c14b0aad 0x33ce1d186b899e3)) (q (w 0x96267ac4af0b45 0x32ec67bc29d00b6 0x33e6111821d039e 0xaac67dc5e50c91) (w 0xb341698ca699fb 0x340601d812299ff 0x1522681c4a50dad 0x12ec2054d0588a6))) (q (q (w 0x265e15089969a0f 0x2e02684c14d0aa9 0x8dc3054b818c42 0x34362b188709a17) (w 0x1b2250ec5291439 0xd3c5a84d0f8e5a 0x26f44074d11834e 0x1a6c41449bd8b52)) (q (w 0x14a44164d13903e 0x14d44144d158a46 0x14d440b4d17927e 0x346e1b583ec9a33) (w 0x191a68bcd151a2d 0xb0c1f34d1d8fb6 0x348602d82989a3f 0x21ba658c69b1961)))) (q (q (q (w 0x329a691c69b0a46 0xa72692c3c50786 0xb2c6534d219a42 0x1a4443f4d2785a2) (w 0x89c110829c9a53 0x2ede0cb8bb69a57 0xe4c1ca824b1899 0x2834027828e9a5b)) (q (w 0x158c3b8880f08ba 0xfcc5d1859f1132 0x192c2dd8629136e 0x128420789c50c9a) (w 0x12bc2c3877f093e 0x1dfe1de83e88ee3 0x1dc24dbc9bf134d 0x303a4dfc4af1166))) (q (q (w 0x23a25d1c2d10596 0x15c0394c3b9876 0xb241678c0e80af 0x34be06c812a80e7) (w 0x34c63b480770d9d 0x2aea699c06f0815 0x17042d94abb8b82 0x18e62e286388b67)) (q (w 0x30ba621c36d1885 0x6c46154c2f835a 0x204e00788129857 0x2f82643c593190d) (w 0x91460e4be18b16 0x1fee2c687fa9a6b 0x27625c3c58f170d 0x164c5ce49d98b1e))))) (q (q (q (q (w 0x2f3e2c98bce973b 0x319a69bc589139d 0xfd45c74c678376 0x20462c68810971f) (w 0x2df264dc1b71935 0x16ec5fd4b7d8b7a 0x2fae2de8bea97f7 0x218262dc1b518b5)) (q (w 0x164c52048618b76 0x2c8e2c98b229483 0x2f8a3fac5950fe9 0x161c64a458b8b16) (w 0x32562c38cf497c7 0x3122618c2fb1861 0x2c6294c4983ae 0x2dae0d78b6a98a7))) (q (q (w 0x2be2403c587100d 0x16144df4af98b1a 0x26fe47c8ca28b0b 0x1752651c55d0aa9) (w 0x27dc2d04cf58b52 0x9d412c4d398aea 0x29f269dc2991a42 0x105c2eb4a7d8802)) (q (w 0x1d40ee829c9a7b 0x35063dd85ac9a7f 0x350e2e185c50ca9 0x35160e886990405) (w 0x351e0ff81f314a9 0x2b4a2feca7d0bf9 0xd9253ec7ab1456 0x21b2380c7010e82)))) (q (q (q (w 0x18c1294d49895e 0x18ea129c6170c2a 0x25ea6a5c61718fe 0x17944bb4d4d8bca) (w 0x35460078c549a9f 0xadc15e8ca1001a 0x3400787909aa7 0x355615e82b71942)) (q (w 0x355e4b4891106ce 0x35664a68be1127d 0x114c2a54d5b92ca 0x357e33f894a9abb) (w 0x196a6b0c4530c1d 0x9346544d638126 0x359e12282989acb 0x35a61dd83b91949))) (q (q (w 0x35ae289841711dd 0x75452e88910725 0xd8c50448918772 0x35b616a83e686c7) (w 0x15526b7c4c70ccd 0x19fc4ba4d719312 0x3c33f8c9e9ae7 0x3c0e14d739ae6)) (q (w 0x35d62e08009001a 0x2efa6bbc2ed1025 0x19fc4c04bbf856e 0xa5614a83e69af3) (w 0x1aa26bdc67f10fd 0x32cc1c94d7d8bca 0x8045534cb3829e 0x36061618ca89aff))))))))) (q (q (q (q (q (q (q (q (w 0x4be098812f0d9d 0x329a6c1c14d0aad 0xfb41dd83b9059e 0x6944348d8587d2) (w 0x1b9407d4d87832a 0x1a546bd4d898d8a 0x362e2328b449af7 0x35da6c6c41710d9)) (q (w 0x363e1cc83950782 0xfaa6c8c089053d 0x19c0b34d93835e 0x365616783e680cf) (w 0x1e226cbc0890f11 0xae414d4d9999d6 0x1fae3f5866a9b37 0x33626cec1fd053d))) (q (q (w 0xbd41c84cd9858e 0x352c13c86169b3f 0x368e34c88789b43 0x32ba6d2c2c70539) (w 0x12fc65145fd8bfa 0x200e4018bc69947 0x1e945e34da794da 0xaf461e47a58b42)) (q (w 0x361c1b988169b53 0x329c1de883b0346 0x2dc26c3c3bb0772 0x24c1f64dab829e) (w 0x218e20b88629b5b 0x340e2ba8a6d1a05 0x21cc6c383bd1076 0x196430f89b09b5f)))) (q (q (q (w 0x15d4536839b1b5e 0x329c16883bd1076 0x26c643983bb0772 0x35266c38d490dad) (w 0x35225b2c6db16c9 0x20ec439857514da 0x26c64d8887d077a 0x1a9a6a4c24d1b51)) (q (w 0x361e5be8bfb0a4e 0xd5c29480eb152d 0x36be170832e952f 0x36c665c8cbb1ae9) (w 0x36ce4e787810945 0x20c4006800f1035 0x426dac8310012 0x25b4007800d0012))) (q (q (w 0x36e61218c409b6f 0x36ee0078009037d 0x3c00680091129 0x79c46c4dbd9266) (w 0x4cc4274dbf926a 0x370e2d489529b83 0x371649784531299 0x32926e0c13f1b81)) (q (w 0x39c4144dc79a86 0x79c36a4dc981ee 0x234c11b88e68dab 0x25945ff88389b97) (w 0x244504bff94da 0x23c26e6c00d001e 0x373e410886701d2 0x372440f80e911b5))))) (q (q (q (q (w 0x79c07388329b93 0x37364ae8dcc9ba3 0x1e426e9c6d30ef9 0x25a4006800f0012) (w 0x327e0078c9e9bab 0x1afa529c1e714a5 0x20c4d64c6398c6 0x165451e49ad992a)) (q (w 0x105c04184a2947b 0x376607b83309baf 0x24ba6edc34507c9 0x377e4398ddd8106) (w 0xa426f0c2ab07b5 0x6741ec4ddd9bba 0xb7c1994de3869e 0x18ea6f3c0af1bcb))) (q (q (w 0xc340e3448f891e 0x6fa6f4c5bf041a 0x273a6f5c101020a 0x13f43464ded94da) (w 0x5ec037857e89fb 0x10e42f9457f82fe 0x37c607b88729bdf 0x1cfc35485cd18c9)) (q (w 0x37ce36d86bf0fde 0x276c47381e712ed 0x18846854df58522 0x2d461a88b509bef) (w 0x28a6fcc2c307d5 0xa726fdc27f04f2 0x29b436d4dfd83ea 0x38060d0886e9bff)))) (q (q (q (w 0x1ae2701c907127e 0x15b43b34e0584d2 0x38261b08b969c0f 0x1da259cc3ad1671) (w 0x12c45854e0b8962 0x383613e8ca89617 0x2182707c22d0c19 0x11c1204e118ae2)) (q (w 0x15c42b687689c27 0x385e232861c9c2b 0x384e1468e130521 0x381a58ac5311629) (w 0xaac4604e078ae2 0x386e3dc81da9c33 0x330633f868b1981 0x1a9a70ec5ef0ed1))) (q (q (w 0x640f84e1f886e 0xe4a710c28d051e 0x740f74e2385e2 0xd541a586d09c4b) (w 0x38a66af86a89c4f 0x2e3a715c14513e5 0x1a8435c4e2d816e 0x1c347104e2f8c92)) (q (w 0x357c6234e218d92 0xd7c5be4c479296 0x38ce04489f29c63 0xf9271ac24f0535) (w 0x1f4c3054e378736 0x14ac2988b7c9c73 0x2b4c2ba884c9c77 0x232271ec39b077a)))))) (q (q (q (q (q (w 0x298457a4e3f94da 0x1b4470a86db0ffe 0x1ea460183d9162a 0x390636d87530db6) (w 0x325a721c13b0d81 0x1c0c5d04e4594da 0x188471c880e9743 0x22fe45f86be9c8f)) (q (w 0x392616082bb0e0d 0x22ba3e7c7cf0d71 0x1da2725c5890342 0x392c49f4e4d88de) (w 0x39461168e449c9f 0x393a404c5e31011 0xe8c7274e53944a 0x241c1d18e529c9f))) (q (q (w 0xec2054e5390de 0x394e72988f09cab 0x2caa72bc1a1127d 0x21bc49e89d7027e) (w 0x39661e2870693af 0x63c1c3807517f1 0x396e1b9870697f3 0x30bc1f583ed078a)) (q (w 0x1d414e4e5d835a 0x1b0c69f89ea9cbf 0x213472e88291b92 0x271c1618bf90266) (w 0x236c35f86d90e7e 0x23c4729886f127e 0x39860ee829897f3 0x364a5fcca6d17f1)))) (q (q (q (w 0x21347298e638586 0x2fe447883a90736 0xaf415b870697f3 0x1ce2732ce5d185e) (w 0xf0c72c473994da 0x213473288289cb3 0x2fe449f819b033e 0x24f25fcce5310de)) (q (w 0x3cc3604e678ad6 0x5c21a875e9cd3 0x11e402084f30156 0x6342d085a30d76) (w 0x1ffc0b28163031e 0x1d1437786fb13ee 0x4cc2ba83850e92 0x28da020c5890752))) (q (q (w 0x30da055c3150626 0x8b473041638052 0x13ce38686c888f3 0x2cac3f3812d1665) (w 0x26ca4ebc9d7163e 0x1f02599ca6d1a2e 0x2caa61bc7530e8a 0x1afc39f82df1bce)) (q (w 0x1ee42d68bca9bcf 0x39ae36086cd0d92 0x29fa736c3551509 0x39be32f829303ce) (w 0xe040c980f31cd5 0xd2c7364e6b85b2 0x39ac199832d01e6 0x273c37d81e71bce))))) (q (q (q (q (w 0x20343df86bf0e7e 0x39bc53f822f046a 0x250448d892b0106 0x1c9446088db112e) (w 0x17fc32f8a6d0d7e 0xa3c1508e5c9bcf 0x39767298bf91182 0x39ae1aa81df0659)) (q (w 0x3cc3608e6d8d92 0xdfc1bd819301da 0x27ac4148e5d046a 0xe94426892b0106) (w 0x246c6f383a9074e 0x230446d88971282 0x1c944e786fb17f2 0x24fc53686bf0e7e))) (q (q (w 0xd141f64de791e2 0xcc4737c1af1cbb 0xa3414982a10316 0x342a738c94503ce) (w 0x1eec36481db04d2 0x7940ef8c010d82 0x24ac04189db0526 0x4ec4268e710b92)) (q (w 0x246c1c381370266 0x31e432f88971282 0x364a738c947046e 0x25140f3828d0542) (w 0x76c6fb82b49ce7 0x1b4438187bb0e56 0x25044ed829303be 0x1f4439283cd112e)))) (q (q (q (w 0x1b6411b8c79163e 0xa3273ac3a70d7e 0x2e361cd8237171a 0x39de09b82df1659) (w 0x1b240d781df1719 0x39d403b807d0d82 0x213473985c91cee 0x39c41cd83a9074e)) (q (w 0x379c4a3823718f2 0x225c4a0891b0cbe 0x394c5fc88c111b6 0x1afc36c873f0e4a) (w 0x23c45368b1f0fa2 0xa4c0c58332971b 0x7940ef8c669bcf 0xe0c09d83a71bce))) (q (q (w 0x1c9463c8e77165a 0x394e35f86d90e7e 0x275e401855d13ad 0xd5407680f318cd) (w 0x1cfc0f38df30666 0x31926f9c2e10d7e 0x1eec71386d103be 0x275c1d28df30b56)) (q (w 0x1cfc44b89410bfe 0x394c11782350d7e 0x251a4ebc86f05c2 0xb8472989d7046e) (w 0x2e344a58d5f188e 0x230446d880d0fd2 0x29b443788f117f2 0x2e360d783e493af))))))) (q (q (q (q (q (q (w 0x1b245fcc1371c85 0xe9c0f281df188f 0x2cb41c18c791bce 0x1afc36c873f0e4a) (w 0x390e0768e689be7 0x8d40f281df1505 0x14c42cf4e53845e 0x39c62b186ba9cd3)) (q (w 0x16aa565c2371595 0x278a739c6c90e12 0x2b8e0f38cfd15c6 0x71c2d586830cd1) (w 0x1dc36646838f72 0x37244374e7580fa 0x21bc72788f09cef 0x39e634a89d69c9f))) (q (q (w 0x26e273dce071815 0x1b4470a85311c3e 0x1fbc3ff86b904d2 0xe8c40186db1192) (w 0x225c4a0891b0342 0x252c478893f14da 0xd6c73c8d5f10de 0x341a70fce4f06be)) (q (w 0x8dc1c14d078972 0xb4c16687069c9f 0x1044255849a9cf3 0x10463bc876908ba) (w 0xa6270fce1f120d 0x12ec32d4e7d9a8e 0x1f4430745f58bea 0x2b1273fc5a9163e)))) (q (q (q (w 0x9b436f4ac588a6 0x38c072847d0086 0x2c340b283870d7a 0x271c37886d91456) (w 0x4cc1d487b30f56 0x396439487068087 0x275c70f836706d6 0xfb41678e5881cb)) (q (w 0x39670f80e507d2 0xbaa0b2c67f10b9 0x90c657426d916e 0x1b7e125888088fb) (w 0xe4c1cc82710795 0x1b1c37581428de3 0x6444e882928287 0x220625f8c868dd7))) (q (q (w 0x774144829d03d9 0x9b24e8c2a100ea 0x1ada136c1b9016a 0x105c5454e5988ee) (w 0x1b22741c7bf1d03 0x1fc0a14e85868e 0x9346c84e8780f2 0x7b464c8a5a9b23)) (q (w 0x1d45e74e8990d2 0x2e1e2638b869d17 0x2d92746c2a11325 0x2ff44324b658ac6) (w 0xd441b0881e97fb 0xd441ab88229d1f 0x372407588169d23 0x20c0c84e938a0a))))) (q (q (q (q (w 0xa7274bc0e91d2b 0x264a74cc2bf03e6 0x346dd4e9b8556 0x1e8c28485469b77) (w 0x3c00681529d3b 0x27164e2864c9d3f 0x34c2510c1e71441 0x1334273846f00fa)) (q (w 0x271c2a38549188a 0x1afc57a8a3b086a 0x4d42b28b1f0dae 0x273c74e86fc9a63) (w 0x105c4de4e9d95ea 0x25d464f4ea183ce 0x12bc3d78c94993f 0x3a8e1d8885a8f5f))) (q (q (w 0x27320a9c05902a5 0xe62752cc9513f2 0x1da2753c8131b76 0x2ce22b7c5730ade) (w 0xec4401457386be 0x3a7609f8e9c9d53 0x83a755c13f0df9 0x322c45f4ead885e)) (q (w 0x16fc2dd86a69917 0x21941a888ae9d5f 0x24f407b88dc915f 0x3ace09c875e9d63) (w 0x2de275ac6fb1889 0x2de635b86bb08ee 0x38aa75bc2470729 0x12940504e2b8292)))) (q (q (q (w 0x3aee01c809e9d73 0x385275ec10b0249 0x15d442e4ebf9672 0x3b0e09f88d29d83) (w 0x3b162bd80db02f9 0x39d2763c0d90241 0xdbc5da4ec9816a 0x3f637280fc976b)) (q (w 0x2282372c2ab16a1 0xcca765c149028a 0xc3435c47218e42 0x92431882809d9b) (w 0xb845954ecf80da 0x40c07f87889da3 0x39a62558e689da7 0x3b562a48b5d0a8d))) (q (q (w 0x1ab269ec1e71a79 0x176276bc3510a46 0xbcc1c94ed9882e 0x3b7602386cc9db7) (w 0x3b7e1e083bf194d 0x3b8649b86211271 0x1c1a771c98902f9 0xd4446c4ee5877e)) (q (w 0x3ba61a88c0e9dcf 0x34004800f0f69 0x2400787b09dd7 0x24745044eed801a) (w 0x2822777c94f1136 0x2826458896f124e 0x3bc62b0855f0ed1 0x3bce32a827d195d)))))) (q (q (q (q (q (w 0x5f277ac56312a9 0x27a13dc3c704f6 0x19fc5d943c784f2 0x3be6261875e9def) (w 0x144c28780b31b11 0x3bee0cd88469b13 0x3bf609e84590a95 0x36ea77fc149111d)) (q (w 0x66c4224f0184de 0x3c160f38cf49e07 0x25f2783c5231365 0x1ca2784c9771afa) (w 0x6c45d24f0b8776 0x23bc0418866974b 0x352c2e28dba9e1b 0x3c460cd8b0c9e1f))) (q (q (w 0x722789c5c504a5 0x69c48a4f1588ca 0x67c4114f17906e 0x69c40b4f198342) (w 0x66c40a4f1b8342 0x68c41d4f1d833e 0x3bb278fcf1d102e 0x105c4bc4eed92e2)) (q (w 0x3c8e29a88269e43 0x212a792ca6315e9 0x15d442d4f278aea 0xb2416a8eec9e53) (w 0x3cb60d783ec9e57 0x12bc4ca4f2f859e 0x26562d085a31e46 0x201a798c36b13f9)))) (q (q (q (w 0x2bcc64f4f338ac6 0x3cde6af86ba9e6b 0x364e16483c51b25 0x3ce60d782c907c9) (w 0x2d6a79dc3c3193d 0x3a440686fd0f2e 0x194c1d38aac96b7 0x3cf635385e310c2)) (q (w 0xf2279fc1af1511 0x2d6a7a0c3e7174e 0x14940cf8af50aba 0x2bf4641892c96b7) (w 0x2d6c0748525033e 0x156c33c8b6c96b7 0x12bc4dc46798aae 0x7441688f409e87))) (q (q (w 0x6bc0724f41839e 0x7441e48d9481cb 0xf1479c4d95839e 0x36567978d949e73) (w 0x26da794c4af1e51 0x345c4a489451abe 0x3d1657989809e5f 0x26cc7a3c57502c9)) (q (w 0x5944d388569e93 0x3d267a485a09e97 0x1ffc1ae856d1e79 0x2bd425284750fde) (w 0x19fc4dc86db1366 0x23c468b89451e5e 0x1a6454988971236 0x67c08683250d36))))) (q (q (q (q (w 0x1da2797c69516b6 0x3cf625884b30a5a 0x36f2448c2ed1121 0x16827a6ceed1e86) (w 0x25fc42e857514fa 0x2e361de8b8c94fb 0xf9c1c982d11aed 0x31a442683bd029a)) (q (w 0xd144a48575127a 0x26cc4db8af515fa 0x1a644a189451abe 0x1a545ad819f0d36) (w 0x94430e4b5b9e5e 0x2d6e29a8b5a9e5f 0x24b253dc6db14f5 0x6340418f0d027e))) (q (q (w 0x179453d4f4f8322 0x3d4e0d7817e9ea3 0x20ea69ccd390e91 0x2bd41a28575174e) (w 0x2d6c34a887f15e6 0x3d547a1887c9eab 0x34927aacb5b10da 0x3d5e5d38a8906d6)) (q (w 0x201c36d86af1a39 0x347625785e5136e 0x3c7c7ab887d1b46 0x21b40868f55032a) (w 0x2d6e5ad8d2316b6 0xb446d1c5f7195d 0xa940e34f55839e 0x30bc1e28eec9eaf)))) (q (q (q (w 0x216c69c8a689eb3 0x23fc4be8f59191a 0x30bc1e28db694d3 0x36d41e18f1e991b) (w 0xfa41f682771b2a 0x4d44794d39832a 0x3d766198db49eb7 0xf146ba8f0f04a5)) (q (w 0xa841f24f0f8786 0x3ce46ca8f5c9ebf 0x17944e24d95835e 0x2bd42ba8814938b) (w 0x34e669c8d951a2e 0xa3c0418c8b1e19 0x368435f822d0e4a 0xfb41cd8f0f0542))) (q (q (w 0x6c46158ba507d2 0xa0c34d8abb1a72 0x188467d4c8b96b6 0x25f46bc8c7c9a73) (w 0x19fc63d4d959302 0x31ee4bc897b12ee 0x11cc31384c310c1 0x2ecc33486a7060e)) (q (w 0x19fc5798e7f1a16 0x345c41c82370b52 0x208441a88331a26 0x1b6c3f78819104a) (w 0x209658f87e70fa2 0x26fc6fb85a918f5 0x30ac7958c9f191a 0xfb41cd83c5174e)))))))) (q (q (q (q (q (q (q (w 0x1ffc0d68c2f160e 0x323658f87d10db6 0x2bd453485751e95 0x216a534c6db0fde) (w 0x1fbc534819b1e96 0x15d479b4a698db6 0xe6c5348523109a 0x6c45d28c2b07d2)) (q (w 0x1b6c3ff8825191a 0x1a64645869b0d2a 0x3492412cb5b064a 0x6b458383ed059e) (w 0x29a64128b5b102e 0x15d41d48d7b0d75 0x1b6c3ff8a691076 0x36d2412c82510ce))) (q (q (w 0x29a61b583671b26 0x322e5ad882506da 0xea440186951071 0x208464588150aea) (w 0x20965ad882506da 0x2eaa645c2cf1dd5 0xdb45d24bab877a 0x344e310880a991b)) (q (w 0x26525d5cbab1049 0x1b6c1cd87a91ada 0x15d434a88391006 0x2eae5ad8bab102a) (w 0x20e433f869b1665 0x2d6c5d583450d2a 0x29a43bf88249667 0x2d6c59981951e3a)))) (q (q (q (w 0x29a62ba88548eff 0x2c5a599c5750fc5 0x32343bf4b178362 0x35ee42a8eea9757) (w 0x327c6dd8a691005 0xe6c1dc83bb1b42 0x2c940d883e907da 0x31ec69c8db694d3)) (q (w 0xe6c1dd82a11e56 0x22440d883e907da 0x1b6c3ed87ff14d2 0x2a9c412877f06da) (w 0xa0c34c8bab0d2a 0x117c5b688c69123 0x30ac4484a69880e 0xeec645477f8efe))) (q (q (w 0x21541f483ed0772 0x6c46c24891964a 0x20943bf881706da 0x14944a4477f96b6) (w 0x2b4c4ab4825906e 0x18d42448dfa96b7 0x19fc4db46358c6e 0x28fe1e28a3e8c6f)) (q (w 0x37a213fc27f091d 0xc94749448f836a 0x322e1678f2a9757 0x3552072c0e51c3d) (w 0x1644640496992d2 0x330e2c68cc29903 0x3bf269cc5891e21 0x16446eb458f8b1e))))) (q (q (q (q (w 0x2c562c38b149aab 0x29526c2c2cd1d9d 0x16f45bb4a559a86 0x33060dd8cc096ef) (w 0x2e82649c5931925 0x6e47294ba18b7a 0x37a62c88e969baf 0x22422c9c5931435)) (q (w 0x162440e48918362 0x20762c389ac8b13 0x2a0a020c19b0081 0x165464149ad8372) (w 0x286e2c88ea08b2b 0x34c2541c58d1b65 0x161c7344c838b06 0x36161e08d849a63))) (q (q (w 0x3302682c58d1a09 0x160c5b24cc18b7e 0x29a63178a688b07 0x10422c6c58d1da9) (w 0x164443144118b0e 0x16460cd8c828b0f 0x185c1c885c51025 0x1884554486394ba)) (q (w 0x36dc7768d731af6 0x24d466589a694bb 0x36544bc4b659272 0x13dc2038b549907) (w 0x36ea5aac46909c2 0xb3c68d4d9584ea 0x36ce31089609a37 0x15dc3538bfb0d71)))) (q (q (q (w 0x200c1ae899b1456 0xea4579880d163e 0x1f9c5b44dfb8cfe 0xb744304b699476) (w 0x19a431286270986 0x19fc2d48d0b1766 0x20343f4880f0fa6 0x39a60d788509ca7)) (q (w 0x4cc41689f110a1 0x363443c49f181d2 0x296c4f8818e9cff 0x27c64e786fb032a) (w 0x20b40748595125d 0x24fc0ca81b110e6 0xd9c6694e938efe 0x3a5e7988b7f1b9a))) (q (q (w 0x26ca19bc3370721 0x36d46b987070a52 0xc546a283429d43 0x259453188029a8b) (w 0xd141b58ea09d9f 0x3bae25f8d089dab 0x3bf61dd83b9193d 0x3c3e1de814d0729)) (q (w 0x257a788c3c31b99 0x345c33f89b70d32 0x2c3278ec77f12c6 0x3c744b24f2b832e) (w 0x8346ee4f1d8efe 0x15dc6c38bfb0d52 0x373418283c310a2 0x19fc5e386b91a36)))))) (q (q (q (q (q (w 0x227c49f887312c6 0x1ffc3f7877f123e 0xe6c4078a0d0db6 0xfa41f682770542) (w 0x25947498f1d06da 0xf0c1f245778efe 0x9dc78888509a37 0x1bec1f483ed1e56)) (q (w 0x2bcc07489cf068a 0x3a5c68b882d11ea 0x3cc449f896510e6 0x32342bb8e930efe) (w 0xb3c1f245778aee 0x377613e8d4a991b 0x269a2bbc6950aed 0x18845978cfb0fba))) (q (q (w 0x233c46688cb0cfe 0x1f7615082bd11a2 0xd0c0708a5b1361 0x1d412c88cb8716) (w 0x7cc52b8d210532 0xf9c0e781951486 0xdac2bb86990fba 0x9340d783c88fbb)) (q (w 0x74452181f30532 0x15dc1b583e7039e 0x290a3eec2cf0fba 0x3d22466c5771a3e) (w 0x6540d786db0f52 0x233e1b68d17068a 0xd144678af312c9 0x2336466836d1a2e)))) (q (q (q (w 0x23d2431c24d10c5 0x2f6a467c8f10a46 0x2bcc6a64b2f8006 0xadc6b24bdb94f6) (w 0x1e546b5486390c6 0x14a433f89a70fde 0x240447f88fb1b9e 0x2592478c82111e2)) (q (w 0x29f64db867f14fa 0x345c53e8c8512c5 0x6c436d87ff18f6 0x3d346e64a7d832a) (w 0x6b41e183c51a2e 0x29f61cd819514fa 0x31ee1dd824d1a95 0x227c4b28dfb1059))) (q (q (w 0x1fbc7a58b21123e 0x10c2d04c858db6 0x20dc43e885b0aea 0x32144b188b1124e) (w 0x6c40ca8d1711e2 0x2a9c53e8c7b035e 0x1f742bb8a430d32 0x269c6ea4043919a)) (q (w 0x14a435c88051336 0x35cc7768db50c42 0xee41dd8db70e0e 0x1d446547dd8736) (w 0x35a40f98a570532 0x6542bb81ed1a86 0x23341f083df0086 0x17f62fe8a549197))))) (q (q (q (q (w 0x2c843ff81650d71 0x3d1c35c41658db6 0x1edc47a48f18d7a 0x24fc416887310a2) (w 0x187c14d822d02ca 0x21cc4f888f48f6f 0x1edc03a8165127e 0xf3452a861f032a)) (q (w 0x15dc0f683e10736 0xf7c4658a9f1a2e 0x1a640d78043119a 0xd9c79a40438362) (w 0xadc15e83e9068a 0x59463d87dc82cb 0x59668b8aa7057a 0xeec1a2836b1e69))) (q (q (w 0x59457383eb07da 0x148c61c41659a2e 0x29746b98969100a 0x31ec5178eed1b9a) (w 0xfa45df82bd0772 0x2a9c0b2836d07da 0x36da0b2c3791486 0x345c4318eed13d2)) (q (w 0x88c15082b71aae 0xfac5c5834506ce 0x2a9c0b283bd07d2 0x290c02183cd0d32) (w 0xd9c75041658aee 0x1ede15b82bd068a 0x345c3eecbdb1e89 0xd141b682711416)))) (q (q (q (w 0x2b9c1f583ed0792 0x26dc4b448058586 0xfa41e18eed1ae6 0xaf44028d170f6e) (w 0x26da3dbc699056e 0x37346b989690a46 0x2e2c7328c2f1eb2 0xaf415b86990f6e)) (q (w 0xdb476a47b7900a 0x2b9c1f583ed078a 0x290c0b288050f6e 0x2f1a0b2c0430aee) (w 0x2b9c6e3436d8736 0x1ede79881ed058a 0x7b413e82711cf9 0x1edc0eb82cb07d6))) (q (q (w 0x10e2bb804302ca 0x59647a8b211089 0x288a021c6950085 0x65c4284577878a) (w 0x20162ae88028f6f 0xe12431cb7d107d 0x23361d488cb8266 0x10a4b4c2c30531)) (q (w 0x1ac24840438d36 0xe6c116838280d7 0x27c667b829893d3 0x282e38385231b99) (w 0x288e4a4852312c5 0x2a6252ec2bd07d9 0x30c6964a7d83ba 0x90c6dd41098212))))))) (q (q (q (q (q (q (w 0x23ec31b89009533 0x21c71a4a9f91fe 0x2efe0df8d4a9717 0x206a5edc4af1901) (w 0x21a240dc88f06c2 0x245a61ccf191e36 0x31ee48889150c6e 0x2412642c27d1881)) (q (w 0x1fbc5b24cf7996a 0x21fa5b2c6db1e86 0x18de0d088790c6e 0x2d960218c7b16ca) (w 0x264a696c1a110f9 0x38547038b391816 0x17ac6968d4d95ea 0xd7c1ad87ef0d4e))) (q (q (w 0x25e46bc8f450db6 0x2d94458892712de 0x355e0218c7b03da 0x2eca6b5c73b18d5) (w 0x157442d89571dd6 0x2bd45908afd0b52 0x35aa6e3c97912fa 0x32143d84d6b8496)) (q (w 0x35ac12686171a96 0x32146968dc6990b 0x355c5b28d791302 0x2d96553804318f6) (w 0x2496456892516f9 0x1aa2642c69b1445 0x300c2f283cf1c62 0x225c48d89451abe)))) (q (q (q (w 0x1d4c3f7869b1962 0x14ac29180430db6 0x395c6914d578a62 0x148c6ab869b1962) (w 0x1a545b28c850086 0x321634d8e1e96cb 0x190c35c4d238a46 0x25ec1d188c90cfe)) (q (w 0x2f241cf89929aaf 0x13c43b38769038e 0x17944c28987136e 0x12c42598eaf1aae) (w 0x1ffc3df835f06b6 0x1f744dc8af50fde 0x2a7c31b86db101a 0x18de0218b6518f6))) (q (q (w 0x21841348d2d1325 0x15c42b686a70d72 0x200c3f787ff06b6 0x249c45886db0fba) (w 0xe8c4c08d7912f2 0x2a7c31b804318f6 0x2d940218d2316ca 0x51477f46378d2a)) (q (w 0x2616434819b108e 0xe541c982f5037d 0x3540d58120953f 0x31ee77d886896cb) (w 0x5ea127c24f1c2d 0xbd41cc4d578356 0x68441d4d6b849a 0x21b263dcc7b034a))))) (q (q (q (q (w 0x21e26e3c9050342 0x1e226e7c9110342 0x38c64478dfb8342 0x244c4848d5d1209) (w 0x26140a28dfa9abb 0x5c76e498598f6 0x3b341ec4dfb838e 0x395e408886c9c6b)) (q (w 0x21c4437887f0a46 0x39f634d869510f2 0x211c291856515e9 0x1bb44264e93920e) (w 0x14c444b891b1282 0x1b6c6648af50a46 0x1da2376c0431d26 0x10547784e938ac2))) (q (q (w 0x3bc2c585a10d9e 0x241c2918be101ea 0x24344468911122e 0x3a5e4fb879b1206) (w 0x3a860dc81bb0cd9 0x19a4266847717d1 0x357c1d68b691016 0x20343f48b1f1e6e)) (q (w 0x250448d86db0ffe 0x158c4da84cd9296 0x25144a589470b52 0x2bf4291852b0a62) (w 0xde419289cf1d2e 0x26d634a8043007e 0x2bf429185631e6d 0x22ec1cd86db0ffe)))) (q (q (q (w 0x1a5473e86ed136a 0x148c590884e8ddb 0x2fa24dac6ed127a 0x19a433385eb0172) (w 0x300c2b6867f0d4e 0x1fbc3f487d11106 0x203458f8af50ea6 0xc944aa86db0b52)) (q (w 0x254c4a7891d06f2 0x200273ec93d0a46 0x22ec30f839b0cfe 0x26d473e82510c2e) (w 0x2a9c376890912b2 0x1bb634d80430d2a 0x20064278a631d51 0x2bf24daca811a89))) (q (q (w 0x133436b4d459962 0x252c4a385630b52 0x14ac29884cd928a 0xc946a28afd0a46) (w 0x351634d83790086 0x39f62b18b790dad 0x14c448d89411abe 0x1ffc57e85230a56)) (q (w 0x18f46a285ff0db6 0xe626a2c69b0c6e 0x3a5e6b5824d0382 0x14ac29884cd120d) (w 0x3512266cafd0a46 0x17ac6a64d458d2a 0x2bcc60186a706be 0x1d4c406899b0cfe)))))) (q (q (q (q (q (w 0x24f42918ea98db6 0x253c48e88c30d36 0x10c48489531136 0x2fa2461cd4512b2) (w 0x15b435386690bd6 0x2bd4441867f1806 0x253c48e8379064a 0x1fa44cd85a90152)) (q (w 0x1f4436d8753101a 0x24f25f4c953163e 0x25545f485230d36 0x22744ac88c31d2e) (w 0x351402189090dda 0x148c57e46ed8d2a 0x10c34d8e1f1187 0x2cb44444be98dda))) (q (q (w 0x21ea6a2c1b70372 0x39f276ac86d15f2 0x218273ec6db0ffe 0x300c35386b904d2) (w 0x15b433f83a31192 0x1b6c3ff87ef0ea6 0x3b764dc8af508ea 0x226c48e80431212)) (q (w 0x148c4ac88f312a6 0xa62778c0431c3e 0x3bba77dc2c103e6 0x14ac298857106be) (w 0x200c1ec86b904d2 0xe8c4648edd1806 0x1d4c44d891d0cfe 0x10c48486db0ffe)))) (q (q (q (w 0x2fa4479895912a6 0x1dcc75646ed8dda 0x300c1538c0b1a9a 0x26e457a88c90ada) (w 0x1e6c36d87530a46 0x10bc2eb4be9939e 0x1bb634a86ec9d5b 0x3bfe031800b18e1)) (q (w 0x3baa5f7cbef153d 0x2bd45d988470aba 0x11946384eeb9642 0x35ae6b58e971e3b) (w 0x1a9c25f85cb0a1d 0x15743f7879b1a12 0x1b6c4e78eeb108e 0x19fc4838b2115ea))) (q (q (w 0x2444376869b122e 0x3bae0218cb10086 0x332c49488b51c81 0x22d46a64e418cfe) (w 0x1a9c33584371252 0x20343f489b91c82 0xa9c15187ef1d5e 0x1d4c1ec835b1326)) (q (w 0xe641cd82d70db6 0x1e9a6a6c063072a 0x1e440d987511d52 0x12fc4558d4d1e57) (w 0x1fbc2aa85571d5e 0x7b457a86db0aba 0x18c746829a9a9b 0x3a360058c7100ba))))) (q (q (q (q (w 0x1a9c35c85e317ad 0x183417a8ad497af 0x19fc357897f0f4e 0x1ffc3e882a117ae) (w 0x2c7c4c984a50fde 0x113457a89b90db6 0xe6c31b8eeb0aae 0x3a3458c86ed17de)) (q (w 0x1bb46a68bef0736 0x3bfc1ca4ad59dd6 0x2c78e4d4d953e 0x1dde3bb8f2a9d1b) (w 0x80c1108b1b0ca9 0x155c06386110686 0x1c441a2855d0aaa 0xbd41cc867f1422))) (q (q (w 0xa9c7208bd68407 0x1fbc3ff82a10546 0x26e436d8993094a 0x7b43bb820312e6) (w 0x35ac6a6839b1d1a 0x3bac376863715aa 0x39ec4c942038d36 0x357c601839b0d76)) (q (w 0x353444b891b1282 0x1ffc3a985310a46 0x1bb40f6869b0db6 0x2eca110c2031dd6) (w 0x200c2d4855d16ae 0x25144a58d5f128e 0x8845f7839b0d36 0x80e10185230dda)))) (q (q (q (w 0x88474b824d1c2d 0x80e3768aa70406 0x119470f84db1035 0xd94489850f021a) (w 0x2ecc16e85a90b96 0x1da425f8743152a 0x10dc2f685550aae 0x1a9c2ae85710ada)) (q (w 0x240c5798af51372 0x1b6c3f7867f121a 0x1fa44e7879b11da 0x245c1928cb1101a) (w 0x100c3fe42219222 0x26e425284e10812 0x102631b800b0d36 0x184654a81b91d51))) (q (q (w 0x23ec5d78c031cf5 0x22d45f447119152 0x10bc38886111202 0x2bd470f850f07e2) (w 0x273c3cd87531372 0x1fbc757880d0fd2 0x136c3bb47438db6 0x155c25f84090e86)) (q (w 0x14fc57a855d0aaa 0x10c101822103da 0x184449d44098dda 0xfc42178711082e) (w 0x3abc2aa84bf0a1e 0x1fbc3cd87e90aba 0x203457a89b90ea6 0x7b470f86db139e)))))))))) (q (q (q (q (q (w 0x136c23287768c23 0x184458c85550aae 0x80c11081ed0812 0x348a204c0430dda) (w 0x102610184090086 0x2ce43688e051325 0x2ecc0dd83f71c2a 0x3abc2aa8437097e)) (q (w 0x15741ad835f0d4e 0x26e457987ef0ffe 0x184633f86db15ea 0x71c0ee8ead1c0d) (w 0x183411682330532 0xd7c35786a1089a 0x300c1ec8bd70aae 0x1efc3e8855d094a))) (q (q (w 0xa843a987ef0ffe 0x203458f8af51372 0x25fc1d188c90db6 0x25ec4b98929116a) (w 0x2d92350c6111202 0x1e9c06384d71caa 0x155c41c834508ca 0x217470483d90aaa)) (q (w 0x2bd459087530aba 0x24041d189750db6 0x1a84553862f0c22 0x1bb410184090442) (w 0x80c69180430c6e 0x110409342038086 0x1a541014127887e 0x17e401e844a8407)))) (q (q (q (w 0x10260a28f248443 0x24244ac8a031001 0xc9434d8379099a 0x23ca21fc2030086) (w 0x226c4a989591dba 0x10c57e8909123a 0x10c21f8d23087e 0xec42ba8802887f)) (q (w 0x5443da87a7111e 0x211a220c14d029e 0x2c8442c44cd8aea 0x13341d188bf046e) (w 0x7b22fcc16515ea 0x17c0a585f919b2 0x6cc76e45f9825a 0x1e9c44787510f22))) (q (q (w 0x19fc5eb41b39116 0xa84109825f13c2 0x264c45f83d9060e 0x129475783a31656) (w 0x1d4c3f787ff099a 0x1b6c0b28af51372 0x17e40d980a9028e 0x348c220812d064a)) (q (w 0x18dc021843f0882 0x131c662443f8406 0x102444e87a713e6 0x1026553873b025a) (w 0x357c48d89411cf9 0x148c2958531127a 0x17fc31e869b0812 0x1026101843f0c6e))))) (q (q (q (w 0xec42ba85230f49 0x1a6c3d3888f13e6 0x10240a6814f0f6a 0x2a9c10180430e76) (w 0x230c7784409887e 0x1a6c02184091c3e 0x17e612f89e08883 0xc1c1af8ba111e1)) (q (w 0x264c59583d904be 0x133423a83a3117e 0x26e40b287530ffe 0x17fc6a286db15ea) (w 0x1cec09681b3028e 0x10242208d23154e 0x18dc31e8043087e 0x204448241658406))) (q (q (w 0x1eca0d9c911122e 0x1a540b24203932e 0x1026700890682cb 0x10fe43d8d0510d9) (w 0x6ce0d081b31211 0x21fa220c5230811 0x6cc43888791cae 0xbd445580ce8367)) (q (w 0x102429181b28c23 0x6ce34d804302ca 0x102663d81491309 0x20120d9c6950365) (w 0x13846a68d090736 0x3b1448b869b0c5f 0x6a180d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(30,116561924137097),(32,247617326743437667335059791901),(33,12953509982),(42,792727553399939208),(43,918845935957803149),(51,47193029763942231168648881861938020362),(53,71334740861516989502693515),(57,869294795721678902),(85,1085473625216540847),(94,8117414157133615882380),(107,64383048328715367900954771),(111,121508719665298),(114,117660227706966),(126,118477903405421912725274630),(132,64684468167423723425685638),(147,7416487435122425118868),(151,123615100178952994481725446),(161,1825580289944514897476308764278790),(169,981870491076804751),(170,119859250954395),(171,125903880405126),(177,1049465169229701263),(178,8486326506311991935008),(217,8486484159239467835486),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,194621209362531),(246,11677712430),(247,10847144907794660253702),(248,10847144912192706764806),(257,1589867979603378208),(258,1035927981128999046),(259,1035927981531652230),(263,6937420966373282454330931436748870),(272,596752388752168830615831494825),(274,65288783458239154064924822),(286,10994520702001000833034),(287,10994736874783114616842),(288,10994736881380184383498),(295,1058470171944280203),(297,8707921672960638042284),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,8633945522390900760714),(310,282270278373146871828672757766),(317,4462605538907061055616509398958228),(319,16108069005),(330,7121289990348647784615),(344,14462535611105562427432),(371,11289668611578937106450),(372,11289920813158069854226),(373,11289920815357093109778),(382,837769598330101906),(383,1089973376620331187),(384,1089971177462849682),(385,1089973376620322962),(400,16443482301),(411,846779546699489450),(433,16617053857906804222971016431100248089),(438,208919893794908),(483,8744535901644323389576),(487,4280153591239116832833),(503,8560118009301034123417),(511,14794739153262386675778),(514,15369707734),(516,7084391982655930638369),(520,4549806655356813774617112663118893514687528970),(527,12027664488512367419398),(528,12027736546106405347334),(529,6775131975356348764950071230414920),(541,12322848430735546228806),(543,12766200791903456444442),(544,963875879883841569),(546,132506990485680),(555,916177787583101432530488442964),(557,12175256455500821782538),(558,12175328519691929477130),(564,1053962723422060682),(572,96768767647783),(574,72846414752945833545949355),(576,120410617782426),(583,1819518574713471015),(614,864776896872423488),(615,12470404365078758055954),(616,12470512451469814947858),(617,12470512453668838203410),(633,10884029392041627942946),(638,16443654361),(695,123314123386407213708361757),(697,15089887047995372281890),(699,869290946961080477),(700,2028478672963555933725056765018140),(703,65894279435249244284600468),(705,63778184716348),(706,279803768576640410459081924622),(707,3813882065134531181969828853543102339344777250),(708,29319845686869884500394006),(709,12618090910408166268998),(710,57491443542417847953778846112267059206),(711,12765628834200420605963),(712,2332724721747607905148502559416349),(713,26599578080272879938953242),(714,355810211233259542),(725,194620672491619),(726,194621209395299),(727,16242262243),(728,15705358563),(729,1859799),(730,10551929453568162258970),(755,13577312604388663763017),(761,13282160193960348811304),(762,132506654941360),(764,2312442299146564760276648040136722),(765,131957033582792),(766,8892384612296458338472),(776,579412462419916994552028889235),(790,13429734148749316948012),(791,2698688291936777363347178423404143508720607326),(794,1080994218401595534),(795,8855473083909187313758),(796,130307833176236),(797,131957301805228),(828,73451099037210425460940954),(833,67133518563449852033142546417290903586),(835,1666395090622799925),(838,16443654356),(839,16443408564),(848,181105905316635262589534939883382178740158005018083392),(863,3539038),(864,14351864145614343323654),(865,1396146123604959254),(866,14499438098204019736582),(867,14647012050793696149510),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,3449143),(874,31435871654542306642878486),(875,436900847076114464),(876,3547451),(877,3383390),(879,846779546028187787),(882,4169387534761150767136),(884,3514649),(885,232746933813729620145547165710),(887,3514653),(888,7084391996402779259034),(889,3383583),(893,3514655),(894,423355959239458838),(896,2028399433919380983149711151349784),(897,14647165183078376472610),(898,14499591248083033849922),(899,963869287847886934),(900,3187043),(901,869297544769192109),(902,3186983),(906,3350823),(907,3186987),(908,2150183021712667094620374800023562),(910,3350827),(911,3383599),(912,16624574905800796888285198),(913,423364206314962958),(914,3547439),(916,106115489964192),(918,3186995),(921,3350835),(922,3383607),(923,2332704912893443004169322554933270),(924,30790016974870),(925,129207784136843),(927,3547447),(930,3383611),(931,3416379),(933,1693417238075727897),(934,1089975025887764626),(935,3350845),(941,3547457),(942,3187015),(943,2028448957264014187361744988487686),(944,3219787),(945,14647165200672710262850),(946,3252579),(947,14942313105852063088706),(948,15052993570294320398402),(949,3285329),(951,3318091),(952,2292174757820665402992649889505294),(953,3318099),(957,3383631),(959,869295339906777135),(960,3514703),(964,80273610948638),(966,3187027),(970,3383639),(971,3449175),(973,3514711),(975,3383643),(976,8338838154005971812416),(977,3514715),(978,34760196405659836839591968),(979,1089951383434608754),(983,34155991763780352463994912),(984,1080944184179867760),(987,702614320642777113),(990,3383655),(991,3449191),(992,11585073225236054728730),(999,199569145954364),(1000,3416427),(1001,3481963),(1003,8929066404872709161106),(1004,396364600662482975),(1006,8929305122036138049592),(1007,3481969),(1008,11437373169657520209951),(1009,1711431087903563868),(1010,3383667),(1011,3416435),(1012,3449203),(1013,1544798451580682290),(1014,14942313108601580388418),(1016,522476937382690872),(1017,35062427860563494133235744),(1018,27506272499040244306853919),(1021,100949254004974105169363023),(1022,72846414743961176427290824),(1025,63228227584060),(1027,508960090381549647),(1028,132502963200105),(1029,63778922938460),(1030,3440734),(1031,3473502),(1032,4243215057748501389391),(1033,1026919683100868776),(1038,279803768724178316658479456278),(1042,8855401009271242760281),(1055,4237642502641024136902981601790237691821367330),(1056,1855518784363036704),(1072,259998541189180248672323338274),(1073,284383374390356128959444418741978210379772631227629602),(1088,12618523254323059023903),(1089,1630361895557636173),(1091,819735405792378934),(1095,864771402066083904),(1096,869297544768987164),(1098,80273610948686),(1100,14315123807345938333762),(1104,80273610948704),(1106,8633918497494601515146),(1107,4280113030251879383062),(1109,1053958323832209555),(1111,6715038216933404311582),(1113,508965588073840688),(1115,11326598117525976858630),(1117,1058449279075721355),(1119,423371354281426970),(1123,8929215044004330766538),(1125,11584825526706189361181),(1126,1414162721943052317),(1127,117660227149882),(1170,579390094561829717740479741992),(1204,106114617524390),(1217,12322934001327489499206),(1219,196819561537571),(1220,125359158403281),(1221,2629919),(1222,126451421356128),(1223,126454038577241),(1224,8486186883179208253529),(1225,423374103127654432),(1226,106394327247843223942168608),(1228,232752374496471756036974493710),(1229,3449209),(1230,3088705),(1231,837722313356206107),(1232,1026940026482163865),(1233,35062427860561294573109280),(1234,12986944725439260139551),(1235,1693417239149863000),(1236,8486484160886587252763),(1237,2892063),(1238,2028404386284037923462673126735878),(1239,3088695),(1240,106115557187614),(1241,63777983365176),(1242,467997858884264306003884032134),(1243,522479686094930008),(1244,436900846807679008),(1245,3481959),(1246,4243233078744483151910),(1247,837768498281513018),(1248,226507180802104),(1249,1026940026280878283),(1250,508963389050585136),(1251,3547423),(1252,1058448728514674830),(1253,11142297321521979711530),(1254,11806425149669892284448),(1256,51680335159311),(1257,8855139778499468304443),(1258,1058439924568932382),(1259,117660227911766),(1260,10551947470165694996494),(1261,11142315338119512449038),(1262,13577312593941759467568),(1263,1094477525801844870),(1265,1396151622304153638),(1266,1441187618846343216),(1267,208914457518133),(1268,1414234198319259698),(1269,10551974489564368805902),(1270,2629947),(1271,29318849468127507424559135),(1272,8633913992795529773222),(1273,963850593868234838),(1274,55314591967526261657600136),(1275,3514721),(1276,2892097),(1277,3481935),(1278,1085473625417785504),(1279,136128068501605072126751667825461470355474),(1280,32644391623271515362295840),(1281,707150362641645626),(1282,29319845736440270149648410),(1283,2580767),(1284,594245071879327059109264850984),(1285,963869287847886937),(1286,3481903),(1287,132502963200081),(1288,4243147489458560368672),(1289,2629943),(1290,19647073926779507122053142),(1291,1292563883072208918),(1292,2810143),(1293,34760565381070958293868591),(1294,4280068011299847987225),(1295,2547999),(1296,3800452647788931833870),(1297,131955757547609),(1298,963875885588070457),(1299,117659958714422),(1300,29319845722928921377816598),(1301,3416445),(1302,105565330866233),(1303,64684652643872754857623598),(1304,240188780772721979183956623392),(1305,6899852479376994861102),(1306,1058448728581857446),(1307,1085473625686343855),(1308,18136064262251954405949466),(1309,3416411),(1310,23879015370781403396653070),(1311,1085473624679514269),(1312,26599578080260235488075790),(1313,1425454),(1314,8929260079443331440723),(1315,8929206021953145167936),(1316,1612350795918393382),(1317,1053905541636317214),(1318,1089999759597133854),(1319,1053905541636317280),(1320,981870487116439579),(1321,2089320938528008823977251939991566),(1322,1085497268004847784),(1323,869295345141883022),(1324,1035930179346415643),(1325,423355959239426062),(1326,869295894897696928),(1327,132505715417264),(1328,1711418441908846649),(1329,14631010397),(1330,129206173802669),(1331,131957301846188),(1332,8929282601847367581901),(1333,101717040799896),(1334,95),(1335,1062977067220336736),(1336,8892384587557446713513),(1337,4280058992004488953888),(1338,8486484158686758821927),(1339,65289669010057027776749704),(1340,851282596570955932),(1341,57180913598520),(1342,8633913992243559088167),(1343,7651246166),(1344,102816753819802),(1345,409871001766641678),(1346,2028404384168011861222355525255174),(1347,2170465435547780508135207559380998),(1348,132504104698016),(1349,13208332681418425950255),(1350,11142315338119445266446),(1351,208919893803116),(1352,1053947873034969143),(1353,7651115062),(1354,203417369329714),(1355,468422193693638681),(1356,8412557569709665771688),(1357,1441255788969918496),(1358,8486322025257252348046),(1359,6936818045460759527558),(1360,63144820450661347915978011364272078882),(1361,986403778591932555),(1362,83566709366814),(1363,16242229475),(1364,1711431637323751453),(1365,129207784259693),(1366,208923115028540),(1367,14429364320),(1368,129207784038539),(1369,1441187618577842208),(1370,194070782345272),(1371,1058448728581857422),(1372,105556941922334),(1373,1859767),(1374,68916704763853643288092819),(1375,990912328639144083),(1376,103915594293390),(1377,2028466290842674116885172300431366),(1378,109411771653779054783848495),(1379,7121204408759373365384),(1380,96218610188430),(1381,3948026603128125538351),(1382,1062978719844090057),(1383,1058452027854921882),(1384,8560226104488653357120),(1385,1711429987989159996),(1387,1657386792460615728),(1388,1026942225639637192),(1389,8892393619499203035336),(1390,1693417237404647449),(1391,102815746965555),(1392,8634112159971199967296),(1393,34156139364739694887059503),(1394,1914089222441615402),(1395,106115020226720),(1396,7121289989249471611032),(1397,1049464071731683532),(1398,1094477526070542490),(1399,869297544030929050),(1400,10551929440923711389721),(1401,63228227551288),(1402,436900847076180000),(1403,423388948615282714),(1404,481935743771099215),(1405,53332421525578),(1406,53332421574688),(1407,1085496168627699915),(1408,232749654376493142173167042574),(1409,1441187618644819997),(1410,1630365194696540234),(1411,869298094524833945),(1412,2028466291749516060052333485178886),(1413,1657386792259428429),(1414,86441664356061815668711446),(1415,1558298803491651610),(1416,13577312604388730871887),(1417,7453250304037310546059),(1418,1585320400450560032),(1419,106115221495961),(1422,1657386792259280973),(1423,3407966),(1424,436900846807285789),(1425,8296213655892576140887563882840074),(1426,869297544769020057),(1427,3579091739248066830361),(1428,226507180834876),(1429,423371354281492506),(1430,423370803921633306),(1431,1338782651207984607975840436797446),(1432,423386197420032025),(1433,14020043472105995247645),(1434,1950088878576943126),(1435,120960977158219),(1436,15089887047995372142626),(1437,1612350795918622790),(1438,936845488912662561),(1439,7674566194725722882183),(1440,106114683740217),(1441,35062686128492424460894240),(1442,986403780672577675),(1443,67963555842068352477073370509482319890),(1444,1062978719844090060),(1445,869297544366366874),(1446,16617114724944771795730637837180223498),(1447,2842718),(1448,423374102792110112),(1449,12507189738243388162054),(1450,73148646149317537614151818),(1451,120960977158227),(1452,120960976576539),(1453,114856808282388700995469372),(1454,2332724719933924086383570313297926),(1455,1085492868750647496),(1456,16617155297193130492035750076149219334),(1457,1950094376806318112),(1458,6789108968389319221384),(1459,106115489857593),(1460,1032477055856009047308482863186),(1461,8117508750869745868954),(1462,1080993118353596618),(1463,1026942225773822109),(1464,792729753094414482),(1465,16617195862012337906097615151594356742),(1466,2028466291749552967052931537059858),(1467,277331515939597768003812868140),(1468,63140682836628136580608174587552268354),(1469,2271889873848535090615370251567138),(1470,279807395206457740615961870370),(1471,1085473625619144864),(1472,508965588745044048),(1473,1657386792460812368),(1474,1085496718383251629),(1475,12765664862997775114269),(1476,103366642786331),(1477,129204428857483),(1478,869297544769175709),(1479,282280555275775397087943393298),(1480,113652309221987349571502152),(1481,3724368744495445259213762556098501381221564482),(1482,132506722107585),(1483,11806353092076122865689),(1484,13873608931871713525801),(1485,13651113095329265180691),(1486,12618090908207934595091),(1487,114861530189507708257435693),(1488,277331515939561726010775109666),(1489,8892199938323725557814),(1490,132504104665241),(1491,132504104665245),(1492,6775141880085588885621298107613254),(1493,83568722632727),(1494,1441187618846343200),(1495,1441187618846277664),(1496,8929070911221921120426),(1497,522480785271013458),(1498,7969817691493806317718),(1499,86441664338046867269173273),(1500,8412701700842472407194),(1501,13577312603838975057999),(1502,6494033124652764741768),(1503,72544220164500477556375686),(1504,277328793864097632646026559522),(1505,846779544618852499),(1506,8412701696994047139994),(1507,208914927550524),(1508,123616834470152191827386402),(1509,1612345298024587305),(1510,93696068076206599713513494),(1511,10551929453568162258958),(1512,1094477525197996179),(1513,16616688715106468934918845048620662790),(1514,14564376781),(1515,940948077776200273081062326332),(1516,128107669012692),(1517,100949475365906288218857486),(1518,226507180802136),(1519,34155733495850321685446688),(1520,12618090910408166268950),(1521,12322934001327489499150),(1522,1657386792192180272),(1523,58337349238422802915295372),(1525,35365249678820507950317602),(1526,13872816334621381558368),(1527,6936818045462168944774),(1528,819708462857895969),(1529,1058448728716075162),(1530,106114617491598),(1531,1711427238203187229),(1532,117570471193471488694116358),(1533,34156176267245487659581474),(1534,100059182391311),(1535,1089954680358535200),(1536,123615100291544634567647238),(1537,175926222954528),(1538,14020966698481915174944),(1539,117269494144196338226946082),(1540,122407096840658888262115334),(1541,122105197422654854925770786),(1542,102816485294234),(1543,819754099772031030),(1544,100061799997494),(1545,132506722107567),(1546,1049465718582927530),(1547,96768768655495),(1548,132502896590990),(1549,1058449279075868826),(1550,1085463729074946190),(1551,120960977551507),(1552,106115489988641),(1553,73753441168072177142382770),(1554,1094478076094881962),(1555,8670987648018593210506),(1556,100059182276633),(1557,12953395353),(1558,869298094323531929),(1559,106115020071065),(1560,9003105586046356021395),(1561,869295895300276381),(1562,7121294492848293650486),(1563,11843327642267988451354),(1564,105563317608481),(1565,1080963972637270070),(1566,1040428282691272873),(1567,7121294495598012334134),(1568,103366643761299),(1569,869296444452053046),(1570,10551947455322220896270),(1571,16616688732437931716369072554770653190),(1572,1085497268004839597),(1573,864795044317855900),(1574,98416425255046),(1575,1711431637256339501),(1576,16616688737389691836617105506075492358),(1577,8929066404873044705419),(1578,788210208669253766),(1579,65288783381671362860073107),(1580,73147133372170714242826386),(1581,2089335797133173826439968242941962),(1582,129204025663563),(1583,11031603344631304355874),(1584,1878064824006098994),(1585,423364756406353958),(1586,11437499272096421175334),(1587,29922832695026112912244742),(1588,1085473625619234989),(1589,8855495625550381531290),(1590,206715904393272),(1591,231454916018232),(1592,599229175598864247485581377675),(1593,1089992620221554834),(1594,1035927976296177703),(1595,132502963167313),(1596,1414162722278776874),(1597,105563586043937),(1598,13651113095330943262770),(1599,129207784546474),(1600,12322888959833724805134),(1601,111834567619477442948628530),(1602,105565600014422),(1603,12617969311018801094687),(1604,963823652342865945),(1605,106114953126000),(1606,869298094524932256),(1607,12986944728738331623453),(1608,1085496717980573866),(1609,26296202859679909463449614),(1610,12987016787981905813536),(1611,423374103060561962),(1612,105557411618831),(1613,163425616307353245215308726278),(1614,1089968428347703360),(1615,1089970077414260850),(1616,8412584591307564245127),(1617,120406858768467),(1618,8412526042313250930856),(1619,98967590600734),(1620,846779546095444138),(1621,846779546095444141),(1622,864790096045736000),(1623,1085496168627437740),(1624,864791740279365696),(1625,986399381686542483),(1626,8486466149785069477952),(1627,1094480267869478976),(1628,102816753819818),(1629,101716571013289),(1630,842269349196808334),(1631,981868288160776281),(1632,526977238139502632),(1633,12322906976431257542726),(1635,73146948904731627220058258),(1636,119857237205085),(1637,16241303630),(1638,819711762869313590),(1639,8486321992267675230262),(1640,53199082463666751589662856),(1641,869297544769216672),(1642,2028466291749516073564784185065478),(1643,106115221545120),(1644,132502896590987),(1645,102816149790859),(1646,869298094524981408),(1647,564558995558641345920847175850),(1648,128650444644382),(1649,72846340763301508094984358),(1650,96768768680071),(1651,6899893028269067485214),(1652,96217066496030),(1653,96768768532615),(1654,1085496717980590253),(1655,990912328102027403),(1656,1058466873409249419),(1657,1711431637323489339),(1658,13208386729564038815782),(1659,1035945574924869696),(1660,1053944579802652841),(1661,1657386792527913008),(1662,13577312604388663500847),(1663,132503232192542),(1664,7969898751338826875028),(1665,114905474924573),(1666,12765628834750780792858),(1667,132506453704913),(1668,990912328639144093),(1669,13355929156955920621615),(1670,119853277749278),(1671,11326751249810657181730),(1672,3579091724402445123609),(1673,522479686363365468),(1674,10201276503),(1675,14362542169),(1676,83569393999902),(1677,7121271974300937879709),(1678,4169428084752600727631),(1679,106115490054319),(1680,96768768655499),(1681,864793395318235225),(1682,869298643206905886),(1683,1085473625149415454),(1684,15503081502),(1685,128104850071694),(1686,1080925489730166817),(1687,65288783476248604570755208),(1688,1585320401323024457),(1689,1026937276696076429),(1690,1085496714558021774),(1691,28723388447),(1692,10551974491763392094230),(1693,8744810635517526139046),(1694,108202698242195238399959087),(1695,96768767614991),(1696,224308023345251),(1697,16175112368),(1699,72846488521905530851418279),(1700,8671010152272834715817),(1701,1080993118353195178),(1703,1053968764226060393),(1704,564555066033151200969620537478),(1705,8412584591307564245134),(1706,100949106358957323512569887),(1707,6936682921528952782988),(1708,103371201321300480420937750),(1709,103372086783084842814472214),(1710,856725237389575764985283870746),(1711,133055269216342),(1712,13355924648408021327914),(1713,1085495065357590671),(1714,1058449279075877039),(1715,1058442681200779430),(1716,68915893012529460567990440),(1718,132504104698040),(1719,13651113095330339184727),(1720,8412701705241055862938),(1721,1089970077414260853),(1722,124806650757288),(1723,8412557571359201657000),(1724,133057014046832),(1725,810742502202245148),(1726,1693417239149862968),(1727,1089995916138832007),(1728,869298094726308010),(1729,990912328102273181),(1730,1085496715363328157),(1731,62476068841212464937440357968072998946),(1732,3813555389741971526666017119122403945823158278),(1733,1058466323049701515),(1734,56630687883294),(1735,68915671624569631903293594),(1736,1058448728514674823),(1737,12953428125),(1738,1067478468093370536),(1739,788210208736362526),(1740,6494042126903478927390),(1741,96218878656654),(1742,824254950485901447),(1743,846779546565165203),(1744,1080993118353236138),(1745,8892384612846214152361),(1746,132502896558222),(1747,7718273084),(1748,1040437628540108969),(1749,8080516174183870578843),(1750,941358437341986959),(1751,11437499272096421175318),(1752,8375664084311025746090),(1753,128650444644448),(1754,810742502202212376),(1755,1053941280395296874),(1756,846779546028318867),(1757,1026919682631098536),(1758,98967590600782),(1759,1035927975088218151),(1760,981870484633411611),(1761,8486484121854260568154),(1762,119853948862539),(1763,105559626465313),(1764,963870386016215063),(1765,8633913996085943459883),(1766,98967590600800),(1767,1035933474257379361),(1768,69518842685763405895426071),(1769,2744631),(1770,1035926881885814886),(1771,247607957310063223079140941863),(1772,11437373169657520111647),(1773,869298093987987513),(1774,8855504637700055998634),(1775,6442835983),(1776,11806425149670160719904),(1777,11806208974138932191257),(1778,11437247068317056942099),(1779,6288294709540321106910483858055195),(1780,86441406191725022686732313),(1781,968367938397724810),(1782,428),(1783,13282160193960348950568),(1784,52782397054999),(1785,16617256657240110539194005292897812511),(1786,747786514375139103323181146126),(1787,13355951674954057474095),(1788,106115489980576),(1789,16616688715104353277841031299877453839),(1790,792729753027199111),(1791,413),(1793,117660629778465),(1795,14942313113000029519938),(1797,1010193227901060127682560852034),(1798,8744598960837414461610),(1799,1630397080600928330),(1800,2129908053351400781242214140706850),(1801,747805852612901954708832616486),(1802,15052993577442286829634),(1804,7895990152011029422129),(1805,222109000056931),(1806,123314603037785776271753282),(1807,117660630597718),(1808,411078048925814595148352666896638757109794),(1809,846779546430816403),(1810,10847144907794660253719),(1811,15089887043596923011106),(1812,13873041532194130673720),(1813,7896048723000072126550),(1814,282280555275775397087943393307),(1815,114861530175994157374840880),(1816,7084207325725359611937),(1817,7895994673756424454230),(1818,114859759266021443621003296),(1819,869295894964731965),(1820,1914089222441812010),(1821,279807395686149647726075510818),(1822,7707845546062093411758592110633046),(1823,35738087718944),(1825,117570471175457090184601610),(1826,35738087735338),(1827,508965588342390826),(1828,8892294512816187367510),(1829,436884902009831455),(1830,123314123327853821684154434),(1831,11585037196439035723823),(1832,94012606734386),(1833,19109822917234297959892258590302789666),(1836,1711431636249878605),(1837,64684652625860011387723862),(1838,106114684551225),(1839,96768768655375),(1840,96768768688167),(1841,106115489980573),(1842,7896075754493575372886),(1843,981902372752769053),(1844,106113677393948),(1845,1396146124410445865),(1846,7870342479266379926690479942762530),(1847,106114684526649),(1848,1711431636585504828),(1849,262474119626695491017844785186),(1850,122406174417886809864421391),(1851,963870386016665623),(1852,1085485170021507158),(1855,126449676247070),(1856,108202661326189092844003375),(1857,127243242985119502345625647),(1858,960671696029278924051612762146),(1859,14955417426364607916704153666395979791),(1860,7084333402320972021782),(1861,10552181672741024563231),(1863,100065759207481),(1864,105563317280823),(1865,1010189298781447905145468289090),(1866,86441664446142054620454934),(1867,71031291808897980798419078),(1868,100617059377294),(1869,4169387534761486311456),(1870,240188780772735502077399400479),(1871,68916815309192502525001883),(1872,203417369329699),(1873,1080949679992610877),(1874,279803768724178326555694850080),(1875,8412557569709464420506),(1877,3468397745861227175958),(1879,25233760344),(1880,8043744286519219970071),(1881,136128068440738034159215693611858126782470),(1882,15827716260403152658446),(1883,846779545893945483),(1884,720654015101206609),(1885,6494015110253986824332),(1886,4381530368342877992106098368331910),(1887,2028481148842970340628111674376226),(1888,1089956879381831773),(1889,6863008500583537827867),(1890,66196547657538609962229900),(1891,55617266144289887205113992),(1892,1002751380978961247444312219663),(1893,842259452384034912),(1894,1711427236055687221),(1895,8929206002162539937852),(1896,4243174508307478405146),(1897,824242854582894622),(1898,1053892896447152158),(1899,13872419971122982297655),(1900,13208332681419566997542),(1901,1094478076094881946),(1903,851283145185796126),(1904,131957099700302),(1905,564566249851307184059699069068),(1906,64684505060910222651138134),(1907,100060793151545),(1908,6715425585332478287929),(1910,1080962878159519856),(1911,539769061058762446553242501160),(1913,1085496168627544240),(1914,1053962166686457949),(1915,63228496035922),(1916,156546505898354161178027518096747805097990),(1917,1085468127255675049),(1918,8929093430319905046642),(1920,1026919682966642856),(1921,6862891410292029530143),(1922,108203104088588605979025455),(1923,522470889397870648),(1924,113647882534899287434543160),(1925,106115422855328),(1926,102258474082319),(1927,986394433816969373),(1928,7121294487350735511648),(1929,8671001163215454716076),(1930,8670956114573656211590),(1931,8855301930079440609313),(1932,864774697848676383),(1933,83569393803297),(1935,85772108308513),(1936,8855473044873370263623),(1937,83569393999950),(1939,85768417288270),(1940,8855139770255010308175),(1942,106115221553309),(1943,1058470170803527819),(1945,508960090314440783),(1948,106115221528733),(1949,73147133381172415805235314),(1950,1010193227901060130431339872281),(1951,132504104698013),(1952,1085473625552126121),(1953,4169401061505166336032),(1954,8929305057164952010808),(1959,708167595791018674157917560854),(1960,508963389050650680),(1961,8117436690524915581076),(1962,1085496168560468137),(1963,1000289707586574404256400736290),(1965,8043618117555973234715),(1967,869298094524858417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68434d862f10fd 0x38c40348ec50d42 0x18be63d81951872 0xd9470a83a51005) (w 0x2bcc35382190bd6 0x1d0436d87ef0cfe 0x2e7407a86c50d9e 0x387c2918cf70a26)) (q (w 0x22344868903007e 0x23b448b880d0f2e 0x43419288690d36 0x38c43178c391b9e) (w 0xd9602181650366 0x17641ea86610d55 0x362400b81e90522 0x148c6c685130a1e))) (q (q (w 0x68442f886b007e 0x1e5c3df8725190a 0x1b6c40686bf0fde 0x18bc1b281a110fe) (w 0x30e408683251c62 0x5940d981ed1b9e 0x297c5da43658086 0x32b420582d30c5f)) (q (w 0x102a330c0ff121e 0x21dc76f8cff0c5e 0xefc26b86610342 0x2a7c0678d8514d2) (w 0x65417a869b0c22 0x35407f800b154e 0x2f5a308cc7b1872 0x5f41cd8099012e)))) (q (q (q (w 0x2d9401d8b6f02fe 0x1ffc33f8af3068a 0x245c65886db0fde 0x35407f8195121e) (w 0x6cc1b28c7b1872 0x18be021863702ca 0x187c5bb825d04a5 0x1ae443d856d0ae2)) (q (w 0xe8c2f58e531006 0x21ac31e867f0d4e 0x1b6c3ff87ef10be 0x3214291886703da) (w 0x184431781a110fe 0x373c31b8aa706ca 0x7b602181650366 0x7b21b2ccf70a1d))) (q (q (w 0x51c71841ed8d2a 0x31ec0f686118296 0x7b60b280430366 0x3bda317c5a91ac1) (w 0x198648b89130b52 0x68443f8a4d1ded 0xbd406784bf0cc2 0x35407f8dcf1d2e)) (q (w 0x198663d8c391c62 0x1a8643b81a1121d 0x3b14051803b16bd 0x3364034808700aa) (w 0x1a5433046ed858e 0x30e463d86a10dda 0x6540f681b30086 0x204a330c63702ca))))) (q (q (q (q (w 0x2d94489803919da 0x2bcc33483450b52 0x33c17782d70cfe 0x387a388c0d501fe) (w 0x1c4425f84db06ca 0x10c40687970fd2 0x2a9c0218cb1122e 0x1ae41318e1086cb)) (q (w 0x325c1ad84c31006 0x3c1c353866b0746 0x1fbc42f886b0cfe 0x20343f486db0ffe) (w 0x3fc06782d7190a 0x684433887f01aa 0x6543768e3106ca 0x7b461c8c7b0d42))) (q (q (w 0x6cc6e786610c6e 0x143a335c04302ca 0x12fc26d8e1f1b1a 0x68440687970cd6) (w 0x6543768e3106ca 0x30e463d8dcf0d42 0x6cc330863703da 0x11021b2c04302ca)) (q (w 0x10c0b283650d36 0x137417c80ce86cb 0x38c407f80d506ca 0x7b40ca86370dda) (w 0x6cc3508c7b1872 0x31ec308804302ca 0x59602181650366 0x316a0d9c4cb1df1)))) (q (q (q (w 0x88c54c41ed85ba 0x3c4a17cc29d053e 0x31c21b2c5c103ae 0x3482220c00b02a2) (w 0x170c57f461183ba 0x171432946618ffa 0x2eac73b46538b86 0x1b6e31089248cd7)) (q (w 0x2efa388c529104d 0x19fc53941cb8396 0x70c0e547418762 0x1d0e1d88ad28397) (w 0x25223a8c6210c19 0x1d0e42689470e86 0x34123bbce9111a9 0x2d6c4aa4791969e))) (q (q (w 0x1ff669d86588f6b 0x32644888a5311a9 0x22ba400ca6d10d2 0x3b54438480394da) (w 0x206e6e3892e900b 0x222e4b081a11225 0x227643881a11211 0x213a445c88b10f5)) (q (w 0x2982457c8710332 0x2c7c57a8e4b1456 0x79c39148c394da 0x22744a6472394da) (w 0x23260418a42913b 0x1e46497879112c1 0x1e42478cc351e7d 0x1a7c5c0479194da)))))) (q (q (q (q (q (w 0x29b425788071a26 0x24760f58a488d3f 0x24961aa81e30661 0x1b5a4c2cce110f9) (w 0x36cc4b146d794da 0x273e3108ac4932f 0x278649684af12ad 0x2c12526c37314b9)) (q (w 0x32fc57a4a5388a6 0x21ca52fca6d129a 0x31ec48588510332 0x29b450b818c94c3) (w 0x354080812294d3 0x21b4257887c9533 0x2b161ad86c8953f 0x38c256ac2ab07ad))) (q (q (w 0x6546fc4aff810e 0x274e4e989149633 0x3c5a58dce8f07b9 0xd146344b4f895e) (w 0x2d7e041872296b7 0x3264488872311a9 0xbcc1218812973b 0x2efe0e78da29757)) (q (w 0xe4a5ebc1a110cd 0x38b25d5c3951756 0x80460b4be98a56 0x31c64ef88a4982f) (w 0x95a642c52b171d 0x23d264bc06900da 0x70a5ebc8ed17ae 0x2252658c149028a)))) (q (q (q (w 0xdda65fc149028a 0xe6c7314cc5835a 0x33fe12581be99c3 0x32a2690c173014d) (w 0x34ee1ec82a10736 0x35164bc81e711d1 0x25e44748b5f10f9 0x353608b817a96bf)) (q (w 0x285e5368a171d29 0x258a69dcd3b07b9 0x1f520d2c85b034a 0x2fc446f47658eca) (w 0x2bde5368af68fab 0x6323f9ca6d0fe5 0x29b40c8418d94da 0x143e536850e8323))) (q (q (w 0x16822d2ca6d0b49 0x29b40c745a194da 0x64e5368192831f 0x151a2a4ca6d0a91) (w 0x29b42a2454794da 0x168e53685a28a8b 0x144a2cfca6d0b3d 0x29b428a451394da)) (q (w 0x144653685108a2b 0x127a2a5ca6d0a95 0x29b4250449f94da 0x1276536849c8943) (w 0x128a24dca6d0935 0x29b452d44a394da 0x2666536899894b7 0x2bd2580ca6d1601))))) (q (q (q (q (w 0x29b45184af594da 0x2bce5368af29463 0x2cc2586ca6d1619 0x29b44d94b3194da) (w 0xf3e53683ce9367 0x203235fca6d0d7d 0x29b458f480d94da 0x203e536880e963f)) (q (w 0x108a5d4ca6d1751 0x29b450e442394da 0x2d1e5368b46943b 0x83a596ca6d1659) (w 0x29b437e420f94da 0x10ee536843a8dfb 0x26e25c9ca6d1725 0x29b45c049b994da))) (q (q (w 0x26f653689bc9703 0x2d0a5d9ca6d1765 0x29b44d14b4394da 0x2c9e5368b269347) (w 0x26da5f8ca6d1a21 0x29b45db49b794da 0x202e536880a976f 0x2d42595ca6d1655)) (q (w 0x29b47234b5194da 0x2b2e5368aca9a23 0x264a459ca6d1165 0x29b46f9499394da) (w 0x318e5368c629ad7 0x28826c2ca6d1d39 0x29b44e84a2194da 0x36265368e8893a3)))) (q (q (q (w 0x265245fca6d117d 0x29b4372499594da 0x36365368e9a8dcb 0x1dfa6d1ca6d1da1) (w 0x29b43ee477f94da 0x36ce5368f508fbb 0x344a6e3ca6d1e89 0x29b468e4d1394da)) (q (w 0x37ce5368ece9a3b 0x323a375ca6d0dd5 0x29b453d4c8f94da 0x38065368f4e94f7) (w 0x2da2590ca6d1641 0x29b40214b6994da 0x1e9653687a48087 0x35720b2ca6d02c9))) (q (q (w 0x29b431b4d5d94da 0x38165368f428c6f 0x27125efca6d17bd 0x29b475549c594da) (w 0x29b65368e949c13 0xcec0e08027053d 0x9c6ce41c185ea 0x384675a8dec9b3b)) (q (w 0x144a70bc7a31bd9 0x19ac4324e2d8f36 0x286428a466b9b92 0x81601482049c83) (w 0x58e14c81630535 0x1c1a723ce9f1d4d 0x90c1404e538486 0x395e034817c9cab))))))) (q (q (q (q (q (q (w 0x39de29685330ed1 0x21fc73dc0831275 0x3a26257893a9cfb 0x1aa746c0830941) (w 0x15842d1406b8c66 0x4cc0c74e91894e 0x3a6e07186ce9d2b 0x21fa6c7c14d1b1d)) (q (w 0x2dc3af4e9d8342 0x8341464e9f89d2 0x741068c509d4f 0xa4414780af0096) (w 0x271c3928191031e 0x2ce471a4c518616 0x1b3a71ace150da2 0xa3c057801d0096))) (q (q (w 0x1c7c536818f0522 0xfba38fc0830de6 0x7ee0fd85f706de 0xf6a1f7cea71c41) (w 0x31463ad83dd18a2 0x38c08880ad0319 0x38e6ff87a8815b 0x341c0504e218b3e)) (q (w 0x3882754c11501b6 0x2b1c64f4e218a46 0x2b1e1e283c302de 0x37b437d8e7b0325) (w 0x3aae096887f01c2 0x327404f811907d9 0xb3c64f4ead922e 0x45c06c809f1e72)))) (q (q (q (w 0x3aac4684eb5822a 0x20e403480591d5a 0x3ab61b88c9e9d57 0x262416482cf0256) (w 0x3ad4050809f0306 0x3ccc49d4ecf92ea 0xc0c27e83229da3 0x146c7688959029a)) (q (w 0x260464f83710256 0x1b456382d5059e 0x3ab227ec85d02d2 0x13f41f28ead86e6) (w 0x945638ecf00da 0x3aac3d380270206 0x217441c89170186 0x2b1e13189ac89fb))) (q (q (w 0xe1c2a486bd0092 0x1e7c5158193070a 0x1ea43d589c70db2 0x4fc2b1859f0f66) (w 0x14f427a855512b2 0x1294095851b0886 0x9408288eb014a 0x24a44b980130206)) (q (w 0x6c563402581c2 0xe1c2a486bd0092 0x1e7c5158193070a 0x1ea43d589c70db2) (w 0x158c2cf8a290f66 0x15544a58959027e 0x404252851b11d6 0x29409580ff018e))))) (q (q (q (q (w 0x82401280390f4e 0xf0c0ba8179193e 0x2e341f289010736 0x1a4070892912e6) (w 0x1dc2012c06d1d5a 0x325c2ff893b0106 0xc8c062830318b2 0x13ec4d0894b0d1a)) (q (w 0x34bc3bf8f530a36 0x260464f80d90786 0xb54167809711a2 0x3ab401282a10586) (w 0x21fc4ba806d00de 0xb3c75d402590ba 0x5ec1e283c3193e 0x9642e80251d6a))) (q (q (w 0x5f4181c9890255 0x25643e989ce8d1b 0x186c2ab880f12fe 0x260453388d11276) (w 0x341c043805b00ba 0x2ec06d80df0f4e 0x9c4ba80a70d1a 0x1a3637d8dec8177)) (q (w 0x256409f87718326 0x5e43d380c70aaa 0x327c01c80bb00a2 0x2e341f289010786) (w 0x3ab4013807501c2 0x327c06c8be680a3 0x146028808f059e 0x1b41e28d4d1e71)))) (q (q (q (w 0x217427e802500a2 0x21fc0cf819b1072 0x9674e8917032a 0x2ee44c08ed112b1) (w 0x146c22189c31a0e 0xb3c01c8129014e 0x25d406d80d9193e 0x3cea028cd931d5a)) (q (w 0x144090817b0072 0x327a028cd931d5a 0x3640ba80bb991a 0x346c64f44fd9d5a) (w 0x13f40908039012e 0x21746c98ead00a2 0x245c0ca887f0336 0x327a028c0251d3a))) (q (q (w 0x3ab40908039185e 0x5ac06c80ba89fb 0x29a05dcead09fa 0x2ea27ec1231312) (w 0x6540cd885d1b26 0x1440128e9d122e 0x67c43f402590fe 0x60a012c0251072)) (q (w 0x1ffc55040518136 0xe8c35f8dff0eb6 0x273e5158b1e8177 0x28a60be811f014d) (w 0x944b24aa180de 0x2b1e4e38190804b 0x10aa5c6c2371659 0x14d42d04bb98d2e)))))) (q (q (q (q (q (w 0x316613286d097cf 0xf741ec820b1671 0x325e5f08908991b 0x346e17a80c30731) (w 0x11a26a6ca3b0a95 0x2b7274ec14f018e 0x131c57b4add8cfe 0x3ad672081929d57)) (q (w 0x152a75dc79b0b15 0x246a84ecf898e 0x34d669a8d51801a 0x23fa768ccb91761) (w 0x16a44b24ed585c2 0x3bae3d18d049dbb 0x95e12b80630881 0x3bc633d8abb1845))) (q (q (w 0x9ae1358263070d 0x37a23bbce8f0eed 0x1340f64e8f833a 0x95c12a41ed816a) (w 0x95e6ff884084ab 0x37d447d8a2111a5 0x37d626385469083 0x32aa77bc4c70a29)) (q (w 0x1fa44064ef98576 0xb5c3f04eff8cd2 0x3c4e3ef880e9e0f 0x1442773cee71209) (w 0x277278bc52901d2 0x277640782570fbe 0x2bc26cdc2451b35 0x1e6c28a4af1833a)))) (q (q (q (w 0x3c9607b86fc9e3b 0x1e040c9850d0945 0x31866308b1e9e57 0x159c2a5858f1d65) (w 0x10642078a3b0ad2 0x114c3fa8b1f15f2 0x16fc2dc8bb28b1f 0x6dc0dd860e9d67)) (q (w 0x3acc1f8858e9e63 0x1f4479884c70fea 0x64a2c7c453163e 0x126428a47f58106) (w 0x398a759c54b0326 0xbcc6bf4f31877a 0x1f346f74d7f9b22 0x37be59c8af30d52))) (q (q (w 0x241c44b89411abe 0x337c1f64f359296 0x337e12682c51952 0x28925b1cb630d7d) (w 0x2e143834f378d2a 0x392414c8c3d0bb6 0xcc05245db849a 0x38ac7114b858112)) (q (w 0x68c49f4e4993e6 0x68e42683731052 0x21bc426819b127d 0x322449f40e581ca) (w 0xee41f483711052 0x68a644c0e5032a 0xb3c1f583ed077a 0x3947858c890e0e))))) (q (q (q (q (w 0x2b9440740e5832a 0x3960728e028347 0x3994460877f127d 0x27d23bfce1f13ae) (w 0x1d4a4fac0370206 0xd145b14ae59bfe 0x27a644c0e50242 0x1bcc3a983db0542)) (q (w 0x32240708027031a 0x5bc4838707006e 0xef41e083bf02d6 0x4b443780e50736) (w 0x158c2d0416b9c56 0x380e28d893f1913 0x21bc07280e10df9 0x3947014e65825a))) (q (q (w 0x2ce47264e038f52 0xf6429585310b46 0xd146448563161e 0x1ea47018129127e) (w 0x1bd43798a3b0ea6 0x39448d88971282 0x8240a6893d025a 0x39943bf8e2b006e)) (q (w 0x1e44954e4d920e 0x300c1d786c91c86 0x246c44b894107b2 0x236c1a28ae501ca) (w 0x21bc0c7818d0412 0x1af279dc0e5025a 0x71c1d783db04d2 0x1d6c51586cd180a)))) (q (q (q (w 0x2c3c3d987ab0092 0x1e7c49f8c890ac6 0x3cec094851b1c06 0x39340c7818d01da) (w 0x246c44b8941120e 0x4c096886f01ca 0x38ac01b820911b6 0x1dfc0a6893d1cca)) (q (w 0x39361b98b24806f 0x39964a48e79014d 0xde3bf8e4d006d 0x3640b483c70e0d) (w 0x82c331832c878f 0x1e3c36483dd09a2 0x390c27583af068a 0x1af41e381210006))) (q (q (w 0x3b402486b7180a 0x1d6c515807501c2 0x1eac0c7818d0a92 0x1bcc39a879f0f66) (w 0x158c7018c89140a 0x246c44b89410a36 0x24f4096886f01ca 0xdc46d8013029a)) (q (w 0x24fc3bf8e2b0066 0x48a502c61f120e 0x63403a80e1078e 0xf1e09680e5031e) (w 0xa841538b851485 0x1da459c834d07ba 0x139c252843508de 0x151c35e8c890b46)))))))) (q (q (q (q (q (q (q (w 0x48a2a3c5630a92 0x29c0528169004e 0x38644a44f3b8066 0x1d4c3d485469c33) (w 0x1bd43798a3b1456 0x250430f8a05078e 0x21bc072891b112e 0x236c0a6893d025a)) (q (w 0x1dfc7158033006e 0x16221e3c907127e 0x151e07080271d72 0x63c2d180751d71) (w 0x1d4c3ac86f313ee 0x151c094834507ba 0x4b407281690ac6 0x38ac019814d127a))) (q (q (w 0x28164c5818c8a8f 0x48c1a280e107ba 0x4b407285470256 0x32222a3ce2b0066) (w 0xd141ee875913ee 0x3ae628d890701ca 0x3840c686f31c05 0x24f4096886f01ca)) (q (w 0x1b227a1c77f029a 0x1241ee8e43069a 0x63c0c68b0f0eb6 0x1bcc3cf87b3075a) (w 0x158c7018c891462 0x48406c870704ba 0x151c28d8eb91e86 0x39448d88971282)))) (q (q (q (w 0x53449e812d10de 0x38ac019803711b6 0x151e483893f0efe 0x29c72a8d071c31) (w 0x36c06c81690e0e 0xa8471580331286 0x1b2410b86ac82d3 0xf646028e43075e)) (q (w 0x1d6c515899b0092 0x1eb40c7818d161e 0x1bcc3cf87b30f56 0xd142b18e031912) (w 0x250428d8f430242 0x21bc072891b112e 0x236c0a6893d025a 0x5a449f8e2b0066))) (q (q (w 0xdc48383c70a8e 0x16223cfc77f02d6 0x3cec07084a50ac6 0xa840b4879f0246) (w 0x39448383c70a8e 0x53449e812d10de 0x38ac019803702d6 0x1c1a0b4c93f0efe)) (q (w 0xdc0b48d93185e 0x5a61e08ee4806f 0x3b8a0b5c1ab006d 0x39643b443c78122) (w 0xbac298852b0cfe 0x157439685a10b46 0x9940bf86c90da2 0x1ea41ec839b0612))))) (q (q (q (q (w 0x1bcc0548a2b0ea6 0x2c044cc810b0dea 0xd1407080270322 0x225c4a0812b0246) (w 0xde446d80e51236 0x275c72689070412 0x25222a3c07510de 0x23043bfcd070dca)) (q (w 0x1a40438223014e 0x250c08581c90252 0x393448388db01ca 0x151c06a80db13ae) (w 0x6ac49f803902d6 0x29c2258d328f3f 0x4a411182290efe 0x224013802b1182))) (q (q (w 0x250c2a380db0f3e 0x24fc0d588db01ca 0x275c72689070072 0x1c7c3b4454782d6) (w 0xf74355875309e2 0x168425584a7144a 0x31443d987f90b4a 0x39448d88971282)) (q (w 0x275c7268907127e 0x17dc32d471f8a36 0x48406d853c8eff 0x29a3cfc229088e) (w 0x341a25cc06f0972 0x1eae0d583c701b6 0x1ab40708ac70ff1 0x1eac32d85e30f3e)))) (q (q (q (w 0x6ac0728943144a 0x5ac4eb8e4d0072 0x21bc2a3851b00ea 0x1eae0728bde8f3f) (w 0x1eb61cd855d02fd 0x241c49f8a250f55 0x146c3d5c9d71c9a 0x1e7e3cf89490a8e)) (q (w 0x24aa3fcc0d502f9 0xa8415f88c10e3e 0x21bc03a85470f3e 0x39451289cc8a8f) (w 0x289454d471f920e 0x3944a1898902fe 0xbe4521479f920e 0x48c10e80e114da))) (q (q (w 0x1d6c4e3879f0256 0x269406d892b0f66 0x39e405284a51a0e 0x3944a187ab1292) (w 0xe40e8893f0356 0x5ac4eb8e4d120e 0x2f4a17cc54710de 0xcc400c80450612)) (q (w 0x271c39f8191065e 0x15742d185890f66 0xf641cd826502fe 0x1b3c749458987ba) (w 0x6402280b50286 0x63419783310b46 0x1bcc39a89f70322 0x12942c487530eb2)))))) (q (q (q (q (q (w 0x38405285310a56 0x4ac09183450446 0x39448d88971282 0x6ac0ad837911b6) (w 0x241c01c8209127e 0x21bc0b589d71c9a 0x1e7e17c851b0a8e 0x724205843d0061)) (q (w 0x87404f806900de 0xe40d581170446 0x2baa018c0d501b6 0x45e04f822b00de) (w 0x24ac3a986f314d9 0x45c15f88c10e3e 0x4a4070810b005a 0x250c68389490062))) (q (q (w 0x275c72681ab01ca 0x146c2a3886f0072 0x1e7c06a80db05f2 0x102c017844a8063) (w 0x1a403781290392 0x2940508223044e 0x1e7c06d80d50062 0x250c2a382f90a36)) (q (w 0x2bd2017c0390356 0x34bc2ae80318a36 0x5a40728a8102fe 0x2eac18080d913ae) (w 0x6ac49f89430726 0x1c4eb802f02d2 0xa845a841178066 0x6ac01b8116844f)))) (q (q (q (w 0xe547248e52822f 0x6ac01b81170dbe 0x45e4eb802f02d2 0x27ca17cc3451d49) (w 0x1b40bd80d51d6e 0xdc4eb802f02d2 0x80c052444b8356 0x157428d89890b42)) (q (w 0x5ec0348e488407 0x6ac01b870701b2 0x112c4eb802f02d2 0xf7415385888897) (w 0x151e2d187b30eb6 0xa8449580831331 0x241c2a384a5014a 0x225c4a0834506e2))) (q (q (w 0x21bc46d80e51236 0x1c1c2ae80e11182 0x5fc225803300da 0x6ac08b803702f6) (w 0x24fc4eb802f02d2 0x241c51282028a8f 0x1c1c2a38d2f164a 0x250c0bf817b00da)) (q (w 0xbc0b4893f01ca 0xcc0d5803713ae 0x207449545478896 0x604754855d1292) (w 0x151c06c870700da 0x24fc072894301c2 0x275c017816910de 0x6ac08b80371182))))) (q (q (q (q (w 0x24ac17c89068a8f 0x341c16481291292 0x28404f855d1312 0x364383806d0302) (w 0x6ac072894301b6 0xdc4101890685f3 0x48c03683450e0e 0xbe40bf817b0242)) (q (w 0x250c22580330a8e 0xbc0b4893f01ca 0x45c01b88c113ae 0x79c79a40378356) (w 0x12c417582b30cbe 0x1c0c3b3872d0e56 0x99410581c70d92 0xf741ec832f0662))) (q (q (w 0x16842d185310a56 0xfac1828907144a 0x1574036808f0e0e 0x1d4c3d4817f02f6) (w 0x2a406a899b0da6 0x38ac08586f70de6 0x250407080270322 0x236c072891b112e)) (q (w 0x21bc49f81ab06f2 0x1d44eb802f02d2 0xc40914117806e 0x5fc0bd855d011a) (w 0x5a449f81ab01ca 0x45c01b89d7005e 0x12942578e64811b 0x29c6838948822f)))) (q (q (q (w 0x1ecc62882a10556 0x230449581170b46 0x225c4a080330112 0x1d407289431236) (w 0x27cc02d8394822f 0x15746c98907022e 0x364383806d0302 0x5ac04680db01aa)) (q (w 0xbc0b4886f006e 0xbe4eb81ab127e 0x20a201bc3bd0729 0xbc426408d805e) (w 0xeec15b8ca8822f 0xac214416b8486 0xee41dd87068407 0xbe63e9880e8567))) (q (q (w 0x1884214cdff1651 0xd3c046884c8897 0x3944c982570762 0x19ac39c408d91b6) (w 0x162671e893e8a8f 0x81614d82050531 0x175438fc9bb101d 0x81e01482068f3f)) (q (w 0xfb416782b307d1 0x207679e85a28f57 0x14b403e812f1c15 0x296c37e86d7086a) (w 0x19ac42685751642 0x6c449f81af1052 0x225c4a089d70f56 0x21bc46080e51236))))))) (q (q (q (q (q (q (w 0x241c155808c8a5b 0xc02296c8c10a5a 0x6c478547ab819a 0x2a6e1b88e5a934b) (w 0x394437866b142d 0x26944eb4ac791b6 0x2bca4d2c52d1536 0x269429683451a2e)) (q (w 0x79c4a286911296 0xcc2575c8c111b6 0x2b1c4954b018cd6 0xd1446089a515d6) (w 0xaac12b49a58a5a 0xd144d2890715d7 0x14b607288c10a5a 0x1b2a4d2c0b10d95))) (q (q (w 0x93469d4b298612 0x34ce25785a497a7 0x19aa701cae517a5 0x1cfc4268331005e) (w 0x37fc3a986bf1606 0x236c0728907144a 0x38f40d88df89c17 0xcc43358e19927e)) (q (w 0x382c29688db13ae 0x1ffc4a3880d0da6 0x38f468f4e2b9bfe 0x38ac49f8345128e) (w 0x275c2968dff0ffe 0x31144374e2b9c16 0x21344e38075127a 0xef43e2829b1b56)))) (q (q (q (w 0x2fcc1c885d5145e 0x352c33a85a70bca 0xde40728691128a 0x5ac12682830c7a) (w 0x275c705852d1c56 0x352c6a48aa68f8b 0x36040b5824d0566 0x382c715824d0f8a)) (q (w 0x1f164eb852d0c7a 0x275c296824d12d1 0x38624b4c7c503ba 0x1bf46ff866b0ffe) (w 0x251c4eb852d01ca 0x28be096886f12d2 0xf9c1a28a9b0a8d 0x250c46d8bab057a))) (q (q (w 0xe54121839305ae 0x151e4eb852d145e 0x12fc2a085591279 0x11343f18a950aba) (w 0x1f4c3f486210c1a 0x37fc407880d0ffe 0xb5c11685471296 0x275c5178393072a)) (q (w 0x251a2a3c969128e 0x275c2a389690b12 0x15d43a14547939e 0x20745934559909a) (w 0x12cc29985a48b13 0xabc15685891c6a 0x20a41a78bf1191a 0x25042ac8621005e))))) (q (q (q (q (w 0x236c072891b112e 0x151c48387c50c7a 0x1ffc3d487530bfe 0x296a299cdff127e) (w 0x39443782570652 0x1d412682990542 0x14cc4a381dd1392 0x14b43e28547120e)) (q (w 0x2dea296c8db13ae 0x10f41014533842e 0x7dc3bf829d0bc2 0x28943f842038bee) (w 0x193c654839b0566 0x14b44a489d70bc6 0x153c55f45478c3e 0x27cc2338bf30196))) (q (q (w 0x32a40148ab1062a 0x18743288ab7146a 0x153e126861718fe 0x213439d814d184d) (w 0x1ae41cd83b11836 0x28941ee87551456 0x39415082c5120e 0x275c12686170c3e)) (q (w 0x196a2acc52d1292 0x30f438385470a9e 0x33b412686170ab2 0x151e296894913ae) (w 0x153e32a8e0d195d 0xa841628b51120d 0x14b44a488db01ca 0x1aa44ce8d3a8ab3)))) (q (q (q (w 0xacc2f18907144a 0x15646548c3d0a9e 0x14b44a489d701ca 0x37fc4e045898a8e) (w 0x19423a1ca250ca3 0x1d0c1598a37068a 0x15645df8caf0bc6 0x357c2a385890486)) (q (w 0x151e296894913ae 0x90c65785e30ca1 0x196a2c4c2c5049a 0x58c14d8cbb1b5a) (w 0x369a3e2c2c5040a 0xef4426893f0aea 0x16241a283e70736 0x25244eb82c50f8a))) (q (q (w 0x178c3a145898a5a 0x275c1268243195e 0x32ba3e2c52d1292 0x8140b181cf1c06) (w 0x25244eb80e50f8a 0x89c51289070a5a 0x236c0728589120e 0x37b2113c5471296)) (q (w 0x19fc11345478f02 0x36ac73342279296 0x28944268bf314e6 0xacc0b48315120e) (w 0x357c2ac8ca90736 0x2a9c2ed81d101ca 0x16bc126852d1292 0x26ca0b4c9d7044e)))))) (q (q (q (q (q (w 0xdc45d2422786ae 0x16261a88b628ab3 0x196c2edc2a10119 0x39dc59c8b968fe3) (w 0x21340178829069e 0x225c4a085710aea 0x230415388db1236 0x37fc3a9808d127e)) (q (w 0x39449f89b90dae 0x2daa046c169094a 0x15d449e884d029a 0x157404689070ac6) (w 0x3944eb893f0dae 0xd14714408d894a 0x2a3a0b4c2b307ce 0x5a411483e71abe))) (q (q (w 0x196430f865b0bc6 0x37fc3ff87ef05aa 0x178c6af874282d3 0x275c0b489070fe2) (w 0x236046852d1292 0x5a629682d51291 0x4ba3a1c4530345 0x1fc60c7819101e6)) (q (w 0x13dc2a680cb09bd 0x3945128b6289bf 0x2b9458144f7920e 0x13da2a6c90701ca) (w 0x345c64744f78736 0x1ea407281b1127e 0x8a442683ed1bfe 0x13dc15983bd05a2)))) (q (q (q (w 0xace4eb852d1292 0x1bdc4cd8d170d59 0xddc540812d031a 0xd1443781b10cd6) (w 0x275c07283eb07ce 0x45a1bbc2b30bc6 0x2c0c08b44f78a9a 0x3b2439c411795ca)) (q (w 0x2c6c60586fd14b6 0x1a2c136454d9806 0xcc435480450032 0x266c0c68191065e) (w 0x1d4c3ab86f30e6a 0x225c4a0866b0a9a 0xde446d80e51236 0x178c4eb808d0cbe))) (q (q (w 0x15364378a25120e 0x153208bc0e5022d 0x63a27bca2509ee 0x1a442fe454d8d1a) (w 0x290c77c8ca9049a 0x2524046837709ee 0xdde15989d70a5a 0x1f1433e8c311c65)) (q (w 0x32a451b824b1a56 0x252415989d7011a 0x1f161bb82290a5a 0x79c1a881171601) (w 0x230435f873f11b6 0x25242fb89450f8a 0x8a41f389070a5a 0x13da08bc2b306ee))))) (q (q (q (q (w 0x45c296894905aa 0x241c51282568567 0xa841598a43058a 0x14b44a480e5022e) (w 0x5a42ed8906822f 0xace5d2866a82d3 0x236c1968333068a 0x2b1a1bbc52d1292)) (q (w 0xbc4958829069e 0xbe46d81e711b6 0xbc4268f371605 0x1d6c04680e5120e) (w 0x29b4437402f8d7e 0x252227bc0e5064e 0x2dfa159c52d0566 0xacc5638a9b0362))) (q (q (w 0xddc49584f70662 0x236c0f3852d1292 0x271c39f802f13ae 0x113424f402f8d7e) (w 0x197c0178a7e8567 0x11f42a7402f811a 0xe640a283ca86ef 0x7444ef89f319be)) (q (w 0x2e2c10281f50126 0x359432d89430d22 0xa6c14c86550c62 0x23408b8377049a) (w 0x2304296894902d2 0x28da017c9d7005e 0x291c6ae408d86e2 0x5a6229854a822f)))) (q (q (q (w 0x2364473847d898e 0x11f443f44f791ba 0x14b6436887110f6 0x116a2a7c9cf0d79) (w 0x2cec48845db88de 0x147429087688bef 0x1f162a387fa8c63 0xfac1f482231e01)) (q (w 0x20762ba86d68ff7 0x105c414ce2d1bd9 0x9941878a84909b 0x2b40888215002a) (w 0x560c8811307ba 0x202a056c3a30a9d 0x79c53441118cfe 0x33c25f8bb28227))) (q (q (w 0x92c4be87b10b52 0x8564bc839917e6 0x26f437e850d1765 0xe346a5897d0b52) (w 0x21f40cc8215025a 0x2aec4a489811af2 0x1a6c42d89150d2a 0x3bb41df83b9063e)) (q (w 0x7cc0ee89711aee 0x8560ff897903fa 0x36ac03a8e1112ad 0x66413882771582) (w 0xf0442d83bb122a 0xe62187c21510fa 0x9c4187850d867a 0x7f45f74215842a))))))))) (q (q (q (q (q (q (q (q (w 0x5243d8430f842a 0xcf41c84897828a 0xe4219ec2150486 0x3aac4c0405f80be) (w 0x15ac34d86951292 0x17c3d8814f12ae 0x7cc4b8833d1aee 0x225c42d812d042a)) (q (w 0x367a02fc1fd061e 0x9dc7764215852a 0xa5618c82991976 0x320a187c3370685) (w 0x28d419bc80d0fd2 0xcda19ec2bf05ae 0x90c14c82790c2e 0x1a64553833d1dda))) (q (q (w 0xbb416b805f0d2a 0xd0c14a830e866f 0x3bb2187c05f066e 0x371a19ec36906de) (w 0x90c19e88370a52 0xd1434d8949061e 0x17c34a83370686 0x1d4c00a83d880bf)) (q (w 0x1bf402286e90df6 0x67452d8ded1bfe 0x25bc458892710fa 0x1a6c4a44015922a) (w 0x384187c0150a52 0x20dc1b5805f068a 0x296a19bc33d1dda 0xd9c187436b833a)))) (q (q (q (w 0x17c1a280e1066e 0xe42187c33d106e 0xcd41878243052a 0x1ec214ac05f0672) (w 0x17c14f8d9d00b2 0x66450283da861f 0x354415083b9122a 0xe6c4b88ac116e2)) (q (w 0x16442d812d10fa 0x7cc0fe87b1112e 0x346c0708399061e 0x21c0e0430f80be) (w 0x17c187833b053e 0xa7c02c81c0861f 0xc3c1c883950676 0x6844b141c180be))) (q (q (w 0xa741508993061f 0x24541cd887d0682 0x295c6a8433580be 0x90c4b883350772) (w 0xdac48a43358382 0x1ec407f8043106e 0x38419a8075004e 0x70402f824b10fa)) (q (w 0x1a6c07f8108866b 0x17c12580270f62 0x24541b080148213 0x20dc29482c3002b) (w 0x252406187b10206 0x38434d833f0726 0x70419a805f0496 0x25242948014866f))))) (q (q (q (q (w 0xcdc14e4015906e 0x4260e083350212 0x3fc10a869b0029 0xcd408481fd0f62) (w 0x17c14a824b01c2 0x22bc48440158382 0x3fe17c860e80bf 0x162c2898eb110e1)) (q (w 0x7061a888ec8213 0x23ac43f8025179d 0x255c09f88fe842b 0xbe678c890a852b) (w 0x2dba19ac47b1741 0x155430f8997088a 0xe4c11686770c1a 0xf64150839b072a))) (q (q (w 0x53446f895d16a2 0x1afc3ad8a2d1216 0x258434a880f0fa6 0x2cc40d6882c866f) (w 0xdc16b82f30ff6 0x237c4ae8b4b077a 0xce6349893f0d2a 0x12fc28a818910e5)) (q (w 0x18c56f87e08677 0x128c19d846910e6 0x1e043cd873f082e 0xcdc6f686bf125e) (w 0x11340a68339145a 0x1a4c49f869511be 0x278a19bc69112be 0xe6c16b83d713a2)))) (q (q (q (w 0x18c25183950732 0x1134497846d082e 0x242c349893f11be 0x1d6c6f68781145a) (w 0xcee34a86bf0e7e 0x2cfa19ec69112be 0x64c0ca882d00ea 0x11fc07b85b515e2)) (q (w 0x3b2c2358873090a 0x1bec19e812d00c2 0x1a5446f890b1bda 0xcf619b8693127e) (w 0xcfe4b1899719f5 0x11fc1f586610542 0x11ac0ca87db0802 0x18407b86fd1bfe))) (q (q (w 0xef419c8873025a 0x1a5446f8337067a 0x1a444af8693127e 0xce6030846c866f) (w 0x1e8c2a48a5110e5 0xdc531894d1bda 0x113419c846d00c6 0x1a444af833b0673)) (q (w 0x1ce416b8c228677 0x36cc35485090cfa 0x120c56d8963131a 0x11ac25f840108fe) (w 0xcec09680610a96 0x37b46ff87a30fde 0x25744a68339145a 0x24fc34a88df089a)))))) (q (q (q (q (q (w 0x186348895f0d26 0x5344398a611e49 0x1a4c49f88df025a 0x155219cc69500c2) (w 0x19c433783930642 0xcee13e86388643 0x2b8a19bc3371895 0x29544628963132e)) (q (w 0xcdc0e78277040a 0x1a444af838b0676 0xb5c485869511be 0xce403086770aaa) (w 0x29544cb81a280c3 0x73c116826f04ea 0x1afa0d1c9610d22 0x23140f38337966a))) (q (q (w 0xce4439816b01ee 0x113416b81a3072a 0x1a4c49f869511be 0x44a19dc69112be) (w 0x231407b8345032a 0x90c439870b0ff6 0xe4c1c8812d0672 0x257c0eb81d50676)) (q (w 0x24fc34a88df0d22 0x4cc79241138d26 0x6540d6885110e6 0xd5c51683e9105a) (w 0x257a19dc8df068a 0x318a19ec691067e 0x231411b833f83ce 0xa8413c833d1892)))) (q (q (q (w 0x37fc3ed869511be 0x9e64b0869112be 0x23140f38dd910e5 0x1afc39f8279040a) (w 0x11340d188df039e 0x1a444af88f50676 0xcf634a8693127e 0x107415480451359)) (q (w 0x2b2c5248c63117e 0x258c11b81e70e46 0x9f41028a55118a 0xcf43df839b04ee) (w 0x73c47a81a3101a 0x11344ad891f04ba 0x1a4c49f869511be 0xcf64b0869112be))) (q (q (w 0x1841e083390de1 0x75419e81130776 0x1d4c53083d880c3 0x242c34c8a2d1bfe) (w 0x265c3e78b048227 0x16a452a867f12c6 0xf04089896112be 0x259422681cf0776)) (q (w 0x9f413b839b00c2 0x17547308a428673 0x203407f87bf046e 0x16a452a8963131a) (w 0x37c4199433d92be 0x1cfc521829903ba 0xd0617086bf1596 0x1a5c34c893f11be))))) (q (q (q (q (w 0xce447a833d06cf 0xe6c13b827d04e2 0x25942268961039e 0xd044b0433980c2) (w 0x2ec447a8697127e 0x1a6446f81d50672 0xfaa1a0c06112ca 0x242c42883e7198a)) (q (w 0x73c0ea83a30752 0x23d41a0836b8d32 0x1a6419c81d51762 0x96c516434180c2) (w 0x19542f186a9068a 0x1fbc3e9860d132e 0x8b44b08dff101e 0xe0c3a38b1e84b7))) (q (q (w 0x395447a82e106d6 0x9d4139867f04b6 0x237c1a0822d00c6 0x1844b2844d0d32) (w 0x8b407f40638672 0x1134031895f0b52 0xd064b0806112ca 0xa6430f8d47132d)) (q (w 0x1f445218609040a 0x73c07f8b1f046e 0xd044af85a903ae 0x2584226896500c6) (w 0x19fc334436b80c2 0x2c7c222c7e70803 0x23d4235c39105ae 0x257c2d4834106d6)))) (q (q (q (w 0x2584030896500c6 0x16a477f40638672 0x1a6416b895f0683 0xdae4b28bb10722) (w 0x265c236c2bb1485 0x258407f8609046e 0x2a522c5cb1f0fa2 0x198657987390a12)) (q (w 0x24fc46f833b05c2 0x16a44af86970d32 0x113458f87e70b16 0x259433f836b11ea) (w 0x18419c806304de 0x2792030c1d512c2 0xb744858c5b07de 0x19a416580b905c2))) (q (q (w 0x19fc4cb80491766 0x1f9c5068d0b13b6 0x203c63187530fa2 0x247c12e8dff163e) (w 0x8dc07f895b113e 0x9dc137846b11ea 0x24ba031c9610542 0x24fc40789bb1d02)) (q (w 0x1a54349895f11be 0x18e03189650d22 0x1a6434a8edd12bd 0x24fc19d86608673) (w 0x257c47a869705c2 0x75432f85a91762 0x2c7c3f3833911be 0x258c1658a2c86d7))))))) (q (q (q (q (q (q (w 0x180c16b8cfb065a 0x23d40f389cb0722 0x2594348827912be 0x1f7c506873f06d6) (w 0x9dc150880f0d7e 0x18c19c88df04de 0x18e15c8961118a 0x259433f83a30895)) (q (w 0x1114728836a84df 0x242c4b08b1f05c2 0x187c33f8cf284f3 0x258a19cc1cf14aa) (w 0x237c34c833904de 0x37fc3ff890b04f2 0x9be32f896100c6 0x24fc2d4869712bd))) (q (q (w 0x21cc17080f7088a 0x10c1a288df1b5e 0x1afc39f826f07ce 0x9be4b08063163e) (w 0xe1a13cc36712c1 0x231411b8acb03da 0x26ec2ea81dd0532 0x2c7c407898d0e8e)) (q (w 0x295419e85a912c6 0x9740e7827912be 0x18c4b0895b123e 0x9bc138827d0736) (w 0x179413e8a6e83db 0xc947828bb10bc6 0x33f2137c65f03aa 0x9f452a8963132e)))) (q (q (q (w 0x11ac4af8063039e 0x9bc46f80431216 0x231440787df1376 0x16a403181ed11ea) (w 0x37ca137c96112be 0xe6c1e0850d1b56 0x9bc6548299040a 0x7b447a865f039e)) (q (w 0xf04089426f80c6 0x1a645d8839b0776 0x23d432f81d504de 0x15444a6411383da) (w 0x18045d984bf098e 0x19fc6d386b90aba 0x321a137cb1f1456 0x3b2c439801316c2))) (q (q (w 0x159c16b82e30726 0x11645b48a9514c6 0x247c4a684c708a2 0x1f9c33f895b113e) (w 0x1bf4610890a84f3 0x214443983b101ee 0xc041c9812d029a 0x96c13782791966)) (q (w 0x1a5c34c893f11be 0x197c33f8b1f12c2 0x182a12dcded0f36 0x257c52a85a9132e) (w 0x90c58f87d104b6 0x8b4138824704ea 0x7540f688f50226 0x18c0308961039e))))) (q (q (q (q (w 0x242c0d880a280c3 0x129403a82ab105a 0x2e043918c63152e 0x2922089c8c503ce) (w 0x78c49281ed8a16 0x1cfc3f68c79038e 0x11bc4dd8db30e8e 0xcec58f86bf1702)) (q (w 0x90c47a81a3101e 0x8b413882730226 0x256c44f891f04ba 0x24fc34a88df00c6) (w 0x26344b0895f0d26 0x44e03089650d22 0x26ec0d1cd3d125d 0x44c10288c5101e))) (q (q (w 0x1a5446f8063039e 0x26344af8693127e 0x44e03089650d22 0x278c1968b5b1215) (w 0x1b0212dc39105ae 0x1b2405880f90092 0xcc419687230c1a 0x23d419d823713ce)) (q (w 0x1cfc0d185ed04b6 0x1afc3ff87d11376 0x79c6ff8b1f101e 0x9f413a8205118a) (w 0x44c4b18a550c3e 0x1a4c4af88df127e 0x1844b286910d2a 0x227c48f825d039e)))) (q (q (q (w 0x186031896112b6 0xa32031c2e11659 0x281c46641138556 0x96e1608c3c8347) (w 0x9766d78a131759 0x144c28a84e709a5 0xe7c623818e84df 0x271c0798347069a)) (q (w 0x1afc52d82571326 0xe141ce86c884e7 0x3a1213cc18b1c86 0x9e437e873917f2) (w 0x9e635f86d9135a 0x9e2146c2690669 0xe7c1a6807900fe 0x1d4c1ed83dd04e6))) (q (q (w 0x22ac23442739bfe 0x2f0a19cc00b029e 0xb4464f433b8186 0x6ac68042cb8596) (w 0xa6c10d89c885a3 0x3240a9421b849a 0xfa418987fa82a7 0x4942248ad8867b)) (q (w 0x5140bd43678242 0x14604e805086d7 0x29a04ec0830945 0x39045e743878362) (w 0xaec40943ef81ee 0xbb477d8299088b 0x116625788b288a3 0x20ca235c7eb0a21)))))) (q (q (q (q (q (w 0x143643c895f033e 0x20b4439819d05f1 0x293c4af419d9872 0x21b45dd887c85f3) (w 0x328c288458b90f6 0x1806406879715ea 0x3bda301c2ab15ad 0x121402b4661882e)) (q (w 0x19be64b890680af 0x19c64268a450a21 0xf6a374c82512c5 0x186a385c9151d46) (w 0x3434439461b88c6 0x29840a48e568f63 0x20c43c47cf832a 0x1a86350895c8fd7))) (q (q (w 0x19423f6c24d0c2d 0x1a3474a46518cfe 0x225e34689d8904b 0x2b22455c5631b09) (w 0x24d2457c07503ee 0x3ac28948c18106 0x2c3246dc525118b 0xd0448b41a38346)) (q (w 0x36aa1a0c9131222 0x148c4d34945871a 0x270629185a092d3 0xf924ebc5c51b29) (w 0x32424ecc2cf06e6 0x6c44ec49e58492 0x7ee16981fa93b3 0x2b6a4f9c00b1d39)))) (q (q (q (w 0x6dc38c4a058ca6 0x14ce2dd85328e33 0x3a7a110c4030441 0x6ac5504a0787ea) (w 0x42628281089427 0x6ca101c2c10405 0x100c25e41b387ea 0x1bb60d586ec897b)) (q (w 0x12f2110c4bb0441 0x52c37644bd880e 0xdcc1b880088ddb 0xc86190867a944b) (w 0x2192517c5230fe5 0xa8c2994a359572 0x291e59b849e948b 0x1fea527c0ed05d5))) (q (q (w 0x313a52bcc2f035a 0x1cac15a4a6f874e 0x19946b047038e06 0x2b041f546658a96) (w 0x29941e4472b856e 0x2a3e6e08f5a950b 0x257c4b282f90f3d 0x3c7c3db882c8f3f)) (q (w 0x2a6e5f388728f6f 0x6546e78a4d0a19 0x2ad46444aa192be 0x2ae66d0829a956b) (w 0x2aee41580e711b9 0x2b061ab80e70e71 0x2b1e46f8873105a 0x60a071c0e31329))))) (q (q (q (q (w 0x14e0ac815500a6 0x4920aac27b02fd 0x6b42bb41598362 0x20ac0cf8a5e84f7) (w 0x4fc477499590e2 0x5a252fc86d125a 0x9141024169827e 0x1ebe3d78904848b)) (q (w 0x1bf2564c7b10dad 0x237c4168ad781ce 0x1ec470b843e95b3 0x265c3a14adb90e2) (w 0x2b7e4a6892f12c2 0x67c571c0e714b5 0x2c06183826c95e3 0x1aa258dc5631a25))) (q (q (w 0x20344cd89b31322 0x258c4c68bec9323 0x7060e088d2964f 0x2cd647483511229) (w 0x24da59fcd7d10f1 0x63c04182870c16 0x2c7c6f687d10df6 0x2d86073882696b7)) (q (w 0x2d925b4c3511759 0x268454c4b6b8202 0x2b26564887296f7 0x2e0643e80831271) (w 0x21125c5c101019d 0x5fa5cbc3a30762 0x158c496405380a6 0x2f9e43085329787)))) (q (q (q (w 0x143a222c2c10889 0x12bc7704bed882e 0x156a5f7c64d0c92 0x28025f8c55718e6) (w 0x275c30e4a018746 0xd741b149d78c2a 0x24e21aec52f0a6e 0x3dc43c43639e42)) (q (w 0x10c017452f91ca 0x2d3c2cf45379c3e 0x12bc4824b4f8b42 0x12bc47f4c21922a) (w 0x31166e98dd89847 0x126c23883f31725 0x321c666852e9727 0x143c73f85110a1e))) (q (q (w 0x16942558e148a5f 0x9a43644c478b42 0xf6410986bd180a 0x97c38c4c4f87b6) (w 0x1c661c283830096 0x1b44069826702cd 0x34e1ff87690dc6 0x59e15c82bf194d)) (q (w 0x2fc1c58cbb0241 0x26c44ec4267818a 0x2f2470e8a7a8dc7 0x2b4c1eb85710b32) (w 0x1a2c3448a2b0ea6 0x21ec2258b1f1bfe 0x21a443a885f10d6 0x275414c4c7390fa)))))))) (q (q (q (q (q (q (w 0x8741148ce318e6 0xde40e78283068a 0x10241338bf2991b 0xe455b808919ce) (w 0x99e0ca81670dc6 0x21e43bf8a3518e5 0x21bc28d83c7109a 0x2dac09580e11da6)) (q (w 0xe443b8c8d16ca 0x3540a2800b10e6 0x21b40ca86e314c2 0x21f451a8db2878f) (w 0x146c0fb837710f2 0x4ac74c829d1a56 0xe467380d5078e 0xe6c646826714c2))) (q (q (w 0x59c0ca86e310e6 0x21f454f88b284cf 0x21a41e383d30cb2 0x1e2443d88730dc6) (w 0x18e40488089010e 0x1e2406a817f02f6 0x73c04480870812 0x6543718a6110e6)) (q (w 0xc0c0bf40919aca 0xa740a280d5043a 0xe4052887719ce 0x2984133809102ce) (w 0x2460ca81670dc6 0x99e0ca83eb0339 0x21cc0ce83bd1e3d 0xf1e660860a8607)))) (q (q (q (w 0x2132204c47b0af1 0x18e6437866b0a52 0x672133c30304cd 0x21ca133c2670586) (w 0xeec65343039e3e 0xb0c37183eb0772 0x99c0e880908dc7 0x99c3718a608123)) (q (w 0x35fc6d0477f832a 0xb1c0b383910f12 0x27546b288bb1882 0x21ca45dc3790506) (w 0x22cc56989d58b36 0x38419783d507a2 0xcc51586d30242 0x21943c48b1f101a))) (q (q (w 0xb5c17682f10626 0xbb606c8869032a 0x21c443d874310d9 0xe441c9822d029a) (w 0x1b8c43e898505da 0x1b7c45d887b032a 0x99c3bf80911dbe 0x4b40a68ada85db)) (q (w 0xbc46cc83668dc7 0xe4c540817f00de 0xbb416386e302f6 0x99c43b819501b2) (w 0x1dfc76f86df1176 0x365c31a42678122 0x1b41408db91df2 0x99c0b38ca70486))))) (q (q (q (q (w 0x3b7c45d81950dbe 0xdaa048c77f0122 0xcc5de426781aa 0x18e440b42ed8112) (w 0x105c07b86d486d7 0x244c55988e68c6b 0x24545f289108c73 0x203c4fd84a28dab)) (q (w 0x1b8e229849e8dbf 0x1dfe20b85a91675 0xc6e094831b0245 0x54e1ca81530721) (w 0x3caa08bce17022d 0x8dc45f48bb8df6 0x36bc5a087c09567 0x1bdc36986f50e8e))) (q (q (w 0x2b6e76188dc8deb 0x2c7c6f688bb1a99 0x192a45dc08308a6 0x1dfc4a94b418556) (w 0x318249ec955127a 0x2ef62638eab1712 0xd844218043108d 0x1c8a5f2c81506ae)) (q (w 0x3792620c23500f6 0x2f3428840f181e2 0x18223cac7950e6a 0x1752639c46f08ee) (w 0x23ea646c219041a 0x239a648c8fd0b52 0x8dc4e54c97999e 0x20343038e829947)))) (q (q (q (w 0x105c2a384a30e46 0x32d665a86de9977 0x4fc660c71b0481 0x1dc412f813d1812) (w 0x2352662c7231442 0x240c6628ccd8d2a 0x3dc6664cc5911a 0x17fc03a8a43198a)) (q (w 0x241c48488690026 0x1a4c04486911222 0x21a403a854c998b 0x33361f78ccc999f) (w 0x1ea40c885090b41 0x128c3c1877b138e 0x156c2aa844d0aba 0x333c0968ccd097e))) (q (q (w 0x2414483886900ea 0x1a44662869319ee 0x16745f64ccd9216 0x1e042a88c81097e) (w 0x241c65a8ded089a 0x1a4c482890b1222 0x333403a8691198a 0x338e3cd8dec999f)) (q (w 0x148c5f64ccf999e 0xb341b48cac99cf 0x308459e836713ea 0x32040b8816d094a) (w 0x37b422687810ab6 0x2444483890f196a 0x15f4482890b032a 0x32041a28c4482db)))))) (q (q (q (q (q (w 0x144c28d859d0252 0x5b446a80f703ce 0x333c6718ce7097e 0x2244828cf71486) (w 0x6544858a61033a 0x33143498907199a 0x8c348891110d2 0x223a011c075004e)) (q (w 0x2fca0b6c059028e 0x1d465a417193be 0x2cf62ad844d120a 0x18c20b6c02302da) (w 0x2fb4253859d1646 0x271c3c0879b1902 0x1d448286bf1bda 0x21a44468903121a))) (q (q (w 0x1374447890b007e 0x1414011816d097e 0x11bc640416d8b92 0x28f437c845d13f6) (w 0x1de453081331d2a 0x3ad407780f50d9e 0x14fc44689030266 0xfba481c84710d2)) (q (w 0x23b457688d514c2 0x12fc4828cf71206 0xfc02d805d0ab6 0x141443485ff00ea) (w 0x2cf201fc16d0b92 0x8c01f888f09ba 0x23b201fc5c90a0a 0x21a403a8a61104a)))) (q (q (q (w 0x164447814f108e 0x8e011816d007e 0x8e01186911221 0x8e0118693120d) (w 0x61c25084310b3d 0x37b436b89fb13ee 0x1e8201fc4ab101e 0x176465d844d0b4e)) (q (w 0x1a4c65b8907196a 0x172440789bb120a 0x5b6391822d03ce 0x5344348a6116b5) (w 0x23b419c87d7025a 0x16a411b86051212 0x113430e891308a6 0x2a9c48b8a21064a))) (q (q (w 0x1c8c116816d0b92 0x2b421f7c9050506 0x242a3d0c5e30bca 0x44433f86a70b2e) (w 0x3c1448986170c3e 0xfbc24f84a50f42 0x8b41508917154e 0x24143918a2102da)) (q (w 0x1fbc40789bb13f6 0x3c120b6c5c91bfe 0x32640b643ef8bca 0x1a6c46a86971222) (w 0x1e861dc8eda82db 0x22fa412c3b91849 0x3882447cb2b1bae 0x148c4dc49038ac6))))) (q (w 0x2b46789864c947b 0x2c1259ec4f50245 0x2d6e4b1896105f2 0x253c4b98d6f1281) (w 0x143a612c5bf0b72 0x19fc59f4c458a46 0x27146e7898c967f 0x4e2c2ab15a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,1080966727188471920),(17,8966176086144683466816),(18,16241279009),(23,14362787926),(24,119303521927200),(27,869297543829495962),(30,116561924137097),(31,3579082724900979597339),(32,247617326743437667335059791901),(33,1581239),(40,8117508748120295710868),(41,544759510679549847462585991314),(42,792727553399939208),(43,111611974221965),(47,981890282352754721),(48,15704891488),(49,517946396431958042),(51,47193029763942231168648881861938020362),(53,72845898136035275971076235),(57,869294795721678902),(70,8892199941622327533721),(72,102816081518622),(78,12322780866295170981919),(85,1085473625216540847),(86,59379802447931),(93,279804675418511512880544178210),(94,8117414157133615882380),(105,14262188209865131906935425040910566144882255701114243992715282),(107,64383048328715367900954771),(111,121508719665298),(113,1080947479962943520),(114,14362001441),(120,11437373171306787553299),(126,118477903405421912725274630),(127,58830449360938),(132,103371201177185291808202822),(136,7718404188),(137,11142342363015744405542),(139,73148646144801838861910042),(147,7416487435122425118868),(151,123615100178952994481725446),(161,1825580289944514897476308764278790),(169,8043627195683057139855),(170,544751652587908354480348020884),(171,125903880405126),(172,7969862735735947444372),(177,8597218666330316988586),(178,126456119214177),(179,98967926202398),(180,104576031409769848825667615),(181,106115422871725),(182,118210385412143),(184,73450914353572713774268550),(198,1288047087694594070),(199,1288047087694594062),(200,1288047087694561294),(201,1288046537603203086),(206,12886147105),(209,2176940998273362272278),(210,1080949679992610849),(217,2332724718724998253256490438705158),(222,91819019944070),(223,94018043199622),(224,864793395250806841),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,1080993112984207494),(230,99515601338502),(237,194621209362531),(246,108203030283589665220247575),(247,10847144907794660253702),(248,10847144912192706764806),(253,1085494516071604377),(257,8892371099301103132841),(258,8486322025807343861928),(259,1035927981531652239),(263,846853145309220565352855535686),(266,10552627581334896435214),(269,1058448728514699406),(272,8892303533211192443049),(274,65288783458239154064924822),(275,63777580441625),(286,10994520702001000833034),(287,10994736874783114616842),(288,10994736881380184383498),(290,71032878224385271357874344),(295,1058470171944280203),(297,8707921672960638042284),(298,73148646149317538956542123),(299,35737886392352),(300,1053944578930204810),(301,1085494515534741673),(302,34759015656393339046199318),(307,56826413324833400894414988),(309,1414190210337841178),(310,282270278373146871828672757766),(311,846853145309220564801958363154),(313,16616952421097869300463539164922773535),(316,9135121246392914320891094153031535434934031302662),(317,869290946961055897),(319,16108069005),(326,277331515939638287204775952418),(330,8855419042361449373723),(344,14462535611105562427432),(345,1504313881341321230),(357,8929309605300572397682),(360,7969898749689559433364),(371,11289668611578937106450),(372,11289920813158069854226),(373,11289920815357093109778),(374,53199193202680189032800391),(380,1053968764360220768),(382,837769598330101906),(383,1089973376620331187),(384,1089971177462849682),(385,85772107784222),(391,1080925487582421023),(397,7969808679346279465096),(400,73450582456313818746601626),(410,277331515939638287204440408098),(411,30239925518358),(412,1053962721878720659),(413,103366643605651),(414,8412584595705744941216),(415,463901001410535466),(416,73148646198845036336513074),(430,247614909260764848597254815769),(433,1080990361923018823),(434,129207985717422),(435,564567458592767445992035500180),(437,7896026202249666093086),(438,208919893794908),(443,8892384613396708196527),(451,7674714826158548025480),(483,896303953507817708089764036648),(487,522479686430556225),(503,108203104115611853010690095),(511,14794739153262386675778),(512,203417369460786),(514,15369707734),(516,2211030263823540322784191168659484),(520,4549806655356813774617112663118893514687528970),(527,12027664488512367419398),(528,12027736546106405347334),(529,827042477460455760500823244872),(532,7785513020),(541,1504253408134668358),(543,12766200791903456444442),(544,8929210537655118815371),(546,8892357563211104788655),(549,63779258589244),(552,596756014607177867081553363110),(555,916177787583101432530488442964),(556,508965588275159088),(557,12175256455500821782538),(558,12175328519691929477130),(564,1053962723422060682),(565,35063091916325800731099158),(566,132503030833198),(572,96768767647783),(574,104576326629737570555781146),(576,120410617782426),(583,1819518574713471015),(589,1504246261309063238),(590,12322785372643846045710),(591,1504246261309063182),(592,1504246261309030414),(593,1504245711217672206),(604,8892253978219376779400),(606,16107872465),(614,864776896872423488),(615,12470404365078758055954),(616,12470512451469814947858),(617,12470512453668838203410),(623,121510397894811),(633,10884029392041627942946),(635,856725237389530740534217719834),(638,4624936612328584705021965742735496),(646,126454038577185),(647,1540279456911474758),(648,1540279456911474710),(649,1540279456911376406),(650,1540278906820018198),(662,104581012674759264445906970),(663,12618608874393092939858),(665,277330306866150144393750085666),(667,14362820694),(674,1558296054712647754),(675,335),(676,1558296054712582170),(677,1558295504352788506),(678,17594266632206),(679,7248511036),(684,132504104640665),(695,123314123386407213708361757),(697,15089887047995372281890),(699,869290946961080477),(700,2028478672963555933725056765018140),(703,65894279435249244284600468),(705,63778184716348),(706,279803768576640410459081924622),(707,3813882065134531181969828853543102339344777250),(708,35738154885152),(709,13577884630810639474718),(710,57491443542417847953778846112267059206),(711,4243233072146943696927),(712,2332724721747607905148502559416349),(713,26599578080272879938953242),(714,355810211233259542),(719,1585320401323098192),(720,1585320401323098144),(721,1585320401323032608),(722,1585320401054597152),(725,194620672491619),(726,194621209395299),(727,16242262243),(728,15705358563),(729,1859799),(730,10551929453568162258970),(749,12175256457150223441930),(755,13577312604388663763017),(761,13282160193960348811304),(762,132506654941360),(763,108207347222536474969292864),(764,2312442299146564760276648040136722),(765,131957033582792),(766,8892384612296458338472),(768,66194370657973198062354454),(769,13577312603837364183087),(776,96768768434215),(781,1062978718434410635),(790,13429734148749316948012),(791,109412029908202684592807978),(792,123314123386405015691821122),(794,257522661221303457866307723295),(795,1080990366688133217),(796,96722699510188021173846048),(797,131957301805228),(808,7718371384),(809,16175112400),(816,103367400792108542871592982),(818,60154584807748857885839356254906302490),(821,117659959230487),(823,846816881224440323224990384150),(824,846824135369770900105581944854),(828,73451099037210425460940954),(833,67133518563449852033142546417290903586),(835,1666395090622799925),(838,287),(839,16443408564),(847,508965588275265615),(848,15369502753),(863,432),(864,14351864145614343323654),(865,1396146123604959254),(866,14499438098204019736582),(867,14647012050793696149510),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,3449143),(874,111230030877634737438457904),(875,53332488618016),(876,3547451),(877,70726329902555008782991400),(879,43435675926542),(881,12322906976431257542670),(882,508942495712141344),(884,1080981568514555993),(885,14206428078128464511811598),(886,72846193333463555530498187),(887,3514653),(888,7084391996402779259034),(889,3383583),(890,710635919714376543991970873366),(893,3514655),(894,17594266632214),(896,2028399433919380983149711151349784),(897,277328794306833002863205351458),(898,14499591248083033849922),(899,963869287847886934),(900,3187043),(901,96722920871102612439957536),(902,3186983),(904,83568857112654),(906,3350823),(907,3186987),(908,52174349017582079009859655311515041832),(910,3350827),(911,359),(912,16624574905800796888285198),(913,463901001343385614),(914,3547439),(916,106115489964192),(917,869290946961080462),(918,3186995),(921,3350835),(922,3383607),(923,2332704912893443004169322554933270),(924,30790016974870),(925,129207784136843),(927,3547447),(928,4243165503856801218589),(929,486447589735653418),(930,3383611),(931,3416379),(933,1693417238075727897),(934,1089975025887764626),(935,3350845),(936,1630365194696343594),(941,3547457),(942,3187015),(943,2028448957264014187361744988487686),(944,3219787),(945,14647165200672710262850),(946,2990435),(947,14942313105852063088706),(948,15052993570294320398402),(949,3285329),(951,3318091),(952,17044175241230),(953,3318099),(955,105565331324985),(957,3383631),(959,108203104115611853010952271),(960,3514703),(964,80273610948638),(966,3187027),(968,1053895095537590298),(970,1022573837773095336522956595222),(971,3449175),(973,3514711),(975,8929278100439044980774),(976,1094480824873951386),(977,3514715),(978,4243188036700492759072),(979,1089951383434608754),(981,1089987120515678387),(982,5903665253400881897533),(983,475403131077349805912721063968),(984,14630494238),(986,114856808354507317928738876),(987,85772107784223),(990,3383655),(991,3449191),(992,11585073225236054728730),(994,3948067152569081397327),(999,8117432186374928293921),(1000,3416427),(1001,3481963),(1002,100059920646177),(1003,8929066404872709161106),(1004,396364600662482975),(1006,1090003066654752824),(1007,3481969),(1008,11437373169657520209951),(1009,1711431087903563868),(1010,3383667),(1011,3416435),(1012,3449203),(1013,1035883994690215951),(1014,1062978719843836079),(1016,8296213649545309759541139105619982),(1017,4280081524847911829536),(1018,10551893420373029634070),(1020,66496823744058005826723980),(1021,8412584595705812050080),(1022,72846414644858892733243558),(1024,569510453225519528251844984854),(1025,819690870336127006),(1026,1053962165746810910),(1027,508960090381549647),(1028,132502963200105),(1029,7785513052),(1030,420),(1031,424),(1032,4243215057748501389391),(1033,1026919683100868776),(1037,12885540897),(1038,53331682918429),(1042,1094480824873951402),(1044,48384350666774),(1055,4237642502641024136902981601790237691821367330),(1056,747786514375157185341655736334),(1062,463919145969901590),(1072,259998541189180248672323338274),(1073,284383374390356128959444418741978210379772631227629602),(1088,12618523254323059023903),(1089,1630361895557636173),(1091,819735405792378934),(1093,128655746220065),(1095,247607957346974727824092749850),(1096,869297544768987164),(1098,80273610948686),(1099,409860003831472142),(1100,14315123807345938333762),(1102,119859653066785),(1104,80273610948704),(1106,8633918497494601515146),(1107,4280113030251879383062),(1109,3579078225698459222047),(1111,127005338443791),(1113,62129588273200),(1115,11326598117525976858630),(1117,32342123373969347006685210),(1119,32989308600346),(1120,1035883992542601231),(1121,3579082717203525795871),(1122,12617969311017995788313),(1123,8929215044004330766538),(1124,95662813470735),(1125,11584825526706189361181),(1126,1414162721943052317),(1127,117660227149882),(1133,12618009843414642122777),(1144,8892199938322920087606),(1153,53332421566544),(1166,13208377720163478724615),(1170,1396172513025007638),(1182,7261682063566961941832633420562511),(1186,8080525187430506422427),(1204,13872474023115677769815),(1217,12322934001327489499206),(1218,131957099700254),(1219,196819561537571),(1220,125359158403281),(1221,2629919),(1222,126451421356128),(1223,126454038577241),(1224,8486186884829012566072),(1225,35738154827808),(1226,981868288160792666),(1227,131957099700320),(1228,19647110820264355939139598),(1229,3449209),(1230,3088705),(1231,837722313356206107),(1232,1026940026482163865),(1233,4280081522648351703072),(1234,2312442300355490579888528234397719),(1235,1693417239149863000),(1236,8486484160886587252763),(1237,2892063),(1238,2028404386284037923462673126735878),(1239,3088695),(1240,106115557187614),(1241,7785349176),(1242,467997858884264306003884032134),(1243,63779258556504),(1244,53332220182560),(1245,3481959),(1246,517972787932479526),(1247,837768498281513018),(1248,1585320401323089952),(1249,1026940026280878283),(1250,69520318686516224733863969),(1251,3547423),(1252,1058448728514674830),(1253,11142297321521979711530),(1254,11806425149669892284448),(1255,381),(1256,3288653839),(1257,8855301932278463569979),(1258,51132726779934),(1259,1058470170803470504),(1260,106115489931417),(1261,11142315338119512449038),(1262,4169365025010022219808),(1263,1094477525801844870),(1264,1080983763846643793),(1265,1396151622304153638),(1266,1085496717980688557),(1267,208914457518133),(1268,1414234198319259698),(1269,10551974489564368805902),(1270,2629947),(1271,29318849468127507424559135),(1272,8633913992795529773222),(1273,1053962721878532243),(1274,6752269527285920596103),(1275,3514721),(1276,2892097),(1277,3481935),(1278,1085473625417785504),(1279,136128068501605072126751667825461470355474),(1280,3984911086825068953632),(1281,707150362641645626),(1282,1085497268005109960),(1283,2028471242300489109506482273075206),(1284,594245071879327059109264850984),(1285,963869287847886937),(1286,3481903),(1287,132502963200081),(1288,4243147489458560368672),(1289,544759209186050283942687490201),(1290,19647073926779507122053142),(1291,195611453197918226425913270294),(1292,2810143),(1293,34760565381070958293868591),(1294,522465391034163225),(1295,2547999),(1296,463901001410535438),(1297,131955757547609),(1298,8412584594056007590023),(1299,117659958714422),(1300,4462667441651053942844626727805068),(1301,3416445),(1302,105565330866233),(1303,4280081524847844720672),(1304,29319845722916825407553568),(1305,6899852479376994861102),(1306,105565330546718),(1307,1085473625686343855),(1308,18136064262251954405949466),(1309,3416411),(1310,53332153073696),(1311,1085473624679514269),(1312,26599578080260235488075790),(1313,1425454),(1314,2271889873847502041422045460684834),(1315,100953423491586954449510414),(1316,1612350795918393382),(1317,1053905541636317214),(1318,869290946692645017),(1319,757653760568581784290281644055),(1320,981870487116439579),(1321,13355951674954057736271),(1322,1085497268004847784),(1323,8412584595705207955609),(1324,1035930179346415643),(1325,17594266599438),(1326,869295894897696928),(1327,119859250315291),(1328,12886179873),(1329,14631010397),(1330,129206173802669),(1331,131957301846188),(1332,16926990787607296603275286),(1333,101717040799896),(1334,10551893420373096783894),(1335,1711431637256331309),(1336,8892384587557446713513),(1337,4280058992004488953888),(1338,8486484158686758821927),(1339,65289669010057027776749704),(1340,851282596570955932),(1341,6980042808),(1342,8633913992243559088167),(1343,7651246166),(1344,102816753819802),(1345,409871001766641678),(1346,8670879545684550647964),(1347,2170465435547780508135207559380998),(1348,132504104698016),(1349,13208332681418425950255),(1350,11142315338119445266446),(1351,8043618171432042995739),(1352,1053947873034969143),(1353,7651115062),(1354,203417369329714),(1355,468422193693638681),(1356,65289927079803932852248712),(1357,1585317648517021721),(1358,8486322025257252348046),(1359,131947905556510),(1360,1035924132904878113),(1361,986403778591932555),(1362,83566709366814),(1363,16242229475),(1364,1711431637323751453),(1365,129207784259693),(1366,208923115028540),(1367,14429364320),(1368,129207784038539),(1369,481918149437284378),(1370,3837359666529126776864),(1371,1058448728581857422),(1372,8855495625549576224910),(1373,8043600154838469697559),(1374,68916704763853643288092819),(1375,990912328639144083),(1376,30239925461017),(1377,2028466290842674116885172300431366),(1378,117269494144199086670413858),(1379,100065759461426),(1380,119852136398878),(1381,481918149437308975),(1382,1062978719844090057),(1383,1058452027854921882),(1384,62129386946608),(1385,1711429987989159996),(1386,11806425149670160793647),(1387,247715573772009497),(1388,6715299442752342974490),(1389,8043618185727237677083),(1390,1693416687648833561),(1391,1080992568059887658),(1392,8634112159971199967296),(1393,247715573772001294),(1394,321),(1395,106115020226720),(1396,7121289989249471611032),(1397,508942495779250208),(1398,1094477526070542490),(1399,869297544030929050),(1400,436879402505281550),(1401,7718240312),(1402,53332488683552),(1403,50583642456090),(1404,481935743771099215),(1405,53332421525578),(1406,53332421574688),(1407,58034896359532168399822881),(1408,282270278373169389826809610246),(1409,1441187618644819997),(1410,1630365194696540234),(1411,869298094524833945),(1412,2028466291749516060052333485178886),(1413,1657386792259428429),(1414,10551803340134145040406),(1415,1558298803491651610),(1416,13577312604388730871887),(1417,7453250304037310546059),(1418,1585320400450560032),(1419,106115221495961),(1420,106115489980449),(1421,522479686363390043),(1422,1657386792259280973),(1423,416),(1424,53332219789341),(1425,8296213655892576140887563882840074),(1426,869297544769020057),(1427,113647882516864002633400416),(1428,2312442301262406305528384630046738),(1429,32989308665882),(1430,32438948806682),(1431,1338782651207984607975840436797446),(1432,47832447205401),(1433,14020043472105995247645),(1434,1080969475899916345),(1435,120960977158219),(1436,15089887047995372142626),(1437,1612350795918622790),(1438,64383085141138172070232200),(1439,13872987434573380386846),(1440,13577312604387119996975),(1441,4280113052794082689056),(1442,986403780672577675),(1443,8296332496021207130562548075782162),(1444,1062978719844090060),(1445,869297544366366874),(1446,16617114724944771795730637837180223498),(1447,871582330290318916059782643791),(1448,35737819283488),(1449,12507189738243388162054),(1450,73148646149317537614151818),(1451,120960977158227),(1452,120960976576539),(1453,109416642166248085255880778),(1454,2332724719933924086383570313297926),(1455,72544035498868367010684970),(1456,684590028005040151),(1457,35738154893344),(1458,6789108968389319221384),(1459,106115489857593),(1460,1441187618846335008),(1461,7932928700348475007112),(1462,1080993118353596618),(1463,1026942225773822109),(1464,792729753094414482),(1465,16617195862012337906097615151594356742),(1466,2028466291749552967052931537059858),(1467,277331515939597768003812868140),(1468,63140682836628136580608174587552268354),(1469,564565645203929936007949082760),(1470,279807395206457740615961870370),(1471,1085473625619144864),(1472,131948911910927),(1473,1657386792460812368),(1474,7674638264415596781703),(1475,12765664862997775114269),(1476,103366642786331),(1477,64987511238522682488291475),(1478,481917599077490714),(1479,282280555275775397087943393298),(1480,113652309221987349571502152),(1481,55497419007054343473973257905663180870),(1482,132506722107585),(1483,102265050898493),(1484,13873608931871713525801),(1485,13651113095329265180691),(1486,8486367065094702358570),(1487,114861530189507708257435693),(1488,277331515939561726010775109666),(1489,8892199938323725557814),(1490,132504104665241),(1491,132504104665245),(1492,827043686533867342118183862342),(1493,73450656103665879947215002),(1494,1441187618846343200),(1495,1441187618846277664),(1496,8929070911221921120426),(1497,63779392733266),(1498,7969817691493806317718),(1499,10551785325185745502233),(1500,118210923389062),(1501,13577312603838975057999),(1502,56826413126651923451830359),(1503,1085496168560328873),(1504,277328793864097632646026559522),(1505,119853277749326),(1506,8412701696994047139994),(1507,208914927550524),(1508,123616834470152191827386402),(1509,1612345298024587305),(1510,93696068076206599713513494),(1511,10551929453568162258958),(1512,1094477525197996179),(1513,96722736381154319414001696),(1514,14564376781),(1515,105565598990369),(1516,128107669012692),(1517,100949475365906288218857486),(1518,226507180802136),(1519,4169401058205087760416),(1520,12618090910408166268950),(1521,12322934001327489499150),(1522,85772107980828),(1523,18611321801994104493192790222855045154),(1524,2312442312143882537840047045541915),(1525,35365249678820507950317602),(1526,12618036865563303231567),(1527,111230030895605706849525808),(1528,8929210537655118545042),(1529,1058448728716075162),(1530,106114617491598),(1531,1711427238203187229),(1532,117570471193471488694116358),(1533,34156176267245487659581474),(1534,100059182391311),(1535,1089954680358535200),(1536,123615100291544634567647238),(1537,175926222954528),(1538,14020966698481915174944),(1539,117269494144196338226946082),(1540,122407096840658888262115334),(1541,122105197422654854925770786),(1542,102816485294234),(1543,819754099772031030),(1544,100061799997494),(1545,132506722107567),(1546,1049465718582927530),(1547,127005405601927),(1548,132502896590990),(1549,1058449279075868826),(1550,1085463729074946190),(1551,120960977551507),(1552,1080969470195408960),(1553,8855274878243026100282),(1554,1666464917665529957),(1555,8670987648018593210506),(1556,100059182276633),(1557,12953395353),(1558,869298094323531929),(1559,106115020071065),(1560,9003105586046356021395),(1561,869295895300276381),(1562,7121294492848293650486),(1563,11843327642267988451354),(1564,105563317608481),(1565,1080963972637270070),(1566,1040428282691272873),(1567,7121294495598012334134),(1568,3800385095994014294027),(1569,869296444452053046),(1570,1540284404713799750),(1571,1010265461218782103974638534688),(1572,1085497268004839597),(1573,864795044317855900),(1574,98416425255046),(1575,7870515857364460345852436593000480),(1576,71946493676246668789299004826024402958),(1577,8929066404873044705419),(1578,788210208669253766),(1579,65288783381671362860073107),(1580,123616354679158742884614178),(1581,2089335797133173826439968242941962),(1582,129204025663563),(1583,11031603344631304355874),(1584,63779392602162),(1585,26391433527334),(1586,11437499272096421175334),(1587,29922832695026112912244742),(1588,1085473625619234989),(1589,8855495625550381531290),(1590,206715904393272),(1591,231454916018232),(1592,73450877460084016599351430),(1593,1630361895557537869),(1594,1035927976296177703),(1595,132502963167313),(1596,1414162722278776874),(1597,105563586043937),(1598,13651113095330943262770),(1599,129207784546474),(1600,12322888959833724805134),(1601,111834567619477442948628530),(1602,2312442312143882537840047045541906),(1603,12617969311018801094687),(1604,1585320401255989280),(1605,106114953126000),(1606,1612345298024603689),(1607,1585320401054203933),(1608,8634112156672665083962),(1609,26296202859679909463449614),(1610,12987016787981905813536),(1611,8634112154473641828406),(1612,105557411618831),(1613,163425616307353245215308726278),(1614,1089968428347703360),(1615,1089970077414260850),(1616,8412584591307564245127),(1617,91277847448039477437923375),(1618,8412526042313250930856),(1619,98967590600734),(1620,846779546095444138),(1621,846779546095444141),(1622,864790096045736000),(1623,1085496168627437740),(1624,1022419930287661190),(1625,986399381686542483),(1628,102816753819818),(1630,842269349196808334),(1631,842259452384034894),(1632,14905446625006609326090),(1633,12322906976431257542726),(1635,73146948904731627220058258),(1636,119857237205085),(1637,16241303630),(1640,53199082463666751589662856),(1641,869297544769216672),(1642,2028466291749516073564784185065478),(1643,106115221545120),(1644,132502896590987),(1645,102816149790859),(1646,869298094524981408),(1647,72846451628422881728651424),(1648,106114617417789),(1649,343),(1650,96768768680071),(1652,96217066496030),(1653,96768768532615),(1654,1085496717980590253),(1655,990912328102027403),(1656,1058466873409249419),(1658,13208386729564038815782),(1659,1035945574924869696),(1660,1053944579802652841),(1661,1657386792527913008),(1663,842269349062525062),(1665,114905474924573),(1666,12765628834750780792858),(1667,132506453704913),(1668,990912328639144093),(1670,119853277749278),(1671,11326751249810657181730),(1672,62129588420650),(1673,63779258589276),(1674,10201276503),(1675,14362542169),(1676,83569393999902),(1678,508963389251977295),(1679,106115490054319),(1680,66800826230520022209495176),(1681,864793395318235225),(1682,869298643206905886),(1683,1085473625149415454),(1684,15503081502),(1685,128104850071694),(1686,1080925489730166817),(1687,65288783476248604570755208),(1688,1585320401323024457),(1689,12987016787981637378080),(1690,72846451628415734097707150),(1691,28723388447),(1692,10551974491763392094230),(1693,96720965439677298989531168),(1694,108202698242195238399959087),(1695,96768767614991),(1696,224308023345251),(1697,16175112368),(1698,8855473083357954695207),(1700,8671010152272834715817),(1701,1080993118353195178),(1703,1053968764226060393),(1704,8412526041763293757582),(1705,8412584591307564245134),(1706,100949106358957323512569887),(1707,6936682921528952782988),(1708,103371201321300480420937750),(1709,103372086783084842814472214),(1712,13355924648408021327914),(1713,1085495065357590671),(1714,1058449279075877039),(1715,1058442681200779430),(1716,68915893012529460567990440),(1717,2028404386284037918960722901221407),(1718,132504104698040),(1720,8412701705241055862938),(1721,1089970077414260853),(1722,124806650757288),(1723,8412557571359201657000),(1724,133057014046832),(1725,810742502202245148),(1726,1693417239149862968),(1729,990912328102273181),(1731,62476068841212464937440357968072998946),(1732,864786790261981206),(1733,1058466323049701515),(1734,508942496047685664),(1735,68916852234211894783967389),(1736,1058448728514674823),(1737,12953428125),(1741,129204361732238),(1744,1080993118353236138),(1745,517946946456313882),(1746,132502896558222),(1747,7718273084),(1748,1040437628540108969),(1749,8080516174183870578843),(1751,11437499272096421175318),(1752,8375664084311025746090),(1753,62129319903288),(1754,810742502202212376),(1755,1053941280395296874),(1757,1026919682631098536),(1758,98967590600782),(1759,1035927975088218151),(1761,8486484121854260568154),(1762,119853948862539),(1763,1090003058735906872),(1764,963870386016215063),(1765,8633913996085943459883),(1766,98967590600800),(1767,1035933474257379361),(1768,69518842685763405895426071),(1770,1035926881885814886),(1772,11437373169657520111647),(1773,869298093987987513),(1774,8855504637700055998634),(1775,6442835983),(1776,11806425149670160719904),(1777,11806208974138932191257),(1779,6288294709540321106910483858055195),(1780,86441406191725022686732313),(1781,968367938397724810),(1782,428),(1783,511803955987784764149112580470565264228386),(1785,1089990967060856892),(1786,12765664863547799822362),(1787,13355951674954057474095),(1788,106115489980576),(1789,16616688715104353277841031299877453839),(1790,792729753027199111),(1791,413),(1792,86446239720557494717898774),(1794,508960090113040416),(1795,14942313113000029519938),(1796,409860003831472150),(1799,1630397080600928330),(1801,747805852612901954708832616486),(1802,15052993577442286829634),(1805,222109000056931),(1808,53332488675408),(1809,846779546430816403),(1810,10847144907794660253719),(1811,15089887043596923011106),(1815,114861530175994157374840880),(1816,7084207325725359611937),(1819,869295894964731965),(1820,1914089222441812010),(1821,279807395686149647726075510818),(1823,35738087718944),(1825,117570471175457090184601610),(1826,35738087735338),(1827,68916815340722098231640220),(1829,436884902009831455),(1831,11585037196439035723823),(1832,94012606734386),(1838,106114684551225),(1839,96768768655375),(1841,106115489980573),(1844,106113677393948),(1845,1396146124410445865),(1846,7870342479266379926690479942762530),(1847,106114684526649),(1848,1711431636585504828),(1849,262474119626695491017844785186),(1850,122406174417886809864421391),(1851,123314123386405014953541657),(1853,1089933785140813839),(1854,133048557756431),(1855,126449676247070),(1856,108202661326189092844003375),(1859,14955417426364607916704153666395979791),(1860,1089933789570539601),(1861,10552181672741024563231),(1862,12322785372643577421855),(1863,86441406191734919298015257),(1864,12986944727088460570656),(1866,10551803340134145040398),(1867,71031291808897980798419078),(1868,100617059377294),(1869,1012654900665982928595003195398),(1872,203417369329699),(1873,1080949679992610877),(1875,11142090152090762821673),(1877,517964540790104090),(1878,8929093428119875035250),(1879,25233760344),(1880,8043744286519219970071),(1881,57496048109911269118111202800784588822),(1883,846779545893945483),(1885,15827824379233628250182),(1886,4381530368342877992106098368331910),(1887,2028481148842970340628111674376226),(1888,1089956879381831773),(1890,66196547657538609962229900),(1891,55617266144289887205113992),(1894,1711427236055687221),(1895,12765664862997775466522),(1896,8929070911222122463402),(1898,8855274888140710928435),(1899,13872419971122982297655),(1900,13208332681419566997542),(1904,131957099700302),(1907,105565330718777),(1908,6715425585332478287929),(1909,15827788350986566361114),(1910,1080962878159519856),(1911,539769061058762446553242501160),(1912,9003105611336935686322),(1913,1085496168627544240),(1914,1053962166686457949),(1917,1085468127255675049),(1918,8929093430319905046642),(1921,6862891410292029530143),(1922,108203104088588605979025455),(1923,11437787517865735675935),(1924,113647882534899287434543160),(1925,106115422855328),(1926,102258474082319),(1927,986394433816969373),(1928,7121294487350735511648),(1930,8670956114573656211590),(1931,1540278906819698713),(1933,83569393803297),(1934,1932092074401251350),(1935,85772108308513),(1937,83569393999950),(1938,391843406298734618),(1939,85768417288270),(1940,8855139770255010308175),(1942,106115221553309),(1943,1058470170803527819),(1944,106115422871709),(1945,508960090314440783),(1948,106115221528733),(1951,132504104698013),(1952,1085473625552126121),(1962,1085496168560468137),(1963,1000289707586574404256400736290),(1967,869298094524858417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2714187c30f10f9 0x32d63cd8510938b 0x6021b4c3691d8d 0x1c60388281091a) (w 0x306a140c4f91679 0x26e2246cbf31896 0x201a27cc2ab13ba 0x9b259ec56d0a56)) (q (w 0x13b435b4c4b809a 0x2ce43b486891366 0x37fc3ff875307ae 0x37fc3ed86490bde) (w 0xd7c35288628d6f 0x12fc54a46a586b6 0x2fec5cf8e26996f 0x12bc4038b3d1c2a))) (q (q (w 0x17bc3ff87db0696 0x2cf66ff87ef0d4e 0x1ea42cf863f0221 0xe9c4224b9f9bfe) (w 0xc2c42386d11122 0x214c31f86b91672 0x18fe10c8345107a 0x1ae4325830b18b1)) (q (w 0x2fec18386829123 0x18fc44886210c56 0x8642f78e151c0e 0x20f442989b70d4e) (w 0x2f942b6867f1092 0x37fc3ff87ef0fb6 0x210a31fc80d0fd2 0x18ac62cc0431c4e)))) (q (q (q (w 0x1a945cc8891108e 0x18fc29885971c2a 0x37fc3ed87ef0ffe 0x19fc424883d10a6) (w 0x3164423463f8ada 0x214c4228b97074e 0x2cc2674891907a 0xc244218a95065e)) (q (w 0x99442386d10086 0x16ac22588b31672 0x203439f87e908ae 0x1aa46be85f10d7e) (w 0x1ee43c68dff0fde 0x165c70a8e071132 0x18fc57985230a62 0x214c2b1856d0ae2))) (q (q (w 0x214433f8849107a 0x2fec18486828c7f 0x19fc3548d7d0be2 0xde41db4b978c56) (w 0x2e5c352830b1122 0x18a43b487670e9e 0x1f6c3ff87e90c56 0x37fc4068da70222)) (q (w 0x344c424883d10a6 0x14c46ff87ef0cfe 0xede31f88510a56 0xedc6ff8b9f17b9) (w 0xede33f88510c7e 0x29ea31fcddd0c2d 0xd5449281e303da 0x7b635f873f0bca))))) (q (q (q (q (w 0x276c4e58e751c35 0x1c8c0ed474f846e 0x1b240e387091cea 0x37dc3a782a50552) (w 0xf14007474f846e 0xf846b448498786 0x2ae44128aa687c3 0x93455b82c51aa6)) (q (w 0x6ec6b088ac9123 0x24c60e4ab7836e 0x196c657824316fe 0x2ad629a8ab49573) (w 0x2b9c5bf82291949 0x25925cbcd4307da 0x2edc61886f718de 0x237c4168a511466))) (q (q (w 0x28ce141887310a2 0x194655a86511071 0x39c14c81dd14d1 0x237c4168a511466) (w 0x305c348865110e6 0x10c65285fd063a 0x3cc40ca85e31a86 0x2e5c1ef83450362)) (q (w 0x29ac29f8ab90452 0x2ae45cb81b10086 0x196430f854e863b 0xe6c1f08d2b0126) (w 0x3cc4531831d146e 0x350c29f8ab9172e 0x237c54b882c863b 0x19462b186d68a9f)))) (q (q (q (w 0x28ce0db81bb0c15 0x19043218e3b1685 0x159c2608af88c83 0x18fc6d08d648983) (w 0x8046c84a97849a 0x2ae62918c8e956b 0x3ab41f48b171df9 0x23aa58bc1b11e16)) (q (w 0x21fc41c804315c6 0x67c4b24ae3962e 0x2c5c571887f1072 0x3cfa571c8d11cfa) (w 0x5345a54b17877a 0xb2e16583ec9687 0x20c0218af111d5 0x11c4218889895e3))) (q (q (w 0x2f8c64a8e8d09da 0x2e6604184af1c0a 0x28fc6178ead0595 0x21740d68b991302) (w 0x3cc0c78e9517f2 0x296c37d878113ee 0x2bc441c80251bda 0x24a445a887f0106)) (q (w 0x240402188eb12e6 0xb2e4b288d115c6 0xfb2571c4eb09a5 0x148c53f4af19d5a) (w 0xb2e165893a94ff 0x1d644fb8d331275 0xd840d388d1139a 0x2e6629a82cb122e)))))) (q (q (q (q (q (w 0x13c421b84a717cd 0x29ec4dc831104ca 0x2d8c5ff82571366 0xd840d38929116a) (w 0x24ec41c8535122e 0x69e16588391732 0x25921b0c0e714d9 0x2cdc5f141a7834e)) (q (w 0x2cc2a544f18aba 0x39ec6284b378dfa 0x24a445a82ab0d7e 0x245c01288d112e6) (w 0x4e459b4b998596 0x2d8a59bcded0f46 0x36c5ec4bb78736 0x327c4fa836f0456))) (q (q (w 0xa4053836900da 0xa60d381ab0066 0x292514c1ab1451 0x35408f87a70052) (w 0x102a014c1a70356 0x302c01d876709ca 0x392c1a2835b0242 0x1a4014817f0736)) (q (w 0x26844a582151452 0x165407089751426 0x1afc4948c510542 0x63c0968973116a) (w 0x6ac37d88d10106 0x12ac25384a5034e 0x16842ae893b1372 0x946f689f712ca)))) (q (q (q (w 0x2eda014c2cb122e 0x47e092817f068a 0xac0368221193d 0x12e405280a70816) (w 0xae0d589750066 0x102c64f86330921 0x29c02e803b0072 0xac3d380690146)) (q (w 0x47c06a80db01b2 0x1684252855d0052 0x26044b289751372 0x165407089f71732) (w 0x1afc4948c510542 0x63c0968973116a 0x94468893b0106 0xb2c6f686fb122e))) (q (q (w 0x1aa014c1a70356 0x102c64f807102ee 0x16c02e803b0072 0x1e9c03480a3014e) (w 0x36c06c8d070056 0xae0d5897501aa 0x2ce42bf84e50ed1 0x1b5c01f839b094e)) (q (w 0xd142ae8b6f16c6 0xac1688125023e 0x25d40d580290a36 0x2e644c08965034e) (w 0xa9c150859501c2 0x22d435f892918a2 0x20c0c7812d12e6 0x245c01288d11276))))) (q (q (q (q (w 0xa61658ded0df6 0x1b7406883ab00cd 0x1b043b4856f1816 0x7c253812f0d9a) (w 0x20c04e849f085e 0xae09880af0546 0xec435d84ef01a5 0x1b5c01f84a7180a)) (q (w 0x11342ab855d15ea 0x217409a89590056 0xa9c09680af0052 0x20c2ca8c51031e) (w 0x1e0451587531276 0x37fc35f86ef0df6 0x24a445a8ded163e 0x259408688d112e6))) (q (q (w 0x69c1658917004a 0x105c29185128053 0xa6014887e8057 0x272201fc2c50639) (w 0x22da016c02d004e 0x24ec18482eb00f2 0x3cc07689d1065a 0x24a445a86fd031e)) (q (w 0x19e35f873f138e 0x2312035c4af1039 0x3bc75940718a52 0x142c25040d18992) (w 0x47e744898081a7 0x34a097cc9d0051 0x39da069ce05095e 0x172453f41779d36)))) (q (q (q (w 0x2f4c5d68900834f 0x8561a880250052 0x1622165c1ad15e1 0x6b4526431d9672) (w 0x2eb4527832c8757 0xc741a8892503c6 0x944b988b51806 0x37fc3a9880d0da6)) (q (w 0x245c13d82ca8923 0x25ec34d88eb0922 0x3854398887f034e 0x14c44a588391c0e) (w 0x207442e85230a6a 0x26e401489731252 0x2fea0d3c0250dae 0x327c326864b060a))) (q (q (w 0xb1415b82bd1302 0xa840148929116a 0x264c2b982568597 0x22d470a82cb122e) (w 0x37fc3ed89731252 0x69c15086d709da 0x69e01289b90a62 0x942918b511525)) (q (w 0xe54707897e8597 0x360c0a6844d1836 0x2bd44ac855d0d6a 0x217448082cb15fa) (w 0x1d4c01483b1175e 0xe6c40787d31bfe 0x24ea165c0251326 0x114c0a144918926))))))) (q (q (q (q (q (q (w 0x3cc4bf8b03175a 0x24a445a821506a2 0x592272c04d004a 0x139447585738d32) (w 0x128c054818f14b6 0x22449d87a710fe 0x1d4c0128029010e 0x1bec40789fb1bfe)) (q (w 0x592272c0751bda 0x19a0ffc1fd03fe 0x24041cd887f1712 0xd444f18bad07b2) (w 0xa740ee81ff11d6 0xa8440686d309ca 0xb2c6ff87530052 0x11c64d4067804a))) (q (q (w 0x1ac45c4860d031e 0x278c19880f301da 0x85c105887f0d52 0x24041cd82651782) (w 0xd444bf8bad07b2 0x25cc49488b5042a 0x1b4c4cd80290506 0x1bec40787d3101a)) (q (w 0x1d4c0128c031bda 0x2242b942159bfe 0x85447581ff053a 0xa431e80670922) (w 0x47c16582a1034e 0x3b045ff4067834e 0x245c01281b1035e 0x9f464f402580ce)))) (q (q (q (w 0x19640128ae71512 0x245c49d84af1302 0x69c2528067025e 0x21fc4f58838804b) (w 0x34ac1148075174a 0x12bc4c0865b004a 0x37b437d80291276 0x10c475812f094a)) (q (w 0x960d38067122e 0x1bf45b1837d0e71 0x19e3c9826e8053 0x58a012c02512c9) (w 0x4fc0c9411f8c9e 0x57c0ae8bc6825f 0x57e1d48da682bb 0x21820d3c67f0895))) (q (q (w 0x151c66142158696 0xb2e2d48a528453 0x1b6463284790705 0x9223cc2e10e7e) (w 0x158444c44918d22 0x129c2cf44e58abe 0x3c6c41645618ac2 0x2b630f80ac8ae7)) (q (w 0x1d3a2bfc2371ad5 0x1f4c17082d905be 0x1afc407857f0e4a 0x18ce349802485b3) (w 0xb840318b5918c1 0xd1433f89908c9f 0x1a4c34b8c33004a 0x208c41b882d032a))))) (q (q (q (q (w 0x208c0ca8a890ae6 0x6540218ae90ae6 0x1ce2348c5731046 0x1a4e1708da3030a) (w 0xe6c40b83450c66 0x10c40f83bd1042 0xf0c6da82cf07da 0x208c0ca8691078a)) (q (w 0x15ce4168f1f0ae6 0x153a348c9af0fc1 0x31d44af89630bca 0x20b40758d5a8d6b) (w 0x266c2f186ac8dbb 0x103437b81dd0bc2 0x1edc2c985b514d2 0x164e37a818c881b))) (q (q (w 0x3bca097c083025d 0x2eca2f0c3eb172e 0x1f4c3048af90d5e 0x92377c453101e) (w 0x69c48a46f597a2 0x6944c946f79226 0x1d3e47f891513a6 0x12b432683d514f5)) (q (w 0x12b66ff87db0bde 0x23fa2a6c0830a99 0x116647e88ef08b2 0x1c82326c2691741) (w 0x1c860db81b9036a 0x2eca3d3cd4f12f9 0x217626388398cfe 0x2ea421d84731015)))) (q (q (q (w 0x12403f86cf0ef2 0x37b43c0849b0942 0x15a4314880a90ff 0x4f422a854a916b) (w 0x34609c80d0916f 0x127a2fbc5f71229 0xd1c38c48c596ea 0x359a38cc21305c2)) (q (w 0x21c58948d18576 0xb84145833691d7 0x1ac41d490180c6 0x1fca48bc86d10fa) (w 0x209c1ab8ccb1e4e 0x19fc4d147f39e46 0x205c54f853506ae 0x2ff401287f30106))) (q (q (w 0x6bc0d88ddf0086 0x923f9c2d5032a 0x1a5401244d989b2 0xbce17980248d2b) (w 0x9233dc67b0049 0x197c2d7492993be 0x19ce33980248b5f 0xc0233ac6750049)) (q (w 0x197c27143018cbe 0x138632f84e089c7 0x9226ec4dd0049 0x197c34e46778cee) (w 0xbde17b80248d3b 0x9217fc65f05fd 0x197c55342fb85f6 0x231e32f88c69277)))))) (q (q (q (q (q (w 0x331a4a5c65f18a5 0x30c401249598cbe 0x25ce32f8d7892cb 0x1f724bac65f1ae5) (w 0x197c6e347dd8cbe 0x25fe32f8df292f7 0x320a33cc6790049 0x197c22049818cbe)) (q (w 0x26465d580248883 0x923a6c65f0e99 0x197c66549a398e2 0x27465768024935f) (w 0x2d5212ac65f04a9 0x197c76849df8cbe 0x28a632f8bb09427 0x14b2527cef10049))) (q (q (w 0x197c338452d8cbe 0xd0632f83408ce3 0x1e7a3ebc65f0fad 0xc84012479f8cbe) (w 0x294e32f8bf08643 0x9208bc65f022d 0x209401247a18f42 0x8e0118024904b)) (q (w 0x92534c65f1849 0x197c3d5402582e2 0x1b7632f86dc82e3 0x23fa32fc65f0fe5) (w 0x114c33247ab93a6 0x178616285e08ccb 0x2d6a3f9c1cf14e1 0x3bac6f649d39b8a)))) (q (q (q (w 0xd443a04a718ad6 0xafc15c800c8e83 0x203c2d48e388573 0x2a9e49a893714ff) (w 0x1f4c3a18dc30c15 0x148c4a64ae9901e 0x23f44de88fa95db 0x2be62f28cf495e3)) (q (w 0x23f447d8f0511a5 0x235417083409627 0x244c78288d496ab 0x38144774b599222) (w 0x1ce25adc8ff11ea 0x66c43d4b7585c2 0xb845c64b8990b2 0x2e6603f8192972f))) (q (q (w 0x1954556c39b1559 0xc25d5c2c5146e 0x2192018c8430aea 0x210c0188bb18336) (w 0x3814474403191be 0x57e2ba815e976f 0x19fc5e384090d71 0x2f466718be08813)) (q (w 0x2d0c3bbc77715e5 0x5fc06080dd062e 0x13d4018814d0a36 0xef428d87768183) (w 0x3060188d090182 0x67c060855d15e9 0x30646f851b103e 0x23a415085e30cb9))))) (q (q (q (q (w 0x69c0d089930d4e 0xe6c1de88d50cfe 0x37fc47381810fde 0x11fc22f8483090a) (w 0x268429d857d178a 0x53446f851b11c6 0x2bca06ec0c10062 0x3542248121068a)) (q (w 0x342427a84e10a7a 0x2bd4300855d01c2 0xc40a688df0a36 0x15746844449805e) (w 0x23a435384bf173e 0xb5c544867f152a 0x68446a8b43077a 0x237c018851b0892))) (q (q (w 0x1fa46ff87ef0182 0x3b3a060c0dd101a 0x1b0409e818f0092 0x26e457a842f09ca) (w 0x1bec5e880ef01ea 0x1a9a06ecded0f46 0x23a4608867f173e 0x68446a83bd1512)) (q (w 0x2bf446f80310a36 0x237c28d8dff0fde 0x219406088dd10ca 0xe9c1d287008063) (w 0x2bcc6d386a70432 0x146c44288e10cfe 0x2bd43f7819f0342 0x237c28d855d1bfe)))) (q (q (q (w 0xc601888d310ca 0x237a060c67f0d4d 0xd9a224c8431762 0x161223fc4070a06) (w 0x23a445c88d917fa 0x1f5446a82d50586 0x4ac28d89a1005e 0x237c150819511c6)) (q (w 0x12163ea88d48907 0x161606c84e180e6 0x284052806f0906 0x1212052c449032a) (w 0x11240ca817507ca 0xf940b78d7082eb 0x240c27a88d511ba 0x110c017840b0faa))) (q (q (w 0x237c0ba812b1342 0x122c252819511c6 0x1ca04dc09b0892 0x144242816f8786) (w 0x654471812b1312 0x26c04f85850892 0x1462248195014a 0x23541f28c2b1869)) (q (w 0x112402880950faa 0x5bc6ab4095832a 0x26e2248195014e 0x23c1f28c2b1091) (w 0x30c3ea88d50136 0x25422488e3110e 0x1440ca8121004e 0x5f40188632811f)))))))) (q (q (q (q (q (q (q (w 0x2c03480590216 0x4ac0908027011e 0x1460288449032a 0x2540ca8175014d) (w 0x14406c84e100a2 0x364c62140518892 0x1443ea88d500b3 0x30d424240518892)) (q (w 0x256280868e811f 0x14401c808f0891 0x4b45fe8770811f 0x25c161817b1172) (w 0x38408c811507ca 0x65443287d511aa 0x26e0288449011e 0x235401880590249))) (q (q (w 0x654224809b0faa 0x16602c84488063 0x1640ac847f0a79 0xc4319819511c6) (w 0x14401d87d511aa 0x1cc1f240318136 0x11240ca80d9023a 0x25c62183e480b3)) (q (w 0x164018818300da 0x14404787d511aa 0x207a018c449032a 0x1962018c0311852) (w 0x90c102405184ee 0x26741ec4059839e 0xcb2039c3510d52 0x29a047c32f1c4a)))) (q (q (q (w 0x215204dc2cd00da 0x2964ae88770336 0x42e51280330255 0x36ca08cca4d194d) (w 0x24043b8411d8a46 0x213c0cd894c82b3 0x16ac247866882df 0x83c50c818e82eb)) (q (w 0x3004367878d00f2 0x3bc07a87691132 0x289c51e8b15094e 0xc446b888511c2) (w 0x27dc319802f0a7e 0x13a45f644439bda 0xc451384431382 0x27dc3cd8633005e))) (q (q (w 0x234c24888e51bda 0x1244472444391be 0x18cc0178443082e 0x11263e58b908887) (w 0x105621b84150ba5 0x2384703867f0891 0x2fc180444991ae 0xc5e1c9817f062e)) (q (w 0x287223fc31505fd 0x2edc46f44838cfe 0x309a242c03111b2 0x1b720e1cab50386) (w 0x123e3cd89f70b42 0x369a270c35107b1 0x13d648488470ad6 0xf5e35f875b07ad))))) (q (q (q (q (w 0x14062d587650c59 0x2b4a29ec56b1be9 0xfa44874585939e 0x25b2316c34506a2) (w 0x23e41b2864f046e 0xd2c43143659486 0x26dc6be851f0a4e 0x179449088a30b6e)) (q (w 0x1f7c58f8a2b1336 0x20343df81ed101e 0x13844fc89c083db 0x1b763108a7e8d1f) (w 0x25744b884af1265 0x1c1a329c4a50ca6 0x76434b8765947a 0x1dde4ae81d703a6))) (q (q (w 0x172c1de862d0d51 0x24cc327849b11f2 0x275c30b844d045a 0x6b422b85a912da) (w 0x14d41ff88310f1e 0x1fa44fd88550a62 0x15742b685711336 0x203c51e881d1372)) (q (w 0x17044ba86d7101a 0x238c49085c50b6e 0x257432889510086 0x75c32987771baa) (w 0x1d922e2c1d903a6 0x194c2e285cb8c66 0x7640eb81d312ba 0x74c2e5895c8b8b)))) (q (q (q (w 0x1aa22e5c1d703b2 0x3ba43b2c31d0bda 0x14c43b4869b11c6 0x15b42b8899b1286) (w 0x1b5c4068a3d1372 0x1ddc6ea85cb12ea 0x257449088a30b6e 0x7640e985c5195a)) (q (w 0x350a2dbc65303ae 0x2eac1b245c585aa 0x21545fd8b2512e2 0x15742ba856d12a2) (w 0xe6c5e38e710d72 0x18b441886a7121e 0x28ac1a28ee90696 0x2c7c4d982271336))) (q (q (w 0x25d44718a0b101a 0x170c24886990d2e 0x74c4ae89211146 0x16dc0ca81d903ae) (w 0x4941a28a7a86cb 0x137406a867b189a 0x6542e385c102ae 0x1e5c44041578b6e)) (q (w 0x76417e880d0cf6 0xbf647185c70b82 0x2d0c01b86771545 0x10c005814b05fa) (w 0xb5c34886ac8b83 0xbf45928b43068a 0x329c2e08157000e 0x238c0eb81d303b2)))))) (q (q (q (q (q (w 0xe6c35e41578086 0x1a241aa862d16fa 0x29ec2598a2b0d16 0x158c4818b1f03da) (w 0x6544ae89211146 0x10c4718a0b0b6e 0x1c1c2e289710bca 0x74c0eb83651baa)) (q (w 0xd5c08e41ed83b2 0x10144ae81571062 0x10c34e88e31416 0x1c1c2e289710bca) (w 0x74c0eb83651baa 0x2940f6895103b2 0x55e2db86a10b6e 0xfac3168d7d1915))) (q (q (w 0x98c10a41ed83b2 0x254432786930d4e 0x15742b685710b32 0x2f1c73886b911f2) (w 0x228c0f6839b077a 0xd946ea81951242 0x266c3508b1f1456 0x257434d88e3101a)) (q (w 0x75c0ec863312ea 0x21dc2db815703a6 0x902052c5b7014a 0x1cfc35f415784c6) (w 0xd442918bde83a7 0x7661508a2083af 0x22820f6c3bd07d5 0x3c746f642159c62)))) (q (q (q (w 0x219c0cf882085fb 0x21a451a8aea86cb 0x200c434440590fa 0x17061b989fc8b6f) (w 0x170e052827b1949 0x270a205c0a50815 0x2944d045c5814a 0x172e0528abc8b8f)) (q (w 0x32007c0a5001d 0x294004400d814a 0x18b605289888013 0x204a327c0a516dd) (w 0x2946504653814a 0x1a4e0528ca48d23 0x35a2350c0a51aed 0x2946dd4707814a))) (q (q (w 0x1f560528bc48eef 0x2642376c0a50dd9 0x29469a4813814a 0x213e0528d069063) (w 0x354227ec0a509f9 0x2947234855814a 0x21de0528d8e90c7 0x1fea440c0a519bd)) (q (w 0x2941b347fb814a 0x1146052845086cf 0x2892443c0a514ad 0x29422248a1814a) (w 0xf8605283e0888b 0x2242424c0a51091 0x29419e4891814a 0xae605282b8867b))))) (q (q (q (q (w 0x42a451c0a516f5 0x3ac36140a5814a 0xfb467c86928217 0xe6c71746c395ce) (w 0xd141f683e90542 0xfa415e8f109173 0x368a471c57707da 0x263a47cc8f50266)) (q (w 0x2bcc0178d7d0d2e 0x257a480cadd0cfe 0x258c1508cfb0922 0x1f6c4cb890115ce) (w 0x20b44068dff1336 0xd14021896306e2 0x243e0308dcc9203 0x7b43db49019202))) (q (q (w 0x20b40738e5f14b6 0x88c02188df10e6 0x33e4480821d06e6 0xa8467d41ed9202) (w 0x265c24883ed12be 0x258c0f68dff0fb6 0x69c1cd8cdc843b 0x25844b181ed043a)) (q (w 0x178467c890e83db 0x7b41628ae707da 0x1e7c19486a883db 0x64401786330cfe) (w 0x1bec4cd8075179e 0x37b440685e31a56 0x21cc46f8ef30bfa 0x10c16281ed032a)))) (q (q (q (w 0x8741388162843b 0x28dc02182c51de6 0x305411688be843b 0x23d41e188510266) (w 0x3bcc7aa83e11b9a 0xe6c16281ed10e6 0x186030821d146e 0x2a040a78c1719fd)) (q (w 0x25346558ca91b9a 0x1fcc0f683df007e 0x18ca10ec061058a 0xbc453879f8cfe) (w 0x774416854f01ce 0x37344f885e3011a 0x10c43988df195e 0x1fcc0f683df068a))) (q (q (w 0x87610e8061058a 0x7b410e81b114d5 0x17f210ec0610086 0x33e452a820504ea) (w 0x87403082c50086 0x153e3f985fc84eb 0x18410e827500b2 0x2b62030c043058a)) (q (w 0x4c4508ac71896 0x32a41168cff0c1a 0x19f4345867f12ca 0x2c7c4cd87d11afa) (w 0x21cc48f8997101a 0x25840308963032a 0xd14021895f06f2 0x1640f683df07c6))))))) (q (q (q (q (q (q (w 0x8760f6804307c6 0x237c5e78aaf005d 0x1b7426e867a84eb 0x37f4116838b19fe) (w 0x1bec13a80750536 0x16146f6867d14c6 0xe6c1f083bd0896 0x7b40ca887307ce)) (q (w 0x16c44b0806112c6 0xb0c10e804312be 0xed47988850843b 0x1c4c04782db038e) (w 0x247c44f84710ece 0x1b4c2e4828312b6 0x9d602188df101a 0x9d4306822d1425))) (q (q (w 0x1aa421c84ed0be2 0x19fc08881a715e6 0x2c7c3e8880d1336 0xf9c1a289630086) (w 0xed61cd81a684eb 0x8744b1896104ea 0x8742488061132e 0x6c441640618586)) (q (w 0x6545868e68843b 0x9d66f686fb11ea 0x237c13a80e70439 0x7b443980610086) (w 0x2dc5a984d280c3 0x105c42682fd09ce 0x296c37e804500fe 0xf44783839283db)))) (q (q (q (w 0x28b43f0421d8736 0x124c07c851284eb 0x12ac57b854919aa 0x37b43d1879b0b36) (w 0xf8e46284a087bf 0x6b413d8c2f0231 0x128619482568233 0xfcc1f8809d1231)) (q (w 0x20e2269c78110d6 0x161624883f507ee 0xeae1d58c2f0b85 0x170e327814702fd) (w 0xe8c5d68719175d 0x126c2528c128cf7 0xfc440789fb1232 0x174a38cc5e307e6))) (q (q (w 0xfdc1f887190e3e 0x1f0a38cc5851246 0xfc41fb85d909a6 0x248c38c88bd03ce) (w 0x260c48f43f78b0a 0xfc462244d38f02 0xfc426943f587ea 0x24641fb892707e6)) (q (w 0xe8446543f19bda 0x1a6c1fa891a8743 0x37b43cd83f111ae 0x53c0de43f1923e) (w 0x93e0fe824f1d2e 0xfce03c813d031d 0x3fa1fac3bf1c45 0x21ca1fbc5ff15c2))))) (q (q (q (q (w 0xf62269c82d15ae 0x241a2c2c18d1316 0xa9c3684117822e 0x315446445d98546) (w 0x1c6603a88950f12 0x21523f5c7eb1b7d 0x93410d8cbd181a 0x35e26a80d68437)) (q (w 0x2bd23f9ca9b102d 0x73c12248398a6a 0x37640228b00848b 0x1cfc2da8bcf0666) (w 0x2c6a435c3f1138e 0x225648489130cfe 0x2b9431c81a110f5 0x190231cc67f1a26))) (q (q (w 0x160c40583d3075a 0x25544568639055e 0xfc433f88951a26 0x14c42f88eee8c73) (w 0x2bcc1d783ad079e 0x23740d3862106a2 0x15b42b885631dea 0x18e644a867f0c72)) (q (w 0x1d4c6f08b3516c5 0x3b9c57548959bfe 0x238462848a79272 0x20c14881b50942) (w 0x203c50686bf0b2a 0xaac51a84a187e2 0x22f61e688a715d6 0xfc4040807b0d81)))) (q (q (q (w 0x15340258e42918b 0xa4c43e88c987e2 0x2c41848c07118a 0x2cd4198832d16a2) (w 0x25bc45888e91a8a 0x203436988a7117a 0xf3444a880f141a 0x1f4144886a912b)) (q (w 0x3dc52d86bf04ae 0x174c21886a6917b 0x179435648cb8bd6 0x11421d875e8d5b) (w 0x2b0c54185450a96 0xfc426385270a3e 0x6ec76c88a88ebf 0x148c2d248d7836a))) (q (q (w 0xfcc72184e49203 0x26e457a86fb0956 0x8a2487c3f11bda 0xfc42cb84e50862) (w 0x24661f88b4c8b2f 0x16d403a812d0435 0x287c0c6491b979e 0xc3c48a491f865e)) (q (w 0x151e2a38e8c9243 0x248e1e082491451 0x249e48a87ab16c5 0x25bc458804112c5) (w 0x23fc170885b10fa 0x23a41f8814f028e 0x84c6fd8e949267 0x1d3c37d82dd04be)))))) (q (q (q (q (q (w 0x1bf459588bf124e 0x21f44b788b11bda 0x6943d5885b11fe 0x10c34a83f1122a) (w 0x51c0a7812d0152 0x25223a7c933034b 0x21f409686331e4a 0x6963a781a511d2)) (q (w 0x216c43e819b12c5 0x6960a381a50e9f 0x258a3d5c0151149 0x3bb2452c87d033e) (w 0x4ac1b883731b26 0x4ae01d80d5035e 0x322c776806d09f9 0x6bc1b883730236))) (q (q (w 0x249e64583ec8237 0x71c5d08e7513b5 0x11dc1aa86bb074e 0x26cc4058a0d1456) (w 0x290c4078b1f1c42 0xf9433e82a10586 0x249c18283c30646 0x4ac08d8367018a)) (q (w 0x22c405480d50076 0xfc40d7855d12de 0x3dc4528600818b 0x31441b411b90fa) (w 0x1554240864f0236 0x21f447f84dd034a 0x18cc51189631292 0x2c344d589c0818b)))) (q (q (q (w 0x258c062885b0e9e 0x13740d285550aba 0x252443e80f711fe 0xe8c34740c58c66) (w 0x258c06289150342 0x6942aa855d10fa 0x18cc4a488ff09ba 0xe62062c69511d2)) (q (w 0x1c49483210c26 0x69426e855b018a 0x69400584690016 0x1f342f940c589ba) (w 0x4ae4b986aa8237 0xc8e41484971371 0x20dc0748a5b0dd2 0x11de4b181a11292))) (q (q (w 0xe8c26ec55d1b4d 0xe8442d81ab02aa 0x69443e8b1f0e8e 0x31447f80bf05ae) (w 0xbbe021891505de 0x6540d581a310b5 0x216c3a781a28357 0x6ac090803b0b86)) (q (w 0x2c62680bf05ae 0x21f407b887d000e 0x23a423f82ff0626 0x252406288ff05de) (w 0x20dc16b8b308347 0x6ae4a481a311d2 0x15744b186e9169d 0x37fc3d480430aaa))))) (q (q (q (q (w 0x68c49c80cd034a 0x2cd44bd41a38356 0x171c5a789628357 0x39c43e42ef8a36) (w 0x14642158127106e 0x157459a832f05de 0xf3434b84810aaa 0x23a40d28939000e)) (q (w 0x49c68f8914824f 0x37fc40687a90da6 0xf9c32f81d885df 0x245434b897907d2) (w 0x1ea43698a43024e 0xc4c6ff880d05de 0x1a6c474847f05fe 0x313405f82d70346))) (q (q (w 0x31406680070016 0x68e5e98a42824f 0xd446ff88950ea6 0x1a5c23488e9061e) (w 0x1c8a0ecc1a50016 0x352c521822d1702 0x76448a8acf152e 0x31434b89791276)) (q (w 0x2c23482f511d2 0x76609381a5019a 0xa3c1a281951ebd 0x21f45c087e1179e) (w 0x203437d8a0d0da6 0x9345218ded101e 0x23a416b822d0716 0x334005846905ea)))) (q (q (q (w 0x3dc52d42ef834a 0x21f45c0874f05ff 0x352449d43a19486 0xbbc01b83a10c2e) (w 0x3145678eed0c76 0xbd4474848105e2 0x694066800b08d2 0x15743a0885a85df)) (q (w 0x21f21d0c91511d2 0x5cc6d8836708ee 0x306c54b83a11246 0x5ce48a830f0902) (w 0xe8643e8b8105fd 0x3140b9847f9486 0x23a41788abf017e 0xc3c234893905ea))) (q (q (w 0x7644a482ef122a 0x2c62680cd024e 0x11fa05fc1a5000e 0x245418780bf049a) (w 0x11a417a88e905de 0x49c0d280cd0016 0x245205fc1d91292 0x21f43a781a11686)) (q (w 0x2c17a87aa824f 0x2c1c526884882e7 0x288c09541d9835a 0x49e09389628257) (w 0xbbe0d280bf0725 0x1a6c1cc822d16bd 0xc3e49c81a50d2e 0x20dc02180d50de1))))))))) (q (q (q (q (q (q (q (q (w 0x252407b8de911d2 0x384067831f061e 0x1bec177887d0b2a 0x49c0d289391bda) (w 0x290c5f98468824f 0x49e0d2800b024e 0xc3e474874f179d 0xc7e43e8043077a)) (q (w 0xf2c5b283450255 0xe40e781d1018a 0x37fc3f780c70257 0xc7c48a8e8f106e) (w 0x290c43e82ef1702 0x49c26d894917e6 0x69449c8ded0df6 0x26d41df830e839f))) (q (q (w 0x252406382ef000e 0x37b437d812709b6 0x290c5c0887d034a 0x3bb4124839883a3) (w 0x6945f981cf03a2 0xeec1e086f0839f 0x97c306430f83aa 0x84c5e084990c4e)) (q (w 0x1c2c1418b0314b6 0x74448a885b0e9e 0x3bb418283b9077e 0xbbc4b788b1061e) (w 0x203c3e98dff0ea6 0x23a407b851512fa 0x12fc43e81cf02e6 0x1e6c09384db1292)))) (q (q (q (w 0x7460d289391bda 0xe8452d88af1485 0x20da187c87d01ee 0x2d0c48a812b1bc6) (w 0xd8c0e8830f0e9e 0x5cc47480f70a2a 0xbbc1cd887d039e 0x136c4a480c7097e)) (q (w 0x37fc3f78753024e 0x2fc0d28ded0f36 0x49e2d4897c818f 0x23a4346832313d5) (w 0x3a40cf89150086 0x24e441b84770dd2 0x3a64b1894910fa 0x129c20b843b0dad))) (q (q (w 0x1b3c389863103de 0x4ec03f83230d9a 0x1e042ca86fd14b6 0x290a095c3f11bda) (w 0xe0a0b9cb8103b2 0x27a41f241cf8736 0x38542cf41d18532 0x144420781b3094e)) (q (w 0x1e6c4b788b11052 0x300451183f11bda 0x4ec0ec8a4303ca 0x68448a81730ee2) (w 0xccc42d820d0256 0x1bec36983451a72 0x37b440687390f52 0x25bc45880a91bfe))))) (q (q (q (q (w 0xb8407489631272 0x3dc06280c711fe 0x3a61f8887d1292 0x4ae1b983711dd9) (w 0x3a447486990c6d 0x1a6c074c00712c6 0x21f4560883682e7 0x216a0ecc8e905c2)) (q (w 0x7645c580d5119a 0x1d1c0b988e905c2 0x31c47f81a5163e 0x136c05f887d018a) (w 0x79c08540bf81d2 0x13844c58bce818b 0x21f45c0877081d3 0x1e1c1f984b48217))) (q (q (w 0x157c27287631c86 0xfc4543417387e2 0x7661f886c6834b 0x1b32001c3f10005) (w 0xfc4367420d87e2 0xc3e1f88b2285df 0x1d9a18fc3f107fd 0xfc444c43a187e2)) (q (w 0x11de1f8876887ff 0x1b0223fc3f10e09 0xfc4362455b87e2 0x170e1f88b468b3f) (w 0x2df22bcc3f10af1 0xfc45fd461387e2 0x19f61f88c088c77 0x3002347c3f117d5)))) (q (q (q (w 0xfc464d46c187e2 0x1b1e1f88c5a8d8b 0x20fa366c3f110c1 0xfc45bb46cf87e2) (w 0x1bc61f88d868dd3 0x161a382c3f11c0d 0xfc470a458787e2 0x1061f880408e17)) (q (w 0x35aa208c3f10821 0xfc473a471387e2 0x1d8e1f88e428e83 0x2fe23b3c3f11359) (w 0xfc42b7476987e2 0x50e1f881428adf 0x16423c3c3f116f1 0xfc4136459187e2))) (q (q (w 0x1eae1f88e8684db 0x39da405c3f118a1 0xfc405d483f87e2 0x9e61f882788177) (w 0x9ca3f8c3f10fe1 0xfc4318427387e2 0xd761f8835c8c63 0x223a424c3f1188d)) (q (w 0xfc4352486187e2 0x1ade1f886b68d4b 0x2cf2320c3f10c81 0xfc4597488f87e2) (w 0xb661f882d89133 0x1392452c3f11d7d 0xfc40bb44e587e2 0x21fe1f8887e82ef)))))) (q (q (q (q (q (w 0x10222bfc3f10afd 0xfc406e440987e2 0x7b61f881ec81bb 0x1ce21f8cd2d1229) (w 0xebc36648af85ae 0x249e0218c34919b 0x2e8a499c043187d 0x56c54749438086)) (q (w 0xc0e3db830292a3 0x248a478c04311e1 0x10c691492383aa 0x25964ca894c92bb) (w 0xa3a247c505091d 0x25c61ed896d86fe 0x1bec3ad8725031e 0xbf24bdcded0d7e))) (q (q (w 0x368c46a4989897e 0x2da447e498b91da 0x20ea4c7c8e71226 0x26564398991903a) (w 0x14ca4cec2e30665 0x95c255831104ca 0x28f44d98a7b1c96 0x13642aa49a18342)) (q (w 0x182413186c489b3 0x33d24d5c4531ac2 0x10ec318471f8e3e 0x37b43318cb4935b) (w 0xd5c07582270e72 0x10bc23a8a06844f 0xd445e686aa8cc7 0xebc1af86c8936b)))) (q (q (q (w 0x1d4c601899304ae 0x2246d249c39bfe 0xe0c0258384939f 0x2cac19386fc93af) (w 0x27a661b83da864f 0x27e615c80d91aad 0x240a4fec357104d 0x156c36443df87be)) (q (w 0xeae16283aa9417 0x38c2509c08915fd 0x6540518b8500d2 0x28e5098c7b1872) (w 0x217c51a8af30b0d 0x37b43ec87810f36 0x161e20b85231206 0x2902051c84f0145))) (q (q (w 0x12da292c4170a4a 0x3aaa3c2c47f0f0a 0x6240c38be10b32 0x284e096818e8b33) (w 0x1c236fc4170dbd 0x23a2038c83706c6 0x39c48f43639daa 0x287e1638a42943b)) (q (w 0x287617083571439 0x27b63e089ed09c1 0xa641a281dd0659 0xe241cd822d07ce) (w 0xb8439e87490f82 0x1cf629986a88713 0xbba3a4c2c31485 0x11c436b47c18272))))) (q (q (q (q (w 0x37b43c084a7093e 0x63c03f858c944b 0x242409f88ec8b1b 0x1bf40b9858c9483) (w 0x10c42ad84e482e7 0x150c24d849f0036 0x3f2272c3f30272 0x194446e45438b3e)) (q (w 0x29562b181108b1b 0x1d8c487852b07fd 0x295e6f686fb07e6 0x129c25584af02e5) (w 0x5ce6f687a30df6 0xe741cf820b1781 0x29ae2708b5113c6 0xc6a543c80b0d7d))) (q (q (w 0x28a18dc1050066 0x3c0c43340a3858e 0x2a6e1ab8af2951f 0x346431980430062) (w 0x74c6324aa3833e 0x15ce5518572957b 0x19a42ad85bf0d91 0x6dc170822f046a)) (q (w 0x1d9a560cc671547 0xe1445f822f046a 0xeda1c2c6bf0db2 0x3592561cda70ad6) (w 0xd144714ad3877a 0x2b4c47a863316ea 0x21cc03082c301ce 0x10c01881950606)))) (q (q (q (w 0x1dc2471c573105a 0x3ce47884ad39bbe 0x1d040e34ad787ca 0xcde63a833695b3) (w 0x31d256ec19507d9 0x1afc39f83310d2e 0xd5c43980e70086 0x10c0188a43105a)) (q (w 0x1db22b9c8e30ae6 0xedc42d476d8b3e 0x564786877090b7 0x2bfe3b1877091c7) (w 0x322c6d0844b1b6d 0x2dd2225c77705aa 0x290c0f38a39030a 0x112c1f68693068a))) (q (q (w 0xef44df897505c2 0x10c01881950736 0x79c55e444b9b26 0x28a45218345137e) (w 0x1ddc2258df9160e 0x364c6158dd5194e 0x1a5c3198c2f0b66 0x15cc0218031032a)) (q (w 0x329c0cd8dcc8897 0xecc6d349759af6 0x276439489748767 0x1ca62258573032a) (w 0x2a3c4dfc15f0c65 0x6541b989751e16 0x112c41d88730ae6 0x2af616483ec9473))))))) (q (q (q (q (q (q (w 0xf2251cca39032a 0x1ca42258a391362 0x25d461585728793 0x2e244b04a398896) (w 0xa640ee83329603 0x1afc52181850e7e 0x214c170857f1656 0xc40cd8a8f107a)) (q (w 0x23e44284b0d8086 0xc45808b0d11f3 0xacc5324b018086 0x368c6f681870f02) (w 0x23e40cd8a8f1096 0xe6c5808659094a 0xb2402180310792 0x112c13e82710776))) (q (q (w 0x216a159c7291472 0xacc1e4844b0336 0xc451c83bb11f2 0x1ca41cd844b0086) (w 0x1564159c6330792 0xdc456e42c98ae6 0x18ca1e4c5730566 0x66c164874f076e)) (q (w 0x377c14842c98896 0xea435f88610e4a 0x256c42888f50266 0xa8402180310592) (w 0xf241618a430896 0x219c4df88728593 0xb2622582c91076 0xede7358e730cd1)))) (q (q (q (w 0xacc1b88cd30591 0x2bfa159c573032a 0x77c0f286c90ed2 0xa3c1488235045e) (w 0x1f52164c6bf0e4a 0x109c53b43c988c2 0x1bc036840b0012 0x88c34d8374884f)) (q (w 0xcc18d8129014e 0x67408282b3032a 0xacc0ce444b8566 0x48c06d84268ab3) (w 0x414019831b0252 0x29840ca844b0ab2 0x373c4af44278566 0x112c51080308897))) (q (q (w 0xa8452186970d36 0x28405380750112 0x171c530803300de 0x67421382b3032a) (w 0xcc0ce44278566 0x27140b645738566 0xdd41118ce51486 0x4a418d84a50d36)) (q (w 0x48c06d884f0d2e 0x6742b98195020a 0x41621382b314c2 0x185431c8aaf136d) (w 0x18cc2d985510896 0x18b428d869b0d2e 0x24842e384890b8a 0x6740828539109e))))) (q (q (q (q (w 0x41428b82b3084e 0x48e34b844a820b 0x52c44583b50301 0x29840ca806919e2) (w 0x136c0a385528303 0xc6c67782148637 0xc6e1598a61020a 0xc341ea82c91485)) (q (w 0x8b435d8b7511d6 0x39143ff8187030a 0xe8c1708dff1656 0x227c4ad88731216) (w 0xb261598bd714c2 0xa84091ca210245 0x2840538a4300ea 0x1a40ca884f0146))) (q (q (w 0xec5308105042a 0x48a051c2b3033a 0xaac0b641238566 0x3264728806486eb) (w 0x1a41ba812300ea 0x27e2032c2b314c2 0x8b402a83830736 0xfc40328a4311d6)) (q (w 0xb2435f86d90146 0x1a45eb819505c2 0xec5308105042a 0xc2032c2b3033a) (w 0x15ec2ae80650d36 0x52c18d86330c9e 0xacc5308105042a 0x193c2e382d080cb)))) (q (q (q (w 0x15f4032810101aa 0xacc530819d0636 0x28e459892080cb 0x27c252884f0542) (w 0x222c205803b0142 0x119402e84611d8a 0x29840ce819500d2 0xec451409f8566)) (q (w 0x552091c57d0c9e 0x2e2c091817f062a 0x27c10a80d509b6 0x29840ce8105032a) (w 0x51c10a409f8566 0x2984032809f0296 0x1462032c1050566 0xf445ba409f9772))) (q (q (w 0x1fe427141239b46 0x52e20384870916 0x55621e81051771 0x52e0a580cb09c5) (w 0x18cc01883510fb9 0xc2164c69b0d2e 0x146c16443158d32 0xacc0ce8539109e)) (q (w 0x290c0438da48593 0x112c4f181dd03ce 0xb8435f873f0d2e 0xacc34d80310c66) (w 0x14640708b748637 0x18cc25e84e306a2 0xc6c34d803100ca 0x5541648105042a)))))) (q (q (q (q (q (w 0x290a18dc2b317ae 0x52c2054297852e 0x146401d863309aa 0xb2418d81011532) (w 0x674032819502aa 0x27a0a5c2b314c2 0x102c243817d0196 0x65454c82d10132)) (q (w 0x26606a8101020a 0xe6c34d898b0c65 0x171c316848b0306 0x6740ca80d50132) (w 0x21a40328a4114c2 0x227204cc2b30296 0x2454032890b1e66 0x146c40d814b109e))) (q (q (w 0x21c54e409f8566 0x5b428c822d1486 0x18cc27180630d2e 0x27c0aa869b0062) (w 0x2f5c0828099042a 0x52c43480651482 0x341444540878566 0x14c0bd855d0e76)) (q (w 0x29840ca800b00d2 0xacc40d8065113a 0x85426a85ca80a7 0x262c3d1839b00a6) (w 0x10ac49d869b1bda 0x21a40328a41020a 0x67406d84070806 0x18cc34b82b314c2)))) (q (q (q (w 0x28b2029c14b010e 0xf3c48540878d36 0x315a04cc67f14aa 0x185c23182151bd6) (w 0x26430f86151692 0x6542f28d7d068a 0x298449d8559020a 0x1946ff87ef113a)) (q (w 0x266159867f0896 0x242a04fcacd1409 0x19fc52a86b90746 0x26404f89208197) (w 0x32c30f893b00a6 0x19444e8dff0ffe 0x1aa204cc2b317ae 0xdec3668583010e))) (q (q (w 0x1bbc33484c505ba 0x16a431286270c5e 0x1f9c3e8888b156e 0x21e159867f163e) (w 0x197416382cd04a5 0x1a9c4db85e31242 0x24ec02980990a36 0x32c043861f0cfe)) (q (w 0x112c6ff87ef0ffe 0x2f5c032889d1036 0x1b4423b40538566 0x1d45108a4280cb) (w 0x29c05082a10572 0x21e03480d9022a 0x14e34b80530c65 0x4a204cccd91485))))) (q (q (q (q (w 0x27e01c80a70446 0x45606c83bf02f5 0x99c10a81491d6d 0x4140ca806d0782) (w 0xacc530819d00a6 0x5561ca80528297 0x2bca0b6c2d30971 0x187c28d8a55145a)) (q (w 0x222c1e4861b113a 0x1a6c0b68921034e 0x18cc0ca853b0b8e 0x52c00680390292) (w 0x2984029839b033a 0x187c214417b8566 0x19fc0d3888b0c36 0xe40b689210c66))) (q (q (w 0x29840a5800d033a 0x2ed20b6c2b3032a 0x13743e74107820e 0x27c043844a84a7) (w 0x102c018843d084a 0x5b4083825301b6 0x340aa839b02f6 0x52408a86330296)) (q (w 0x654029819d14c2 0x158c59340878566 0x6046d3889d0d2e 0xacc49086330cfe) (w 0x21c1108dff0fde 0x94c06d80df0816 0xe6c0bd810702da 0x34005863302aa)))) (q (q (q (w 0x6745308149022a 0x52c0ca80530566 0xb4c25280a2810f 0x15444580a10542) (w 0xe4043825100b6 0x6540a48115001a 0xacc530819d00a6 0x88c27e40558296)) (q (w 0x5f4007803916d6 0x51408080d5022a 0x4140ca8055042a 0xacc530819d00a6) (w 0xbc406b40558296 0xb4401c840b001e 0x228c0a2810101aa 0x1a403782150b8e))) (q (q (w 0x674530814b00aa 0x14c08282b3032a 0x1561558a8680a7 0x71c2cd82650d79) (w 0x1a3c1d086470c92 0x191a02dc6891616 0x16c2598e210d5e 0x1fbc1aa834b0d4e)) (q (w 0x37fc53d8a2b0fb6 0x21ea02dc523163e 0x36da034c835033e 0x1be1e183c51856) (w 0x201c49b40879116 0x28e28d855d013f 0x5fc09687f5126d 0x38437d887b0146)))))))) (q (q (q (q (q (q (w 0x25f469781211bda 0xb0c16a80971486 0x36dc1b880d907ca 0x21c4ec819500da) (w 0x29475e406d9116 0x27a04bcf390086 0x60c2ae80970a36 0x36dc16a80d912fa)) (q (w 0x14c0ca8f3907ca 0x1b4445808713b2 0xdc46c98db6812f 0x222c04389d9012e) (w 0x1cdc04a8a4e812f 0x10c473834506e2 0x355c09684df0aba 0xd9c5ea8124812b))) (q (q (w 0x21ec4aa80f7012a 0x23f40a380c90186 0x35413380bd1aae 0x654043806d012e) (w 0x10c473805301ca 0x1a65c480691116 0x1aa2036c03f1485 0x1b6c31d808786aa)) (q (w 0x15d4298852b0f0e 0x19fc590881d1552 0x1fbc034896b115a 0x15d41d98dff0ffe) (w 0x3c2451f8db6812b 0x25e0d6834506e6 0x30bc04b806f160d 0x239c33f809510b2)))) (q (q (q (w 0x1a5c6ff87ef0086 0x7643ba845c80df 0x1be0378632812b 0x1ea47048e9114ad) (w 0x1ac49b40979bfe 0x38244aa409f90b2 0x239c037894701ee 0x28e43d80690086)) (q (w 0x25f4052c4af0dad 0x28c47e8ef5007e 0x1a449b85951486 0x239c037894701ee) (w 0xfe4aa887b0086 0x130c342851d08d5 0xdcc15e83e48147 0x2f413d8db6817b))) (q (q (w 0x165449b40bd835a 0x36405e80c39486 0x251c07b806902fe 0x21ec02188e700de) (w 0x15742ba8859035a 0x3dc03480c2817b 0x36dc1b98a5d128e 0x239c05e83c50786)) (q (w 0x6b4037887b0086 0x108205ec57510b2 0x1bf2061c3ff0eba 0x3dc03480bd025a) (w 0x10c473806f128e 0x148c4a340bd90f6 0x4b430040c980de 0x1ecc4e385b501af))))) (q (q (q (q (w 0x2f403485a1007e 0x21ec02188e701ee 0xcca01fc06f128e 0x32401f406f85ae) (w 0x2f603f86c0807f 0x1cfc03a8a7d0665 0x20d2064c6bf14b6 0x24da06cc03f0a6a)) (q (w 0x29ea06dc977109a 0x25f406fc9b918ee 0x1a44bb82c31b66 0x239c01f883506ae) (w 0x40634b80d90086 0x4b447e8a1d10f5 0xfc2418834820b 0x21ea083c04311ce))) (q (q (w 0x4b4082814d081a 0x1a408384bf0aaa 0x4044a380eb06ae 0x20d406c84910b5e) (w 0x41602188e7007e 0x168451787950f51 0x1a424881050aba 0x251c075835701b2)) (q (w 0x239c01f88350202 0x251c07580db0086 0xfc41a80d90202 0x2bf206dc04311ce) (w 0x36406d895500d2 0x1bec1b0887a81b3 0x10c47380691bda 0x290c49b803f106a)))) (q (q (q (w 0x6c4de403f81b2 0x13407f40d98032 0xb8419940db8096 0x4061098ea681d7) (w 0x416077850b0b85 0x290a083c16b1485 0x3aac48441158486 0x19c449641219482)) (q (w 0x51e1918a5a824b 0x290a0a5c91b1485 0x86c52141559a76 0x5b65e9886682d7) (w 0x33541778d410829 0x1e5c4da851082f7 0x1a9a0bec99b0da6 0x223c579417f948a))) (q (q (w 0x34dc06e8eba8303 0x24c4449866281bb 0x6c0a38af51372 0x144437e8a5b008a) (w 0x20a40c1cded0f36 0x24bc0c18512842b 0x60e6f6884d0f36 0x60c49a814712bd)) (q (w 0x21b440888708307 0xffa10dc86f10f2 0x15b4255820f0f1a 0x26e43cb89fb0876) (w 0x886406880f15ea 0x492111c84d125d 0x1264582412597a2 0xfe01f89608487)))))) (q (q (q (q (q (w 0x91602182b70489 0x1e40c7804d0dbd 0x10ec2558bed0366 0x3d44e3879713f6) (w 0x20344078af51372 0x94e20b884d0d7e 0x1dc2133c99f1299 0x1c3c2cf80790276)) (q (w 0x36bc199835503de 0xace35f873f05c2 0xade3cb817d0cdd 0x94a15cc14507e9) (w 0x23bc46788f71112 0x3ae07b80ea858f 0x25a2164c5231c09 0x25bc12942cd935e))) (q (q (w 0x235c164852312f2 0x21f2168c80d0f7e 0xc6e4348a3517be 0xb1e29b82c710cd) (w 0x25e202cc2bb00b1 0x325215dc9351c0a 0x26e2191c105135a 0x202438f43618966)) (q (w 0xd9e11681dd14fe 0x1d1c6ff87530cf5 0x163c46e4375963e 0x6d4149437b91ce) (w 0x2da40b643b3836e 0xed6513848482db 0x1a4a1e1c5b509ed 0x1a4a1e2ca4d0586)))) (q (q (q (w 0x179402d427184e2 0xfd61d188028793 0xffe07b844311b1 0x23a203c5230305) (w 0x414318440b89e6 0x103607b8406820b 0x1eea210c1d31bb1 0x109e2d6842585de)) (q (w 0x290a21ecc03180d 0x4f458444438536 0x1b5c24a854888c3 0x11ae1708a6a88c7) (w 0x2c54241c3af0e79 0x138433f8c0304ae 0x4fc56d88890382 0x37b44fb82671482))) (q (q (w 0x37fc3f786bf0eb6 0x63c2b18462890f 0x237a231cded0df6 0x242c47a848996d2) (w 0x18f42e4848708c6 0x1afc3ad8b1f1476 0x11ac46e44878d32 0x226c4a788f31212)) (q (w 0x1d6c31e8699090e 0x11ae14186bf0e7e 0x32c42e826b0a01 0x4fc0b4854b089e) (w 0x39444e8bd7098e 0x18f42e4846b00a6 0x2c7c5158a3b0e8e 0x1eec2d5885c8197))))) (q (q (q (w 0x5a445b80f505de 0x2f5c26380d1025e 0x1724243805301ca 0x1e6c37d8b1f1476) (w 0x290c04183b31bda 0x5a635f87250196 0x1a041ce807303e1 0x11dc603870f0be6)) (q (w 0xbbc2ad859f0f9a 0x272135c2a7003a 0x1dbc106845d003e 0x2a3414983810d06) (w 0x4dc15382a304d6 0x153470089710276 0x23cc4848b15144a 0x5a44a7894d113a))) (w 0x32c52180830766 0x1e044fb875b0e4a 0x37b435f87e70df6 0x32e31e85c9163e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,1080966727188471920),(17,8670956108524597166144),(18,71031291772857637833588850),(20,19647221536770239666315286),(21,12618036870511105531926),(22,1058448728514551943),(23,14362787926),(24,12214255649),(27,869297543829495962),(30,116561924137097),(31,15705055338),(32,30226724424455897108176925),(33,1581239),(40,1085497266528559277),(41,1761313),(42,279804674422274725315143262222),(43,111611974221965),(44,8892366574258851537069),(45,279805884639591634223956770849),(47,981890282352754721),(48,128655813894240),(49,517946396431958042),(50,247613398103517349159771635746),(51,1010262439420710375717817466898),(52,128649974784033),(53,508960089508675613),(54,8892384591956230758446),(55,1396214294466838550),(56,103372013050117659717984311),(57,4280113035200017391648),(67,1693417238545489961),(70,8892199941622327533721),(71,767611684168065468537604784168),(72,102816081518622),(74,262470491963684835303855570950),(75,16617317566371968714802199325762125855),(76,132502560792622),(77,8892267487368991449224),(78,12322780866295170981919),(79,8633778850167461257248),(81,4243188033951512281110),(82,508960090381475872),(85,1085473625216540847),(86,130298302439483),(93,34155844167298768595017762),(94,123615579906890551015989263),(95,131956093378672),(96,206715904393304),(97,252569994259112268749202841606),(98,11437445244293988343833),(99,1080984319642722416),(100,4746544413844701197895758948589590),(101,596756922445281246864336347167),(104,856757880895007686586643243027),(105,826978101976098343806891646990),(107,66192267688615845080293398),(108,517972787932028935),(109,58830448975883),(110,2332724721747608004249684594130975),(111,8892123330394641072160),(113,1080947479962943520),(114,14362001441),(116,26296534923593983151300622),(117,93695994163116321102151711),(120,11437373171306787553299),(126,118477903405421912725274630),(127,58830449360938),(128,1360118426701742121),(130,454633859523935209813773013425043617865751),(131,106115422855214),(132,103371201177185291808202822),(133,1080925486374404118),(136,7718404188),(137,11142342363015744405542),(138,102815948431406),(139,70730204191747825176412186),(140,869290945887281182),(141,15053047625036465766440),(142,508963389251969080),(143,72846525437937515333279914),(144,539799892430474062016878739487),(145,34759015656392787813941270),(146,103371644061172647422779414),(147,8855491060922825105507),(149,8855306451825036828784),(151,86441553765684210439544854),(161,222846737750257574251306500102),(163,29319698144468330805977110),(165,708172733762614003680923615263),(169,8043627195683057139855),(170,96720965417101575888158752),(171,10994750418568285085706),(172,34758794277445106609111062),(174,1711431082534215707),(175,63228428640285),(177,8597218666330316988586),(178,126456119214177),(179,98967926202398),(181,1058448727105191982),(182,792352655991198925963592466462),(183,981870486713802783),(184,950359589014364275),(185,156546506101198065766588267816342144671770),(186,67133519155187911042231414372339908647),(187,16617317561419300461217300369379508230),(189,2194618929131117547133707317349356692469336431889643290630),(190,127243685661941274161635350),(191,511803955926912772305098475268947409494050),(192,2353044274388473596466671712133154),(193,8485898638504505892886),(198,1288047087694594070),(199,1288047087694594062),(200,1288047087694561294),(201,1288046537603203086),(206,12886147105),(209,96722736381093845670412320),(210,264949393471234821048244518918),(211,63229502775356),(213,8855301946572316475480),(217,2332724718724998253256490438705158),(222,91819019944070),(223,94018043199622),(224,864793395250806841),(225,71032915280009052676046986),(227,14905419600110310195234),(228,92918531571846),(229,1080993112984207494),(230,99515601338502),(231,1414234190802993194),(232,6369154516018870414313640757256242),(233,311),(235,4169401057655331938336),(236,1787947744971800582),(237,194621209362531),(246,2312449737668424247267662166745110),(247,10847144907794660253702),(248,10847144912192706764806),(253,1085494516071604377),(255,100617059360865),(257,8892371099301103132841),(258,8486322025807343861928),(259,1035927981531652239),(262,1823976541990764550),(263,846853145309220565352855535686),(266,3579064714897765163030),(269,8486484176280622923806),(270,6288010013253564645046023434280991),(272,2312442312143919440337592943951904),(273,463923544083587094),(274,65288783458239154064924822),(275,517962341498150937),(276,481935193277063238),(286,10994520702001000833034),(287,10994736874783114616842),(288,10994736881380184383498),(289,109411956121223640170160143),(290,1058472369222705325),(295,71032730817071915745009831),(297,19109741775214669350266416369177460767),(298,70730241085226080816947315),(299,35737886392352),(300,1053944578930204810),(301,1085494515534741673),(302,34759015656393339046199318),(307,981886979790856219),(309,5775620230892650961666192619338385082529898884357823106531338),(310,34456525915544701768908806),(311,846853145309220564801958363154),(312,6973680004563905896616),(313,2028436574538595664740951072702495),(314,767580859511324508864794476575),(316,1115125743146102711470055765401584230054576134),(317,869290946961055897),(319,16108069005),(320,7859263322892843270280),(326,277331515939638287204775952418),(330,8855419042361449373723),(331,792727004046802990),(344,14462535611105562427432),(345,156546838043034403108076754618266568245254),(347,8539434249679097091350955622326294),(348,102816485187731),(349,8855473039376483287072),(355,64684394056148669306454048),(356,508960090045931552),(357,109412029935226482185691215),(358,113643270303875484871221326),(360,594280736334798407080234713119),(364,279806791333785190817274806303),(371,11289668611578937106450),(372,11289920813158069854226),(373,11289920815357093109778),(374,53199193202680189032800391),(375,1841990940500246534),(377,102816485367922),(379,102816619585650),(380,1053968764360220768),(381,102816350888050),(382,47834259308566),(383,391843406298734606),(384,819754100241612915),(385,10470228001),(391,1012721393541430119660534218762),(394,15502589985),(395,544750443698991235197847158899),(397,72542633546310519351410718),(398,123616354697174790057508896),(399,1805998431794724936),(400,68312389427989571186147442),(401,263428181193132162911201778867074000165797877665488919),(403,18136064266755552825303066),(410,277331515939638287204440408098),(411,69519949675059811975553046),(412,1053962721878720659),(413,103366643605651),(414,869298094189404320),(415,463901001410535466),(416,70730646814484620961644594),(430,30226429353115760382459929),(432,508960090112991264),(433,8855274924974552252467),(434,837753100084658209),(435,72844274655902706757886055),(436,55315034689386229911437448),(437,7896026202249666093086),(438,208919893794908),(442,284758249259498832056902074400),(443,8892384613396708196527),(445,579421831557859770564293869599),(450,247606143921333798935885725702),(451,7674714826158548025480),(452,1059735010793124028277760385050),(464,1824012830304206920),(469,1085473624813707417),(473,166029410197518),(474,131955758121014),(475,33800682136693030283989992985841264343405891518498),(481,57494912166266087438690674832132268058),(482,7121253956603625078937),(483,896303953507817708089764036648),(484,279805582408136730566663094305),(487,522479686430556225),(491,35738154893360),(495,16617317566374689351388726445239181338),(496,7121294495597542572193),(497,55497297290311987246705503494408912910),(503,108203104115611853010690095),(504,1080969471202172961),(505,10551947481160811274251),(506,819690870269018142),(507,69520318695538267999698986),(511,66195551632414177451302935),(512,203417369460786),(514,8855301946567752417310),(515,8485939170901152227350),(516,7707600405823358069161214672863260),(517,421967084667289578646179748031015021772834),(518,8485939170902695739423),(520,555396320233986056471815510634630555992074),(522,13208332681419567013961),(527,12027664488512367419398),(528,391843957598109727),(529,827042477460455760500823244872),(530,1598796560622239750),(531,34458297014635613919461382),(532,7785513020),(541,1504253408134668358),(542,960738188240665839314575573024),(543,12766200791903456444442),(544,8080637785668265795699),(545,96768432914478),(546,1085466478256726191),(548,62477407485198973352655454410400923702),(549,126456722931745),(552,72844680538322124993282214),(555,916177787583101432530488442964),(556,8855491099954480889904),(557,12175256455500821782538),(558,12175328519691929477130),(560,16617195862012035563948715911994892294),(561,104575662474886722212847642),(564,1053962723422060682),(566,132503030833198),(571,1837523629186318408),(572,1072109273214080734491128037431),(574,104576326629737570555781146),(575,1769969634775760968),(576,120410617782426),(577,511803955926912767469136924381199492063266),(578,131953609867318),(580,11806735915087215157280),(582,71031476294353117611524250),(583,8701693507767119348545638724198432),(584,1892466),(589,1504246261309063238),(590,12322785372643846045710),(591,1504246261309063182),(592,55009039670789640770813983),(593,1504245711217672206),(598,4169360520861176045601),(608,481935193746874447),(614,864776896872423488),(615,12470404365078758055954),(616,12470512451469814947858),(617,684599923609698330),(620,990912328974418034),(622,14832001084),(624,1441187618913443872),(626,30512035821975053840924863109280808301809214152731),(632,827010140613364059372920627214),(634,8043645193035444650044),(636,4169401053807041175584),(646,126454038577185),(647,1540279456911474758),(648,1540279456911474710),(650,1540278906820018198),(658,255044967754003262176997089294),(662,104580717454739866206322714),(663,12618608874393092939858),(665,277330306866150144393750085666),(667,14362820694),(670,12765664862997775097882),(673,212942008510136900825406062598),(674,1558296054712647754),(675,360331405596942367),(676,1558296054712582170),(677,1558295504352788506),(678,355810211233259546),(679,8892384612297062351020),(685,1751918947952836614),(688,12986944727089064566861),(695,15052993577442286829597),(699,869290946961080477),(700,247617025508246573941046968348),(703,264949393729525270725957795871),(705,63778184716348),(706,19647258430245742634549270),(707,3894673285208839515104288868786231),(708,35738154885152),(709,13577884630810639474718),(710,8043600124601229033504),(711,4243233072146943696927),(712,284756435760206032662715162653),(713,3914940843157395123115444261830678),(714,355810211233259542),(715,960673812940915499691307376719),(716,846785747067592254316488155151),(719,1769933346462318598),(720,1585320401323098144),(721,1585320401323032608),(722,1585320401054597152),(725,194620672491619),(727,15705333875),(728,15705358563),(730,10551929453568162258970),(731,864791188040056862),(736,1085473624411078809),(748,123616354697173141394153506),(749,12175256457150223441930),(752,8892384591956231446688),(755,13577312604388663763017),(761,13282160193960348811304),(762,132506654941360),(763,108207716328598165709701184),(764,2312442299146564760276648040136722),(765,131957033582792),(766,8892384612296458338472),(768,66194370657973198062354454),(769,13577312603837364183087),(776,96768768434215),(777,34156176172663297475412002),(791,109412029908202684592807978),(792,15052993577442018517068),(793,1761394),(794,257522661221303457866307723295),(795,1080990366688133217),(799,1080993118353334442),(800,2353039321419279752183074357788704),(806,277331515939561726011110653986),(807,121510733349021),(808,53332421509152),(809,98968060395688),(815,7121240438104335441935),(816,103367400792108542871592982),(818,7343088965789655503642497999257626),(821,117659959230487),(825,15235440754),(826,15235178610),(827,14161436786),(828,72544220132991775053922418),(830,14942272545964605792262),(835,1666395090622799925),(838,287),(840,869293696008708231),(841,810744701695393960),(842,1499250),(846,126458199982195),(847,508965588275265615),(848,842273747646120104),(850,517290344560671889293384632693874076622882),(854,1693415589211209784),(858,72544035498890358384418863),(859,2292179710487074088275116151865378),(863,432),(864,15089702383366206349318),(865,70729281728434558066852000),(866,17531121683048928624328710),(867,255045873156951779398740230154),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(870,31738103172507353634668578),(871,517290344560671891711789746312284874416162),(872,15089887040847405711394),(873,3449143),(874,111230030877634737438457904),(875,53332488618016),(876,3547451),(878,517976086736068650),(879,463918595677175822),(881,12322906976431257542670),(882,508942495712141344),(884,33853944816845430664527916),(885,14206428078128464511811598),(886,8892317028064202793099),(888,7626473247218318473808636507652130),(889,3383583),(890,842266599142613106),(891,8855491103254223781948),(893,3514655),(894,17594266632214),(896,2028399433919380983149711151349784),(897,277328794306833002863205351458),(898,1824012831176761416),(899,7121294495597609738408),(900,3187043),(901,1837523630058872904),(902,3186983),(904,83568857112654),(905,247605841542282424690913067039),(906,3350823),(907,3186987),(908,80273610948623),(910,3350827),(912,247723820377620494),(913,463901001343385614),(914,3547439),(917,869290946961080462),(918,3186995),(921,3350835),(922,3383607),(924,30790016974870),(925,129207784136843),(927,3547447),(928,14942074387581001416719),(929,486447589735653418),(930,3383611),(932,12953460782),(933,1693417238075727897),(934,851280397144834163),(935,131951865233441),(936,1630365194696343594),(941,3547457),(942,3187015),(943,3858483555697685082973386129193243811514564614),(944,3219787),(945,14351814606019314769930),(946,67964407757748019673991420108867911712),(947,247605841542286926641138581510),(948,14351832620417824284678),(949,3285329),(950,1472695771055865862),(952,17044175241230),(953,3318099),(955,98967590625448),(957,3383631),(959,108203104115611853010952271),(960,3514703),(962,33853612730416107954470984),(963,7707602885330583078687521311957064),(964,80273610948638),(966,3187027),(968,1053895095537590298),(971,3449175),(973,3514711),(975,1761397),(976,869297544567668850),(977,3514715),(978,4243188036700492759072),(979,1080992568865276009),(981,1825612476385536330874805383479311),(982,5903665253400881897533),(983,475403131077349805912721063968),(984,14630494238),(986,114856808354507317928738876),(987,85772107784223),(990,3383655),(991,3449191),(992,123616022516156679824949254),(994,3948067152569081397327),(1000,3416427),(1001,3481963),(1002,986399382491603098),(1003,6899902032168378056819),(1004,396364600662482975),(1007,3481969),(1008,11437373169657520209951),(1009,1711431087903563868),(1010,3383667),(1011,3416435),(1012,3449203),(1013,8486321985116822626319),(1014,1062978719843836079),(1016,1012721392360838498943123038222),(1017,1585350637892403230),(1018,10551893420373029634070),(1021,869298094256513184),(1022,72846414644858892733243558),(1024,569510453225519528251844984854),(1026,1053962165746810910),(1027,508960090381549647),(1028,132502963200105),(1029,8782530966035846037480816169443342),(1030,420),(1031,424),(1032,4243215057748501389391),(1033,6936818041063652671602),(1037,12885540897),(1038,53331682918429),(1042,869297544567799922),(1048,8892389088408227872910),(1052,53332488224793),(1055,15052993577442018426905),(1056,747786514375157185341655736334),(1060,123323420558933362301591584),(1062,463919145969901590),(1063,16174973137),(1066,810744151738220686),(1069,131951865258012),(1073,8043622688235273388188),(1077,71946777681972486200700469567958466566),(1083,8080516178031825715357),(1087,2353021984515705045999965473857554),(1088,8892389095555858817184),(1089,1630361895557636173),(1091,869298093652418713),(1093,128655746220065),(1096,8671005648673207345294),(1098,8855473083354800578592),(1099,409860003831472142),(1100,143617366974359995321851920390),(1102,119859653066785),(1104,869296444452053127),(1106,247617327739620402358680616994),(1107,72542633546300072447565856),(1109,3579078225698459222047),(1111,98410049232918),(1114,63779258458189),(1115,12765556771658379026443),(1116,114861530536310718423990329),(1117,32342123373969347006685210),(1118,2312410116030310727779912348074015),(1119,32989308600346),(1120,1035883992542601231),(1121,3579082717203525795871),(1122,14351922699557398528015),(1123,8117553798412569755763),(1124,7890052946971171092316472484290583),(1125,13873563895874768879689),(1126,259998541189180248123171569698),(1127,117660227149882),(1128,1085496714558021798),(1131,1612415116274950179),(1133,12618009843414642122777),(1137,56219293610941029929926678),(1144,1085473624343945270),(1152,1585320400987488288),(1153,53332421566544),(1159,16617317566374689056132723329823137815),(1163,1080949678985707550),(1164,2028456387322359838346022978994186),(1166,13208377720163478724615),(1167,16926990841650492131721238),(1168,131954281152545),(1169,8670811987840976789619),(1170,1396172513025007638),(1171,869298643206905910),(1172,842271545871089778),(1177,869298644482064438),(1181,15436898419),(1182,7261682063566961941832633420562511),(1185,1085473625149415478),(1186,8080525187430506422427),(1189,6899902034917157068915),(1192,981886975428763675),(1196,56826413437437135541125235),(1198,102266863099993),(1202,119856968728666),(1206,91276150149420264703877134),(1208,6491118808599484406086204083363854),(1209,131949248012400),(1210,810742502202245153),(1213,19647221500737044600840206),(1215,981870488392040508),(1216,111834493805477343605424178),(1217,12322934001327489499206),(1218,131957099700254),(1219,196819561537571),(1220,116004315774998),(1222,126451421356128),(1223,96722699510190225297850400),(1224,702614873552715806),(1225,35738154827808),(1226,85767275937822),(1227,131957099700320),(1228,19647110820264355939139598),(1229,3449209),(1230,11437499269896189689875),(1232,18611260986955361890521125569740161055),(1233,70729060313450380912541810),(1234,2312442300355490579888528234397719),(1235,1693417239149863000),(1236,8486484160886587252763),(1237,60149737269758787654810196241998233606),(1239,7852679246),(1240,106115557187614),(1241,7785349176),(1243,63779258556504),(1244,53332220182560),(1245,3481959),(1246,517972787932479526),(1248,1585320401323089952),(1249,14315123796898698510368),(1250,72544035543886770158821409),(1251,3547423),(1252,1058448728514674830),(1253,11142297321521979711530),(1254,11806425149669892284448),(1255,132502896558215),(1256,842273747041992818),(1257,896341132625904371042299502688),(1258,51132726779934),(1259,1414163272303001611),(1260,106115489931417),(1261,11142315338119512449038),(1262,4169365025010022219808),(1263,70730241085215083955568755),(1264,1080983763846643793),(1265,1396151622304153638),(1266,1085496717980688557),(1267,208914457518133),(1268,284745856294081232413839851546),(1269,10551974489564368805902),(1270,34759015660898587941011482),(1271,29318849468127507424559135),(1272,8633913992795529773222),(1273,1053962721878532243),(1274,6752269527285920596103),(1275,3514721),(1277,3481935),(1278,83568118669367),(1279,136128068501605072126751667825461470355474),(1280,3984911086825068953632),(1281,707150362641645626),(1283,2028471242300489109506482273075206),(1284,594245071879327059109264850984),(1285,247603725516224686323537100806),(1286,3481903),(1287,132502963200081),(1288,4243147489458560368672),(1289,1288114707726852110),(1290,19647073926779507122053142),(1291,195611453197918226425913270294),(1292,2810143),(1293,34760565381070958293868591),(1295,16174686254),(1296,463901001410535438),(1297,131955757547609),(1298,436892599731879950),(1299,117659958714422),(1300,6936818044912748806259),(1301,3416445),(1302,105565330866233),(1303,4280081524847844720672),(1304,29319845722916825407553568),(1305,199018853261347),(1306,105565330546718),(1307,1085473625686343855),(1309,3416411),(1310,53332153073696),(1311,1085473624679514269),(1312,8043645209524696244251),(1313,1425454),(1314,2271889873847502041422045460684834),(1315,100953423491586954449510414),(1316,1612350795918393382),(1317,1053905541636317214),(1318,869290946692645017),(1320,981870487116439579),(1321,8080637785666051260531),(1324,1035930179346415643),(1325,17594266599438),(1327,119859250315291),(1328,12886179873),(1329,14631010397),(1331,131957301846188),(1332,1666451723256750181),(1333,435612939515515381987260215837213342318624),(1334,10551893420373096783894),(1335,1711431637256331309),(1336,481935193209544730),(1337,4280058992004488953888),(1338,8486484158686758821927),(1340,851282596570955932),(1341,6980042808),(1343,517973337956999210),(1344,102816753819802),(1345,409871001766641678),(1346,8670879545684550647964),(1348,132504104698016),(1349,13208332681418425950255),(1350,11142315338119445266446),(1351,837755299107913761),(1352,1053947873034969143),(1353,7651115062),(1354,203417369329714),(1355,1080993118353318063),(1357,63227824627737),(1359,131947905556510),(1360,1035924132904878113),(1361,503637012683250568798615480422418822086662),(1362,83566709366814),(1363,8634112117639532363818),(1364,1711431637323751453),(1365,129207784259693),(1366,208923115626612),(1368,129207784038539),(1369,481918149437284378),(1370,1058472918575865991),(1371,1630431714076123171),(1372,1585320400987095069),(1373,8043600154838469697559),(1374,106115221528736),(1375,990912328639144083),(1376,4125794401421121043079227024865435404541706246),(1377,702624771372441660),(1378,117269494144199086670413858),(1379,100065759461426),(1380,119852136398878),(1381,481918149437308975),(1383,1058452027854921882),(1384,62129386946608),(1385,432371404831408150),(1386,11806425149670160793647),(1387,58337459990950886927212640),(1388,2028369720335754596056372753874959),(1389,8043618185727237677083),(1391,1080992568059887658),(1392,8634112159971199967296),(1393,12470525977662262501394),(1394,321),(1395,106115020226720),(1396,69521277926230652866912298),(1397,508942495779250208),(1398,119852807954519),(1399,869297544030929050),(1400,70730646787462470421659686),(1401,7718240312),(1402,53332488683552),(1403,50583642456090),(1404,13208386732862775025702),(1405,53332421525578),(1406,53332421574688),(1409,1441187618644819997),(1412,2028466291749516060052333485178886),(1413,1657386792259428429),(1415,1558298803491651610),(1416,13577312604388730871887),(1417,7261682063565781206096727329161263),(1418,1585320400450560032),(1419,132504104689821),(1420,106115489980449),(1422,1657386792259280973),(1423,416),(1426,869297544769020057),(1427,113647882516864002633400416),(1428,2312442301262406305528384630046738),(1429,32989308665882),(1430,32438948806682),(1433,14020043472105995247645),(1434,1080969475899916345),(1435,409868250168680467),(1436,15089887047995372142626),(1437,1612350795918622790),(1439,13872987434573380386846),(1440,13577312604387119996975),(1441,986394433817034909),(1442,986403780672577675),(1445,869297544366366874),(1448,35737819283488),(1450,579425458704555253046377447483),(1451,120960977158227),(1452,7261682063566002567025611843829807),(1453,1080966171056357408),(1454,2332724719933924086383570313297926),(1455,72544035498868367010684970),(1456,684590028005040151),(1457,35738154893344),(1459,106115489857593),(1460,1441187618846335008),(1462,1080993118353596618),(1464,792729753094414482),(1465,16617195862012337906097615151594356742),(1466,517946396499173398),(1471,1085473625619144864),(1472,131948911910927),(1473,1657386792460812368),(1475,12765664862997775114269),(1478,481917599077490714),(1479,282280555275775397087943393298),(1480,113652309221987349571502152),(1481,55497419007054343473973257905663180870),(1482,132506722107585),(1483,4243233054552609906714),(1484,10551893411576601034759),(1485,13651113095329265180691),(1486,8486367065094702358570),(1487,4243260101441960509528),(1488,277331515939561726010775109666),(1490,132504104665241),(1491,132504104665245),(1492,827043686533867342118183862342),(1494,1441187618846343200),(1495,1441187618846277664),(1497,63779392733266),(1498,7969817691493806317718),(1501,13577312603838975057999),(1502,56826413126651923451830359),(1503,1085496168560328873),(1504,277328793864097632646026559522),(1505,119853277749326),(1507,208914927550524),(1508,123616834470152191827386402),(1509,1612345298024587305),(1511,10551929453568162258958),(1512,517963990832963606),(1515,105565598990369),(1516,128107669012692),(1517,100949475365906288218857486),(1521,12322934001327489499150),(1522,85772107980828),(1524,2312442312143882537840047045541915),(1526,12618036865563303231567),(1527,111230030895605706849525808),(1529,1058448728716075162),(1530,106114617491598),(1531,1711427238203187229),(1534,100059182391311),(1537,175926222954528),(1539,117269494144196338226946082),(1541,122105197422654854925770786),(1542,102816485294234),(1543,819754099772031030),(1546,1049465718582927530),(1547,127005405601927),(1548,132502896590990),(1549,1058449279075868826),(1551,120960977551507),(1552,1080969470195408960),(1553,8855274878243026100282),(1555,8670987648018593210506),(1557,12953395353),(1558,869298094323531929),(1559,106115020071065),(1561,869295895300276381),(1565,1080963972637270070),(1566,1040428282691272873),(1568,3800385095994014294027),(1569,869296444452053046),(1572,1085497268004839597),(1575,7870515857364460345852436593000480),(1582,129204025663563),(1583,11031603344631304355874),(1584,63779392602162),(1585,26391433527334),(1586,11437499272096421175334),(1587,29922832695026112912244742),(1588,1085473625619234989),(1589,8855495625550381531290),(1590,206715904393272),(1593,1630361895557537869),(1594,1035927976296177703),(1596,1414162722278776874),(1598,13651113095330943262770),(1599,129207784546474),(1600,12322888959833724805134),(1602,2312442312143882537840047045541906),(1603,12617969311018801094687),(1604,1585320401255989280),(1606,1612345298024603689),(1607,1585320401054203933),(1608,8634112156672665083962),(1609,26296202859679909463449614),(1610,12987016787981905813536),(1611,8634112154473641828406),(1612,105557411618831),(1617,91277847448039477437923375),(1619,98967590600734),(1622,864790096045736000),(1623,1085496168627437740),(1624,1022419930287661190),(1625,986399381686542483),(1626,1932092624492707862),(1627,203423812050994),(1628,102816753819818),(1631,842259452384034894),(1632,14905446625006609326090),(1636,119857237205085),(1640,53199082463666751589662856),(1643,106115221545120),(1645,102816149790859),(1648,106114617417789),(1649,343),(1650,96768768680071),(1652,96217066496030),(1653,96768768532615),(1654,1085496717980590253),(1656,1058466873409249419),(1658,13208386729564038815782),(1659,1035945574924869696),(1660,1053944579802652841),(1661,1657386792527913008),(1663,842269349062525062),(1665,114905474924573),(1666,12765628834750780792858),(1668,990912328639144093),(1670,119853277749278),(1671,11326751249810657181730),(1672,62129588420650),(1673,63779258589276),(1674,10201276503),(1675,14362542169),(1676,83569393999902),(1678,508963389251977295),(1680,66800826230520022209495176),(1682,869298643206905886),(1683,1085473625149415454),(1684,15503081502),(1685,128104850071694),(1688,1585320401323024457),(1689,12987016787981637378080),(1694,108202698242195238399959087),(1695,96768767614991),(1698,8855473083357954695207),(1701,1080993118353195178),(1706,100949106358957323512569887),(1708,103371201321300480420937750),(1713,1085495065357590671),(1714,1058449279075877039),(1718,132504104698040),(1722,124806650757288),(1726,1693417239149862968),(1729,990912328102273181),(1732,864786790261981206),(1733,1058466323049701515),(1734,508942496047685664),(1741,129204361732238),(1745,517946946456313882),(1746,132502896558222),(1747,7718273084),(1748,1040437628540108969),(1749,8080516174183870578843),(1752,8375664084311025746090),(1753,62129319903288),(1758,98967590600782),(1759,1035927975088218151),(1762,119853948862539),(1764,963870386016215063),(1765,8633913996085943459883),(1766,98967590600800),(1768,69518842685763405895426071),(1770,1035926881885814886),(1772,11437373169657520111647),(1773,869298093987987513),(1775,6442835983),(1779,6288294709540321106910483858055195),(1782,428),(1783,511803955987784764149112580470565264228386),(1788,106115489980576),(1791,413),(1794,508960090113040416),(1796,409860003831472150),(1801,747805852612901954708832616486),(1808,53332488675408),(1811,15089887043596923011106),(1816,7084207325725359611937),(1819,869295894964731965),(1823,35738087718944),(1829,436884902009831455),(1831,11585037196439035723823),(1838,106114684551225),(1841,106115489980573),(1845,1396146124410445865),(1846,7870342479266379926690479942762530),(1847,106114684526649),(1855,126449676247070),(1856,108202661326189092844003375),(1861,10552181672741024563231),(1862,12322785372643577421855),(1864,12986944727088460570656),(1866,10551803340134145040398),(1868,100617059377294),(1872,203417369329699),(1873,1080949679992610877),(1877,517964540790104090),(1879,25233760344),(1880,8043744286519219970071),(1894,1711427236055687221),(1899,13872419971122982297655),(1904,131957099700302),(1907,105565330718777),(1913,1085496168627544240),(1914,1053962166686457949),(1917,1085468127255675049),(1922,108203104088588605979025455),(1925,106115422855328),(1926,102258474082319),(1927,986394433816969373),(1930,8670956114573656211590),(1931,1540278906819698713),(1938,391843406298734618),(1939,85768417288270),(1940,8855139770255010308175),(1942,106115221553309),(1943,1058470170803527819),(1944,106115422871709),(1952,1085473625552126121),(1962,1085496168560468137),(1963,1000289707586574404256400736290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a658784951205 0x27b2065c0cb0921 0x18cc29b444f8746 0x2362243c0f708d7) (w 0x122e48288ef16d2 0x1cc225cc1c115e5 0x2d8a25ec2e90e82 0x23bc1d186991dce)) (q (w 0x32c40d80cb120a 0x23fc25786508197 0x243a262c8ef11ea 0x118a04bc0970a62) (w 0x118e09f8ded0f46 0x4fc231844f11b1 0x13560658699098a 0x2d4403c82af04f1))) (q (q (w 0x247c1cf80f3112e 0x256c4b182e113da 0x24bc46f8a2d113e 0x32c262813f09aa) (w 0x1a5c29b42798d32 0x253446e81d7098b 0x32c34c827912ae 0xc407b812283af)) (q (w 0x3945eb82670d32 0x48e0eb80530342 0x10c400d851f0185 0x1fd417e8bd10326) (w 0x152c23886bf138e 0x3aac2638ded0f46 0x235404b890a8187 0x22344828e090d32)))) (q (q (q (w 0x25e4768909121a 0x12bc2cc855f07c5 0x6a20ebc05301ca 0x4bc07a80030dfe) (w 0x3440eb84c7116e 0x3943d186bf138e 0x37b43c0879b00a6 0x3dc5cc82b2825f)) (q (w 0x3c5c09786990062 0x271c3cd87a301a2 0x241435f8ded0242 0x2904486888d0b92) (w 0x14c07284c711da 0x25c530815b1212 0x25e0658123122a 0x1242065c20d0e61))) (q (q (w 0x16f43244097812e 0x15c42d141218b76 0x20fc4244123894e 0x48c1ac86d1025f) (w 0x1da421e8e3e8353 0x20c03e89311126 0x369c19a86b883af 0xa8c1d1867f1806)) (q (w 0x75c1d98971054e 0x1ffc35f87250eb6 0x16ac22b41d79bfe 0x17cc38287ca84f3) (w 0xd66106871a866b 0x28ac204423f847e 0x10f63aa84ed0872 0x120a0ebc1d70a99))))) (q (q (q (q (w 0x2d8c3f78531075a 0x7044448dff0972 0x85c19a44838cfe 0x284453980730a62) (w 0x120c5a843358cfe 0x1724241c8d311ea 0x127226ac6990c7a 0x1c1403f84ab0826)) (q (w 0x19b42d587b9041a 0x15542ab84bf089a 0x1ba2209c5ff0aba 0x168c27782630956) (w 0x104c51886bb1402 0x28ac4fb83830246 0x4dc3a2877b0fca 0x1d543ac812d0276))) (q (q (w 0x17fc5d789e90ea6 0x9e224ec3a305c2 0xc7c29187b90f1e 0x2c542b684490e0a) (w 0x266c4fb8bc70246 0x1d5c3ac87e51456 0x19fc47087530eaa 0x2f04134842884f3)) (q (w 0x300c5d78bad0426 0x22141d1867f04f2 0x17fc29f85c911c2 0x16ec177870a84f3) (w 0x4dc0db80f30a62 0x28440398a730276 0x19fc22789ef04ba 0x9e417083510746)))) (q (q (q (w 0x1a6426a85ff03ae 0x281a0ebc0970c7a 0x3cc54a85310ae2 0x1f945088a730276) (w 0xb841d1844f04ba 0x236477389af0ea6 0x75c49888930916 0x10f20ebc69909aa)) (q (w 0x28440398a730266 0xe8c33f844f16d2 0x75c4ad88df145a 0x25c29f869909aa) (w 0x1c2c6018bc883af 0x1b5c29889dd0ea6 0x23d42578e051bfe 0x23dc44488ef11fe))) (q (q (w 0x1a045cd425d83ae 0x156c23b86fd0166 0x1f9c36486d10ed2 0x12cc03e8077073e) (w 0x2c7c1ad835f0962 0x2bac27c80551b1a 0x12741d1833484f3 0x22c44b788e9166a)) (q (w 0x238444286a4863f 0x1ffc5d683510d46 0x14c429587530fb6 0x1a6418f8e051bfe) (w 0x9740eb80970b92 0x1a641ba88d8863f 0x24e4498889304f2 0x9740eb85ff063e)))))) (q (q (q (q (q (w 0xe74157840a84f3 0x1384139831f873e 0x237c51682e10dca 0x1afc3a9873f0d32) (w 0x227c4ad892f1bfe 0x75c12e827912c6 0x12c14941d78b92 0x1da4562425d83e2)) (q (w 0x1c9475783b31342 0x3d415382a30fde 0x15344bd8dff0d7e 0x9ce2918083028e) (w 0x18c20ebc1d70921 0x1fc3d486c10246 0x296c0a38dff0dfa 0x148c7028272828f))) (q (q (w 0x9e6041805484e7 0x5f219ac5230f49 0x3dc10a437581ee 0x235434b85370a46) (w 0x75e0eb890b0d32 0xbf4288851f1231 0x4ec09b8555097e 0x1e6c37d87f5025a)) (q (w 0x12a452342159bda 0x1bec3fa8215025a 0x2dd2205cded0f02 0x1a640188a2d01ee) (w 0x6840298bd701ca 0xa0221ec1d70853 0x10f424842818066 0x3842618510887b)))) (q (q (q (w 0xda43ff879b0f0e 0x32b46ff8ded1c42 0x148c403890d03f6 0x1ffc3c341fb8cfe) (w 0x113e33f8dff1c42 0xc407b82e10146 0xfc425d809b03f6 0x193c403842d0076)) (q (w 0x67448681950aba 0x14c072890b0a46 0x15c422740a3920a 0xaca0fdc3f907f6) (w 0x7ec20c84cb042a 0x3dc29187d918c2 0x1a64018867f05c2 0x14c07285c90c7a))) (q (q (w 0x2414485890d111a 0x10f44768a610146 0x7ee04b85ff03ae 0x307c2a882811c61) (w 0x127c070844d118e 0x22340ca8c990816 0x1e04485819d121a 0x14c07289051bda)) (q (w 0x106426582b2842b 0xc407b87d9190e 0x37b43cd82150d32 0x33c40fd89151842) (w 0x17fc2e489050146 0x2984476888d012e 0x14c072890b0a46 0x28e24881d7087a))))) (q (q (q (q (w 0x23bc47a80a511fd 0x75e46784b8814b 0x2384442835f1781 0x2da45d68c0314de) (w 0xff422b41fb8cfe 0x9ac3c785bf0b72 0x7409d81370006 0x2a342a683b3144a)) (q (w 0x2c540fd80830b2a 0x37fc3ff87a90ea6 0x1afc392880d0fd2 0x120c2448e3f0a0a) (w 0x14fc2e4848b131e 0x37fc3a9863d012e 0x7ea04bc0a30d32 0x37fc3ff875304e6))) (q (q (w 0x263c0eb84891c7e 0x1d4c04b85370916 0x172431e86991bfe 0x377c02a40978146) (w 0x138415788a483af 0x234c0528b1516a2 0x222447788f511fe 0x37fc3d4875311ee)) (q (w 0x1da42a6808e814b 0x3cc10586c90e1a 0xa4632839f073a 0x2cd41b18b5109c2) (w 0x24e4458896f11d2 0x20343698dff0ea6 0x16ec2de8b1083f7 0x381429184c48417)))) (q (q (q (w 0xc7a10ac5c903f6 0x229c72583dd05c2 0x24c44498ee711b2 0x1b4c6ff8753042a) (w 0x8562e481fb101a 0xb84135c31f09c1 0x237c51686e516a2 0x7ec10a889f12b6)) (q (w 0x20343a986d3014a 0x172404b86991bfe 0x15b413486e8812f 0x25e2148096814b) (w 0x2c5423b852b1091 0x84404741fb8246 0x1c5471386a918ca 0x19fc537857f03f6))) (q (q (w 0x1b4c34c88d505c2 0x1ea43f787ff101a 0x23b448989051bfe 0x1724051888d121a) (w 0xaca047c0971216 0x1f6426584190afe 0x1e6c17080f7190e 0xc5402980e51bda)) (q (w 0x23c02980e50a46 0x23b4489890b120a 0x172404b888d121a 0x75a047c4910146) (w 0x64204bc95b113e 0x35c37e40a381e6 0x6d408988b081af 0x296c05e86fc83af))))))) (q (q (q (q (q (q (w 0x3cc07682ee817b 0x8460fd80bd817a 0x35a10ac3810665 0x14dc139c52301ee) (w 0xc7e26c85368503 0x2a9a1cec7911299 0xb4429b439f95d2 0x23a41b18a6a85a3)) (q (w 0x25bc168869b112a 0x37fc3a989391162 0xb46047880d0da6 0x2d441a886e504d5) (w 0x259c45488e505c2 0x1b4c6ff875312f2 0x7043b2426b901a 0x19fc0fd869b11a6))) (q (q (w 0x222447d88ef058e 0x37fc3f787a911ee 0x1a6c29b42c7811e 0xfc632686b886c7) (w 0x38fc35d80a50d71 0x2c5433f81230746 0x1ffc3d4863d0bfe 0x15c432640a59bfe)) (q (w 0x300c35d86b906be 0x26bc1d18bad1c7e 0x18f42ff80a51126 0xb1c6ff87ff0ea6) (w 0x1ae41af828c814b 0x2eb471f8c030d76 0x23d444f867f0746 0x37fc3a987ff014a)))) (q (q (q (w 0x1e1a052c63d0bfe 0x194457e852b0a62 0xa366ff87ff0ac6 0x14ac29886a50d51) (w 0x26dc3ed87ef0ffe 0x23ec2f2867f1bfe 0xb1e47b888911fe 0x1a6c3218a3d0a6d)) (q (w 0x37fc71f87ff0d72 0xb1c33f83a305a2 0x1a92168c0a5011e 0x26dc47088850a62) (w 0x1ffc2b68b3506a2 0x230c5b1826b0fb6 0xb4433f83a31bfe 0x9ae052808f058e))) (q (q (w 0x13b41ad86f106c5 0x2d8c46f87ef055e 0x1cc6ff8e3f1b4e 0x26dc2f283a3079e) (w 0x227c4af89630cfe 0x23c052826b11ea 0x1b5c31284b4814b 0x1dac38281fb0222)) (q (w 0x9ae39787310e66 0x14ac3668c730dad 0x12e435483af114a 0xc941a884e11796) (w 0x19a405c826b05ce 0x1fa43e88c031196 0x1d6c4fb87ef0f7e 0x37fc4068b1f0c7a))))) (q (q (q (q (w 0x1afc33f8ded1766 0x23f447d8c91058e 0x182a135c8f71112 0xfc2119c2330c4e) (w 0x1ffc2b8835b06be 0x37fc71f88c316c6 0x27c2163c8ad0746 0x282a168c1ff1892)) (q (w 0x2b2c09d81370372 0xb1c1688a431566 0x1ae430f85bd04d2 0x1ffc150835b06be) (w 0x4c6ff8e3f16c6 0xb461d1863d02ca 0x238444288cb00c9 0xd7c5378c9711ca))) (q (q (w 0x15c42b6835106b6 0xb1c3f787ff0f7e 0x37fc40688c316c6 0x19fc168867f0746) (w 0x23c052826b0c7a 0x25f44568640858f 0x28242d488ca85a3 0x9a416881a712f2)) (q (w 0x230c35c85710ada 0x2eb4109867f1806 0x1ffc3df83a31c7e 0x37fc40687530fde) (w 0x294047826b058e 0x220c274806484d7 0x300c4658a6f0426 0x1efc3e88b631b4e)))) (q (q (q (w 0x2ecc3a987ef0ffe 0x203458f83a31c7e 0x256c4af867f1bfe 0xbe44b088f5113e) (w 0x19604780a504d6 0x15741be8cb70aa9 0x4b433f81110d72 0x4c0b288d4814b)) (q (w 0x2f60fd82ef017a 0x223409d8137120a 0x37fc3d488ed121a 0x2352135c08f00ca) (w 0x14dc3858e270d36 0x1aa435385230a62 0x15c42b683a70d9a 0x223408886b913ce))) (q (q (w 0x1fbc33f88ed121a 0xbba163cdff0ffe 0x2cb40fd807905ca 0x187c30b822d120a) (w 0x1bf40c78017058e 0x2434446893b04d6 0x37fc3d4891111da 0x23c0328ded0df6)) (q (w 0x1b32135c0651216 0x25742d086a70ada 0x244444682c70c4a 0x19fc53787ef0f52) (w 0x23b416e8dff0ffe 0xd044898b551216 0x194476867f04d6 0x139464a4065811e)))))) (q (q (q (q (q (w 0x78c4f1426b895e 0x237c07b8028858f 0x62c0f64029945a 0x16d41da42d18dbe) (w 0x1344177879285bb 0xf3e032869485cb 0x290a1f8c0f70055 0x19431940898112)) (q (w 0x4f40f5826c87f3 0x7042da8dd90fc2 0x23c47d88f311a6 0x3bc2fc41c180ca) (w 0x238437e8b2b117e 0x2eb45b4835f15b6 0xf3c0e083a31c7e 0x1d4c37d86d31806))) (q (q (w 0x14dc6ff8ded101a 0xb920e0c06507f2 0x341459b854b0ace 0x5c3d1807908a6) (w 0x1bf46f686fb031e 0x2494594832e85cb 0x9b416386c8865f 0x4e419780f30ec6)) (q (w 0xec462742c7827a 0x155c2ad81430aba 0x113402680af01ea 0x1d4c29f82d103da) (w 0xb460968dff0ffe 0x1d042ad8c0b1385 0x37fc3a98c0300ee 0x11bc026809487fb)))) (q (q (q (w 0x3d404acc810946 0x16fc2de86b88817 0x296c05a87aa8853 0x233c06b442d8e72) (w 0xfe429b80f711ea 0xfe61e788d30382 0x12fc385842f0a1d 0x15740c58555061e)) (q (w 0x289c4e08a3d0c02 0x4ec5b488850052 0x1bec3d48753025a 0x1ffc2148ded0f36) (w 0xe8c31985371bfe 0x1940e083cf07f2 0xd6c05885f88053 0xc9c59588bf0dfa))) (q (q (w 0x84c3ff84290052 0xe8c71f8dff16c6 0x2f2014c06507f2 0x2434446813b026e) (w 0x2f66ff87a911da 0x1e434a821111a9 0x1ea437d80bd031e 0x24344468dff1bda)) (q (w 0x194014808f11da 0xa601489051216 0x34433080f50ebd 0x1e0437d8811082e) (w 0x1966f687a30f36 0x2f62a48c5d0d79 0x1e442685271611 0x152c36f818900fe))))) (q (q (q (q (w 0x27fa0e0c05301ca 0x15045f682fd0a4e 0x3442b485670382 0x37b43d186fb0f36) (w 0x84602980e5082e 0x8b410880bd0739 0x227c44e83a3117e 0x1e8c6ff87ff12b6)) (q (w 0x2f60d0892f1bda 0x3414229843b0381 0xc3e02980e5082e 0x64c58480191491) (w 0xc9e28485270a0e 0x36cc35783d519f5 0x2f4225435b934e 0x68413388f5011e))) (q (q (w 0x149c25640bd8052 0x32021cec05301ca 0x11540c480f502f6 0x1e0446b830f109a) (w 0x20343df8ded0f46 0x5ee02980e50992 0x39458e8455064e 0x1bec6ff87db00a6)) (q (w 0x20343df85e5130e 0x37b43d1854915ee 0x15e4276835a864f 0x1f6c1ce8b1d0176) (w 0x2ee2f28dff0fde 0x149c28f846f0f09 0x2ec4268c810dbe 0x37b43c0805301ca)))) (q (q (q (w 0x6640c281871036 0x256c44f844b0a7e 0x149c0d9435b8342 0x21345cc851500f2) (w 0x222a0d9c4170326 0x1b7c22686050c32 0x11ec30f81b30312 0x24ec33f8da70d72)) (q (w 0x37fc3ff805301ca 0x112c6f6879b0df6 0xbbc03341b3845a 0x2e6428a80790172) (w 0x19e3cd86fb0326 0x117425b86070829 0x13c17787790f16 0x3bc64086df08de))) (q (q (w 0x6cc033818901ea 0x14c07284170176 0x1efc6f687810332 0x256c44f844b101a) (w 0xe8c45f8b2b0342 0x68447a835b1036 0x23c01480bd0a7e 0x1df43cb826e8177)) (q (w 0x4dc36080950f26 0x39420b8185030e 0x5ec0e0409580a6 0x148c032856117da) (w 0x37fc3d4805301ca 0x2f66f687a30f36 0x2ed427f8bd90455 0x27d4169836f03f2)))))))) (q (q (q (q (q (q (q (w 0xcc04d8369195a 0x32040b284a51842 0x1e0407081890062 0x6546f6884d0fb2) (w 0x242c291819d1222 0x14c67b890501ca 0x2ec0478a610137 0xecc40540298052)) (q (w 0x25bc0b9408f8e4a 0x278414a89391162 0x5ce15783dc8177 0x2ea20bdcc2311dd) (w 0x11fc21884391706 0xd340b941858ec2 0x28e03f80a282e7 0x106c59b83f30ab5))) (q (q (w 0x1b5c22986fb0b2e 0x23f46f689b90452 0x222447d88ef02f6 0x3a6442a418991ee) (w 0x2db42ab41939b36 0x70631882528367 0x37b43c080d314b5 0x7b41918e0481a7)) (q (w 0x23ec47f817b082e 0x1e046ff87a911ee 0x20343df88d71bda 0x8a6226809c83f3) (w 0x22b2137c42d0df9 0xabe0db81bb1a22 0x30ec0a381230209 0x23844698885090a)))) (q (q (q (w 0x1e046ff87a911b2 0x51e29b81059bda 0xb4e2d28c8913c1 0x1312191c0611485) (w 0x118c46f435b81ee 0x10c46988d911ba 0x29b409b82b286df 0x1bec051835b0dfa)) (q (w 0x172447a889f1bda 0x20f41d588188567 0x7745fa439d9162 0x1b4c03a8a430666) (w 0xb844068a5b0b2a 0xfe617781fa879f 0x774199841585c6 0x1fc52182c3053a))) (q (q (w 0x1ea4369807500f2 0x37fc4068a5b0b2a 0xd6c1e7888911ee 0x8d421242b38566) (w 0x15fc38986690b56 0xb844498931135e 0x1c3c0f7880d0fd2 0x4dc1aa80190b3e)) (q (w 0x1bf439c8333008a 0x2034369835b14b6 0xacc477889305c2 0x3c9c57a40198b92) (w 0x6600c849083df 0x205206bc52301ad 0x10641788190082 0x289c4e0863d0891))))) (q (q (q (q (w 0x172434b8537076a 0x37fc3d48b150fde 0x6402188d911be 0xace4938e628033) (w 0x237a00cc0190921 0x14dc37e8adb01ae 0x34541d5885086b7 0x10960ca8cd6879f)) (q (w 0x6542bb8c2f0789 0x276c2d58aa2878b 0x1c9440687e9051e 0x73c1f2442d8d7e) (w 0x19a20e7c2a1050a 0x276c21685ab061a 0x77c36087bb039e 0xd1439080eb03ca))) (q (q (w 0x1b4c3f487250db2 0x1afc39c8187026e 0x172417088e3101a 0x10c01880f7032a) (w 0x10b600c805301ca 0x10646438471140d 0x1e6c3ec8807081e 0x233c217c04d1bda)) (q (w 0x238c6f6878117c6 0x23bc47f8f0d11ea 0x3dc21688f71112 0x14c07280430062) (w 0xb0c0e8442d8032 0x1b641a280eb03ba 0x203435f87390da6 0xc407b819505c2)))) (q (q (q (w 0x10ee02980e50086 0x23d4467867f0301 0x23dc44488ef11fe 0x6401880530876) (w 0x6062168a430086 0x8bc10687bb02e9 0x275c1c181370d82 0x1fa41708da31c9e)) (q (w 0x6d435f86d9101a 0x61c4b6417583ca 0x5660e7817502b2 0xd1407584251486) (w 0x1ce436987250db2 0x3dc0ca880d0d7e 0xc4170805301ca 0x5d62e480190086))) (q (q (w 0x1e6c4678b57190d 0x4b416a85f50c9e 0x1bec07b88ef0fea 0xc402980e51bda) (w 0xd941e28a430086 0x6040ba88f5151e 0x2f4447941818032 0x10c01880f70302)) (q (w 0x14c0ba88cf01ca 0x6540ac40198032 0xd1435f86d90e4a 0x3ac17080f70e72) (w 0x14c072880d0da6 0x25820acc0430062 0x7740e8406980d2 0x1b4c39c8333068a)))))) (q (q (q (q (q (w 0x5d635f86d9101a 0x12420c0c3451c6d 0x372c68840198032 0x73e64b88e711d2) (w 0x6d40f389670afd 0x6d61708b971bce 0x20343698237039e 0x3aa0e7c6bf0e4a)) (q (w 0x394018815903ce 0x73a075c04300a6 0x56601f80190086 0x237c0ac8633028d) (w 0xb620a3c0431486 0x10a43b341cf92ce 0xaa4152833306fa 0xabc0e78ca303ce))) (q (q (w 0x35c4b141d18276 0x37fc3ff803f03a2 0x1afc392880d0da6 0x2f3c03e85b501ee) (w 0x7465218ded0df6 0xdf615482a50ecd 0x18cc29b81d1028d 0x74600c8a4302b2)) (q (w 0x1c840e7c1cf12f1 0xcc2214c2370e46 0x328c0f382a11bb6 0x6e41cd81cf085b) (w 0x10a40c38b8d1566 0x1afc392880d0da6 0x3dc0218031032a 0x14dc0e881cf8062)))) (q (q (q (w 0xfc00c80430c66 0xb620e8ca4302b2 0x4fc14a889b129e 0x10a62da846a85b3) (w 0x51c6f686fb05b2 0x7445218159007e 0x14c0e780e4828f 0x640218a43028e)) (q (w 0x17945dd4147807e 0x51c030803f11b2 0x1f6c02188e911ca 0x2920acc0191bfe) (w 0x1fa46ff87ff0c42 0x13ac26741cf901a 0x26020e8c66d0cd2 0x20343f482e1039e))) (q (q (w 0x18cc14041cf8032 0x18401f81cf0503 0x18320e7c159028e 0x1b5c64a837f0bb6) (w 0x1ea43bc870b0f6a 0x2c7c3e88dff0ffe 0x292216cc621129e 0x3cc0f58a5b0036)) (q (w 0x179c16c86c10037 0x26a414a889b0c42 0xfc09f813b039e 0x37fc3ed814700c2) (w 0x640ac880d0f7e 0x19fc2f88086839f 0x25e44b383a50d92 0xc3c781d10b52))))) (q (q (q (q (w 0x9840db823b0ab6 0x18cc6d182e100c6 0x1fa46ff87ef0a7e 0x344a043c537101a) (w 0x254c4bc85630f3e 0xc445e586c883d7 0x8ec33487630b7e 0xb8403185a904c2)) (q (w 0x20343f487bf1b46 0x3254042423b8dfa 0x76417786e10e16 0xabc11d8632810b) (w 0x2ec31941d9807e 0x7ac0ec89570ca2 0x14dc07680f3010e 0xfc0e785b50dfa))) (q (q (w 0x37b437d814700c2 0x3752043c01902b2 0x30bc13d81ad149a 0x47205dc50d10ae) (w 0x14c0728425068a 0x20dc2bb812a82b3 0x56421281950e9e 0x1840cd80bb033e)) (q (w 0x21e00c8147010e 0xb8449a84131929 0x259c09b813b025a 0x37fc3d489791152) (w 0x20343f48ded0f02 0x10c14088e48177 0x10c47280bb0032 0x644af80191352)))) (q (q (q (w 0x33841c140bb810e 0x1afc36c82e1045a 0x9146a5813310b6 0x4ae04380191276) (w 0x1fc4c184310109 0x113446c848517c6 0x22144748adb0366 0x1ea43c0812b11c2)) (q (w 0x10c49d8dff1bda 0x4b404382830032 0x14da042c1370276 0x64095c633081a) (w 0x20343df801a828f 0x56604281468037 0x2140ac86330769 0x78c63240858086))) (q (q (w 0xf943b486c9068a 0x6bc051839b074e 0x24bc63c83830586 0x227c4ad8d4b045a) (w 0x237c170813310a2 0x1bec122893b0086 0x1b6440686d31bda 0x7b449741598d7e)) (q (w 0x564319853701ee 0x10c04288df113e 0x2ec09f80870032 0x11c130823e810b) (w 0x368c03180ed036e 0x11fc07e40bb802e 0x2c2c295835d0a62 0x19fc2f286a71afa))))))) (q (q (q (q (q (q (w 0x414021888511c2 0x2cb445f80b1074e 0x24ec1228d4b045a 0x5c6ff87ef0fb6) (w 0x63c05d88e911ca 0x6437e8ded0df6 0x21c2ff8283010a 0xffc29b40fd8086)) (q (w 0x10c07e86fd0c66 0x2ec31940fd810a 0x3dc37d8537031e 0x3f446f8ded0dfa) (w 0x21c14185ff0086 0x2ec1b740fd810a 0x1bf46f686fb031e 0x21404385ff0506))) (q (q (w 0x121c37e410581fa 0x73e042810502b3 0x73c46e88ab1525 0x3f608280fd0086) (w 0x1bf407e848711bd 0x2160428043020a 0x3f62ca8dbf0665 0x8bc109834b18cd)) (q (w 0x79c3918a2118ca 0x1eec3c981d10b56 0x4dc0c583b30d82 0x1c943f485ff0276) (w 0x3dc079853f0d7e 0x1b4c170808701fa 0x640428a43101a 0xc2c73641058086)))) (q (q (q (w 0x1dc117876318ca 0x18c44989311b7e 0x4142a6818f1b46 0x1bec521804301fa) (w 0x21440686d31bda 0xf92082c2e10032 0x6c451082a10c7e 0x62c55d822d068a)) (q (w 0x29d41998de718ca 0x290c021813f1352 0x1afc392880d0da6 0x73e17080191276) (w 0x31941858e6b1581 0x3cc03b822f0516 0x63c6d1806301da 0xb8408281cf0dfa))) (q (q (w 0x37b437d8a43010e 0x21440687e90da6 0xe041be89ca820b 0x3f449a89311272) (w 0x121c52d859500fa 0x1c9440686d30276 0x37b437d84290d7e 0x6ee0dd8426839f)) (q (w 0x290c0218105039d 0x3252082c019010a 0x2b6c46c8bfd09e2 0xd820e7ca43025a) (w 0x153446c41d98a62 0x1ea43c081cf03db 0x23a45218dff1bda 0x7b452141cf8086))))) (q (q (q (q (w 0x73c46f423b8086 0x2160218105010a 0x3aa082c2c302e9 0x10ec0e7ca4303a6) (w 0x148c2178be2847f 0x259c4548979126a 0x224c49883c884f7 0xc402980e517b6)) (q (w 0xa066f687810086 0xa04511884d1271 0xc407280f704f6 0x10c0298ded0f02) (w 0x15c448c4281830e 0x14440ba84e905be 0x201c03c82c30fb2 0x22a44bc89350a46))) (q (q (w 0x39407b819512ce 0x14c6f6879b0062 0x19c0ba42958086 0x392033c2c3082e) (w 0x14c01882af8792 0x3abc44989390086 0x1fbc14a85230056 0x1dc46f6879b1bfe)) (q (w 0xc402980e501ee 0x6404282810086 0x79c10a87228503 0xc413d80e4842b) (w 0x10c0298ded0f02 0x61c10a81870032 0x290c01880e501ee 0x14c140880d0da6)))) (q (q (q (w 0x175213dc043010a 0x36fc07881bb0bca 0x1b4c021810b126a 0x1bec3fa880d0f7e) (w 0x1dc403b807d1bda 0xa04521827b01ee 0x6404385ff047e 0x214018805301ca)) (q (w 0x414521410b8086 0x2472075c2e101d6 0x14c0728095082e 0x227c29f85ff125e) (w 0x227c07b8066812b 0x65404a892f1bda 0x257c29f803101ca 0x10c029880d0f7e))) (q (q (w 0x3dc0c3821480cf 0x2b4c04ac05301ca 0x1b4c11f80671486 0x42c4af8963101a) (w 0x39407b8019010e 0x10c042803100a6 0x3dc0ca80ea80cf 0x2034369803101ca)) (q (w 0x3ae021808500a6 0x77445f81810661 0x1b4c14d829d045a 0x14c1574105901a) (w 0x65416181048303 0x41603a80430062 0x6ec1178c8d0ecd 0xdf416f833118c6)))))) (q (q (q (q (q (w 0xcdc63a807d00ee 0x1b4c3df81051486 0x99c40680eb0ee2 0x42c4ad895f12c6) (w 0x6404385ff00ce 0xc402980e501ee 0x20ca033c043010a 0x7442d48a590756)) (q (w 0x39c1ce86c10f26 0x6431e80f701e6 0x4dc09f813305c2 0x3243088332810b) (w 0x203436987e9010a 0xd6a042c2e1058a 0x210c31983ab0cd6 0x2cb2043c0430266))) (q (q (w 0x63c03a8c19045a 0xb8404283890df6 0x33e41594085858a 0x202453f40c9974e) (w 0x36941b38c1881d7 0x3244218e9500ea 0x2144728ded0df6 0x21616280190086)) (q (w 0xd145d38ba517c9 0x1d46d281dd0662 0x3264068a5b0da6 0x4160ac8133090e) (w 0x30ac573872b181d 0x63c33580750362 0x10c6f686fb0c66 0x41404386fd058a)))) (q (q (q (w 0x21601f8067010a 0x203436982370369 0x21e00c86bf0e4a 0x41631980d70a6d) (w 0x37b437d8a6d14be 0x21c2148087090e 0x42e5218ded0df6 0x290c0218bfd1519)) (q (w 0x7040bb8542836b 0x1de422d85951092 0x4fc09d81370d82 0x37fc3d4888511c2) (w 0x8dc4728a7f08e6 0x7a40f680190086 0x1afc07f8725036a 0x23945218237192e))) (q (q (w 0x5de02180190216 0x7141d382e91595 0x7843938731056a 0x21045468769041a) (w 0x23941e6818b01ea 0x14dc09b813b110a 0x6435f87250c66 0x29b446c40f58086)) (q (w 0x10c6f686fb01ea 0x5dc0858a430c7a 0xc2425e818e81eb 0x2acc37e86fb0162) (w 0x5dc07a8ded171a 0x214521810b110a 0x2160338043007e 0x1b4c52d8d3f0665))))) (q (q (q (q (w 0x6c402040f5901a 0x812020ce631bf2 0x11e411683451e82 0x10c020839b0706) (w 0xb8436c82c50032 0xb1417080f501ce 0x6409586bf00ce 0x1bec05d818e8083)) (q (w 0x2e9a05dc5930712 0xb1406f810b868a 0x210c1d5881f0a6a 0x10403380430266) (w 0x2cb405883f88257 0x5c03c829b045a 0x1ea437d818f00ea 0x22144708dff1bda))) (q (q (w 0xb1402188d90dfa 0x106095804100ce 0x133c27384e915e9 0x84c0e3830d18c2) (w 0x1c8c5108c65045e 0x7442dc85ab03ce 0x1b0410687bb0f26 0xb84079818b0766)) (q (w 0x1b4c09b813b027e 0x1afc392880d0fd2 0x3f607e8a428257 0x1b4c07e80f70255) (w 0xb8452185ff101a 0x31941a28d6c81fb 0x1b4c1cd818f0516 0x20340318da30df6)))) (q (q (q (w 0x290c02180fd1bda 0x6403380850082 0x14dc00c840680c7 0x18e031814681fb) (w 0x187c00f82290c29 0x16540fd80a50d82 0x22144708adb11b2 0x24ec6ff87ff0f52)) (q (w 0x20343f48ded0f02 0x29652181ed1486 0x18cc29b83ff01f9 0x10403180a515b6) (w 0x21604280430032 0x21402080630475 0x1840438a428083 0x18e02188df007e))) (q (q (w 0xeac41680e701e9 0x21602188df058a 0x185c364861f1d99 0xdfc1178c650426) (w 0x1ffc3698a21045a 0x20346ef87630e26 0x290c19b8c751bfe 0x4cc09d8851010a)) (q (w 0x24ec4af889f12b6 0x10c46f82e10032 0x216033804100c6 0x237c14182c50175) (w 0x10403185ff0086 0x2b5a031c08500ce 0xd140d682d513b2 0xe6c1d48c6510a2))))))))) (q (q (q (q (q (q (q (q (w 0x203459584d30da6 0x2140318a4318ea 0x10c46f806705c2 0x290a031c0190082) (w 0x14da042ca5b1bbe 0xeac3198d170446 0x237c243801912be 0x121c04280878086)) (q (w 0x237c033813310a2 0x21603180410086 0x104021815911bd 0x5d2020c063010a) (w 0x39407b8195058a 0x73c021803100a6 0x104021803105c2 0x9c4102406380ce))) (q (q (w 0x10941f58ae719f2 0x65400c8043058a 0xad40ed8232810b 0x1da436087270f76) (w 0xa3c54681df03ca 0xf340c380950e42 0x8dc01880e501ee 0x1afc392880d0da6)) (q (w 0x10c0298b1f0fa2 0xe6c2168934814b 0x1c940528ab30fea 0x203435f86fb0da6) (w 0xfc0428a431bda 0x640ca80670c7a 0xc402980e501ee 0x29603180410086)))) (q (q (q (w 0xdcc68b884d104d 0x91457386931542 0x3dc0ca82c5084a 0x10c018805301ca) (w 0x1e4c5718b908177 0x103c3b486c10f8e 0x24d409b813f0832 0x25429187d90a22)) (q (w 0x1c843f7879b0da6 0x18f46ff8ded101a 0xc402980e501ee 0x67c05d8a430086) (w 0x19c03180a50032 0xe1207ec041030e 0xd1464683e50736 0xb5407883310376))) (q (q (w 0x10c49a89311b7e 0x1dc40687bf0da6 0x6543b8808300fa 0xc402980e501ee) (w 0x290c07e80f18086 0x18c05285ff0176 0x1040338019033e 0x10b41cd88be80c7)) (q (w 0x1b4c3928237012a 0x18440686bf1486 0x39407b8195007e 0x257c021803100a6) (w 0x10c34e808680c3 0x74c04a40878032 0x4cc42880871486 0x10c029803100ce))))) (q (q (q (q (w 0x64020806312be 0x65c1e78222810f 0x14c07280f70176 0x2564af80430062) (w 0x290c19b82e101e1 0x1842ff8087012a 0x39401880f700c6 0x64021804100a6)) (q (w 0x17a4158404180ce 0x1b745dd818504be 0x1f6c47e88f708b2 0x23fc6f687811bfe) (w 0x13b4441817b11de 0x23bc0c48b5b192a 0x37fc3d488f5079a 0x324447f8b1f0fa2))) (q (q (w 0x6402088fb11fa 0x7e418f40618506 0x3254135855d11e6 0x222447b88ef1c0a) (w 0x1e0437d8dff0f52 0x18e09688ff1bda 0x19e020810511e9 0x6447a806100c5)) (q (w 0x18431940878082 0x234c04385b50a6e 0x1040218ded0df6 0x3b43b6841e80c3) (w 0x692043c0f701e6 0x23f204ac2e305b6 0x79c40687bf15f2 0x6447d804311a6)))) (q (q (q (w 0x10c24388d2814b 0x18452180a501e3 0x9b207ec04111fe 0x1f403b8105860e) (w 0x1bf452d83330662 0x79c05280fd0257 0x234c47d80611486 0x64021880d0da6)) (q (w 0x602030c04111fe 0x6447d888911ee 0x29602188d311fe 0x18602088f500c2) (w 0x4ac078c04101e1 0x1b4c46988fb03ce 0x640218041101a 0x416082833081fb))) (q (q (w 0x1bf403389510191 0x234c07e8a4301e2 0x19e03080430082 0x232410b87270569) (w 0x3c343918a210462 0x22241e68b1311de 0x20343df88fd11f6 0x6403380610c7a)) (q (w 0x326021804111a6 0xbba07ecd030ff9 0x29fc304856f009e 0x1954252861f0dae) (w 0x33d421985e30cb6 0x211407e81dd15e2 0x32452182c50756 0x3cc07380ed1042)))))) (q (q (q (q (q (w 0x234c47d888911ee 0x20343df88fd11ea 0x1840218b1f0fa2 0x10400c80671922) (w 0x8b40758cf4809f 0xb1414e829b03ba 0x296c03a8f0d1486 0x23f447d8067009e)) (q (w 0x64020880d0f7e 0x3974198404f80c2 0x290c16a81e700cf 0x14c072808501ee) (w 0x1b4c030804f032a 0x234c00c88fb101a 0xcca027c0410086 0x1140f3807d020a))) (q (q (w 0x3c403186fc80c3 0x18e02088f50032 0x233c435841d0fb1 0xa7431981dd0a6e) (w 0x1d40308a43058a 0x1afc37e8a5b0da6 0x234c00c88fb101a 0x3c403180430082)) (q (w 0x97c1548d0e80c7 0x2d43918a2105d6 0x2940314085830e 0xcc2052c04111ea) (w 0x79c40686d30216 0x3dc05280bb1486 0x14c072819f151e 0x234c00c88fb00c6)))) (q (q (q (w 0x13c02088f50086 0x97c1068cc080c7 0x62c3918a210096 0x1042052c0ed01e6) (w 0x9ac276804d05de 0x2d6c64a8be3144a 0x222447b818b11de 0x13c2ff88f511f6)) (q (w 0x1bec6ff87a911fe 0x3cc00c8ded0f02 0x10c02088d301da 0x23bc03c83f88177) (w 0x222447b80bb031e 0x1bec6ff87a911ea 0x234c07680f31bda 0x2f8a05dc0410086))) (q (q (w 0x1e603c818f009a 0x290c161841501e9 0x1144778f0d0146 0x23dc05d86fd14b6) (w 0x18c47a88d31112 0x37b437d8dff0f52 0x2132022c0430082 0x39407b88ef119e)) (q (w 0x6447d804500a6 0x116020804311a6 0x222447b87f103f5 0x2b9c4184063908a) (w 0x18c03a81b11856 0x13c47a82c50756 0x1bec6ff87a9008a 0x234c07388211bda))))) (q (q (q (q (w 0x18e02088ef0086 0x18c52180a50a99 0x6447d888911de 0x17fc021804111a6) (w 0xd5c410404f809e 0xcc41a283ed0362 0x234c162829d03ba 0x1d440686d3008a)) (q (w 0x10c020804f14b6 0x18c7868a4280c7 0x13e020804f14b6 0x79c40686d300cd) (w 0xf1407b8a4305aa 0x14c0728a8f06ca 0x23ec022804f032a 0x23d402188d30032))) (q (q (w 0x1840c840198082 0x1064e3873f031a 0x24d44fe87110d59 0x28dc52140459272) (w 0x20ec08c8816809f 0x1fbc33f815f0e96 0x18600c88671bfe 0xfb440b82251a49)) (q (w 0x3841a2810f07d2 0x290c0f3833318ca 0x1cfc43382e100c2 0x265428d80190d7e) (w 0x21e443e8a9f1c0a 0x18600c887310da 0x325420b820b1725 0x18e290851d095e)))) (q (q (q (w 0x28fc61785c1194d 0x1d2c41d881700cf 0x37fc3f7867f02be 0x6443388730177) (w 0x3ae54f8ac88193 0x2a7c51e40f190e6 0x3f629182d281eb 0x1c141d084e715e9)) (q (w 0x2a5433485ab0f72 0x1fa443a8b150cfe 0x37b44fb8123101a 0x24d433f8c7c820b) (w 0x165c3ae84228217 0x18634b80608233 0x6403080f50a6d 0x1b0a030c01910e6))) (q (q (w 0x324030412b858a 0x18cc031853680c3 0x1e044fb87db0ca2 0x2a7c6f68dff1c0a) (w 0x21e4436887310fa 0x6403085ff1a52 0x2e941a280de8193 0x21cc021836b05aa)) (q (w 0x32431985370a46 0x21cc4368d2910f2 0x312064c0610032 0x21ca062c79d0e7e) (w 0x148c11040df8032 0x124431985371cfe 0x6443688750a7e 0x5044e08b8e8267))))))) (q (q (q (q (q (q (w 0x201421f843509ce 0x21c4686865115fa 0x1e8c4fb81230266 0x21d4433886d1bda) (w 0x18406480df0032 0x1ee40ed80fe80c3 0x8843828493082e 0x2c5451e85231382)) (q (w 0x2192064cded13ee 0x18600c804300c2 0x265206fc57517ed 0x21cc54f8061035e) (w 0x283c06f41338032 0xb540d7883b132a 0x2a6a09bcdff0ffe 0x219a09dc8171a32))) (q (q (w 0x640308133026e 0x89a030c01910e6 0x292403841338a52 0x4de0f98a4280e3) (w 0x290a09fc24d1485 0x804521414183fa 0x5660fa8a42828f 0x290a0afc2991485)) (q (w 0xb045214175853a 0x5ee1628a4282ef 0x290a0c2c29f1485 0xaf452141898496) (w 0x22e141808a8317 0x290a0c8c1f71485 0x30545214197857e 0x6d66248a42835b)))) (q (q (q (w 0x290a0ddc94b1485 0x30f452141c18d22 0x73e5b88a42838b 0x290a0e9cc271485) (w 0x272452141e199da 0x7d660c8a4283e7 0x290a0fbcceb1485 0x1c1c52141f99a56)) (q (w 0x8066d88a4283fb 0x290a102cdab1485 0xa0c6c440ab8156 0x88677d8a42842b) (w 0x290a111c6ed1485 0x204c52142259632 0x8a66fc8a42844f 0x290a117c2831345))) (q (q (w 0x58c5214233982e 0x8ee141825482c7 0x290a11fcc1b1485 0x3cc4521424b97e6) (w 0x9565268a42849b 0x290a046c08d1485 0x5452142679102 0x9ae3f68a42802b)) (q (w 0x290a101c2031485 0xa0c103426d9aca 0x9c61bb8a42840f 0x290a13dc2830671) (w 0x2514521425b84b6 0xa0e2288a428503 0x290a145ccdb1485 0x33a452140918122))))) (q (q (q (q (w 0xa662228a42852b 0x290a14dc2ed1485 0x59c521429d99ca 0xa7e1f08a4282cf) (w 0x290a012c0251485 0x224452142a9952e 0xac62468a42855f 0x290a016c02d1485)) (q (w 0x2ad4521411f823e 0xad64688a428567 0x290a0ffc1ff1485 0x16452142bd99fe) (w 0x70e0e18a4280b3 0x290a15fc5e11485 0x5b4521424f849e 0xb066d48a4282db))) (q (q (w 0x290a161c9cf1485 0x4ac5214245848a 0x64e0c98a428257 0x602072c05301c9) (w 0x21f4162c87510be 0x64169c87310f2 0xc6454242d980c2 0x640338a89174a)) (q (w 0x14453c42df832a 0x2a245d284a50c3e 0x113441d849b01be 0x219c0ca82df00ce) (w 0x21b473f836b0032 0x37fc6f687ff0f02 0x21cc16c88790086 0x18402980e50032)))) (q (q (q (w 0x89413e81b480a3 0x1af2033c1950256 0xbbc13483a70e16 0x31e42f585ed18ce) (w 0x328c69e8e811882 0x2cc07c8067046e 0x10c436852f0056 0x21ec43c887510be)) (q (w 0x1b643928dff0ffe 0x20343df87970d7e 0x21cc291886700a2 0xb6403080e50032) (w 0x24e4449818080a3 0x1c2033c92f1262 0x19c3cb87bf082e 0x2bca038c0e5101a))) (q (q (w 0x2bcc24840df8a46 0x130c309412b8a46 0x17bc3ff834b1172 0x2bcc63087df0432) (w 0x654407805b1bfe 0x6d6072852305c2 0x19fc0da80bb10f9 0x217c4338061032a)) (q (w 0x144694887310ea 0x6402188650032 0xe8c1628b628033 0x14600c886910ce) (w 0x12942cd80ad0cad 0x178c4d984eb0b0e 0xa8476b852317da 0xf5c3f7879b01ca)))))) (q (q (q (q (q (w 0x21b46ff8ded16c6 0x28d41d1805110fa 0x219c439887910d2 0x14600c8029064a) (w 0xf5a030c2a102e9 0x19a2056c3af0546 0xd6205dc5bf0b72 0x6dc13082410162)) (q (w 0xcb41988047002e 0x79c51089cb18ca 0xba0dac2ab15aa 0x148c18d42198c66) (w 0xb24482422590e6 0xba11bc90b122a 0xaac324427d8d2e 0x49e0938978858b))) (q (q (w 0x6dc44d862f1125 0x242416589128593 0xb2e4888915120a 0x1ada16cc1b703ad) (w 0xa443442df8962 0x28d408e42e18032 0x21f4072887310f2 0xba665a8dec823b)) (q (w 0xbb611882a31395 0x2692185c67f0681 0xcb419883ad054e 0x37fc3a983d904ae) (w 0xfd2186c6bf0e7e 0x219c19280190052 0xb8617080190052 0x28d4439812b01c9)))) (q (q (q (w 0x640148051064a 0x85c631405185c2 0x4ae1aa81df14f6 0x14cc3b98433041d) (w 0x46a107c2a31816 0x189c504411b9672 0x21cc07a836285c3 0x14400c802910ca)) (q (w 0x64c12c829681eb 0xa540b381ff0536 0xcc1b48007000a 0x65402880310206) (w 0x298454f8637138a 0x1440188873033a 0x64014886901ea 0x3d402883148207))) (q (q (w 0x7fc16140f58206 0x2f1c3828c0a8207 0x219c71f8c030746 0x40c434887510be) (w 0x28ac028886502ca 0x2c546ff8753163e 0x3d44398ded13ee 0x1a5400c802910da)) (q (w 0x14400c802910ca 0x64e34c886482cf 0x96602880190052 0x40c0b2416782ce) (w 0x14443288730207 0x3d600c802901ea 0xa407a80510325 0x13445f40f58032))))) (q (q (q (q (w 0x1ec14786df07a6 0x3ec3738003046a 0x1e6c3928bed0166 0x1446f686bf109a) (w 0x594291801301ca 0x219c028886510e6 0x394436886910be 0xa443c80f502ce)) (q (w 0x59c0ce810d0032 0x4ba001c2590032 0x1e6c09240198246 0x7bc49740299bda) (w 0x3d61bc800280a3 0xc3eb8a130f11 0xc49d82a881f7 0x92c2328678821b))) (q (q (w 0x57c1028159004a 0x41c4128d750316 0x49600182a9027e 0xa8453084cd0f5d) (w 0x17940b58443029a 0x245448589110046 0xc09f810d024a 0xa8453089928047)) (q (w 0xe641cd8281029a 0xc1e6813f0722 0x49433a82a8824b 0x8e001810d0046) (w 0x325424c87f10add 0x241442385f7162a 0x21a44858ae107ee 0x2354446890d122a)))) (q (q (q (w 0x1afc4e38dff0f52 0x8f2086c80f1376 0x191c2b782690e3a 0x7642f28c950daa) (w 0x3084086884700f2 0x21a44858911120a 0x1f6c3d4890d122a 0x27ec35f89c71bfe)) (q (w 0x43607a8a61101e 0x18342ae844d1b05 0xb5c4c086210222 0x1fa440787d31686) (w 0x31b2092c003101a 0x1fbc47387a71522 0x66c048412f9bfe 0x59e035893482cb))) (q (q (w 0x12543f841938dba 0x49c0fd881d01fe 0x22c44b7893910fa 0x37fc3d4819311d2) (w 0x5940c9c6bf138e 0xfc191812510b6 0x2292092c003045a 0x2394488896702e6)) (q (w 0x76436e87e3034e 0x7be6ff87ff0ea6 0x7bc09389731765 0x53423484bf1d42) (w 0x20343f4819310b6 0x29fa0f7c003025e 0x248211ac95f132e 0x39440d844b0efe)))))))) (q (q (q (q (q (w 0x494097823503de 0x203c4dd822d0312 0x3c3c00141258006 0x2bc06d86c483df) (w 0xa5c03a818f14b6 0x77401082a104be 0x2be459d858b17de 0x37fc3ed85a90bca)) (q (w 0x203c4dd86bf138e 0x860c9816701ea 0xb820b2c1650005 0x2f2c16d8aa90a56) (w 0x25cc0918b15191e 0x24e44bc81271302 0x1ffc3d4802111d2 0x1fa440789bb1bfe))) (q (q (w 0x216c0b28021901a 0x49401f832303de 0xec408641238046 0xe6c1ca814d10b6) (w 0xc0978125034e 0x1f5c0a68ea2821b 0x31c48a892109c2 0x494091810d11d2)) (q (w 0xc0118dff0ea6 0x4361268002818f 0xe640dd817108d1 0x2582091c003181a) (w 0xbc40014125846a 0x8d6179800282cf 0xa126c3b90005 0x9240014259877e)))) (q (q (q (w 0x94612880028493 0xa09fc13f0005 0x54400142959252 0x53e0a7800282a3) (w 0xa0a6c14d0005 0x5240014297871e 0xa6e1de80028293 0xa0a2c1450005)) (q (w 0xe5400142e18722 0xbce1cb800285e3 0xa18ac3930005 0x3d412043198732) (w 0xbae07a82ea8483 0x8f2173c0f505cd 0xbdc001423d81ea 0x45608a800285ef))) (q (q (w 0xa0c4c1890005 0xbec001431b8776 0xbd617a800285f7 0xa18fc38b0005) (w 0xf040014247848e 0xd061c680028673 0xa1abc0f51405 0x2b3c001435996fe)) (q (w 0xd8655f800286b7 0xa1b1c6f50005 0x2d14001436598d6 0xda6499800286cf) (w 0x1b120ddc1bb0005 0x2564001436b81ea 0xdde577800286df 0xa0e9c1d30005))))) (q (q (q (w 0x342400141f383e6 0xdf6540800286f3 0xa1bfccb90005 0x362c00143818d42) (w 0x7f60fe80028707 0x384a1c2ccb30005 0x26c4001438981ea 0x80610080028717)) (q (w 0x50a102c2050005 0x31a4001414381ea 0xe3e7858002871b 0xa1c8cb250005) (w 0x32fc00143938882 0xe5e6588002872b 0xa0aac1550005 0x8bc0014227844e))) (w 0xe666c18002845f 0xa1cecf2f0005 0x218c00143a393a2 0x74b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,186),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,1080966727187955758),(12,123323420558933361697226777),(13,4169428061658695327751),(16,326709956828382504111896702116124411822109),(17,1080993118622015534),(18,71031291678273249297186862),(20,8486484121852985401366),(21,12618036870511105531926),(22,1058448726903808046),(23,14362787926),(24,12214255649),(27,869297543829495962),(30,116561924137097),(31,15705055338),(32,8782565639842110285384908540207126),(33,1581239),(34,113647882516842006025191479),(39,1085473625686343726),(40,85767813185568),(41,1761313),(42,279804674422274725315143262222),(43,111611974221965),(44,8892366574258851520558),(45,279805884639591634223956770849),(47,981890282352754721),(48,91268994965550),(49,4103816289599820338179000673535831432927764512),(50,284757342565251230070105980959),(51,1080920540652691489),(52,15704342561),(53,508960089508675613),(54,8892384591956230758446),(55,1396214294466838550),(56,72544035363755428776558625),(57,4280113035200017391648),(60,827030388608137522873677111307),(66,10414459298299351970298655730543267990369137319963),(67,193140409412957761349448032266),(68,9597673518),(69,78624343506991),(70,8892199941622327353390),(71,1072086299564922611997035716622),(72,102807424475166),(74,2332742053813524032056022133964806),(75,4169396541959868514335),(76,132502560792622),(77,8486367051350806896671),(78,12322780866295170981919),(79,8633778850167461257248),(81,10551893424771143294983),(82,2150190451166623591223145204506647),(85,1085473625216540718),(86,35737886384173),(93,203417369485362),(94,38217394214622835133903053766867017754),(95,131956093378672),(96,206715904393304),(97,2332729674414459505956166010355734),(98,12654930353158818750489),(99,8855473103703617986606),(100,2312459644211422063796644600954912),(101,1382623778508455942),(104,856757880895007686586643243027),(105,34155733464320174276730894),(107,8080110801279542091798),(108,517972787932028935),(109,58830448975883),(110,2332724721747608004249684594130975),(111,63228428869688),(113,1080947479962943520),(114,704545),(116,26296534923593983151300622),(117,1080983763846168606),(120,131956025327646),(122,59),(125,5801219808203412024130663837073422),(126,12987588811655370956832),(127,58830449360938),(128,1360118426701742121),(129,1085493966315200558),(130,284758249333429934534596755486),(131,106115422855214),(132,103371201177185291808202822),(133,13651626505688463294514),(134,12953296942),(136,7718404188),(137,11142342363015744405542),(138,11611234350),(139,70730204191747825176412186),(140,30510039908002542827154213493213548028575454150728),(141,2271889873848535090622518217998370),(142,8855473088860210339870),(143,72846525437937515333238830),(144,202317723639856),(145,70730240941108692509417518),(146,8855491124144944971818),(147,8855491124144945102947),(149,396347006932828201),(151,72544183289037726178762858),(153,63227757518873),(155,100616656707630),(157,684610371788922910),(159,15771983918),(160,100616522227758),(161,27202085446041802861789190),(162,10537361555),(163,127004801294382),(164,10537361547),(165,708172733762614003680923615263),(166,14698127515),(167,14698111123),(168,14698111115),(169,8043627195683057139855),(170,11806681854848652394528),(171,10994750418568285085706),(172,92919940833326),(174,1711431082534215707),(175,96768433111086),(177,8597218666330316947502),(178,53329401225245),(179,12148170899),(180,104575662474891123413434383),(181,1058448727105191982),(182,792352651932874696800484982814),(183,981870486713802783),(184,950359589014364275),(185,11806425149669825126432),(186,96768164479022),(187,132503030800430),(189,132504104607790),(190,127243685661941274161635350),(191,511803955926912772305098475268947409494050),(192,34155954883805751095345185),(193,8485898638504505892886),(194,93469629595694),(196,11476754478),(197,106114751733806),(198,1288047087694594070),(199,1288047087694594062),(200,127004935774254),(201,39881586526902159117293882988715835421),(203,11879653422),(206,12886147105),(209,96722736381093845670412320),(210,264949393471234821048244518918),(211,63229502775356),(212,479134189942218013732409561801003679088665),(213,8855301946572316475480),(214,1049465718582886446),(217,8855495625552529277082),(218,435612943369210359391100203294945976967215),(221,819739803905843246),(222,91819019944070),(223,94018043199622),(224,869293696008380462),(225,71032915280009050729824302),(226,1040428282355720238),(227,14905419600110310195234),(228,92918531571846),(229,1080993112984207494),(230,99515601338502),(231,792727003308638254),(232,916177787546131378791088799762),(233,1058470171876868142),(235,11142914320168420458531),(236,62128917127200),(237,194621209362531),(240,1085496717980573742),(245,72544035661054580324352097),(246,6714858063050825785370),(247,120409476645021),(248,10847144912192706764806),(249,129203757498414),(250,132502560817198),(251,96767157788718),(252,128104447197230),(253,15054128486197920129056),(254,869298643743866926),(255,100616521916462),(256,1022418831782789166),(257,8892371099301103083566),(258,986385086827159598),(259,1035927981061693487),(261,1657386792058101839),(262,1823976541990764550),(263,2096539215063786077666814610283636015689646462372348813346),(264,2089335805294862098986154632405018),(266,864726315981602838),(268,12214747222),(269,8486484176280622923806),(270,6288010013253564645046023434280991),(272,1085468126920122414),(273,8892317018168329592878),(274,8855301946570436771870),(275,846769099258085422),(276,106115489857582),(279,8633769856713981050927),(281,127005405274158),(282,12148170866),(283,1080969469524181024),(285,70730241085224981237751855),(286,1342097980676988938),(287,1058449279075696686),(288,1342130966025822218),(289,109411956121223640170160143),(290,1058472369222688814),(291,11611234443),(292,15772000427),(293,1058448728715903022),(294,12953559221),(295,71032730817071915744944174),(296,15771984011),(297,19109741775214669350266416369177460767),(298,869287647553724462),(299,35737886392352),(300,12685058205),(301,1085494515199189038),(302,50184320121860138040179832348880232454),(307,8892389095555858694190),(309,1062978719843835950),(310,1058449279075876910),(311,14955417406556963600005026047397691414),(312,8892384613396708196398),(313,8080110801281085603871),(314,767580859511324508864794476575),(316,279804674938864631319263182879),(317,1053962721878499375),(318,15503638614),(319,16108069005),(320,8080525187430506258478),(321,72844680538322124657705006),(325,102816149495854),(326,35062981316933299599007776),(330,98415552807026),(331,12013887643),(332,1085466478256726062),(333,12953559197),(334,96768365748270),(335,7121294495597072752686),(340,1080993118353317934),(343,8671005648673207074862),(344,71031476294351467270324270),(345,1058472918575538222),(346,1085496714423746606),(347,8539434249679097091350955622326294),(348,102816485187731),(349,8855473039376483287072),(350,842267148361449518),(351,8892384591956231323694),(352,1040437628204556334),(353,132502292324398),(354,13577312604388730609711),(355,1900379785010801865957076867493954204654783320576391110683),(356,13356424557313582227491),(357,896341132625904371047466950720),(358,113643270303875484871221326),(360,2442086785114258084054102999286408910569988123),(361,1080990358097371166),(364,1360219033223684131),(366,708174245916440561503554494490),(367,18777536188316458382039075473183801378),(368,12617924778),(370,2312459641490933091725371234312218),(371,1378131176279400466),(372,48384350765078),(373,1378164161628233746),(374,91277847448042775972798509),(375,1841990940500246534),(376,12617859226),(377,103366039781530),(378,12282388627),(379,12282388594),(380,1053968764360220768),(381,12013690994),(382,47834259308566),(383,391843406298734606),(384,819754100241612915),(385,10470228001),(389,8634112159971199680562),(390,155185375984395492996616628391890229936160),(391,471006293257875727136328867919527997071386),(394,12617924762),(395,544750443698991235197847158899),(396,11946770586),(397,12953559213),(398,123616354697174790057508896),(399,12685041835),(400,68312389427989571186147442),(401,128655813247022),(403,313078721358370652524765165476795304370202),(407,3456770691647401372614748945244259633208672274),(410,4243188036700425650208),(411,69519949675059811975553046),(412,12684992669),(413,103366643605651),(414,869298094189404320),(415,463901001410535466),(416,12684976283),(427,86322065752154),(428,132504104575136),(429,129205569691802),(430,30226429353115760382459929),(432,120960977617043),(433,93468824330354),(434,1080993118353178778),(435,120410617757835),(436,106115557031990),(437,1697298636805591089158),(438,208919893794908),(439,6936809037711749038195),(442,127243685661941274161635359),(443,106114483306650),(444,120960977617053),(445,579421831557859770564293869599),(446,12416622746),(447,12416622762),(448,100617327837352),(449,129207314825355),(450,120410080772243),(451,7674714826158548025480),(452,91284894117780385517895718),(453,12953559070),(454,132504104665261),(455,12953428128),(456,106115221397657),(457,986405979695439987),(458,86322065752142),(459,124805107114118),(460,120960977551517),(462,129207784521867),(463,70730646931577661048053802),(464,1824012830304206920),(465,100616723710066),(466,981883686357368988),(473,166029410197518),(474,131955758121014),(475,33800682136693030283989992985841264343405891518498),(481,57494912166266087438690674832132268058),(483,896303953507817708089764036648),(491,35738154893360),(495,16617317566374689351388726445239181338),(497,55497297290311987246705503494408912910),(503,108203104115611853010690095),(504,103366958043226976517808159),(505,10551947481160811274251),(510,2028401906776407045031598781227014),(512,203417369460786),(514,8855301946567752417310),(516,7707600405823358069161214672863260),(517,30510028758989411291672900727860142936095195283470),(518,8485939170902695739423),(528,391843957598109727),(543,12766200791903456444442),(545,96768432914478),(549,126456722931745),(560,16617195862012035563948715911994892294),(564,1053962723422060682),(566,132503030833198),(574,104576326629737570555781146),(575,1769969634775760968),(576,120410617782426),(583,8701693507767119348545638724198432),(584,1892466),(591,1504246261309063182),(592,55009039670789640770813983),(608,481935193746874447),(614,864776896872423488),(615,12470404365078758055954),(622,14832001084),(624,1441187618913443872),(626,30512035821975053840924863109280808301809214152731),(634,8043645193035444650044),(646,126454038577185),(658,255044967754003262176997089294),(662,104580717454739866206322714),(663,12618608874393092939858),(670,12765664862997775097882),(673,212942008510136900825406062598),(674,1558296054712647754),(675,360331405596942367),(678,355810211233259546),(679,8892384612297062351020),(705,63778184716348),(706,19647258430245742634549270),(708,35738154885152),(710,8043600124601229033504),(711,4243233072146943696927),(712,284756435760206032662715162653),(714,355810211233259542),(716,846785747067592254316488155151),(721,1585320401323032608),(725,194620672491619),(727,15705333875),(728,15705358563),(730,10551929453568162258970),(731,864791188040056862),(736,1085473624411078809),(748,123616354697173141394153506),(761,13282160193960348811304),(765,131957033582792),(766,8892384612296458338472),(769,13577312603837364183087),(777,34156176172663297475412002),(791,109412029908202684592807978),(793,1761394),(794,257522661221303457866307723295),(795,1080990366688133217),(808,53332421509152),(809,98968060395688),(815,7121240438104335441935),(816,103367400792108542871592982),(818,7343088965789655503642497999257626),(821,117659959230487),(825,15235440754),(827,14161436786),(830,14942272545964605792262),(835,1666395090622799925),(838,287),(842,1499250),(846,126458199982195),(847,508965588275265615),(858,72544035498890358384418863),(863,432),(867,255045873156951779398740230154),(868,14315123789751604543522),(869,2312442300355490579888528234397714),(871,517290344560671891711789746312284874416162),(872,15089887040847405711394),(873,3449143),(875,53332488618016),(878,517976086736068650),(879,463918595677175822),(881,12322906976431257542670),(882,508942495712141344),(885,14206428078128464511811598),(888,7626473247218318473808636507652130),(889,3383583),(891,8855491103254223781948),(893,3514655),(894,17594266632214),(896,2028399433919380983149711151349784),(897,277328794306833002863205351458),(898,1824012831176761416),(900,3187043),(901,1837523630058872904),(902,3186983),(907,3186987),(908,80273610948623),(910,3350827),(912,247723820377620494),(913,463901001343385614),(914,3547439),(918,3186995),(921,3350835),(922,3383607),(924,30790016974870),(925,129207784136843),(927,3547447),(928,14942074387581001416719),(929,486447589735653418),(932,12953460782),(934,851280397144834163),(935,131951865233441),(936,1630365194696343594),(941,3547457),(945,14351814606019314769930),(952,17044175241230),(953,3318099),(955,98967590625448),(959,108203104115611853010952271),(960,3514703),(966,3187027),(971,3449175),(973,3514711),(976,869297544567668850),(977,3514715),(978,4243188036700492759072),(982,5903665253400881897533),(984,14630494238),(987,85772107784223),(990,3383655),(991,3449191),(992,123616022516156679824949254),(994,3948067152569081397327),(1000,3416427),(1001,3481963),(1002,986399382491603098),(1003,6899902032168378056819),(1004,396364600662482975),(1008,11437373169657520209951),(1009,1711431087903563868),(1012,3449203),(1013,8486321985116822626319),(1017,1585350637892403230),(1018,10551893420373029634070),(1021,869298094256513184),(1024,569510453225519528251844984854),(1026,1053962165746810910),(1029,8782530966035846037480816169443342),(1030,420),(1031,424),(1037,12885540897),(1038,53331682918429),(1042,869297544567799922),(1052,53332488224793),(1062,463919145969901590),(1063,16174973137),(1069,131951865258012),(1083,8080516178031825715357),(1087,2353021984515705045999965473857554),(1091,869298093652418713),(1093,128655746220065),(1098,8855473083354800578592),(1100,143617366974359995321851920390),(1102,119859653066785),(1104,869296444452053127),(1106,247617327739620402358680616994),(1111,98410049232918),(1114,63779258458189),(1117,32342123373969347006685210),(1118,2312410116030310727779912348074015),(1120,1035883992542601231),(1122,14351922699557398528015),(1125,13873563895874768879689),(1126,259998541189180248123171569698),(1131,1612415116274950179),(1133,12618009843414642122777),(1144,1085473624343945270),(1152,1585320400987488288),(1153,53332421566544),(1163,1080949678985707550),(1164,2028456387322359838346022978994186),(1168,131954281152545),(1169,8670811987840976789619),(1170,1396172513025007638),(1181,15436898419),(1182,7261682063566961941832633420562511),(1185,1085473625149415478),(1202,119856968728666),(1209,131949248012400),(1210,810742502202245153),(1215,981870488392040508),(1216,111834493805477343605424178),(1218,131957099700254),(1220,116004315774998),(1222,126451421356128),(1224,702614873552715806),(1225,35738154827808),(1226,85767275937822),(1228,19647110820264355939139598),(1230,11437499269896189689875),(1237,60149737269758787654810196241998233606),(1239,7852679246),(1241,7785349176),(1243,63779258556504),(1245,3481959),(1246,517972787932479526),(1248,1585320401323089952),(1251,3547423),(1253,11142297321521979711530),(1254,11806425149669892284448),(1257,896341132625904371042299502688),(1258,51132726779934),(1260,106115489931417),(1263,70730241085215083955568755),(1265,1396151622304153638),(1266,1085496717980688557),(1269,10551974489564368805902),(1273,1053962721878532243),(1275,3514721),(1277,3481935),(1278,83568118669367),(1283,2028471242300489109506482273075206),(1285,247603725516224686323537100806),(1286,3481903),(1287,132502963200081),(1290,19647073926779507122053142),(1291,195611453197918226425913270294),(1292,2810143),(1293,34760565381070958293868591),(1295,16174686254),(1296,463901001410535438),(1297,131955757547609),(1299,117659958714422),(1300,6936818044912748806259),(1301,3416445),(1302,105565330866233),(1303,4280081524847844720672),(1305,199018853261347),(1306,105565330546718),(1309,3416411),(1314,2271889873847502041422045460684834),(1316,1612350795918393382),(1317,1053905541636317214),(1320,981870487116439579),(1321,8080637785666051260531),(1325,17594266599438),(1328,12886179873),(1329,14631010397),(1331,131957301846188),(1332,1666451723256750181),(1334,10551893420373096783894),(1336,481935193209544730),(1337,4280058992004488953888),(1341,6980042808),(1343,517973337956999210),(1345,409871001766641678),(1348,132504104698016),(1349,13208332681418425950255),(1354,203417369329714),(1359,131947905556510),(1362,83566709366814),(1363,8634112117639532363818),(1364,1711431637323751453),(1365,129207784259693),(1366,208923115626612),(1368,129207784038539),(1371,1630431714076123171),(1372,1585320400987095069),(1374,106115221528736),(1377,702624771372441660),(1379,100065759461426),(1384,62129386946608),(1385,432371404831408150),(1388,2028369720335754596056372753874959),(1391,1080992568059887658),(1392,8634112159971199967296),(1394,321),(1395,106115020226720),(1396,69521277926230652866912298),(1397,508942495779250208),(1398,119852807954519),(1401,7718240312),(1402,53332488683552),(1404,13208386732862775025702),(1405,53332421525578),(1406,53332421574688),(1409,1441187618644819997),(1418,1585320400450560032),(1419,132504104689821),(1423,416),(1427,113647882516864002633400416),(1433,14020043472105995247645),(1434,1080969475899916345),(1435,409868250168680467),(1436,15089887047995372142626),(1439,13872987434573380386846),(1440,13577312604387119996975),(1441,986394433817034909),(1445,869297544366366874),(1448,35737819283488),(1452,7261682063566002567025611843829807),(1454,2332724719933924086383570313297926),(1455,72544035498868367010684970),(1456,684590028005040151),(1457,35738154893344),(1459,106115489857593),(1465,16617195862012337906097615151594356742),(1472,131948911910927),(1475,12765664862997775114269),(1482,132506722107585),(1486,8486367065094702358570),(1487,4243260101441960509528),(1488,277331515939561726010775109666),(1490,132504104665241),(1497,63779392733266),(1502,56826413126651923451830359),(1503,1085496168560328873),(1505,119853277749326),(1507,208914927550524),(1509,1612345298024587305),(1511,10551929453568162258958),(1512,517963990832963606),(1517,100949475365906288218857486),(1521,12322934001327489499150),(1524,2312442312143882537840047045541915),(1526,12618036865563303231567),(1534,100059182391311),(1537,175926222954528),(1539,117269494144196338226946082),(1541,122105197422654854925770786),(1542,102816485294234),(1552,1080969470195408960),(1557,12953395353),(1558,869298094323531929),(1561,869295895300276381),(1565,1080963972637270070),(1569,869296444452053046),(1583,11031603344631304355874),(1584,63779392602162),(1585,26391433527334),(1587,29922832695026112912244742),(1590,206715904393272),(1593,1630361895557537869),(1594,1035927976296177703),(1599,129207784546474),(1602,2312442312143882537840047045541906),(1603,12617969311018801094687),(1609,26296202859679909463449614),(1610,12987016787981905813536),(1611,8634112154473641828406),(1612,105557411618831),(1619,98967590600734),(1623,1085496168627437740),(1636,119857237205085),(1640,53199082463666751589662856),(1649,343),(1658,13208386729564038815782),(1659,1035945574924869696),(1670,119853277749278),(1675,14362542169),(1678,508963389251977295),(1680,66800826230520022209495176),(1683,1085473625149415454),(1684,15503081502),(1688,1585320401323024457),(1689,12987016787981637378080),(1698,8855473083357954695207),(1706,100949106358957323512569887),(1708,103371201321300480420937750),(1713,1085495065357590671),(1718,132504104698040),(1722,124806650757288),(1726,1693417239149862968),(1734,508942496047685664),(1747,7718273084),(1758,98967590600782),(1759,1035927975088218151),(1762,119853948862539),(1764,963870386016215063),(1766,98967590600800),(1768,69518842685763405895426071),(1770,1035926881885814886),(1772,11437373169657520111647),(1775,6442835983),(1782,428),(1783,511803955987784764149112580470565264228386),(1791,413),(1794,508960090113040416),(1808,53332488675408),(1845,1396146124410445865),(1847,106114684526649),(1855,126449676247070),(1856,108202661326189092844003375),(1861,10552181672741024563231),(1862,12322785372643577421855),(1864,12986944727088460570656),(1879,25233760344),(1880,8043744286519219970071),(1904,131957099700302),(1907,105565330718777),(1913,1085496168627544240),(1914,1053962166686457949),(1922,108203104088588605979025455),(1930,8670956114573656211590),(1938,391843406298734618),(1939,85768417288270),(1940,8855139770255010308175),(1942,106115221553309),(1962,1085496168560468137),(1963,1000289707586574404256400736290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1d3ca290005 0x92c001423f847e 0xea64f980028497 0xa1d5c8770005) (w 0x2d2c0014037806e 0x99e13380028763 0xa00ac0150005 0x9b4001426b84d6)) (q (w 0x9c6138800284db 0xa13dc27b0005 0x68c001433b8676 0x41e08380028347) (w 0xa140c2810005 0x1f5c00142838506 0xeee07a86ca8773 0xa1dec9e50005))) (q (q (w 0xa2c00143218642 0x24604880028517 0xa0a9c1530005 0x2c5c00143bf977a) (w 0xf163d080028783 0xa1e4c8250005 0x1b4001429f853e 0x96012800280db)) (q (w 0xa1e7c0f51131 0xabc00142a98552 0xf4e5a18002855f 0xa158c2b10005) (w 0xacc001402d805a 0xf8660680028567 0xa15ec2bd0005 0x3d40ab4317862e)))) (q (q (q (w 0x16602c800282af 0xa0e1c1c30005 0x87400142bf857e 0x93e1278002843b) (w 0xa15cc2b90005 0x3d445e416b82d6 0x52e0a5800287d7 0x26aa001c9230005)) (q (w 0x3d416843f581ea 0x9be07a826e85a3 0x292197c0f5065d 0x3d416340a581ea) (w 0x10607a8040858f 0xc32042c0f50109 0x264c61040f581ea 0x188c12f82610c96))) (q (q (w 0x19b2186cdff0fb6 0x3b405880b3192e 0xc36186836a87ef 0x210a1fcc91710e5) (w 0x1d4447343ff9572 0x203c3e980d701ee 0xa760cb829c81af 0x21d443680c910f5)) (q (w 0x326116853f04e6 0x227c49782d10b69 0x21cc4af895b1216 0xed44e380c90646) (w 0x31c319802f0d7e 0x381402842738046 0x31e063863280a3 0x8dc191840d0715))))) (q (q (q (q (w 0x1d4c178839b09c2 0x16d41fc42d19bfe 0x271c168812d029a 0x31c01786bf076a) (w 0x14ba063c02304e6 0x11a425f82738a46 0x8a2168c3230312 0x3940ca82d10682)) (q (w 0x8a6063802319c6 0x105c23480f71311 0x112c40d814d0122 0x3940c4822914c2) (w 0x8a606380230062 0x215c41e88530301 0xc8c0f781650e9e 0x26c1a8873885a3))) (q (q (w 0x24418c80f705ae 0x8a41688a61029a 0x31c011803101ca 0x62434d89de8137) (w 0x27a063c637000e 0x31c0a6885b1666 0x1a5400a8dff0ffe 0x1dfc34d893e813f)) (q (w 0x26ec4b0895f018f 0x27c4978695101e 0x27e04d80150046 0x504114c0890309) (w 0x31c4b042d18c6e 0x26ec168895f125e 0x27c34a8015101e 0x1a5204fc0230136)))) (q (q (q (w 0x5418a839b034e 0x31e0218a61029a 0xbdc168c77f1035 0x26ec0348015018e) (w 0x27c22580e5101e 0x8e011809b0086 0xc8c5168b631215 0x27e139802e8137)) (q (w 0x199a063c29d0eed 0x17f2139cc970cfe 0xa7409f82f7943e 0x1e6c04f84db037e) (w 0x26c23484bf1bda 0x8c02c83150736 0x17f21fcc13f0312 0xa7417b440782f6))) (q (q (w 0x53c0df802300b2 0x6fe1fc813f0312 0x11a425f867f18c1 0xa5c16b8189027e) (w 0xa7411342f7837e 0xa5c18f82f7052a 0xa020dfc189037e 0x89e1708319143e)) (q (w 0x2e541e581791a41 0x15ec13382b0852b 0x87c14a884f0126 0xa64007836102be) (w 0x8fc1dc83e1019a 0x287c102421f82d6 0x47c113821f052b 0x8c02c893b04d6)))))) (q (q (q (q (q (w 0x16d4434411f837e 0x1d6c4e383db11aa 0xe0c339839c84d7 0x73c0ac80251e2a) (w 0xbec14c865302be 0x16408f8227046a 0x48a08fc1bf0046 0x47c0df8023052a)) (q (w 0x5ec13586be823f 0xa04096802f0542 0xb8418c86330736 0x17433b8366844f) (w 0x57c22181590392 0x8d417d82990ca6 0x1640df811f044e 0x87c012405d8046))) (q (q (w 0x7d4044824b02c6 0x29840a68223143e 0x16409f8267033a 0x262208fc1950046) (w 0x3dc40d8469082e 0x112c0a682230122 0x47c15f819d14c2 0x1740ca80e50062)) (q (w 0x24ec127405d8046 0x4fc12583a30506 0xb40a08342823f 0xb841e5837f039a) (w 0x53c102846d0702 0x8841d5811f02a2 0xd0a016c043027e 0xea42fe854f026e)))) (q (q (q (w 0x62434d89df05ea 0x100208fc02d022a 0x57c0ff82d705f2 0x20343f4811f0632) (w 0x8c34a8a1f005a 0x153c1a1411f80ba 0xa5c15e814103ee 0x47c0a781cf022a)) (q (w 0x287c011805d005a 0x138447440238046 0xdcc3bb402d834e 0x31cc466405d86e2) (w 0x194416d86a90a56 0x2cd44c081ab024e 0x25e44ab88e912e6 0x1f4c6ff87ef1162))) (q (q (w 0xb440687e9101e 0x47e35f875b025e 0x2ba209bc6dd11c9 0x1fa44c0810b0c42) (w 0xb5c18a4141901a 0x64c42d829b0282 0xa20acc93b0552 0x148c263821b1d62)) (q (w 0xa602980e5013e 0x37b43cd803f02b2 0x56649d82a9024a 0x1f4c1658621023d) (w 0x47e097839f101e 0x47c08ec1a10239 0x8b409281590596 0x24ec154880f0fa6))))) (q (q (q (q (w 0xdc42d41258046 0xa449d82a90042 0x37b43cd803f0646 0xbc2014c93b0552) (w 0x1afc3ad802d0736 0x4bc40787d30596 0xb2c08e893b0552 0xaa440787d30052)) (q (w 0xa409789d31276 0xaa440787d3024a 0x319a014c0231276 0xfcc59b81730622) (w 0x257c46f809b0036 0x271c3ad83231216 0x82c498402d8d7e 0x49661d858c823b))) (q (q (w 0xa4097c0fd0431 0x5660118dff0f52 0x1434335802b0089 0x11601880e500a6) (w 0x4541e282550eed 0x112c68e881a82e7 0x1140b981939242 0x5640ca80e50a46)) (q (w 0x37fc6f687ef0f36 0x30ac4ba40298052 0xf8401b83770606 0x394291819302e7) (w 0x2b7a014c02902b2 0x63a0acc22d027e 0x242c03a803714a2 0x237c04d84e102d6)))) (q (q (q (w 0x1ae20c9c2f10736 0xd2c351851f0de2 0x3dc3f08925109a 0xe6c16b819301ca) (w 0x1ffc0ac82f10632 0x1d6c4e3873f0fde 0x227c49786bf1bfe 0x237c4b1887312be)) (q (w 0x255a014c0230052 0x7ac195866515f2 0x1bf40178ee10282 0x3ac09280fd073e) (w 0x1ea4014812d007e 0x26ec6f687a31bfe 0x8b4011880f0fa6 0x18bc46c4141827e))) (q (q (w 0x47a0c9c8e511ba 0x8c116813f0282 0x6ae39d81d28283 0xfc010810d10b5) (w 0xa449d81ab0282 0x2d4443440218046 0x9841ed410d90ca 0x11c1fb836b04be)) (q (w 0xb2c37e818f01e6 0x840758125023e 0x271c3e987e90356 0x1afc407880d0eb6) (w 0xa409680231276 0x37fc3d4812e8043 0x242010c0210046 0x206c29184170fb2))))))) (q (q (q (q (q (q (w 0x255a08fc0e50896 0x131c0d5892d127a 0x954022412f9276 0x6ac12283c91aea) (w 0xc408f8195027e 0x27c0978dff0fde 0x203c4dd8ded0f36 0x24d2022c05301ca)) (q (w 0x28cc0c0895302d2 0x1e8c07b87710c42 0x39440787d31bda 0x217c0c08878823f) (w 0x2f449c411f823e 0x22c44bc887d12ae 0x1a42918eaf023e 0x4b46ff87ef008a))) (q (q (w 0x8c010803101ca 0xb41fa40218052 0xf741f98b27055a 0x1d6c4e387ef0fa6) (w 0x6c516890b166e 0x371435f8dff101e 0x258c46f89610646 0x6e497894d12be)) (q (w 0x175403a81dd03e5 0x203c4e389bb031e 0x6c0d585a70d7e 0x258c4c6895f025a) (w 0x84403283268037 0x2534497801b01ca 0x21cc4af895b113e 0xa4096802112c6)))) (q (q (q (w 0x6ec0e9401b8046 0x2adc27240218356 0x271c2578e05192a 0x1e046ff87a90d7e) (w 0x47440787d31bda 0x2a9a014cdff0fb6 0x18c699402d9dc2 0xbc346814a808b)) (q (w 0x8649d802080c7 0xabc13381631ac5 0x68a05ec13f02f6 0x18cc031411f8eb6) (w 0x1a8c0aa40638042 0x1afc57e828d0eb6 0x18c47088dd11aa 0x4fc2ff863d017a))) (q (q (w 0x21a4572816c80c7 0x2f40318865146a 0x1afa031c0230036 0x18c4858a2d023e) (w 0x92031c01b017a 0x7d40e98089072e 0x2f40318a610132 0x6c011813f0042)) (q (w 0x289c2b28af48043 0x2f1a012c84311ba 0x13c1cd829b1992 0x37fc3ff817b0a9e) (w 0x32bc2f18c6c80c7 0x26618e88688113 0x235448283f11221 0xfcc17182ee817b))))) (q (q (q (q (w 0x223418581fb0146 0x2354482890d1212 0x37fc3d486bf138e 0x7ec5e58b38823f) (w 0x254c4aa84e10b52 0x2374496889b129e 0x37fc3d486bf0eb6 0x222097c80f1376)) (q (w 0x1641a88b510542 0x8f2044cdff0fde 0x7ec2c182610e3a 0x236433f819307e6) (w 0x4bc04488e111ce 0x271c02c8063023e 0x1f4c6ff87a90d7e 0x2f2c04c4063901e))) (q (q (w 0x21b4525806d03f6 0x217c43a887910e2 0x1ea400d806310ca 0x8c40789bb1bfe) (w 0x3a2c01240638042 0x32bc31981f9005e 0x5ec15f8407035e 0x9635f89c700b2)) (q (w 0xb9405183f30f81 0x223448980bd03f6 0x2354482890d1212 0x37fc3d486bf138e) (w 0x278a02ccded0f36 0x1ccc07681e305d6 0x300c581826f1672 0x254c1a884e103f6)))) (q (q (q (w 0x1d6c496889b129e 0x37fc3d486bf0e7e 0x2bf4291821880db 0x148c642406d80da) (w 0x2c5457e8b3715f6 0x237446c84531d22 0x16403688e111ce 0x966ff87a9004a)) (q (w 0x27046988e9117d1 0x21b4402843f15ea 0x9443a88711a1a 0x37b43d487a300c6) (w 0x8400d80231bfe 0xeb416382e4804b 0xdac317832f01ee 0x2d4405183f304ca))) (q (q (w 0x2cdc4e3873f0fa6 0x1afc407890b145a 0x2584191809b1b8a 0x256c44f894d125e) (w 0x9446f887312be 0xc3a012c0210046 0x16740c388d712b6 0x1b7c3c087a31376)) (q (w 0x114c6f6880f0fb2 0x206c3e28091082e 0x1a415f844b113a 0x940ca80e50062) (w 0x6e011801b0042 0x74c0d58ab102d5 0x6c34a80231276 0x24b434d893c8043)))))) (q (q (q (q (q (w 0x9600a880f1376 0x166495852301b9 0x18bc03c8b370619 0xb2434d805908a6) (w 0x1e0435f89c70086 0x47440787d31bda 0x4c6ff87db002a 0x148c08c40138c6e)) (q (w 0xaec2298c95095e 0x1ea40ec8013126a 0x5408e8ded0f02 0x4e0128dff0fb6) (w 0x4c49b8ef51929 0x546ff87a901d6 0x1a4168844a8027 0x10c00a801301ca))) (q (q (w 0x732009c80f1376 0x4a00ac149028a 0x8400d80230206 0x1fc20d8a828027) (w 0x39459b83f307ea 0xbe46e2892f00ca 0x256c44f894d12c2 0x1f4c009887312be)) (q (w 0x8435f880f138e 0x4e00d86950046 0x6e43c86dd10f5 0x255c4a986dd12a9) (w 0xc0418983e68043 0x26143a140238e9a 0x9643d886d10e2 0x166473813711d1)))) (q (q (q (w 0x23a200dc01b10f9 0x20ea031c8e7034e 0x1b651a88691606 0x1fe08a80c70579) (w 0xb4330858f12ed 0x1d40ba40218042 0x63c00b86fc8113 0x22200bcded0df6)) (q (w 0x1ddc5e781910316 0x454126838b00c6 0x59442d40898736 0xbf204cc32307a6) (w 0x2bb451384c701ee 0x37b43cd802f0212 0x5941d8885a8137 0x224051c24b0646))) (q (q (w 0x92c18a8697005e 0x264c03a8060818f 0x1bec1128237179e 0x96403f40619bda) (w 0xed4063806114c2 0xbc0a38ded0df6 0xaf418a839b0d2e 0x22413e40618026)) (q (w 0x37b437d83150026 0x18a044c0a30496 0x18e1cd86f709c2 0x22412586bf0eb6) (w 0x1eb43f140a3862a 0x298406a8921034e 0x6541258069033a 0x1ffc03080890146))))) (q (q (q (q (w 0x18600984911bfe 0x242044c2a10465 0xc62051c85b0332 0x1d24011406180c2) (w 0x1a5c33540c780c2 0x5d403a8a5b13b2 0x1ddc01281910316 0x31c066816708d2)) (q (w 0x62408a813f045a 0x960098061063e 0x1fe11a82fb00fd 0xcf2012c061004a) (w 0x18418f8025032a 0x31e13a88de804b 0xe1405f844d01ad 0x89406380fd13be))) (q (q (w 0x37b44fb8697005e 0xb5c00986bf0e7e 0x18418f8189045a 0x1f8a063c13f004a) (w 0x298449083170aba 0x37fc3ff819500d2 0x18418f813f018e 0x96030807f004a)) (q (w 0xf841dc8107001d 0x9403fc0130582 0x9dc2ef815e818f 0xee41f0823f001e) (w 0x33600980250552 0x33406ac1970389 0xbc2066c0250026 0x1d6c01280c700c6)))) (q (q (q (w 0x2982031c0cd0d7e 0xaa41f08d750006 0x1bdc19c80a28007 0xf841dc839b001e) (w 0x31c012800305e2 0x9400980d500c6 0x51c14581bc8007 0x9dc1b1801302be)) (q (w 0x18e001802505e2 0x8d403180d50ca5 0x4c012800300c2 0xa7c05583148007) (w 0x4c7aa82bf0eee 0x9609f81150006 0x211c48587a91571 0x1865e780e90de6))) (q (q (w 0x184434867f00e5 0x178c2ee817500ea 0xcd2031c39b1de6 0x1e92039c90b099a) (w 0x210c51388df0aea 0xd4452885848147 0x3dc5318073066a 0x2ae0bb8bbe80e7)) (q (w 0x624009869713bd 0x287c03140c7827e 0x1ddc12c839b0146 0xbc08a813f0156) (w 0x4c23480c709b6 0x4fc01281890006 0x31e2c484f480c7 0x31c066c37b11b1)))))))) (q (q (q (q (q (q (q (w 0x18c12c8697005e 0x9418a839b0b6e 0xc09f80ab0eee 0x29c2012c1150026) (w 0x236446e8843026a 0xb0a031c86511ce 0x59c063c2bd028e 0x4c00180ab0eee)) (q (w 0x9609f8025022a 0x1dda06bc58f1139 0x8cc10182bd0572 0x14c15f8a61143e) (w 0x4542d78025032a 0x960018013027e 0x194c15a85df03c1 0xc12d824b07c2))) (q (q (w 0x28a06ec0250026 0x29ca039c02f00e6 0x21c433f883b0ad6 0xc62074c869146a) (w 0x9403f40eb804a 0x3a434b807280ff 0xf841cd86530672 0x1fc091825b05e2)) (q (w 0x3740758013004a 0x48c06b407f8006 0xafc03480911036 0x37403f819501ca) (w 0x4c2488003004a 0x37b437d82dc8007 0x2240864025805e 0x1a4035832280d3)))) (q (q (q (w 0x9443e886d1076 0x5340a782bd0d2e 0x4fc001812d0026 0x1a634b8012804b) (w 0x1a401783c30a59 0x37b437d87a3004a 0x9609f8003025a 0x298414b813f0131)) (q (w 0x1d24796407f829a 0x166442d882b00ba 0x39408a8165033e 0x6840ac405d82b2) (w 0x3dc3b8805d022e 0x1e6c3d1807f0a5a 0x14c07280311bda 0x4fc001812d004a))) (q (q (w 0x4c0a780c6804b 0x1fda02ec0250006 0x345c6368a63091e 0xd142f183c100c6) (w 0x5ec027808d04e2 0x2ac3bb80030682 0xbc08a8013004a 0x13e09f805d00d2)) (q (w 0x21ca03fcf250199 0x1fc51a87b1145e 0xbc027807f8cfe 0xc096805d00d2) (w 0x514063404f827e 0x13c0ca82bf14c2 0x4fc0018013004a 0x13e0b28322804b))))) (q (q (q (q (w 0x9600980250921 0x1760a281490395 0xc0a8814f0395 0x35d2044c0130566) (w 0x28a046c107049a 0xbc0c2807500c2 0x23407480690bbe 0x17404481ab0736)) (q (w 0x4c001802501aa 0x54c2ef81f280c3 0x94009805d00c2 0xacc00180890356) (w 0x1c6407d405d8026 0x2260a3822880c3 0x5446f686fb00c2 0x940018013029e))) (q (q (w 0x4c1e1827c80c3 0x1bec0308003025a 0x26602e8ded0f46 0x1e8c04c852d04f9) (w 0x4c02e80611bda 0x3a202ec003025a 0x9b40fe839b00e6 0x1a5c0d5839704b6)) (q (w 0xc012805d00c2 0xacc02e8a1f0026 0x24c5ca40738026 0x1fc22181ad057e) (w 0x4b40098069005e 0x1cc02e80250006 0x17602e8a1f00c2 0x5600a829b074d)))) (q (q (q (w 0x804046874907c9 0x4c16081070552 0x5240e14061832a 0x2984009814d028a) (w 0x174012800300c2 0x7041bf8c3280c3 0x560a28015039e 0x9400a804f10b5)) (q (w 0xc030805d032a 0xe5423e8010802b 0x4b40a2814906ae 0x53c0a887188023) (w 0x14f407b805f0ee2 0x4b4008885b0122 0x2246f687a301ca 0xc0098061002a))) (q (q (w 0x4602e8031004a 0x73a00ac267057d 0x545308a1f028a 0xc02e81950022) (w 0x1a640098491004a 0x6bc3fd40038026 0x259440c85908023 0x298c18188390fe6)) (q (w 0x27dc563801110b6 0x92400789d91bda 0x1fa418a82d70176 0x184c3674013901a) (w 0x127c6df8292802b 0x29c66884a500ea 0x3c9a012c057089a 0x13e071881d1e52)))))) (q (q (q (q (q (w 0x237c02bcddf0e45 0x940d8804f12be 0x37b44078781141a 0x15c4af402590b6) (w 0x38a02bc0310336 0x299c531897f070e 0x9430a81b304fe 0xe6c49d838b00ae)) (q (w 0xb3c01a802590b6 0x1ddc128822d0006 0x72c18a83b10492 0xc5201ac30104a2) (w 0x1c8c4bb81a70736 0x6c0168b5f0106 0xc180803500b2 0xa6c0084035845a))) (q (q (w 0x296c0278dde8023 0xd8428180cf01c2 0x6cc22f803d09ae 0xe2c42d80031276) (w 0x13c4bf403d8072 0x9402b8039007a 0xc167800b0716 0x3c18f839b10b6)) (q (w 0xd4008822d0492 0x345c02886b48017 0x100c2158519005e 0xd84240858109f6) (w 0x1c0098303017e 0x92400789d90022 0x2c18a81710676 0xe7a005c0350006)))) (q (q (q (w 0x20c39189770c42 0x6c13d802d16be 0xc01a800b00b2 0xd14457400b845a) (w 0x2c49d83648023 0x69c56189548027 0xe6c13d82d71302 0xdc1d383b90632)) (q (w 0xc009880d0fd2 0x2e74001400b8016 0xada009c003112a 0xbc46a852301ee) (w 0xb644a8914804b 0x21f46a28b351bb1 0xa3c4e587ea806b 0x24e201bc2ab0226))) (q (q (w 0x2834018803716be 0xc5ce880f0026 0x63a01cc22d0016 0x244446a803d814a) (w 0x6dc44a82151932 0x1bec20285ff0026 0x296a009c0031bda 0x13e64c803d807a)) (q (w 0x244446a83ef1225 0xc40789bb0026 0xb40058003112a 0x2922009c0030016) (w 0x26ec48881e719ee 0x20343698035101e 0x14616b82f2805b 0xd441eb87390736))))) (q (q (q (q (w 0xaac01880e501ee 0x15c51a8b3e80af 0x3940188035005a 0x1fbc369801300a6) (w 0xc01c8dff101a 0x8b4178400b8016 0x98462f83888027 0x98c62f8156805b)) (q (w 0x2444446804e806b 0xe66f686fb0bfe 0xde4078a0d006d 0x13e46a8bfd00a9) (w 0x15616d83470659 0x22c42ff8b810079 0x1d047ab405790fa 0x28343918c630202))) (q (q (w 0xc6202ec1e7101e 0xb6c02e805f845a 0x376419982d705c6 0x2444446890d03ce) (w 0x18607b880d0da6 0x17a034cc750005 0x1a4199811305ae 0x39407b80610342)) (q (w 0x1b4c4078a0d0062 0x1af202fc003101a 0x11c01a8b4113aa 0x44c14883d1069a) (w 0x79c0da82ab00aa 0x217c43a887910d2 0x248401885ff00be 0x1f6c3a98b1f1456)))) (q (q (q (w 0x1b4c4078a0d1bfe 0x25201ac003101a 0x26f42f48333083a 0x244c5ac81e70dba) (w 0x222a023c911121a 0xd34171807d034a 0x15408983330522 0x68409080691bb2)) (q (w 0xc07b80470556 0x37fc3ed803101ca 0x1b4c40789bb141a 0x8b40284047901a) (w 0x27f4073833080a3 0x20c6de8c2b104e 0x2034369872300bf 0xf2030c00303ce))) (q (q (w 0x79c03081b700be 0x1bec1de85ff0006 0x18640686d31bda 0x296c1498c2b1ba1) (w 0xa034c80f141a 0x2ab417840739182 0x1a411680758c2e 0x1846ea867f00e6)) (q (w 0xef40018dff0ffe 0x129443f40619276 0x17fc2f185cf0cb6 0xa6c098884280d3) (w 0xd1408783e70a86 0x2bc44286a90d4e 0x2ecc5ae809c80e7 0x17ac2e685cf00d2))))))) (q (q (q (q (q (q (w 0x238444281e900e6 0x37fc3f78ded0f02 0x63c14988d9015e 0x1bec33f850514b6) (w 0x2ff44078a0d1bda 0x37fc3ff8075045a 0x18447289430cfe 0x2c34e893b0006)) (q (w 0x1a609d887280c3 0x1844328ca71856 0x186005893b077a 0x37b437d83b30079) (w 0xcc201ec80f141a 0x1545a88c070ec6 0x326477389311126 0x1dc041880d0da6))) (q (q (w 0xf403081e700e7 0x46a03ac0030bfe 0x8246f7407f8872 0x375433f835109c2) (w 0x1d445489671222 0x18f46ff87530fde 0x18449d800b077a 0x1aa403f86aa80eb)) (q (w 0xd443a987ef09c2 0x1c8c462886c80ff 0xb5c17182f3045a 0x1b4c36489e30113) (w 0x2034151839b075a 0x79c0868b630412 0x21e451a8869194e 0xc03a885f10ea)))) (q (q (q (w 0x18449d800b077a 0x1aa404e8ee680eb 0x1b1c2e685d1009a 0x12c120408d91c2) (w 0xb9c334808d0526 0xa8c60387170e5a 0x296c0c7808f015e 0x235447088850bfe)) (q (w 0x37b43c086fb0d7e 0x203c5068dff0fde 0x2365fe880d0fd2 0x19fc6ff87531806) (w 0x1d4472886511aa 0xcb2030c00300c2 0x71a03ac2db0696 0x3c141068bcb0b76))) (q (q (w 0x3cc11c82310b52 0xecc391803d07ee 0x203c4dd8a0d14b6 0x1b4c0f380750fd2) (w 0x224c56c408f901a 0x69453f8c6304d2 0x24c42d482e31796 0x1f404189370216)) (q (w 0x203c4dd8075011e 0x79c40687e90da6 0x19f426740918006 0x17cc3e387cb0f1a) (w 0x1aa463084e70872 0x77c194832b15e6 0x3cc33f8dff0fde 0xd5410b86a88127))))) (q (q (q (q (w 0x1d41488293034a 0x63c1fb80f30126 0x37b437d8a5b179e 0x203c5068dff0fde) (w 0x22a440687e90da6 0x230433f897712ce 0x24631e80030122 0x282a049c073011d)) (q (w 0x3fc06c86270092 0x21b2024c72314fe 0xb8c02481a50836 0x2f2c545866900ea) (w 0x19fc43d8a4b03ce 0x24442f887510f2 0x1fa4369880f1376 0x281a03ac003101a))) (q (q (w 0xc246d386b908f6 0x26f2048c0b9079e 0x36c04881e9003e 0x37b437d8a5b031e) (w 0x20343f486690ffe 0x1fbc40789bb1196 0x239c5fe80919bfe 0x21941398c970cfe)) (q (w 0x1d444288e111ca 0xc030880d0fd2 0x694024400b8016 0x97c48687028093) (w 0x288439183d50426 0x256041881a80c3 0x288415083ed00c1 0x1861a281950c7a)))) (q (q (q (w 0x21b204cc0530d39 0x2a051c87b1436 0x224c02e400b8132 0xcb419980ed1272) (w 0x1b4c01e81e70106 0x11d41d0405d901a 0x4443dc85ef09d2 0x18ac2d5864b0c92)) (q (w 0x2a541db8669054a 0x1b4c6ff87db0cfe 0x26640687e90176 0x174052c8a912f2) (w 0x20343f480bb060a 0x272c15083e680bb 0x8b416b805d10f2 0x9341f0837d062a))) (q (q (w 0xc4078a0d0016 0xdc01c405d8bfe 0x37b437d8056806f 0xf84116803712f2) (w 0xde02e80030016 0x27341a6802d0225 0x21a40f382ab1b1a 0x217c43a887910fa)) (q (w 0x2c182805d006e 0x203c5068dff0ea6 0x1c02016c5ff0006 0x1b3c314862b06ba) (w 0x35f44db810109ce 0x221433f85e5152a 0xc5411682d711c2 0xc141e6824d07c2)))))) (q (q (q (q (q (w 0x37fc3ff87ef0fb6 0x20343f4880f141a 0x2194474804f11d2 0xb444288e111ca) (w 0xfa016c0030016 0x8b41f040378dba 0x12201bc0370073 0x23c5e582e300fa)) (q (w 0x25bc093897d1302 0x26ec18280371162 0xde40687e9101e 0x18342268557073d) (w 0x1574310880f0fa6 0x1ffc4bc89770fc6 0xde01b80391bfe 0x24a024c433010d))) (q (q (w 0xd444e6405783ce 0xdc02b89791222 0x21ea01bcdff0ea6 0xdc43c887d07de) (w 0x16201bc80f1376 0x23a4027824d0026 0xdc44288e110ca 0x4e0058003005a)) (q (w 0xb64078a0d051d 0xc540b382d50045 0x8e009800b049a 0x21e400184a11269) (w 0x74201bc0231222 0x63c076832b0cfa 0x7941448a5b179e 0x1fa46f686fb0ee6)))) (q (q (q (w 0x1d8c4ce404f901a 0x13c14980770e82 0x203c4068a0d0da6 0x302c60387090b56) (w 0x2c1828003006e 0x21e44b388a90bfe 0x2c01c80231222 0x17fc039803c806f)) (q (w 0xc01b81e70046 0xe601c833e809f 0x278c12c8089180d 0x21d4434806d021a) (w 0x2c182804f10be 0x37fc3a981e70046 0xc01b880d0da6 0x9341be8d6c8047))) (q (q (w 0xc4328305011a 0x2394009800b0cfe 0x1d400940238046 0x19fc04840138046) (w 0x20343f48bfd04e6 0x219447288e1110a 0x8c00988e7192e 0xdf41f440138006)) (q (w 0x2545104023849a 0x21e201bc0030896 0xc400180370072 0x2c00981950046) (w 0x6e464c8060806f 0x1b4c6ec833307aa 0x3dc22581e7101a 0xc407283050006))))) (q (q (q (q (w 0x2c00981950046 0xf5406f88728073 0x2c011803910d2 0xdc00980e5032a) (w 0xa8419f80a48047 0xdf418a83e505ae 0x8b42ff8305049a 0x654005803507c2)) (q (w 0xc01180130062 0xde12682f0806b 0x8ec00d80f70041 0x860ea8037045a) (w 0xd46f6879b0896 0x14c07280310046 0xde001800b0026 0x37b43cd8021008d))) (q (q (w 0xc4005805301ca 0xc01180350026 0x1e6c01089210146 0x14c07280231bda) (w 0xc01a80370016 0x24d2005c0130062 0xc43c80138a9a 0xf9a010c00b025a)) (q (w 0x8b41bf83e90cbe 0xc126833f1442 0x1a42a68b608047 0xf9c1a283710662) (w 0x203436980230542 0x4b4001802103ce 0x2192011c24d0016 0xc011803583da)))) (q (q (q (w 0x17a011c00b025a 0x24ec01183bd03ce 0x1bec0c7880d0da6 0x4b400180211bda) (w 0x4b42a688d90016 0x1a2010c0030016 0xde43283e706e6 0xe6c1a08aab0d71)) (q (w 0x329c693867f006e 0x2c6ff87ff0042 0x8649d8023077a 0x26dc5248431010d) (w 0x79c5c089af1126 0x153440789bb126a 0x1bec0c780770dfa 0x2c09680211bda))) (q (q (w 0x4b42a688d90006 0x52011c0030016 0x26dc21888730a56 0x2cfc2f28a4906aa) (w 0x219443e81e70cfe 0x8c42f887510f2 0x1f6c3f787ff1376 0xc0108dff101e)) (q (w 0x2a9459f4015860a 0xd04124877713b2 0xde6ff87ef10fa 0x219401b838b074d) (w 0x2c01080150046 0x8633f807e802b 0x4e09680130005 0x224c1fe40238016))))))))) (q (q (q (q (q (q (q (q (w 0xf42a68c991262 0x1bf407680170bfe 0x2c011812d0006 0x5340364017802a) (w 0x8b463f861d08ce 0x24ec005873b0e46 0xc43c8dff0ea6 0x832011c017002a)) (q (w 0x28d4605832d05c6 0x8c03d8081021a 0x2034369805510da 0x21d443c886903ce) (w 0x54001801710be 0x2c0968003006a 0x27dc3ed8044802b 0x1244de40178f02))) (q (q (w 0x79c49b88931e0a 0x153440789bb0026 0x1bec0c780770dfa 0x2c09680151bda) (w 0xb8c0d240138006 0x1c8c33f8bcb0cd2 0x26ec40687e90d0e 0x1c142d14023901e)) (q (w 0x27dc510864510e6 0x79c4de84331bda 0x21d400d8231038e 0x20343f48a4b0d0e) (w 0x3c1443e85e910be 0x5440789bb10f6 0x6e001801310f2 0x125c43983c11321)))) (q (q (q (w 0x26f420d88750046 0x6a01bc00303ce 0x21b401b887d0486 0x26f4525880f0fa6) (w 0x21e40f3801510f6 0xcc200dc0030026 0x1b4c0118a35003e 0x79c4de880d10ea)) (q (w 0x183c143810c8047 0x1f4c011886d0932 0x21ec4de880f1496 0x4c00d887903ce) (w 0x2232009c003002a 0xd200ac1b703ae 0xc005812d0026 0x1cc1448b508027))) (q (q (w 0xcc200dc083120a 0x2a7c48040238512 0xde17f827c806b 0xb5c1e940398026) (w 0x21cc54f8105132a 0x21a4022c86d01e2 0xc01c887d0dca 0x11e00985ff0b92)) (q (w 0x82024cab9125d 0x217c434810d054e 0x2d9a010cdff10ea 0xe2c43980df0362) (w 0x1a5c4378133102e 0x11c31e80390042 0xe600985c90006 0x20c48286e51701))))) (q (q (q (q (w 0xc54793836c808f 0xd2c04c404f8762 0x4b402782d70e72 0x1bec44985ff031a) (w 0x24bc6ff87ff1bda 0x11c34b802f01ee 0x20c00985c91702 0xba023c0390006)) (q (w 0x12634b884b0092 0x6c6f683c113ee 0xe400180830026 0x1142024039808e) (w 0x4c00185ff0b92 0x21bc55c8872808b 0x841e086971076 0x37b44fb80450c7a))) (q (q (w 0x4c2e480030072 0xa403c81428073 0x37b43c086fb00d6 0x212c0d783168053) (w 0xe6c2ae812d02c2 0x377c0ec870a808b 0x11437e80ed05de 0x6c5c0807d00ee)) (q (w 0x26bc35c88931262 0x3b840888dff0ffe 0xe400980370106 0x69414940398006) (w 0x6c1e08048808b 0x4c01c80370106 0x6e0018ded13ee 0xc5a01ac03510e5)))) (q (q (q (w 0xa6c0d78037829a 0x325407889950aba 0x21cc43e886d153e 0x27dc43e86e510d2) (w 0xe6001801b1bda 0x1ffc5548a0f1039 0xf0441d88731bfe 0x18f4010867f05aa)) (q (w 0x1724001801b0072 0xdc41d401b8026 0xe2c09d8aa90362 0xe64421402190e6) (w 0x32542ba844d0aba 0xde3d9878317c6 0x237a01cc6970769 0x2c540bf4047824a))) (q (q (w 0x1a5c33f8a271806 0x12844fb875b0fde 0x17246f686bf1bfe 0x18f400188d9110a) (w 0x310c1c8404991be 0x12446a835b07fe 0x27dc2a6812d11be 0x1a5c6e4802f1bda)) (q (w 0xe400188d90b2a 0x1e0400f8e8c8073 0x63c0578ded0052 0x30ec01b89c714da) (w 0x23a400188d9110a 0x33413e402991be 0x1762014c0390052 0x1afc3ad84a11806)))))) (q (q (q (q (q (w 0x1a5c1c6823a806f 0x12613d83b906de 0xda402488f100c5 0x7ec01b88d51eaa) (w 0x153409688e1110a 0x23646f689f710ca 0x2ff401c802911be 0x6c43280130006)) (q (w 0x4a00dc6990027 0x34c48340298d36 0x24544828c991216 0x288c12989788073) (w 0x25bc49c89631292 0x24d4166892a8093 0xaac04b812104f2 0x1246ff87ef0fb6))) (q (q (w 0x1afc01c8725002a 0xa400180130086 0x3bc20540158036 0x85467b854d00ca) (w 0x241464c890d120e 0xa66f687811222 0x1b5c2f484391149 0x2a7c6c68e0515a2)) (q (w 0x21e4436887510be 0x21a443e82ab0036 0xc0098043002a 0x2eca00ac01510e6) (w 0x2ce41ec40398122 0x6415182a70352 0x13e3a987a90093 0x301c38681f10089)))) (q (q (q (w 0x1c3412e4045854e 0xa9c6058c07041a 0x181c33440558766 0x74173809d0526) (w 0x301c022872d003e 0x1161208292803f 0x15438b8001003a 0x615180af180e)) (q (w 0x1fa46f68781003d 0x1afc39283b3101a 0x2d454a401d8106 0x296c03e83fd016e) (w 0x7e40687e90dfa 0x15605880b318c1 0xa202bc07d07f9 0x10c44685ff0d36))) (q (q (w 0x244c57080388053 0x2434488867f0052 0x10c1928c99111a 0xa600d80030026) (w 0xae5368a190055 0x259c4058c030001 0x639283b30eb6 0x16605784170815)) (q (w 0xfec2748ba10221 0x1cb41738a95099e 0xa9c6058c070ee6 0x1c941d9880b0546) (w 0x250202ec75b1806 0xc9402c805d0d36 0x20343f48ded0f02 0x1afc39280830766))))) (q (q (q (q (w 0x1662ca854d015e 0x301c36387170089 0x1c941d9880b0546 0x174c20d83ce808b) (w 0x1142dd85b90176 0x4601805907e6 0x16542a683b3015e 0x1bec31e83250106)) (q (w 0x1afc392875b1bda 0xc40687e90f7e 0x173435340018bfe 0xb9c54a86690a12) (w 0x12c396805d0526 0x202c0228c07027a 0x1c946f686fb031e 0x20343f48dff0fde))) (q (q (w 0x15435f875b1806 0x15402b8045803e 0x24c444989af003e 0xc942ff8001126a) (w 0x202a000c0030c7a 0xecc4b38977003a 0x2bc35f87250106 0xe200ec5950a9a)) (q (w 0x1c941d980450b52 0xf3a01cc67f0d7e 0x2ec67a80db03d2 0xe42dd85b912d6) (w 0x2bc33f8c03003a 0x20c2ca854d0766 0x1efc35f87250eb6 0x15a00ec80d0fd2)))) (q (q (q (w 0x26bc01c801f00aa 0x7449a89311126 0xc00d80290002 0x5431e8013064a) (w 0x1b440fd88728003 0x217c15182a7002b 0x6e021886910ea 0x95c1d7835f0029)) (q (w 0x1d6c601801b1326 0x217c6f686bf13ee 0x4c021886910ea 0x6000800310da) (w 0x16ec2de82c512dd 0x294c05481428027 0x151c226804d0832 0x242c0ad84af17c6))) (q (q (w 0x2234072805314c2 0x24543fa812d0a7e 0x1e0437d89051932 0xa6c19e40159bda) (w 0x65400dc3d303de 0x24bc0ae87f4803b 0x5400e885b0336 0x37b437d803101ee)) (q (w 0x40728dff0ffe 0x9448540158006 0x2e1c42d401d80a6 0x39ba00fc0e502de) (w 0xb5c01687390542 0x4b40b983b1045a 0x1bec07b80830fea 0xefa012c0e51bda))))))) (q (q (q (q (q (q (w 0x944d7892d1786 0x2462012c29b01ca 0x4f428f8029916a 0x356433f80c301a2) (w 0x258c497889f129a 0x26c00e801f004a 0x1e6c37d803101ee 0x1fa45348ded0f46)) (q (w 0x5402980e5101a 0x5600185c90002 0x28b4155821d07ad 0x6841e680311242) (w 0x53407286bf0e7e 0x540cc800310b6 0x4f4014401f8002 0x19fc28f87f501a2))) (q (q (w 0x26c40d8921113a 0x1e6c37d83cd00a6 0x1c9416c8ded0f46 0x4c406817d0d7e) (w 0xc407b8dff0fb6 0x400a801f01ca 0xe3c4ba40138006 0x129c7104015832a)) (q (w 0x15543e4855d08fe 0xd5425f84c30be6 0x2bcc64380c10866 0x4b448585230fb2) (w 0x37fc3b8879b0fde 0x206c64c890d1bda 0x407280f70006 0x5200fc63d0b92)))) (q (q (q (w 0x1edc16a8c2b15ce 0x7c00d8025832a 0x203200dc001032a 0xc4009801b003a) (w 0xf04012401b8002 0x4c000801b003b 0x77c08d84088037 0x31b46ec851f0a4e)) (q (w 0x17244ad8a2d06ea 0x1c840cc81a10c7a 0x20c072803101ee 0x1fbc3ff83cd1036) (w 0x1afc6ff880d0e7e 0x4c000801b0a7e 0x11d42a240138006 0x106448c8b7307c6))) (q (q (w 0x4f417e8a690a3e 0x1e043d187e90272 0x20343b884c717a2 0x1c84009889d1bda) (w 0x6c1e6881b0106 0xc407b80530006 0x1dc2009c00101ca 0x24d200dc0f71932)) (q (w 0x1dc4041801f80ce 0x4072803101ee 0x4c005812d0006 0x6c0d08ad2804b) (w 0x4072803101ee 0x4c005812d0006 0x2c00e80248017 0x4e34c800b8002))))) (q (q (q (q (w 0x112c40d80651139 0x20343f48a690086 0x28200dc05301ca 0xe1401d808b02f2) (w 0x294c1c987d5000e 0x1b7c252844d0aae 0x29840ce814d0a8e 0x39420b8053032a)) (q (w 0x4c22580030106 0x2c02180011036 0x1c941d9801a800f 0x206c04180070d7e) (w 0xc00580430026 0x28d406f40078002 0x1c000887301ca 0x13741bc400b8d32))) (q (q (w 0x86c5f683d1097e 0x14c436852315e6 0x1e6c530887310d2 0x1c00588791bda) (w 0x82005c00101ca 0x15743d8856d0de2 0x2bcc5cf85f10696 0x37fc3f787ff00b6)) (q (w 0x10c018887510be 0x21cc07285230cfe 0x329c12683e88027 0x4ec57985c1068a) (w 0x148c009887d06b2 0xc4072819510e6 0x4003800b0086 0x285a003c4910003)))) (q (q (q (w 0x241448880e703ce 0x2e411886911aa 0x2362009c0010d29 0xa00dc827069e) (w 0x4319401d8b2a 0x205c1a788648043 0x97c3688018804b 0x1bcc40086eb0f52)) (q (w 0xd4c1a480e703ce 0x3264488800b13d6 0x242c46a89051046 0x674434888d121a) (w 0x20cc4b380488017 0x266450b8c7503ce 0x1bcc3d487530106 0x12440f401994da))) (q (q (w 0xecc00c88e111be 0x1bcc50687530f52 0x20c4cc8a6d0df2 0xcc439a804e8033) (w 0xfac46c4029942a 0x6600180010032 0x219443c81e70051 0x21d440b886d10e6)) (q (w 0x66001801910be 0x6400d801d0049 0x2c010802f0cd6 0x2e0038003033a) (w 0x2a00cc2a301e9 0x76c639400b8026 0xf5a00dc7b91232 0x104460401d8236)))))) (q (q (q (q (q (w 0x1afc000800314b6 0x217c00c810c804b 0x2194000800310ea 0x239429288de8033) (w 0xa65fe88d9103e 0x21e443980c511b5 0xc0c188171cfe 0xb40148864805b)) (q (w 0x84017866b1a2e 0x1c00580430006 0xb612383768053 0x461f4801105c1) (w 0x1c28681e700e1 0xf0402180310006 0x2e00580290606 0x5e3e187bd002d))) (q (q (w 0xbc012c0f70049 0x6201cc0210053 0x11a01dc87903ce 0xa607880210052) (w 0x23544888c990079 0xdc4fb81fa807b 0x238446f88d91bda 0xf401c8037910a)) (q (w 0xe600385ff0006 0x219451a8d290075 0x4001803910d2 0x106423040398026) (w 0x1f6417484a70956 0x3dc40d83df1206 0x394291890d111a 0x169c30e403b913a)))) (q (q (q (w 0x3554740822d089a 0x1c944fd89bb0526 0x2f464c879d0f32 0xc40f380e51036) (w 0x1c22580030072 0x108201ec0391216 0x6840038c75145a 0x3940188003007a)) (q (w 0x2b41dd403d8072 0x1a2c4f183310162 0x29ec4d986d30bda 0x79c51a8523101a) (w 0x21a4694887310f2 0xc401e885f10ea 0xe407280010006 0x3dc10a40398026))) (q (q (w 0x86201ec021005e 0x8c5a8404181ee 0x1b4c2ca8a5b1dce 0xf40014023901a) (w 0xf40208022807b 0x2352011c0030002 0x8e0018023006e 0x1f4403f86b1078d)) (q (w 0x77c0f382850546 0x16dc58f8dff15d6 0x21d442f8019021a 0x28d443288690006) (w 0x4c011803910f6 0xc840f3806e8027 0x12fc00385b10896 0x3dc4858523190e))))) (q (q (q (q (w 0xc40687970da6 0x53407280310072 0x66009800114c2 0xd446ec849118e9) (w 0x1b4c00080190342 0x3940188003101a 0x242c01d80198026 0x6a011c0130062)) (q (w 0x1b8c04e813d0cfa 0x371445d84c101a2 0x394000881b1bbe 0x2c7c3e88a3b1116) (w 0x203c4fd880d0f2e 0xe40018ded0df6 0x227c4ad8013113a 0xd446ec81e503ce))) (q (q (w 0x1b4c00c80230342 0x3940188003101a 0x17c416f40198026 0x24844c282ab0c06) (w 0x29ec434887510be 0x1f6c07288730a46 0x4aa00dc88b1bfe 0x10dc08d8e6b00a2)) (q (w 0xf5c1cd86b31c42 0xc29f814d041e 0x1e5c3698a7b0002 0x26cc3458689101a) (w 0x3e406540238a46 0xcc405882eb0472 0xc0ef8e6b0256 0xde40686d30002)))) (q (q (q (w 0x240c21b8a450039 0x21d45308023113a 0x6c31e8a7b10d2 0x148c4d9868b006e) (w 0x6442f8a3510e6 0xe444580030062 0xeea00dc01301ca 0xbb44f183310162)) (q (w 0x1a2c01b801b03ce 0x203c4d986d3141a 0x21cc51a8523101a 0x6442f887510d2) (w 0x222c07280010062 0x1a5401c80030026 0xf1400640138002 0x36009800102a2))) (q (q (w 0x17ea00cc5b50069 0x9c1158129088e 0x10c0058003040e 0x3cb4668401b8026) (w 0x228400482cf0036 0x4c0d880050066 0x340e540058016 0xf140028c2b001e)) (q (w 0x4c005800106b6 0x3e07b802a8013 0x79c2f280170bad 0x21b443c887d1cfe) (w 0xc29f886510e6 0x5e0098043000e 0x17fc00b80250769 0x10c010802f000e)))))))) (q (q (q (q (w 0x3c6e640178026 0x310c1c58dbd1baa 0x2a242e0835906e2 0x1c0018017174a) (w 0x84017800b0362 0x30b2007c0130086 0x30ac00a8017849a 0x5600580130362)) (q (w 0x1c004801b829a 0xf0400a4009801e 0x26009800f0012 0xb5c4398ddf1925) (w 0xddc18a83450192 0x64096831b157a 0xc6f686fb13ee 0x6c4319802f076a))) (q (q (w 0x10c00480010016 0x30ac006400f8026 0x3c002c005045e 0x27dc00c812d078a) (w 0xc6f683b50df6 0x1c0058633005e 0x4c02180090002 0x1f8404f8872801b)) (q (w 0xd1423482d7097e 0xc6c55e802d062a 0x1afc39f8ded0f36 0x18cc017800d0062) (w 0x2c0d880090002 0x140098043000e 0x1c0058003078a 0x6c00980090002)))) (q (q (q (w 0xb542fe4005801a 0x2400285c106b2 0x1c009800b0362 0xe3c00b83a4800b) (w 0x2c00981b11856 0x1c00280288013 0x3752006c0130086 0x4b45ed835b078a)) (q (w 0x46f687710f02 0x2132007c0f70026 0x21200bc9791446 0xcdc3b88635060e) (w 0x3c4ad895f131a 0x3dc0418721002e 0x39402980010006 0xb4c00980430062))) (q (w 0x5414d89d9003e 0x1c005800d0062 0x22000c0130086 0x4c00080038782) (w 0xc0094001800a 0x7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,235),(1,1974490),(2,219),(4,1786012),(5,152),(6,1966112),(8,7121289982651058806806),(9,192),(24,12214255649),(31,15705055338),(33,1581239),(114,704545),(333,12953559197),(847,508965588275265615),(1091,869298093652418713),(1670,119853277749278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570493 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x1a7a003c0050011 0x21cc436887d1a1a 0x3dc44380108013 0xc4003829b0012) (w 0x6c4001800d01ca 0x4c01f80430016 0x50002 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h55 h59 h60 h61 h62 h72 h79 h95 h97 h103 h112 h123 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u62 (R u60 Z3265 60) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,(R u98 Z1735 98),Z2706⟩,⟨⟨Z319,Z3981,Z319,Z319⟩,Z1126,(R u98 Z1936 98),(R u60 Z2968 60)⟩,⟨⟨Z542,Z4062,Z542,Z542⟩,Z1285,(R u98 Z2160 98),Z3488⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,Z1464,(R (R Z2381 u112 112) u126 126),Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3924,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),Z1769,(R u62 Z2755 62)⟩,⟨⟨(R u72 Z401 72),(R Z4000 u112 112),(R u72 Z401 72),(R u72 Z401 72)⟩,Z1182,(R Z1983 u55 55),(R u60 Z3086 60)⟩,⟨⟨Z612,Z4088,Z612,Z612⟩,(R u82 Z1332 82),Z2228,Z3539⟩,⟨Z787,Z1503,(R Z2458 u64 64),Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3943,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1048,(R u98 Z1829 98),Z2872⟩,⟨⟨(R u65 Z441 65),Z4023,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,Z2065,Z3317⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,(R u123 Z1387 123),Z2281,Z3582⟩,⟨(R u82 (R u65 Z864 65) 82),Z1534,(R u98 (R u82 Z2577 82) 98),Z3789⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3962 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z1887,Z2920⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1248,(R Z2114 u97 97),Z3385⟩,⟨⟨Z681,(R Z4136 u112 112),Z681,Z681⟩,(R u60 Z1413 60),Z2331,Z3633⟩,⟨Z924,Z1646,(R Z2643 u119 119),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u72 Z332 72),Z3985,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1135,(R u98 Z1943 98),(R u62 (R u60 Z2977 60) 62)⟩,⟨⟨(R Z560 u79 79),Z4069,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1293 18),Z2174,Z3495⟩,⟨Z729,(R (R Z1473 u31 31) u61 61),(R u63 Z2392 63),Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R (R Z1794 u97 97) u103 103),(R u62 Z2767 62)⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,Z1189,Z2014,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z616,Z4097,Z616,Z616⟩,Z1349,(R u60 Z2233 60),Z3546⟩,⟨(R Z803 u8 8),(R u62 Z1510 62),Z2499,Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3947,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u72 Z1222 72),Z2077,Z3323⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,Z1397,(R Z2300 u61 61),Z3595⟩,⟨(R u82 Z901 82),(R Z1551 u126 126),Z2594,Z3794⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z3966 u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,(R u18 Z1089 18),(R (R Z1901 u97 97) u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,Z4046,Z519,Z519⟩,Z1259,(R u34 Z2122 34),Z3437⟩,⟨⟨Z702,Z4142,Z702,Z702⟩,Z1423,(R u62 Z2337 62),Z3641⟩,⟨Z936,(R (R Z1655 u95 95) u128 128),Z2654,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z974 18),Z1752,Z2736⟩,⟨⟨(R u72 Z383 72),Z3991,(R u72 Z383 72),(R u72 Z383 72)⟩,(R (R Z1154 u31 31) u55 55),Z1955,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3503⟩,⟨(R Z749 u31 31),(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3704⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z1027,(R u34 Z1801 34),Z2783⟩,⟨⟨(R u1 Z420 1),Z4009,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1203 u8 8),Z2025,(R u62 Z3195 62)⟩,⟨⟨Z620,(R Z4106 u103 103),Z620,Z620⟩,(R (R Z1366 u31 31) u59 59),(R u60 Z2240 60),Z3560⟩,⟨(R u72 Z820 72),(R u62 Z1516 62),(R Z2537 u97 97),Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3952 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z1860,Z2901⟩,⟨⟨Z478,Z4031,Z478,Z478⟩,Z1226,Z2088,Z3328⟩,⟨⟨Z664,Z4126,Z664,Z664⟩,(R u60 Z1401 60),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R u82 Z907 82),Z1618,Z2610,Z3803⟩⟩,⟨⟨⟨Z293,(R Z3971 u79 79),Z293,Z293⟩,(R u82 Z1107 82),(R u34 Z1910 34),(R u123 Z2942 123)⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,Z1267,(R u34 Z2134 34),Z3458⟩,⟨⟨Z706,Z4146,Z706,Z706⟩,Z1432,(R u62 Z2343 62),Z3661⟩,⟨Z941,(R u34 (R u1 Z1663 1) 34),(R u60 Z2665 60),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3920,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),Z1764,(R Z2749 u119 119)⟩,⟨⟨(R u72 Z392 72),Z3996,(R u72 Z392 72),(R u72 Z392 72)⟩,(R (R Z1177 u95 95) u119 119),Z1971,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z599,(R Z4079 u103 103),Z599,Z599⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3521⟩,⟨Z780,(R (R Z1499 u95 95) u125 125),Z2448,Z3721⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3937,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1039,(R u34 Z1813 34),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z426 1),Z4017,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u72 Z1211 72),(R u72 Z2053 72),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z631,(R Z4110 u103 103),Z631,Z631⟩,Z1375,Z2253,Z3575⟩,⟨(R u18 (R u1 Z838 1) 18),Z1527,(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3956,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z1872,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z497,(R Z4038 u103 103),Z497,Z497⟩,Z1236,Z2102,Z3339⟩,⟨⟨(R Z670 u79 79),Z4130,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1406,(R Z2327 u125 125),Z3618⟩,⟨(R u82 Z914 82),(R (R Z1629 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨Z315,(R Z3975 u79 79),Z315,Z315⟩,(R u82 Z1115 82),(R u34 Z1918 34),Z2958⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1277,(R u98 Z2152 98),Z3464⟩,⟨⟨Z717,Z4154,Z717,Z717⟩,Z1447,Z2351,Z3670⟩,⟨Z951,(R u34 Z1719 34),Z2692,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3875,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u98 Z1736 98),Z2707⟩,⟨⟨Z320,Z3982,Z320,Z320⟩,Z1129,(R u98 Z1937 98),(R u60 Z2969 60)⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,Z1287,(R u98 Z2161 98),Z3489⟩,⟨Z723,(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3925,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),Z1770,Z2757⟩,⟨⟨(R u72 Z403 72),Z4002,(R u72 Z403 72),(R u72 Z403 72)⟩,Z1184,(R Z1984 u55 55),(R u60 Z3087 60)⟩,⟨⟨Z613,Z4091,Z613,Z613⟩,Z1337,(R u60 Z2229 60),Z3540⟩,⟨Z790,(R u62 Z1504 62),(R Z2459 u64 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3944,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1051,(R u98 Z1836 98),Z2875⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u72 Z1216 72),Z2067,Z3318⟩,⟨⟨Z643,Z4117,Z643,Z643⟩,(R Z1388 u95 95),Z2285,Z3587⟩,⟨(R u82 (R u65 Z866 65) 82),Z1538,(R u98 (R u82 Z2583 82) 98),Z3791⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3963 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z1888,Z2922⟩,⟨⟨Z513,Z4043,Z513,Z513⟩,Z1251,(R Z2115 u97 97),Z3417⟩,⟨⟨Z694,(R Z4137 u112 112),Z694,Z694⟩,(R u60 Z1414 60),(R u62 Z2332 62),Z3635⟩,⟨Z926,Z1649,Z2647,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3986,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1141,(R u98 Z1944 98),(R u62 (R u60 Z2978 60) 62)⟩,⟨⟨(R Z564 u79 79),(R Z4070 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u18 Z1299 18),Z2179,Z3496⟩,⟨Z735,Z1478,(R u63 Z2394 63),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3930,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R (R Z1795 u97 97) u103 103),(R u62 Z2768 62)⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,Z2016,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z617,(R Z4103 u103 103),Z617,Z617⟩,Z1355,(R u60 Z2235 60),Z3547⟩,⟨(R u72 Z814 72),Z1512,Z2511,Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3949 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z1850,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2080,Z3324⟩,⟨⟨Z653,Z4121,Z653,Z653⟩,(R u60 Z1398 60),(R Z2302 u61 61),Z3596⟩,⟨(R u82 Z902 82),(R Z1552 u126 126),Z2597,Z3799⟩⟩,⟨⟨⟨Z283,(R Z3967 u79 79),Z283,Z283⟩,(R u18 Z1094 18),(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z4047,Z522,Z522⟩,Z1260,(R u34 Z2125 34),Z3445⟩,⟨⟨Z703,Z4143,Z703,Z703⟩,Z1425,(R u62 Z2339 62),Z3642⟩,⟨Z937,(R (R Z1656 u95 95) u128 128),(R u60 Z2655 60),Z3840⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u18 Z981 18),Z1753,Z2745⟩,⟨⟨(R u72 Z388 72),(R Z3993 u103 103),(R u72 Z388 72),(R u72 Z388 72)⟩,(R (R Z1155 u31 31) u55 55),Z1959,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z590,Z4074,Z590,Z590⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3505⟩,⟨(R Z750 u31 31),(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3706⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3934,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1032,(R u34 Z1802 34),Z2795⟩,⟨⟨(R u1 Z421 1),Z4010,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1205 u8 8),Z2028,(R u62 Z3196 62)⟩,⟨⟨Z621,(R Z4107 u103 103),Z621,Z621⟩,(R (R Z1367 u31 31) u59 59),Z2241,Z3561⟩,⟨Z830,(R u62 Z1519 62),(R Z2538 u97 97),Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3953,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,Z1866,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4034,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u72 Z1227 72),Z2089,Z3333⟩,⟨⟨(R Z666 u79 79),Z4127,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1402,(R Z2324 u111 111),Z3614⟩,⟨(R u82 Z909 82),Z1620,(R (R Z2615 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3972 u79 79) u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),(R u34 Z1911 34),(R u123 Z2952 123)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,Z1268,(R u34 Z2137 34),Z3460⟩,⟨⟨Z713,Z4147,Z713,Z713⟩,Z1437,Z2344,Z3663⟩,⟨Z948,(R u34 (R u1 Z1666 1) 34),Z2670,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3921,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),Z1765,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u72 Z395 72),Z3997,(R u72 Z395 72),(R u72 Z395 72)⟩,(R (R Z1179 u95 95) u119 119),(R Z1979 u55 55),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z601,Z4081,Z601,Z601⟩,(R u82 Z1328 82),Z2223,Z3524⟩,⟨Z781,Z1500,Z2450,Z3722⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z3940 u79 79),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1043,Z1824,(R Z2805 u126 126)⟩,⟨⟨(R u65 Z434 65),Z4019,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1212,(R u72 Z2056 72),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z632,(R Z4111 u103 103),Z632,Z632⟩,Z1381,Z2258,Z3577⟩,⟨(R u18 (R u1 Z840 1) 18),Z1528,(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3957,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1075,Z1874,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z498,Z4039,Z498,Z498⟩,Z1239,Z2103,Z3341⟩,⟨⟨Z671,(R Z4133 u112 112),Z671,Z671⟩,(R u60 Z1407 60),(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1630 u31 31) u64 64),Z2624,Z3826⟩⟩,⟨⟨⟨Z316,(R Z3976 u79 79),Z316,Z316⟩,(R u82 Z1119 82),(R u34 Z1922 34),(R Z2963 u125 125)⟩,⟨⟨Z533,Z4059,Z533,Z533⟩,Z1280,(R u98 Z2154 98),Z3465⟩,⟨⟨Z718,Z4155,Z718,Z718⟩,Z1452,Z2362,Z3680⟩,⟨Z952,(R u34 Z1723 34),(R Z2694 u124 124),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u98 Z1737 98),Z2710⟩,⟨⟨(R Z323 u8 8),Z3983,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1130,(R u98 Z1938 98),(R u62 Z2971 62)⟩,⟨⟨Z547,(R Z4067 u103 103),Z547,Z547⟩,Z1288,Z2170,Z3491⟩,⟨Z725,(R (R Z1470 u31 31) u61 61),(R u63 Z2388 63),Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3926,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),Z1780,(R u62 Z2761 62)⟩,⟨⟨(R u72 Z404 72),Z4003,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1186,Z2011,(R u60 Z3091 60)⟩,⟨⟨Z614,Z4093,Z614,Z614⟩,Z1341,Z2230,Z3543⟩,⟨Z793,(R u62 Z1507 62),(R Z2460 u64 64),Z3745⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3945,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R u98 Z1837 98),Z2878⟩,⟨⟨(R u65 Z446 65),(R Z4025 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2070,Z3319⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,Z1394,(R Z2297 u61 61),Z3589⟩,⟨(R u18 Z894 18),Z1540,(R u98 (R u82 Z2586 82) 98),Z3792⟩⟩,⟨⟨⟨Z244,(R Z3964 u79 79),Z244,Z244⟩,(R u18 Z1087 18),Z1898,Z2932⟩,⟨⟨Z517,Z4044,Z517,Z517⟩,Z1254,Z2117,Z3424⟩,⟨⟨Z695,(R Z4138 u112 112),Z695,Z695⟩,Z1415,Z2333,Z3637⟩,⟨Z934,(R Z1653 u95 95),(R u60 Z2652 60),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z1746,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u72 Z380 72),Z3987,(R u72 Z380 72),(R u72 Z380 72)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1948 98),(R (R Z3012 u124 124) u126 126)⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,(R u18 Z1303 18),Z2185,Z3498⟩,⟨(R Z747 u31 31),Z1481,(R u63 Z2396 63),Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3931 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1799,Z2776⟩,⟨⟨(R u1 Z411 1),Z4007,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,Z2017,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z618,(R Z4104 u103 103),Z618,Z618⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3553⟩,⟨Z815,(R u62 Z1513 62),Z2512,Z3760⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3950,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,Z1852,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4029,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u72 Z1224 72),Z2083,Z3325⟩,⟨⟨Z654,(R Z4124 u112 112),Z654,Z654⟩,Z1399,Z2309,Z3601⟩,⟨(R u82 Z903 82),Z1606,Z2598,Z3800⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z3969 u79 79) u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u18 Z1095 18),(R (R Z1904 u97 97) u103 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z524,Z4050,Z524,Z524⟩,Z1262,(R u34 Z2128 34),Z3451⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,Z1426,(R u62 Z2341 62),Z3644⟩,⟨Z938,(R (R Z1657 u95 95) u128 128),(R u60 Z2656 60),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z982 18),Z1754,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u72 Z389 72),(R Z3994 u103 103),(R u72 Z389 72),(R u72 Z389 72)⟩,Z1156,Z1962,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z593,Z4075,Z593,Z593⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3506⟩,⟨Z777,(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3716⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3935,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1037,(R u34 Z1810 34),(R Z2800 u126 126)⟩,⟨⟨(R u1 Z423 1),Z4011,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1208 u8 8),(R Z2034 u8 8),(R u62 Z3197 62)⟩,⟨⟨Z622,(R Z4108 u103 103),Z622,Z622⟩,Z1370,(R u60 Z2242 60),Z3572⟩,⟨(R u18 (R u1 Z833 1) 18),(R u62 Z1520 62),(R Z2539 u97 97),Z3765⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3954,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,Z1867,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z486,Z4035,Z486,Z486⟩,(R u72 Z1228 72),Z2094,Z3335⟩,⟨⟨(R Z667 u79 79),Z4128,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u60 Z1403 60),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R u82 Z910 82),Z1623,(R (R Z2616 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z300,(R Z3973 u79 79),Z300,Z300⟩,(R u82 Z1109 82),(R u34 Z1916 34),(R u123 Z2953 123)⟩,⟨⟨Z530,(R Z4056 u112 112),Z530,Z530⟩,Z1273,(R u98 Z2145 98),Z3462⟩,⟨⟨Z714,Z4148,Z714,Z714⟩,(R Z1442 u124 124),(R u62 Z2345 62),Z3665⟩,⟨Z949,(R u34 (R u1 Z1668 1) 34),Z2679,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z1766,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u72 Z399 72),Z3998,(R u72 Z399 72),(R u72 Z399 72)⟩,(R (R Z1180 u95 95) u119 119),Z1980,(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z605,Z4083,Z605,Z605⟩,(R u82 Z1329 82),Z2224,Z3525⟩,⟨Z783,Z1501,Z2453,Z3724⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3941,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1044,(R u98 Z1826 98),Z2859⟩,⟨⟨(R u65 Z437 65),Z4020,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R (R Z2058 u103 103) u112 112),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,(R u123 Z1382 123),(R (R Z2270 u112 112) u124 124),Z3578⟩,⟨(R u82 (R u65 Z859 65) 82),Z1529,(R u34 (R u18 Z2560 18) 34),Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3958,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z1877,(R Z2911 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4040,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1242,Z2109,Z3372⟩,⟨⟨Z674,(R Z4134 u112 112),Z674,Z674⟩,(R u60 Z1410 60),Z2329,Z3620⟩,⟨Z917,(R (R Z1631 u31 31) u64 64),(R u123 Z2629 123),Z3828⟩⟩,⟨⟨⟨Z317,(R Z3977 u79 79),Z317,Z317⟩,(R u82 Z1120 82),(R u34 Z1924 34),Z2965⟩,⟨⟨Z536,Z4060,Z536,Z536⟩,Z1282,(R u98 Z2157 98),Z3467⟩,⟨⟨Z719,Z4158,Z719,Z719⟩,Z1453,Z2364,Z3683⟩,⟨Z960,(R u34 Z1726 34),(R Z2697 u124 124),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u98 Z1739 98),Z2719⟩,⟨⟨(R u72 Z329 72),Z3984,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1132,(R u98 Z1942 98),(R u62 Z2972 62)⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,(R u18 Z1290 18),Z2172,Z3493⟩,⟨Z726,(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3928 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),Z1781,(R u62 Z2762 62)⟩,⟨⟨(R u72 Z405 72),Z4004,(R u72 Z405 72),(R u72 Z405 72)⟩,Z1187,Z2013,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z615,Z4095,Z615,Z615⟩,Z1344,(R u60 Z2231 60),Z3545⟩,⟨Z796,(R u62 Z1509 62),Z2488,Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3946,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u72 Z1218 72),Z2076,Z3321⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,Z1395,(R Z2299 u61 61),Z3591⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1548 u126 126),(R u98 (R u82 Z2587 82) 98),Z3793⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z3965 u79 79),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u18 Z1088 18),(R (R Z1900 u97 97) u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,Z4045,Z518,Z518⟩,Z1256,(R u34 Z2119 34),Z3427⟩,⟨⟨Z697,Z4141,Z697,Z697⟩,Z1421,(R u62 Z2335 62),Z3639⟩,⟨Z935,(R (R Z1654 u95 95) u128 128),Z2653,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z973 18),Z1751,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u72 Z382 72),Z3988,(R u72 Z382 72),(R u72 Z382 72)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1950 98),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z575,Z4072,Z575,Z575⟩,(R u18 Z1305 18),(R Z2191 u59 59),Z3500⟩,⟨(R Z748 u31 31),Z1490,(R u63 Z2398 63),Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3932,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u34 Z1800 34),Z2782⟩,⟨⟨(R u1 Z417 1),Z4008,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,Z2019,(R u62 Z3194 62)⟩,⟨⟨Z619,(R (R Z4105 u103 103) u112 112),Z619,Z619⟩,(R (R Z1364 u31 31) u59 59),(R u60 Z2239 60),Z3559⟩,⟨(R u72 Z817 72),(R u62 Z1515 62),Z2513,Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3951,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,Z1854,Z2898⟩,⟨⟨Z455,Z4030,Z455,Z455⟩,(R u72 Z1225 72),Z2086,Z3327⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,Z1400,Z2311,Z3604⟩,⟨(R u82 Z906 82),Z1617,Z2604,Z3801⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z3970 u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u82 Z1103 82),(R u34 Z1906 34),(R u123 Z2941 123)⟩,⟨⟨Z525,(R Z4053 u103 103),Z525,Z525⟩,Z1264,(R u34 Z2131 34),Z3456⟩,⟨⟨Z705,Z4145,Z705,Z705⟩,Z1428,Z2342,Z3654⟩,⟨Z940,(R Z1658 u128 128),(R u60 Z2664 60),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3919 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z1763,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u72 Z391 72),Z3995,(R u72 Z391 72),(R u72 Z391 72)⟩,(R Z1176 u95 95),Z1965,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z594,Z4076,Z594,Z594⟩,(R u82 Z1322 82),(R u123 Z2199 123),Z3517⟩,⟨Z778,(R Z1498 u125 125),Z2446,Z3719⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,Z1038,(R u34 Z1811 34),(R Z2801 u126 126)⟩,⟨⟨(R u1 Z424 1),Z4012,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1210,(R Z2037 u8 8),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z630,(R Z4109 u103 103),Z630,Z630⟩,(R u123 Z1371 123),(R u60 Z2243 60),Z3574⟩,⟨(R u18 (R u1 Z836 1) 18),Z1521,Z2541,Z3769⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3955,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,Z1868,(R Z2908 u119 119)⟩,⟨⟨Z489,Z4036,Z489,Z489⟩,Z1235,Z2097,Z3337⟩,⟨⟨(R Z668 u79 79),Z4129,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u60 Z1404 60),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u82 Z912 82),(R (R Z1628 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨Z314,(R Z3974 u79 79),Z314,Z314⟩,(R u82 Z1113 82),(R u34 Z1917 34),(R u123 Z2954 123)⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,Z1274,(R u98 Z2148 98),Z3463⟩,⟨⟨Z716,Z4153,Z716,Z716⟩,(R Z1444 u124 124),(R u62 Z2348 62),Z3668⟩,⟨Z950,(R u34 (R u1 Z1669 1) 34),Z2680,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3923,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),Z1768,Z2753⟩,⟨⟨(R u72 Z400 72),(R Z3999 u112 112),(R u72 Z400 72),(R u72 Z400 72)⟩,(R (R Z1181 u95 95) u119 119),(R Z1982 u55 55),(R u60 Z3085 60)⟩,⟨⟨Z606,(R Z4085 u112 112),Z606,Z606⟩,(R u82 Z1331 82),(R u60 Z2226 60),Z3536⟩,⟨Z784,Z1502,(R Z2456 u64 64),Z3733⟩⟩,⟨⟨⟨Z194,Z3942,Z194,Z194⟩,Z1046,(R u98 Z1827 98),Z2871⟩,⟨⟨(R u65 Z440 65),(R Z4022 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u72 Z1214 72),Z2064,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z634,(R Z4115 u112 112),Z634,Z634⟩,(R u123 Z1383 123),Z2276,Z3579⟩,⟨(R u82 (R u65 Z862 65) 82),Z1532,(R u34 (R u18 Z2561 18) 34),Z3787⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3961 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z1886,Z2912⟩,⟨⟨(R Z510 u66 66),(R Z4041 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1247,(R Z2112 u97 97),Z3375⟩,⟨⟨Z675,(R Z4135 u112 112),Z675,Z675⟩,(R u60 Z1412 60),Z2330,Z3632⟩,⟨Z922,Z1644,(R u123 Z2635 123),Z3829⟩⟩,⟨⟨⟨Z318,(R Z3978 u79 79),Z318,Z318⟩,(R u82 Z1121 82),(R u98 Z1932 98),(R u62 (R u60 Z2966 60) 62)⟩,⟨⟨Z541,Z4061,Z541,Z541⟩,Z1283,(R u98 Z2158 98),Z3472⟩,⟨⟨Z720,Z4159,Z720,Z720⟩,Z1455,(R (R Z2376 u112 112) u126 126),Z3684⟩,⟨Z961,(R u34 (R Z1729 u2 2) 34),Z2700,Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
