import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 155655) (lf 166029410254886) (lf 1540279456911474758) (lf 3375425)) (node (lf 10403111059) (lf 100617327796375) (lf 14832803997) (lf 3539321)) (node (lf 10671579275) (lf 106115557073053) (lf 129207784521898) (lf 14362632278)) (node (lf 1876141) (lf 15772262603) (lf 16712114409) (lf 13825065027))) (node (node (lf 4764917767) (lf 132504104607913) (lf 66526426882073) (lf 3359055)) (node (lf 30238650343447) (lf 101717107974297) (lf 827491) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 106115288670369) (lf 132506990739632) (lf 113261375242286)) (node (lf 6715398561535624495238) (lf 1695823) (lf 16376365244) (lf 16644595832))) (node (node (lf 13624270987) (lf 133603213631667) (lf 123709622395033) (lf 3440993)) (node (lf 118208171532435) (lf 4094124083) (lf 15638257831) (lf 126454307012636)) (node (lf 87971601760398) (lf 1679555) (lf 16309182643) (lf 12214640694)) (node (lf 32438747488267) (lf 1728595) (lf 3293463) (lf 133055269191766))) (node (node (lf 927828394254614662) (lf 12685090997) (lf 1810525) (lf 3244397)) (node (lf 972878685320454292) (lf 1548349) (lf 132506789159081) (lf 15369224222)) (node (lf 319523) (lf 113812943986823) (lf 2040023) (lf 128655343566906)) (node (lf 1417261) (lf 7852499029) (lf 3359023) (lf 16644874360)))) (node (node (node (lf 1335431) (lf 96218744414351) (lf 119311441748167) (lf 3506497)) (node (lf 14161240211) (lf 1515577) (lf 123709890961569) (lf 3416479)) (node (lf 6862900449933387776138) (lf 12684992669) (lf 132507057873101) (lf 15704342563)) (node (lf 30239724216359) (lf 129206509461643) (lf 136905641238745) (lf 15033172035))) (node (node (lf 11208417415) (lf 1080969475564880040) (lf 136903762043093) (lf 3539279)) (node (lf 47830836371475) (lf 101717107875993) (lf 1908965) (lf 126454038577176)) (node (lf 157232243359766) (lf 106115221553312) (lf 1990771) (lf 126455514972206)) (node (lf 3825541159) (lf 113813011087502) (lf 3187075) (lf 15369617486))) (node (node (lf 7453250302387237781643) (lf 8929061900174174208146) (lf 9150593986187843240088) (lf 3162467)) (node (lf 118209782210711) (lf 3959840795) (lf 15503777959) (lf 136349911810076)) (node (lf 123705863954589) (lf 1876169) (lf 66528306159701) (lf 131953610063926)) (node (lf 102815948431499) (lf 12470512450370236071954) (lf 3391773) (lf 126458870415456))) (node (node (lf 7600842271574514024582) (lf 16443220149) (lf 15101305045) (lf 3457393)) (node (lf 32437673631771) (lf 35738221977629) (lf 1925227) (lf 133051511095326)) (node (lf 1368227) (lf 118211393151111) (lf 1990839) (lf 12885450816)) (node (lf 12684992683) (lf 14832804051) (lf 3506479) (lf 136354877866086)))) (node (node (node (lf 1597579) (lf 96768768655502) (lf 14430134423) (lf 3195205)) (node (lf 29139004497941) (lf 35737953558553) (lf 15101264032) (lf 10939990040)) (node (lf 103914654638235) (lf 175926223011896) (lf 16175177933) (lf 16241279011)) (node (lf 56628003266567) (lf 630859) (lf 876603) (lf 15436636262))) (node (node (lf 335897) (lf 32439284424723) (lf 123709622509721) (lf 3359063)) (node (lf 84023517438318590189256710) (lf 136901614280857) (lf 57731273252903) (lf 136349643374616)) (node (lf 19193389078) (lf 680003) (lf 7718199347) (lf 136351119769646)) (node (lf 15637749927) (lf 6510207053) (lf 3449251) (lf 133054732320846))) (node (node (lf 96217938911371) (lf 4094107701) (lf 14832787611) (lf 3359079)) (node (lf 7896026205551422750854) (lf 103916399648923) (lf 13282160193960349040680) (lf 102265185058846)) (node (lf 106113677893785) (lf 1026937276964864194) (lf 16443662549) (lf 12482797626)) (node (lf 129205167055019) (lf 16309215443) (lf 3490079) (lf 136354475212896))) (node (node (lf 1812127763) (lf 31339772796951) (lf 1810645) (lf 3277173)) (node (lf 102814874558611) (lf 106115557187741) (lf 130307900334283) (lf 12215148598)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 1117025763931635894) (lf 123158187999296)) (node (lf 15906250925) (lf 16443449557) (lf 3359031) (lf 133057014022256)))) (node (node (node (lf 1105927) (lf 106114751783081) (lf 53332287348821) (lf 3342661)) (node (lf 954848893111279762) (lf 66524816023605) (lf 133606435250403) (lf 105563317338136)) (node (lf 121508719763613) (lf 175926223011896) (lf 1974385) (lf 102266258800686)) (node (lf 100616656707719) (lf 15906480331) (lf 16443482301) (lf 16107724912))) (node (node (lf 10403029131) (lf 133602945179827) (lf 136904298930389) (lf 3539287)) (node (lf 87421443301511) (lf 136901614182553) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 87421577519247) (lf 1728707) (lf 134706483716307) (lf 13087719478)) (node (lf 1044936280432255142) (lf 925775) (lf 3383707) (lf 15369683030))) (node (node (lf 113810124955783) (lf 12416622771) (lf 14765670554) (lf 3539303)) (node (lf 828750302635278484) (lf 103366643826842) (lf 132506789404873) (lf 113260301500446)) (node (lf 864779649745649816) (lf 56630151012359) (lf 16443416757) (lf 123157785346106)) (node (lf 8633913991695816810658) (lf 5973385299) (lf 3227941) (lf 16107044965))) (node (node (lf 10134659219) (lf 1396146674501730326) (lf 123709890928797) (lf 3375481)) (node (lf 12550643867) (lf 12685107373) (lf 129758144512202) (lf 1335363)) (node (lf 1417385) (lf 1663051) (lf 1693419988130267192) (lf 128655746220096)) (node (lf 1433647) (lf 16443416725) (lf 3506487) (lf 1433647))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 1540279456911474710) (lf 3408193)) (node (lf 12013723795) (lf 12282388647) (lf 14832738461) (lf 3187075)) (node (lf 12550660251) (lf 12953559213) (lf 1941613) (lf 15033720928)) (node (lf 1876149) (lf 13758980235) (lf 16712114393) (lf 13826023502))) (node (node (lf 10134610055) (lf 864788446912544936) (lf 66526963769429) (lf 3440975)) (node (lf 47830836387863) (lf 106115288719529) (lf 860261) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 132506990739632) (lf 117659421818926)) (node (lf 8486322024707362447522) (lf 183623744045126) (lf 15839494332) (lf 117661569302606))) (node (node (lf 11476885643) (lf 133603213598867) (lf 136904298930329) (lf 3490145)) (node (lf 118209782145171) (lf 4094124075) (lf 15504007367) (lf 128653330300956)) (node (lf 87421510402190) (lf 1745091) (lf 133605898215603) (lf 15369420854)) (node (lf 58827026554891) (lf 63227757764691) (lf 3424537) (lf 136353804124246))) (node (node (lf 927837190347636870) (lf 12416622741) (lf 53332555767837) (lf 3285391)) (node (lf 1269787) (lf 35738222026805) (lf 136904835670185) (lf 126454441230366)) (node (lf 352291) (lf 118210990497927) (lf 2039991) (lf 131953878499386)) (node (lf 4094009387) (lf 6241820693) (lf 3408175) (lf 128658296356966)))) (node (node (node (lf 1597575) (lf 792729753094504590) (lf 14564384979) (lf 3522881)) (node (lf 14161436819) (lf 35737953558581) (lf 15101296856) (lf 3383707)) (node (lf 1286173) (lf 7084401006900703232156) (lf 132507057873069) (lf 15704809578)) (node (lf 56628003282983) (lf 15772246155) (lf 1121530463204868280) (lf 15033983072))) (node (node (lf 13355901063) (lf 1080969475564863656) (lf 119311441764505) (lf 3162451)) (node (lf 30238650327047) (lf 136901614297241) (lf 1941733) (lf 128653061865496)) (node (lf 157232243359766) (lf 1597507) (lf 7852679251) (lf 128654538260526)) (node (lf 7046897705) (lf 13893189774) (lf 3293443) (lf 126457662455886))) (node (node (lf 112160656171146) (lf 8929061901273685835922) (lf 9150562459341049888920) (lf 3260771)) (node (lf 7896026205551489900690) (lf 3959775259) (lf 1044962122311188646) (lf 10940039198)) (node (lf 106113677910169) (lf 1745101) (lf 66528306159669) (lf 133053121708086)) (node (lf 129205167038635) (lf 14430150867) (lf 3359007) (lf 128657893703776))) (node (node (lf 1204243) (lf 16443154581) (lf 15101305037) (lf 3482023)) (node (lf 32437673615371) (lf 35738221912093) (lf 7315742819) (lf 136350046027806)) (node (lf 1400995) (lf 127007486173319) (lf 1892567) (lf 13087801408)) (node (lf 15906218155) (lf 16443416787) (lf 3522863) (lf 131957099724906)))) (node (node (node (lf 1335443) (lf 96218677297294) (lf 14430036119) (lf 3227973)) (node (lf 46731190542357) (lf 66524816023607) (lf 1859683) (lf 95667712540696)) (node (lf 121506840682651) (lf 175926223011896) (lf 16175177901) (lf 16241680498)) (node (lf 100617059377319) (lf 761933) (lf 207815348928570) (lf 15704342595))) (node (node (lf 145138219417606) (lf 63225878470707) (lf 136903762043081) (lf 3424599)) (node (lf 87421443301523) (lf 106115288604825) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 157232243359766) (lf 811075) (lf 16443662563) (lf 102266795671606)) (node (lf 12416589993) (lf 647245) (lf 3482023) (lf 136353267253326))) (node (node (lf 113810124955787) (lf 7852204085) (lf 14832722075) (lf 3424615)) (node (lf 1253401) (lf 103916399583387) (lf 13282196222757368004648) (lf 105563719991326)) (node (lf 123705863938201) (lf 1630279) (lf 16443662517) (lf 13087752250)) (node (lf 129204361715851) (lf 14430134419) (lf 3522847) (lf 15435874405))) (node (node (lf 5570224147) (lf 30239992635415) (lf 1810637) (lf 3309941)) (node (lf 10537361555) (lf 12953559227) (lf 130307900334251) (lf 12483584058)) (node (lf 1384611) (lf 15638012103) (lf 2039929) (lf 12885729344)) (node (lf 15906349229) (lf 14564368533) (lf 3408183) (lf 136355548954736)))) (node (node (node (lf 319495) (lf 132503030849705) (lf 66526426882133) (lf 3162439)) (node (lf 954862087250813074) (lf 66524816023593) (lf 8634112179769926238370) (lf 10201096216)) (node (lf 121508719730837) (lf 106115557171377) (lf 202317723697256) (lf 105564793733166)) (node (lf 100617059360903) (lf 13758980237) (lf 15906611389) (lf 16241279043))) (node (node (lf 13624254603) (lf 102816485367955) (lf 123709622493337) (lf 3244381)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 15638257891) (lf 113260167282716)) (node (lf 720663361889681550) (lf 1859779) (lf 134706483585203) (lf 113261912113206)) (node (lf 1400875) (lf 7584096333) (lf 3178761) (lf 126458199326806))) (node (node (lf 113811198697607) (lf 12685058227) (lf 14765605018) (lf 3211625)) (node (lf 972865490711134356) (lf 103366643761306) (lf 132506789404841) (lf 117658348077086)) (node (lf 1008894837821505688) (lf 12027736546106338197510) (lf 9150688575524852891828) (lf 12483076154)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 3260709) (lf 16108003440))) (node (node (lf 10403094675) (lf 1396146124410372118) (lf 15101305037) (lf 3424633)) (node (lf 102815008776339) (lf 12685107357) (lf 129758144512170) (lf 1597603)) (node (lf 1482921) (lf 12175328511995280900106) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 166029410254886) (lf 9003002018649834406036) (lf 3522871) (lf 166029410254886))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 1540279456911376406) (lf 3440961)) (node (lf 14161207443) (lf 12282388631) (lf 1843297) (lf 3219847)) (node (lf 12550627475) (lf 12953559197) (lf 13429720636300764741676) (lf 15435874339)) (node (lf 1026919682631073954) (lf 15772278987) (lf 16712114361) (lf 14362001475))) (node (node (lf 11208351879) (lf 1080961229026328744) (lf 66526963769369) (lf 3457359)) (node (lf 47832447000599) (lf 106115288719513) (lf 958565) (lf 10201374744)) (node (lf 8117414157133615890572) (lf 106115490054304) (lf 16175169712) (lf 123156980039726)) (node (lf 8486322021408760414342) (lf 113813078204559) (lf 134156258083004) (lf 123159127523406))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 136903761928345) (lf 3514795)) (node (lf 100615985488007) (lf 4094124059) (lf 15504007335) (lf 131951865233436)) (node (lf 88521357631641) (lf 1679561) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 102816082665643) (lf 63227757748243) (lf 3490073) (lf 15033213024))) (node (node (lf 927837191354310794) (lf 16443187381) (lf 53332555702301) (lf 3375473)) (node (lf 17044376608787) (lf 35738222026781) (lf 8855486620552901755048) (lf 128653464518686)) (node (lf 417827) (lf 127007083520135) (lf 1990887) (lf 133053390143546)) (node (lf 7315365933) (lf 7852433429) (lf 3440943) (lf 131956831289446)))) (node (node (node (lf 1204363) (lf 96768768688294) (lf 14564384967) (lf 3547567)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 123709823844512) (lf 85772107743256)) (node (lf 51131384569877) (lf 1581121) (lf 15906726093) (lf 16107044899)) (node (lf 30239724199943) (lf 8634004080183119200394) (lf 942187) (lf 1876163))) (node (node (lf 13356032135) (lf 1466419) (lf 123709622509769) (lf 3277139)) (node (lf 47830836371463) (lf 106115288703129) (lf 2007269) (lf 131951596797976)) (node (lf 157232243359766) (lf 581699) (lf 7852679219) (lf 131953073193006)) (node (lf 11879653543) (lf 13893157006) (lf 3326211) (lf 128656685744206))) (node (node (lf 112161729912970) (lf 1482805) (lf 9150593986187843141784) (lf 3309923)) (node (lf 7896026202252887867526) (lf 11584825526706189451290) (lf 1908841) (lf 95668115193886)) (node (lf 123705863954585) (lf 1876173) (lf 13724904574675183108148) (lf 136351656640566)) (node (lf 129204227498123) (lf 16309199059) (lf 3440927) (lf 131956428636256))) (node (node (lf 1812111379) (lf 9002857885867424759956) (lf 1843421) (lf 3506545)) (node (lf 102815008792731) (lf 106115557187765) (lf 7315742763) (lf 11678277678)) (node (lf 1466531) (lf 7896134315035445444742) (lf 1892535) (lf 113262583201856)) (node (lf 12685025453) (lf 14295916693) (lf 3277107) (lf 133056611369066)))) (node (node (node (lf 1597587) (lf 106114751783085) (lf 972895731106496662) (lf 3260741)) (node (lf 10182981059645284720658) (lf 66524279136297) (lf 63229100089443) (lf 100065759117336)) (node (lf 103914386186389) (lf 21475369020) (lf 15906480301) (lf 16644333688)) (node (lf 96218610196615) (lf 893005) (lf 16443613405) (lf 15705071722))) (node (node (lf 1138699) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3473751)) (node (lf 100615582834835) (lf 136902151184553) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 88521357615255) (lf 1630403) (lf 16443662547) (lf 105565330604086)) (node (lf 15637815465) (lf 7584096335) (lf 3514795) (lf 123159664394326))) (node (node (lf 113811198697611) (lf 7852236853) (lf 14161633435) (lf 3457383)) (node (lf 10330573028832560988180) (lf 102816351084699) (lf 13282196226605860028456) (lf 10603749406)) (node (lf 123708011454621) (lf 56630687948871) (lf 16712114389) (lf 113262180548666)) (node (lf 129205167022219) (lf 16309182611) (lf 3178789) (lf 15704342629))) (node (node (lf 5570453523) (lf 1396146674501828646) (lf 1810589) (lf 3342709)) (node (lf 102814874558603) (lf 12685107381) (lf 130307900137643) (lf 12885426211)) (node (lf 1417379) (lf 15638143177) (lf 66527500640313) (lf 15369502784)) (node (lf 15906218125) (lf 16443482325) (lf 3424567) (lf 136355683172466)))) (node (node (node (lf 581639) (lf 132504104607919) (lf 66526963769431) (lf 3293511)) (node (lf 954862087519248530) (lf 66524816023577) (lf 8929260084949279064226) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 106115557171361) (lf 132507057856689) (lf 11677491246)) (node (lf 127005338427527) (lf 15906611405) (lf 16376496348) (lf 16241942642))) (node (node (lf 10403045515) (lf 133603213615283) (lf 136903762026649) (lf 3318163)) (node (lf 118207768879239) (lf 9150418326558640242840) (lf 128108608643239) (lf 117658213859356)) (node (lf 87971601793174) (lf 1459221260487196738) (lf 16309313747) (lf 117659958689846)) (node (lf 32438747504683) (lf 794701) (lf 3391763) (lf 128657222615126))) (node (node (lf 113811198828687) (lf 12148170901) (lf 120960373571738) (lf 3309929)) (node (lf 972878684850667668) (lf 846779546229620890) (lf 136905372803273) (lf 123155906297886)) (node (lf 1008911880453079196) (lf 118211393167559) (lf 2040051) (lf 15369453626)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 3309861) (lf 16241279077))) (node (node (lf 12013707411) (lf 101717107957927) (lf 123709890863261) (lf 3449251)) (node (lf 10671579283) (lf 106115557138589) (lf 129758144315562) (lf 13825761358)) (node (lf 1876137) (lf 13893214411) (lf 13872496542763149099064) (lf 133053792796736)) (node (lf 20267261994) (lf 1761367) (lf 3391803) (lf 20267261994))))) (node (node (node (node (lf 1204359) (lf 97318524477583) (lf 1540278906820018198) (lf 3473729)) (node (lf 12013756563) (lf 828762948696850582) (lf 193520556802136) (lf 3277179)) (node (lf 12550627467) (lf 12685058205) (lf 16175177963) (lf 15436374118)) (node (lf 1368103) (lf 13893197963) (lf 16712016057) (lf 14362894422))) (node (node (lf 13355835527) (lf 1080969475564880044) (lf 123709622509781) (lf 3490127)) (node (lf 30238650327059) (lf 136902151184567) (lf 1876195) (lf 15369175064)) (node (lf 1302559) (lf 106115489988768) (lf 16175136944) (lf 15369355310)) (node (lf 1384489) (lf 13893189830) (lf 3162371) (lf 13825253454))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 9150593986187843240136) (lf 3539297)) (node (lf 118208171532423) (lf 3959840811) (lf 127008828350631) (lf 133051376877596)) (node (lf 106113677910173) (lf 1745097) (lf 2007157) (lf 128655075131446)) (node (lf 129204361732267) (lf 12470512451469814947906) (lf 3522841) (lf 15369764960))) (node (node (lf 927837191354310790) (lf 12685058197) (lf 1567303803253391388) (lf 3441009)) (node (lf 17044376608779) (lf 33539064438813) (lf 9150634525732254580904) (lf 131951999451166)) (node (lf 811043) (lf 127008023109831) (lf 1990871) (lf 136351925076026)) (node (lf 11879686315) (lf 14564368595) (lf 3457327) (lf 133056342933606)))) (node (node (node (lf 1335435) (lf 96768768688270) (lf 14430134471) (lf 3178821)) (node (lf 15944596496403) (lf 35737953558569) (lf 15101296800) (lf 86871619387416)) (node (lf 1279055281468424212) (lf 175926223011896) (lf 15906726061) (lf 16107462768)) (node (lf 56628540203047) (lf 1679437) (lf 942139) (lf 15435874371))) (node (node (lf 891803995751956615) (lf 32439284441139) (lf 136904298930391) (lf 3293523)) (node (lf 47832447049751) (lf 136902151184565) (lf 1892455) (lf 133051108442136)) (node (lf 19193389082) (lf 614467) (lf 64329148424243) (lf 133052584837166)) (node (lf 12416524455) (lf 113813011087502) (lf 3350935) (lf 131955220676686))) (node (node (lf 112161730035853) (lf 7852171315) (lf 14832787659) (lf 3342691)) (node (lf 7896026205551489900678) (lf 103916399648939) (lf 66528037642343) (lf 100066161770526)) (node (lf 123708011454623) (lf 1876181) (lf 16712114419) (lf 105565599039546)) (node (lf 102816082649227) (lf 14295916691) (lf 3473695) (lf 133055940280416))) (node (node (lf 3422724115) (lf 1499191) (lf 15101304989) (lf 3539313)) (node (lf 10671595675) (lf 106115557187757) (lf 7181459531) (lf 12214255651)) (node (lf 1859747) (lf 8486466154191170060422) (lf 1761463) (lf 117660629778496)) (node (lf 11879686285) (lf 14832836821) (lf 3326259) (lf 136355146301546)))) (node (node (node (lf 873787397950750854) (lf 132503030849709) (lf 1777753) (lf 3293509)) (node (lf 86321931657363) (lf 66524279136281) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 103914386186381) (lf 21475369016) (lf 8855504637150434525356) (lf 100067235512366)) (node (lf 127005338443943) (lf 14832738507) (lf 16443613373) (lf 16107044931))) (node (node (lf 2885902347) (lf 102816619602099) (lf 136903762043033) (lf 3490135)) (node (lf 118207768879251) (lf 136902151184537) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 88521357615247) (lf 1663171) (lf 16443662515) (lf 12214362166)) (node (lf 15637881001) (lf 794703) (lf 3547567) (lf 14362124374))) (node (node (lf 96217938911367) (lf 7852171285) (lf 14765670602) (lf 3506535)) (node (lf 119309428072601) (lf 103366643826858) (lf 136905372803303) (lf 13087522846)) (node (lf 123708011454617) (lf 47834057990151) (lf 16712114357) (lf 117660227125306)) (node (lf 6862972516324592599178) (lf 8929188018558074372242) (lf 3195173) (lf 15705350250))) (node (node (lf 82814444134824463330082835) (lf 1396146674501828630) (lf 15101305045) (lf 3252619)) (node (lf 10537361547) (lf 103916399599773) (lf 129207851638955) (lf 12886237248)) (node (lf 1482915) (lf 127557845983430) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 8707709976289488486540) (lf 14832803989) (lf 3473719) (lf 8707709976289488486540)))) (node (node (node (lf 2617434119) (lf 132504104607917) (lf 53332287348761) (lf 3342667)) (node (lf 1237015) (lf 106115288719541) (lf 8929278099347788546210) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 16175169768) (lf 13087653934)) (node (lf 127005875298439) (lf 1062970472097464460) (lf 16376496316) (lf 16643981379))) (node (node (lf 11476787339) (lf 102816619585683) (lf 136904298930377) (lf 3375457)) (node (lf 100615985488019) (lf 1531963) (lf 15638257863) (lf 123155772080156)) (node (lf 87971601793166) (lf 1646787) (lf 16309313715) (lf 123157516910646)) (node (lf 58827026571307) (lf 925793) (lf 3326229) (lf 131955757547606))) (node (node (lf 783713206178758790) (lf 16443154611) (lf 14094516378) (lf 3342697)) (node (lf 972878685320454294) (lf 102816283967642) (lf 136905372803241) (lf 10604027934)) (node (lf 1008911880453062808) (lf 127007486189767) (lf 2040039) (lf 126456320278586)) (node (lf 8633913991695749628042) (lf 5704933397) (lf 3326245) (lf 16242221170))) (node (node (lf 14161191059) (lf 12416639155) (lf 15101304989) (lf 3506553)) (node (lf 102815008776331) (lf 12953559221) (lf 1062978719843958954) (lf 14362001443)) (node (lf 1482925) (lf 129206509478091) (lf 1693419987324829752) (lf 136352327729216)) (node (lf 20267261990) (lf 48934106587159) (lf 3350935) (lf 20267261990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19423fbc3b50f65 0x1a2c2e546518d16 0x4b43fcc6010b97 0x1ff633e85e48ff7) (w 0x20060fd87ff8ca6 0x1f42401c03f0755 0x1802402c7c9099e 0x1fe418a48078d16)) (q (w 0x202e01f805e9013 0xc5c305c5b70c15 0x1822407c659101b 0x20462e883170b6a) (w 0x1814409c67d0cf5 0x205e18b8579102b 0x206633d867d0ccd 0x178240dc43506a1))) (q (q (w 0x172c33c481d8d16 0x19f4320481f8262 0x133c2bb48218cf6 0x20962e5863e9047) (w 0x15ea413c68b0cf1 0x18fa414c5b10cf6 0x194433c482b8d16 0x20be1df86e6905b)) (q (w 0x16c4418c605062d 0x1812419c57b0cf6 0x16cc32a48358cfa 0x178640385e08cab) (w 0x115a413c8270be1 0xd9c1d34837870a 0x20ee1df87ea9073 0x116c41ec03d0755)))) (q (q (q (w 0x16dc2e9483f870e 0x176433b86608ba7 0x74410945058a0a 0x19860c781fa8bb3) (w 0xb5a420c81d0cc9 0x19ac2e748438482 0xefc3b148458bce 0x7fa424c759108f)) (q (w 0x2e40a0484b831e 0x213e1df877a909b 0x21460b68243002d 0x9d2064c0c90285) (w 0x206428d48538526 0x211409748558afe 0x2166050813090af 0x167a42dc2590489))) (q (q (w 0x50242ec1e903d6 0x11b43b8485f829e 0x218e283851e90c3 0x21962368157091d) (w 0x4c2433c50709f1 0x21a618a87f98ff2 0x1242435c2ad0309 0xbec3a7486d8882)) (q (w 0x17409f486f860a 0x1e1c380801690e3 0x21d615480d890e7 0x182443bc6450c85) (w 0x1896335862490f3 0x189a335c2210651 0x21ee2f486278c8a 0x5a2d8c5b10be9))))) (q (q (q (q (w 0x17f243ec0f301ee 0x1bcc43e45fd8d12 0x5a43fc0f90ea6 0x5a37bc76b0dee) (w 0x5a381c7030f16 0x123a379c7530de6 0x110421d835108f6 0xd42441c4911103)) (q (w 0x221e23d888588ee 0xc0c2d181f1064d 0x21ae159886a9113 0x222e239837d08b5) (w 0x123a215c42b1035 0x16cc2f3481b88da 0x223630381ff0bcf 0x223e3d2805d0e49))) (q (q (w 0x224600880150211 0x224e07e8101002d 0x225619b833908ad 0x9e244bc68b0be1) (w 0x20542bd4899904e 0x227644b86009137 0x16d42fc489f84f2 0x228e2e882791143)) (q (w 0x229625584ad0b39 0x1734453c67d0c65 0x18c2455c4051153 0x22be33c88ad8d16) (w 0x9ea458c5b10b99 0x342450c5d11142 0x1bc400b48b38102 0x16dc2f546f18e72)))) (q (q (q (w 0xc9a2f5c1ff0b6f 0x1f0a45ac303042a 0x22de3b7873d0526 0x1d3245cc47306a1) (w 0x22ee39f873d083a 0x18c245ec5b50ba1 0xa4c3e84631900e 0x612403c73f0ee2)) (q (w 0x1c0439182ed0432 0x22fe0f687570f72 0x230607f8053027d 0x17a2461c8ab0255) (w 0x16d62e881ff0b6a 0x17463dc87010309 0xb5a380c60f0679 0x167a462c16b02da))) (q (q (w 0x21ac463c4ab095a 0x16bc2ef486b918a 0x21422c45af82e2 0x2316059813c8bbf) (w 0x79c16b48c981f6 0xb62465c2ef0646 0x21e418a48cd85e6 0x23460818142919f)) (q (w 0x234e39281cf0e05 0x83246ac0530ded 0x1440a148d783a2 0x23543b648d981fe) (w 0x236e0e884fc91ab 0xc8a46ec05d0285 0x14140b848df843a 0x238644683148a0b)))))) (q (q (q (q (q (w 0x4a2310c68b0c41 0xd741d6468b9162 0x23962e9812891c7 0x18d2473c6250b9d) (w 0x1ff42fa48e98caa 0xc9a3fec1ff0beb 0x272475c303043e 0x46e13383f70236)) (q (w 0x4c2476c33506dd 0x1b3439188ab9156 0x46e03c811a91df 0x1b02478c38708ad) (w 0x1d92479c75f05ca 0x4c247ac6c705ca 0x1c7c00b48f79022 0x1bf400b48f98dda))) (q (q (w 0x97404e46fd8f06 0x23f60e7820e91f7 0x23fe0ff88450261 0x24060c982190421) (w 0x1d7c37180e90d81 0xbb411b82d69207 0x241e1ba8526920b 0x1cc2484c5b30cd1)) (q (w 0x13f2485c723083a 0xeb2486c1e903e6 0x5fc15e490f86d6 0x223418b491182f2) (w 0xde41e0845e9227 0x245e3008316922b 0x210428d49198b72 0x246e0db85269083)))) (q (q (q (w 0xda448ec05b0759 0x24860a2813c923f 0xe9a491c1b30445 0x1052492c335066e) (w 0xdf41d289278856 0xe961e980b708be 0x24a61d3840f08bd 0x1faa495c3bf0f7d)) (q (w 0x1f9a496c3bf0a4a 0x1f02497c56b0ace 0x24c649787bb0aca 0xb62499c02b0759) (w 0xc4a49ac25904c2 0x17d410049378c02 0xb7c0f481da8beb 0x1a0c2d3493985b2))) (q (q (w 0x5c400185d51277 0x6fe0df81c3127b 0x15ea0e1c4cd0af1 0x10942bd493f8a92) (w 0x250e17082d89283 0xbb41f9c3f30139 0x251619280d901be 0x251e2af85610f75)) (q (w 0x25262ae85610f81 0x1fd44a5c5670f85 0x15a43e0494d9292 0x159c3a5494f8e7a) (w 0xc524a7c94f0ade 0xa4a8c1fd0bc2 0xeaa2d3c5a90b4e 0x79c19145a9870e))))) (q (q (q (q (w 0x254e0ef81db05de 0x9da4aac21d1255 0xeb24abc5b90be2 0x177c0a14959805a) (w 0x209c2bf45df81fa 0x16e449b482784f2 0x79c0ee45b98be2 0x256e4ac8212926f)) (q (w 0x24de10989370421 0xc4a48cc9190be1 0xb64300895d85c2 0x5a40b5821292bf) (w 0x1ac249bc93712c3 0x68a4b1c2910526 0xa4c38d41a382d2 0x40c22c49658e2e))) (q (q (w 0x21f402d81d692cf 0x15ea43ec03f01f2 0xa5c4a04969852e 0x25ae0c784b89283) (w 0x25b60b784a70939 0x14024b7c0590281 0x13ea4b8c043008a 0xe141d749738a06)) (q (w 0x24a61c2892892eb 0x14024bbc3b90f99 0xc5a4bcc03f0082 0xefc3d7497b8526) (w 0x25fe267857e92fb 0x181a4c0c50709f5 0x151c2ce45b38b66 0x261601682109307)))) (q (q (q (w 0x16ce18b85b30cd1 0x1682334c42b01bd 0x16724c3c54705c2 0xefc35649898a0e) (w 0x263614986d29317 0x13e24c7c5071255 0xa4c3d049918b36 0x157424e49938ed6)) (q (w 0x15b424e49958abe 0x11c445c49978ad2 0x1e924ccc4571173 0x21040fe499b92fa) (w 0x26761e9845e9083 0x21409e499f820a 0x268e1ae83a69343 0x26960bf855b10b9))) (q (q (w 0x9da4d3c3f10ab5 0x26ae18989a9913a 0x2844d6c68b04ed 0x2dc20a49af852e) (w 0x16824d8c0150856 0x140c4c149b384be 0x26964d281da9307 0x23c24dac10508b1)) (q (w 0xebc207835d1172 0x1672207c011070e 0x83a4dbc5a304d2 0x83a4dcc1eb03e2) (w 0x168c4ddc1e903da 0x6b410749b99372 0x6b401481a4937b 0x260a4dfc20f0426))))))) (q (q (q (q (q (q (w 0x104422f49c188c2 0x151c2cf49c38286 0xa5c0a586a0938b 0x115a4e3c26f116e) (w 0x16724e4c471079a 0x96c12249cb8a6a 0x27362b485a10a8a 0xc8a4e7c3eb07ad)) (q (w 0x140c2d149d18546 0x147a4eac2e113a7 0x20d418949d789b2 0x276608182de906b) (w 0x168a4edc3bf0fe1 0xce422f49dd87ea 0x1a0c31549df866e 0x12ca4f0c60f0c57))) (q (q (w 0x53c09e49e3899a 0x16402e88f893cb 0x1c8402b86fc93cf 0x4f401e80fd13ce) (w 0x16442649e98282 0xb7c0b58938909b 0x27ae17985a09273 0x122a4f6c361074d)) (q (w 0xa5c3bf49ef87ce 0xf9c1f4848a93e3 0x27d622a814293e7 0x117a4fbc3b90ef5) (w 0x19f432949f987a2 0x27ee23583508ca7 0xa5c26788990af1 0x27f61f783509133)))) (q (q (q (w 0x115a4ffc05d0755 0x16446a4a0188d6 0x3f40a148d58eda 0x28160bf822a9407) (w 0x147c29281b509cd 0x109c216835089cf 0x28260a4848e940f 0xd42505c43f06a1)) (q (w 0xe5c22c4a0d86e2 0x2846210857a941f 0x89e1148179044d 0x1992114ca070915) (w 0x74c1094a13912e 0x285e2f381fc942b 0x5a50cc05d075d 0x9da348c69d0d22))) (q (q (w 0x9841934a1b8b62 0x5fc1128a1d8652 0x24ec3074a1f82f6 0xc92307c33d0006) (w 0x216e42d824504b6 0x24ee11782311279 0xaf20b9c173002d 0x288619383250366)) (q (w 0x1242511c14f091d 0x28961a2834b0896 0xb6a513c24105bd 0xfc42ce4a2985de) (w 0x28b61f384569457 0x126a2fac5f504f5 0x233c243449b894e 0x19b6322866c919f))))) (q (q (q (q (w 0x1c84517c3b90e59 0x11cc1c0845a9463 0x28d60a688c89467 0x121a51bc385074d) (w 0x11b42d04a39883e 0x4b445484029477 0x28fe4128486947b 0x117a520c461025a)) (q (w 0xb440844a0f941e 0x28c0964a43810e 0x159c2b5849c948b 0x115c022838c893b) (w 0x22c40984a4788b2 0x14ec2ad4a4984ee 0x226c1894a4b84be 0x293608182d89137))) (q (q (w 0x1482527c4f705bd 0x5441924a518442 0x110421d835094a7 0x295e14e831694ab) (w 0xb5a505c4391415 0x4b252cc25f04d2 0x26f41094a5b81d2 0x20f6022883c937b)) (q (w 0xdfc52ec50d09f1 0x190e336864294bf 0x1402336c0ef027d 0x188c1d14a618716) (w 0x1c92319c6330cfa 0x22c413b4a63876e 0x100c45481309163 0x299e05788c294cb)))) (q (q (q (w 0xcf2534c1d5144d 0xc1419246198c32 0x294e1788a5294d7 0x121a536c0e30259) (w 0x122c3924a6f88c2 0x17c641585f094e3 0x29ce13b882b890e 0x220a53ac0530285)) (q (w 0xefc3964a7782ae 0x18de322863694f3 0x29ee1f883f50915 0x290253ec14d0921) (w 0x157438b890b015e 0x1c942b387230ad2 0x115c07186cd08d2 0x1c7c376845f1126))) (q (q (w 0x29061da87209127 0x1c6a2fdc60d0bf5 0x21c2a24a7f94ae 0x5c238855108b2) (w 0x1bb444984f10716 0x9c1d348938e3e 0xedc5384a818756 0xfd422b83850e42)) (q (w 0x55c1924a8387e2 0x15fc41a867a950b 0x20d620b848a8cf7 0x299c36681031399) (w 0x11a422c80e3106a 0x1bb439683b50e4a 0x1c841aa85690e2e 0xc8a376c5670e46)))))) (q (q (q (q (q (w 0x141c37649cd8442 0x2a0c4e484f1070a 0x15943948893000e 0xe9c540836e8ddb) (w 0x224e412812e86df 0x27261ce839908ad 0x1c9c38f86ed06a2 0x1cb41df87248ddb)) (q (w 0x2a1e057812c9507 0x19ca544c39d0915 0xcf42a686170c7a 0x2a361e683509517) (w 0x100a547c4cf0965 0x2a32548c641114e 0x184c19e4a938a12 0xa5c0ab86928c27))) (q (q (w 0x29c254ac71712ca 0xd441f383e914f2 0x1bb438f87270a1a 0x1c7c39386ed1526) (w 0x29c62a7859c8ddb 0x290438f837f06dd 0x28061c08a009483 0x1a4a520ca410e59)) (q (w 0x185c19e4a938146 0x2a5e0a784908c2f 0xcf254cc9650625 0x117a4f0c3c913c2) (w 0x2bc13b4a9b820e 0x2a7e0268122953b 0x1cb254cca990e35 0x11c42ce472d89ce)))) (q (q (q (w 0x2a8e23b859c9543 0x1bb45514aa58aa2 0x123c1f784909547 0x2a0e5518a82954f) (w 0x2a0a178c2f105b1 0x1574376872709ce 0x2a8e041813c9507 0xd42554c8870b39)) (q (w 0x1c7c5418aab9402 0x139c5204aad8e4e 0x2a0c1a88aad0e4a 0x159c376871f0e4e) (w 0x29ec5554a418aba 0x29ee520871f0e4e 0x1cb41da83850e41 0x14cc27c8a7b0e4a))) (q (q (w 0x157437687271482 0xb3c0f481d68e5b 0x1cb62b2872c9483 0xb7a26bc4d70a3d) (w 0xa4418b4a7b81c6 0x25b619d896c9507 0x126a47dc07d11f5 0x5b4124449b82de)) (q (w 0x6860b481a08493 0x127a2adc4ad0ab5 0xcd41b6449f82de 0x91e0b6824686db) (w 0x7620ebc16b03ad 0x5ac0ee41d982d6 0x76e0b581da83bb 0x6921ebc33907ad))))) (q (q (q (q (w 0x5b412541a582d2 0x9160b682448497 0x145a0efc16b03bd 0xcdc1c645178956) (w 0x139625484e4871b 0x273a4f3c05313cd 0x12b44d349cf8672 0x26560b78994934f)) (q (w 0x292a4cbc16f132d 0x5bc24e4a4b895a 0x29060b68a40893b 0x1532268c4a309a1) (w 0xcbc1bd454d894a 0x134e25184d286f7 0x8d226ac4a309a9 0xcc41e4423582ca))) (q (q (w 0xf1e19883c68793 0x125a1adc32d06b5 0x14450a416782ce 0x21ae179886a892f) (w 0x254a4e3c9c70f85 0x25844df495382d6 0x216e0b6885a92c3 0x6fa43ec16b10f9)) (q (w 0x277c1d241bf82c6 0x26960b589a4874b 0xa2d5c5ab0005 0x16f403b40038b5a) (w 0x16b62ea817080ef 0x5c22dec5d702e1 0x17740b845d58bb6 0x175e308833c82e3)))) (q (q (q (w 0x164a19ec6150679 0x1a242e445938d0e 0x1de34480768b93 0x17122e1c67d0b85) (w 0x18342e345c58c8a 0x176e34186488b8f 0x16f22eec6830c35 0x1a142eb45bd8d0a)) (q (w 0x183633b86128baf 0x1752308c6630c95 0x198c19e45d58cc6 0x170631e85c0867b) (w 0x18ba309c63d0c39 0x18f42d546158c7a 0x185e31e86168b57 0x17ba2dfc5ff0b7d))) (q (q (w 0x17fc00145ef8bfe 0x5a60b480168007 0x5a0bbc177002d 0x5ac00b416f82de) (w 0x5b60b6801682d7 0x5a0bac175002d 0x1b2c00b45ff8df2 0x187638380168c37)) (q (w 0x5a317c713002d 0x1c5400b463d8e1e 0x5e38580168c8b 0x612004c0090309) (w 0x4c0c2400f801e 0x61637d81848027 0x59e250833302cd 0x127a250c33b0935)))))))) (q (q (q (q (q (q (q (w 0xcec4ca449f894e 0x192e19d89968c93 0x1272331c3eb1495 0xcec0b7449d8676) (w 0x17fe19585fe82df 0x186a0c2c78d0309 0x1e4430e461b8dae 0x18be3ce862e8c3b)) (q (w 0x191231ec7990c79 0x1e5400b46458f42 0x1c7c546872c802f 0x106c30b46778e4e) (w 0x1a0e1c084f88cfb 0x1cb437686770a7a 0x3c004816c8cef 0x1a1e17283128d0b))) (q (q (w 0x29fa344c0a11491 0x10c0ed46cb829e 0x3404489388ddb 0x15ec45784028df3) (w 0x1c1e2c887188df7 0x1c6c385c2f31475 0x18e42fd82770522 0x90438b80a50806)) (q (w 0x28c098470f845a 0x1c561be836e8e27 0x181452286cb0d99 0x9dc2fc85b1117a) (w 0x1a4c2a280a5045a 0x122c54a843b07e2 0x159c391849b154e 0x38c33b855d0e62)))) (q (q (q (w 0xd4423483cd08b2 0x15a438b871f0e4e 0x1c6e28884e68d97 0x53436680af11dd) (w 0x1c8420b844b06aa 0x11ac38a848f0916 0x1c5c39186cb0696 0x1c7c2b485670aba)) (q (w 0x2bc52446cb8e52 0xe8c473812e8e53 0x1e3609786cc8e5b 0x239e2d081f30a2d) (w 0xa477c0ed05b1 0x265609880ad0152 0x48403c82670135 0x193a08ec13d023a))) (q (q (w 0xfc0ed49978006 0x28562e5812e937f 0x20542bf4a4b8c02 0x2a362668815862e) (w 0x15943654aa78a3e 0x2aae17985a28d97 0x1162556c0af11ed 0x291420180e30782)) (q (w 0x2ac60518a3c955f 0x1bea559c3d513cd 0x1c9c44246fb814a 0x2ad624588858e3e) (w 0x13e255bc631062d 0xfac2d04ab98a06 0x2af611989ac9577 0x5a255fc0a50805))))) (q (q (q (q (w 0xa5c37d4ac1804a 0x2576305895c8df7 0x2992561c6170cb9 0x15ea562c4210146) (w 0x19e4563c313130e 0x18e4456860b1593 0x2b3632d84d09597 0x20a2567c3551185)) (q (w 0x291455885cd0a56 0x20f454088f89053 0x14bc2bd4ad188aa 0x1634395452f84ee) (w 0x28c456ac83715a7 0x1c7c4c48a469463 0x2b663008a5695af 0x2b5456b4adb8b96))) (q (q (w 0x2ad41f383f11462 0x221438f872706a2 0x4ba442c6cb0e5e 0x7b41124a3181d2) (w 0x23e255ac329064a 0xc9a56ac10101fa 0x167256bc21f05de 0x2b762aa88e791ce)) (q (w 0x2b7e1bc80e308b5 0x115a570c5550b39 0x1482571c3c106f2 0x9a42d14ae58a16) (w 0x168c134855a95cf 0x120c1a84ae98b3a 0x7b42d144818902 0x28ae1f78a2a8907)))) (q (q (q (w 0x175c5664aeb95d2 0x2b361b9851e8baf 0x15321abc3570745 0x94e2bb857f04a6) (w 0x100420280730791 0x2bb61cc838c80e7 0x119e306863b08cd 0x197a306c5090d05)) (q (w 0x21e4243463b8b5e 0x1144574465f8626 0x2bbe1c5845a8d07 0x14ac4114af1820e) (w 0x2bd612f855a95e7 0x38c0818a870d99 0x2be622982d895ef 0xb6a57dc2d10b41))) (q (q (w 0x14ec16c4afd85e6 0x11c1c64aff8b42 0x2c0e05781309603 0x13ea548ca91090d) (w 0x3e416c4b058a66 0xb841798a98960f 0x139c270851e9533 0x2c2e12d82469613)) (q (w 0x2c3e16f8b0d85b6 0x9da588c37510c5 0x3d416d4b138a5a 0x116c04483d6962b) (w 0x11ac1c08a01162f 0xd542004b198696 0x1be604586f89637 0x13cc2a24b1d87ae)))))) (q (q (q (q (q (w 0x46c0704b1f88a2 0x122a08dc32501be 0x2c442484b21885a 0x2ba42868ad29647) (w 0x2ba2592c34b0e5e 0x2c944424b278a22 0x116a442c3b70e4a 0x340448b25871a)) (q (w 0x28ba594ca4707ae 0x1c7c5748b290a0e 0x22141a383450742 0xedc39288851642) (w 0x22161db872508da 0x105c2208a930805 0x133c14e88149527 0x38403c809c9657))) (q (q (w 0x261c189407981be 0xf0429d870e930f 0x116c58082de8e1f 0xbcc53f4b018206) (w 0x182c1c6804705ba 0x2a4c071863908b6 0x1c3c58086cd1562 0x164438c8a470782)) (q (w 0x2c4439186930e56 0x122c20b842d0882 0xd1439883a10e3e 0xedc39288850d96) (w 0xedc392846d145e 0x2216288859c8e1f 0xd42517c3550745 0xd42214c4330852)))) (q (q (q (w 0x147a222c445087a 0x2c5c22b4a7f8a12 0x2c0607984589527 0x168a58bc38114b9) (w 0x1682596c50f05f2 0x91a597c55705ea 0x2cc616b82db010e 0x298c599c46d0915)) (q (w 0x10bc58c8ad2966b 0x1c7c5318b351416 0x298e397870f0e4e 0x168a59ac1b30a4d) (w 0x88a59bc50f0612 0x7cc2d04b3983ce 0x2cf640686469677 0x121a59fc0a10259))) (q (q (w 0x40c16d4b41967a 0x2d16289859e9687 0x298a5a3c2ef0645 0xe9a387c70f0aba) (w 0xdc41b7437f86fe 0xf9c41b4a63874e 0x2d2e1c28a629693 0x2a4a4f3c9e70f19)) (q (w 0x2b543c64b4d86fa 0x10041e0845f01c6 0x1e361d38a8106a6 0x167a56ac1eb03ad) (w 0xfac41b4b4f8a1e 0x107c55f4b5187ea 0x2b7656e8350957f 0xd425a9c34b1699))))) (q (q (q (q (w 0x2652570c8b915c2 0xb624cac12f01ce 0x41422f808b0b36 0xfc47c8a9303ae) (w 0xdbc1d58a81068e 0x140427c81eb0e3e 0x157c3878721070a 0x2d5639386490ac2)) (q (w 0x2d545abcad30e5d 0x1004010835a96ab 0x14345744b598806 0x200c2804b5b86a2) (w 0x111a5afc38916bb 0x2d862838b111456 0x20e25a4c3ef1691 0x198c2d24b63870a))) (q (q (w 0x75c4cf88f88b4b 0x14040f58b5f1502 0x2b4247cc38509f2 0x20dc22d899f8112) (w 0x20842434ad1870a 0x1c3c47c87209043 0xb5a393c727093a 0x1c9c56948f985e6)) (q (w 0x38c09747278e5e 0x242c3c6872296cb 0xe143928b550e4e 0x1c84397858d0e56) (w 0x22b432385d30e1e 0xbcc1924b678c7e 0x242c5b3848696d3 0x1c9e3928b550e4e)))) (q (q (q (w 0x146a5aac4bb10c5 0xe5c4fe4b67899a 0x2dae23a85a093fb 0xe9a5b6c08708b1) (w 0xe241d54b6f86e6 0xf54082845e96e3 0x2dd61cc851e96e7 0x141c5888a2b06a1)) (q (w 0xd141a5844696ef 0x2dee12d824496f3 0xb7a5bec4db14a1 0x2b3451b4b7f8486) (w 0x116233bc5070cee 0x16842a28b8185a2 0x76a5c1c551079a 0xb6416d853710ba))) (q (q (w 0xe1c54c8af7170b 0x174c45687190f1a 0x191c31f85910c16 0x1c8c2b48717090e) (w 0x157439885671216 0x1c8453c86770e56 0x19de39287270e1e 0x2b42393c6170ce5)) (q (w 0x1c3c390867708c2 0x29e61e784588f1b 0x2c9a57bc3d51601 0xb9418a4b018696) (w 0x4bc07e86cc964f 0x2b4a4f3c0e313ce 0x682569c72f0f1a 0xd2c28b41a1835a))))))) (q (q (q (q (q (q (w 0x95612a8578970f 0x2b4a5c4c56715a5 0xb445bd4b8b8aca 0x2dee22c8545010e) (w 0xe1c0ed82df0e0d 0x2dec2a0899f08b6 0x1c3c390872b0ad2 0x11842ce85a103e6)) (q (w 0x1e3438f849b0cee 0x207a4cfcb8b15a6 0x254c47c481f815e 0x207c2bd828912ca) (w 0x164438c81030d9a 0x14dc38b88f108b2 0x19dc23085690a6a 0x1e34395870f0e42))) (q (q (w 0x1cc42a38b890e46 0x19de569899f0a9e 0x242a38cc3610759 0x2b4c5c486770aba) (w 0x214416c46778e4a 0x28c56d81308f1b 0x254e2358b4c9217 0x282c217846b1525)) (q (w 0x267e4438b5a92cb 0x2052569c8871601 0x2b445ab4adb8842 0x1c3c390867708da) (w 0x2d5e2a38a3a969b 0x204c300857b1532 0x1b3254cc5cd0b96 0x279c09884591566)))) (q (q (q (w 0x1c5c54a80a51532 0x1cc424784170ad2 0x1a4c21f842d0e46 0x1b2c1b883ad0882) (w 0x19dc236848b169a 0x1cac383870f0e42 0x1c8433b846d15a2 0x154c2d0443f8e1e)) (q (w 0x1a4e2a9859e8cef 0x1b2e1a8839d0a3d 0x147a366c08b07ad 0x1626288859d0b12) (w 0x167a383c2650649 0x5fc112470f83e2 0x59c259471782f6 0x26c21a83d68e43))) (q (q (w 0xe6c026409b86a2 0x10d61db873a8737 0xefc39f47318e7e 0x2a561df874893cf) (w 0x1cea54cc1cf05b5 0xee43a44ab3876a 0x2d360dd81fc95a3 0x1cfa5adc3b90e75)) (q (w 0x279c3a44b7b876e 0x2e2e1da87489713 0xb7a5c6c29d0e99 0x75416f4b8f83a2) (w 0x109414e865e9723 0x2e562f081fc9727 0xd425cbc809025d 0x117a23cc47d08f2))))) (q (q (q (q (w 0x96c16f4b998206 0x3c3784b9b85b6 0xb6a5cec7430026 0x81c0d04b9f81f2) (w 0x245ce41a1804a 0x2e8652a8158973b 0x3625d1c1d105b5 0x2cc0a14ba582ba)) (q (w 0x1541d74ba781fa 0x26f40d282129753 0x2eb601682129757 0x115a4fdc3ef13f5) (w 0x16825d7c45b0112 0x28c4554bb1860e 0x2ece02e83ac9157 0x2ed624d85450ae1))) (q (q (w 0xb5a5dbc6210745 0xb45d94bb9847a 0x3fc07d86f09777 0x11241a3844c977b) (w 0x94e39382528893 0x3e417d8aff08b1 0x1d0c5ce444d88ea 0x2e7615983288e4f)) (q (w 0x2efe17e82ad0649 0x28325e0c24305b1 0xe5e1d583ad072e 0x205217ec2fd0649) (w 0x13240d24815899e 0x15fc41684b6941b 0x7c42d1482d899e 0x104c0664bc383da)))) (q (q (q (w 0x6c40d244138056 0x2f160a789e68363 0xb5a5e3c1970419 0xd425e4c2db010e) (w 0x156a5e5c88b06be 0x15325e6c53507d6 0x14925e7c24f0ce6 0x2f4e0eb8bd1843a)) (q (w 0x2f5637383bf0db9 0x11625ebc05f0755 0x97c1234bd99172 0x20c011816c97b7) (w 0x2f7e10b852497bb 0x12e42f5c5eb0cb1 0x280a5f1c18f17c3 0xa444d54a038182))) (q (q (w 0x227e44f831697cb 0x24da5f3c08302d9 0x227a5f4c2130086 0xee43d2489f8522) (w 0x2fb60f1893c97d7 0x84a5f7c1cf161d 0x28625f8c16b02d2 0x13e25f9c335066e)) (q (w 0x9ea56ac50115aa 0x11d435e47fd8ffa 0x2fde23a812097eb 0x24f25fcc3850a01) (w 0x7ea0c5c1910316 0x87c5a341918bc2 0x24f61df863c8bc3 0x50a5fdc3d708bd)))))) (q (q (q (q (q (w 0x116a5fec0fd010a 0x116a5ffc0ef08ea 0x300654d83d707d2 0x300e002800d0199) (w 0xf5a602c1f10a2d 0x63c3e44c0787d2 0xd441e68bd89813 0x11c455d8bd89817)) (q (w 0x243a55dc9df068e 0x14542d1490f80b2 0x92612d8248981b 0x147a607c37111d9) (w 0xe642804c1189ba 0xee43aa4c1389f6 0x305e1da876c982b 0xedc3e64c198ee2))) (q (q (w 0x30761da877a9837 0x21a2604cc090e7d 0x2bc47f4c1f815e 0x22aa611c18f1843) (w 0x2bc2014c2586aa 0xe04235845a984f 0x30a61da87b488d7 0xed439f4c2b8f7e)) (q (w 0x30be39d8749185b 0x1aea618c3b50fc9 0x1aee3aa86d901d2 0x1d8c37380e90d89) (w 0x309c4548a869867 0x142e28584fa986b 0x1b6461bc3b50db9 0x30643bd4c398dce)))) (q (q (q (w 0x1dec1df87709833 0x1b9c1da86d89877 0x1ebc51787e4987b 0x31061da87a2987f) (w 0x18ba621c7290db9 0x31163ef800f0012 0x311e10c82150011 0x312610c82150d09)) (q (w 0x1d7400780090de5 0x2e402b81409897 0x231607e88c4989b 0x832627c3b90ec5) (w 0x3c004816b02d2 0xed431e4c51830a 0x83401e8ac098a7 0x2e2c39d4ac1841e))) (q (q (w 0x31561db87549717 0xb6a625c0131895 0xed43aa4c5781fe 0x316e5e48ac098b3) (w 0xb6a628c01318a1 0x31760e28c5b98b6 0x186a62fc3b90db1 0x4c3708009001e)) (q (w 0xfd42ad4c618dc2 0x31962d18c638b3e 0x1bda633cc5f0dcd 0x73c0048c698026) (w 0x31a2635c775038a 0x31a63ba8009001e 0x1052636c3b70ee1 0x3ec0a14c6f87a6))))) (q (q (q (q (w 0xedc3b64c718166 0x15ea63ac77118e7 0x10743b748219042 0x3ec07f86f698ef) (w 0x31ee045845e98f3 0x9fc27d81f305ad 0x1dba63ec1cb0c96 0x159c63fc77706aa)) (q (w 0x98416b4c818aca 0x6cc0d7820c9907 0x143c6318b2c990b 0xbe45984c6385f2) (w 0x283c02e838c990f 0x27742ad4c8988be 0x322e42e81eb13bb 0x1d6259dcb3b0b39))) (q (q (w 0x71c49b4c5598aa 0xefc3ed4c8d8426 0x32461db87b0991f 0x2f7a649c3b90fe5) (w 0x143c27d4c958a26 0x7144dd82da992f 0x320e12c8c829933 0x5024bec3b712f9)) (q (w 0x30543b14c9b829a 0x327610e8ad0982b 0x15fa64fc5070a41 0xe32650c48d082e) (w 0x50a507c45f141e 0x32960638ca380ae 0x5ac1e98c891405 0x73c08189df194a)))) (q (q (q (w 0x32443e74a0383a2 0x329e1db87ca9913 0x1e2a654c83b0f95 0x32ae3c1814f076e) (w 0x25de4cd897d12ed 0x50a4cdc399140d 0x91c16c4cad804e 0x2f9c0318142995f)) (q (w 0x32b60638cac9963 0x1eca657c935195d 0xefc3f94cb3876e 0x4fc01f82da996b) (w 0x91c16f4cb781fe 0x4fc5ee82d89973 0x32ee2a7859e97bb 0x3625eeccb717b9))) (q (q (w 0x32de05c80df07e6 0x1a7a65ec2ed0649 0xe7428b4cbf8772 0x16842cf81d11983) (w 0x331617a82d69987 0x2ed2663c1d10a01 0xee43f54bb58aca 0x332e1db87829993)) (q (w 0x268600689a1141d 0x126a666c3b70f59 0x2f242a281d10aca 0x126e00a8bc10112) (w 0x2f062cf8cc10b41 0x842660c4510a89 0x3182667c0230052 0x116a668c21b042e))))))))) (q (q (q (q (q (q (q (q (w 0x772669c38b01ee 0x321466ac211007e 0x335e0d981af02f2 0x2e7a66cc4cf0a35) (w 0xbcc1914b9f85f6 0x141c573898899b7 0x116022810895cf 0x33762ab82f50b3d)) (q (w 0x22e266fc6ed1269 0x1ba2670c52709ba 0x141c372855d0b1a 0xedc36c4ce399ba) (w 0x339e2c686e499cb 0x157437484df10c6 0x33ae15a8cda99d3 0x149a676c4df0a4d))) (q (q (w 0x88466d4cef8436 0x339e67386e899e3 0x338e6718ce918c1 0x1574674c58f0dd1) (w 0x1682671cce30da2 0x141c2cf4cf39172 0x33de07c845899eb 0x1bea67cc3b90dcd)) (q (w 0x108434b46fb8842 0x108434a4cfb8ece 0x10843224cfd8e9a 0x108435146918d22) (w 0x107c3e84cff883a 0x1a82680ccff0d62 0xca2681c7b5084a 0x1f0a682c2190546)))) (q (q (q (w 0x1f42683cd011a06 0x107c3554d099966 0xc0c1914d0b8f96 0xfc1064d0d842a) (w 0x15bc63b877e9a1f 0x343c1084c778ac6 0x344652a84909a1f 0x344e110821f18c1)) (q (w 0xe9a68ac5650dd1 0x8cc3fe49fd93fa 0x1fb43b0818f014a 0x157457e87e30e8e) (w 0x76c395855f0ac6 0x32a4293821f043a 0x114c1c383750d56 0x1e543eb83a713fa))) (q (q (w 0xdd624484490f7a 0x12241ba847502bd 0x1cae02888fc86eb 0xb6416d81cf17cd) (w 0x23f623084588ffb 0x168a4fec1d114b1 0x11bc2474ca98a1a 0x2f5e5408bd69a2f)) (q (w 0x47c09280390099 0x47e2ac83508073 0x27ea092c0ef17ed 0xcec24f49fb885a) (w 0x19262538648893f 0x1272325c4a70c95 0xec1cd449d894e 0x2efe0a88bbe8737))))) (q (q (q (q (w 0x340a506c02d1419 0x15445504bf799fe 0x1a1600986849543 0x31f25e7c52d179d) (w 0x5fc6314c7d8302 0x33fe44a8a4698c7 0x2f2a1cbc3ef072d 0xd3c55d4bcb866a)) (q (w 0x32de0bd8cb69577 0x1c524d0c0fd1341 0x11c45c14715868a 0x62e0b0818a9707) (w 0x2592594c8951651 0x1403349658872 0x1c067406580ca 0x61434240678196))) (q (q (w 0x33e121849a8197 0x32da24dc00d17dd 0x7ac28b4685800e 0x32de4888b4697df) (w 0x312a57ac53715e9 0xa40a04c4b8eba 0x34661c283aa9a07 0xc8a68dc9110645)) (q (w 0x77268ec29f05fe 0x347e1068d0f03d6 0x3144690c29f0645 0x34961aa84b69a47) (w 0x349e25484ab0a41 0x8c14385690491 0x11c1d54249800e 0x34ae1dc87aa9a53)))) (q (q (q (w 0x2faa696c3b90f65 0x11c0eb4d2f92fa 0x29aa698c4fb09f2 0xc6c2cf4a6b828e) (w 0x134e31d84d28637 0x2fc231dc0590e31 0x186a699c0bf018a 0x24ca69ac05b00aa)) (q (w 0xc2c2d04d3780b6 0x34ee0098bf09a73 0x2400780130c89 0x114c27c4d3d8fc2) (w 0x2a026a0c5071a7f 0x144c2924d43870a 0x351e089815a9a8b 0xb626a4c08105b1))) (q (q (w 0x5fc4828d4b8dda 0x339436e4d4d85da 0x353e2368aaa99cb 0x27426a8c5071555) (w 0x141c29249d18442 0x355628985a29aa7 0x2d126abc4e10a4d 0x168a6acc51313ba)) (q (w 0x11f45034d5b88da 0x12e02581f69abb 0xb5a0fbcbc90c89 0x1ec213ec20b04fa) (w 0x35863f88d5f8772 0x24007801302dd 0x8dc0654d63894e 0x359e00981689acb)))))) (q (q (q (q (q (w 0xbb448282030645 0x16c4c283ae8407 0x327664e873a930b 0xc8a6b4c08b05b1) (w 0x1cf26b5c2b50432 0x2dbc2724d6d99fa 0x298c19a83a689cb 0x2dbe267857894c7)) (q (w 0x31ee0828c7b05b1 0xea26b7c1d118b5 0x16c4ad44c7898e 0x39c07280029ae3) (w 0x35d607c845a9ae7 0x2a6a6bbc199050d 0x41416f4a9b8716 0x35ee225848a9af3))) (q (q (w 0x2f046328b870ab5 0x351e6a38324970f 0x84a6bec15b0649 0x20416f4d7f8336) (w 0x360e4bc85d89b03 0x36165c381f118c9 0x2b0247ec3c111f9 0xd5436c4d87820a)) (q (w 0x55c08d848c9b13 0xacc0ab83288237 0x1664244858a9b17 0x108405288269b1b) (w 0x8cc13b4827852e 0x320c6428d629b1f 0x364e17a82d89b23 0x5a6cac88d0621)))) (q (q (q (w 0x1f5c009800f0012 0x4c004816a9b2f 0x366e0ca820c9b33 0x63c39d4d9d8442) (w 0xd545f04d9f8f56 0x21cc0c786fd092a 0x158430e83a70c5e 0x158c2af86f10aba)) (q (w 0xcd400585070f2a 0x1c7c19b80150022 0x1ffc25a44958b3e 0x16446cb471f83fe) (w 0x26413687ff9896 0x16343b2424b8496 0x283c1bac3750b22 0x3f4006826d00fe))) (q (q (w 0x2f841ba8cb097c3 0x1c006801301fa 0x2fea125c3ef0496 0x40c0ed800d008e) (w 0xdc40ad824b1686 0x1f3a125c3ef06a2 0x92a1bac58d090e 0x111450585a108ea)) (q (w 0x162c2ae85610ac6 0x12ac28385110a3a 0x237c19284950b3e 0x92e191821f139a) (w 0x5ac4c0858d1b2d 0x4c0078009188a 0x153c2ab8d63030a 0x87c4e6824b095a))))) (q (q (q (q (w 0x163c625424b8646 0x273662282f3092b 0xbfc17983030929 0x12a4255851e892b) (w 0xbfc2ae89cc8953 0x4a4e6c24b0606 0xbfc18189cd0952 0x884676424b8496)) (q (w 0x2b0c26a424b8496 0xb5c2c88c4a89ab 0x614622816b092a 0x32c00980091b2e) (w 0x12ac2838513001e 0x157412582b5055e 0x125418d8520892b 0x92e12585870b0a))) (q (q (w 0x283a18dc2f30b3d 0x77c02544958116 0x163c2c687608097 0x2bc05086a08b0f) (w 0x4c0048702939b 0x7741074ac3801e 0x1d5a5f0c005004a 0x2fee34b86d10146)) (q (w 0x273434a80a30e79 0x2b0e3e38ac29b43 0x31126d1c2ff0649 0x63c47f4c458026) (w 0x1d340c787e89b4b 0x1d5c05787329b4f 0x122a6d4c5670ad2 0x2bc13c4dab88fe)))) (q (q (q (w 0x36be0748b3e9b5b 0x325a2d9c5b319b1 0xd543964c978396 0x36ce0dd81fa9b63) (w 0x9ea6dac2910625 0x5aa6dbc0710462 0x173a6dcc0b7017a 0x17bc33a4dbb942e)) (q (w 0x19d65b586bc8bdf 0x26a614889a91505 0x2a5e5d98371152d 0x2af639e8da11579) (w 0x4fa6dec1950421 0xefc3da4dbf829e 0x2f765ee813c9b83 0x1efa6e1c8b70625))) (q (q (w 0xa342d74dc59b82 0x212c3dd4dc7852a 0x372e0dd89509b93 0x1b6a6e6c3d51369) (w 0x1541074dcf825e 0x374e1c28bae9ba3 0x117a6eac05710e5 0x13de1ea854509ee)) (q (w 0x375e10d82170ba1 0x13f26ecc4431b81 0x37762848ddb8702 0x25ca6efc05d1a31) (w 0xedc3da49738926 0x378e15985d09bc3 0x2efc19383290602 0x554247430182a2))))))) (q (q (q (q (q (q (w 0x3a435e8de588de 0x289413180389bcf 0x55c688403985fa 0x25564aa87b485fb) (w 0x2efc10c82150ba1 0xd2c4a943018602 0x28961dc87a292a7 0x96c12e839b0245)) (q (w 0x22da5dfc24502fe 0x13642934d118aba 0x1a846d08be49bd3 0x9642e84be58e7a) (w 0xc9c1928219042a 0x96c12c88de9bd7 0xc1c18485d09bdb 0x37c618a876e9bdf))) (q (q (w 0x24aa6f9c4db193d 0x2daa6facdef0436 0x85c10d85d10aa6 0x37e66fa892b1bef) (w 0x1f0c45b85470385 0x37ee538859d0a42 0x141c6fec5910f79 0x24ac3ab8dfb1bff)) (q (w 0x4646f886051026 0x37fc2d14df185c2 0xd446ab85d09c03 0x168c2a885530a22) (w 0x11d43c387b90b42 0x1ed46fc8df11a8a 0x54c3da892b02a6 0xefc44187b49be3)))) (q (q (q (w 0x1efc6fcc7870f72 0x37be6f7821b1c07 0x37be6f78df71c05 0x14926fbca550919) (w 0x14926ffc7571bfe 0x133c4984e038b36 0x181440985791c0b 0x151c3e188b70626)) (q (w 0x1dbc294859d14e2 0x37de2868df694e3 0xefc3da85910f7a 0x1d5c3c387b914e2) (w 0x37bc6ff87bf05c2 0x342538c4751be2 0x2f8406f80e1012e 0x174468f8cd7120e))) (q (q (w 0x154c288850706a2 0x35142d085a30aa2 0x149a04bc7b90f0e 0x347c5f08de90362) (w 0x25c24085250a0e 0x25e3c387b91a8a 0x37f43c387b91bed 0x11d43ab85a31b8a)) (q (w 0x37c46f78a71012e 0x12065738dfc812f 0xc5430085cb1b9d 0x1af4074876f05ca) (w 0x25e3ab86db012e 0x3a4538c2e5172d 0x37be4c48dfc9bd3 0x165c2924df18eae))))) (q (q (q (q (w 0x37fe52a848a9bef 0x6c26f8cdf71be1 0x37d43da4e07804a 0x153c4a087c29beb) (w 0x37d66fa85a10a8e 0x133c2bc89830a35 0x38263fd830e9307 0x4b2705ce011b89)) (q (w 0x18045f285cb0592 0xa4436d8da10626 0x286a5f2c73d0d42 0x286e09685cd0582) (w 0x1cf41488be5058a 0x25c35086db1b42 0xd4204bc7570ede 0x38362888be59aae))) (q (q (w 0x1efa707c153091d 0x163c3e04e119c02 0xae426f858a9c27 0x385e70987569c2b) (w 0x384a70cc5130ba1 0x26ca04bc757012e 0x10443949b384b6 0x2ffc462866d189a)) (q (w 0x1ed2336c097028a 0x18144098a091bea 0x37d635082910626 0x15fc4c484cf0f7d) (w 0x24c44a68d070a6a 0x1ef4077855d08b2 0x204c50487c10b22 0x1a8414883130c0a)))) (q (q (q (w 0x1cf43ab82330cda 0x25a119c0970ede 0x1dbc39e866d1bea 0x8426fac7571c26) (w 0x1ef424b8af71baa 0x1d5c13a81870b22 0x225c6fa8e130e7a 0x1a8414883130c02)) (q (w 0x1cf43ab82330cda 0x1ef2119c0970ede 0x28243da8591131e 0xb8404b87570b46) (w 0x37bc11542338466 0x7b4185817b04d2 0x382c24bc7570466 0x19b63ab8097029a))) (q (q (w 0x17444c7c21b0f7d 0x168c2a981f11bf2 0x163c3e084970b42 0x263a336c7570cda) (w 0x7c43e185d119b2 0x1eec2a785530a06 0x384c2b285a10b46 0xc3c3038909092e)) (q (w 0x19b4350873d0522 0x1d5c11986bd05ca 0x1204185430f8ede 0x8cc1df87bf192a) (w 0x25c0a687b50eae 0xc2c0bd81a48903 0x141c0f98d1f17c2 0xc3e18782331bf6)))))) (q (q (q (q (q (w 0x260c24bc55d0f85 0x15943dd830f0f7e 0x181c48486051026 0x120435082910626) (w 0x8cc35e82e50e7a 0x1d5c709876f0eae 0x15743058dc28903 0x1af4172830f0d02)) (q (w 0x15943b787570466 0x204c6508dc0861f 0x22dc26783130c0a 0xc3c3df855d0f86) (w 0x1af417285650f76 0x12043b787570466 0x3842187c7571c26 0x18144098579099e))) (q (q (w 0x153c3e188b70626 0x15942d087bb0a8e 0x1d5c11986bd05ca 0x1d5c709830f0ede) (w 0xc3e2a785a08467 0x2ecc56684bf09cd 0x1ed41db851f0f46 0x163c4a444818f72)) (q (w 0x84c0238936897f 0x1742408a0d0a0e 0x25c3da83b70f46 0x1745d983ab097e) (w 0x25c10d83b70f46 0x1ed449587570f6a 0x6c204bc23308da 0x347c2938be10982)))) (q (q (q (w 0x1efc29285070a26 0x11b404b87b5077e 0x55401c40978466 0x55c55e40398602) (w 0x154c13287c1064a 0x6c617f85a105fe 0xa5c19281570d41 0x3a40d842338512)) (q (w 0x255411980390d7a 0x8642e882ff0db6 0xe639e87c3042a 0xe20d8c2ad1509) (w 0x1e8a01cc95508da 0x221c3df83b9152e 0xe44aa814f091e 0x1d5c3c387b9043a))) (q (q (w 0x9942d04039812e 0x6dc64f8cd68603 0xbfc18083228903 0xe46f88dc48603) (w 0x37142408e188983 0x25c19183010b46 0x2e72260c0390982 0x26240ee466d8296)) (q (w 0x25561068d0f1bee 0x133c4c1c8350afd 0x9e40c389550f7e 0x159440985b10f76) (w 0x2af459f87c10b9a 0x1af46d0875701d2 0x362c3508297060a 0xe417f83030ba2))))) (q (q (q (q (w 0x1cf43e180970982 0x151c5b749558db6 0x16843dd87bf131f 0x17342b284811026) (w 0xc0459f87c1057a 0x1f0c1198323157a 0x3a40ab86a10e7a 0x255419381550d7a)) (q (w 0x1b6c26080970072 0x25c2608a230eae 0x166c2928dc48467 0x2fd2180c2330072) (w 0x121c32385d31b5e 0x118439e86a11a0e 0x351449544c18f6a 0x130415682b30ba2))) (q (q (w 0x25c3ab83010646 0xc063da82330072 0x65c108805d1881 0x29443df84cf0f76) (w 0x1904409857f099a 0x1a846838297090e 0xc0c2cd85d10cda 0x1f0c3da846105fe)) (q (w 0x1d5c64f8dfc8983 0x204c2bf84cd1b8a 0x271c68384870c82 0x1b6c26083270296) (w 0x25c39e87b50602 0x8cc23080390f86 0x4ba01cc23308da 0x12fc3ab40978ba6)))) (q (q (q (w 0xc0c2e840398072 0xe145ae8ad48467 0x241c1ce83508603 0x204c0e144bf8a4a) (w 0x80413981328387 0x13060b384b484e7 0x7040c681891275 0xabc192466d837a)) (q (w 0x11f450584909277 0x63c0c8447d891e 0x225c163885292ab 0x22dc189860112aa) (w 0x1cf40c7876f0f86 0x163c2ae87c092ab 0xe4391895514a3 0x163c49849558eae))) (q (q (w 0x214a4aac9550eae 0x284e0c78cd91426 0x140c28387bf1262 0xb043de84750b46) (w 0x1cf43e185910b1e 0x1af417080390e46 0x1dbc3ab895505ca 0x19d42a787c0950b)) (q (w 0xb841728a850b1e 0x19d63ab876f12aa 0x1efa119c2ff0465 0x88464f49558a36) (w 0x2a1626684cf0f7e 0x12dc0b38021132d 0x141c3494997896a 0x2a143df82330ba2)))))))) (q (q (q (q (q (q (q (w 0x19c42a64a85899e 0x59c21186110ce3 0x184625a85790afe 0x2a143df821f193d) (w 0x1842542c4cd099e 0x198254bc8130ca6 0x63c3e18a970bca 0xc043d1422f845e)) (q (w 0x1d5c2c887bd06b2 0x8cc342887286b3 0x271c5358325118a 0x16ac01a81330db6) (w 0x124c0b3864d06b2 0x194c45e84b5096e 0x1e1410085e50bd2 0xb24118818f0dfe))) (q (q (w 0xa5c35082710512 0x1f0454282c7045e 0x19d42c8858f0f7a 0x1d5c01c87230f6a) (w 0x1402099c73d0f86 0x15140a5813d08aa 0x1ac05382450db6 0x1bfc3c2809f132e)) (q (w 0x12d424987c10f7a 0xe4391873d031e 0xd6403b85aa80d7 0x6ec0e082cb00d6) (w 0x193430a83c70402 0x341c211824d04ae 0x184424981670a8e 0x12d425b85790afe)))) (q (q (q (w 0x225c2f386550cf2 0x1e1413a85f70be6 0x1cf40c787b50dfe 0x1f0454280390e46) (w 0x1d5c2c887bd0b1e 0x1ae09986750f86 0x193407585c10161 0x36dc0108167132e)) (q (w 0xb3413d84b5096e 0x17942fe85b10ca6 0x1bfc3c286610bc6 0x1c7a010c297031e) (w 0x6f46e3864f02ce 0x2a14099806b0042 0x1cf437f87b7031e 0x1f0c33a80390e46))) (q (q (w 0x163c3e085910f7a 0x1d5c2c789310eae 0x1ae2818b668043 0x863ab8a510041) (w 0x130203bc1bd03f5 0x2c629484e9150a 0x11d43328e0112a9 0xb9c03b86bd103a)) (q (w 0x184203bc2e103ca 0x225c32a867904aa 0x2c2099c2750bee 0x4cc6e3864f1002) (w 0x1edc0c78a8500ee 0x1f043de873d0dfe 0x1ed401c87231262 0x8416182c10cea))))) (q (q (q (q (w 0x125c3ab858f0b22 0x863ab858f0f82 0x174203bcda10db5 0x87c11082330d26) (w 0x12fa058c5071aa6 0x2394340413387de 0x6f64d786a082cf 0x1a8435e8dbb1b5d)) (q (w 0x15fa0e0c15702aa 0x174c139422f9c0a 0x105c11786810b6e 0x1cf416381c1091a) (w 0x1efc23680390e46 0x1ef42c787c10162 0x19d46f387c30b22 0x6f201cc7570042))) (q (q (w 0x1cf401c848f02ae 0x19d46f387c308da 0x1b6a01cc7570042 0x1f0c14b80391446) (w 0x2194350846d0e7a 0x1f042ae80210cea 0x167a010c7570b1e 0x86c240403984c2)) (q (w 0xe613280388163 0x1d5c0dec58f129d 0x2b820e0c02104de 0x6d4431422f8c1a) (w 0x8ce04f80dc8463 0xd4212ac4610b39 0x273c2ce425789c2 0x9ce1f58a4684e3)))) (q (q (q (w 0x122a166c47f1411 0xc4a173ca3b134e 0x30743b643598526 0x115614986b4878f) (w 0x1cd2240c2e1119d 0x22f458144979606 0x2ab225bcdad0bf2 0x73c58a44bf8526)) (q (w 0x170642282008983 0x7ac16d45e38262 0x18042e58b028be7 0x184602d82108bfb) (w 0x38c327c811150d 0x1c7e52583168ceb 0x20061968331080d 0x1862408cdbb1605))) (q (q (w 0xa3c18b4845877a 0x2bc4588a86851f 0x239617088689163 0x25aa4aac0551379) (w 0x36ec098499786aa 0x271e51f8b02935f 0x26f2511c05b0425 0x10744e34a3f80b6)) (q (w 0x29ae0e88a7a94a3 0x121c1df841d0fe5 0x17c62f8827694f7 0x26aa542c60b12f5) (w 0x1a5254bc291014a 0x1a6255ec963171a 0x1a3a4b1c96313e2 0x27c61fe8da1014a)))))) (q (q (q (q (q (w 0x3662285c1cb0a15 0x37258ac185001e 0xbd45614b5d8572 0x2d3416b4b6f85f2) (w 0x2e764548b02971b 0x91c00681db1791 0x1eb42c687b097c3 0x30766a582d697eb)) (q (w 0x17ca620c7df1889 0xb846e545f385f2 0x327e16c82df188b 0x3552650c4df0a3d) (w 0x13d40ed4cd785f2 0x198c2f9845d008e 0x3e42d082d90b46 0x17ce5cf847505f6))) (q (q (w 0x2bb602384f515d9 0x13f268fc58d0fe1 0x163400b4d4b8716 0x16343eb4d998c5e) (w 0x36be2c687ea8faf 0x27dc3b64db78fe2 0x1ec1fc809c9b77 0x37161fc88fa9b87)) (q (w 0x371e23284630c31 0x285a6e5c3b70fa1 0x23da50bc5cf0586 0xc246aa4de78526) (w 0x18041658a149aab 0x4ba50ac31512a2 0x285650a8a17058a 0x129625284a30aed)))) (q (q (q (w 0x1d6242bc85703f9 0xb944044a15942a 0x169c2dd8032942f 0x16ee0e58b308067) (w 0x364a6f7c2eb0b59 0x1ec26f8c00f1aca 0x164400b4df58b1e 0x136c2934df78de6)) (q (w 0x37ee1da87f09bf3 0x173c11685e71719 0x2bc5818b8d9492 0x38066fd87b09bfb) (w 0x1d8a702cb2f048d 0x63c6924e0b876a 0xa4c20e857e9a4b 0x386611e82d89c23))) (q (q (w 0x1eca22ac4550d91 0x1b1270dc73b0526 0x382c3aa4e1d876a 0xc241838c4a9c17) (w 0x388623a85a29c3f 0x3c00480130c79 0x38960f68d449c47 0xf0c3074e278616)) (q (w 0x38a62c7874e8787 0x1fb2715c1e71629 0x38b62c387650b22 0x231c5c382210195) (w 0x16343de4e2f85e6 0x1f3a719c7c11c63 0x356271ac7cb0b1a 0x92c3f74e378606))))) (q (q (q (q (w 0x16443d64e398fd6 0x38f61db8e3b8eaa 0x38fe18182ff1ac5 0x390618182ff0ffd) (w 0x390e3b385910fdd 0x391637285910da1 0x391e0bf82ff1781 0x1d1a724c0e910ad)) (q (w 0x1d62725c7330b22 0x5ca726c7cb0b22 0x2f02727c3370716 0xc8a728c17f0aa6) (w 0x141c5be4e53843e 0x388e3ed8e229cab 0x1d8a72bc5910d2d 0xd543f24e598b22))) (q (q (w 0x39761da8bf49cb7 0x397e34f84250f65 0x1d9a730cb1505ad 0x2c5447c4e63884a) (w 0x398e73186969ccb 0x19aa000c0010791 0xe1456a466b8546 0x39a62c78e0a9ccf)) (q (w 0x56a72cce590fd5 0xc9419181f11c42 0x174c4568aae9c43 0x151c50886810cf2) (w 0x38da557c0a30b42 0x141c6984e3782fe 0x15b471b896d1cd7 0x7e4716897d1cdb)))) (q (q (q (w 0x38b2737c5690ac6 0x39c60fc864b0602 0x35f2737c5691cde 0xb6458a80f9053e) (w 0x92c71b8d6505ae 0x25f46bec2f3118e 0x12140698e6f0ad2 0x2c541128d209ce7)) (q (w 0x158c3258c630a02 0x39d617988c7070a 0x231c6b28d4d170d 0x2fbc16b4e7785e6) (w 0x3884632827f0a2a 0x39d42b18e7702fe 0x12140fc8d7d1ce6 0x39bc2b482f301a6))) (q (q (w 0x35346a38ae69afb 0xb5c16c8b15053e 0x231c1258e371aca 0xd4c51b4d4785e6) (w 0x1d7c2c887e29c43 0x95612a84869ce7 0x38b47358e691c01 0x15a43258e7103f2)) (q (w 0x1b32700cd7d02f2 0x11d467b82d91576 0xc940ad86cd81f2 0xa8c70082f30ad2) (w 0x34c24283fd1afa 0x29b62e98a6c9afb 0x3532700c3b50f61 0x7542804d4d846e))))))) (q (q (q (q (q (q (w 0x394e1818e529cd3 0x359a738c5471689 0x359e00781850012 0x351c678c2a319e1) (w 0x351c7358e2c9a8f 0x7e42b4864b1c6e 0x39d612580d3090a 0x2d3a387c70f1781)) (q (w 0xfac67f4b4f8606 0x143c4ee8b4e9cef 0x15bc4954b4f8606 0x39e62c787f49257) (w 0x24ae73a8d7d1255 0x37e255cc3791571 0x7c41124d7d8442 0x39ee1da87aa9ceb))) (q (q (w 0x1d9a73ec5911075 0x33a43684e799cf2 0x39fe0b5850099d3 0x3a060dd80e310ad) (w 0x35045734e8385b2 0x23e416c8b151a9a 0xbcc46385e11aca 0x39d42b18c649a83)) (q (w 0x15b44b68d410e2e 0xbcc66d81f90ad2 0xe144be4e859cde 0x2f5c4be4e878a02) (w 0x361474384f503aa 0x15b44b6856318ca 0x3a140bd82210ad2 0x39bc1798cdb03f2)))) (q (q (q (w 0x904741884297af 0x351c4c5484385e6 0x39bc24281f91086 0x210e4958bd7054a) (w 0x15b4110896d1a81 0x15a4417898b99b6 0x39bc421868f054a 0x1ef2421c1f91256)) (q (w 0x107c3ab492b9a16 0x9ac6e14bd78d2e 0x34d602e8d349a17 0x387a4f8c26f13e1) (w 0xbcc7204d4185f6 0x370e1258e369a8f 0x1c525a7c17f169d 0x9412447158682))) (q (q (w 0x35260418d488493 0x134a08dc2b30235 0x5fc6ac44d38946 0x19b60b2866c9ab3) (w 0xb6a366c2fb0d99 0x12941294e1f88a6 0x80e14f820284a7 0x1492099cd270265)) (q (w 0x10460044a5863e 0xb5c25580ca9c6f 0x3982720c90509f6 0x3986693827f18fa) (w 0x39be06280bf02d5 0x2c92741c05912f9 0x283c1eb83e90696 0x3a160f389be964b))))) (q (q (q (q (w 0xa140a18e831279 0x38bc6b281d50442 0xb640f38237047e 0x210c17988c715fa) (w 0x158c66d88430206 0x3a1e0f58b149d07 0xa7c1538c651686 0x231c4218e830546)) (q (w 0x32c73242a785e6 0x399638b8d849087 0x276a741c55b0b41 0x39b4744c8470b1e) (w 0xa9e1538e2d03f2 0x22e42d08b01023d 0x163c620411f8306 0x1c5c6904e8b9896))) (q (q (w 0x158c1534e8d85fe 0x39f673e8846854f 0x76a153c569054d 0xa7c6d14e8f83ce) (w 0xa145c887029b47 0x3a4609a80c5017e 0x336a749c58f0eb1 0x33c45614e958546)) (q (w 0x33c61798d591a9a 0x2d0c1eb84f508bd 0xa1c11f81031576 0x399473a81ad1d22) (w 0x140c42a828919b6 0x34043e882f318ca 0x201474687b50296 0x3a4c2b6814f0f9a)))) (q (q (q (w 0x293242ac14f0f9e 0x33c42838c65046e 0x1f3c42a8e9305e6 0x2156153814f03f2) (w 0x2152678c5910f95 0x3e417848558ad2 0x36266c486e285e3 0x3362732c85519cd)) (q (w 0x3a343738c650a06 0x3a4617986eb03f2 0xa8c14f83211cc1 0x208a730c2f31316) (w 0x3a44333881316ae 0x15b43718e610dce 0x1b7437581f905e6 0x163c3684667854e))) (q (q (w 0x1084732866716af 0xa9c36e81570d1e 0x215437486db0dd6 0xa9c71a46678ad2) (w 0x7ac7178e949c6b 0x231c57e82d91d0e 0xb9a717c2f318ca 0x353417982e788da)) (q (w 0x35367168e3503f2 0x2bf271ac6cd02b5 0x7f409781bb01c6 0x146c33785b70ba6) (w 0x1f3463288050a06 0xa9466d898b0e2e 0x215415381f91c6a 0xd4c4ba42a585e6)))))) (q (q (q (q (q (w 0x199c2b682a490ab 0xa9615387cf1d26 0xbcc7308e8d05cd 0x262e1528d4d03f2) (w 0x1d8c3af8af30805 0x2bce2c78cfb0ece 0x39861e088370f61 0x1fd43f88ac50772)) (q (w 0x173440988a715e6 0x1a5a579c0a30262 0x3a363578e658b1e 0x15b470b846d15e6) (w 0xa940ab898b1cda 0xa9633381f91a9a 0xa92333ce570d55 0x2aaa152c5630ad2))) (q (q (w 0x262e2368953180a 0xb5a579c29f1979 0x33ec3ab4c0584fe 0x33ee52286e8997b) (w 0x353617782ed1a79 0x395e17782ed1881 0x1f3a08dc8810235 0x206c15388819d26)) (q (w 0x39b6152832505e6 0x143c7438d6511f1 0x3a464638c651b0a 0x2d3c23b855b0e1d) (w 0x220424781f9044a 0xa8c1938e91054e 0x11de1528da31cda 0x11dc17983031d15)))) (q (q (q (w 0xa946d18e6d0546 0xa9c40d8ac28607 0xc0c6d1866b11d6 0xa962b48563054a) (w 0x1aaa181c8010f09 0x222223bc7bd0842 0x11b4452466b88da 0x336440c88229cdb)) (q (w 0x3a4610c843e9033 0x5b274ac19311ad 0xeac4bb4e97847e 0x3a6e05d82869d33) (w 0x1d62720c1d11c81 0x20623abc757083a 0x2ebc3174e9d8842 0xa96152843e9d3f))) (q (q (w 0xa92750c3d108ad 0x4dc13e42a58ade 0xa8c6328e2f1d0e 0xbcc4638cdb1a42) (w 0x80c09a828684fb 0x8646c28d651b26 0x231c13e8321042a 0x24f4469427d85e6)) (q (w 0x9f40fc8e350176 0xa1c0408905039e 0x36146c983210406 0xa9410c82151aca) (w 0x168a13ec2f3118e 0x262c2368b291392 0xa1c04089cf04fa 0x35946c982030ab2))))) (q (q (q (q (w 0x85410c8d850e1e 0xa9417988c70642 0x31947438c048407 0x80c66d8d210546) (w 0x3a52101c2f3118e 0xbcc5a78e410432 0xc9c5798d8484fb 0x9f4179856f0406)) (q (w 0x348a101c2a512da 0x9f64e8821d192a 0xa9413e85690405 0x38b4101c2f3118e) (w 0xc8669587e484fb 0xa9413e8ddf12f9 0x234e101814f1102 0x368c19482191d15))) (q (q (w 0xa94686820311a6 0x15a446949058ad2 0x163c2b48c4091a7 0x234c45a893d9896) (w 0x80c482829f0546 0x3354106429f854a 0x1d7a151c2190326 0x3a2444048d38b1e)) (q (w 0x163c3b149058406 0x1f324e8c7f11317 0x2bce3f987bf083a 0x1d5a66ac58f0ecd) (w 0x220473c841d1c26 0x168c28188189a1b 0xc7c51d846d0a8e 0x34862368dd2863f)))) (q (q (q (w 0x343c124806102e6 0xbfc62881931202 0x9263a9875d0646 0xc76144831d155d) (w 0x163c3af831f0491 0x28f45678e608493 0x1f9c3b286c701d2 0x554051831d0492)) (q (w 0x11b467481571d1a 0x80c73c8e1713a2 0x9f45a7829f054a 0x108470b4249920a) (w 0x55c1248e8d1cf2 0x1f2a124c203120a 0x1d5c3b3427d876a 0x9262b48248853f))) (q (q (w 0x32f4721859108ed 0xc7e10c8328863b 0x22d46d18d051279 0x15bc15282030492) (w 0x31446a982a28493 0x87464a8d271a3a 0x15b41018249054a 0x9260e28b148407)) (q (w 0x37c2151c1931a1d 0x2fc2152c2db05f2 0x7246f8475797e6 0x8fc0b542a5854a) (w 0x1f7a45ac2db05b2 0xe2c6d747d78fae 0x15bc3f8800d1802 0x1672480c3bf0ad2)))))))))) (q (q (q (q (q (q (w 0x11842a3845b09ea 0x241614e8b931136 0x61c49ec1910629 0x1ab415480b5050e) (w 0xbe40dd8b15120a 0xb7c6c98af305c2 0x8fc2b788b51272 0x1214480863d002a)) (q (w 0x1f6c101877b087e 0x41431e4901877e 0x2404557c107120b 0x11845484901877e) (w 0x2a4622f845b0782 0x1fc2567cdf50ea9 0x34163b1858f0ad2 0xa92480c3bf1202))) (q (q (w 0x360c27d81930956 0x74c5304d0f839e 0x347611f82de94c3 0x5ac16f4d2383a2) (w 0x1df2693c9df02da 0x1aba695c7790b1a 0x2e4c6c1c6ab0b1a 0x2d404289b508c2)) (q (w 0xa1c144867a9b0b 0x34ac20e823f1b0a 0x38cc3eb8b150326 0x364c17082f90ad2) (w 0x8fc69188b505be 0x15a43be467b802a 0x1d526c2c74f0b1e 0xed45674da38b1e)))) (q (q (q (w 0x37d623a84589be3 0x25b43f88d0f1b5d 0x34140e782df0482 0x1fac2b48d1e9a1f) (w 0x341431e8d231a3f 0x24061df89011a1e 0xefc4808aaf1a09 0x1440644901996a)) (q (w 0x2abe23a86c88193 0x233a05fc0bf11b9 0x3fc3224cb588c2 0x11c4014d0581f6) (w 0x140419b816c9007 0x343e69181d105be 0xc5a709c0b5050d 0x1c6c1a84e2f8536))) (q (q (w 0xa8e10d82a29c6b 0x39ac4c081e91ab1 0x86c0c9820c9c83 0x26040f48e6a9cc3) (w 0x11c0068c009d13 0x2a6654c88b49d2b 0x348c687838b1801 0x22d474a82da9d47)) (q (w 0x5b449c4e9593be 0x32d61708cb49d4b 0x3242753c21b1aad 0x2b9c5e64ea9870a) (w 0xdc406e4eab9312 0x3abe63f876c9d5b 0xb6a758cacd074d 0x120623080470902))))) (q (q (q (q (w 0x3ace49c823f1a4d 0x120420e856f1c65 0x2eda240cd2b1d66 0x32d431f876d1d5e) (w 0x31da5dbc461090e 0x3a545208bb7193e 0x26042b78a9b070a 0x116422f83790902)) (q (w 0x10fc480896d0406 0x1f9c2c687e28903 0x29061db8bf48fc7 0x3aac22d8eb3070e) (w 0x30025dbc4811202 0x113c75986f90ade 0x113c4338481176e 0x25b44808481176e))) (q (q (w 0x12047208e2c8903 0xa92240c96d1202 0x13346774bb78546 0x2edc693867b0026) (w 0x38b43eb8a9905ea 0x15bc64a89df0406 0x116233dc9010902 0x2d47464bb79d56)) (q (w 0x15ec135829d011a 0x151c57a89dd1026 0x32d4243859f0c82 0x2edc2308471089e) (w 0x13e4686816b1b0a 0x141c4c08ea314c2 0x25b4240856f0cf6 0x277c48084850406)))) (q (q (q (w 0x5d40b987fe816b 0x2d62b480b48903 0x5aa33dc8951cfd 0x26044b884f9066e) (w 0x4140838d990a0e 0x2776480896d016a 0x3cc1854bb79c5a 0x114c0b58ae70b46)) (q (w 0x25c427c8bdf066e 0x2edc28389811c82 0x2404101896d13ba 0x118422b40b5816a) (w 0x15a405a49dd8782 0xf0e1e283c2816b 0xa1a1e2cb3b1a71 0xdac4b64b3b84c2))) (q (q (w 0x141c2897515aa 0x274e4e98cd886d7 0x2aa61a2850d1551 0x1d5a53ac10114e9) (w 0x8fc49c475780ba 0x30025efc105176f 0x115a600c00d020e 0x27c0944c778706)) (q (w 0x29e607e8a788253 0x32d61a583991525 0x35ea693c0530b51 0xa1416f4d39868a) (w 0xe0c083845a850b 0x35ee0298b708707 0x33fa6c2c3d31369 0xdf45034c7798ee)))))) (q (q (q (q (q (w 0xe1c6004e7f866e 0x3aae73f848a9d47 0x2c5203bc9f100ed 0x2d6c3a449f1843e) (w 0x3ad60818bdc9d67 0x267c50383d11401 0xb7a75bc427114a 0xf3467f4eb99406)) (q (w 0x108434f4ebb8696 0x3afe1cc8aea9d7b 0x2c52760cc030285 0x138416c8d9305f2) (w 0xd244318e411302 0x3b0e1dc87e48693 0x2dfa577c10115dd 0x5e450644f789ee))) (q (q (w 0x2eaa506c93703ba 0x15745984ec5839e 0x37c131809c9d8f 0x258c39a4ec981b6) (w 0x3b3614888f69d97 0x1d3c34b8ecf8142 0x1fea768c15502a6 0x139a3fdcdb50142)) (q (w 0x75c27e4ed3873a 0xc7e159831e83af 0x4b276acabd062d 0x141c2734ed79146) (w 0x3b6e38b83229db3 0x3b7611e81c50195 0xb623c6c4c10f19 0x24e276ec2db1dba)))) (q (q (q (w 0x10c42484edf90a2 0x3b8e55e8d949dc3 0x2144078816b05ad 0x382078c4c10f1a) (w 0x54c23e44c18572 0x1e360e7816a88fb 0x3b963f2818f0e91 0x22360c7888d12f5)) (q (w 0x3362451c8a30261 0x170c30244eb89d6 0x3ba60c789129dcf 0x3bae0c780a11145) (w 0xbcc5e0870f196d 0x287e50f8a20996f 0x237c10e8c5d10d5 0x8844f84eed85e6))) (q (q (w 0x3b664638ed893e3 0x316c11e82190195 0xbcc46381d111f2 0x2f462838bd09ddf) (w 0xa040b680230425 0x8c6bf4ef1847e 0x16262c48a0a9aff 0x1de6d080770d9d)) (q (w 0x4c2779c18f0be9 0x22a42034ef58ba6 0x3be61aa84069def 0x1b6277dc02706ed) (w 0x3bf63d1873b0e52 0x1eec37187290e89 0x1a3c39486949dff 0x3c0e44889de9e03))))) (q (q (q (q (w 0x3142012c0250349 0x83a782c2b5055e 0x1eea703c20d1c0e 0x3c1e36d873d1b4a) (w 0x336c17982af1661 0xabc46382489e13 0x336c1798ceb1e12 0x1c2e2a7870a8493)) (q (w 0x1fc2784c3b70f9d 0xefc3e74f0b8772 0x3c3e1da87ce9e1b 0x183a788c05b1921) (w 0x352036c3e300da 0x2fb21f1c3171dce 0x1c401b801f0352 0x4c409781ff03fa))) (q (q (w 0x7e12885d30b6e 0x134a01bc5131881 0x7c18a41a98356 0x1f9a00fc60b062e) (w 0x2cc31744d38abe 0xab4620460f8172 0x19b40ff4bed8566 0x2e4607f8b909dcf)) (q (w 0x38b44c483851ac1 0x1e743ef899919ee 0x3c4e1f383f1068e 0x1f3c52a81490239) (w 0xe141c0839b1922 0x1e7407687df08b6 0x22c50183d6823b 0x37d45cf82d903b6)))) (q (q (w 0x3b4789811d05f6 0xb6c0f585a2823b 0x476076811d05ee 0x26a17bca071e1d) (w 0x26e3ce87df00fe 0xbde3ce87df05ed 0x2ddc3f88a091e1d 0x2ffc1c283810f62)) (w 0x1e743ef811d1c5a 0x23b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(15,130869909619371662761017375),(16,117660227911766),(18,1035927981128999055),(25,19948751916302860824952838),(27,8929309629489828135026),(28,15839207605),(34,7490215850328657715346),(37,39216972464638635146480076288618102922),(50,113261375897743),(51,963870386419859607),(53,202326046220401),(54,2028471240184499819158772492877830),(57,103375628089503363965288518),(59,963870386419859479),(60,65289816507438526505386137),(75,29058392090),(77,599228571062208005620395843698),(88,1085469777194246313),(90,9150620989088540336225),(95,7637776301465502171283),(100,7932924206644854997131),(101,1026919683100868776),(103,9003105586046356021395),(120,73449401725068867697614982),(141,68917073626671474181144729),(142,73148129631446038123462770),(143,74962330125716158634492085),(146,846764701547470988),(148,157240296464410),(153,1085489020795371696),(179,207260022423574),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,873793445264703622),(187,873797843311214726),(194,107214464712872),(197,2089335797133173826439968242941962),(200,176474770718758),(208,100067437764751),(209,1035927981531660455),(210,1035927981128999046),(212,36271648864092855810228258),(216,1013416031648391321),(222,5771845686),(223,2170465435547780508135207559380998),(224,14362820694),(225,1896143544348737592),(235,71335294236807155785498762),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(251,74960337634145321691955320),(257,16644579511),(275,131954281685166),(276,8412728728488423030978),(279,616566986052672832370374148290),(280,132506923180201),(281,972878684850651159),(282,11289920815357093109778),(290,837769598330101906),(291,1089971177462849682),(292,75264561364439886183399599),(293,16712081601),(297,930967483754975380807849967682),(298,1585401225091489880),(299,72846377841457033391915177),(312,8929287102148124500114),(313,74055340518531562856874178),(318,1053965465691177039),(322,842273747041992855),(327,175926222970921),(335,9150593984536695742522),(337,1085468127255666827),(338,8412557571358463312011),(339,106115153797167),(358,15100797085),(371,1117025763595878580),(376,106115422896285),(379,73148018941999132737151055),(382,8412728719690920632473),(384,1058470171139063982),(385,188030850195478),(391,136905506914492),(397,134156257861819),(398,9150639020532969963609),(399,869290946692645017),(400,131956832059494),(414,1805998431794724930),(420,5030636817531080008612049411489946),(427,1504250109599760391),(428,1441218405574606903),(429,1468229558850871302),(437,73148682988747097684164743),(438,963883583378350214),(439,8486466158039662133442),(442,12987597822153831710808),(445,1486246156249423882),(447,129206509478086),(449,120960037904523),(454,1053955576194228362),(459,8412710712440109154446),(461,13624508557),(466,68916704750315353595338895),(481,2332724718724998253253191903821830),(482,9003002005453882687644),(483,1080977173152276544),(484,1522279351851835410),(491,1089988771796639890),(497,3246919721736663646228),(505,977380085656101010),(519,1026938926433157259),(521,896316391606640786),(532,9187505488733838868674),(533,8412692696941886718105),(538,113261912268854),(543,1425454),(546,9187505488733100589209),(548,1117015867454570648),(550,16308986013),(554,9150404801458388541468),(563,3689767695691844960284),(565,129207717437594),(571,8634040080387332194393),(572,8412728729037172129949),(574,9187505493130475708569),(576,70729318621924902562775174),(577,129757137477805),(586,8634004066435935133834),(587,10552402401351715782687),(589,8929066404873044705419),(590,1859799),(591,16242262243),(592,15705358563),(594,1085497265521926305),(596,1974501),(603,391843957598109727),(607,544983388030165023),(608,9187451419146339950740),(611,8523418192982236782734),(616,1621357445551800360),(617,136905438937190),(618,297139463225707137219013656616),(619,136905372827879),(626,8855486620551492485288),(627,9150670557827942875336),(629,13577348635934730281059),(635,73753441172560931215065235),(642,269902968788123804504984715298),(645,1085496717980688557),(651,1080994218401956012),(663,7626953570371634206016490371997718),(678,1675403390463148084),(685,1117027414004367540),(707,15704998003),(708,75264524628598618993664194),(713,219909976834106),(722,9150648031032437604531),(723,14351864145614343323654),(724,13892698251),(725,14942159955973048975366),(726,14315123789751604543522),(727,15089887040847405711394),(728,3449143),(729,4464621031976145002552),(730,19260629030),(731,3547439),(732,170978420686904),(733,73148682903179255057121453),(734,14499591230488700059682),(735,3350805),(736,157783073046566),(737,3449113),(738,3514649),(739,3547417),(740,3416349),(741,3383583),(744,963869287847886934),(745,3547423),(746,14794739135668052885538),(747,277330306866276262777314623528),(748,1058448728514674830),(749,3187043),(750,3187015),(751,120956950569102),(752,1085473625619234989),(753,211692274780987414),(755,3481903),(757,24092467238),(759,3055923),(760,1589801458478759958),(761,136351992627357),(762,2029367053930761338902),(765,3547447),(766,176477455179807),(767,80273610948675),(773,3547457),(774,132506923581645),(775,8928940288138948984946),(776,932341891634348167),(777,3318087),(778,3318099),(779,1824012830304206914),(780,1837523629186318402),(781,711649014735487006),(782,1035908187906162790),(784,3383631),(786,3481935),(787,3514703),(789,3187027),(791,1089951383434608754),(792,2810177),(793,188571546370118),(795,3514711),(797,113812943659143),(798,1080944184179867760),(801,3023201),(802,1116972981198831736),(804,2040035),(805,1859767),(807,3210026233591257882650),(808,3383655),(809,3449191),(810,3481959),(815,3579082729848245289016),(816,1360143716006092842),(817,136355885244595),(819,128655343943704),(820,564565645204083073239156465814),(821,123708011552928),(822,247607957310063223079140941863),(824,1801504180029521972),(826,5718882511755428683807),(827,133605428265141),(829,71032730821583759226257542),(830,122408203798455938494070850),(833,9150675061426362146971),(834,55616823422433217888854151),(835,1441187618846343197),(836,252231819058208793),(837,170976138706966),(840,74959009283906837427200087),(841,133606502006965),(861,7600896314770914394139),(869,72846340947973834312057026),(870,133055269789853),(886,1053937981860438171),(888,819735405792378934),(889,837749804301860922),(891,864771402066083904),(892,1053958323832209555),(893,4464634531228745654297),(894,927821796849270862),(896,1747451636638908482),(897,1008886590141939808),(899,1103488024195801248),(901,1121529912979103931),(903,1099010266178748593),(905,157236001497113),(906,126458200187085),(907,131953543487662),(908,113812943519879),(909,9150670554529273585864),(911,35737886253082),(912,108211921663782136115421254),(915,819754099772031030),(916,391843957598208031),(917,842269899086880907),(918,355825057190371354),(920,123159128227894),(939,7637740263871517638790),(966,7158178969948368552070),(1003,16242262245),(1009,133056612319334),(1019,1117005965339533409),(1020,21542199318),(1021,2398346975798534291481),(1022,58639839069350577686372486),(1023,1053944579467083944),(1024,188022327369750),(1025,13892935819),(1026,9150621011627119288416),(1027,9150593972441799458873),(1028,19260776508),(1029,783720354011013254),(1030,29058670648),(1031,24092614712),(1032,391843407305457695),(1033,3449209),(1034,4464621029226359300152),(1035,544999333566095416),(1036,4464634545524142039128),(1037,1843360),(1038,3383599),(1039,207263780757535),(1040,4464634536726975152184),(1041,13872496542763753201752),(1042,2892063),(1043,4464580488031405129753),(1044,299616249371394748043229347865),(1045,170980568432728),(1046,36574175471422335722389542),(1047,131951999328286),(1048,28186255416),(1049,544999332492353592),(1050,15101296729),(1051,129207381934287),(1052,127008023109834),(1053,131957099675745),(1054,13892804747),(1055,14765645963),(1056,508966138500472874),(1057,8412584595156056244392),(1058,1837523630058799170),(1059,131953878376506),(1060,131956429242426),(1061,166033168457775),(1062,932333094467477639),(1063,131954281029696),(1064,8965991420966902775942),(1065,11437526296992653131814),(1066,129206508961863),(1067,25841342079002),(1068,157233854013465),(1069,7121280982050149761170),(1070,16375980203),(1071,1013416029701980302),(1072,121508920557632),(1073,16175161576),(1074,15101075609),(1075,132506923581642),(1076,35738154688534),(1077,869297544836251801),(1078,123708548317337),(1079,103914385440826),(1080,932341340871843994),(1081,963850593868234838),(1082,6752269527285920612500),(1083,3514721),(1084,2892097),(1085,2744623),(1086,62569069276470813786333327),(1087,86322065752122),(1088,133055940870240),(1089,1026944423119028377),(1090,134156593627341),(1091,1026944424931295426),(1092,120959232483488),(1093,13893214362),(1094,544992184123187247),(1095,8264857495984155508782),(1096,878304192523108507),(1097,23689682970),(1098,1802435),(1099,3383607),(1100,299616552525258912430752473110),(1101,4464634531777360658488),(1102,2629943),(1103,292764214899187734),(1104,1292563332980850710),(1105,252231818252902422),(1106,1876188),(1107,3449175),(1108,2810143),(1109,396364600662286361),(1110,3383639),(1111,3088727),(1112,3209985700644520189978),(1113,7896026205551691227270),(1114,58639839069354975732777094),(1115,9150548936445525671993),(1116,125359158264002),(1117,9150593984536427307062),(1118,3514655),(1119,64684652643872754857623598),(1120,932347937941610635),(1121,3247018808625449877526),(1122,87971601784979),(1123,1876156),(1124,842261101920067731),(1125,869297544769192109),(1126,106115422896282),(1127,436899747295928380),(1128,102815008735374),(1129,126456320385126),(1130,7084265876919165763648),(1131,1058448728581857446),(1132,842269348257251467),(1133,1062978718233223343),(1134,932341340804694166),(1135,1085473625686343855),(1136,35738154819622),(1137,118211393167502),(1138,103908211154966),(1139,1099010266179010764),(1140,2941271),(1141,132504104575136),(1142,1035945575462789254),(1143,846779546229530781),(1144,120960373612683),(1145,8486340029205837258813),(1146,8929061886975671803965),(1147,35737886253078),(1148,106115422896298),(1149,116560246309013),(1150,10335526995),(1151,25841073643542),(1152,9150666050926625734753),(1153,8486340030308973068315),(1154,8855279413732316332144),(1155,132505715417264),(1156,3481969),(1157,544983388029968409),(1158,129206173802669),(1159,127007485845639),(1160,1116994424628682904),(1161,35737886384166),(1162,10335445067),(1163,27649384504),(1164,20871389240),(1165,132503567728809),(1166,113812742463623),(1167,118211392954503),(1168,716158662750707862),(1169,864792845160399020),(1170,1695939),(1171,564565645425489045818807885974),(1172,129207046365338),(1173,8634085150470546735193),(1174,1062978166731915361),(1175,14429339750),(1176,7651246166),(1177,113809588076679),(1178,102816753819802),(1179,8633913992245169733770),(1180,8633918497494601515146),(1181,1121502422705283232),(1182,292766964282376230),(1183,13872496542212319518776),(1184,13872496542762679066649),(1185,102816283836477),(1186,477901379235346250862649589906),(1187,16710942806),(1188,16711041110),(1189,136355750281302),(1190,8053997654),(1191,7651115062),(1192,35738154819626),(1193,1089994819244777677),(1194,932341341543014539),(1195,1860017436120989718),(1196,113810661818503),(1197,932341341542793351),(1198,238056951521336),(1199,15200959387733858983992),(1200,8486322025257252348046),(1201,1116998270905163831),(1202,75264561522086766211317954),(1203,120960373448863),(1204,13872496542762075086873),(1205,13208332681418425950255),(1206,16242229475),(1207,932333094467453063),(1208,129207784136843),(1209,129204025663587),(1210,129206509420686),(1211,16107962574),(1212,129207784038539),(1213,175929981149239),(1214,16107815009),(1215,13872496541113814548536),(1216,132506923581610),(1217,13872964974300141256760),(1218,932356185352691847),(1219,1441272834889883704),(1220,134156593750236),(1221,131953878524016),(1222,7084261359569871495198),(1223,13873054991866326212664),(1224,1058470172078719165),(1225,1116999922856960055),(1226,123623216985055448724135965),(1227,108202661326189092844003375),(1228,1026936177319018690),(1229,71637267540893617756922050),(1230,118211057238163),(1231,614091408168631960482851913922),(1232,1053955573241077907),(1233,118211393175753),(1234,614091408131738465186056855690),(1235,1117027414004408500),(1236,292764215704494102),(1237,2398346976349900914710),(1238,2066283061724846440470),(1239,25841342078998),(1240,68916704763853643288092819),(1241,14765433011),(1242,120960373448851),(1243,15839494325),(1244,120958024523918),(1245,103915594293390),(1246,96218677321870),(1247,1053937981860438159),(1248,7852630109),(1249,968384981230633102),(1250,15839232117),(1251,3579082729849721643039),(1252,15906521293),(1253,133606502269139),(1254,963853886832238615),(1255,1103514963975757970),(1256,133057014612080),(1257,13577794533530465607783),(1258,14764843069),(1259,132506990731465),(1260,102816283967647),(1261,133057014022241),(1262,13556752467),(1263,1597594),(1264,34458075586179676921937938),(1265,1612416766616289350),(1266,1013416029702013078),(1267,123157517049910),(1268,720663361620656174),(1269,134155184119995),(1270,113813011112071),(1271,123709823819987),(1272,8892357570357997478059),(1273,15101239507),(1274,950371132476932238),(1275,131954280882240),(1276,133605092835482),(1277,8412728729038313152706),(1278,1103511113872875695),(1279,113813010899103),(1280,129207717478605),(1281,968376735967305887),(1282,1080969475833340072),(1283,8412728726839155589314),(1284,123709823377565),(1285,9187505493132019597506),(1286,579416089308092343225110610058),(1287,1053957775351300234),(1288,13872496542762007986201),(1289,299615645646426766220475121711),(1290,8264979067333490630687),(1291,157784281145373),(1292,932356186829086879),(1293,18438295717155610424459286),(1294,106115020226720),(1295,614090802156015483349516943512),(1296,74960522106096258303393944),(1297,932341341542989959),(1298,117661569523798),(1299,1094477526070542490),(1300,869297544030929050),(1301,15839469781),(1302,120960843423946),(1303,1504258906229694538),(1304,157234122448925),(1305,15772262554),(1306,1013412731167121555),(1307,15772278982),(1308,1585320401323089945),(1309,16376406204),(1310,3247018815222519644182),(1311,932341341543014535),(1312,133056612122721),(1313,6973675491067398676618),(1314,1288077324264357913),(1315,8634067133876638679234),(1316,252231819058208790),(1317,21542199322),(1318,103366643826847),(1319,8670992143371883397274),(1320,4464548965584940228639),(1321,869297544769020057),(1322,8412728726838417309849),(1323,175929981149209),(1324,134702725243050),(1325,1288061931101593622),(1326,129207784546506),(1327,129207784562893),(1328,129207784300683),(1329,1035947225669820618),(1330,396364601467592726),(1331,3247018808627060531226),(1332,8966176068551893532811),(1333,1058448728716075035),(1334,238054669541398),(1335,193528878342232),(1336,292766413452714010),(1337,29319845722911877269700630),(1338,113810125013131),(1339,1026944423119298713),(1340,120960574546067),(1341,12987624852547017867351),(1342,123709554942105),(1343,132506923630797),(1344,13893189767),(1345,175926222970905),(1346,238052388118583),(1347,1288077325875011610),(1348,130307229155533),(1349,35365286531782856464154676),(1350,1049405239536918584),(1351,13208413754460270772294),(1352,7453178213453494149142),(1353,1089992070465749194),(1354,131953609941046),(1355,3210026235790281293849),(1356,58639839069354977142194310),(1357,129206710657163),(1358,11437373169657520209951),(1359,544755279439118144216222564490),(1360,16309387477),(1361,806232304901111955),(1362,133606502310101),(1363,8892393559566422908984),(1364,9003069579242119995586),(1365,129757137608891),(1366,391848905467682847),(1367,136354273886236),(1368,3247018815222519644185),(1369,927841586380546102),(1370,8855306451275415355552),(1371,23018872888),(1372,129207783759947),(1373,14295728282),(1374,1116992773347090489),(1375,12618009843415447429145),(1376,7158129430352400441490),(1377,1008905284121591904),(1378,544983389170819097),(1379,113650833950840760916516920),(1380,124531166327372423488872504),(1381,12655457293009133510712),(1382,132506990485703),(1383,133054732910670),(1384,131953609793590),(1385,614091408389992889366896771266),(1386,8670987639222433071242),(1387,1085473625619144864),(1388,226507516026905),(1389,4464580488032076365849),(1390,616566683747399422821327765698),(1391,14764564507),(1392,9187541523577433555138),(1393,14764630091),(1394,1085496718383251629),(1395,132506923532469),(1396,1117025764334338260),(1397,1117025764334338265),(1398,130305953980587),(1399,129207381516427),(1400,129207381745803),(1401,9150666047630171045977),(1402,136355885252787),(1403,133605428011155),(1404,995407130697097394),(1405,1098999267908280475),(1406,106115422830746),(1407,8966108527751958323354),(1408,1117025764669882573),(1409,157236001693727),(1410,1103515515208163498),(1411,103366643826845),(1412,9150670557827942875305),(1413,1089975025887764626),(1414,73146911988722182323912850),(1415,8929066404872709161106),(1416,132506923507913),(1417,11437508310082001494038),(1418,1026919682631098536),(1419,15772434637),(1420,1090000317541171405),(1421,12618036865563303231567),(1422,73148646126798443791212718),(1423,604188190159622321231877202075),(1424,123709823836361),(1425,1085496717913694368),(1426,73148646126795141430788234),(1427,175926223003677),(1428,73148646153821141134328012),(1429,4464621029226359300121),(1430,129207381745837),(1431,136903963140277),(1432,8929070911221921120426),(1433,1843416),(1434,132506721919145),(1435,129207381631133),(1436,864788446912536744),(1437,6973693518111768363158),(1438,23689961528),(1439,1288059732078313497),(1440,436899747295928376),(1441,103366643761311),(1442,134156593365165),(1443,869297544769175725),(1444,129207180632271),(1445,8671005661869159080130),(1446,20268277807),(1447,1117025764267008173),(1448,134705946730703),(1449,1089992070465708237),(1450,132506923622627),(1451,102265185525790),(1452,103375185313602399407587406),(1453,113261912399926),(1454,9187451419145870164116),(1455,129207784562827),(1456,9150670557277784318166),(1457,129208120172751),(1458,19194404895),(1459,202325776801900),(1460,106115422945440),(1461,16376103069),(1462,120960373383315),(1463,1008910232930549856),(1464,129206508961931),(1465,133604220297363),(1466,132506722083019),(1467,8892389114799325806786),(1468,1117015867454570701),(1469,123157516771382),(1470,1085497268072095913),(1471,1094477525197996179),(1472,990907379427532979),(1473,133605831123131),(1474,73450877464594764394610826),(1475,74962330121231250302075052),(1476,131956429209654),(1477,1080977172481187894),(1478,710634408962664680749537681430),(1479,1058448728716075162),(1480,1058448728715944075),(1481,4464548965583463874585),(1482,21542330410),(1483,35738154688538),(1484,115462278439071),(1485,102816485294234),(1486,188572083085343),(1487,12550750365),(1488,4624946528242012137263275755946140),(1489,1058449279075868826),(1490,554655172828305338993608933524),(1491,87421443268750),(1492,932356186829086859),(1493,8486322025257252274310),(1494,896312544523829383),(1495,14765605011),(1496,134155184021661),(1497,113812742463647),(1498,5030641769895663112414069523923122),(1499,70729060353993773749002378),(1500,1094478076094881962),(1501,932341341341606023),(1502,6899902026121131114550),(1503,544754977133921312355193667730),(1504,1099010266178748588),(1505,14765400237),(1506,7121262956105425625142),(1507,1040428282691272873),(1508,103366643761299),(1509,8523422699330979029146),(1510,136355885244596),(1511,222109201236019),(1512,132506923311279),(1513,72846488364281192892424330),(1514,131956429013022),(1515,7896044216647773003834),(1516,1026936177184751770),(1517,1103514961828012178),(1518,7158183480144327598234),(1519,8633918500243380527242),(1520,4908922536848503224489126426689708),(1521,463924642386993199),(1522,72846193301954303540723881),(1523,873796744135131270),(1524,8633913992245169840270),(1525,123159127662688),(1526,8929093428119875035250),(1527,1080994218401956011),(1528,7158124910807975280774),(1529,113812541137055),(1530,133056612122702),(1531,1008923974476701785),(1532,129207784562858),(1533,7896044219949998620695),(1534,116009148244110),(1535,13557293213),(1536,1089988771125354635),(1537,963870386017198219),(1538,846779546699489450),(1539,1089992620221554834),(1540,8486511180284925698087),(1541,8966144552701491953818),(1542,120960037912749),(1543,1035947225669755014),(1544,136905372827849),(1545,129207784546474),(1546,131955221282874),(1547,927847083938684992),(1548,1080987069697228864),(1549,131956428636239),(1550,8633923006042299809964),(1551,391848905736118303),(1552,391843407305424927),(1553,463918594066341919),(1554,3800425643785433899033),(1555,12617969311018801094687),(1556,1008923971859169359),(1557,1080987070233231439),(1558,1008906379673067574),(1559,1080987069697146934),(1560,1080990361252012111),(1561,8855274911783164182555),(1562,3247018815224130297882),(1563,1008893185533534238),(1564,1080987069696950302),(1565,131956429291584),(1566,1080977170870575134),(1567,100954161410918088182521930),(1568,1089970077414260850),(1569,67705675501939922743779378),(1570,103915324973103),(1571,8412584591307564245127),(1572,564559297937638673671957897362),(1573,837768498281513018),(1574,788217906391621767),(1575,131953878229050),(1576,8412526042313250930856),(1577,8855094756801476567119),(1578,123159128260666),(1579,846779545692659851),(1580,927843785403801658),(1581,7158183480145401471146),(1582,7158183480145401471149),(1583,113260301787166),(1584,810742502202261534),(1585,1117025764266959021),(1586,1117025764334076084),(1587,131955221053470),(1588,864790096045736000),(1589,58035339234529919429312576),(1590,123158187860032),(1591,972895730300797075),(1592,842260551761551502),(1593,113262583357504),(1594,123159128309824),(1595,1053963273178300555),(1596,7084391984856363483200),(1597,111063292403859),(1598,1058448729185902765),(1599,8486466149785069477952),(1600,1094480267869478976),(1601,102816753819818),(1602,101716571013289),(1603,8929066404873380405418),(1604,133055941034098),(1605,9150675035035935285419),(1606,6862977020473640075402),(1607,16108003425),(1608,133054732320865),(1609,136355548954703),(1610,16174669997),(1611,129207784399021),(1612,842269349196808334),(1613,1013397337601654926),(1614,7600927853163855601718),(1615,842270997188452399),(1616,136905372827817),(1617,788217356300238983),(1618,968370137823658119),(1619,128657893703759),(1620,129207381893308),(1621,927848738575360159),(1622,968383331963191431),(1623,73146948904731627220058258),(1624,510089935692546074918104678534),(1625,136353267253345),(1626,1090001416717254861),(1627,614092012816036212538435092632),(1628,73146911988722732079726738),(1629,136905507045564),(1630,9150548933144977547322),(1631,113259899133976),(1632,9003105606939358675099),(1633,73753330280427306270163115),(1634,102816485359786),(1635,1058470170803527855),(1636,131957099675727),(1637,13826023521),(1638,128656685744225),(1639,96768768532615),(1640,8892141388779454971934),(1641,129207381500043),(1642,136351925076083),(1643,132505916629165),(1644,1657391190910009447),(1645,106115422945456),(1646,136905036882101),(1647,70729060363004822636822699),(1648,9187564041576711209136),(1649,1121528809910419486),(1650,123159128031262),(1651,133056611729438),(1652,133053390503966),(1653,1121502422638133417),(1654,136905372336297),(1655,132506721837225),(1656,128657893621819),(1657,1099003666827329724),(1658,134156593750204),(1659,120960373448861),(1660,131951999180830),(1661,86447125038209080540479513),(1662,9150404799260976144438),(1663,1053963273178300620),(1664,1117015863091470423),(1665,752189109372567687),(1666,9150427321111833264248),(1667,1117015867252736089),(1668,136354475917432),(1669,134700644655253),(1670,9150675054829426393177),(1671,581900129672843494267743715462),(1672,8966081495708430155833),(1673,8892199937224012447774),(1674,127004197142558),(1675,15100805277),(1676,15772278926),(1677,74960522106096258035064984),(1678,842273747041992851),(1679,131957100306544),(1680,129207717453971),(1681,8670811988390866796691),(1682,108202698242195238399959087),(1683,13892837515),(1684,113810930253963),(1685,133056612008000),(1686,136353267253361),(1687,131956429406321),(1688,8707921672960638042284),(1689,58639654547857848767987850),(1690,932341339932188702),(1691,113811198763143),(1692,74961702841849758124449944),(1693,4624869764775942602002249773301894),(1694,1116991675178483832),(1695,1062978719844114587),(1696,103915124400186),(1697,15772278919),(1698,16174678189),(1699,128655814009000),(1700,103366643605651),(1701,129758144053387),(1702,9150454359204419666040),(1703,129757473153211),(1704,1085496717578084539),(1705,16175161520),(1706,132505916514461),(1707,132504641470633),(1708,1117025764669620397),(1709,15839535292),(1710,68917073748281861346967709),(1711,133054732320881),(1712,133057014775922),(1713,124806650757288),(1714,8412557571359201657000),(1715,1026919682631073959),(1716,950362888018804883),(1717,1121502422705234089),(1718,9150548930945954291766),(1719,8670843516337842946223),(1720,113811198918791),(1721,123615100178952994481725446),(1722,120959836577949),(1723,6789226075724801294471),(1724,102816283967635),(1725,129206509101195),(1726,132506654875817),(1727,824254950485975175),(1728,842270998262898835),(1729,133056611680280),(1730,120960708993171),(1731,7158178970498392998043),(1732,8486430102296889712670),(1733,1013416030842986649),(1734,75264192573692292235722913),(1735,11437499272096421175318),(1736,8375664084311025746090),(1737,102816485359770),(1738,292766964886396966),(1739,1053941280395296874),(1740,1089999762483134598),(1741,792729753094529159),(1742,8892199934474763706503),(1743,8486430115490425069607),(1744,963870386016215063),(1745,113262180851790),(1746,463901001343295510),(1747,9150620988537844391975),(1748,1094476967924981783),(1749,15101264029),(1750,11437373169657520111647),(1751,131957099749488),(1752,3800421135787424473114),(1753,166037731794982),(1754,1441187618913443865),(1755,133057015005296),(1756,7932973744041330139274),(1757,131955221332032),(1758,792729753027199111),(1759,1013416029702013070),(1760,123159664533590),(1761,133057081778349),(1762,134702188167317),(1763,15052993577442286780445),(1764,11142869366088380375087),(1765,136354475212879),(1766,133605428256915),(1767,1288147151776038938),(1768,932341891634380939),(1769,129207381909651),(1770,64683988425961073888280662),(1771,8892294512816187367510),(1772,9187455947484508856406),(1773,129758144340138),(1774,132506923409578),(1775,129206509232287),(1776,123159664312399),(1777,64684652625860011387723862),(1778,15101075613),(1779,544971292730974230),(1780,35738087579677),(1781,64684652639370260715405398),(1782,1085473625216540847),(1783,960671696029296936800586317853),(1784,1089984372004495457),(1785,1085496718316142761),(1786,14094147738),(1787,1053944577185104006),(1788,132506654736553),(1789,1090003058870198351),(1790,56826412996015096181678111),(1791,8412728728487684751513),(1792,1089984367172657249),(1793,132505983754416),(1794,75264561486037076122427538),(1795,8597218666330316988586),(1796,2398346976348290105366),(1797,1080977172749623354),(1798,72846525415409622397092009),(1799,123709823361177),(1800,113643491624268673533354039),(1801,6789226075724599992467),(1802,9187577559522083152025),(1803,133055269781590),(1804,1094478076094881946),(1805,9150512902143969075257),(1806,1080949678986092572),(1807,995407130697097386),(1808,15772278855),(1809,1080962878159519856),(1810,16174784685),(1811,8892195438572791562396),(1812,105565599457344),(1813,1026919682966642856),(1814,16242262202),(1815,175929981149225),(1816,128657222688854),(1817,133056612188246),(1818,74962293182703809685160130),(1819,73147908135406415270502539),(1820,1053948423730757738),(1821,128656686399566),(1822,128656686399585),(1823,124807523311784),(1824,74962330125735402235445422),(1825,136355146842232),(1826,128655343992862),(1827,1099010266178789557),(1828,265738219356938269),(1829,128655344189494),(1830,128657894359136),(1831,1058457524204880006),(1832,1094506666551378101),(1833,132504104665261),(1834,1085496718316282025),(1835,8929093430319905046642),(1836,131957100331120),(1837,8855473044873370263623),(1838,1089999766509461601),(1839,9150512885652569923662),(1840,1085468127255675049),(1841,9150422813660022513722),(1842,102264782872600),(1843,8670987641971212140682),(1844,1058470170803527819),(1845,8892389113697733558444),(1846,1876193),(1847,7158160953350030549130),(1848,132503769030773),(1849,128658297012326),(1850,1080994214576505000),(1851,9039958559391059919052),(1852,136355683713144),(1853,1035941171577012321),(1854,131957100331105),(1855,8412728726839155613899),(1856,94018646433823),(1857,9150675052630268936372),(1858,1053939631262097551),(1859,1067478468093370536),(1860,8892389113697934983342),(1861,1089973376486047912),(1862,133053390454808),(1863,1053939631262097546),(1864,106114751733806),(1865,123157785501792),(1866,73147908139928159322849414),(1867,7158178974346951868550),(1868,131956429373582),(1869,6789226075724599992455),(1870,36574286196933771584528409),(1871,8929215034653381017714),(1872,133605428486346),(1873,1089988771460898955),(1874,579414578187675272742492520582),(1875,132504641462441),(1876,1090000316063957089),(1877,8412728728488423055563),(1878,7416487435122425118868),(1879,8486466157489234174016),(1880,1085497266461556937),(1881,131955221250102),(1882,873801694353555615),(1883,614089292179476720212740997314),(1884,7932942222693705703578),(1885,1094503367077175502),(1886,7600743172038122463310),(1887,9150675052630604619979),(1888,64684246680382504472526987),(1889,131956831207503),(1890,69520134529876093897367686),(1891,9187325328253854843050),(1892,65289816399338940839149714),(1893,9150449851754151936057),(1894,292764214429425686),(1895,35737819144217),(1896,68008940267284166592618527),(1897,74962293182703810289180872),(1898,1441288232415461441),(1899,2066283055127776673814),(1900,9150670557278186832060),(1901,8855306453475109806254),(1902,73450656103665879947215002),(1903,601709588411321238805166506118),(1904,123709487841433),(1905,74960116115532720623706150),(1906,8855473083357954695207),(1907,747746009309096012116107059243),(1908,463906499505610799),(1909,3800281511003024515097),(1910,8892204447971136626841),(1911,73450914385107808985407660),(1912,480377259277109102104450097290),(1913,3800277004654618165270),(1914,29058392086),(1915,1292580927314640918),(1916,12618036865013211848726),(1917,1044953874295808135),(1918,64685132227683028017020978),(1919,69521130654046725679284274),(1920,55011954648187895542071320),(1921,107214867251356),(1922,75264044855604722401665196),(1923,69521130654046724605468694),(1924,133055940280399),(1925,133057014022223),(1926,133055940280433),(1927,1089994262777307215),(1928,8929012340234354835553),(1929,8929215042904751579250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe043d88b771bf5 0x1e743ef8e2d070a 0x3e46b483d69e2b 0x3c4c78a82fb19ee) (w 0x16243fa4d698f9e 0x18046af87f114ae 0x1e743ef81310b96 0x261c5084f158146)) (q (w 0x17342e588130c02 0xf046fa4987853a 0x2b2c522840301c6 0x282c3fa829d130e) (w 0x1abc0518f1512a6 0x123c0aa81530efa 0x105c3ce87c11ad2 0x35a63ef811d0dd2))) (q (q (w 0x1f7c503842f1d7d 0x18045634ebf8f3a 0x2b1e2e685cb1026 0x119a564c6011591) (w 0x15ec243839307c2 0x1814304881310ee 0x1e6c3ee829d062e 0x3afc3e784170216)) (q (w 0xe6421586af0fea 0x35a43ce87df15d6 0x3c562e988589d7f 0x151c14b857b0d02) (w 0xc1410185a10e96 0x10ac3578ebf0efa 0x1f7c3fa8aeb0732 0x47437484170f3a)))) (q (q (q (w 0xe04716411d9ad2 0x10a41cc85a305f6 0x35a43ce87df023a 0xbde17b87b0823b) (w 0x38026b4c11d1ae9 0x28dc17b4e01946e 0x1e743ef8b770fe2 0x32a408b839e85ef)) (q (w 0x116c20482f70a1a 0x35a471684571526 0x26a08bcf13023a 0x11c09182dd04ba) (w 0x33dc6ba83e70076 0x38b407a82fb0706 0xd4201dc11719a6 0x22e422b83cb14ba))) (q (q (w 0x1f3a04dc7df0f3a 0xf9c07ac3b50916 0x15342f78234822f 0x239c5a48d5e823b) (w 0xfc41f7834b0a32 0x259c0718cfa85ef 0x1f7c5638e2d17b2 0x1fd4357829d0f3a)) (q (w 0x281c21c843b0f82 0xd1c20b879d0fbe 0x1fc44c483e70696 0xe7e1f783f105ee) (w 0x38c37487fb129d 0xff47168bd912ce 0x1e743ef80d30892 0xb844c483e7068e))))) (q (q (q (q (w 0xfbc17b87f10b42 0xe7e2b9839f07e2 0x35da204cac7025d 0xa24149874b0176) (w 0x38c168862f0812 0x33fc5ec8c4111e2 0x105c71682f5136a 0x7cc4c483e7068e)) (q (w 0xbdc3f885a10b3a 0xe7c35783f107de 0xe7e3ce87df0696 0xe7c37489671c59) (w 0xbdc3f8898907ce 0x21a21cfc3f107de 0x38b44b386e90146 0x1684170898907ce))) (q (q (w 0xfc41f782f70fe2 0xd2c3ef84290f82 0x1fd421e86af0f3a 0x11b478742f7873e) (w 0x10260a5813c873f 0x28da21cc507154d 0x3594662443d86e2 0x116a224c7df1882)) (q (w 0x1540b645ef8206 0x8fc6c04a5d9446 0x4140428a0e9953 0x33ee05a877e998b) (w 0x8fc0b682831445 0x9fe13f82de8507 0x3a6b4c55f12d9 0x35de0e78c99137a)))) (q (q (q (w 0x283a6c0c5650eed 0x30437b4ebf91ba 0x3bdc0964f13818e 0x29fc26d8e349def) (w 0x218a53fc3450696 0x6ec4d7425784ae 0x3c665ce84069e2f 0x149278dcce30dd5)) (q (w 0x34ea78ec51f036a 0x34a2007c00f0012 0x7760ec81dd00aa 0x34a60ed89bf1a51) (w 0x2cd269dcc831661 0x5ec1154b3589be 0x137c59a858a9e3f 0x3bee77d8718966b))) (q (q (w 0x20f440180550091 0x1dc0964049870e 0x76c0238c009e43 0x15143258bb49e47) (w 0x1a640528734976b 0x3b2e55e8eca9e4b 0x2c02793c46d1651 0x35042d04f2988f6)) (q (w 0xf040718a3c9e57 0x3cb61cc89c908b6 0x3cbe23f81490919 0x3cc6288850719fd) (w 0x32e600680471971 0x76223fc47f02b1 0x2b8c1d141d99e46 0x173c4538625080e)))))) (q (q (q (q (q (w 0x101e58180af0b9a 0x2f641bc80e30e59 0x8ba791c89508ae 0x1634620422f8a0e) (w 0x2cc47164f339b2e 0x177c2ca8b349e6b 0x2cd279bc4a90026 0x1c6400483510aaa)) (q (w 0xe1c79b8d990952 0x158438a855d0756 0x165c79a4f378a0e 0x34a46cc8013166a) (w 0x3cdc02e805300b2 0x157c2b1855d0952 0x22e453c4f378a0e 0x24d47164a7986a2))) (q (q (w 0x3f453c84dd0b16 0x1c542ae84a902ee 0x155c283855f0ac2 0x27d41fd4a799e6e) (w 0x33cc1d682670056 0x2a0402c83511172 0x3cdc2ab8a790c76 0x349c2b087150952)) (q (w 0x30445704a798abe 0x245978e2c9e6f 0x155459a85070952 0xf3c1fd4f398a26) (w 0x3ce4799826702ee 0xe1c2aa85a1166a 0x15741b783511172 0x1c5479b85130a0e)))) (q (q (q (w 0x3cca1b7c4a90ac2 0x144c2cb83fb966a 0x34a479a4b358a0e 0x2cd46cc80130436) (w 0x141c2ae84a9107e 0x4e29385130ac6 0x1574009859507f5 0x232009c5070a26)) (q (w 0x38b2046c44f08a6 0x117a046c08d18f6 0x5dc1eb883d070e 0xac42d08067011a) (w 0x162c12c826304c2 0x137477d80130aae 0x141c53c836f068e 0x158438a8f370a26))) (q (q (w 0x12a42af855d0ac6 0x85c62e4013924a 0x1e0c1178bf480cf 0x3cc42ce408d8f52) (w 0x1574608808c86df 0x23600986490a0e 0x4c046855d17e9 0xfee70d876c811b)) (q (w 0x1ea621080a30805 0x3032345c68b04f5 0x11b46154a7985f2 0x22c22c820d1bae) (w 0x1743d182df04b6 0x15c43981c101f6 0x15c4398bc900a2 0x38ca59ac1c100a2))))) (q (q (q (q (w 0x22c030845f070a 0x70416f8007001a 0x172c36d812f01c6 0x30363b783150c02) (w 0x3442615c0fb1ba9 0xe1422f4c5d8ad2 0x12f457285d09b33 0x7446eb820d178e)) (q (w 0x21b423c848e897b 0x21b605d887488f3 0x21d635080771d99 0x2b960ed89bf1d81) (w 0x714177821518b5 0x3b060a78dc09bab 0x8325cacb95062d 0x220a012c20f004a))) (q (q (w 0x46c55a4ecd829a 0x1ee43c387b502ae 0x5c414589128237 0x1dbc470828f05d6) (w 0x207430086ff0f6e 0x16ac1df811b03fe 0x14643c286ff01ce 0x17a445e8dcf00e2)) (q (w 0x2ac03b818f03fe 0x1cf425787231e0e 0x11f43da411b8db6 0x1dbc48988b7077e) (w 0x1dc08d86bd14a6 0x1ee43c380211e0e 0x1c8c39e818f095e 0x1dbc0a78b688237)))) (q (q (q (w 0x1e1c76686a11506 0x46c1df87b50f72 0x63c0ff881d0c02 0x46e391873d0042) (w 0x11b422d83851449 0x159423ece330206 0x370408d87bb0042 0x1dc0ab8dc08dff)) (q (w 0xc9459881bb135e 0x146466d82f30e2e 0x159437f86db0e46 0x294e08d87bb0042) (w 0x30a255ac35f146d 0x21d439e4b6988da 0x22c12348758db6 0xefc23687b49e67))) (q (q (w 0x46c2b287ba9e6b 0x38cc58c8dfe8237 0x21d43dc87870236 0x3cd4529876f0dfe) (w 0x35c245411b9b82 0x11b43dc87871106 0x46c43a83bf0f6a 0x11f42b28dc881af)) (q (w 0xc5c300881d0e7a 0x35c391811b0512 0x34ea06bcdc10042 0x3c1c4d785650376) (w 0x35c3b782f30236 0x11f639181270042 0x1ed237fcc8b1a75 0x1ee43c383bf14ee))))))) (q (q (q (q (q (q (w 0x21d403b847c90eb 0x11f609380d70ede 0xbcc3c3814b1d69 0x1b6c01080d70ede) (w 0x2c7c723487588fa 0x320c132893513d6 0x3b0451082590072 0x294e01082f30a32)) (q (w 0xbcc58fcec1064d 0x38ac08189349917 0x294c69d8c8b0366 0x1b6c43a811b0f72) (w 0x1dbc01082f308fa 0x32ec69d487581ae 0x2c7c529c1e703e2 0x21d415a82af0ba2))) (q (q (w 0x1dbc179847d0db6 0x35e08d802101ae 0x12d208dc2ad1bc5 0x181c328890909d6) (w 0x1f0c26783170c02 0x1eec3de87c10aba 0x12d44b98cd888fb 0x181c26786511212)) (q (w 0x74418b894d0c02 0x159462e87bb08fa 0x1dbc01080d70f82 0x14341c088da88fb) (w 0x37645998dc089d7 0x1dbc39e82910d42 0x1dbc48b8875916e 0x38c0818dce91b7)))) (q (q (q (w 0x9d41168b8f12e7 0x236c2e588971c66 0x14a401080d70e7a 0x288a23ec87508fa) (w 0x30ac4f24875833a 0x23641df87b510be 0x11f4179802091b7 0x1f0c2a38898963f)) (q (w 0x15943dd8519196e 0x53c0ab80770d42 0x1f0423e83bf0f6a 0x1c2c010873d1c62) (w 0x11f471880210f82 0x123a385c3bf0f6a 0x6cc71582651982 0xc9419382d905ae))) (q (q (w 0x1ed458f870b1bd6 0x1f042b284a1077e 0x8406b87b91c62 0x3754777470b88fa) (w 0x1e1c23e80d70e16 0x3cd44d948998042 0x226417982d71662 0x35c23e870b03a2)) (q (w 0x140c18d447d8042 0x21cc5118a248e17 0x2e8c5e4803d1133 0x7442ec820d117e) (w 0x8406b81f9057e 0x226245fc47d030e 0x8406b82d5010e 0x226601e847d030e))))) (q (q (q (q (w 0x15945e0898f0f75 0xa2478287c31c66 0xb5c0e282050646 0x4bc2e688131132) (w 0x8406b85190f72 0x226636d80e3117e 0x46c2bc807702cd 0x2c5410c83230512)) (q (w 0x1f0c2a38553099e 0x14643dc855d1782 0x22fc2b287bb0db6 0x35c01082d7038a) (w 0x8f4624820a82cf 0x1e1c0b382d5010e 0x61c01080d70f72 0x38cc44c80e308fa))) (q (q (w 0x2ecc5124167917e 0x3ec07f88730056 0x35c0b3802111b6 0xb647608dea82cf) (w 0x82e06b802102ce 0xa2408d86890d41 0x1cf476e82190646 0x71416c822d0f72)) (q (w 0x8406b816705b6 0x2c5208dc20b0db6 0x2f0412f8b871ad6 0x46c7194167838a) (w 0x46e01082f3117e 0x82e08d83170edd 0x16744738a891851 0x239a44cc51916d2)))) (q (q (q (w 0x22643d18f350e2a 0x15e42bf8547082e 0x146410586051026 0x38cc2b287bb099e) (w 0x34442c6894d09d2 0x82e08d84e91c66 0x30340978b0b14d5 0x180459a85cb0db6)) (q (w 0x157459882e1062a 0x176408d876f165e 0x11f40c3802103a2 0x226606b820b0f7a) (w 0x14042cd84531745 0x226432481d109f6 0x82c3de802101ae 0x4bc59a86da9133))) (q (q (w 0x7442ec8b8f01c6 0x2c2c59a8c0c917f 0x7442ec811b05c2 0x1ef423e81870042) (w 0x2cc246dc0d70416 0x14fc63188db1e3e 0x7441068519117e 0x18042e5847d030e)) (q (w 0x1ef444c88b7062e 0x35c08d876f0416 0x5ec50248bf8042 0x46c28c8b31131f) (w 0x61c01081d1041a 0x35c10587bd08fa 0x21cc02b86da940b 0x2e3c071803d025e)))))) (q (q (q (q (q (w 0x11f40c385d91616 0x22dc18b86010b96 0x1dbc10587bd1132 0x281401080d70236) (w 0x38c07d8dce88fb 0x289446d8b8e944b 0x1eec2b28a0508fa 0x22fc27d850319b2)) (q (w 0x180430385cb1212 0x22643e188b7062e 0x1dbc10587bd03a2 0x35e01080d70236) (w 0x46e17a8a590b3d 0x3192105c1d11301 0x11142c5447d8072 0x841058e329133))) (q (q (w 0x11e245fc0d70f7e 0x141c08d447982a6 0x127c4b684bd03a2 0x35c3df8021117e) (w 0x22fe2668816897b 0x236e28f87c3116e 0x236a28fc8bf0a3d 0x151c3b785d10aae)) (q (w 0x35c3df85070b3e 0x22fe01085d105ea 0x35c3df8b55093d 0x70c3024a0592da) (w 0x114c12f83488387 0x26dc66e831b1172 0x13e40da85d1117e 0x141c6a988630396)))) (q (q (q (w 0x1efc3dc87871302 0x8450284bd01ae 0x6dc66f82bc8693 0x149c66d886b1a76) (w 0x12f61798dc30496 0xeb21a4c3491c65 0x26020d0c4cb0342 0x141c3764a059b66)) (q (w 0xe601c8c83126a 0x246e110891b0645 0x1efc01085d105e6 0x87c2924a2581ae) (w 0x29ae06b87bf0a26 0x141c544c4511769 0x154c6c9831b13d6 0x92c5358a25047a))) (q (q (w 0xd2406b87bf0f0e 0x2a2476e4a258042 0x3782535c17b047a 0x36f402d87a31476) (w 0x375c62d81cf10e6 0x33c2838a6b0ba2 0x1ee43c385a10b3e 0x15443dc8e0c819f)) (q (w 0x14943c385531bae 0x33c2a985d11bae 0x35c3df80210692 0x35ca067c3490aba) (w 0x29ae09781310156 0x15942508b8317c9 0x1ee43c38989110a 0x1efc1a482f51bae))))) (q (q (q (q (w 0x375c701802101ae 0x35c3df802105ea 0x14840e183129513 0x153c2cb87c3116e) (w 0x17446eb8a890a8e 0x8406782e105ea 0x1dbc1a480d70f7e 0x165c28f40cf944a)) (q (w 0x34a416b41c38a8e 0x165429a853719fe 0x70c28f85110a0e 0x151c2a787c3116e) (w 0x841a480d70f7e 0x70e0678a250ede 0x2e1416d88030f45 0x28ec3da8973076e))) (q (q (w 0x141c4bd86010b96 0x1486294894d0b3e 0x1ee42cd85651611 0x6cc06e48b78ae6) (w 0x1a8420b89738a4e 0x1a862708b93090e 0x15ec20b89731a0d 0x11942318617179e)) (q (w 0x1e143db87b50d42 0x182443b86051026 0x1a8627083130ae6 0x1a842458a551dc5) (w 0x9e41a8809d013e 0x12840c78b8310a6 0x1e1c2b28dcd0f76 0x35c3df87b90e7a)))) (q (q (q (w 0x225c35e80210692 0x1dbc18986010ae6 0x22dc4c48885144a 0x148417082fb0e46) (w 0x1cf406b87bf0692 0x2534512876f0042 0x70c68883490a52 0x33c51283490ba2)) (q (w 0x364c37682d68387 0x5ec11e82f5117e 0x289401083490386 0x246413a40cf819e) (w 0x32ec2a388da8387 0x33c17c8513168a 0x841a480d70f7e 0x24c2010ca250ede))) (q (q (w 0x27ec57540cf831e 0x15842ae8b2481af 0x2c921a4c007000a 0x148600380050742) (w 0x17463a6897f0e89 0x1a861e983d1048d 0x2f9a35ec58d0e8d 0x1bb62ec8b8f0052)) (q (w 0x1594391c58f0e95 0xc940d98e2a8e7b 0x126c37847b7864e 0x1ee62b380c70182) (w 0x73c24d856512c1 0x2ed42cc89668f77 0x16343a548b78aba 0x2f9c3788085116e)))))))) (q (q (q (q (q (q (q (w 0x1bb43a387b90ffa 0x2ef446e805d0f76 0x127c26547b98e72 0x34dc46e48b78aca) (w 0x145dd8936917f 0x22fc0818ddf00ba 0x2eac264821291b7 0x11c50644c980ba)) (q (w 0x1741d683ab0992 0x346446d87b90993 0x3b2c34347b980ba 0x11b42ef48db829a) (w 0x300c02389c2929b 0x4fc0a1814d12c2 0x1cf44a686f10202 0x1eec46c49618e66))) (q (q (w 0x25343788961177a 0x1cec2b28520929b 0xb644ae86388a43 0x35b47658541080a) (w 0x145928349141e 0xd540108735000e 0x1ce437685210e8a 0x8404f80050e76)) (q (w 0x116427a89ca8693 0x163c236874b08b6 0x84c1a48733126e 0x36fc0a680c70052) (w 0x143dc813f0286 0x15943a24349929a 0x25763a5852186aa 0x123420b858f080a)))) (q (q (q (w 0xc54300846d115a 0x40c35a873305ca 0x27c3dc873b0e6a 0x31c0108349026a) (w 0x1ee46678c9d129a 0x3b2c2e84135929a 0x159c2b2855d1ada 0x18142c788130e96)) (q (w 0x174639a8733164e 0x141c573830b0b45 0x11b44dc85d10e92 0x86c6de45d18d6a) (w 0x326c2e88e4a929b 0xd24081813510be 0x14407e86f0826b 0x1af21a4c13500ae))) (q (q (w 0x163c39945d1971e 0xe8c48a84008d7b 0x35b43008621115a 0x163c3a5855d11b6) (w 0x1cd40a6874506aa 0x1cec39e8021029e 0x1cf41fe81bc8e7b 0x1cf62368458837b)) (q (w 0xf5404585d10e95 0x206c0de87330e7a 0x14402b86f10692 0xb343dc86b5026a) (w 0x1cfc3dc8434826b 0x141c5744135826a 0x1bb46628b24837b 0xd2608188d10936))))) (q (q (q (q (w 0x3ada1dec3bd0e01 0x198c16c45d1885a 0x11b417989eb08b2 0x115c02284588ddb) (w 0x1ee6083863c808b 0x66c3cc8a991792 0x217c0e7890490bf 0x217e0cd87991532)) (q (w 0x217c17a82f91c45 0xf471b485f8326 0x15a42b788db8426 0x24160e7800d10be) (w 0x83464281ed1c45 0x3014143491584c2 0x25ce2b1820292c3 0xde43738db10f5d))) (q (q (w 0x140402b805b01c6 0x36dc2ec81d11746 0x14024e5c96d0fca 0x18843f58c3f06f2) (w 0x288c18a86010b1a 0x1fc44e582e1059e 0x15b42b787bf12da 0x8fc31e885f0ad2)) (q (w 0x24164b9877b120a 0x25824e5c0e30e3d 0x217c4828287122a 0x24160e88d1e90bf) (w 0xf431e485f90be 0x245642f82131afe 0xb7c48a819b0f71 0x1b9a3dcc85f1952)))) (q (q (q (w 0x3124028877b10d2 0xa04109820d1de2 0x1e6417087b9046e 0x217c654809f0fb6) (w 0x84c01e8ef08f73 0x1ee416b82db0502 0xa06482885f0f32 0x1e663b382930e9d)) (q (w 0x1ee63a58b030dd1 0x1d2c3be897b0fe9 0x2e440ea8b0c8fb7 0x113622686cc90bf) (w 0x1162482ca9d0db9 0x14d416c89158b32 0x28fc0b649618a6e 0x1044de4a0d871a))) (q (q (w 0x16e44294a0d941a 0x289629b859e8b73 0x16343ac87cf05ae 0x7b40f881e70b22) (w 0xa2476b4a3f8f96 0x284c057877119b6 0x2d0c11680e30dba 0x140c0f582d705b6)) (q (w 0x284e0c7817916de 0x2a261448323100d 0x21745098025087d 0x1cfc0bc8b6f0b3e) (w 0x63c6d64a138f92 0x71436e85fb0e4a 0x15e416b81030d02 0x284c2a3853712c2)))))) (q (q (q (q (q (w 0x35143e688051512 0x1cfc3e887c90f6a 0x2dbc2ae85650ace 0x16343ac87cf0ad2) (w 0x1f2c0bc8a3f0b22 0xd961b284ca8e4b 0x165423a8a3b02b5 0x86c5e34a138b36)) (q (w 0xc6c27988f8947f 0x1594299853f0942 0x39ac0f38d529513 0x2ad445c4a999302) (w 0x7d60fa85a29613 0x16dc18a82c30cc1 0x74c2804b0d8c16 0xe8464843898712))) (q (q (w 0x215c1628950963f 0xb0c1658b96964f 0x9c5d78172966b 0x28dc68c8385107e) (w 0x4bc161880896d3 0x2ddc2454809964e 0x1e743ef822896df 0x3ca4785422988da)) (q (w 0x8a43d88b33085e 0x1be450742299e1e 0x31025c2c00d020a 0x3a0a5ddc21f0442) (w 0x37c06d811504c6 0x253a131c0bd0ac2 0x38025dec3fd0142 0x1f7c1e5835106c6)))) (q (q (q (w 0x141c3f8850d0f3a 0x2f9601d848d0f9e 0x30d2602c0f50f61 0x1402606c7c11a1a) (w 0x2ebc4e7856b12da 0x30a6716847508ae 0x157c2b68c0d0e95 0x12345f2850112da)) (q (w 0x13f461485a10222 0x2ffc374803b1c5a 0x2ebc317845b01c6 0x2f9623a84570782) (w 0x4443a5848d1819 0xec2af85a10ada 0x1aba606c0e308ea 0x15c4686886d1562))) (q (q (w 0x13043574c298f82 0x30a42b1874b0ff6 0x444743877d091a 0x16741708305060e) (w 0x38c01d87df0b42 0x30341eb83ed17ca 0x18bc22b83c1139e 0x116c5d78bff0dd2)) (q (w 0x21f41d744c188ea 0xd8c28387f1180a 0x22544b6809b09f2 0x2ebc317845b0076) (w 0x2f9423a84c1166e 0x26e260856b1c5a 0x26c1c2848b1911 0xee23a8e2d0076))))) (q (q (q (q (w 0xee44408b6f0ec5 0x11d444a8e2d076e 0x1274549409b8eba 0x13061a58381162e) (w 0x1d545a88b691e55 0x38b426083510136 0x26e23a88950eba 0x26a118c2311aa5)) (q (w 0x211a04dc03b0b1e 0x1fec746487d8a0e 0x160c2b180e10e66 0x33a42ce8ae90b0a) (w 0x38c07781150222 0xb8423a809b068e 0x38601d858f10de 0xf5c042807f01b9))) (q (q (w 0xd1422282b90ac2 0x2843fc407f868e 0x158c39941159b6a 0x2ba403f8e8d022a) (w 0x4561a3858f0eba 0x4523fcc3b51101 0x21bc170809b112a 0x11d40708df51a82)) (q (w 0xf5a08ac03b0b1e 0x25f23fdc3470ac2 0x13ec10288811aa6 0x19242ef8f2f1a62) (w 0x167457487fb0b06 0x116c1c28347166e 0x37d408a8ce91c5a 0x38623a809b01c2)))) (q (q (q (w 0x168a08ac0ef153d 0x372070c47501c2 0x350c3aa40bd817a 0x38b454f887f076a) (w 0x2cdc7078881068a 0x38b4283876308ea 0x3842cb803b0b1e 0x26c1a3855b04d6)) (q (w 0xec2c7887c8ff7 0x272a43ece2d01c2 0x1343a78123053a 0x21f4440848f02aa) (w 0x45467487fb1d1a 0xd1473c855b04d6 0x11d404d8347166e 0x165c01d858f1c5a))) (q (q (w 0x3b44399404d81c2 0x123c0a4856319d2 0x1584549411588ea 0x220462c8347070a) (w 0x11d404d804d022a 0x38b407085070ec6 0x2dac026c03b0b1e 0xd142158262822b)) (q (w 0xe1462c4123868e 0x4440918a9304c7 0x1d7444a8e2d10fe 0x11d47078881068e) (w 0x444131845a8223 0x11d408a8e0f1102 0x38428387630136 0x44601d858f1c5a))))))) (q (q (q (q (q (q (w 0x2e4c49f839308cd 0x163c3a8875b1cc6 0xa7418986051026 0x220208ace8d1cf2) (w 0x42c2b081151642 0x4545fd8868822b 0x26c23a82e110de 0x444093803b0b1e)) (q (w 0x13602684750b42 0xe143aa8a090ff1 0x1d8c0268ce917fe 0xec2c780e10a0e) (w 0x2f6a01dce2d08ea 0x1762026c31b054e 0x26e0e8820f035a 0x386149891910a5))) (q (q (w 0x44617d80ed05b5 0x4560bf817b0891 0x215a091c2910d11 0x3a0416b42638376) (w 0xb845cb42a7993e 0xa9e64f82a701c6 0x10ee21d8441133d 0x315a3aec2fb11dd)) (q (w 0x151c41047fb83aa 0x14b429886fa90df 0x2a0a43fc9a910fb 0x143444c41918322) (w 0x22661588cdd0aae 0x28ba2f5c5eb132d 0x24fe28088ef86f2 0x32a504c0af1e31)))) (q (q (q (w 0x39841068a9f842e 0xed43814b37846e 0x11ee23d8a7896a3 0x56a53cca0b1665) (w 0x74427d4b6b8be6 0x1d4c2c7879c96df 0x1e0e492878297cb 0x10fa094c5cb0251)) (q (w 0x24d458a4925803e 0x13cc45b4bfb835e 0x65c26d8bc70996 0x29420244db96fa) (w 0x5025bec41f116f 0x2f1e02e88710102 0x26ca5e2cbc50e91 0x301617988f91c3e))) (q (q (w 0x372606c54f0e1d 0x2fd2155c2ab088a 0x11cc5a94c299bf6 0xfc42458f0c9857) (w 0xfc661587f111ce 0x64c10d861102e5 0x15641f58c41136a 0x16c38c4c358f3a)) (q (w 0xb64082862f1893 0x156c57a835104d2 0x11c461a4c578f3a 0x30d67518c2b18ae) (w 0x2c0467f83eb1651 0x31642368c8898b3 0x1f5c2b78c95186a 0x11b47844c359c5a))))) (q (q (q (q (w 0x320e5638b3e98bb 0xa4c06e8d83084a 0x38c3e78d2b19ce 0xb6424588df1406) (w 0x9a41328a5904d6 0x2f3433184110816 0x31745808cff18b2 0x1d2c3fa8e2d17ea)) (q (w 0x200c52c4269986a 0x3a135c55b18ae 0x18bc02d89b9129a 0x15641f589b511e2) (w 0xfae3ce8b0104d6 0xfac1fa847304d5 0x9a671687d704d2 0x1494135c21b1881))) (q (q (w 0x1e742cc859500ce 0x2a4c5ba8b2880cf 0x155c04683a100ce 0x15842c185810aaa) (w 0x33ba033ce2d04d2 0xb4c6c3426989be 0xfd61348c4087d7 0x11b43e783b70119)) (q (w 0x191c148880c8817 0x105c22283751b06 0x1fb42b1874b0816 0x1e743eb847308c2) (w 0x102e1258d2b08da 0x102c5978cd707e9 0x86c6fc43f59c5a 0x200e02d8b248817)))) (q (q (q (w 0x2d41698211000e 0x15c41518e610326 0x26e6716821b0816 0x253252cc1031d71) (w 0x116c317838d00b6 0x102c2b84b758936 0x86c1f58b751b0a 0x2e8440d440b8f3a)) (q (w 0x1f3c02e8b3316eb 0x64c4dc838d0422 0x116c205856f0546 0xfd458087f50fae) (w 0x86c1f582fb13d6 0x19c2d082f91882 0x2a1a151ce2d0f3a 0x102e20e8293158e))) (q (q (w 0xa8c17a80670b41 0x29443a542a39c5a 0xfd43fa8e3319ce 0xa8c23687cf08c2) (w 0xbe41358e029373 0x3a9c620426b85ea 0x9ac6ac879d1172 0xfd43eb8e2d0546)) (q (w 0x10945de8a72986b 0x37b406e8d8312c6 0xb64657822d04ba 0x26e41b1841508a2) (w 0x11841fa87f519ce 0x11b43e7879d1172 0x1f5c71682a304d6 0xd224dccc350e96)))))) (q (q (q (q (q (w 0x333c4dc8a0300ae 0x4cc63d862f130a 0xa8c1358c5b039e 0x5b2099ce2d0f3a) (w 0xe3416c823b1892 0x316c0e7813308a6 0x9ac3ce88b908e6 0x30d43eb8e2d0546)) (q (w 0xd741e989b08267 0x3bec357802102ee 0x105c212841d0092 0x182443b83751922) (w 0x34ac0278293062e 0x30d4099821d0a3a 0x11843fa87ed0e96 0x11d43ce88b908e6))) (q (q (w 0xfd46ac846d0f9e 0x1f5c151826b0b3e 0x1aba024ce2d00ce 0x359452b82891d36) (w 0x9ac6ac821b062e 0x66c4b98d2b0fae 0x191c305856d016a 0x9bc4a7841d090e)) (q (w 0xfd43fa8e2d0092 0xa8c23687cf08c2 0x13c7888210809f 0x1242b680b50336) (w 0x1fd4151846d0f9e 0x278c0dc404987ea 0x13bc2e682a90ca6 0x3094396812f0d5e)))) (q (q (q (w 0xd54071810319ce 0x1fb47168bf5164a 0x2f62027c007000a 0x3741f68dc515f6) (w 0x13841a888b905ee 0xaa405d82870372 0x2a3429340678f3a 0x30ac0338d83053a)) (q (w 0x11340ec8449009e 0x253c3f18d451a56 0x1f5c2b682030ade 0x15cc716826f0092) (w 0x6640ec8448809f 0x124027856f1a8a 0x664033404f9c5a 0x1f3c35784491e52))) (q (q (w 0x113420e842103b2 0x15bc4a78d451a56 0x1243eb804f0406 0x158c3fa8e2d04de) (w 0x19e2368834809f 0x11b43ce87d71bfd 0x38c5db81728267 0x261c5fa8a451d46)) (q (w 0x19c0998d83184a 0x1f8c024879d19ce 0x5de2368e2d0ada 0xa143178e3711a1) (w 0x5dc4b381030df2 0x7642368f290892 0x253c6a28d2b0f9e 0x15b410180b50ade))))) (q (q (q (q (w 0x9bc2b187f5009e 0x91a027c0491c5a 0x11c49c81779366 0x17bc37c8b0f0373) (w 0x6e2135c9670206 0x6e622c845b0df2 0x41c1698d5903b5 0x5fc64341b98372)) (q (w 0x307412f8b308547 0x122a1a4c2a30b42 0x2cca1fac351120e 0x11b479483f505ee) (w 0xd221fac7d70f3a 0x1df417981b98372 0x124716846d07ea 0x13c0dc43f5809e))) (q (q (w 0x2c3a226ce2d0092 0x76c3dc80211b0a 0x290422d826b070e 0xc4c30085cb16ca) (w 0xbcc17c8d2b0526 0x9ac673844d05c2 0x13c3a580491c5a 0xfd61fa87cf0fea)) (q (w 0x13641498ee90fc5 0x38b425e85271a56 0x13c3a58049087e 0x1f5c1fa88b90fea) (w 0x1e74670404f8f3a 0xdc676804e87eb 0x1f5c1fa8b2f0b46 0x310201bce2d009e)))) (q (q (q (w 0x2cbc01b82f919da 0x38b43eb804f07ea 0xe45098324806f 0x2eec0dd81b90236) (w 0x26bc179824b1b86 0x1d2c76780a10efa 0x34c093843f1c5a 0x34aa027c0370092)) (q (w 0x25cc4a787f51216 0x13e027826f0ac6 0x23422284371855 0x25221fac7d717ea) (w 0x1f8c0c788ff015e 0x1d2c024843f0abe 0x207406781fe886f 0xc5c47b8601015e))) (q (q (w 0x1d2c024843f0526 0xdd2067c4370fea 0x1ee420e85cb0c7e 0x8cc47f444d8f9e) (w 0x84498842b031e 0x6c412e8461089a 0x2eec5f68c1d0372 0x33c3be82f31b86)) (q (w 0x1fb43ce8e2d0fae 0x49c0248037087e 0x1fd43a5804f0d5e 0x11cc58040cf886e) (w 0x33e21b80cf0373 0x11b41ba841d0f9d 0xbdc04e437588c2 0x2ec0ae80df01b2))))))))) (q (q (q (q (q (q (q (q (w 0x45405a81b3000e 0x4cc0ec87cf0892 0x191c1ba8b011786 0x1b343fa8d2b003e) (w 0x158c2b78973129e 0x1abc067826f0ada 0x1c447168127009e 0x10fc3f687dd0f36)) (q (w 0x57a027c049006e 0xa1409e848b01ba 0x1b3469582f704fe 0x25cc58e83ed03b2) (w 0x9ac4b38bc30ade 0x38b402786e90206 0x283a067c049006e 0x2d458e80050c76))) (q (q (w 0x38b4081856d0ade 0xe340238b0e822b 0x2f2c0d04133970a 0x2c7426c845f0266) (w 0x3b8a0d0c49f0ae2 0x2d0c4d88d2b05c2 0x113c747862f15fa 0x18ec4d1835d070e)) (q (w 0x11cc0d0892f031e 0x4543a5843f0206 0x11c423687cf0fea 0x1e743eb80cf1172) (w 0xdc02786e91c5a 0x3a144e143ed8092 0xfb45c28133161e 0x40c3fa81150342)))) (q (q (q (w 0xdc716804f0dd2 0x1f5c45c84730092 0x11b43e784710f3a 0x3a3c5a14115819e) (w 0x4cc79b8ea30b36 0x158c2b08b1d08be 0x33c2398471022a 0xdc02786e90206)) (q (w 0x1243ce8e2d0fae 0x126083862e806f 0x1a0a027c18f096d 0x26941518b0f0a2e) (w 0xd8c21584151292 0x28405786af0042 0x1c002879d013e 0x33e1378347068a))) (q (q (w 0xd145748bef0691 0x157c3fa4115868e 0x4521f6c7ed06ea 0xfb42af87db05e6) (w 0x24c40fc80371c5a 0x63c300863f0fc6 0x9bc09888ff0b96 0x38b401b81f9019e)) (q (w 0x107441140cf8fae 0x92423e8322822b 0x8a45fa424985e6 0xfb601b89da8453) (w 0x2f6c5f7859705ad 0xd1c1a288e715d2 0x2fbc1518516886f 0x11b41f687ce8893))))) (q (q (q (q (w 0x1c4a4843707db 0x12de1378e2d006e 0x1fc41da8c4917e9 0x1f5c3ce8a790f9e) (w 0xdc1a280cf087e 0x1184236844c819f 0x12dc06787f5086e 0xdc3f68e2d04de)) (q (w 0x30a2067c127000e 0x10de23687cf006e 0x10dc1b0891d1249 0x1e6c38883750c8e) (w 0x1fd471987ed0fba 0x1d2c2b182031a56 0x13b466c4437819e 0x61c0cf81fb0fc6))) (q (q (w 0x242401b87f10fda 0x2bd4473419f8bce 0xa7435780bb050e 0x1fd41a383450512) (w 0x4ba226c0370e3e 0x1fd4226819f0b9e 0x67c48e843e833f 0x2ca422c836101c6)) (q (w 0x158c1018d2b086e 0xd1c1a2800707ae 0x1d2c2b780cf0e96 0x15bc59240cf819e) (w 0x14062814300b2 0x91a0cfc103000e 0x1449c81db02fe 0x34dc5924203800e)))) (q (q (q (w 0x80c02b8a030286 0x1ba4081819f161e 0x1c0028e2d019e 0x1c1388bd8819f) (w 0x1e743eb80cf1172 0x40c3278ce6833f 0x34ac149819f01c6 0x2b7422487f51556)) (q (w 0x1f5c06788b9006e 0x38b4719874b0f3a 0x9c61dc8bf4833f 0xdc3f8819f16a6) (w 0x1e743eb80cf1172 0x40c1018b0e833f 0x4a420a4203800e 0x1f6c1b482f70c02))) (q (q (w 0xf2c5558cff1a56 0xdc1a88add0892 0x1e743eb80cf1172 0x38b41018ce7033e) (w 0xa9c58585a28253 0xbde7168aab1a56 0x34ac3ed8e05054d 0xbcc1a444379c5a)) (q (w 0x180428a81db086e 0x4a409785cb05ee 0x33c45c8007000a 0x339c21f879d0fae) (w 0x4a60718e2d0406 0xf2c1a8839905ed 0x339c0948bd908b6 0x1c716843f0406)))))) (q (q (q (q (q (w 0x1e743eb80cf1172 0xdf41d74129833e 0x8a417bc05b06d2 0x4a40cf80370fe2) (w 0xf2c48f8cfe8453 0x67c094822906a2 0x1e743eb80cf1172 0x67e2b783f08253)) (q (w 0x1f5c45c803706a2 0xbdc5a942298f3a 0x1f5c06788b90452 0x3c2a114c1290f3a) (w 0x8a61148bf5006e 0x4a208bc11719fd 0xb44153434992e6 0x32d408185a319ce))) (q (q (w 0x1c002856f164a 0x1e743eb80cf1172 0x8a421f8e2d0252 0x2d4a114c3491a56) (w 0x33c45c82290ade 0x8a6094879d0fae 0xd443f8811717e9 0x1e7406788b90452)) (q (w 0xd440cf80370fae 0x33c45c82290252 0x33e01b87d70f3a 0x3a8a08bcbdf0c5d) (w 0x45c6148e2d0ade 0xdc0678e2d03f2 0xe0c5e688e68253 0x4a43e7846d08b2)))) (q (q (q (w 0x41c152817b006e 0x33c0fc81170fae 0x122094c5631c5a 0xbe46204049820a) (w 0x67e2c084e30b3e 0x6ec0c880dd0d5d 0x63c2c585991792 0x64422286ae8323)) (q (w 0x67c0e182890522 0x2f643f18449031e 0x2f9c03e888b136a 0x1be42af822d0476) (w 0x1e743eb8939170a 0x4a43a581f9006e 0x33c3178e2d0092 0x22e41c18adc8323))) (q (q (w 0xbe40e482dc833f 0x158465c8c008387 0x33c024851719ba 0x6440cf83450252) (w 0x1f5c716879d006e 0x5fc12381c2833f 0x1240c8800d033e 0x6460948e2d019e)) (q (w 0x2f6c123817f1781 0x13b4330419f9616 0x12464f41c399b2 0x4a4006819f019e) (w 0x26d20cfce2d006e 0x38b449886f906ea 0x70c0cf862f0fda 0x182440e890910ee))))) (q (q (q (q (w 0x1fd43ed86010c0e 0xc34094874b0322 0x33c01b87f10fda 0x161437f412983f2) (w 0x3a3c11d8b4710ba 0x7e4317811703b6 0x1df417982d915fa 0x38b406780490252)) (q (w 0x165402687ce822f 0x72422d8bc108da 0xb6408b800d008e 0x4a43be82f315fa) (w 0x38b40678049006e 0x45e1cf87f0809b 0x45c1c18a0d08b5 0xa9416f895517ea))) (q (q (w 0x1f5c006849b039e 0x33c02480370f3a 0x45e716804d087e 0x1fc45fa858301e9) (w 0x364c1e7855b006e 0x45c31784590116 0x3d671680cf0092 0x360c55f86311b69)) (q (w 0xd4453c807f0f9e 0x158c3a580f51116 0xf043ce87d70ab6 0xb846c28e33079e) (w 0xb6417c8d931882 0x45c31784590116 0x3d671680cf0092 0x3d44738cb50b39)))) (q (q (q (w 0x18bc7168d85006e 0x1f8a07ac0cf022e 0xfb407a411786aa 0x59c16c40f59a56) (w 0x3d4094c2f315fa 0x33c024804d087e 0xde01b8e2d0fae 0x291420180e70785)) (q (w 0xde46c183570146 0x282c4b28443071e 0xed43e58b33082e 0xc5436186010b96) (w 0x38b43eb82e105f6 0x1e543c987090faa 0x18e431480370b1a 0x168c65a8a78809b))) (q (q (w 0x13413e80cf88da 0x16343ca87d70fd6 0x122a026c3fd006e 0xedc3e5846d0b12) (w 0x16343ca87d7009a 0x1554679404d806e 0x107424340f5868e 0x16843e5846102cf)) (q (w 0x64601b858d1476 0x168c62c8cb50a2d 0x6441db87cb08da 0x1fbc32383a107fa) (w 0x9ca0cfc0370b1a 0x1e542cc855b0696 0xbd41d080370b1a 0x27bc52341c39c5a))))))) (q (q (q (q (q (q (w 0x11b42ce8cb51e4e 0xff401b858d0f2a 0x26546e342298742 0x8a43e5841d090e) (w 0x1b0c30085cb0386 0x38b417082fb062a 0x191c3c987090faa 0xdc2c6804d0fde)) (q (w 0x11b423d8e768387 0xedc0bf87cb0ab6 0x1fbc0e18191033e 0xdc2c68e2d009a) (w 0x3322026c6470742 0x1f2c2368a3b18b2 0xff401b858d076e 0x182c18a82e10742))) (q (q (w 0x345ef404d809a 0x226c2958ab0833f 0x11dc0718ce7053a 0x2ec14280c51b06) (w 0x38b41798d2b05c2 0xdc2c685630fde 0x50a0e1c56f1c66 0x39c019422980b2)) (q (w 0x28c30085cb025e 0x1c2443483150152 0xbcc69582e10f26 0x365c0d382fb0d86) (w 0xbd401b858d05f2 0x8a467380191c5a 0x70c14382d1164a 0x6642b781d91c66)))) (q (q (q (w 0x365c0cf879502e6 0xbd401b858d05f2 0x13467340339c5a 0x38dc1428bf50286) (w 0x76401981071d46 0x34ac17c856f1c66 0x38b40cf856305e6 0x15bc0ec827e8067)) (q (w 0xd1c1e58bd8809b 0x11b45c987ca8147 0x13401941c388c2 0x136716810705f2) (w 0x27c08182291649 0x14ac3d4840319ce 0x38b471984771422 0x9ce6c180370b1a))) (q (q (w 0x204c02681730ade 0xc4c3008605115a 0x67c01982890552 0xbcc69582e10f2a) (w 0x38b417a82f91b2e 0xdc2c685630fde 0x13611f8e128067 0xb4416782831649)) (q (w 0x1340b980bb050e 0x236a0cfc1930552 0xaa4026819f039e 0x365c01981930f2a) (w 0xbd401b858d05f2 0x2fd2026c56f1c5a 0x40c46e856d022e 0x100c3d4809f19ce))))) (q (q (q (q (w 0x14ac30088ad0802 0x11dc14e889b0626 0x15bc719804d1b06 0x38b41798d2b05c2) (w 0xdc2c685630fde 0x2ccc49540338066 0x2942988403082e 0x22b40698e33152e)) (q (w 0x1d1c14883130c02 0xb8401b858d0066 0x13671682f31a56 0x216467341178ac2) (w 0x70c6c2824714b2 0xbd402681170fde 0xa4418986010b96 0xdc2c680330e8e))) (q (q (w 0x38b41798d2b05c2 0x109424587ca809b 0xbcc69582e10386 0x105c01b858d1c5a) (w 0x2ccc2b0892a8327 0x34c20b81930fde 0x339a069c0370b1a 0x14b44d580a104d6)) (q (w 0x45c3f781c31136 0xb84148804d01a6 0x1d1c71682f31a56 0x13601b858d0066) (w 0x17bc37c8cb91d49 0x34e081820312ce 0x840c7856b0fc5 0x26ac44b80af10a6)))) (q (q (q (w 0x226c189852d0c02 0xcc3a3829305c2 0xbcc69580370b1a 0x197c3e541179c5a) (w 0x34ac170846108da 0xdc2c68e2d05e6 0x45c0698ce68327 0x64c17a8795087e)) (q (w 0x163401987470526 0x38b41798d2b006e 0x5346538bf4822f 0x26ac04f813d11ba) (w 0x1aac170889b0a5a 0xa4c0818117009a 0xdc2c680330e8e 0x45e71682f31a56))) (q (q (w 0x43a0cfc4310915 0x371c2df8d73012a 0x840cf87cb090e 0x21dc05580a7015e) (w 0x182467389ab0b92 0x14b42a585490c06 0x64c44d8313022e 0x1c243ea87ef0526)) (q (w 0xbcc69582e10f26 0x1d1c71682fb0d86 0x163402686ab0066 0x163441d4095806e) (w 0xbe46cb8269006e 0xdc2c68e2d05ea 0x29ac6e340a7812a 0x11842e580d319ce)))))) (q (q (q (q (q (w 0x29c18a88cf0c02 0x1e543c987090faa 0xbcc69582f505c2 0x1d1c71682fb0d86) (w 0x29e01b858d0066 0x1f2c23684430915 0x1343558095014e 0x101a04ac0370b1a)) (q (w 0x19c04a40a786aa 0x172c5358844821f 0xa4c21183130c02 0x158460f8e32822f) (w 0x43c3e581170fde 0xb843c987090faa 0xbec36182f31a56 0x163401987471c5a))) (q (q (w 0x10520c9c095006e 0x2e40b941c3889e 0x329a134c14318e2 0x17400b8bf5146a) (w 0x40c24d826900ae 0x365c3ca819319ce 0x1aac01982f505f2 0x38b401b858d009a)) (q (w 0x275c0c787e28327 0x166c1df87eb1b2a 0x45c673826b1172 0x1e543c987090faa) (w 0x1f2c0c9843f0d86 0xcc3a38293021e 0xdc2c682fb012a 0xbcc69582e10fae)))) (q (q (q (w 0x34c0ae41179c5a 0x1fba03cc59900f2 0x163408b82698ac2 0x23ec6bc426b806e) (w 0x385456e427d813a 0xd1c1a584710aaa 0x34c4348ce684ff 0x2d7404f82e11172)) (q (w 0x9ac0ec827f04fa 0x34ac0c981170fde 0x1343558095082e 0xbd417c8d970066) (w 0x16343ca82f305f6 0x34e3eb8e2d006e 0x34c27180790b15 0x45c3f782b904fe))) (q (q (w 0x64c0198795021e 0x1343558095082e 0xbcc17a82f91b2e 0xdc2c68e2d05f6) (w 0x3140a140338fae 0x3972026c10300ae 0x204c508407985ee 0xa7441440958b9a)) (q (w 0xdc2c68d8308ee 0x38b40818ce701c6 0xa8474d40d39c66 0x15bc2b187ef01a6) (w 0x5c0bf8c1d0336 0xcc16c8107020a 0x43e01b858d1c5a 0x2ec0cc82a9050d))))) (q (q (q (q (w 0x342c23982aa822f 0x3a1c42e85a318ca 0x1e5405d81171b2e 0x41400b80f905ae) (w 0x1fba08bc2d9020e 0xb642b1856f01a6 0x1634019810f022e 0x43e3eb8e2d006e)) (q (w 0x43606a810d0625 0x158c3f741179472 0x15bc401894c8327 0x3a1c0f581db170e) (w 0x1411f87d705b6 0xcc716823718ca 0x6642b780d28333 0x43c01b858d0fde))) (q (q (w 0x158c0cc40d38ac6 0x336432181908333 0x35643f588230a8e 0xdc2c687ef0066) (w 0xfcc06f426b8a06 0x9ac6cb815d10da 0xc34409856d0fc6 0x1b3471980bb047e)) (q (w 0x34c144856318ca 0x43c11b80370b1a 0x37206fc0331c5a 0x19040c88dc5134e) (w 0xa242b187ef01be 0x8dc01980370b1a 0x38cc06980bb021e 0x64205dce2d0d9a)))) (q (q (q (w 0x204c2bd8547167a 0xdc2c687ef1062 0x38cc05d85630066 0x269c59940bb824e) (w 0x1f5c05d8a3b019e 0xcc01b858d0f2a 0x2ee716810f046e 0x10740c9406780ce)) (q (w 0x163405d80670f96 0x339c2b78e33006e 0x38b408781990206 0x41c2b78e9480cf) (w 0x43c11f8067002e 0xcc01b858d1c5a 0x1fba033c9731a56 0x2ee6c18ecb1906))) (q (q (w 0x1d1c20b8431085e 0x1634071830d00ce 0x38b40818ce7006e 0xa4c48b40d38916) (w 0x2a1c3f780df8b96 0x1f5c0698e33019e 0x38c03387470f2a 0x40c67380370b1a)) (q (w 0x38b2067c0331c5a 0xa4408b40d38892 0x34c1fa8d831256 0xe842e186010c7e) (w 0x33fc3f785cd0b96 0x32d420580af150e 0x1d1c3ca8e33139e 0x1b0c08280e300ce)))))))) (q (q (q (q (q (w 0x168c0818ce701f2 0x1f2c01985a11c5a 0x34e01b858d019e 0x339a009c4290025) (w 0xa4c71681031396 0xdc2c680670e8e 0x1e543eb80130fde 0x4e06980370b1a)) (q (w 0x105c219842b0175 0x19c3a387950fae 0xdc2c680e3061a 0x34c716810319ce) (w 0x99405e86aa8177 0x151c3f7855b1282 0x4b411986aa817b 0x99434085d3167e))) (q (q (w 0x2ec2b0855b017a 0x4c79883cb06a2 0x19c3a387950fae 0x414083801701c6) (w 0x342c2d1810319ce 0x38b407c80330b42 0xdc2c680cf0f96 0x33c3e5883b01a6)) (q (w 0x3072009c0370b1a 0x145428887eb00f2 0x33c3e580d30026 0xcc2d185a117b6) (w 0x414083801700ce 0x4e71680370b1a 0x5c1db89ed0f59 0x22e47168105020e)))) (q (q (q (w 0x1f2c22987950fae 0x1634009807988da 0xd8c4934013806e 0x28405786ab0042) (w 0x2ee3a38795013e 0xdc2c6846d194d 0x280c5a140bd97ea 0x2f6c2cf40cf8406)) (q (w 0x22e2069c2d90892 0x19a4355410f8e32 0x63c4898ecf0512 0x15ac21f815d0fc6) (w 0x339c087805b0046 0x1e5471687d7019e 0xcc18680670e8e 0x163423a846d08e6))) (q (q (w 0x362067c0bd006e 0xa2435582dd11f6 0x26bc47b8ecf0376 0x10fc673815d015e) (w 0x38b402d802300b2 0x11d4236830d0066 0x38cc38c80370b1a 0x19c3a380bd019e)) (q (w 0x22e401980131576 0xdc2c687950fae 0x339c61187e2817b 0x1aac3f78c710abe) (w 0x19c3a382910526 0x38b475180171c66 0x10fc01b858d017a 0x1d1c5568ce6819f))))) (q (q (w 0xdc2c68e3300ce 0x35240a140cf819e 0x45e48c8a9c821f 0xa2414880dd0d55) (w 0x8b403e8397022e 0x339c06787fd05b2 0x38cc7518017021e 0x19c3a380331c5a)) (w 0x16343ca87d70026 0x67c0bd006e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1522279351851835399),(1,15089733908562725388294),(4,1026919682631073927),(7,68915929865478614002499726),(9,133056611704897),(11,1053922586415644778),(15,130869909619371662761017375),(16,14362787926),(18,8486322025807343861928),(25,16242262205),(27,16242262130),(28,8892172918375295860908),(29,133053390495882),(34,8117513250619136376978),(36,1089973924563828850),(37,39216972464638635146480076288618102922),(38,842273747377578119),(39,3800421123141765816351),(50,113261375897743),(51,16242262199),(53,202326046220401),(54,2028471240184499819158772492877830),(57,103375628089503363965288518),(59,963870386419859479),(60,1089999767516438634),(63,616567287988871729611703394457),(70,136905372663886),(74,10588976097641707798553),(75,29058392090),(77,1058448728514699406),(81,1026938926836236442),(83,8117031311027879731231),(88,1085469777194246313),(90,9150620989088540336225),(93,38884543786094900996363925019605327895),(94,1089999767516274753),(95,7637776301465502171283),(100,7932924206644854997131),(101,1026919683100868776),(103,73148646158324740425629761),(105,4908937406032248790944613106139282),(107,614091408205525448630606684354),(111,157788039290935),(112,544971292731129894),(120,73449401725068867697614982),(122,1121521665836597436),(134,6491064347701306574378929165115414),(135,6936818032266620067982),(136,102815747006621),(138,113643491678320666228826199),(141,129754922918058),(142,35365286459710967164330002),(143,74962330125716158634492085),(145,292764215704543257),(146,846764701547470988),(148,599235523197404084128191996058),(153,4908922542289296696632904504426650),(154,100067303481398),(179,1585333595798208599),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,873793445264703622),(187,1089992068317995154),(194,107214464712872),(197,2089335797133173826439968242941962),(207,123709823836313),(208,185597739801551697454185843482456482435387086972764314),(209,1035927981531660455),(210,1035927981128999046),(212,36271648864092855810228258),(216,1013416031648391321),(220,136355684163789),(222,9150675064176684794068),(223,2170465435547780508135207559380998),(224,14362820694),(225,8154433776310258548886),(235,71335294236807155785498762),(236,8929278091647650201771),(237,1053937981860438154),(238,1053956124741828779),(239,1053944579064422538),(250,120958896939149),(251,74960337634145321691955320),(261,1085496717980688559),(275,131954281685166),(276,932332544376094855),(279,75264524660125466055213250),(280,16175161513),(282,11289920815357093109778),(290,837769598330101906),(291,1089971177462849682),(292,73148719819185400613044399),(293,16712081601),(297,930967483754975380807849967682),(298,1585401225091489880),(299,72846451628433328230121641),(305,94011398545434),(308,128657289838698),(312,133056612122737),(313,511841509254833798907711665075583485681720),(320,1080966727188471920),(327,175926222970921),(335,9150593984536695742522),(337,1089973926376087722),(339,842270991215616031),(358,15100797085),(371,1117025763595878580),(376,106115422896285),(379,968387733096882311),(382,8412728719690920632473),(384,1058470171139063982),(385,188030850195478),(391,136905506914492),(397,134156257861819),(398,9150639020532969963609),(399,869290946692645017),(400,131956832059494),(414,1805998431794724930),(428,1441218405574606903),(429,1468229558850871302),(434,8560329705973458714759),(437,73148682988747097684164743),(438,963883583378350214),(439,1099010814995218638),(445,1486246156249423882),(447,129206509478086),(449,120960037904523),(452,1058470171138973835),(454,1053955576194228362),(459,8412710712440109154446),(461,13624508557),(466,68916704750315353595338895),(478,1747451637511389250),(482,9003002005453882687644),(483,1080977173152276544),(484,1522279351851835410),(491,1089988771796639890),(497,3246919721736663646228),(501,7158187983745028841627),(509,9150512907648506642489),(516,869282149592932502),(517,544730190870670862693202911258),(519,1026938926433157259),(521,896316391606640786),(532,9187505488733838868674),(533,8412692696941886718105),(538,113261912268854),(540,8892389055966795538488),(541,614091408168631960483187409049),(542,129207180583113),(543,1425454),(546,9187505488733100589209),(548,73148867591322213893497014),(554,9150404801458388541468),(563,3689767695691844960284),(565,129207717437594),(572,1026944423119003801),(573,123708816973997),(574,1117025764334076089),(575,8302030234250869194904),(576,70729318621924902562775174),(577,129757137477805),(586,8634004066435935133834),(587,10552402401351715782687),(589,8929066404873044705419),(590,1859799),(591,16242262243),(592,15705358563),(594,1085497265521926305),(596,1974501),(607,544983388030165023),(608,133056679346381),(611,8523418192982236782734),(612,70729798237271920469074054),(616,1621357445551800360),(617,136905438937190),(618,297139463225707137219013656616),(619,136905372827879),(621,72846303919362302492926121),(626,8855486620551492485288),(627,9150670557827942875336),(629,129206375112879),(635,73753441172560931215065235),(642,269902968788123804504984715298),(645,1085496717980688557),(651,1080994218401956012),(655,8892393559568301957176),(656,8965937322789081505846),(663,7626953570371634206016490371997718),(678,1675403390463148084),(707,15704998003),(713,219909976834106),(722,9150648031032437604531),(723,14351864145614343323654),(724,13892698251),(725,14942159955973048975366),(726,14315123789751604543522),(727,15089887040847405711394),(728,3449143),(729,4464621031976145002552),(730,19260629030),(731,3547439),(732,36572404390318882435776550),(733,73148682903179255057121453),(734,14499591230488700059682),(736,157783073046566),(737,3449113),(738,3514649),(739,3547417),(741,3383583),(744,74962071799252529322844354),(745,3547423),(746,14794739135668052885538),(747,277330306866276262777314623528),(748,1058448728514674830),(749,3187043),(750,3187015),(751,120956950569102),(752,1085473625619234989),(753,211692274780987414),(755,3481903),(757,31133455808771750302703654),(760,1589801458478759958),(761,136351992627357),(762,2029367053930761338902),(765,3547447),(766,176477455179807),(767,80273610948675),(773,3547457),(774,132506923581645),(775,8928940288138948984946),(776,932341891634348167),(777,3318087),(778,3318099),(779,1824012830304206914),(780,1837523629186318402),(781,711649014735487006),(782,1035908187906162790),(784,3383631),(786,3481935),(787,3514703),(789,3187027),(791,1089951383434608754),(793,188571546370118),(795,3514711),(797,113812943659143),(798,1080944184179867760),(802,1116972981198831736),(804,2040035),(805,1859767),(808,3383655),(809,3449191),(810,3481959),(816,1360143716006092842),(817,136355885244595),(819,128655343943704),(821,123708011552928),(822,247607957310063223079140941863),(824,1801504180029521972),(826,5718882511755428683807),(827,133605428265141),(829,71032730821583759226257542),(830,122408203798455938494070850),(834,55616823422433217888854151),(835,1441187618846343197),(836,252231819058208793),(837,2029367048982220718102),(840,74959009283906837427200087),(841,133606502006965),(848,968389930576674995),(861,7600896314770914394139),(862,102266796138550),(869,72846340947973834312057026),(886,1117016415599550618),(888,819735405792378934),(889,837749804301860922),(891,864771402066083904),(893,4464634531228745654297),(894,927821796849270862),(896,1747451636638908482),(897,1008886590141939808),(899,1103488024195801248),(901,134153372131437),(903,1099010266178748593),(905,157236001497113),(906,126458200187085),(907,131953543487662),(908,113812943519879),(909,9150670554529273585864),(912,108211921663782136115421254),(913,133053121257526),(914,128657894252640),(915,819754099772031030),(916,391843957598208031),(917,842269899086880907),(918,355825057190371354),(920,123159128227894),(926,15101214874),(939,7637740263871517638790),(942,102816283877533),(961,1597518),(966,7158178969948368552070),(972,9150449853946866901047),(980,12618117929806504124441),(987,8412584595705812050080),(989,56523997470041351514079371),(1003,16242262245),(1009,133056612319334),(1019,1117005965339533409),(1020,1089994267609145423),(1021,1058449279075737739),(1022,58639839069350577686372486),(1023,1053944579467083944),(1024,188022327369750),(1026,9150621011627119288416),(1027,9150593972441799458873),(1028,292766414526472218),(1029,783720354011013254),(1030,29058670648),(1031,24092614712),(1032,391843407305457695),(1033,3449209),(1034,4464621029226359300152),(1035,544999333566095416),(1036,4464634545524142039128),(1037,1843360),(1038,3383599),(1039,207263780757535),(1040,4464634536726975152184),(1042,2892063),(1043,4464580488031405129753),(1045,170980568432728),(1046,36574175471422335722389542),(1047,131951999328286),(1049,544999332492353592),(1050,15101296729),(1051,129207381934287),(1052,127008023109834),(1054,13892804747),(1055,14765645963),(1056,508966138500472874),(1057,8412584595156056244392),(1059,131953878376506),(1060,131956429242426),(1061,166033168457775),(1062,932333094467477639),(1063,131954281029696),(1064,8965991420966902775942),(1065,11437526296992653131814),(1066,129206508961863),(1067,25841342079002),(1069,7121280982050149761170),(1070,16375980203),(1071,599234010305928438636254216331),(1072,121508920557632),(1073,16175161576),(1074,15101075609),(1075,132506923581642),(1076,35738154688534),(1077,869297544836251801),(1079,9039449585005080805432),(1080,932341340871843994),(1081,963850593868234838),(1082,1040445325121503367),(1083,3514721),(1084,2892097),(1085,2744623),(1086,4464630027627306311705),(1087,36574249186328391132061718),(1088,133055940870240),(1089,1026944423119028377),(1090,134156593627341),(1091,1026944424931295426),(1092,120959232483488),(1093,13893214362),(1094,544992184123187247),(1095,8264857495984155508782),(1096,878304192523108507),(1097,23689682970),(1098,1802435),(1099,3383607),(1100,616565172516337913945229009049),(1101,4464634531777360658488),(1102,2629943),(1103,292764214899187734),(1104,1292563332980850710),(1105,252231818252902422),(1106,1876188),(1107,3449175),(1108,2810143),(1109,396364600662286361),(1110,3383639),(1111,3088727),(1112,3209985700644520189978),(1113,7896026205551691227270),(1114,58639839069354975732777094),(1115,12617969311017995788313),(1116,125359158264002),(1117,9150593984536427307062),(1118,3514655),(1119,932341340804694151),(1120,932347937941610635),(1121,3247018808625449877526),(1122,87971601784979),(1123,1876156),(1124,842261101920067731),(1125,869297544769192109),(1126,106115422896282),(1127,436899747295928380),(1128,102815008735374),(1129,126456320385126),(1130,7084265876919165763648),(1131,1058448728581857446),(1132,842269348257251467),(1134,932341340804694166),(1135,1085473625686343855),(1136,35738154819622),(1137,118211393167502),(1138,103908211154966),(1140,2941271),(1141,132504104575136),(1142,1035945575462789254),(1143,1504313882884890703),(1144,120960373612683),(1145,8486340029205837258813),(1146,8929061886975671803965),(1147,35737886253078),(1148,106115422896298),(1149,116560246309013),(1150,10335526995),(1151,25841073643542),(1152,9150666050926625734753),(1153,8486340030308973068315),(1154,767590530032437710360200798258),(1156,3481969),(1158,129206173802669),(1159,127007485845639),(1160,1116994424628682904),(1161,35737886384166),(1162,134704268812442),(1165,132504104698025),(1168,716158662750707862),(1169,864792845160399020),(1172,129207046365338),(1174,1062978166731915361),(1176,7651246166),(1177,113809588076679),(1178,102816753819802),(1179,8633913992245169733770),(1180,8633918497494601515146),(1181,1121502422705283232),(1182,292766964282376230),(1183,100953976925443160764244047),(1185,102816283836477),(1186,477901379235346250862649589906),(1187,16710942806),(1189,136355750281302),(1191,7651115062),(1192,35738154819626),(1193,1089994819244777677),(1194,932341341543014539),(1195,1860017436120989718),(1196,113810661818503),(1197,932341341542793351),(1198,6715128301021855014966),(1199,15200959387733858983992),(1200,134706483388570),(1201,1116998270905163831),(1203,120960373448863),(1204,13872496542762075086873),(1205,13208332681418425950255),(1206,16242229475),(1207,932333094467453063),(1208,129207784136843),(1209,1581239),(1210,129206509420686),(1211,16107962574),(1212,129207784038539),(1213,175929981149239),(1214,16107815009),(1215,13872496541113814548536),(1216,132506923581610),(1217,13872964974300141256760),(1219,10589421956753596620825),(1220,134156593750236),(1221,131953878524016),(1222,7084261359569871495198),(1223,131954281717937),(1224,1058470172078719165),(1225,1116999922856960055),(1226,123623216985055448724135965),(1227,108202661326189092844003375),(1228,1026936177319018690),(1229,71637267540893617756922050),(1230,118211057238163),(1231,614091408168631960482851913922),(1232,1053955573241077907),(1233,118211393175753),(1234,614091408131738465186056855690),(1235,1117027414004408500),(1236,292764215704494102),(1237,2398346976349900914710),(1238,2066283061724846440470),(1239,25841342078998),(1241,14765433011),(1242,120960373448851),(1243,15839494325),(1245,103915594293390),(1246,96218677321870),(1247,1053937981860438159),(1248,7852630109),(1250,15839232117),(1251,3579082729849721643039),(1252,15906521293),(1254,963853886832238615),(1255,1103514963975757970),(1256,133057014612080),(1257,13577794533530465607783),(1258,14764843069),(1259,132506990731465),(1260,102816283967647),(1261,133057014022241),(1262,13556752467),(1263,1597594),(1264,34458075586179676921937938),(1266,1013416029702013078),(1267,123157517049910),(1268,720663361620656174),(1269,134155184119995),(1270,113813011112071),(1272,8892357570357997478059),(1273,15101239507),(1274,950371132476932238),(1275,131954280882240),(1276,133605092835482),(1277,8412728729038313152706),(1278,1103511113872875695),(1279,113813010899103),(1280,129207717478605),(1282,11142918917238548717606),(1283,8412728726839155589314),(1284,391858252256043039),(1285,9187505493132019597506),(1287,1053957775351300234),(1288,13872496542762007986201),(1290,8264979067333490630687),(1291,157784281145373),(1292,932356186829086879),(1293,18438295717155610424459286),(1294,106115020226720),(1295,614090802156015483349516943512),(1296,74960522106096258303393944),(1297,932341341542989959),(1298,133606502006963),(1299,1094477526070542490),(1300,869297544030929050),(1301,15839469781),(1302,120960843423946),(1303,1504258906229694538),(1304,157234122448925),(1305,15772262554),(1307,15772278982),(1308,1585320401323089945),(1309,16376406204),(1310,3247018815222519644182),(1311,1085494515534741673),(1312,133056612122721),(1313,6973675491067398676618),(1315,8634067133876638679234),(1316,252231819058208790),(1317,21542199322),(1318,103366643826847),(1319,8670992143371883397274),(1320,4464548965584940228639),(1321,75262569089057228275982509),(1322,8412728726838417309849),(1325,1288061931101593622),(1326,512565815771121345115649622159),(1327,129207784562893),(1328,129207784300683),(1329,1035947225669820618),(1330,396364601467592726),(1331,3247018808627060531226),(1332,8966176068551893532811),(1334,238054669541398),(1335,193528878342232),(1336,292766413452714010),(1338,113810125013131),(1339,1026944423119298713),(1341,12987624852547017867351),(1342,123709554942105),(1343,74962293205221807352201385),(1344,13893189767),(1345,175926222970905),(1346,238052388118583),(1347,1288077325875011610),(1348,133605898068155),(1349,35365286531782856464154676),(1351,13208413754460270772294),(1352,7453178213453494149142),(1353,1089992070465749194),(1354,131953609941046),(1355,3210026235790281293849),(1356,1085496717980680366),(1357,129206710657163),(1358,11437373169657520209951),(1359,72846193157825370428661928),(1360,16309387477),(1361,806232304901111955),(1362,133606502310101),(1363,8892393559566422908984),(1364,9003069579242119995586),(1365,129757137608891),(1366,391848905467682847),(1367,136354273886236),(1368,3247018815222519644185),(1369,927841586380546102),(1370,129208120107209),(1371,23018872888),(1372,129207783759947),(1373,14295728282),(1374,1116992773347090489),(1375,12618009843415447429145),(1376,7158129430352400441490),(1377,1008905284121591904),(1378,544983389170819097),(1379,10589421956753663729720),(1380,15201107975181051633720),(1381,12655457293009133510712),(1382,132506990485703),(1383,133054732910670),(1384,131953609793590),(1385,614091408389992889366896771266),(1386,8670987639222433071242),(1387,1085473625619144864),(1388,226507516026905),(1389,4464580488032076365849),(1391,14764564507),(1392,9187541523577433555138),(1393,14764630091),(1394,4746613740603850056077746822660248),(1395,132506923532469),(1396,1117025764334338260),(1397,1117025764334338265),(1398,130305953980587),(1399,129207381516427),(1400,129207381745803),(1401,9150666047630171045977),(1402,136355885252787),(1403,133605428011155),(1404,995407130697097394),(1406,106115422830746),(1407,8966108527751958323354),(1408,1117025764669882573),(1409,157236001693727),(1410,1103515515208163498),(1411,103366643826845),(1412,8671010171516570165442),(1413,1089975025887764626),(1414,15975344274332178636847),(1415,8929066404872709161106),(1416,132506923507913),(1417,11437508310082001494038),(1418,1026919682631098536),(1419,15772434637),(1420,1090000317541171405),(1421,12618036865563303231567),(1423,133048558166095),(1424,123709823836361),(1425,1085496717913694368),(1427,292766414526562335),(1429,4464621029226359300121),(1430,129207381745837),(1431,136903963140277),(1432,8929070911221921120426),(1433,1843416),(1434,35738087677983),(1435,596756014607177867081553363110),(1436,864788446912536744),(1437,6973693518111768363158),(1438,23689961528),(1439,1288059732078313497),(1440,436899747295928376),(1441,103366643761311),(1442,134156593365165),(1443,869297544769175725),(1444,129207180632271),(1445,8671005661869159080130),(1446,20268277807),(1447,1117025764267008173),(1448,8264798946442771046479),(1450,132506923622627),(1451,102265185525790),(1452,103375185313602399407587406),(1453,113261912399926),(1455,129207784562827),(1456,9150670557277784318166),(1457,129208120172751),(1458,19194404895),(1459,202325776801900),(1460,1058466872604246185),(1461,74961665799720829346627736),(1462,120960373383315),(1463,1062978719843836079),(1464,129206508961931),(1465,133604220297363),(1466,564568667998292497224520941724),(1467,8892389114799325806786),(1468,1117015867454570701),(1469,123157516771382),(1470,12618009843414642122777),(1471,1094477525197996179),(1472,990907379427532979),(1473,133605831123131),(1474,1053955575053140115),(1475,74962330121231250302075052),(1476,131956429209654),(1477,1080977172481187894),(1478,710634408962664680749537681430),(1479,1058448728716075162),(1480,1058448728715944075),(1481,4464548965583463874585),(1482,35737886384170),(1483,35738154688538),(1484,115462278439071),(1485,102816485294234),(1486,188572083085343),(1487,12550750365),(1488,4624946528242012137263275755946140),(1489,1058449279075868826),(1490,554655172828305338993608933524),(1491,87421443268750),(1492,932356186829086859),(1493,8486322025257252274310),(1494,896312544523829383),(1495,14765605011),(1496,134155184021661),(1497,113812742463647),(1498,614092012926716688527108096178),(1500,1094478076094881962),(1501,8929309605300572397682),(1503,544754977133921312355193667730),(1504,1099010266178748588),(1506,8855306450175031238710),(1507,932341340871843987),(1508,103366643761299),(1509,8523422699330979029146),(1510,136355885244596),(1511,222109201236019),(1512,132506923311279),(1513,72846488364281192892424330),(1514,131956429013022),(1515,7896044216647773003834),(1516,1026936177184751770),(1517,1103514961828012178),(1518,7158183480144327598234),(1520,4908922536848503224489126426689708),(1521,463924642386993199),(1522,16241942714),(1523,873796744135131270),(1524,8633913992245169840270),(1525,123159127662688),(1526,8929093428119875035250),(1528,7158124910807975280774),(1529,113812541137055),(1531,1008923974476701785),(1532,129207784562858),(1533,68915671633577930871070874),(1534,116009148244110),(1535,13557293213),(1536,1089988771125354635),(1537,963870386017198219),(1538,914336839779131562),(1539,1089992620221554834),(1540,8486511180284925698087),(1541,8966144552701491953818),(1542,9187573055373908082865),(1543,1035947225669755014),(1544,136905372827849),(1545,129207784546474),(1546,131955221282874),(1547,927847083938684992),(1548,1080987069697228864),(1549,131956428636239),(1550,8633923006042299809964),(1552,391843407305424927),(1553,463918594066341919),(1554,3800425643785433899033),(1555,12617969311018801094687),(1558,1008906379673067574),(1559,1080987069697146934),(1560,1080990361252012111),(1561,8855274911783164182555),(1563,1008893185533534238),(1564,1080987069696950302),(1565,131956429291584),(1566,1080977170870575134),(1567,100954161410918088182521930),(1568,1089970077414260850),(1569,67705675501939922743779378),(1570,103915324973103),(1571,8412584591307564245127),(1573,837768498281513018),(1574,788217906391621767),(1575,131953878229050),(1576,8412526042313250930856),(1577,8855094756801476567119),(1578,123159128260666),(1581,7158183480145401471146),(1583,113260301787166),(1584,810742502202261534),(1585,1117025764266959021),(1586,1117025764334076084),(1587,131955221053470),(1588,864790096045736000),(1589,58035339234529919429312576),(1590,123158187860032),(1591,972895730300797075),(1593,113262583357504),(1594,123159128309824),(1595,1053963273178300555),(1596,7084391984856363483200),(1597,111063292403859),(1598,1058448729185902765),(1599,8486466149785069477952),(1600,1094480267869478976),(1602,101716571013289),(1606,6862977020473640075402),(1607,16108003425),(1608,133054732320865),(1609,136355548954703),(1610,16174669997),(1611,129207784399021),(1612,842269349196808334),(1613,1013397337601654926),(1615,842270997188452399),(1616,136905372827817),(1617,788217356300238983),(1618,968370137823658119),(1621,927848738575360159),(1622,968383331963191431),(1623,73146948904731627220058258),(1624,510089935692546074918104678534),(1625,136353267253345),(1626,1090001416717254861),(1630,9150548933144977547322),(1631,113259899133976),(1632,9003105606939358675099),(1633,73753330280427306270163115),(1635,1058470170803527855),(1637,13826023521),(1638,128656685744225),(1639,96768768532615),(1640,8892141388779454971934),(1641,129207381500043),(1642,136351925076083),(1643,132505916629165),(1644,1657391190910009447),(1645,106115422945456),(1646,136905036882101),(1649,1121528809910419486),(1650,123159128031262),(1651,133056611729438),(1653,1121502422638133417),(1656,128657893621819),(1657,1099003666827329724),(1658,134156593750204),(1659,120960373448861),(1660,131951999180830),(1661,74961887183172657987985472),(1662,9150404799260976144438),(1663,1053963273178300620),(1664,1117015863091470423),(1665,752189109372567687),(1666,9150427321111833264248),(1667,1117015867252736089),(1668,136354475917432),(1670,9150675054829426393177),(1671,581900129672843494267743715462),(1673,8892199937224012447774),(1674,127004197142558),(1675,15100805277),(1676,15772278926),(1677,74960522106096258035064984),(1678,842273747041992851),(1680,129207717453971),(1681,8670811988390866796691),(1682,108202698242195238399959087),(1683,13892837515),(1684,1053956123936522411),(1686,136353267253361),(1687,131956429406321),(1689,58639654547857848767987850),(1690,932341339932188702),(1691,113811198763143),(1692,74961702841849758124449944),(1693,8929070911222122463402),(1694,1116991675178483832),(1695,1062978719844114587),(1697,15772278919),(1699,128655814009000),(1701,129758144053387),(1702,9150454359204419666040),(1703,129757473153211),(1704,1085496717578084539),(1705,16175161520),(1706,132505916514461),(1707,132504641470633),(1708,1117025764669620397),(1709,15839535292),(1710,68917073748281861346967709),(1711,133054732320881),(1712,133057014775922),(1713,124806650757288),(1714,8412557571359201657000),(1715,1026919682631073959),(1716,16712089827),(1717,1121502422705234089),(1718,9150548930945954291766),(1719,8670843516337842946223),(1720,113811198918791),(1721,123615100178952994481725446),(1722,120959836577949),(1723,68915671611061580860604555),(1725,129206509101195),(1726,132506654875817),(1728,133603548512320),(1729,133056611680280),(1730,120960708993171),(1731,7158178970498392998043),(1732,8486430102296889712670),(1733,1013416030842986649),(1734,75264192573692292235722913),(1735,11437499272096421175318),(1736,8375664084311025746090),(1737,102816485359770),(1740,129206710821018),(1741,792729753094529159),(1742,8892199934474763706503),(1743,8486430115490425069607),(1744,963870386016215063),(1745,113262180851790),(1746,463901001343295510),(1747,9150620988537844391975),(1748,1094476967924981783),(1749,15101264029),(1751,131957099749488),(1753,166037731794982),(1756,7932973744041330139274),(1757,131955221332032),(1758,792729753027199111),(1761,133057081778349),(1763,15052993577442286780445),(1765,136354475212879),(1766,133605428256915),(1768,932341891634380939),(1769,129207381909651),(1770,873804443132747949),(1773,129758144340138),(1774,132506923409578),(1778,15101075613),(1779,544971292730974230),(1780,35738087579677),(1782,1085473625216540847),(1783,960671696029296936800586317853),(1784,1089984372004495457),(1785,1085496718316142761),(1786,14094147738),(1787,1053944577185104006),(1790,56826412996015096181678111),(1795,8597218666330316988586),(1796,2398346976348290105366),(1797,1080977172749623354),(1800,113643491624268673533354039),(1803,133055269781590),(1804,1094478076094881946),(1805,9150512902143969075257),(1806,1080949678986092572),(1807,995407130697097386),(1808,15772278855),(1810,16174784685),(1811,8892195438572791562396),(1812,105565599457344),(1813,1026919682966642856),(1814,16242262202),(1815,175929981149225),(1817,133056612188246),(1818,74962293182703809685160130),(1820,1053948423730757738),(1821,128656686399566),(1822,128656686399585),(1823,124807523311784),(1824,74962330125735402235445422),(1825,136355146842232),(1826,128655343992862),(1827,1099010266178789557),(1828,265738219356938269),(1829,128655344189494),(1830,128657894359136),(1831,1058457524204880006),(1832,1094506666551378101),(1833,132504104665261),(1834,1085496718316282025),(1835,8929093430319905046642),(1836,131957100331120),(1837,8855473044873370263623),(1839,9150512885652569923662),(1840,1085468127255675049),(1841,9150422813660022513722),(1842,102264782872600),(1843,8670987641971212140682),(1844,1058470170803527819),(1846,1876193),(1847,7158160953350030549130),(1848,132503769030773),(1849,128658297012326),(1850,1080994214576505000),(1852,136355683713144),(1853,1035941171577012321),(1854,131957100331105),(1855,8412728726839155613899),(1859,1067478468093370536),(1860,8892389113697934983342),(1861,1089973376486047912),(1862,133053390454808),(1863,1053939631262097546),(1864,106114751733806),(1865,123157785501792),(1867,7158178974346951868550),(1868,131956429373582),(1870,36574286196933771584528409),(1871,8929215034653381017714),(1872,133605428486346),(1873,1089988771460898955),(1874,579414578187675272742492520582),(1876,1090000316063957089),(1877,8412728728488423055563),(1878,7416487435122425118868),(1879,8486466157489234174016),(1880,1085497266461556937),(1881,131955221250102),(1882,873801694353555615),(1885,1094503367077175502),(1886,7600743172038122463310),(1887,70729908868184121032229002),(1889,131956831207503),(1890,69520134529876093897367686),(1891,9187325328253854843050),(1892,65289816399338940839149714),(1893,1116998272919207993),(1894,1026944423119020185),(1895,35737819144217),(1897,74962293182703810289180872),(1898,1441288232415461441),(1899,2066283055127776673814),(1900,9150670557278186832060),(1901,8855306453475109806254),(1902,73450656103665879947215002),(1903,601709588411321238805166506118),(1904,123709487841433),(1906,8855473083357954695207),(1907,747746009309096012116107059243),(1909,3800281511003024515097),(1910,8892204447971136626841),(1913,3800277004654618165270),(1914,29058392086),(1915,3210102802479893921814),(1916,12618036865013211848726),(1918,64685132227683028017020978),(1919,69521130654046725679284274),(1920,55011954648187895542071320),(1921,107214867251356),(1922,75264044855604722401665196),(1926,133055940280433),(1929,7932964730244871307328),(1930,238047958655001),(1931,94011398545430),(1933,1085462078800461854),(1934,16175169705),(1936,86446092128651537480409114),(1937,68916889231292173373718559),(1938,7084369463005371957271),(1940,1117025764669923533),(1942,71636972302845518765350934),(1943,123709554942109),(1945,1089987120515678387),(1947,9187564045975227564226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c06788e31171 0x33e01b858d0f2a 0xb6a08bc387074d 0x38b408b8561134a) (w 0xd7401980131576 0x16343ca87d71172 0x48c6c14117806e 0x5c673822d074a)) (q (w 0x45c24d805d05b2 0x1d1c0198e2d0fae 0x4c01b858d00ce 0x1aaa08bc0cf017a) (w 0x1ca4091828901b2 0x339c0ae822d00fa 0x38b43fe805d05b2 0x11b418680330f2a))) (q (q (w 0x48e01b858d08ea 0x3a3c0ed81eb1259 0x11b43e5803305b6 0x38b475180170246) (w 0x2f406781171c66 0x163403387470026 0x125400b40cf806e 0x2e1408bc49b05b2)) (q (w 0x19c00980bd019e 0x38b401b858d0066 0xcc00982d88247 0x8b407041919c5a) (w 0x30042b587e3031e 0x64400b84730266 0x33c08b843f0246 0x38b40198013017a)))) (q (q (q (w 0xdc2c680670e8e 0x5c0998c0104d2 0x2f406781170246 0xdc2c68e2d08e6) (w 0x2f600980670066 0x116416c808b02ed 0xcc7168013017a 0x3ccc22c401380ce)) (q (w 0x2ccc0ad40bd85b2 0x35ac19189a70566 0x41c00b81db188e 0x2f4082810301f2) (w 0x2cc43db81eb1d0e 0x9c205ec9eb1556 0x112400b8cb505ee 0x237c08281070fd6))) (q (q (w 0x97c13282d9183a 0x2aac4f580bd02fe 0x1de403380330fae 0x38b401b858d0026) (w 0x9cc1b98414817b 0x149c6678e390512 0x146446f8eed043a 0x4c3bc80330892)) (q (w 0x105c2e688a71026 0x4b42e5863f090e 0x1e5445c84510176 0x414083801708e6) (w 0x339c07187d700ce 0x1f2c2308e2d0206 0xdc2c680bd08da 0x8141d5897c8177))))) (q (q (q (q (w 0x307405d8249043a 0x4c3bc803311f2 0x1f2c716806708a6 0xdc2c680bd08da) (w 0x163403c80bc8177 0x103c5204079806e 0x92c0d081db137e 0x8ec66d80d31bda)) (q (w 0x1e457e82d9126a 0x1de4033803302fe 0x22e42398e2d0026 0x1f2c23887950fae) (w 0xdc2c680bd08da 0x3a1c4f88d5680f3 0x16145a340cf8892 0x304409481db1d1e))) (q (q (w 0x34067831b18ca 0x22e423982d9048e 0x19c59880bd0f2a 0x1de401980790fae) (w 0x38b401b858d0026 0x11f415b815a819f 0xb5405d88cb03d6 0x2cc43db80cf0206)) (q (w 0x2f4236847500f2 0x1f5c03380130ef2 0xcc01b858d1c5a 0xce2558e868027) (w 0xde3a785910ef1 0x70420e8cf1053d 0xbfc72840678ae6 0x11b4220848a80f3)))) (q (q (q (w 0x4bc56f83a28177 0x18e431a85d30c4a 0x144c72c40bd8802 0x34e2b48012819f) (w 0x15441e685671769 0x164436141178026 0xbec58341238d6e 0x3d61a780f48253)) (q (w 0x32d2099c34d1551 0x23c463b4177873a 0x64e2b18ec68323 0x139a051c34f0145) (w 0xd1476941998952 0x80e0be82568343 0x3a119c34d14fd 0x5fc01c400f830a))) (q (q (w 0x6160f68a528073 0x226203fc17d00fd 0x110c21d42378306 0x95e07f8d768493) (w 0x3cb2134c00d10bd 0xd0c07a426b873a 0x2d62b980b481eb 0x682099c3410265)) (q (w 0xd0411941a1869a 0x1fe19f807e8467 0x95a138c42f0ba1 0x159c010425780a2) (w 0x9f66d2843e84e7 0xd6a13fc55d0025 0x9ec25884d1076a 0x18b42ee83c900ea)))))) (q (q (q (q (q (w 0x185c19e87010cba 0xa0e243846507b6 0x2822142c9610a89 0x16c6de42a186aa) (w 0xaa605c8ca2854b 0x15fc3bd84cf1b01 0xc4c635877f0436 0x18e4456860b0cf2)) (q (w 0x2ccc68342ab8806 0x4c10882ab082e 0xb8416f8d9307fa 0xb6417980d31d96) (w 0x4c4b08bb50782 0xa4005809f07fa 0x334009855d0286 0xaae0a180d307fa))) (q (q (w 0x5404289151769 0x15741fe81430556 0x5aa155c2d90026 0x15c4ef8a0f07aa) (w 0x73c00982ab00ba 0x1bc08e42ab85be 0x35413b824f07ca 0x1084052829712d2)) (q (w 0x19e431c85fb0b8e 0x40c155411d915a 0xb7c17c8ae48557 0x34c1558103149a) (w 0x107454842ab87fa 0x254416ec77f10c2 0x50c22d809f0aba 0x10fc49c89bf008e)))) (q (q (q (w 0xbcc17c82e10026 0x40c16f81bb149a 0x2cc1ea8ebe85ef 0xbdc0e782a902d6) (w 0x4c08189df05be 0x3bc49040b38556 0x16845378e4c8557 0x15ec2a382f79476)) (q (w 0x2ffc1cd81208687 0x4860778475028a 0x123c02c8e3d1c99 0x3bc23a81450276) (w 0x5e405c830d0616 0x4860bc8120868f 0xdc401780591c79 0x2e440d8e4d088e))) (q (q (w 0x2e406d8685035e 0xd0a06dc00b022e 0x1814304881310ee 0x36c0a6806712f6) (w 0x1c1a38121013a 0x390c149800b022e 0x33a06dc0d31c96 0x3745bc804b077e)) (q (w 0x5340a28e4d013a 0x7e405c8007000a 0x11d40fa81248097 0x1c02580d9013a) (w 0x151c12a404b8172 0x53420b857b1c9a 0x36406e881310ee 0xc4c04e86050c12))))) (q (q (q (q (w 0x33e170830903e6 0x32541aa882d1cb1 0x61c0ce8e3b1ce6 0x111c756802f1766) (w 0x326c04e806701ba 0x1c1fe80570556 0x15ea017ce430172 0x37420b82271ce2)) (q (w 0x2740a281248243 0xc5c30288130242 0xbc21f804b03de 0x36c15d87ff019e) (w 0x2e4003830d07fa 0x390c149800b022e 0xbe06980b31c96 0x12e20b8a7d00cd))) (q (q (w 0x38ea067c14d1035 0x20541da8e73121e 0x221472c80cf1c9a 0xa4c00588b906a2) (w 0x154c0c180d31c96 0x159473940db8026 0x2b2c20083550243 0x49600983fd0096)) (q (w 0x4942cd8b3d05ed 0xff4025863b1c76 0x3932092c0130aa6 0x1674230846d1682) (w 0x2f3a0f7c0130aa6 0x4940f741f38c2e 0x154c5da83c101b6 0x45c149804b005e)))) (q (q (q (w 0x392c1fe80131c86 0x9fc00580b301a6 0x17b414785d4805f 0x1a043ad82350c16) (w 0x226c17482eb05ca 0x3bc2a381231422 0x11645da816100ea 0x225c1e0827904ee)) (q (w 0x11b45658ac90806 0xa4405280130a52 0x390c0698e4b0cce 0x2cc13f831d0016) (w 0x48a025c3fd005e 0x171c22c810d01de 0x1a041e084610c16 0x29450886fb1042))) (q (q (w 0xb0413b40db8522 0x47430585fb0626 0x2ed41e084030c72 0x12c72680db0a8e) (w 0xa4413f8e43063a 0x2c0178667014a 0x392c1fe80130a52 0x4ea017c0d30166)) (q (w 0x3dc0a28bff0082 0xb8c17486f30246 0x1f542c8875a8097 0xa4c55b840281b7) (w 0x16443a8410d883a 0x2a2a092c793022f 0x15ec243839307c2 0x1814304881310ee))))))) (q (q (q (q (q (q (w 0x4c2948317083a 0x48209dc12501b6 0x9d4200857f0962 0x93c44b88ad1026) (w 0xc4c44d86010c0a 0x294333813b0096 0xf041ea810d013e 0x12e20e82930026)) (q (w 0x4865da833b0a89 0x3f409182e50de5 0x11840c8845901de 0x4842a3889b1042) (w 0xff4009841d0096 0x392c7218293005e 0x1202025c0d30166 0x11640c8855301fa))) (q (q (w 0x11b444a80130242 0x7be56584028277 0x33c333831d014a 0x3934236813b0782) (w 0xff472182930096 0xbc05980d31c96 0x7ca017c0130aba 0xa5c37d827707c2)) (q (w 0x121c1c9827f1c86 0x18e445685fb0c7e 0x29409280db157e 0x107c06980b31c96) (w 0x9dc03789e08097 0x1a042e385fb01aa 0x20842bd839307b6 0x390c09082970a8e)))) (q (q (q (w 0x36c1fe80130a52 0x34c72580a5024a 0x1574037c3c1083e 0x12e05980130096) (w 0x33e15982ad0ffd 0xca46a382211cf9 0x23ac73e413b864a 0x199c0a5813b019e)) (q (w 0x2cc01780370096 0x7ce0a7881a8097 0xbc01b804b1c9a 0x133c413402f8166) (w 0x2a72059c18f0097 0x18e408e82c90bf6 0x14a40378c271562 0x39140698e4b0026))) (q (q (w 0x1c3a037c573005e 0x23ac193846110de 0xacc0678d471112 0x206c726806f0cce) (w 0x303419340cf8512 0x4c12582b51a8e 0x390c20e80ce83eb 0x33e40d8e4d03ea)) (q (w 0x1ba0facb9d184d 0x33c09d406f852e 0x391a067c81b1c9a 0x1edc60e8553043a) (w 0x23e4463832703ce 0x33e00980cf05e6 0xb644f58a891981 0x1074410413b85e6))))) (q (q (q (q (w 0x8d65768456844f 0x56c2938d390a2d 0x8d4152889501e2 0x86466d886b036e) (w 0x2aac0f58033183a 0xbcc47c80cf005e 0x14d42a8854f0aa6 0xce00983fd0276)) (q (w 0x21ac089846d02b5 0x307458a821919b6 0x154c47c88c7005e 0xcc06780130276) (w 0x3b5a078c2f305b2 0x1bac3a68da7015e 0x10fc0ab8725044e 0x232c0e282bd0512))) (q (q (w 0xcc23080f102f2 0x151c2a9854f0aca 0x23e416c80e30276 0xbc069801305e6) (w 0x41414033819e 0xef4315857b0356 0x309c202848708c6 0x16c4453863f0aee)) (q (w 0x2c0c2e685cb1026 0x4c29481510246 0x1074057812501b6 0x34c0378e4a8003) (w 0xcc13f8e43083a 0x3c65ce840280df 0xf0409085470001 0x1074037866703ea)))) (q (q (q (w 0x392c06783fd0026 0x390c0178e4501a6 0x252000c03304fe 0x4c0908b030a8e) (w 0xa5c0178e4507fa 0x472681570cce 0x392c13f8e43019e 0x472037c0d30066)) (q (w 0xf0451e840301d2 0x199c18e812300de 0x4726815702aa 0x3914057827f1c86) (w 0x34c06780331c96 0xbc1fe80130a52 0x11b441a81ee8003 0x2bc1e0810d1c9a))) (q (q (w 0x392c149802f1c8a 0xce000803701a6 0xff420b8b3300cd 0xcc09085471066) (w 0xff400985730526 0x34c7258001006e 0xcc2ae8e428067 0xbd46b140338026)) (q (w 0x114416c406f85f2 0x1dfc01988e50b42 0xbc37580af0002 0x14d4069827f0e9a) (w 0x114c4f640958026 0x33e3d087e11172 0x10fc086cda711fd 0xd441b083ad00b6)))))) (q (q (q (q (q (w 0x1f84067845706fa 0x372a067c7a10dd6 0x1ecc1a28cff08da 0x3c8a0a8c0130aba) (w 0x1ecc1aa81511172 0x41c0828645019e 0x15442b289610fd2 0x1d343d08121015e)) (q (w 0x2542ae87e10dd6 0xbc1fe80d30026 0x89c38140958066 0x1ce44c9846108da) (w 0x15cc1a88cff0016 0x180418a89f6819f 0xb84071812d0b96 0x38d423989c90b46))) (q (q (w 0x2b420a8c5650682 0xd0471a8151015e 0x15941d08573019e 0xc5a067c105020e) (w 0x18fc0b38771100e 0x2dec54385cb0c02 0xd1467f846108da 0xe8400080d3019e)) (q (w 0x38c2a884ad0a8e 0x15cc1fe812112c2 0x33e0198013012a 0x118423682270db9) (w 0x226c41a8c3882a3 0x27242d18e3505c2 0xa4c0a88cff068a 0x33c36786d70da6)))) (q (q (q (w 0x401780d30aca 0x154425685470742 0x2542b983fd0242 0x263436740cf8026) (w 0x1cd405782dc82a3 0x8d643c8166836f 0x95636986dd0626 0x1cfc3e480af1df1)) (q (w 0x1824456887702ce 0xc4c0db428f8c02 0x11842b98255051e 0x34c00985651286) (w 0x2540198001005e 0x113c23684510782 0x250c18a41b7819e 0x191c057860b0e6a))) (q (q (w 0x54420e81671522 0xbc06981b7100e 0x2542b980330002 0x113c236845108c2) (w 0x122c3b841b7819e 0x2bc0788417083a 0xf0404a8001155a 0x22ea078c1b7019e)) (q (w 0x9561fe84170916 0x15cc12a8acb0801 0x34c07887350a42 0x33c1e080950002) (w 0x3622078c1b70026 0x22b4200828f8aca 0x1b4c1e083a11592 0x107424586dc8557))))) (q (q (q (q (w 0xbc07882ab082e 0x4c06780950002 0xa4c12a40f1836e 0x148405e42558ae6) (w 0x33c1e0829304aa 0x3c40a881b70026 0x34c0178001012a 0x10742458806817b)) (q (w 0x17344538c27082e 0x2f439a80af0262 0xf040db80f102a2 0x401780d3019e) (w 0x295205ec0950ae6 0x47407186991116 0x1dac3ba8c27147a 0x2dd2067c417015e))) (q (q (w 0x33c1e0845706fa 0x14a423681290916 0xcc15f802f0026 0x1dd40698735012a) (w 0x405e876d0ed6 0x15dc14a8282819f 0x204c2d8863f0af6 0x299c00c85cd0b96)) (q (w 0x1ae407186f7150e 0x33dc22c81910a8e 0xff429483c10242 0x2bc3b987690ae6) (w 0x25420e80d30e6a 0x4c00080331b9a 0x1074069873503ea 0x25400080cf0ee2)))) (q (q (q (w 0x3c42308a5081e3 0x1cd404a80cf0ee2 0x22ea067c00101a6 0x2542b980d31606) (w 0x172c4af40f187fa 0x201c01980cf01e2 0x107400084170916 0x3c604a857301a6)) (q (w 0x3c20c8c4b106b5 0x122c45d88070cea 0x15cc00083fd01a6 0x25420e8417019e) (w 0x2545638b0281e3 0x34c39d8e1b036f 0x33c05e80950ae6 0x6dc06741f581e2))) (q (q (w 0xbac5cb425581e2 0x646e385af1ae6 0x15441e681208507 0x2542b983fd0026) (w 0xaee54086f08557 0x33c44580e30816 0xcc6e68383012a 0x7d41be80d30026)) (q (w 0x94414d828285bb 0x35cc4ca8b97158e 0x7c32381671b8e 0x6438c805b087e) (w 0x1bbc39b883f0de2 0x25406986b50e82 0x4c6e680f1019e 0xb741a880330252)))))))) (q (q (q (q (q (q (q (w 0x7d444a88a50556 0xa0c14981b68507 0x6de07880cf012a 0x33c04a829304a9) (w 0x38c52a8f2084ab 0x225422b845906fa 0x29545b2888a8507 0xa0c1e084031b42)) (q (w 0x22541fe8acb158e 0xdf41c182ba8507 0x122c1418ecb14aa 0x6dc45282550e7e) (w 0x3c40fa88951b9a 0x401780d30026 0x33c04a85730066 0xc541748dee81e3))) (q (q (w 0x2a40738e2f0b4e 0x1cdc098812f015a 0x182c2e987410dde 0x1cfc35a81670c8e) (w 0x1184067809501a6 0x3c6078847508da 0x33c07880df1606 0x12c42dc40cf812a)) (q (w 0x15345ac82e9049e 0x18ac33983c100e6 0x185c23381210bba 0xe4c1f085470e02) (w 0x1a040b3857f0af6 0x4c29486390c8e 0x1b3c05e857307fa 0x54436f86d50da6)))) (q (q (q (w 0x34c0178001019e 0x1b4c4068095083a 0x404a80cf02a2 0x2e8204ac0d3005e) (w 0x159436b86e10e2a 0x1b74236848b1036 0x33c36c8129012a 0xbc1fe8013017a)) (q (w 0x2082000c0330002 0x4139402f852e 0x116a019c01301a6 0x25623680d71336) (w 0x210a05ec2ff0ced 0x32a067c2f3118e 0x71c01240d79366 0x1c006806081bf))) (q (q (w 0x4860a886ea81e3 0x1fca0a8c7990e65 0x6de3a4877b0526 0x2caa0fac3fb076a) (w 0x1ebc34f87b31cbe 0x154c5d842558f56 0xa0e10d8a9e84e7 0xaae082824309ed)) (q (w 0x84a16ec2931355 0x225c56442e394ba 0x117a174c8530526 0x66217bc45b180e) (w 0x3f437b42ff9642 0x2e9c37b43098202 0x34dc4fa431d8552 0x24da1a0c05d0756))))) (q (q (q (q (w 0x22fc081805d12b2 0x57a1a1c05d1a32 0x1740878119063a 0xc2443886f7136a) (w 0x1bdc4da846d0686 0x3664264410f8686 0x1bdc05f810f0612 0x1bda05fc3430612)) (q (w 0x2fc02e8bfd0682 0x396c3d740bf9a4e 0x4663918732821f 0x2204184c3b513a1) (w 0x192458b8b771416 0x4c1c28acf066e 0x5f40c08e8a863b 0x282c3fc43418306))) (q (q (w 0x2c5c3a987630687 0xd0418e84f90a0e 0x1fc21a3c0130c92 0xd1c2c7879d0686) (w 0x15842af8a628687 0x2b3a1a3c341063a 0x13e428383470686 0x4c324831d162e)) (q (w 0x334c01d431d8682 0x130201dc01308ea 0x2b3a1a1c01308e6 0xd1e1b983b5146e) (w 0x14c420143498026 0xd3670b876517ae 0x363c16083130ef9 0x17ec4568277069a)))) (q (q (q (w 0x28e4323863f0c16 0xabc1588e8d014a 0x27441a4858b0512 0x16846798cf508c2) (w 0x155c5f283410026 0x385c18e85630232 0xe1427242b18ac2 0xc740098acf011a)) (q (w 0x8ba046c55f02f6 0x162c046830909ba 0xd0400982b104c2 0x192418e855717ca) (w 0x8be5998880811b 0x2cca046c31d011a 0x2da46f84261863a 0x22e4570850f1d16))) (q (q (w 0x2f941a183410026 0x98444089d1011a 0x4c1308881068e 0x11b43fc426193a2) (w 0x168c56782b193a2 0x234745850f03d2 0x35a473341e98026 0x3a2c0e681c703d2)) (q (w 0x1fe20e3c013011a 0x274418e82b10916 0x71c27e8385159e 0x4c0468e8b0a1e) (w 0x2b3c1da822e811b 0x1df20e3c013070a 0x22020e6c74f0b1e 0xc744e883bf0916)))))) (q (q (q (q (q (w 0x100c29888f483d3 0x17ec456831304ee 0x28e4323863f0c16 0x158470b80a5083e) (w 0x7a4230846d1102 0xae415a8e8d039a 0x158c08c803b0512 0x71c27c408d811a)) (q (w 0x2a4a08cc0130b2a 0x15543248119038e 0x98404685610b16 0x3cda046c31d13a2) (w 0xd0c5f2808d0a0e 0x1b2a046c0130682 0x294354411987de 0x71e58d84030e8a))) (q (q (w 0x2320f4c2c70401 0x33643d9408d8aba 0x702117c3b50f56 0x344a130c41d0ace) (w 0x55c194832505da 0xa2409082970d1e 0x1a22158c6eb0d9e 0x8b401942b5845a)) (q (w 0x25cc1828a208573 0x141c55282028583 0xc2610d8df28407 0x1a3a189c2931161) (w 0x1a2218ec6eb0842 0x8f43db4347852e 0xdfa1a4c2d905b6 0x29f21a6ca07081a)))) (q (q (q (w 0x8f4019434f94aa 0x22c436e43578026 0x25645d5435b8e7e 0x122a1b0c05d0426) (w 0x1dac430836384e2 0xdd61da83718ee2 0xd420dcc1b916ed 0x1dea1becb49087a)) (q (w 0x218c427437f90c6 0x3c54340857f099a 0x3b2c39a877f084a 0x127428043838d32) (w 0xe660068b0e871f 0xe6e6a982310445 0x23541ea80fd1b31 0xe7e636839d8eda))) (q (q (w 0xe7e1cf848510c1 0x1dc420e855d0efd 0x229c58d84170916 0x1ddc63f83a30c46) (w 0x11641bc83c10aca 0xe743b7839f08b6 0xe962368c6c873f 0x31b21cfc567073d)) (q (w 0xe7c09b83a5091e 0x9c51b439d873a 0x125a1decc73073f 0xe8c31485d30ad2) (w 0x159c3b7845f06f2 0xf3e2b487348787 0x299c1e743e59412 0xf941e083c301c6))))) (q (q (q (q (w 0xf3e2b3876f0da6 0x1c0426685db0e41 0x115c1c8888706ee 0x1734396865306f2) (w 0xf641e1813101c6 0x13a429483c107fe 0x1da43b9876b0eea 0x1dc43bb876f0da6)) (q (w 0x3abc1de83cf082e 0xe741cf876d0ace 0x3abc1f280270aca 0x1dbc1ce86d3073e) (w 0x1bda1bbc5650ace 0x2e3a1cfc03d01e6 0xe7c6fa43bd90a2 0x29a404643c386ee))) (q (q (w 0x3abc504873519f6 0x12bc1fe86d306ee 0xd4c1f243cf8ee2 0x11bc1e783d9946e) (w 0xf041ea86f719a6 0x1b4c1bb839f0786 0xf64369439f873a 0x10422f83c1073a)) (q (w 0x1cb41c8837a8787 0x2b4001861f01d2 0x1da40748ef70152 0xe35c86d30dea) (w 0x289c054ca090e69 0x1db475780030e9e 0x10422f83c10786 0x1b4c2748035007e)))) (q (q (q (w 0xe7c25783fd073a 0x11641d2876c8007 0xc37b83d51b32 0x59c3bf400386ee) (w 0x18fc230808d10c2 0x18441b8a310b96 0x1bdc1ea81050e9e 0xe7c35c8003007a)) (q (w 0x36041ce86d306ee 0xc2b3876e8007 0x1334267837e8007 0xbd44e28576806b) (w 0x8c42f28b151026 0x325c50289810a0e 0x4c0e6803513ee 0x15843bf849d0eea))) (q (q (w 0x15ac3bb818f0ace 0xd63b6856f0e6a 0xdee2b38d190025 0x31e44ce83850025) (w 0x159c1bd805911aa 0x24a4009437f8742 0x1960fc80650ace 0x6f41bac3750ef5)) (q (w 0x105c20a83cb08a2 0x4c01a80270046 0x159c2b0876d00d2 0x1a6032803d03f2) (w 0x4c1c282630a01 0x38c2b386d3093a 0x1961bd806900ca 0x1a624e898106e9))))))) (q (q (q (q (q (q (w 0x105458a844f136d 0xe0c1e38db90462 0x189c1d1835306e2 0x6ec57682010bd2) (w 0x1dd41bc838b00d2 0x105c3b6818f0ed6 0x1b4c0e68c63006a 0x15ac3bb80130ac2)) (q (w 0x159c032856f0e6a 0x13e42838374806b 0x1943b68013006a 0x70a01ac567093a) (w 0x3c4c1a881bd159a 0x40c27c81d50146 0x39045bb89810a0e 0x159c2b0876b0eea))) (q (q (w 0x1274306803503f2 0x1962b380131b76 0xd4032837f0399 0xbb470c40358ace) (w 0x1a61768bb880cb 0x35a0decd4301a5 0x8c49941c3914a 0x1d6c3a8801e839b)) (q (w 0x233c0fe82c502c6 0x191c2e9812f0b6e 0xb2c4044263890e 0xdd650a86dc86e3) (w 0x20bc1318371053d 0x1baa1b8c43f06ea 0x21dc0b38767164e 0x1baa1bdc1fd0bd2)))) (q (q (q (w 0x1b421bfc767166a 0x107446782630586 0x75a131c37b06fe 0x26f421f41d7921a) (w 0xdfe14e8ada8587 0x25b21c1c78302d5 0xe147518e691072 0x5bc0828d1c8723)) (q (w 0x192c4c8439d8a02 0xe444ef845b116a 0x15a400981bd070a 0xe7c0828382873f) (w 0x4c1c28391073a 0xe460de83a10ad2 0x22e44408ab50169 0xe140b58baf08da))) (q (q (w 0x4c1a08e7917ca 0x15a41c8808d037a 0x16445fc8016873b 0x59a1cfc16f0de6) (w 0x2c244b643a590ee 0xd041c28501175e 0xe7c00a85690026 0xd061c881bd073a)) (q (w 0x346401e856b05ed 0x2d7c4b68387001a 0xf121cec3410026 0x2dc401982390cc6) (w 0x115c22d80f7007a 0xe1c1c8808d12e6 0x10fc13181c081ef 0xeac5d480530ace))))) (q (q (q (q (w 0x11b472680b506be 0x25cc01b8e431172 0x441c8808d037a 0xe7407b8461070e) (w 0xdc41bd41bd8682 0x234236850706ea 0x15421f805308c2 0x7041c3803f09fa)) (q (w 0x6f468c80030ace 0xd041c8897301ee 0x13e43ff40f7873a 0x129c0be81810956) (w 0xe441c380f70306 0x2046cc40f78682 0x154762417d810a 0x85c1064183800a))) (q (q (w 0x28220dec19b038a 0xd7c443423986a6 0xd0610e8c4e84c7 0x1cfc35188270fa1) (w 0xdc602a864486bf 0xdd65e786150791 0x2fb415682ef0b75 0x114c6c9437b92e6)) (q (w 0xc6c6a88c6504be 0x2f4c009850705e6 0x141c4c084f90716 0x4c24e8561169e) (w 0xe664b983988723 0x25cc12380fb15f9 0xe741768b42873b 0xf0e0a78bdc873b)))) (q (q (q (w 0x18c1e2cd990025 0x1c00680830286 0x25cc12c8caf1e66 0xf261ce82cf05aa) (w 0x4c1c88ea905ed 0xf241918bbb0476 0xb5416783c30f9e 0x3b6a1cec79d073a)) (q (w 0x25cc585824704b2 0x279478643c3873a 0x1fc41e180fb0106 0xf146af439d873a) (w 0x11621e1c08b010e 0xc8c62084df1b1a 0xa5c14487f50bc2 0x1f3c0ab86af0d12))) (q (q (w 0x8b44b9874b1922 0x2eec374808b010e 0x59c49843c98476 0x1fc41e283c8879f) (w 0xe7404580870786 0x9ec0c784d28787 0x1fd41e4c5cd0b62 0x28434482970262)) (q (w 0x35821ecc9730e96 0x1abc06c8bed15ae 0x1cbc1e183c507b2 0x21c1ce86e9045a) (w 0x1f603e808b0106 0x25cc3a583c90e5d 0x25cc344874a8107 0x284041813081b3)))))) (q (q (q (q (q (w 0x1ba406c82970fea 0x25cc3a5822d073a 0x25cc78b8b0e8107 0x1fc41c887c1015e) (w 0x1ba44b9874b077e 0x20c35781b10f9e 0x91c585839d0e5e 0x1fd2041c97300fa)) (q (w 0x9ec14b818f09a6 0x2cfc2e685b104ee 0x3664b9874b0142 0x6c43e78d431921) (w 0x8b439780d90d5e 0x91c585839d0dd2 0x4c071897300fa 0x3c32024c0830092))) (q (q (w 0x19841e7407d90ca 0x35440ab84610f9e 0x21ac0dd8c1d064a 0x1cbc47c82f31b86) (w 0x179c02489730e96 0x1fc42e5863f0b9e 0x1f609787f500fa 0x12403e80e31199)) (q (w 0x40c307840880fb 0xe62041c0131722 0x102409f860f007e 0xdec4a2403f8296) (w 0xfc07f860f01da 0x1f4374814b1192 0xb5c74783268363 0x2fb4342437b8092)))) (q (q (q (w 0xdec0a582ef1cae 0x3b407f862f0362 0x1ba40a588c9007e 0x124041403f80fa) (w 0x63c61087c080fb 0x1d2c2af87e70ac2 0xfc03e86e912e6 0xf741ba403f8e5e)) (q (w 0x1f043d48a1100ea 0x1fd414b86890ad6 0x23fc0c787e70abe 0x4c42e68813114e) (w 0x1abc4b9874b0142 0x1f608188cc80eb 0xfc03a86e90092 0x24ec3db403f8e5e))) (q (q (w 0x1f7c3ce8a768093 0x2c7c40d87ce80eb 0x179c7738e488107 0x1e6c06c8a310b9e) (w 0x3a44b9874b0fba 0x53c0aa86e90d8e 0x1f3c03a86af0106 0xfc3b2872f163e)) (q (w 0x25b42618a3680eb 0x1d43d8803f0602 0x350c74f403f8026 0x11d46ba4075870a) (w 0x63c1b387e68107 0xd4c5be81ff0f82 0x180440e88ad146e 0x3dc3a58291062e))))) (q (q (q (q (w 0x1df435787b10026 0x3661db872f007e 0xa743a585630fe9 0xfc3be86af0522) (w 0x1f9c13180748363 0x7fc374818f1af6 0x3dc51b874b1d9e 0x3643e7879d0fbe)) (q (w 0x6c418b8601103a 0x1cbc01f877d0d5e 0x15fc1ee85d680eb 0x10844b480a50806) (w 0x157c2b587f50f82 0x1e6c0c4818f0fce 0x204c30088ad0fba 0xfc3be83170c0a))) (q (q (w 0x24fc3f340d98e5e 0x1d2c2b6894f0c96 0x7f40ff81bb01b2 0x1d43d88d5f0766) (w 0xc5c300881d0c42 0xfc3be872f0362 0x4a03ac0130d5e 0x1e7424580d98492)) (q (w 0x1d623680750fbe 0x10120c4cf171301 0xe6a0d8c355083a 0x98e2838d530906) (w 0xa461cd8e251ab1 0x98c43188b909ba 0x1e743ef801313b6 0xfe01f80750f9e)))) (q (q (q (w 0x1d60d5857509a9 0x7446638c051661 0xe5428241ab92e6 0xa7657685a284c7) (w 0xa601480230bb1 0x22da177c29704f1 0x354c00943678842 0x2b3451b8c9086eb)) (q (w 0x2b9c23688b90f9e 0xdd410b821b1882 0x1e743ef80130a0e 0x1f3c4ed803f807e) (w 0x11b41be848a86eb 0x357c3ce87df0686 0xdd4009803f0fe2 0xdd60e88012807f))) (q (q (w 0x4c07b8f331b31 0x5ec176822a86f7 0x16c1d742ed83da 0x12421b4c38506d2) (w 0xe462af8f2916ee 0x381a1cccb111665 0x11b422d439b8a3a 0x1a9c34e834c873b)) (q (w 0x39fc750434d8d3e 0x10b434e86a7110e 0xfa1e1c0130d3e 0xd341e143c98aca) (w 0x142417f434d8772 0x10bc1a686ad0342 0x15ac353869d140e 0x2541e88bd88343))))))))) (q (q (q (q (q (q (q (q (w 0x1ab204ac42d085e 0xb442d142ff869a 0x90435080951392 0x281c019866706ae) (w 0x1a9c34e88870342 0x281c2168ad3085a 0x1a9c34e82ff085e 0x28ac22540959666)) (q (w 0x2f720d0c5071622 0xfa076c0ed05f6 0x159c01f42418aba 0x15c42888cc85ff) (w 0xb54019434d826e 0xf0e1798d6f18b6 0x3bfa1e7c97315a1 0xf3c26d88ab06aa))) (q (q (w 0x231c782868919fa 0x159c010822d1e02 0x25cc17983230512 0x18dc1478404879f) (w 0x1b3c21082770bf2 0x3bf478083cf0dd6 0x8b44288611004e 0x8241e188cd1dba)) (q (w 0x8462d81cf0512 0xc8c4638dd51e0a 0x159c4b9807705e6 0x33c2a9813a8413) (w 0x231c5fd81af05aa 0xd3410441af85e6 0x316c0e781af0422 0xbcc19383231baa)))) (q (q (q (w 0x114429d89ea8413 0x37544358208851f 0x15f2104c2f30646 0x3b5c2e684b11026) (w 0x151c36b812b14ce 0x159409d81370f22 0xa240d782d50422 0x4434887a1064e)) (q (w 0x29400a855d0016 0xbcc191886b0d3a 0x25cc10487390042 0x1a4065413781c6) (w 0x32aa1a6c2d7190a 0x8b434486d71a6a 0x6bc09b8211119a 0x231c435869d069a))) (q (q (w 0xbcc19383230512 0x8244b98739002a 0x8b445886d6826f 0x3b7416b814b01c6) (w 0xa240bc81c51222 0x157409b89730e72 0x8419183270412 0x4de17988c712e6)) (q (w 0x33c03485531985 0x4dc10e8219042a 0xcdc663406985e6 0xbcc0d541378676) (w 0xb8c10384c68357 0x6be4b6813703a2 0x13c40d7846d12ed 0x74416b8bc90356))))) (q (q (q (q (w 0xbcc18d89eb1782 0xca0d5c21d00d2 0x33c0d5825f13fa 0xdd469d41ab8432) (w 0x1a40d5832312e6 0x71415141ab85e6 0x1a64b980690356 0x25cc15181cb0025)) (q (w 0x79c2a78d1a8357 0x6be179897310ba 0xc9419381851441 0x6160bf82f312e6) (w 0x2aac1878e751a35 0x79e0bc82f312e6 0x8260d5806908da 0x1782108c1570cd5))) (q (q (w 0x844104824b1222 0x40c1a4420992e6 0x6ac17988c70296 0x1d3445886ea8423) (w 0x1a0210cc35b044e 0x15ec66b882f012e 0xd6c10c841d08c2 0xb5c0e58032812f)) (q (w 0xbcc0108097045a 0xadc14482110412 0x310c39f409792e6 0x8b45558461044e) (w 0x38c57e88cd03d6 0x8441048021012e 0x20ba04bc9730512 0x59c32385d3025e)))) (q (q (q (w 0x8b451480e306b6 0x2d1409d885d08c2 0x8404b854713d6 0x25cc10481ab05e6) (w 0x4c204bc2890422 0x37f43754219971a 0xa2415b80970e9a 0x25cc21f82f30042)) (q (w 0x1f4204bc21100d2 0x7c4512421194f6 0xbcc04b88cb19b6 0x2d0c0ad40978356) (w 0x1a472981e70226 0x6bc51481850412 0x61617981ab012e 0x5e40bf855d0579))) (q (q (w 0x25cc0d58097030a 0x11b423a815a812f 0x15744b98b310f6e 0x6162ab82f3118e) (w 0x17c244839712ed 0x75400380150b16 0x33ac0d981b50f6e 0x231c0678b31048e)) (q (w 0x2f044b980690aba 0x92c1798097030a 0x96473a8cda8357 0x1a40d581af82f6) (w 0x6ae12581850636 0x2661fb807b0131 0x56a0f3c2af04d9 0x6cc0da858b0912)))))) (q (q (q (q (q (w 0x2640f380cf19d6 0xb6416b80490226 0xbcc46381850356 0x13d45cc4049812e) (w 0xc6c4b98b311e66 0x6bc12582f31782 0x1f6125831b00fa 0x340ed8d991961)) (q (w 0x3ccc16a8007002a 0x155c5988a4d17b6 0xbcc4b9804900fa 0x1262ae809700d2) (w 0x307403ec4f51525 0x27ac2aa8aab00d2 0xbcc2ae89731662 0x26604b8049165e))) (q (q (w 0x340ed84f508b9 0x2645ed8f3305aa 0x27ac5558b2f1662 0xbcc4b9855d0092) (w 0x336a024c09700d2 0x2cc469d80998e2e 0x287a089c2f312e6 0xa5c354418592e6)) (q (w 0x23fc10c8da7031e 0x1bac05986e28357 0x6be34786cf0dce 0x1c2a0d5c9730356) (w 0x24242bb851b0a8e 0x133c2e685cf1026 0x1d343a487450262 0x1dc0d781ab19fa)))) (q (q (q (w 0x840c2814f087e 0x25cc024806905e6 0x11b429b89ea8357 0x15c45448189183a) (w 0x6ac024809705e6 0x53c03b8069087e 0x6fc372418992e6 0x15c45448a050402)) (q (w 0x10140478091003a 0x171431b803101aa 0x9e42fb85f90bce 0x1b8c1588421031e) (w 0x1a3c36786b31e36 0x1dc0c486df0daa 0x840aa814f087e 0x25cc024809700d2))) (q (q (w 0xe4510401d8356 0x25cc0d5801d064a 0x76024806905e6 0x99412c813b0ae1) (w 0x12a018c04912e6 0x1eac3d9869f1b3e 0x4ea025c7af0e76 0x262047c553047a)) (q (w 0x145a018c0690062 0x1184555826b106e 0x2cc40b3804b051e 0x6ec31f83b505b6) (w 0x172c6048da71dca 0xbcc09888ff135e 0xc400e8d07012e 0x1a421f81af00ee))))) (q (q (q (q (w 0xc64b980210092 0x1f243e684cf06bd 0x15c204cc7d11812 0xed408741558a6e) (w 0x121c23088370096 0x28f42e583c10c7e 0x3074071812d1186 0x1dc0d7803105b2)) (q (w 0x264683809705e6 0x12400e8069087e 0x76a018c9730042 0x2d0c5488385070e) (w 0x341c04b82f30206 0x74034843f0132 0xc44b980210092 0x5b40458d988063))) (q (q (w 0x277c53a822903b6 0x12e0818a4d1686 0x62635680a50e91 0x10fc04c8031077e) (w 0x84024801d00d2 0x7600e897712e6 0x15c4047891b019d 0x7404b82f312e6)) (q (w 0x97c5e0401d8092 0xbda018cc1d170e 0x6120d5c10318f6 0x13d460240398072) (w 0x167c12f8af8830b 0x61617981851556 0x6be024806916d5 0x97c0ec84f50635)))) (q (q (q (w 0x6bc5268b430356 0x25c03482f3011e 0x6bc6be80ce835f 0x35420d7c01d012e) (w 0x35a0dfc1af08da 0x6bc463817b08da 0x1a404b81bf183a 0x6fc60e8be105e6)) (q (w 0x1a417989730aca 0x1bb206bc01d012e 0x1242b2811305aa 0x6be03480d7003a) (w 0x353c173855900f9 0x1594179846d1476 0xbcc0d78c1d05ae 0x74024809700d2))) (q (q (w 0x13d457a859e80fb 0x40c52681ab1576 0xc408985f302b6 0x12404b806905e6) (w 0x742b2807d01ae 0x28840348038803b 0x74192804912e6 0x61427c401d85e6)) (q (w 0x131400980398a0e 0x33c0d18225011e 0x21ac66d8973035a 0x12600e8069012e) (w 0x132c19a8365023d 0x3ab408c80dc80fb 0x132c19a807d1166 0x26cc12e811b0a3a))))))) (q (q (q (q (q (q (w 0x15c401c8c1d05aa 0x92c11080cf011e 0x52c66d88c712e6 0x25c43583250092) (w 0xe600e806905e6 0x13d440583ab06d9 0x15c40188b310996 0x17c1d6897680fb)) (q (w 0x5545e040cf92e2 0x159447680cf183a 0xebc4bb407d80fa 0x2f2403d84f51d5a) (w 0x145c4b8805f02e6 0x22cc03e833f068a 0x3a3c27a8e9880fb 0x1f40c980431016))) (q (q (w 0x1f611281b50e2e 0x13d422b85950b15 0x5dc74783d7088a 0x231c2ae819301ea) (w 0xbcc11281b50e2e 0x744358cdb00d2 0x273c4f540cf812e 0x15c41b288b91332)) (q (w 0x1c17988c712e6 0x165422b40d78016 0x13d406b813b179a 0x8940da871705aa) (w 0x14003800b019e 0x55c0a5804900fa 0xc9401c897319b6 0x1a4179809710d6)))) (q (q (q (w 0x387c4f540d7803a 0xb5c59885010a6e 0xe438b897301ae 0x25c4358cdb00d2) (w 0xc206bc01d05e6 0x35c60e8bc10a6e 0x14003800b019e 0x55c66d897300fa)) (q (w 0x21ac19280490296 0x7403482f3012e 0x14dc5ed40398072 0x34fc60e4049810e) (w 0xe4555859f0092 0x1a4179809712e6 0x319443187168073 0xbcc04b886b19b6))) (q (q (w 0x44a03ec01d00d2 0x12ec03e850709e6 0x2a2424f864912da 0x1d2201cc0690072) (w 0x10fc4b983bf1022 0x1cfa03ecafd0376 0x25cc5ea807d1022 0x1f657e81bb087e)) (q (w 0x23c12f8cf503b1 0x2bf4466807d13e2 0xc940ab814b0072 0x25c00e886b19b6) (w 0x8417988c700d2 0x22c22c401d92e6 0x11b44d98245010e 0x28404a40398066))))) (q (q (q (q (w 0x1f6581802080d3 0x2252047c2f31839 0x282436a409788da 0x35e1968331019f) (w 0xfa034c0691399 0x2c142ce40f58a66 0x21d441e86448227 0x20f46b886448233)) (q (w 0x34d44ad8d04823f 0x38c082812d0dd6 0x96c30085cb05be 0xb844dd8d3d062a) (w 0x1baa09dcd4d0efe 0xb8409d805d10d2 0x4ee16d8d4d0efe 0x41456082070759))) (q (q (w 0x2eac09d802d0f42 0x2b0407b82070232 0xb63d0813b020a 0xb451183710425) (w 0xb7a016c13b020a 0x4145bf817b06f6 0x26f44aa805b0c8a 0x1f0c057802c8233)) (q (w 0x7b437580250ad6 0x2f9c69e874d11ba 0x2f2416f8b9b047e 0x1e84003800d020a) (w 0x16c0ba402d8232 0x34f40f689bb1ba2 0x4643d08b9b05b6 0xb6016811f005a)))) (q (q (q (w 0x324a08cca3f1925 0xb43d9820d0506 0x47e3f08b9b05be 0x1f0a09dc8a10261) (w 0x8b409d80af13f2 0x2e6c12b86eb05be 0x1040c3874d0fc2 0x140d281ad041e)) (q (w 0x353208fc11f144e 0x5563f08c471b36 0x5543bf8ecb1355 0x1bac17086b10142) (w 0x2bc4a541558e9a 0xb84513874d10d2 0x56e3bf86eb05b6 0x35346c58d9d12ed))) (q (q (w 0x1f840aa815b188e 0x289c16d8b9b005a 0x26f20aac2df045a 0x15c4dd415b80ae) (w 0x5d40ad8d3c82eb 0xb6c08f885102aa 0x47e3d082df1736 0x2c2c0cd8b371925)) (q (w 0x47c01687b30fc2 0x7dc0aac2db000e 0x259c030809a82b7 0x13ec151859b1a7a) (w 0x47c4b6802d0026 0x191411f823b0116 0x4a0aac15b02aa 0x47c4b6815514c2)))))) (q (q (q (q (q (w 0xbe469e411f85be 0x5560e88b9b05b6 0x1ecc0aa8119023d 0x33d208cc1d1005a) (w 0x35bc3f0828313fa 0x324c3d0811905a2 0x5560e8802d0f66 0x311c0adcb970efd)) (q (w 0x1840788ac105da 0xb43d087e10dd6 0xb8408c803d01c6 0xf60e8815505ae) (w 0xf40bac0571a09 0x8740ad403d8232 0x1e8401e80f11582 0xb5c17080e3005a))) (q (q (w 0x5d437581d102aa 0x2144009402d8232 0xf600680070066 0x10fa08ccb7f007d) (w 0x5842fa4155971e 0x720adc16302ca 0xf4401f41658ac2 0x6162b4803e82eb)) (q (w 0xfa0c9c23d007d 0x126401f41a38aa6 0x6ae428803e834b 0xfa0d6c543007d) (w 0x14fc01f41af8a7a 0x76629c803e837f 0xfa0f3c529048d 0x14a41eb41f1879a)))) (q (q (q (w 0x81e1ea803e83ef 0xfa104c541007d 0x14a42b842198a76 0x8ee29a803e844b) (w 0xfa11ec537007d 0x27e401f423f8486 0x91e294896c8487 0x2ba212cc529134d)) (q (w 0x2a8401f425b8a52 0x9962948a9284bb 0xfa135cb73007d 0x14a458c426d95fe) (w 0xabe294899e851f 0x2c02158c52915d5 0x2e0c01f42b78a52 0xb4657b803e857b))) (q (q (w 0x126a176cc0b007d 0x14a465742f98a52 0xc962948c62861f 0x3562193cc81007d) (w 0x14a463243498a52 0xd7e6d4803e869b 0x2cc21b2c52912a5 0x14a4173436d8a52)) (q (w 0xdc62948dc285cf 0x5da1bac5291c81 0x14a41b541778a52 0xe5e2948d0c86d7) (w 0xfa1d6cebb007d 0x3b7401f43c39d42 0xf3e76f803e879b 0xfa1e8c5291e51))))) (q (q (q (q (w 0x14a45ed43d5944e 0xf664b0803e87af 0x1fa134c52904d1 0x14a4587407f8a52) (w 0x4e294801287bb 0xfa124c5290491 0x14a41514285850a 0xbde29482f68547)) (q (w 0xfa1a1c5290685 0x2f401f42038406 0x9ce139803e817b 0xfa01dc5290075) (w 0xaac01f426184c2 0xf962948be48557 0xfa032c065007d 0x14a414840038006))) (q (q (w 0x36629480d88523 0x3cca1dec3bd007d 0x14a41e243ed8a52 0x6e629481b8878b) (w 0xdea1bbc377007d 0x14a41c8437b8a52 0xfbe2948ad28723 0xfa018c5290061)) (q (w 0x1e401f43f18d26 0xfe089803e80f3 0x3292089c8190e91 0x5d450743f38206) (w 0x4dc1ee83bc87eb 0x15bc37843f783a2 0xf4691813487ff 0x40c1f983ff002a)))) (q (q (q (w 0x91c2cd8b6e87ff 0xef45d18d850ad6 0x40c1f98015007a 0xfdc00983f4880f) (w 0xffc13784070eae 0x1eea1f9c10307e6 0xfcc06488d900a2 0x74c5d540c98206)) (q (w 0x1a21f9c00500a2 0x6a428d43f582ae 0x2ddc21e8b8a8353 0x1cfc00988b908e6) (w 0xfde39c874313f6 0x1d2439f837d1565 0x4c0dc827109d6 0xffe1fb87390e86))) (q (q (w 0xffc21484eb0025 0x1d221ffc7390e86 0x1d3420b8b2b07de 0x10b42b587450ac2) (w 0x1d0c5038431012a 0xf4401840958e72 0x1cd4157847b05e6 0x281c2168427012a)) (q (w 0x15841ff87390e86 0x143428a808e8063 0x30745bb8112811f 0x97c281808f02fe) (w 0x27ac555854704b2 0x105c39c874305e6 0x2ddc009408f8e9a 0x10ac34a8b2b0e92)))))))) (q (q (q (q (q (w 0x1d3420b87390e86 0xadc54a40958e6a 0xc439f808f012a 0xffc2b0856b0e8a) (w 0x2e2a018c6bd07ee 0x28b4132408f96ee 0x44e1be8012812b 0xd2c1c0847304c9)) (q (w 0x9641be808e84b3 0x1d0c39c80310026 0x22c27a89d8811f 0x259c15883e703ee) (w 0x36414780771416 0x1ce43a180130d7a 0x23c39f846d012a 0x4b436740958062))) (q (q (w 0xf0422c896701c6 0x1cd4765898703de 0x11b401086bd003a 0x5dc52a86950e9a) (w 0x105c39c87430562 0xc4047873f08da 0x9640094095812a 0x23c39f80951416)) (q (w 0xc601887390e86 0x23e0a7814d1d95 0x2ffc1e08ac50d9d 0x1d3401c8385106e) (w 0x25623780210d2a 0x345c0a4807703dd 0x37941e087351d96 0x35b4237809519ee)))) (q (q (q (w 0x35d204ac74d0042 0xbfa096c46f1d56 0x2543a1812d0d7a 0x8445586ce812b) (w 0xc420b802112ba 0x281c1c083c2825b 0xc439c8743025a 0x5d467b8e4a825b)) (q (w 0x291a0bbc03108de 0x112c56283450782 0x4b41d681770042 0x1cec3a686950e72) (w 0xb34367803108de 0xc46d54095812a 0x54c04a8daa825b 0x25609682411a2e))) (q (q (w 0x4b611383b707f5 0x4b43b888070a3d 0x275c2508a371a12 0x151c17f8021159a) (w 0x149410f81ed0b3e 0x11b4230851304de 0x2412096c1811172 0x393444b822d1686)) (q (w 0x201c18b86010002 0x13420a9c26f0ee2 0x16f42bb865b1096 0x16dc40987730dea) (w 0x19041498295051a 0x10740b382270c8e 0x54e21f81e102a6 0x2bc47f89d71b4d))))) (q (q (q (q (w 0x16443b38b430dd6 0x167c2a381530fde 0x38ac0f6843f1302 0x9bc28c821f042e) (w 0x144c0c0817902fe 0x84292846d08c2 0x60445c851304de 0x662096c2ff025a)) (q (w 0x144c096833f0792 0x4b471285a2825b 0x232096c2410a26 0x4b412380130a16) (w 0xd220a9c51309ae 0x4b609681531c4a 0x960bc81c50049 0x54e15982ad1585))) (q (q (w 0x220c0ab8de90e69 0x49c03b87430e72 0x1ccc04a86b505fe 0xbe20bbc3b70e7e) (w 0x67410940ff81fe 0x2e6c6b3418180ae 0x2dbc0b484ab01f6 0x131400981d1026e)) (q (w 0x15b407f8197033a 0x8ac0378980832f 0x86c39e897683df 0x2f245c7808b03de) (w 0x3ee02e81d101f6 0x60407d816d13b1 0x235c0e881370bb2 0x4c0cb856d01fe)))) (q (q (q (w 0x323a07dc01d087e 0x3fe73687c70952 0x22520c0c23506b1 0xe7a0cbc89108de) (w 0x14c5f3816b05be 0x7be04283390046 0x342113c8af0afd 0x8d607b8085039a)) (q (w 0x23fa146c1310dc9 0x104411a428f9812 0xa565f38032846b 0x3dc04281cd0199) (w 0xce414a40cd8822 0x33405c8387070a 0x7bc1d580cd846a 0x26cc12241ef846a))) (q (w 0x3341d442958066 0x3360f782350272 0x334015816b073d 0xce40f781030202) (w 0xd42015c235010a 0x3fc45c408581fe 0x19b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,1058451475145834560),(4,1026919682631073927),(7,8412526041763293757582),(9,1917043),(11,1053922586415644778),(14,14362878139),(15,130869909619371662761017375),(16,14362787926),(18,8486344547104082747565),(20,1058448728514551943),(21,14161666199),(22,9150643509288452087928),(23,36574286124867380446683161),(24,119309226369078),(25,1917106),(26,118210385412143),(27,128655746875456),(28,128657961468086),(29,12483534963),(30,128655881101459),(31,1062978719441043570),(34,8117513250619136376978),(36,134702389682331),(37,62568847983097573956378774),(38,842273747377578119),(39,3800421123141765816351),(50,869297544567668850),(51,8634085150472828559449),(52,1013393482733314071),(53,202326046220401),(54,2028471240184499819158772492877830),(55,124807254859944),(57,103375628089503363965288518),(58,277330306792439746886575341625),(59,963870386419859479),(60,1080992566382862450),(62,1288147153386397727),(63,9187428918740993122419),(65,13557522589),(66,116561924391106),(70,2039994),(71,9150598470542459920441),(74,123707273224246),(75,1843395),(76,5030631862445970836595770831593519),(77,1058448728514699406),(81,118211795763354),(83,8117031311027879731231),(84,58035154348203282918801439),(88,1085469777194246313),(89,36574175471421784959868953),(90,1035928528602734689),(93,15101141145),(94,120959232548978),(95,932350687727312960),(100,118210050777247),(101,1026919683100868776),(102,14832697538),(103,5829562985544474452023),(105,1917111),(107,86867257614391),(108,8412728726837745885299),(109,15704997989),(111,71032878224385271357874344),(112,544971292731129894),(118,873801142785794205),(120,113260302065807),(122,16443531378),(123,1695927),(125,69823362131476081516896302),(127,229),(134,74961887138102021258993686),(135,8855473096552094556231),(136,102815747006621),(137,8412692692543840206963),(138,113643491678320666228826199),(139,12483125315),(140,842266599142613106),(141,129754922918058),(142,103669853657478479611355161),(143,74961887160650264221007992),(144,9150449851754554531870),(145,128655343976476),(146,15704997955),(148,12550815901),(150,16174653495),(153,134156191015117),(154,100067303481398),(155,129205704024239),(157,247725469846462486),(168,9150449853955188408377),(169,8265010641466331177056),(170,1058448728715903022),(173,30239724167190),(178,16711688379),(179,1585333595798208599),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,14430134386),(187,56221765740376878754291735),(190,129206509035667),(192,36573585126071831024336951),(193,8486434621845811880075),(194,1499250),(196,8855256894083166822423),(197,2089335797133173826439968242941962),(200,12027750056905220087814),(201,102816485367922),(203,1013417131025612955),(204,1117025214578606280),(207,123709823836313),(208,9150670557277314531480),(209,16443154546),(210,129208120270962),(212,7464223873909382567510261274869794),(213,7158178972145177116786),(214,124808731189362),(215,15235440754),(216,103367622153040725921095702),(219,9150666030035837517881),(220,74962293205221808157507699),(222,8892172917275381571719),(223,15235178610),(224,14362820694),(225,120958292951208),(227,846820506821127387566534443087),(230,13892771975),(235,71335294236808805858263178),(236,134705409843314),(237,1053937981860438154),(238,1053956124741828779),(239,1053944579064422538),(243,819754100241612915),(244,1360119526481846310),(248,14295916658),(249,15101075615),(250,74962256181109477985755193),(251,963886882650996851),(257,72846451614918130630205554),(259,14161174642),(260,14161436786),(261,1085496717980688559),(264,106394622792134991236792407),(268,134704335839346),(274,1117019165787865203),(275,1544801199621603384),(276,932332544376094855),(279,111230326025547615587631201),(280,16175161513),(281,1117025214511292585),(283,75264303285667088343408793),(284,896264160105914399),(285,16443400306),(286,16443138162),(287,102816350888050),(288,2039922),(289,118211057238130),(290,837769598330101906),(291,15436898419),(292,71032804631086301759873139),(293,16712081601),(297,930967483754975380807849967682),(298,614090803521155593099473961025),(299,8412557569709665673355),(300,129206979240051),(301,1117022464725647475),(302,15839436914),(304,837736058795597913),(305,32947139744630824428175394),(306,990909579994415219),(308,71031291804385585078034547),(309,111063224967282),(310,8117517755320221515890),(312,8670983145520491061442),(313,120958427046002),(318,783682963702538262),(319,2040042),(320,1080966727188471920),(321,8892357563211104788655),(322,8338874180054748971122),(326,1288158146892480534),(327,69521499588894111318663190),(328,9150670557275636482163),(330,1053963271567491218),(334,990905181343809707),(335,9150593984536695742522),(336,3800421137437027655711),(337,842273197487636595),(338,932341891634372743),(339,842270991215616031),(340,788217356300263559),(341,1099007514245226610),(346,806175123316138009),(348,1916979),(349,7637861873705840361526),(350,124259109658738),(352,9150454354254805311640),(353,93469830922286),(358,15100797085),(360,120956816351346),(366,4464404832802530803734),(369,62569069307998211073687698),(371,1117016415263948915),(372,66495384587222947348234278),(374,8412634141899722276978),(375,11437526291493953937430),(376,106115422896285),(379,963881381267652723),(380,6899902034917157068915),(382,8412728719690920632473),(383,1761394),(384,1058470171139063982),(385,188030850195478),(388,1085496718316134569),(391,56826413437437135541125235),(393,36573216069575573701386266),(397,134156257861819),(398,9150296712869919252510),(399,869290946692645017),(400,131956832059494),(402,1117021912754921587),(403,864753805920100416),(414,1805998431794724930),(416,7121280979301101592634),(417,1679475),(419,544965794837291033),(422,1117022462577901683),(423,8412728719690920353945),(427,15705006261),(428,1441218405574606903),(429,554652149554246349471216975898),(431,837732206746263575),(432,8486434619096563007647),(433,1058469622255902914),(434,1013427577795747955),(435,12618117929805699014681),(436,1058464123825021063),(437,71032029692171177501450355),(438,6936818044912748806259),(439,1099010814995218638),(440,132504104575091),(442,74962293205220706565341299),(443,8670834484396086411328),(445,932344090925940851),(446,8670996654669434552514),(447,544992735355478041),(449,770195809891303502),(452,1058470171138973835),(454,1053955576194228362),(455,129207046324394),(456,596758131850878358442323738739),(459,9150593984536695955545),(460,132506923573449),(461,72846525437937515333279914),(462,15101149338),(466,1932110767105736791),(478,581890458266250536891381235826),(481,120960709116018),(482,115462613713011),(483,1080977173152276544),(484,1892466),(486,68915708536074926610923634),(487,579414578187675272741955616882),(490,842273747041992818),(491,1103481976277581939),(492,134702725021810),(494,6899902032168378056819),(497,3246919721736663646228),(498,13087752307),(501,7158187983745028841627),(502,950359589014364275),(504,129754990026866),(505,8671005642625087955083),(506,8301904116411758010391),(509,9150512907648506642489),(521,896316391606640786),(538,113261912268854),(540,8892389055966795538488),(543,1425454),(554,9150404801458388541468),(563,3689767695691844960284),(565,129207717437594),(572,1026944423119003801),(575,8302030234250869194904),(592,15705358563),(594,1085497265521926305),(607,544983388030165023),(629,129206375112879),(645,1085496717980688557),(663,7626953570371634206016490371997718),(678,1675403390463148084),(707,15704998003),(713,219909976834106),(722,9150648031032437604531),(723,14351864145614343323654),(724,13892698251),(725,14942159955973048975366),(726,14315123789751604543522),(728,3449143),(729,4464621031976145002552),(730,19260629030),(731,3547439),(736,157783073046566),(737,3449113),(738,3514649),(741,3383583),(745,3547423),(746,14794739135668052885538),(748,1058448728514674830),(751,120956950569102),(753,211692274780987414),(755,3481903),(757,31133455808771750302703654),(760,1589801458478759958),(765,3547447),(766,176477455179807),(767,80273610948675),(773,3547457),(774,132506923581645),(777,3318087),(779,1824012830304206914),(780,1837523629186318402),(781,711649014735487006),(782,1035908187906162790),(784,3383631),(786,3481935),(787,3514703),(789,3187027),(793,188571546370118),(795,3514711),(798,1080944184179867760),(802,1116972981198831736),(804,2040035),(808,3383655),(809,3449191),(810,3481959),(816,1360143716006092842),(819,128655343943704),(822,247607957310063223079140941863),(824,1801504180029521972),(829,71032730821583759226257542),(830,122408203798455938494070850),(835,1441187618846343197),(837,2029367048982220718102),(861,7600896314770914394139),(862,102266796138550),(888,819735405792378934),(889,837749804301860922),(891,864771402066083904),(894,927821796849270862),(896,1747451636638908482),(897,1008886590141939808),(899,1103488024195801248),(905,157236001497113),(906,126458200187085),(907,131953543487662),(908,113812943519879),(909,9150670554529273585864),(912,108211921663782136115421254),(915,819754099772031030),(916,391843957598208031),(917,842269899086880907),(920,123159128227894),(926,15101214874),(939,7637740263871517638790),(942,102816283877533),(966,7158178969948368552070),(1019,1117005965339533409),(1021,1058449279075737739),(1024,188022327369750),(1026,9150621011627119288416),(1027,9150593972441799458873),(1028,292766414526472218),(1031,24092614712),(1033,3449209),(1034,4464621029226359300152),(1035,544999333566095416),(1037,1843360),(1038,3383599),(1039,207263780757535),(1040,4464634536726975152184),(1042,2892063),(1043,4464580488031405129753),(1045,170980568432728),(1047,131951999328286),(1049,544999332492353592),(1050,15101296729),(1051,129207381934287),(1052,127008023109834),(1054,13892804747),(1056,508966138500472874),(1059,131953878376506),(1060,131956429242426),(1061,166033168457775),(1062,932333094467477639),(1065,11437526296992653131814),(1066,129206508961863),(1067,25841342079002),(1069,7121280982050149761170),(1072,121508920557632),(1073,16175161576),(1074,15101075609),(1075,132506923581642),(1076,35738154688534),(1080,932341340871843994),(1081,963850593868234838),(1082,1040445325121503367),(1083,3514721),(1085,2744623),(1086,4464630027627306311705),(1087,36574249186328391132061718),(1089,1026944423119028377),(1093,13893214362),(1094,544992184123187247),(1095,8264857495984155508782),(1097,23689682970),(1098,1802435),(1099,3383607),(1101,4464634531777360658488),(1102,2629943),(1103,292764214899187734),(1104,1292563332980850710),(1105,252231818252902422),(1107,3449175),(1108,2810143),(1109,396364600662286361),(1110,3383639),(1112,3209985700644520189978),(1117,9150593984536427307062),(1118,3514655),(1120,932347937941610635),(1121,3247018808625449877526),(1122,87971601784979),(1124,842261101920067731),(1126,106115422896282),(1127,436899747295928380),(1128,102815008735374),(1129,126456320385126),(1134,932341340804694166),(1136,35738154819622),(1140,2941271),(1143,1504313882884890703),(1145,8486340029205837258813),(1147,35737886253078),(1148,106115422896298),(1149,116560246309013),(1150,10335526995),(1151,25841073643542),(1152,9150666050926625734753),(1153,8486340030308973068315),(1156,3481969),(1161,35737886384166),(1169,864792845160399020),(1178,102816753819802),(1180,8633918497494601515146),(1182,292766964282376230),(1187,16710942806),(1192,35738154819626),(1195,1860017436120989718),(1196,113810661818503),(1201,1116998270905163831),(1203,120960373448863),(1204,13872496542762075086873),(1205,13208332681418425950255),(1207,932333094467453063),(1209,1581239),(1210,129206509420686),(1211,16107962574),(1212,129207784038539),(1213,175929981149239),(1215,13872496541113814548536),(1216,132506923581610),(1217,13872964974300141256760),(1219,10589421956753596620825),(1220,134156593750236),(1221,131953878524016),(1223,131954281717937),(1224,1058470172078719165),(1225,1116999922856960055),(1227,108202661326189092844003375),(1232,1053955573241077907),(1233,118211393175753),(1236,292764215704494102),(1237,2398346976349900914710),(1238,2066283061724846440470),(1239,25841342078998),(1241,14765433011),(1242,120960373448851),(1243,15839494325),(1248,7852630109),(1251,3579082729849721643039),(1252,15906521293),(1257,13577794533530465607783),(1258,14764843069),(1259,132506990731465),(1260,102816283967647),(1262,13556752467),(1263,1597594),(1267,123157517049910),(1268,720663361620656174),(1272,8892357570357997478059),(1273,15101239507),(1277,8412728729038313152706),(1279,113813010899103),(1280,129207717478605),(1283,8412728726839155589314),(1284,391858252256043039),(1285,9187505493132019597506),(1287,1053957775351300234),(1291,157784281145373),(1292,932356186829086879),(1293,18438295717155610424459286),(1294,106115020226720),(1303,1504258906229694538),(1305,15772262554),(1307,15772278982),(1309,16376406204),(1310,3247018815222519644182),(1311,1085494515534741673),(1313,6973675491067398676618),(1316,252231819058208790),(1317,21542199322),(1319,8670992143371883397274),(1322,8412728726838417309849),(1325,1288061931101593622),(1327,129207784562893),(1328,129207784300683),(1330,396364601467592726),(1331,3247018808627060531226),(1334,238054669541398),(1336,292766413452714010),(1342,123709554942105),(1345,175926222970905),(1346,238052388118583),(1347,1288077325875011610),(1351,13208413754460270772294),(1352,7453178213453494149142),(1355,3210026235790281293849),(1356,1085496717980680366),(1357,129206710657163),(1361,806232304901111955),(1363,8892393559566422908984),(1366,391848905467682847),(1367,136354273886236),(1372,129207783759947),(1373,14295728282),(1374,1116992773347090489),(1376,7158129430352400441490),(1380,15201107975181051633720),(1381,12655457293009133510712),(1382,132506990485703),(1386,8670987639222433071242),(1388,226507516026905),(1392,9187541523577433555138),(1393,14764630091),(1395,132506923532469),(1398,130305953980587),(1399,129207381516427),(1400,129207381745803),(1401,9150666047630171045977),(1406,106115422830746),(1409,157236001693727),(1414,15975344274332178636847),(1417,11437508310082001494038),(1418,1026919682631098536),(1419,15772434637),(1421,12618036865563303231567),(1425,1085496717913694368),(1430,129207381745837),(1431,136903963140277),(1433,1843416),(1435,596756014607177867081553363110),(1436,864788446912536744),(1437,6973693518111768363158),(1438,23689961528),(1441,103366643761311),(1445,8671005661869159080130),(1446,20268277807),(1448,8264798946442771046479),(1450,132506923622627),(1451,102265185525790),(1453,113261912399926),(1455,129207784562827),(1456,9150670557277784318166),(1457,129208120172751),(1459,202325776801900),(1462,120960373383315),(1463,1062978719843836079),(1467,8892389114799325806786),(1470,12618009843414642122777),(1472,990907379427532979),(1476,131956429209654),(1477,1080977172481187894),(1479,1058448728716075162),(1480,1058448728715944075),(1481,4464548965583463874585),(1482,35737886384170),(1484,115462278439071),(1485,102816485294234),(1487,12550750365),(1489,1058449279075868826),(1490,554655172828305338993608933524),(1491,87421443268750),(1493,8486322025257252274310),(1494,896312544523829383),(1495,14765605011),(1497,113812742463647),(1503,544754977133921312355193667730),(1506,8855306450175031238710),(1507,932341340871843987),(1508,103366643761299),(1509,8523422699330979029146),(1510,136355885244596),(1511,222109201236019),(1512,132506923311279),(1514,131956429013022),(1521,463924642386993199),(1523,873796744135131270),(1524,8633913992245169840270),(1525,123159127662688),(1528,7158124910807975280774),(1529,113812541137055),(1531,1008923974476701785),(1532,129207784562858),(1534,116009148244110),(1535,13557293213),(1537,963870386017198219),(1540,8486511180284925698087),(1543,1035947225669755014),(1544,136905372827849),(1545,129207784546474),(1546,131955221282874),(1547,927847083938684992),(1548,1080987069697228864),(1549,131956428636239),(1552,391843407305424927),(1553,463918594066341919),(1554,3800425643785433899033),(1555,12617969311018801094687),(1558,1008906379673067574),(1559,1080987069697146934),(1560,1080990361252012111),(1561,8855274911783164182555),(1563,1008893185533534238),(1564,1080987069696950302),(1565,131956429291584),(1566,1080977170870575134),(1567,100954161410918088182521930),(1570,103915324973103),(1573,837768498281513018),(1574,788217906391621767),(1576,8412526042313250930856),(1577,8855094756801476567119),(1578,123159128260666),(1581,7158183480145401471146),(1583,113260301787166),(1584,810742502202261534),(1587,131955221053470),(1588,864790096045736000),(1591,972895730300797075),(1594,123159128309824),(1597,111063292403859),(1598,1058448729185902765),(1602,101716571013289),(1606,6862977020473640075402),(1610,16174669997),(1612,842269349196808334),(1615,842270997188452399),(1616,136905372827817),(1622,968383331963191431),(1625,136353267253345),(1630,9150548933144977547322),(1631,113259899133976),(1635,1058470170803527855),(1637,13826023521),(1638,128656685744225),(1640,8892141388779454971934),(1642,136351925076083),(1643,132505916629165),(1644,1657391190910009447),(1646,136905036882101),(1649,1121528809910419486),(1650,123159128031262),(1658,134156593750204),(1659,120960373448861),(1660,131951999180830),(1661,74961887183172657987985472),(1663,1053963273178300620),(1664,1117015863091470423),(1665,752189109372567687),(1667,1117015867252736089),(1671,581900129672843494267743715462),(1674,127004197142558),(1676,15772278926),(1680,129207717453971),(1682,108202698242195238399959087),(1684,1053956123936522411),(1686,136353267253361),(1687,131956429406321),(1689,58639654547857848767987850),(1697,15772278919),(1701,129758144053387),(1704,1085496717578084539),(1705,16175161520),(1706,132505916514461),(1709,15839535292),(1710,68917073748281861346967709),(1713,124806650757288),(1714,8412557571359201657000),(1718,9150548930945954291766),(1721,123615100178952994481725446),(1725,129206509101195),(1731,7158178970498392998043),(1732,8486430102296889712670),(1736,8375664084311025746090),(1737,102816485359770),(1740,129206710821018),(1743,8486430115490425069607),(1745,113262180851790),(1747,9150620988537844391975),(1751,131957099749488),(1753,166037731794982),(1757,131955221332032),(1758,792729753027199111),(1769,129207381909651),(1773,129758144340138),(1774,132506923409578),(1778,15101075613),(1779,544971292730974230),(1786,14094147738),(1787,1053944577185104006),(1795,8597218666330316988586),(1796,2398346976348290105366),(1797,1080977172749623354),(1800,113643491624268673533354039),(1805,9150512902143969075257),(1806,1080949678986092572),(1808,15772278855),(1811,8892195438572791562396),(1812,105565599457344),(1818,74962293182703809685160130),(1821,128656686399566),(1822,128656686399585),(1823,124807523311784),(1825,136355146842232),(1826,128655343992862),(1829,128655344189494),(1830,128657894359136),(1831,1058457524204880006),(1834,1085496718316282025),(1836,131957100331120),(1840,1085468127255675049),(1841,9150422813660022513722),(1842,102264782872600),(1844,1058470170803527819),(1847,7158160953350030549130),(1849,128658297012326),(1853,1035941171577012321),(1854,131957100331105),(1860,8892389113697934983342),(1864,106114751733806),(1865,123157785501792),(1867,7158178974346951868550),(1870,36574286196933771584528409),(1874,579414578187675272742492520582),(1878,7416487435122425118868),(1879,8486466157489234174016),(1880,1085497266461556937),(1881,131955221250102),(1882,873801694353555615),(1886,7600743172038122463310),(1889,131956831207503),(1892,65289816399338940839149714),(1893,1116998272919207993),(1894,1026944423119020185),(1895,35737819144217),(1898,1441288232415461441),(1899,2066283055127776673814),(1900,9150670557278186832060),(1904,123709487841433),(1906,8855473083357954695207),(1909,3800281511003024515097),(1913,3800277004654618165270),(1914,29058392086),(1915,3210102802479893921814),(1921,107214867251356),(1934,16175169705),(1938,7084369463005371957271),(1943,123709554942109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282a09cc0ff140d 0x3fc52a41ef81fe 0x2607f8008846b 0x2dda156c0ff15c1) (w 0x3fc06542af81fe 0xac607f82ec8197 0x3142159c0ff1795 0x3fc6b242b781fe)) (q (w 0xbf607f82fc85db 0x38d219fc0ff1629 0x3fc38d434981fe 0xd4607f83cc8697) (w 0x27c21cfc0ff1ab9 0x3fc00743a981fe 0x95e07f8256801f 0x3b321d5c0ff08f1))) (q (q (w 0x3fc59b43ad81fe 0x92607f8248879b 0xa0a1a7c0ff069d 0x3fc06c428381fe) (w 0xf4607f888281b3 0x6e21bec0ff06f9 0x3fc1c841b981fe 0xf9e07f89fa8723)) (q (w 0xbba07fc0ff0225 0x17f41ac4113814a 0xe4c03680d485df 0x2b9c6688d5280db) (w 0x1074243882f08c2 0xfde504878487df 0xffe3c280af0605 0xf22203c56b0039)))) (q (q (q (w 0xfda204c4e90026 0xcc419683851072 0xe8c3c084090f26 0x2bc18186350c4a) (w 0xcbc196856b0f0a 0x102e2c783c887ef 0xcb42008a850c71 0x1e142af879f0662)) (q (w 0x1d442b5801d0ed2 0x5341c8440b8816 0x108420e869b0f12 0x157c3cf840b0656) (w 0x1b541e4856b0f0a 0xe46204879307ee 0x2f1c0a081cd0bfd 0xc5c3b443f780ba))) (q (q (w 0x15fc2668527043a 0x18e4456860b0cf2 0xcc4196841d0802 0xd9c4568ad88813) (w 0x5340a7869b0ed2 0x1e7c1fb84090f12 0x9bc19683f30482 0xfde3c280d70722)) (q (w 0xcb405786330605 0x218a204c785065e 0x188c32984b3099a 0xcb4199832f0746) (w 0xe443c783f70f02 0x102e2c783f785fe 0x91c205820b0ea1 0x1d421fbc39107ee))))) (q (q (q (q (w 0x7a43a8440b8b1e 0x2bc4ec86d483d3 0x140412382ff0f0a 0x8043c081bb070a) (w 0x195c313832f0746 0x9d40f48279045a 0x12e432c85b70bf6 0x1c740c7832d0666)) (q (w 0x7a61c8878f07ee 0x1da414986490f3d 0x381c1cd821d16de 0x218c0e8839104de) (w 0xccc5f1420183d2 0x1e3c38e839b865a 0x234100c2010722 0xa4c5e8876887ef))) (q (q (w 0x7a60f483f70f3e 0xfde197832d0745 0xe141d38acd0331 0x23428383f70f02) (w 0x63c25c86570c4e 0xcb410081e90e3a 0x7a61c8878f0666 0x40c100c209141d)) (q (w 0xbfc20486d50e56 0xcc00983570506 0xfde0f483a1024a 0x4b402d8dbd0011) (w 0x4c1ab81ab0506 0x60c0f4832b0066 0xe441fb878104de 0x1da2092c1e9024a)))) (q (q (q (w 0x904110879f0526 0x144404284e10a4e 0x9d40658f1d057a 0xcc1ab822d025a) (w 0x163425c86590bf6 0x49438e8117031e 0x1e3c0f487930942 0xccc195832d0722)) (q (w 0x11b41048458824b 0xe46547879e83d3 0x1e7c1fbc18f01c1 0x8b41e482410f1e) (w 0x13a43b480330026 0xccc196896a8813 0x10342b5878e881b 0x22b41ff86070caa))) (q (q (w 0x2e52207c3170c02 0x1e3a208cb430376 0xffc206878116c6 0x188445686510746) (w 0x104436a83170c02 0x1e7c149832f065a 0x327c1bd87808823 0xcbc19681030746)) (q (w 0xcbc20786d4865f 0xbd418886010c42 0x1e7c149841105c2 0x157c1cd878e8623) (w 0x10243c987690622 0xcbe12083118e3a 0xccc196880f151d 0xe6e14981250f2e)))))) (q (q (q (q (q (w 0x1e7c1cd83c90f1d 0xc461888769065e 0xcbe09283b90f2d 0x16dc3c98db317f1) (w 0x2a3c0c786590b1a 0x101c3cf82470f1e 0xcb400e856105fe 0x1c7409287970666)) (q (w 0xee43c043118622 0x4943cb83110737 0x1e22204c40b0623 0x107436a869b14fa) (w 0x10041ff8367082e 0x103e3c28331065a 0x1e3c0d2c1a50601 0x45c204840d0f26))) (q (q (w 0xcbc3c083110e3a 0xf0a206c6350caa 0xcbc3c0846d070a 0xc4408b87930812) (w 0x2941d6869a822f 0x103408b87850606 0xefc3cb41178656 0x45e08b8789024a)) (q (w 0x102420682ff07fd 0xe4208bc1170daa 0x200431a86550482 0xccc19688dd013e) (w 0x1e1409287970f1e 0x103a181c11705fe 0x2343cf8a8f11d2 0x4943cb8333065a)))) (q (q (q (w 0xbfc3c783030206 0x35e17f878501ae 0xc0e0098385198d 0x35c123840b022e) (w 0x35e09287970736 0xcb43c280fb019d 0xa8c06b81f90662 0x35c2b5811704de)) (q (w 0x163c3a8801303a2 0x2ccc3c440cf822e 0x33c1e44117876a 0x61439b40cf81ae) (w 0x3dc3c040d7819e 0x1e240678737076e 0x33c2b68736824b 0x33c2b787368623))) (q (q (w 0x105c08b87808657 0x195c31b840101ee 0xcc4199832d151e 0x158c3cf832b0f0a) (w 0x33c39b83110f1e 0x141c1cc8198822f 0x35c2b181250026 0x1e5c06787370622)) (q (w 0x4140b440cf822e 0x66c53081371a1e 0x45e1dc8da281af 0x496257824701ae) (w 0xb9a0b4c9f303ed 0x1db44c7831505c2 0x3364337860b0772 0x14644b98563005a))))) (q (q (q (q (w 0x91c5b785030bb2 0x45c0e8820d095e 0xb628c8977024a 0xb5a08bc2810ec5) (w 0xb408b41259676 0x234c07b858f0026 0x275c06685a2805b 0x15e208bc31505c2)) (q (w 0x7de40985b11626 0xa5c0fb85cd0261 0x121c29685f083ef 0xc4614b80a11042) (w 0x422195c453136d 0xc42084c45b175e 0x39942308e93084a 0x116439e86bd0da2))) (q (q (w 0x20406180c1016e 0x23466a86f307a6 0x26cc0f340818b1e 0x4c2868dda816f) (w 0x32645cd800e8187 0x168a04dc1d10136 0xb844a8431188a6 0xcbe1c28242865b)) (q (w 0x37a198c0c70451 0x2c0c39c40df82f2 0x2bb412d41798dae 0x11b40b387cc8667) (w 0x29c43bd439188c2 0x3f437380e312e6 0x3cc36281050ec6 0xe6e082898a81e7)))) (q (q (q (w 0xe4441b80a70f5d 0xf0c17f87be8787 0x18fc019808d0fe6 0x21c071812f0b96) (w 0x3f437381050112 0xe6c07987490fca 0x2241cd83c88113 0x3ce41281668113)) (q (w 0x39646cc83c9187d 0x224103845f06f2 0x18fc31082ff0f7e 0x22422c846102ce) (w 0x1f343f987bf040e 0x1164236808d05fe 0xa121cdc2070112 0x5400381ab149e))) (q (q (w 0x224103845f0736 0xf2425043c3801a 0x1c0d583c3050a 0x224103839b002a) (w 0x1cf460d439b801a 0xe6c6cc8dae8787 0x1eba1ffc0890116 0x22c1ff83c38786)) (q (w 0xf141e143ff8112 0x10fa1e1c39b0112 0x1dec1ff8b8f193e 0x2241e183d3003a) (w 0x28da044c015007a 0x2244c542398472 0x63c08940898736 0x12441cf848e8737))))))) (q (q (q (q (q (q (w 0xf0e067867c873f 0x119a1ffc0cf0b55 0x33c19e4401819e 0x10260678616867b) (w 0x1862205c0cf0e01 0x33c2d3440d819e 0x94e0678252881f 0x35ca0c5c0cf0315)) (q (w 0x33c3364411819e 0x7e067801e8847 0x1b203ac0cf00e9 0x15431e406d819e) (w 0x33e04b834e80ab 0x9c203ac4a300e9 0x25cc42d427187ce 0xf9e20f8c24869f))) (q (q (w 0x2d7a20fc38708b5 0x11b420f4427835e 0x91c5af8012883f 0x90e1c382431072) (w 0x39145048353074d 0x842d480531c96 0x117c1e080f70486 0x299436e4353870e)) (q (w 0x3b2403b8d011522 0x107c1598c0f0482 0x3dc00280d10042 0x3417b85a900a6) (w 0x117c1f483c10486 0xe9c1c3845b08ea 0x14c23a801d02ba 0x116c121841f0b52)))) (q (q (q (w 0x117c2138353070e 0xe1c121800d05ee 0x374c33d4053907a 0x2ebc029816f00a6) (w 0x5760ba845881a3 0xb2121c2930a5d 0x112159c1850ada 0xec4c48ae7179a)) (q (w 0x6142b182b308da 0x22159c057000e 0x6f473083cd024a 0x31f400441258336) (w 0x8c092898f190a 0xacc0e8820d12e6 0x2e0417340098336 0x158c2b7816908da))) (q (q (w 0x4944c78009050e 0xacc0e88185041a 0x66c00389730046 0x4962368ae68013) (w 0x6f62d185070059 0x6f41858ae70059 0x323401d856d12e6 0x66c00485d9000a)) (q (w 0x121a004c18508da 0x22b443b840311fa 0x1a7a016c6010c12 0x16b20cdc7b3052e) (w 0xe1406841bd881e 0x340c3ab42879a86 0xf241f2816a8567 0x11840798a8685cf))))) (q (q (q (q (w 0x225443987a101c6 0x1c0c2b5855f13be 0xce45cc80970c36 0x1bc4173816b066e) (w 0x25c5a840f38ada 0x77e56a81de85cf 0xc2e19b816f10cd 0xb9e31e82e70df9)) (q (w 0x4bc30d430b8616 0x17a45cc80e3117a 0xc2c0c781fb078a 0xce40dd86f10026) (w 0x77c21f80f30c3a 0xc2e0b7816b066e 0x1c0c05a85630f41 0x5ac079830b012e))) (q (q (w 0xcc16a89de816b 0x5e417f88728617 0x63c0fd85e9117a 0x314a0bcc43f0de2) (w 0x2e640bc435390ce 0x77c0c283390376 0x2d40b7816b066e 0x277a05ac0f30c3a)) (q (w 0xd4c6fb40f3832e 0x5aa0bcc33702de 0x5e43814197812e 0xcdc19c8b99032e) (w 0x3c0a0bcc38302d6 0xe0a0cbc89508ea 0x5e40798703076e 0x4dc185417982d6)))) (q (q (q (w 0x4de05a816b02f2 0x5e6356810f06cd 0x1c9a0e9c1d31a95 0xc5c3b641df95ce) (w 0xbc34b430b87f6 0x2a8a017c7671cc6 0xd3a1a9c34f01fa 0xafc0a58033118a)) (q (w 0x52c4268ccc8707 0x5c4608ccc870f 0xe0c3b083871192 0x4c17f40178296) (w 0x25cc4e387468707 0x5c37283830f7a 0x25cc1688294870f 0xe0c2308013003a))) (q (q (w 0xcc5b6829487d3 0x229c23084030782 0xfa43618a5b0b9a 0x1ef4057801d0ec2) (w 0x1b944b987470706 0x9043f74017802e 0x1ef400b83e9883a 0xfa41c380130706)) (q (w 0x5e1c187bd0026 0x28414b82b91359 0x121c00d806c870f 0x170c2d8863f04f2) (w 0x109414b85cd0b96 0x1c241c380eb051a 0x28413f87ef0faa 0x1aac4b987470dca)))))) (q (q (q (q (q (w 0xad4178401b802e 0xa5c372801b0ec2 0x9fc3f789730e8e 0x6e36180170d56) (w 0x9fc00d81470581 0x2f200dc6c3002e 0x1b0c00d801308ea 0x2941c187bc8037)) (q (w 0x5c35589730e8e 0xe4c19e867080db 0x121c4b480930122 0x171443b867901aa) (w 0x8b413b85f9112e 0x109414b80330026 0x1fbc00d806d0123 0x1d1c00b86ab04fe))) (q (q (w 0x10fa00bc7d512e6 0x71421f401b842e 0x24e64c843e80db 0x1afa050c87d068d) (w 0x10e43a440bd88ea 0x3ae4ab8ac881ab 0x100a04dc09b087d 0x204c2d888a70486)) (q (w 0x1cc315840a838b 0x90e4b9843480e7 0x37e4b9821501bd 0x9210accc7087d) (w 0x5840fd4025842e 0xc1c67a416182c6 0x5dc39d41638346 0x83c21f4177815e)))) (q (q (q (w 0x35541398d628347 0x83e6aa8c6883f7 0x1a6202ac05b00a9 0x163c62a421786ce) (w 0x9e6066828684e7 0x8e2143c461050d 0x12fc39942398782 0x15b42b58cd50382)) (q (w 0x6e60dc848a851b 0x38a41e4858f0519 0x59c3ac428d8792 0x11423082b58ece) (w 0x29942e583c10c7e 0x4c2022c1270262 0xbfc0e040ab8156 0xbc611a81588583))) (q (q (w 0xa34123838510cd 0x2abc22d427384e6 0x4a183c0e301d2 0x9ce2c7884704e6) (w 0x15604480551a31 0x372139c2731d25 0x794131433d846a 0x79614c829b19b2)) (q (w 0x3b62131c37d1665 0xd1e1cc81251c4e 0xc6430288131305 0xee44c5437d899e) (w 0xd0c1318755068e 0x4c2c7803b07ca 0x31a2139c273051a 0x8cc10143878436))))) (q (q (q (q (w 0x8ce17089d28407 0xe6639e8df50d7d 0x61205ec46d0179 0xb44bd43e984e6) (w 0x122a016c0af083a 0x11b401c8a33055e 0x1d9c4ef802d0eb2 0x3842016c7330382)) (q (w 0xa843aa42af903e 0xe41e0845b070a 0xabc3ac873d08da 0x1ccc0168763099e) (w 0x1d7c17f81c107d2 0x38c139828d0ece 0x168c0ec8e88805b 0x1aea150c5071312))) (q (q (w 0xb02157c1271c3a 0x1ad44d5840b815e 0x5dc434440f88aa 0xb440e08295070a) (w 0x103c23a845b02ba 0x3a416482c507d2 0xb613980e3005a 0x141c43183730331)) (q (w 0xa5650d8e0882bb 0x9840b389dd1635 0x11d450b86c884c3 0xbfc0e080a7058b) (w 0x1fa4139802d025e 0xfa43a68767051a 0x1cfc04a834686e7 0x25ec0bb87450362)))) (q (q (q (w 0x7042e688a70742 0x9cc2e5860105fe 0x2bc0d84095851a 0xe47398e4b1c9a) (w 0x229c17f81c1012a 0x4bc139828d0b9a 0x2561f4802d06e6 0x1ecc207c15d146d)) (q (w 0x103c185441f9c86 0x392c11683128617 0xbfc0e0830b0066 0x292c1468273083e) (w 0x2561f4802d012a 0xa52185c1b11861 0xc4e3ac873f100e 0x1d143a482330629))) (q (q (w 0xc2c189846d12f6 0x229c484860106e6 0x4ac2e685cf0b96 0xe8417f81c102ee) (w 0x9cc1f4802d051a 0x215477b4095812a 0x344404843f00b6 0x34641b83c1070a)) (q (w 0x7040578a87058a 0x1d9c3a687b305fe 0xfec0bb82948467 0xb16139873b0eaa) (w 0x172c3008151062d 0x11b40b3873e8627 0x172c31f80d108c2 0xa4c14a40d18256)))))))) (q (q (q (q (q (q (q (w 0x346095831301a2 0x98a143c28702cd 0x224c14342958e2a 0x2bc14a873f0627) (w 0xbfc0e082c501a2 0xb414680950466 0x49c139819707d2 0xa4c45881c0812b)) (q (w 0xcc72582ff045a 0xb41f480951c86 0xde4130402d84e6 0x229c312863f0746) (w 0x2562e685cf0b96 0x2a9a068ceb104f1 0x141c0684197883a 0x16c32240d1870a))) (q (q (w 0x14c6cc8d19040e 0x4ac0718a908467 0xa846aa838684c3 0x58c6a98df508ea) (w 0x1d3c07180e90d72 0x704757809484f3 0x1ddc3bf82ff025e 0xb43b68279051a)) (q (w 0xf1c016877104e6 0x346204ac02d0ee2 0x9cc04a82798006 0x83c1a34095805a) (w 0x1dac101846d024a 0x254139802d051a 0x9cc13c802d1b76 0xb60168037005a)))) (q (q (q (w 0x280409981d9162d 0x16dc0b0801e812b 0x586046802c8267 0x7664a889d51081) (w 0x1d4c59983430271 0x28434b420f8b1e 0x7042c7876710ca 0x2864b986bd041e)) (q (w 0xf22107c15707a1 0x1cfa050c08d0142 0x3a4a121c9730486 0xf246d183b70142) (w 0x2bc2b581c08143 0x2845b1801284e7 0x4c1b282628543 0x982162c3e51d26))) (q (q (w 0xe141438261904a 0x121466a8013072e 0xa840e080a1058a 0x25cc35e808d04e6) (w 0xf6c1c984008143 0x229c31f8c27056a 0x42c58185cd0b96 0x42e3ad84850382)) (q (w 0xf042308b6d0065 0x309c15a8287008a 0x17342e588a70c7e 0x1163b38485015e) (w 0x5e7268591002d 0x982050c0a10791 0x9861c28287083a 0x1702139cebd0f65))))) (q (q (q (q (w 0xa86345812b058e 0xb161d78bad1755 0x1fda1b2c32f1cf5 0x8ec2d042338466) (w 0x37d41b9c3050477 0x984157838788ea 0x704071808d0466 0x8cc1c38c328467)) (q (w 0x49c17f81c1015e 0x3a42c7801701c6 0x2f41b983988467 0x1ad2157c0e30d7e) (w 0x3a41578233070e 0x8ce2c7897301c6 0x11d4182823b106d 0x42423082108477))) (q (q (w 0x1fdc02983850476 0x94a108c1c1024e 0xeec3d583db099e 0x9841858167147a) (w 0x7040468211083a 0x6c43d742118142 0x8443f287f300aa 0x172c40988a70c7e)) (q (w 0x7040578a870b9a 0x84604680a105fe 0x3ab2129ce2114cd 0x94c5fb8a3702a6) (w 0x5f41038d9900f6 0x33468c805b0e06 0x14c1c2823b0212 0xbfc0e083b90f4a)))) (q (q (q (w 0x8443c587cd0fa2 0x23405080df024e 0x7041898b8a80f7 0x1ec39f82ff0e9a) (w 0x25cc2c7808d0466 0xd943f2407b802e 0x229c18541539de6 0x3bcc2e687e90f56)) (q (w 0x98418342119606 0x54c0e08211070a 0x102c16480e3011a 0x1f220a9c58f0596) (w 0xb2c20581531de6 0x102a0a9c58f0592 0x163c17f42118b1e 0x369c1858d9e8467))) (q (q (w 0x4ac2e688a70542 0x9846d382a08477 0x10fc11981c10476 0x3024150423b811a) (w 0x25cc0a982110476 0x28403d843f002e 0x366203dc9731712 0x354c00b41538472)) (q (w 0x702108c07b043a 0x358a0bbc2ff02ee 0x88410f8e3f07e2 0x87e2838a991aa6) (w 0x1ec00b82110b1e 0x3fc1ae8c6e80f7 0xda452f80cd0de6 0xec1c483850212)))))) (q (q (q (q (q (w 0xbfc01dc753048e 0x49c04f80af0382 0x1ec4b987330142 0xec1b4808081ff) (w 0x91c1c482610382 0xee0468767024e 0x3fc01d82610581 0x1ec04687670eb2)) (q (w 0x1ec3ac8e0b0142 0x11602281308077 0x21c0578df5141e 0x70414f800d040e) (w 0xcc03c82ff048a 0x25cc399803b0026 0xee03d808d0eb2 0x1d6412383011c15))) (q (q (w 0xd7c03d80a10076 0x91c180408180f6 0xcbc536865881ff 0x98424981c1096a) (w 0x1d9c3ac80ff0602 0x1d7c21f818f011a 0x133c3ac80811c16 0xec04687670ec6)) (q (w 0x1ec3af89730e66 0x191c15a403b8142 0x2bc22c8ef508c2 0x9140e08207010e) (w 0x4c019807905fe 0x25cc03d87330076 0x2f441ba403b811a 0x2841af808d048e)))) (q (q (q (w 0xea03cc07b0076 0x1d7c03c827d17a2 0x1ec4b987330142 0x1d6408580448077) (w 0x704057808d053e 0x1ccc01d801305fe 0x1d6471e897300f6 0x70201dc07b0076)) (q (w 0x2bc03483f51dc2 0x1164b987330076 0x22aa03cc34304c5 0xbf434b8cbd1c42) (w 0xbfc0e0808d0e2a 0xec3a980a100f2 0x21940fb8e6480f3 0x1d9c4b987330076))) (q (q (w 0x287203dc045011a 0x55c18f8c4b0682 0x89c1b340818076 0x1d9c34b8cbd052e) (w 0x7041aa80810382 0x2843af80df05fe 0x9f404689730e66 0x11403c875500f6)) (q (w 0x1d8c0468767099e 0x2844b9875f0e66 0x1c5417e8076808b 0x3cc050897305fe) (w 0x25cc0bb81270076 0x1ee17f829480f3 0x3cc022858f0142 0x112040c1270076))))) (q (q (q (q (w 0x379401d40df8466 0x240c05e80a681ff 0x121405080e90d76 0x2f607f81270076) (w 0x49c01d80f3041d 0x66c139897e81d3 0x3ce3d787ab0f66 0x3cc23680a71d85)) (q (w 0x3a409585cd1026 0x28406f81c1017a 0x1142c78079011a 0x20475980810076) (w 0xf940dc404592e6 0x234022803b08da 0x11b40d0848a80f3 0x83c050c2ff0103))) (q (q (w 0x1e404680450076 0xcec19b886680f3 0xec01c804500f2 0x2e43ab403b92e6) (w 0x27a45e38a190826 0x4f2022c3a1087e 0x25d203cc0fd02fa 0x21344b780590826)) (q (w 0x7e4180807902de 0x14c4b98385008a 0x2f1c1598be8808b 0xd84021887100ba) (w 0x3445ea404390e2 0xca03cc03b1c8a 0x1e603c804506a6 0xada053c03b17a9)))) (q (q (q (w 0x8741948a1d0162 0x25da058c24b06ea 0x4b405840bd80f2 0x37e12380bd0163) (w 0x38fc6b1870719e9 0x2c60968e550162 0x34080838b05ed 0x37c05880bc81d3)) (q (w 0x17ec1cd40b18026 0x2f4410f40df8c72 0x2c605880bd01e7 0xca05ec03b1c89) (w 0x2c405e89a1069e 0x1e412140b180f2 0xcec28040798162 0x2c0088137066e))) (q (q (w 0x140400b40b1802a 0x5419b8753026e 0x1e419d800b0022 0x3fe4ff8300802f) (w 0x18f402a805906d5 0x14c05383bf0112 0x3fe1c280fe80ab 0x25dc00980551d25)) (q (w 0x2246a1863c80ab 0x25dc0538d7b077e 0x2644478d18814f 0x34bc1d082ff0382) (w 0xec36e814b12e6 0x29c04683c90f9a 0x39f402ac055002e 0x2a6202ac0551c9a))))))) (q (q (q (q (q (q (w 0x163c07940a797a2 0x3ce02a803b0da2 0x33d2080cb571a29 0x29c12380f5094a) (w 0x5c02a80f58a0e 0x42e5aa80a68213 0x11842a3858f005d 0x358c71f8ae719ea)) (q (w 0x4b41258e55014e 0x4241e480170296 0x2f4017c0f300aa 0xbfc05281c0814f) (w 0x390c09186670122 0x154125801301b6 0x29c0a3814b005e 0x3d4726402f802e))) (q (q (w 0x29c0858e4c814f 0x5e00b8055005e 0x1ea017c2ff1695 0x2d5c62f803b0dae) (w 0x25cc01c803b0dce 0x53c022405583e6 0x15602a8016808b 0x71a03dc42303f9)) (q (w 0x163c10140a78782 0x1b44096812518c2 0x2c8c0cc40bd8076 0x141c05e814f01e7) (w 0x15400b89730072 0x1560468017012e 0x15602a803b0201 0x10fa05ec1d1087d)))) (q (q (q (w 0x67421f405b80b6 0x4260ca843e81eb 0x18a02bc057087d 0x7e402f406383f2) (w 0x42e106843e80bf 0x10fa093c21b087d 0x7e40ed412b843a 0x52e0fc8222828f)) (q (w 0x10fa0abc213087d 0x14421f4177839e 0x17602e843e80a3 0x248a0cac205087d) (w 0x2eac21f419983f2 0x6765d9843e8337 0x10fa0dccbf1087d 0x2fcc21f41c785f2))) (q (q (w 0x746626843e839f 0x10fa0edcc95087d 0x334421f41f798b6 0x836560843e840b) (w 0x10fa107cc85087d 0x237421f42118bb2 0x86e699843e8427 0x10fa10ecd91087d)) (q (w 0x7e438b421f9b0e 0x88e730843e8443 0x2a62119c1f91d49 0xd4421f423983f2) (w 0x90e0fc89388477 0x2ce2122c1f9079d 0x381c21f424b83f2 0x98e0fc8d2884a7))))) (q (q (q (q (w 0x10fa007c00f087d 0x95c21f42739746 0x9f6438843e84af 0x10fa09ac135087d) (w 0x2dbc21f42818502 0x82e105843e852f 0x10fa14fca3f087d 0x13ac21f42a190ea)) (q (w 0x136026843e855f 0x10fa159c3eb087d 0xaa421f42b7879a 0xa96152843e8553) (w 0x10fa05fc0bf087d 0xa0c21f42c185c6 0xa460fc82908507 0x10fa164c361087d))) (q (q (w 0x60c21f42cb877a 0xa6014843e8307 0x12a08fc11f087d 0x1e3421f404b83f2) (w 0x96012843e85c7 0x10fa17bc3f3087d 0xfbc21f40c98192 0xbf6181843e85f3)) (q (w 0x10fa06bc0d7087d 0x7e405a41d383a6 0x75e0fc81d6816b 0x10fa004c009087d) (w 0x7e40d243018612 0x7e6162843e834b 0x2f12021c043087d 0x1b3c39c807901a2)))) (q (q (q (w 0x10d400b89730076 0x5c4b987470e7e 0x25cc00b87330b22 0x5c0f98054802f) (w 0x1e6018849080ab 0xec3678045002d 0x1d245ad805512e6 0x3ca022c05512e6)) (q (w 0x1b3c0a780450a0e 0x25cc02a80170076 0x2344b980551c96 0x53c03c83c8808b) (w 0x11400b803b0d9e 0xa1a00bc05512e6 0x84708867f10ee 0x1b4c36e826f05fe))) (q (q (w 0x2d5c37184cf002e 0x5c01686eb0dce 0x5c01686dd187a 0x5c0168b568077) (w 0x58c1028d52808b 0x1e636b80d080ab 0x1b7417f82f90041 0x1144bd860910ee)) (q (w 0xb437586d304de 0x265c01040f3802e 0x3cc11c82ff0926 0x9bc4bd86010ca2) (w 0x11403c86d90da6 0xb437586e30076 0x91c07f403b802e 0x1e600b8c3a808b)))))) (q (q (q (q (q (w 0x342022c0450075 0x11462a40f38162 0x17468c40458b1e 0x820a7c03b01ff) (w 0x182443b82ff050e 0x114149826f062e 0x3024489416380f2 0x1e4149826f02c6)) (q (w 0xb944704163829e 0x369c1c28bff0d92 0x212403c8163029e 0x1e64bb803b04de) (w 0x31d20aec15d0339 0x19343904163802e 0x218c55383c3099a 0x1f243d283550766))) (q (q (w 0x180432881970f8a 0x53c0b1829312f6 0xbfc010850709d2 0x53e137804500f2) (w 0x53c3e8815d1965 0x8201dc0790076 0x3cc3b682ff0bd6 0x9bc00b8777031e)) (q (w 0xec11c8493008a 0x3cc03c414f80f2 0x58e02282fe82bb 0x65c3e489970f49) (w 0x19440ae81630042 0x9bc4bd82930c02 0xec11c84930a0e 0x265a0aec14f00f2)))) (q (q (q (w 0xbfc0108b0d0cb2 0x1d9c3f480f30f66 0x114137814f02ba 0x1e401d82390926) (w 0xf8445680728077 0xd640c0889b0c02 0x1541a340458526 0xbfc14a86d919f2)) (q (w 0xb436b803b16ae 0x7ec1a34055802e 0x1b6467c82390406 0x2d5c23682ff052a) (w 0xb402a86d70076 0xeac0d04055802e 0x1ce7978149073e 0x101203cceaf042d))) (q (q (w 0x105c04f8ecb044e 0x3ce246814103a2 0x1a641b38421044d 0x1bdc079814d011e) (w 0xc0108eaf0bbe 0x133c23682ff017e 0x5c3bb877b1c52 0x15401d826f05ee)) (q (w 0x2fe07f80548007 0x3a72079c81b0075 0x168c34685470a06 0xdf417082e51476) (w 0x1084565414188da 0x11b40a086ad02f2 0x841908c150526 0x53460a858f05fe))))) (q (q (q (q (w 0xb3400180bf01e6 0xe01d805504de 0x8441383ad0d31 0x38a40c784cf05fe) (w 0x5c3b587770ef6 0x3ce44680bf84de 0x1aa4089807b152d 0x207444b881b029a)) (q (w 0xb34300802111e6 0x1f4c469831705fe 0x2fc14980f30ebe 0xec02a826f0006) (w 0x1ce03983468007 0xec00b80030162 0x3fc696400380aa 0x1804163881d0cc2))) (q (q (w 0x1ac41728687152e 0x840a6808f0d92 0x335417f881b059a 0x1d9c01d826f0fe6) (w 0x5c01686eb0efe 0x1e8403980030fd2 0xb401d80030dd6 0x7bc2454003802e)) (q (w 0xe04680028077 0x15654380e302a5 0x18342838c110559 0x106403a40738162) (w 0xa3407f86d080eb 0x25dc001858f002e 0x5c1468b5680f7 0x15ac001408f8006)))) (q (q (q (w 0x21f405280ea817f 0x9640678e65197a 0x1d9c3a7815108da 0x2fc010807b002e) (w 0x1ee2c7808f04de 0x141c2b581970041 0x1d9c3a7815104de 0x5c001826f0eb2)) (q (w 0x312a047c58f00f6 0xc0968301024a 0x1ee2c7808f00f6 0xa1c1c288390041) (w 0x1d9c3ac83b50eaa 0x712047c60910ee 0xd8c0108cbd014a 0x11b41a180cf1cca))) (q (q (w 0x1d8c18b8605011e 0x9bc3b3874f02a2 0x5c001828d16ae 0x2b9c634408f8b1e) (w 0xa4205fc12d0462 0x2c4047807b002e 0x1ec1e4800280f7 0x168c57781d680f7)) (q (w 0x23e28684730702 0xe03d855f0005 0x19ca03dc0fd0425 0xc2c340eb8812) (w 0x3f6137803881e7 0x3bc5ff82d1177d 0xc73e40ef88ea 0xda07fc0031c9a))))))))) (q (q (q (q (q (q (q (q (w 0x3fa01bc0170006 0x391207ec00301fa 0x3fe00b802d0006 0x7e40e184530551) (w 0x774161815f0336 0x9bc00b805d0086 0x10e07e812d0006 0xdbc2308b3d0569)) (q (w 0x8f410480ef0086 0xc00b81510066 0xbfc01083c9006e 0x9bc07e80f301fe) (w 0x9bc0ee82c88087 0x3f41e4812d0006 0x9bc077803281fb 0x3be07980ff0006))) (q (q (w 0xd5417283b10089 0x39cc0338e3b0246 0x840018e4d01b6 0x10c0778e4304de) (w 0xbfc1e480370006 0xe407980ff01fa 0xe92021c26f0006 0x214c17485f908c2)) (q (w 0xbfc0c7802100ce 0x10c01b826f1ce6 0xcc11685871c9a 0xc2c383c90006) (w 0xc01c80031c86 0x6e2001c08d04de 0x174029821b00f6 0x5c0b04037839e)))) (q (q (q (w 0xe409a86ce8073 0x1af201cc0f70006 0xc4f340438006 0x1140678694808b) (w 0xbfc04781c106fe 0x1b3c3a284cf0086 0xc39a87490e9a 0x3dc01c8017005a)) (q (w 0x1760018e4a808b 0x392a022c0f7008a 0x114001873901a2 0x10c0d2404581ee) (w 0x17407b80450072 0xe42b680448073 0x17c68c4039811a 0xe460a404580a6))) (q (q (w 0xc759405d8b1e 0x1740c2405f8072 0xb4080405d80be 0xe4672405f802e) (w 0x3912033c017005a 0x19c1d58b570142 0x1ee00b802d00ba 0x174722834700cd)) (q (w 0x17c00b802d00f6 0xc398402d811a 0xcac0a1405f8072 0x6547378127001e) (w 0x219c4c081d31aa6 0x17401681db0a0e 0x19e2c3805f048e 0x19c123823900b9))))) (q (q (q (q (w 0x15b402f40678b0e 0xd1c2c3406780ce 0x23e166802c80f7 0x5c047856d00f5) (w 0x234033805d0086 0x10e02f8185002f 0xbfc1d680811c95 0x10c00b802d00ba)) (q (w 0x23400b81850006 0x1e2c01c8cca8007 0xe00180970006 0x114c05b4017857e) (w 0x2bf447c8087005b 0xbfc00e40398006 0xed440340438006 0x85402d816e80bb))) (q (q (w 0x60c1c281f904d6 0x1efa02fc003017a 0xbfc37381b7155a 0x17a033c30d0e92) (w 0xe1410a8247030a 0xb41ee405f8006 0x166c4da402d8006 0xc0168bc90116)) (q (w 0x1ee02f8976805b 0x11d46fa8aed0b49 0x3e417d80830252 0x1ec00940878006) (w 0x71c1f68a0e811b 0x23e0018b9b05be 0xa04bc1930005 0x72c00140a185ea)))) (q (q (q (w 0x33e0ea8002816f 0xa05ec0bd0005 0x41c00140db8356 0x3ce082800281df) (w 0xa07cc0f90005 0xb5400140fd8206 0x40616b800281ff 0xa081c2db0005)) (q (w 0xbec001410585b2 0x48e16f8002820f 0xa036c06d0005 0xbcc001412582ee) (w 0x4d611f80028253 0xa0a0c2cf0005 0xb4c00141498392 0x53e49a8002829b))) (q (q (w 0x164a0a8caf10005 0x9ac0014153802e 0x586596800282bb 0xa0b1cb2f0005) (w 0xaf4001417784da 0x46608c800282f3 0xa0c0c1c70005 0x2d0c001418395fa)) (q (w 0x6560fb80028327 0xa0cdc30f0005 0x844001419d864a 0x24e0498002834b) (w 0xa0d5ccdd0005 0x2e7c00141c199ee 0x71617680028387 0xa0e3ca9b0005)))))) (q (q (q (q (q (w 0x31ec00141c99aa2 0x73e18d80028397 0xa0e8cd930005 0x87c00141d3843a) (w 0x75e119800283ab 0xa0edc23b0005 0x91400141dd8486 0x7ce734800283df)) (q (w 0xa0fbc3d50005 0x9cc00141f986da 0x8165c8800283f7 0xa0aac1550005) (w 0x95c001421192ce 0x86e75a8002842f 0xa08dc11b0005 0xa0400141118222))) (q (q (w 0x87e1ec8002843b 0xa113c2970005 0x9a4001420b8416 0x8e615780028467) (w 0xa11dc7fb0005 0x1bc001423d9732 0x136026800280df 0xa11fc2b30005)) (q (w 0xf740014243856e 0x95e3ae8002848b 0xa10ac2150005 0x8dc00142598a16) (w 0x9a61538002846f 0xa00bc0170239 0xa8c001411d850a 0x9b61ab800284d7)))) (q (q (q (w 0xa137c2ab0005 0x2334001406580ca 0xa06165800284e7 0xa142ccd70005) (w 0x7400140298052 0xf601e8002803b 0xa08fc11f0005 0x59400142879736)) (q (w 0x3b6076800282cb 0xa146c9d90005 0xb8c001404b8096 0x960128002852b) (w 0xa064c0c90005 0x101c00140fb81f6 0xa8e17e8002852f 0xa06bc0d70005))) (q (q (w 0x234400142a79d2e 0x20e04180028557 0xa72001c09b0005 0x26e083808308ea) (w 0x3e04982c3001d 0x16c44587190561 0xf4019813701fe 0x24e092808d00f6)) (q (w 0xa5406d82070239 0xcfc74882a5020f 0x196092806d00ca 0x2562036c09312ed) (w 0xcc06d82c100b6 0x1b4046807b007a 0x23417f409380a6 0x7d60fa88b0826f))))) (q (q (q (q (w 0x40c17082dd078d 0x7d405780e3023e 0xcc1168b8b187a 0x38c081411f8042) (w 0x2bc16e835b05c2 0x1b743e88771100e 0xcc116811f0e7e 0x4dc00e82410042)) (q (w 0x24c036808d00f6 0xa92036c07b01a6 0x1c54042407b824e 0xca046c05b0e32) (w 0x2f40094093817a 0x76c03d8200823f 0x3fc0a0811f01b6 0x1b405e81250126))) (q (q (w 0x1b4123820a80f7 0x1be03789808127 0xc5439a8a870da5 0x1ba09bc60b0ba6) (w 0x404091823f024e 0x71c0d781f283b7 0x83408482811c9e 0x4d414180cb0216)) (q (w 0x9404981db012e 0x4c049c07b00da 0x116c2cd8522835f 0x94c08481730082) (w 0x42c10681950346 0x25c09a82830196 0x1ec04981af0066 0x35a03dc06d004a)))) (q (q (q (w 0x5540fb8243048e 0x1bc0804093817a 0x24c0ea801b038a 0x1be06980bd0446) (w 0x1dea036c07b00da 0x16c007406780ce 0x464143812302da 0x16e0648224801f)) (q (w 0x15c001407b80da 0x57a049c2f70502 0x47406d82a91bea 0x9f410980650056) (w 0x24c2508053001e 0x196036807b01fa 0x9b41048217141d 0x19406bc0fd0066))) (q (q (w 0x1b403d80fd0126 0x1ee07f803280cb 0x2faa07fc01706cd 0xdc037821d1202) (w 0xde032806d009a 0x55402b8051054d 0x166c22c404d8006 0xa1c12383ed044e)) (q (w 0x2f4049815503f6 0x15e036805181fa 0x158c02b827f006d 0x91c1514037806e) (w 0xa541e98a0e80af 0x1840014065817a 0x8940c08065011e 0xccc22d405780ae))))))) (q (q (q (q (q (q (w 0x47c122406588da 0x116202bc057000e 0x41a036c46903e2 0x3c25082ff011a) (w 0xdc036805300be 0xdc0f48154801f 0x236092810680df 0x128404681e90245)) (q (w 0x23601b805700de 0x11b40bb81410065 0x2340028037141e 0x23e02b800f00de) (w 0x283c04782090245 0x3c037808d000a 0x25c0e8405780ae 0xdc1b18224811b))) (q (q (w 0x4c123850108a6 0x122a047c11f00ae 0x11b4049c81b05e2 0x2bc45040978086) (w 0xbfc38a8096820f 0x23c02b803701f2 0x230c193876c812f 0x8d403b8ecb1c12)) (q (w 0x426010848b082e 0x12608080491475 0x19bc3718cd90dd5 0x12417081370212) (w 0x19c010803f0a06 0x10c17f846d012a 0x25c04780e3006e 0xdda01fc057017a)))) (q (q (q (w 0x61c30081a51daa 0x1a40988ed70b96 0x114c04940499d96 0x4ac6ee80f90a02) (w 0x1cd2033c0bd03aa 0x12676580491c12 0x1bac6c483670d1d 0x18e403b80490d9e)) (q (w 0x99c1708137067a 0x5bc6b181010052 0x49c03381d3037e 0x3cc0ea8ddd0256) (w 0x25c02b80e301de 0xbfc0108025017a 0x960478037007e 0x168c10c89c919fd))) (q (q (w 0x3bc07c8a431476 0x25c012803308da 0x9601b8057011e 0x554280802d044d) (w 0xb61238013017a 0x140460984530075 0x9401b8013017a 0x94120802d048e)) (q (w 0x35a016c05b004b 0x3f4016806f001e 0x1e43bf400f804a 0x960288024805b) (w 0x3e012827f001d 0x7dc153824712f1 0xdc004800302aa 0x6e2012c0bd001e))))) (q (q (q (q (w 0x2407980ef00c2 0x9402f800f006e 0x40a004c00f01a6 0x134069402585c2) (w 0x2407e8009001e 0x3e0aa80328013 0xf2201bc0ab0379 0x3c201dc009023e)) (q (w 0x914143800306f6 0xe009800f0076 0x3e13582870195 0xe00480030791) (w 0x992007c00f0245 0xfe1bc845713e6 0x12605e807b0005 0x3cc077816f0429))) (q (q (w 0x241508003070a 0xbbc37b404d8092 0x15ac14b82e10042 0x1bc430d816d0202) (w 0x3cc02480090c8a 0xcf2028c00301de 0x5642ce825b07f2 0x5a422b848f09e2)) (q (w 0x132c2b5897708da 0x8e4115820f036a 0x3cc07c829704d6 0x9c014800303aa) (w 0x2402480f502ae 0x9e009804d00a2 0x2604283811b1ac5 0xc0ea801b0053)))) (q (q (q (w 0x240248027053e 0x15b400483c90026 0x157c00440038012 0x41c58140038006) (w 0x32413580fa8037 0xf2400480030076 0xe004856d0012 0x7ac0a384f50395)) (q (w 0x340948003069a 0x9cc00e81e70ac2 0x254401a40098306 0x6ec1708003044a) (w 0x3664576834c804f 0x4140f383ed0396 0x1b4a013c009004e 0xee0108eaf0152))) (q (q (w 0x36ea013c0270025 0x91c013800917f2 0x244c1dc8d9e8093 0x7e2026c0030526) (w 0x1346d388e105c2 0x9c001824717f2 0x2ccc39f40498092 0x1240188b8b00a3)) (q (w 0x126123802717f2 0x9c02480890489 0x158401040278026 0x6ec2f18049815e) (w 0x63c3698057804e 0xc00487350eee 0x126024873480b7 0x9ec29885610075)))))) (q (q (q (q (q (w 0x12409885cd0b62 0x1cd40c7805b17f2 0x91c00186d30eee 0x2600980270012) (w 0x17a445e856100f9 0x1aa201dc0030cc2 0x116c76780cd00fe 0x12600983c5070a)) (q (w 0xbac07280e7006d 0x22f44a888570516 0x26c2f48b950d82 0x1c143e9804903fa) (w 0x2dc19f81a70076 0x2400980270376 0x9447040378006 0x2ec60440258006))) (q (q (w 0xb8455d83b5010a 0x1aa44a380af10d2 0x946cf818f1d9e 0x9c123803717f2) (w 0xc00480131466 0xc1bd8268806f 0x8405683fe8077 0x1c4175856102e2)) (q (w 0x26bc35a825101ce 0x26c5ca895110ae 0x2dc39381a70076 0x2400980270376) (w 0xdc3a086ef0006 0x1cec1da80508077 0xdc018803b17f2 0x1b6201bc013048e)))) (q (q (q (w 0x846cc845f11de 0x214347856100fe 0x189c3008abb1506 0x31842f4881d05c2) (w 0x6ec05b8661127a 0x240098a33004e 0xdc36786e3031e 0x1b3c0c780250006)) (q (w 0xc00480370dc6 0x1d2402b86e68013 0x91400480031dca 0x51a004c0090112) (w 0xea40f38d53001a 0x960c1827306e2 0xd34112832d0069 0xc4c085070376))) (q (q (w 0xcfa013c013048e 0x9644c085071942 0xc01280270026 0x8da004c009048e) (w 0x9628d86a9099a 0x155c2818b670b15 0x1bbc0f2874d0356 0x742013c2890e82)) (q (w 0xde0508cf504be 0x4cc767866f0049 0x5940d587770a06 0x963f287d30006) (w 0xc0a782210645 0x2fe4026403b8142 0x180440e81fd0376 0xec3bb8293062e))))) (q (q (q (q (w 0x1f9400180250fd2 0x4a024c6e3006e 0xd40014051806e 0x15e1c289a2806b) (w 0x16e70d806500b9 0x15c02d817b001d 0xc5c14985610fe6 0x840518085006a)) (q (w 0xec40e80af0c02 0x63c51981ff11fe 0x73a007c0130006 0x1bac12f8cd90a06) (w 0xd6373816504e6 0x1a3c0d5806b046d 0x1b4c4898a830242 0x20743008665006a))) (q (q (w 0x1b9c001818f03fe 0x4c0248051001e 0x62a007c2470012 0x1ad403880e705d6) (w 0x20c42b8951135e 0x1d045fc83850376 0x58c2368c2c806b 0x2e2c6ad873e8093)) (q (w 0x1243a68cd90a06 0x1263a480a10e76 0xd447080271225 0x934099866f0092) (w 0x1cd4013c7490e82 0x163400980030076 0x1d1436780370062 0x241238013001e)))) (q (q (q (w 0x2fe46a180b48013 0x91c00180ef01e6 0x219c22981c8801f 0x7fc0c78320806b) (w 0x4bc2e785e7006a 0x3c07182470006 0x219c0a68310806b 0x1fa201bc9810a0e)) (q (w 0x9a402681e7004a 0x3cc00187e50eee 0x2401b8035001e 0x173c2f3884b048e) (w 0x240718003025e 0x966a1861a801f 0x1b9c62f80ef01e6 0x3c0048247006e))) (q (q (w 0xd61238036801f 0x2d3400e8039071d 0x38c09785cf0bce 0x79c13440398006) (w 0xc42748247004e 0xe439a80030e8a 0x3c367803501e6 0xa004c0130012)) (q (w 0x338c14b800f8522 0x9e0048013025a 0x1b9c2458235186d 0x1dc43f40358db2) (w 0x1b7423680350d1e 0x30c2b586db187a 0x180440e81fd0376 0x9c09086eb062e)))))))) (q (q (q (q (q (q (w 0xc00482970da6 0x112013c0090abe 0xc01380359a86 0x180408b40278026) (w 0x15ac0108b030b96 0x33c27e40398a0e 0x275c066403b8716 0x2414b8039017e)) (q (w 0xe60098507004e 0x356a022c56b0011 0xed40d487d10a06 0xc544d782e103c6) (w 0x386c0db82930516 0x172c4848601155a 0x2bc581815b0b9e 0xa5c25780450042))) (q (q (w 0xc01c80270012 0x14b441a857a8093 0x2c0c2e688130e52 0x258c06c848a809b) (w 0xf1c3b88861009a 0x1243bf80450042 0xe40138009052e 0x22013c0090abe)) (q (w 0xd400140398abe 0x9e01380358026 0x59c230823103bd 0x1cfc0188b32808b) (w 0x1d340ce8021008a 0x3acc2b5801f0c8e 0x1d0437786cf0006 0x2400982970e6a)))) (q (q (q (w 0x2601a80270072 0x22013c0870385 0x15bc00440318ada 0xec2cd8102806b) (w 0xe6067815101de 0x2201dc2711665 0x2ae428d40498ac6 0xd54314866f0746)) (q (w 0x1f243e287b50266 0xc12383b5100a 0x8bc4e08114809b 0x191c3378681090e) (w 0x1ecc3d18133083a 0x1343d587a70f4a 0x1364b98c190006 0x28bc58d839115c5))) (q (q (w 0x7c31486390c8e 0x1fcc3df8af30fca 0x1343ec870d0f5e 0x244b980031832) (w 0x13602480350062 0x122a01fc03f145d 0x1c4c34c80518492 0x1dbc01f86290ba6)) (q (w 0x244b987770eda 0x14434f405788da 0x1ecc3d184cf06fe 0xc402b83b90f56) (w 0x1342368049006a 0xfc09986288093 0x1ebc3bd87bf0fca 0x25cc23680490fb2))))) (q (q (q (q (w 0xd401880030012 0xd60098c67009a 0x1dbc517887b03f9 0x26042b783790376) (w 0x25cc3b6800310ce 0x25cc3bb82470026 0xfe01880350012 0xb8411881c50209)) (q (w 0x260401b81bb12a2 0x6c2024c2590006 0x122026c1311152 0xc401a8009048e) (w 0x1dc2018c013007e 0xc201ac97319f6 0x912004c00901ee 0x8c031403182d6))) (q (q (w 0x50a011c13f027a 0xfe001806317ce 0x1261468c450209 0xc412b8ba702bd) (w 0x24011803f00c6 0x5fc0a340238006 0xfe0ee824503ce 0x18c01880c10285)) (q (w 0x14600482330006 0x98a02bc08b0091 0xc412282330292 0x16e4bb80090006) (w 0xe146e989910095 0x4c5fc817d016e 0x24001805b0097 0x16e2af824712ee)))) (q (q (q (w 0xae114802b0789 0x3f44bb800900b6 0x16e4bb80f70012 0x2400180570789) (w 0x25dc61d80530062 0x3f400489770056 0x15b401a402b8012 0x12201ac02b00b6)) (q (w 0x240018039054e 0xd601a802b0026 0xd4062822912ed 0x2407e802b0012) (w 0xd603181428057 0x4a006c00d0045 0x8e00480310466 0xc600482330061))) (q (q (w 0x1ca006c00d0045 0xaa011c02b0c92 0xc01f8023001e 0x360068007000a) (w 0x340158563001d 0x344015400d8026 0x2407e8013001a 0x744b98050801b)) (q (w 0x79a007c013001a 0x9cc0cd83230442 0xc00389730252 0x73a011c00d001e) (w 0x25cc283827307ae 0x25cc001803f0046 0x3c0038005001a 0x12a007c00901fa)))))) (q (q (q (q (q (w 0xc0188297048e 0x3c198800d12e6 0x22007c0130012 0x3400e800f01fa) (w 0x3e2b78050801b 0xc439e806317f9 0x3c074800d0006 0x39bc01a40238012)) (q (w 0x3a401182a70246 0x3e0048003001e 0x3c0188d210019 0x3e009800f01ee) (w 0x4e420a83cb00c9 0xfc656833108d6 0x1c1228003000a 0x3400480c70ac2))) (q (q (w 0x5a439e4005801e 0x3c00380050047 0x15bc0114005801a 0x340078005000e) (w 0x904002c00901fa 0x260028184800f 0x1dda006c00505fd 0x1dc43b6869907ce)) (q (w 0x141e4400f8da6 0x1bac00b8b7c8047 0x1a3c36e86cf1b12 0x1dc011800f11ee) (w 0x3b2c002800d0042 0x3bac3bb400f800e 0x3a015c6d30e6a 0xac34c40318076)))) (q (q (q (w 0xd647b831c8057 0x1b9c37188150dd5 0x3b2c015803511ee 0x124423f848a8057) (w 0x8403b802b0342 0xc00780230062 0xae0028185000e 0xb2018c2411579)) (q (w 0xb634c877701be 0x3403b82b91351 0x3b2a01ac68f0d9e 0x41168a490482) (w 0x8401580050e6a 0x292201cc00d00ee 0x411680050062 0x261c120874c8063))) (q (q (w 0x4c4018869508da 0x3c0158039000a 0x3e00680770042 0xac00780350da5) (w 0xb2007c02b01a6 0x84003877f0792 0x1cd40018005001a 0x3f40ba873c8057)) (q (w 0xae004802a805b 0x1ab408780ff0fe5 0x1412a83b50e92 0x841e480030132) (w 0xac0028007001a 0x1f4460481128063 0x233c44b86a30e7e 0x3b5417084610c02))))) (q (q (q (q (w 0xc10f8cf51312 0x341c010802b000a 0xc4003800d0046 0x51a01ac00f01fa) (w 0x2a441708193008e 0x3f400180a5152e 0x20aa01cc001045a 0x63c174827508c2)) (q (w 0xc01c86b10d52 0x3fa01cc001045a 0x1e943e887c906aa 0xe600280390d46) (w 0xee170815f0435 0x341c010812d0071 0x3b2c00680350046 0x3c0158031000e))) (q (q (w 0x22b4053836e806b 0x2e4c300854708c2 0x9c01d83191136 0x1a5439f874d0792) (w 0xac00280350e76 0x341c0108ecb0062 0x9e007800d000e 0xc13b822d0091)) (q (w 0x29465f403181fa 0x227401840358312 0x3b2c01580351daa 0x1417f8021001e) (w 0x1417f8081000e 0x1492018c007004e 0x80c09680290496 0xa600280030a0e)))) (q (q (q (w 0x35b440a80810e91 0xf243a2874d05fe 0x1c7658031000a 0xaaa015c0270056) (w 0xd141c68c030082 0x11b41ce848b0896 0x1407e806d005a 0xac013800f000e)) (q (w 0x2cc3bf40098012 0x1a6439a877b0eee 0x1b740cb86ea801f 0x13c3bb40278a0e) (w 0xae76586d30e6a 0x1bac56c88970735 0x23dc34786cf0dc6 0xc03b80210056))) (q (q (w 0x140c28ecb0046 0x9e2015c007001a 0x8a40eb402d800a 0xc600180fd00a6) (w 0x36a016c02d0011 0xcc07e80530662 0xac0078021000a 0x1c0028009030a)) (q (w 0x1dc2007c0030046 0x404880fd03d2 0x98c79281110d72 0x3c17f812d0042) (w 0x1dcc0158003005a 0x240c287350d32 0x6003877f000a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106665514041408),(1,1589294),(2,1589363),(3,2040002),(4,113262718353560),(6,1761474),(9,1917043),(11,12655011432797665943577),(13,391843407506751519),(14,1753281),(15,15975330763532491046943),(16,14362787926),(17,1892546),(18,8670902046637572571166),(19,5030634339837206573752479832801310),(20,74962293205220157346545719),(21,106665514090648),(23,8671005661868689211506),(24,8634008578282235281554),(25,1917106),(27,132506923581595),(30,15705063571),(33,1581170),(34,7140004938615430834409890992807990),(38,36573806509518714615095318),(41,1695883),(42,10552596069879587987487),(58,33853797202363193859080249),(70,12147966066),(88,1925315),(103,15771984011),(104,132506923425986),(105,1917111),(106,581886829053537712208888660022),(109,873796743262683250),(112,544971292731129894),(117,205065630154828),(118,106663366615197),(126,1302683),(127,4464625524028685606937),(134,74961887138102021258993686),(144,9150449851754554531870),(157,247725469846462486),(165,864788446778294319),(169,26844479594),(174,13557194866),(176,15772385453),(179,1585333595798208599),(181,873792345753075846),(183,124804368777350),(185,873791246241448070),(188,15168348274),(194,1499250),(200,12027750056905220087814),(201,12617859231),(203,72846488039973085749190712),(204,864792845160382511),(207,123709823836313),(214,124808731189362),(224,14765670557),(227,15772303499),(230,13892771975),(236,8117076356369062682666),(247,70729318477786623937232943),(257,74962293205220157346357362),(258,129204562944139),(260,14161436786),(264,14765670559),(271,16442933362),(276,932332544376094855),(282,1013429226861772953),(285,129205234032779),(286,14094516383),(288,2039922),(302,15839436914),(304,71032029399394866832859158),(310,1917109),(311,134156190376050),(322,16175038637),(327,69521499588894111318663190),(349,7637861873705840361526),(366,4464404832802530803734),(371,8855365004116005830790),(383,1761394),(420,9150670554528199803074),(421,1117025214175748296),(447,544992735355478041),(449,1917143),(470,123708078547097),(484,1892466),(497,3246919721736663646228),(507,4464575972337149952047),(509,9150512907648506642489),(512,450411095665508380),(518,224307083640908),(520,15089589791726120427526),(592,15705358563),(678,1675403390463148084),(729,4464621031976145002552),(730,19260629030),(746,14794739135668052885538),(777,3318087),(809,3449191),(891,864771402066083904),(915,819754099772031030),(920,123159128227894),(1027,9150593972441799458873),(1034,4464621029226359300152),(1035,544999333566095416),(1049,544999332492353592),(1099,3383607),(1103,292764214899187734),(1105,252231818252902422),(1107,3449175),(1117,9150593984536427307062),(1118,3514655),(1127,436899747295928380),(1147,35737886253078),(1149,116560246309013),(1211,16107962574),(1225,1116999922856960055),(1236,292764215704494102),(1238,2066283061724846440470),(1267,123157517049910),(1287,1053957775351300234),(1316,252231819058208790),(1347,1288077325875011610),(1363,8892393559566422908984),(1399,129207381516427),(1456,9150670557277784318166),(1490,554655172828305338993608933524),(1511,222109201236019),(1532,129207784562858),(1540,8486511180284925698087),(1547,927847083938684992),(1552,391843407305424927),(1553,463918594066341919),(1555,12617969311018801094687),(1559,1080987069697146934),(1564,1080987069696950302),(1594,123159128309824),(1644,1657391190910009447),(1667,1117015867252736089),(1676,15772278926),(1682,108202698242195238399959087),(1705,16175161520),(1718,9150548930945954291766),(1725,129206509101195),(1747,9150620988537844391975),(1779,544971292730974230),(1881,131955221250102),(1893,1116998272919207993),(1906,8855473083357954695207),(1914,29058392086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x642007cda7113d 0xf7c5e7818d0c26 0xf8c4d4889f1066 0x100c21080a506fe) (w 0x3c21080ff002e 0x1c7658003014a 0x241d081850046 0x3aa00bc001000a)) (q (w 0x205c127854d072a 0x205426780e10836 0x1ab4354818f0b66 0x8400b86a50d62) (w 0x3b2c0118003001a 0x40028185000e 0x294553800e802f 0x1a8a007c0210a0e))) (q (q (w 0x341c00786b1032e 0xbfc01485070042 0x8c0038ecb0006 0x5c0008005030a) (w 0x35b440a80d4801f 0x3c3a2874d05fe 0x61401180071d96 0x7ba000c001000a)) (q (w 0x3f40298031039a 0x240158003007a 0x2fe2000c001000a 0x57402c816f02d6) (w 0x35ec00283851a32 0x3e00280428013 0x98460440018002 0x57401240179b4e)))) (q (q (q (w 0x1b72012c053070a 0x3b946104029851e 0x432015c0030dce 0xa460b88f70526) (w 0x30e40108003015e 0x8c00680210056 0x152014cc2f000e 0x2bc00b80030b6a)) (q (w 0x5e00680210006 0x1b9c375841d1029 0x1b4c09086dd0dc6 0xac00b82ba8057) (w 0x14c0ae800d0042 0x8c0028029070a 0x1343bb4017800e 0x1fa2014c76d0efe))) (q (q (w 0x1012015c0af1bce 0xd5469288a300ea 0x194c1d8802b031e 0xc09885cd114e) (w 0x23da015c021015e 0x1464014802b07f6 0x5c0068021015e 0x228a015c023000e)) (q (w 0x2bc01588071812 0x1c00680210006 0x484013402b8046 0x34010802b0da6) (w 0x112013c007002e 0x54c32385d503c2 0x65c14d8299003e 0x13a400280030a0e))))) (q (q (q (q (w 0x1cfc3a687410dde 0x8401386cf0e6a 0x34400b8007001a 0x5e0028185002e) (w 0x379c057810d0005 0x308c3bb4027815e 0x1492015c0030e6a 0xc28382030296)) (q (w 0xbc245402d800a 0xbe011846d000a 0xb401780271d65 0x840b080230056) (w 0x5c00282ff08da 0xa4c6d3402b800e 0x960028024805f 0x5841dc802d0dcd))) (q (q (w 0x9436c846d000e 0x140c2802b002e 0x4ec0178a48802f 0x22f42088a86804b) (w 0xe4c2fc8401081a 0x59c13d801907b6 0x191c11686f7184e 0xcc01e80530c72)) (q (w 0xa420e818f1dea 0x1dcc3b8877f0eee 0x9c05780030dea 0x8c00b800d0042) (w 0x9e3988019800e 0x8240e088fb1749 0x1c9c27085270366 0x191c0b38461050a)))) (q (q (q (w 0x5e40e68349003e 0x9b406d89e70e92 0x8c25080010066 0x1d0437780170006) (w 0x1c3a6873f0e6a 0x1400c82ff0042 0x1b8a00cc02700a6 0xcc116802307ee)) (q (w 0x1b4c00b86cf0006 0x6600380190dd6 0x6600c801701a5 0x82013c19f0001) (w 0x11b40c780270036 0x8b400187350eee 0x5c00c80230066 0xc05780248037))) (q (q (w 0x8400d8033045a 0x1c0118017004e 0x762012c01908da 0xc2678cd909da) (w 0x8d4220834a804f 0x19bc01387490916 0x1d1c3a68745003e 0x1c01286ef0e82)) (q (w 0x8c000800308da 0x6600d80170032 0x3840c783c90dc5 0x1b4c36780070dd6) (w 0xc019822d0032 0x5c0698017000a 0x7bc05c8228802f 0x3f44bb801980a6)))))) (q (q (q (q (w 0x6e00080050006 0x1400180fd0031 0x166c27f40198002 0xe2c57780cf035a) (w 0x7e102823b038e 0x96000814501d9 0x6c00b800912ed 0x2e406e401b802e)) (q (w 0x7b40a5819902e6 0x2342cf826f013a 0x7c10f825d1aa6 0x4002800301fa) (w 0x2d842838017004a 0x6c0028241001a 0x225c6d3827a8037 0x233c30088bb083a))) (q (q (w 0x1f4200fc021062a 0x27c00f873f05ba 0x11840c9814305c2 0x8f410880470082) (w 0x1407e8209141e 0x1c0068c75002e 0xcc11680030046 0x5c00480038036)) (q (w 0xeb400b80030032 0x140c28001002e 0xe19d8001801e 0x2002c00b0001) (w 0xcd400040078672 0x2e00880008013 0x2006c0150001 0x34173400f866e)))) (q (q (w 0x160058001000a 0x1422f80370705 0x3c00080030f0e 0x2c40004003800e) (w 0x26b400e8992800b 0x90400183fd015e 0x8b406987390026 0x1422f80e30066)) (w 0x3c00380010dae 0x1c007845f01fa 0x400483a68003 0x1e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h123 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨(R u65 Z443 65),Z1381,(R u126 Z2374 126),Z3864⟩,⟨(R u109 Z659 109),Z1540,(R (R Z2752 u119 119) u125 125),Z3996⟩,⟨(R u82 Z912 82),(R u109 Z1886 109),(R u123 Z3099 123),Z4079⟩⟩,⟨⟨(R u1 Z103 1),Z1226,Z2233,Z3680⟩,⟨Z518,Z1423,(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z721,Z1649,(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨Z964,Z1958,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4100⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2267,Z3760⟩,⟨Z551,(R u61 Z1454 61),(R u123 Z2629 123),Z3955⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1731 98),(R u123 Z2954 123),Z4042⟩,⟨Z1037,Z2064,Z3428,Z4121⟩⟩,⟨⟨(R Z348 u72 72),(R u82 Z1325 82),Z2329,Z3813⟩,⟨(R Z617 u68 68),Z1500,Z2692,Z3974⟩,⟨(R u18 (R u1 Z833 1) 18),Z1779,(R u127 (R u123 Z3050 123) 127),Z4060⟩,⟨Z1076,(R u34 Z2134 34),Z3536,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1167,Z2198,Z3618⟩,⟨(R u65 Z450 65),Z1394,Z2474,Z3875⟩,⟨Z665,(R u126 Z1546 126),Z2782,Z4007⟩,⟨Z922,Z1894,Z3111,Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R Z1233 u72 72),Z2252,Z3688⟩,⟨Z525,Z1428,(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R Z1657 u95 95) u128 128),Z2912,Z4028⟩,⟨(R u18 Z972 18),(R (R Z2006 u104 104) u111 111),Z3318,Z4107⟩⟩,⟨⟨Z244,Z1286,Z2272,Z3765⟩,⟨Z557,(R u61 Z1466 61),(R u123 Z2640 123),Z3959⟩,⟨Z807,(R u98 Z1737 98),Z2968,Z4046⟩,⟨Z1057,(R Z2089 u45 45),Z3452,Z4135⟩⟩,⟨⟨Z352,(R u82 Z1332 82),(R u109 Z2356 109),Z3829⟩,⟨Z621,Z1512,Z2700,Z3978⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,(R u127 (R u123 Z3057 123) 127),Z4065⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3542,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1180 u95 95) u119 119),(R u123 Z2212 123),Z3633⟩,⟨Z471,Z1400,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3921⟩,⟨Z700,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u126 Z2793 126),Z4011⟩,⟨Z936,(R u40 (R u34 Z1906 34) 40),(R u63 (R u61 Z3139 61) 63),Z4092⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1247,Z2256,Z3716⟩,⟨Z534,Z1436,Z2604,Z3938⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z4032⟩,⟨(R u82 Z1000 82),(R u40 Z2013 40),Z3333,Z4111⟩⟩,⟨⟨Z340,(R u18 Z1299 18),(R u109 Z2309 109),Z3784⟩,⟨Z564,Z1479,(R Z2670 u36 36),Z3965⟩,⟨Z815,(R u98 (R Z1745 u66 66) 98),(R u126 Z2997 126),Z4051⟩,⟨Z1064,(R u109 Z2102 109),Z3465,Z4139⟩⟩,⟨⟨(R u1 Z417 1),Z1344,(R u126 (R u109 Z2361 109) 126),Z3847⟩,⟨Z650,Z1529,Z2732,Z3984⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R u123 Z3068 123),Z4070⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3572,Z4162⟩⟩⟩,⟨⟨⟨Z88,Z1213,Z2224,Z3641⟩,⟨(R Z507 u66 66),Z1407,Z2525,Z3925⟩,⟨Z713,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2859,Z4018⟩,⟨Z951,(R u98 Z1937 98),(R u126 Z3222 126),Z4096⟩⟩,⟨⟨(R u65 Z225 65),Z1265,Z2261,Z3724⟩,⟨Z543,Z1440,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨Z761,(R u98 (R u65 Z1694 65) 98),Z2946,Z4037⟩,⟨(R Z1021 u68 68),(R u40 (R u8 Z2021 8) 40),Z3341,Z4117⟩⟩,⟨⟨Z344,(R u82 Z1316 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3792⟩,⟨(R Z612 u68 68),(R (R Z1496 u95 95) u125 125),Z2679,Z3969⟩,⟨(R Z824 u72 72),Z1765,(R u126 Z3010 126),Z4056⟩,⟨Z1071,(R u34 Z2119 34),Z3491,Z4145⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1366 u31 31) u59 59),Z2368,Z3858⟩,⟨(R u109 Z654 109),(R u126 Z1535 126),(R (R Z2747 u119 119) u125 125),Z3991⟩,⟨(R u82 Z906 82),Z1852,(R (R Z3093 u59 59) u64 64),Z4074⟩,⟨Z1129,(R u98 Z2163 98),Z3578,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,(R (R Z2193 u47 47) u59 59),Z3615⟩,⟨(R u65 Z446 65),(R u123 Z1382 123),(R u126 Z2375 126),Z3866⟩,⟨(R u109 Z660 109),(R u126 Z1541 126),Z2753,Z4000⟩,⟨(R u82 Z914 82),(R u109 Z1887 109),(R u123 Z3100 123),Z4080⟩⟩,⟨⟨(R u65 Z125 65),(R Z1229 u72 72),Z2235,Z3683⟩,⟨Z519,Z1425,(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨Z722,(R (R Z1654 u95 95) u128 128),(R (R Z2908 u104 104) u119 119),Z4023⟩,⟨Z965,(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4103⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2268,Z3762⟩,⟨Z554,(R u61 Z1456 61),(R u123 Z2634 123),Z3956⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1732 98),Z2958,Z4043⟩,⟨Z1039,Z2067,Z3434,Z4122⟩⟩,⟨⟨(R Z349 u72 72),(R u82 Z1328 82),Z2342,Z3823⟩,⟨Z618,Z1501,Z2693,Z3975⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,(R u127 (R u123 Z3051 123) 127),Z4061⟩,⟨(R u18 Z1081 18),(R u34 Z2135 34),Z3538,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1176 u95 95),(R u123 Z2199 123),Z3619⟩,⟨(R u65 Z452 65),Z1395,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3881⟩,⟨Z671,Z1547,Z2783,Z4008⟩,⟨Z924,(R u109 Z1898 109),(R Z3123 u128 128),Z4086⟩⟩,⟨⟨(R u65 Z129 65),(R Z1234 u72 72),Z2253,Z3697⟩,⟨Z529,Z1430,(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1659,(R u61 Z2918 61),Z4029⟩,⟨(R u18 Z985 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3325,Z4108⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1287,Z2273,Z3771⟩,⟨Z561,(R u61 Z1467 61),(R Z2643 u119 119),Z3962⟩,⟨Z809,(R u98 Z1739 98),Z2969,Z4047⟩,⟨Z1058,(R u109 Z2091 109),Z3460,Z4136⟩⟩,⟨⟨Z406,(R u82 Z1334 82),(R u109 Z2357 109),Z3830⟩,⟨Z632,Z1514,(R u61 Z2705 61),Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,(R u127 (R u123 Z3061 123) 127),Z4066⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3543,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1181 u95 95) u119 119),(R u123 Z2216 123),Z3635⟩,⟨Z472,Z1401,Z2488,Z3922⟩,⟨Z701,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u126 Z2794 126),Z4012⟩,⟨Z948,(R u40 (R u34 Z1916 34) 40),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4093⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1248,Z2257,Z3719⟩,⟨Z539,Z1437,(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u123 Z2940 123),Z4034⟩,⟨(R u82 Z1007 82),(R u40 (R u8 Z2015 8) 40),Z3335,Z4112⟩⟩,⟨⟨Z341,(R u18 Z1303 18),(R u109 Z2311 109),Z3787⟩,⟨Z565,Z1481,(R Z2671 u36 36),Z3966⟩,⟨Z816,Z1746,(R u126 Z2998 126),Z4052⟩,⟨Z1065,(R u109 Z2103 109),Z3467,Z4141⟩⟩,⟨⟨(R u1 Z421 1),Z1355,(R u126 (R u109 Z2363 109) 126),Z3848⟩,⟨(R u109 Z651 109),(R u126 Z1530 126),Z2733,Z3986⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z3071,Z4071⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),Z3574,Z4163⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1215,Z2226,Z3642⟩,⟨(R Z509 u66 66),Z1412,Z2537,Z3926⟩,⟨Z716,Z1643,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4019⟩,⟨Z960,(R u98 Z1938 98),(R u126 Z3223 126),Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1267,Z2262,Z3745⟩,⟨Z546,Z1442,(R u123 Z2622 123),Z3949⟩,⟨(R Z772 u111 111),(R u98 (R u65 Z1695 65) 98),Z2948,Z4038⟩,⟨Z1023,(R u40 Z2025 40),Z3351,Z4118⟩⟩,⟨⟨Z345,(R u82 Z1319 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3794⟩,⟨(R Z613 u68 68),(R (R Z1497 u95 95) u125 125),Z2680,Z3970⟩,⟨(R Z825 u72 72),(R Z1769 u36 36),Z3015,Z4057⟩,⟨Z1072,(R u34 Z2122 34),Z3493,Z4146⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),(R u126 Z2369 126),Z3860⟩,⟨Z656,(R u126 Z1536 126),(R (R Z2748 u119 119) u125 125),Z3992⟩,⟨(R u82 Z907 82),(R Z1877 u45 45),(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2166,Z3579,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨(R u65 Z447 65),(R u123 Z1383 123),Z2435,Z3868⟩,⟨(R u109 Z663 109),(R u126 Z1542 126),(R Z2778 u62 62),Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1892 109),(R u123 Z3101 123),Z4081⟩⟩,⟨⟨(R u65 Z126 65),(R Z1231 u72 72),Z2242,Z3684⟩,⟨Z522,Z1426,(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨Z723,(R (R Z1655 u95 95) u128 128),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4025⟩,⟨Z967,Z1997,(R u126 (R Z3228 u125 125) 126),Z4105⟩⟩,⟨⟨(R u65 Z238 65),Z1282,Z2269,Z3763⟩,⟨Z555,(R u61 Z1457 61),(R u123 Z2635 123),Z3957⟩,⟨Z804,(R u98 Z1735 98),(R Z2963 u125 125),Z4044⟩,⟨Z1051,Z2080,Z3437,Z4133⟩⟩,⟨⟨(R Z350 u72 72),(R u82 Z1329 82),Z2344,Z3826⟩,⟨Z619,Z1503,Z2696,Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,(R u127 (R u123 Z3055 123) 127),Z4062⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3539,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1177 u95 95) u119 119),(R u123 Z2204 123),Z3620⟩,⟨Z455,Z1398,(R (R Z2484 u111 111) u128 128),Z3918⟩,⟨Z690,Z1606,(R u126 Z2787 126),Z4009⟩,⟨Z934,Z1901,(R u63 (R u61 Z3135 61) 63),Z4090⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2254,Z3703⟩,⟨Z530,Z1432,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u61 Z2919 61),Z4030⟩,⟨(R u82 Z997 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3327,Z4109⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1288,Z2274,Z3773⟩,⟨Z562,(R Z1468 u31 31),Z2647,Z3963⟩,⟨Z810,(R u98 Z1740 98),(R Z2990 u62 62),Z4048⟩,⟨Z1059,(R u109 Z2096 109),Z3463,Z4137⟩⟩,⟨⟨(R u1 Z411 1),Z1337,(R u126 (R u109 Z2358 109) 126),Z3831⟩,⟨Z647,Z1527,(R u61 Z2709 61),Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,(R u127 (R u123 Z3062 123) 127),Z4067⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3559,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,(R Z2218 u111 111),Z3637⟩,⟨(R Z483 u2 2),Z1403,Z2499,Z3923⟩,⟨Z703,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u126 Z2799 126),Z4014⟩,⟨Z949,(R u40 (R u34 Z1917 34) 40),(R u126 Z3220 126),Z4094⟩⟩,⟨⟨Z194,Z1260,Z2258,Z3721⟩,⟨Z541,Z1438,(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨Z751,(R u98 (R u65 Z1689 65) 98),(R u123 Z2941 123),Z4035⟩,⟨(R u82 Z1009 82),(R u40 Z2019 40),Z3337,Z4115⟩⟩,⟨⟨Z342,(R u18 Z1306 18),(R u109 Z2320 109),Z3789⟩,⟨(R Z588 u16 16),Z1490,(R Z2673 u36 36),Z3967⟩,⟨Z819,Z1763,(R u126 Z3003 126),Z4053⟩,⟨Z1069,(R u109 Z2109 109),Z3488,Z4143⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),(R u126 (R u109 Z2365 109) 126),Z3849⟩,⟨Z652,(R u126 Z1533 126),Z2736,Z3987⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z3091,Z4072⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3575,Z4165⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1217,Z2229,Z3649⟩,⟨(R Z510 u66 66),Z1413,Z2538,Z3927⟩,⟨Z719,Z1644,Z2898,Z4020⟩,⟨Z962,(R u98 Z1948 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4098⟩⟩,⟨⟨(R u65 Z231 65),Z1268,Z2265,Z3756⟩,⟨Z547,Z1444,Z2624,Z3950⟩,⟨(R (R Z773 u95 95) u111 111),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u123 Z2952 123),Z4039⟩,⟨Z1025,(R u40 (R u8 Z2026 8) 40),Z3403,Z4119⟩⟩,⟨⟨Z346,(R u82 Z1322 82),(R (R u109 Z2327 109) u125 125),Z3799⟩,⟨(R Z615 u68 68),(R Z1498 u125 125),Z2690,Z3972⟩,⟨(R Z827 u72 72),Z1777,(R u127 (R u123 Z3045 123) 127),Z4058⟩,⟨Z1074,(R u34 Z2125 34),Z3495,Z4147⟩⟩,⟨⟨(R u65 Z440 65),Z1369,Z2370,Z3861⟩,⟨(R u109 Z657 109),Z1538,(R (R Z2750 u119 119) u125 125),Z3994⟩,⟨(R u82 Z909 82),(R u109 Z1880 109),(R Z3095 u59 59),Z4076⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2170,Z3591,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1161,(R (R Z2196 u47 47) u59 59),Z3617⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3870⟩,⟨(R u109 Z664 109),(R u126 Z1545 126),(R u126 Z2781 126),Z4006⟩,⟨Z917,(R u109 Z1893 109),(R u123 Z3106 123),Z4082⟩⟩,⟨⟨(R u65 Z127 65),(R Z1232 u72 72),Z2250,Z3686⟩,⟨Z524,Z1427,(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z724,(R (R Z1656 u95 95) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4027⟩,⟨Z970,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3317,Z4106⟩⟩,⟨⟨(R u65 Z239 65),Z1285,Z2270,Z3764⟩,⟨Z556,(R u61 Z1465 61),Z2636,Z3958⟩,⟨Z806,(R u98 Z1736 98),Z2965,Z4045⟩,⟨Z1053,(R Z2085 u45 45),Z3439,Z4134⟩⟩,⟨⟨(R Z351 u72 72),(R u82 Z1331 82),(R (R Z2354 u45 45) u62 62),Z3828⟩,⟨Z620,Z1508,Z2697,Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R u127 (R u123 Z3056 123) 127),Z4063⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3540,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1179 u95 95) u119 119),(R u123 Z2210 123),Z3632⟩,⟨Z460,Z1399,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3919⟩,⟨(R (R Z692 u6 6) u16 16),(R (R (R Z1627 u16 16) u24 24) u31 31),(R u126 Z2788 126),Z4010⟩,⟨Z935,Z1905,(R u63 (R u61 Z3137 61) 63),Z4091⟩⟩,⟨⟨(R Z139 u68 68),Z1236,Z2255,Z3704⟩,⟨Z531,Z1433,Z2594,Z3937⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2922,Z4031⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3328,Z4110⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R u18 Z1297 18),(R u109 Z2307 109),Z3774⟩,⟨Z563,Z1478,Z2652,Z3964⟩,⟨Z813,(R u98 Z1742 98),(R u126 Z2992 126),Z4050⟩,⟨Z1063,(R u109 Z2097 109),Z3464,Z4138⟩⟩,⟨⟨(R u1 Z414 1),Z1341,(R u109 Z2359 109),Z3832⟩,⟨(R u109 Z648 109),Z1528,(R u61 Z2717 61),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),Z1796,(R u127 (R u123 Z3063 123) 127),Z4068⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3561,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1212,Z2223,Z3639⟩,⟨Z486,Z1404,Z2513,Z3924⟩,⟨Z705,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2802,Z4017⟩,⟨Z950,(R u98 Z1936 98),(R u126 Z3221 126),Z4095⟩⟩,⟨⟨(R u1 Z211 1),Z1262,Z2259,Z3722⟩,⟨Z542,Z1439,(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨Z752,(R u98 (R u65 Z1692 65) 98),(R u123 Z2942 123),Z4036⟩,⟨(R u82 Z1011 82),(R u40 (R u8 Z2020 8) 40),Z3339,Z4116⟩⟩,⟨⟨Z343,(R u18 Z1308 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3791⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),Z2678,Z3968⟩,⟨Z822,Z1764,(R u126 Z3004 126),Z4054⟩,⟨Z1070,Z2114,Z3489,Z4144⟩⟩,⟨⟨Z429,(R (R Z1364 u31 31) u59 59),(R u126 Z2367 126),Z3854⟩,⟨(R u109 Z653 109),Z1534,Z2745,Z3988⟩,⟨(R u82 Z903 82),(R (R Z1850 u68 68) u104 104),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨Z1126,(R u98 Z2161 98),Z3577,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1223,Z2230,Z3670⟩,⟨Z512,Z1421,Z2539,Z3928⟩,⟨Z720,Z1646,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4021⟩,⟨Z963,(R Z1955 u104 104),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2266,Z3758⟩,⟨Z550,Z1447,(R u123 Z2628 123),Z3952⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1730 98),(R u123 Z2953 123),Z4041⟩,⟨Z1027,(R u40 (R u8 Z2031 8) 40),Z3420,Z4120⟩⟩,⟨⟨(R Z347 u72 72),(R u82 Z1323 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3800⟩,⟨(R Z616 u68 68),(R (R Z1499 u95 95) u125 125),Z2691,Z3973⟩,⟨(R Z829 u72 72),Z1778,(R u127 (R u123 Z3049 123) 127),Z4059⟩,⟨Z1075,(R u34 Z2126 34),Z3496,Z4148⟩⟩,⟨⟨(R u65 Z441 65),(R u123 Z1371 123),(R u126 Z2371 126),Z3863⟩,⟨Z658,(R u126 Z1539 126),(R Z2751 u125 125),Z3995⟩,⟨(R u82 Z910 82),Z1881,(R (R Z3096 u59 59) u64 64),Z4077⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2174,Z3613,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
