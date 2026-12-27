import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 12416622741) (lf 194620672491619) (lf 113260301500446)) (node (lf 47832447049751) (lf 12685107373) (lf 134156727763122) (lf 47832447049751)) (node (lf 18144022437905) (lf 120410416455883) (lf 3162407) (lf 18144022437905)) (node (lf 3288703019) (lf 14564368595) (lf 3342685) (lf 3288703019))) (node (node (lf 112161730035853) (lf 100617260679318) (lf 127558852591782) (lf 113262180548666)) (node (lf 7969714099905612644488) (lf 11806195463340117327904) (lf 1693417238545760312) (lf 7969714099905612644488)) (node (lf 1482925) (lf 15906480331) (lf 3424567) (lf 1482925)) (node (lf 11142112669538808283150) (lf 12617996333166656897046) (lf 3457387) (lf 11142112669538808283150))) (node (node (lf 113811198828687) (lf 1531963) (lf 130307900137643) (lf 128657491050586)) (node (lf 14698127515) (lf 47834057990151) (lf 778303) (lf 14698127515)) (node (lf 126455515512999) (lf 114363102478478) (lf 3547567) (lf 126455515512999)) (node (lf 401453) (lf 119311441764505) (lf 3375481) (lf 401453))) (node (node (lf 1728663) (lf 102816351084699) (lf 202317388120112) (lf 1728663)) (node (lf 18144022454287) (lf 14564270279) (lf 3383707) (lf 18144022454287)) (node (lf 32438747504683) (lf 1522279351986061395) (lf 3244369) (lf 32438747504683)) (node (lf 133603213615283) (lf 1567303803253391388) (lf 100065222246416) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 31339772796951) (lf 15705358563) (lf 126454441230366)) (node (lf 14429659287) (lf 516155) (lf 7852679221) (lf 14429659287)) (node (lf 2214830097) (lf 119860593524939) (lf 3309867) (lf 2214830097)) (node (lf 7315365933) (lf 16443449557) (lf 3228003) (lf 7315365933))) (node (node (lf 43433863553039) (lf 3825655849) (lf 7047274537) (lf 128655343566906)) (node (lf 1269787) (lf 1441185969377509408) (lf 8255266907) (lf 1269787)) (node (lf 56628003282983) (lf 14027432077) (lf 3359035) (lf 56628003282983)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3285391) (lf 792729753094504590))) (node (node (lf 113261375897743) (lf 33539064422427) (lf 129758144315562) (lf 128658296356966)) (node (lf 120409073901723) (lf 12027736546106405347334) (lf 3195139) (lf 120409073901723)) (node (lf 3825541159) (lf 5436465229) (lf 3260741) (lf 3825541159)) (node (lf 97318524526737) (lf 1794139) (lf 3539321) (lf 97318524526737))) (node (node (lf 945853788618670228) (lf 846779546229620890) (lf 67627817787491) (lf 945853788618670228)) (node (lf 86441664369572614550798350) (lf 15638077641) (lf 3359007) (lf 86441664369572614550798350)) (node (lf 58827026554891) (lf 14430150867) (lf 3424599) (lf 58827026554891)) (node (lf 16308953267) (lf 121510733389981) (lf 100065759117336) (lf 16308953267)))) (node (node (node (lf 109962438312073) (lf 11437260579666835947542) (lf 57731273252903) (lf 102266795671606)) (node (lf 12282224791) (lf 4228341791) (lf 134706416484532) (lf 12282224791)) (node (lf 88521357631633) (lf 5436448843) (lf 3457327) (lf 88521357631633)) (node (lf 12685025453) (lf 1761367) (lf 3359079) (lf 12685025453))) (node (node (lf 25840603750407) (lf 3825655833) (lf 15638003880) (lf 126457662455886)) (node (lf 32437673615371) (lf 1745097) (lf 2007261) (lf 32437673615371)) (node (lf 56628540137479) (lf 43435743043599) (lf 3522875) (lf 56628540137479)) (node (lf 96218677297294) (lf 118761685926038) (lf 3482023) (lf 96218677297294))) (node (node (lf 7674638256168252850316) (lf 67623924949035) (lf 7315742765) (lf 7674638256168252850316)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 3293443) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 114912858316945) (lf 3211591) (lf 11342766217)) (node (lf 32439284441139) (lf 104576584825608357357895706) (lf 3359103) (lf 32439284441139))) (node (node (lf 117108525703317) (lf 4094124077) (lf 13651140117479000129586) (lf 117108525703317)) (node (lf 88521357615247) (lf 50033081294923) (lf 3522847) (lf 88521357615247)) (node (lf 10994736881380184383498) (lf 16309215443) (lf 3342681) (lf 10994736881380184383498)) (node (lf 7852171315) (lf 6376087639) (lf 1245208) (lf 7852171315)))) (node (node (node (lf 2885902347) (lf 101167352135846) (lf 1612345298024710182) (lf 1490998)) (node (lf 1253401) (lf 4094107697) (lf 206715971502168) (lf 1253401)) (node (lf 88521156264080) (lf 7315529805) (lf 3277107) (lf 88521156264080)) (node (lf 25841409253391) (lf 52232775720983) (lf 3506535) (lf 25841409253391))) (node (node (lf 81605370723237347941498886) (lf 101717107974297) (lf 13355992207901063921738) (lf 1753174)) (node (lf 10671595675) (lf 47834058006599) (lf 15906611389) (lf 10671595675)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 3440961) (lf 127005338443943)) (node (lf 3288719377) (lf 5973401685) (lf 3277173) (lf 3288719377))) (node (node (lf 1466517) (lf 94905178124558541550665754) (lf 130307833036972) (lf 1466517)) (node (lf 8117414155484147122316) (lf 1646665) (lf 3449251) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 50033618231379) (lf 3440975) (lf 15637815465)) (node (lf 1378164162030895155) (lf 990912328639266970) (lf 3473791) (lf 1378164162030895155))) (node (node (lf 47830836387863) (lf 11658617006051033448476) (lf 134706483716275) (lf 47830836387863)) (node (lf 87971601760398) (lf 58829174300683) (lf 3227941) (lf 87971601760398)) (node (lf 129205167055019) (lf 6241820755) (lf 3539291) (lf 129205167055019)) (node (lf 12416622771) (lf 6376054815) (lf 1277980) (lf 12416622771))))) (node (node (node (node (lf 1543626759) (lf 16443187381) (lf 194621209362531) (lf 117658348077086)) (node (lf 47832446984199) (lf 12685107357) (lf 133605831098546) (lf 47832446984199)) (node (lf 2214846489) (lf 129206509478091) (lf 3309863) (lf 2214846489)) (node (lf 4094009387) (lf 14832804051) (lf 3318163) (lf 4094009387))) (node (node (lf 1171471) (lf 1515577) (lf 127008761233574) (lf 119859250413626)) (node (lf 7969822186296669536392) (lf 1441185969646010416) (lf 8255332459) (lf 7969822186296669536392)) (node (lf 12081004712) (lf 13758980237) (lf 3473719) (lf 12081004712)) (node (lf 97318524510375) (lf 12617969311018801217558) (lf 3178861) (lf 97318524510375))) (node (node (lf 95668115996815) (lf 33539064487979) (lf 129207851638955) (lf 1884262)) (node (lf 120409073885339) (lf 56630151012359) (lf 210014908956734) (lf 120409073885339)) (node (lf 126456052383911) (lf 114363102445710) (lf 3178821) (lf 126456052383911)) (node (lf 3288670225) (lf 119311441666201) (lf 3424633) (lf 3288670225))) (node (node (lf 1466523) (lf 103366643826858) (lf 202317387923504) (lf 1466523)) (node (lf 18144022421519) (lf 15638012103) (lf 3211535) (lf 18144022421519)) (node (lf 58827026571307) (lf 1522279352254496851) (lf 3293523) (lf 58827026571307)) (node (lf 16308936883) (lf 14832853205) (lf 102264245534736) (lf 16308936883)))) (node (node (node (lf 4765048839) (lf 31339772698647) (lf 16242229475) (lf 128653464518686)) (node (lf 100615985504407) (lf 516151) (lf 1675403390463148084) (lf 100615985504407)) (node (lf 2214797329) (lf 128656686547147) (lf 3359023) (lf 2214797329)) (node (lf 11879686315) (lf 14564368533) (lf 3260771) (lf 11879686315))) (node (node (lf 25840603750411) (lf 3825655833) (lf 7047274537) (lf 117661569302606)) (node (lf 32437673631771) (lf 630857) (lf 8255266875) (lf 32437673631771)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 3391803) (lf 56628540153895)) (node (lf 96768768688294) (lf 119311441649815) (lf 3375473) (lf 96768768688294))) (node (node (lf 1187857) (lf 67624059232299) (lf 129207784521898) (lf 1187857)) (node (lf 14698373275) (lf 118211393167559) (lf 3227907) (lf 14698373275)) (node (lf 3825606697) (lf 5436465225) (lf 3293509) (lf 3825606697)) (node (lf 97318524493969) (lf 51133398278219) (lf 3187075) (lf 97318524493969))) (node (node (lf 10537345173) (lf 102816283967642) (lf 64329148555347) (lf 10537345173)) (node (lf 86441664369572614550765582) (lf 15638143177) (lf 3440927) (lf 86441664369572614550765582)) (node (lf 58827831861259) (lf 133605361361107) (lf 3490135) (lf 58827831861259)) (node (lf 16308986035) (lf 14832853149) (lf 102264782405656) (lf 16308986035)))) (node (node (node (lf 1812062219) (lf 11437260579666835849238) (lf 1612345848116297798) (lf 113261912113206)) (node (lf 14429708439) (lf 4228309039) (lf 7852597337) (lf 14429708439)) (node (lf 88521357598865) (lf 6241755211) (lf 3506479) (lf 88521357598865)) (node (lf 15906349229) (lf 48934106587207) (lf 3408231) (lf 15906349229))) (node (node (lf 43432789794823) (lf 466997) (lf 1925227) (lf 128656685744206)) (node (lf 50029859659787) (lf 1745101) (lf 2007229) (lf 50029859659787)) (node (lf 10847144907794660253702) (lf 12322848423588720623686) (lf 3277117) (lf 10847144907794660253702)) (node (lf 1450033) (lf 118761685827734) (lf 3391859) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 67623924883483) (lf 1639370194860736556) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 117661570236615) (lf 3326211) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 114912858284177) (lf 3342663) (lf 15637749927)) (node (lf 63225610018867) (lf 104576584825607806998102042) (lf 3383707) (lf 63225610018867))) (node (node (lf 954862087519273109) (lf 4094124061) (lf 13651140117478999998514) (lf 954862087519273109)) (node (lf 88521357582479) (lf 58829979623499) (lf 3178785) (lf 88521357582479)) (node (lf 102816082665643) (lf 16309248211) (lf 3391835) (lf 102816082665643)) (node (lf 4094107701) (lf 6376087631) (lf 126454038577176) (lf 4094107701)))) (node (node (node (lf 5033517067) (lf 101167352135830) (lf 127008828350631) (lf 126456051843126)) (node (lf 119307817394325) (lf 4094107681) (lf 206715971502136) (lf 119307817394325)) (node (lf 160532187676712) (lf 7315628109) (lf 3309875) (lf 160532187676712)) (node (lf 11142112670088899674150) (lf 48934106488855) (lf 3539303) (lf 11142112670088899674150))) (node (node (lf 96217938927759) (lf 101717107875993) (lf 13355992207901063921706) (lf 128657222615126)) (node (lf 102815008792731) (lf 56630151028807) (lf 134156258083004) (lf 102815008792731)) (node (lf 127005875314855) (lf 113813078204559) (lf 3473729) (lf 127005875314855)) (node (lf 401455) (lf 5973401673) (lf 3309941) (lf 401455))) (node (node (lf 1728661) (lf 94905178124558541550600218) (lf 7315726417) (lf 1728661)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 3482023) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 63227757764691) (lf 3457359) (lf 15637881001)) (node (lf 12282405043) (lf 120960977617050) (lf 3506559) (lf 12282405043))) (node (node (lf 47832447000599) (lf 103916399665309) (lf 134706483585203) (lf 47832447000599)) (node (lf 87421510402190) (lf 58829979607051) (lf 3260709) (lf 87421510402190)) (node (lf 102266259734699) (lf 6241853525) (lf 3178845) (lf 102266259734699)) (node (lf 12685058227) (lf 6375989279) (lf 95668115193886) (lf 12685058227))))) (node (node (node (node (lf 2617368583) (lf 12685058197) (lf 194621209395299) (lf 119857371365406)) (node (lf 10671562903) (lf 12685058205) (lf 2007157) (lf 10671562903)) (node (lf 2214846481) (lf 129207314784459) (lf 3162411) (lf 2214846481)) (node (lf 7315234859) (lf 16443416787) (lf 3514795) (lf 7315234859))) (node (node (lf 17043571204107) (lf 3825655861) (lf 1908841) (lf 1523770)) (node (lf 7969822190145161576584) (lf 1441185969646010400) (lf 8255332443) (lf 7969822190145161576584)) (node (lf 1368103) (lf 14832771277) (lf 3506487) (lf 1368103)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 3244397) (lf 97318524510351))) (node (node (lf 113260302041231) (lf 33539064487963) (lf 129758144512202) (lf 1917034)) (node (lf 12550660251) (lf 56630687883271) (lf 3162371) (lf 12550660251)) (node (lf 126456052433063) (lf 113813011087502) (lf 3195205) (lf 126456052433063)) (node (lf 401449) (lf 119311374647496) (lf 3449251) (lf 401449))) (node (node (lf 1728667) (lf 103366643826842) (lf 202317119488048) (lf 1728667)) (node (lf 17044242358287) (lf 13490512009) (lf 3244303) (lf 17044242358287)) (node (lf 32438747488267) (lf 120410953392339) (lf 3342675) (lf 32438747488267)) (node (lf 12550856883) (lf 121510733455517) (lf 1179664) (lf 12550856883)))) (node (node (node (lf 92919001391241) (lf 30239992635415) (lf 16242262243) (lf 133051511095326)) (node (lf 118208171548823) (lf 516143) (lf 16443662549) (lf 118208171548823)) (node (lf 10625473221738958618640) (lf 128657491853515) (lf 3408175) (lf 10625473221738958618640)) (node (lf 12684992683) (lf 16443482325) (lf 3309923) (lf 12684992683))) (node (node (lf 43432789794827) (lf 466999) (lf 860233) (lf 119860592590926)) (node (lf 50029859676187) (lf 178126521466952) (lf 8255135803) (lf 50029859676187)) (node (lf 30239724199943) (lf 1695823) (lf 3440955) (lf 30239724199943)) (node (lf 96768768688270) (lf 118761685926086) (lf 3441009) (lf 96768768688270))) (node (node (lf 7674566190327676371080) (lf 67624059232283) (lf 1941613) (lf 7674566190327676371080)) (node (lf 1286173) (lf 127007486189767) (lf 3260675) (lf 1286173)) (node (lf 11879653543) (lf 5436465169) (lf 3342661) (lf 11879653543)) (node (lf 97318457409704) (lf 104576584825608357357961290) (lf 3219847) (lf 97318457409704))) (node (node (lf 14295441557) (lf 1548349) (lf 64329148424243) (lf 14295441557)) (node (lf 86441664369572064459407374) (lf 15638012041) (lf 3473695) (lf 86441664369572064459407374)) (node (lf 10994520702001000833034) (lf 133605361377491) (lf 3539287) (lf 10994520702001000833034)) (node (lf 3825639475) (lf 14832803997) (lf 113259898847256) (lf 3825639475)))) (node (node (node (lf 2885804043) (lf 11437260579116744491030) (lf 1612345848116297766) (lf 117659958689846)) (node (lf 14429905047) (lf 4228309023) (lf 7852597305) (lf 14429905047)) (node (lf 88521223381137) (lf 7315497035) (lf 3522863) (lf 88521223381137)) (node (lf 1433647) (lf 48934106587159) (lf 3424615) (lf 1433647))) (node (node (lf 43433863667727) (lf 466985) (lf 67627280850987) (lf 133054732320846)) (node (lf 50031738740763) (lf 14228750536) (lf 1941693) (lf 50031738740763)) (node (lf 10847144912192706764806) (lf 12322848423588720623630) (lf 3350935) (lf 10847144912192706764806)) (node (lf 3288719405) (lf 118211594469526) (lf 3424627) (lf 3288719405))) (node (node (lf 1237141) (lf 94902964506261946789871642) (lf 15906726093) (lf 1237141)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 3350935) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 114912791199944) (lf 3244363) (lf 12416589993)) (node (lf 63225878470707) (lf 121510733439179) (lf 3408255) (lf 63225878470707))) (node (node (lf 1237015) (lf 4094074909) (lf 13651140116928103333938) (lf 1237015)) (node (lf 87971601793174) (lf 58829979639883) (lf 3244321) (lf 87971601793174)) (node (lf 129204361732267) (lf 1744981) (lf 3440987) (lf 129204361732267)) (node (lf 7852204085) (lf 6376087583) (lf 100066027552796) (lf 7852204085)))) (node (node (node (lf 95118293082253) (lf 828762948696850582) (lf 127558852821190) (lf 128655075131446)) (node (lf 119309428072601) (lf 4094042145) (lf 206715971371064) (lf 119309428072601)) (node (lf 1417385) (lf 14027432139) (lf 3359031) (lf 1417385)) (node (lf 11142112670088899674126) (lf 47834326425623) (lf 3359083) (lf 11142112670088899674126))) (node (node (lf 113810124972175) (lf 101717040857256) (lf 13355992207901063725098) (lf 1785946)) (node (lf 120407194837147) (lf 56630687899719) (lf 1007711) (lf 120407194837147)) (node (lf 127005875364007) (lf 114363102478534) (lf 3506497) (lf 127005875364007)) (node (lf 3288719377) (lf 5973401625) (lf 3342709) (lf 3288719377))) (node (node (lf 1269911) (lf 94905178124557991190806554) (lf 7315726385) (lf 1269911)) (node (lf 1302559) (lf 5973352521) (lf 3514795) (lf 1302559)) (node (lf 15637749897) (lf 63228026200147) (lf 3490127) (lf 15637749897)) (node (lf 133602945179827) (lf 120960977551514) (lf 3539327) (lf 133602945179827))) (node (node (lf 30238650327047) (lf 12685107381) (lf 134156727894226) (lf 30238650327047)) (node (lf 1318945) (lf 12175256455500821782538) (lf 3309861) (lf 1318945)) (node (lf 128654538801323) (lf 7852466261) (lf 3244381) (lf 128654538801323)) (node (lf 16443154611) (lf 1859683) (lf 100066161770526) (lf 16443154611))))) (node (node (node (node (lf 4764852231) (lf 1499191) (lf 133606435250403) (lf 1294366)) (node (lf 12282175639) (lf 12684992669) (lf 7852679253) (lf 12282175639)) (node (lf 2214830105) (lf 129207314800843) (lf 3244331) (lf 2214830105)) (node (lf 7315267629) (lf 14832836821) (lf 3162467) (lf 7315267629))) (node (node (lf 25839664226311) (lf 3825655861) (lf 860263) (lf 126456320278586)) (node (lf 7969822190145161560200) (lf 1441185969645944864) (lf 8255332411) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 15906513101) (lf 3522871) (lf 30239724216359)) (node (lf 96218744414351) (lf 12617996332616565440534) (lf 3342701) (lf 96218744414351))) (node (node (lf 113261375783055) (lf 67624059232307) (lf 129758144512170) (lf 1982578)) (node (lf 14698143899) (lf 12027664488512367419398) (lf 3187075) (lf 14698143899)) (node (lf 3288670247) (lf 1712209) (lf 3227973) (lf 3288670247)) (node (lf 401425) (lf 119311240331416) (lf 3473785) (lf 401425))) (node (node (lf 1728691) (lf 103366643761306) (lf 1990771) (lf 1728691)) (node (lf 86441664369572614550798358) (lf 14564335817) (lf 3277083) (lf 86441664369572614550798358)) (node (lf 58827831894059) (lf 133605092925651) (lf 3359063) (lf 58827831894059)) (node (lf 133603213631667) (lf 14832853197) (lf 86871619387416) (lf 133603213631667)))) (node (node (node (lf 110511187435657) (lf 11437260579666835947558) (lf 1892455) (lf 1425454)) (node (lf 118209782161559) (lf 516127) (lf 16443662517) (lf 118209782161559)) (node (lf 88521357631641) (lf 128657491869899) (lf 3440943) (lf 88521357631641)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3342691) (lf 15906218155))) (node (node (lf 43433863536651) (lf 3825655849) (lf 860201) (lf 1687630)) (node (lf 50031738724379) (lf 1679561) (lf 2007277) (lf 50031738724379)) (node (lf 56628540203047) (lf 44535523106831) (lf 3473723) (lf 56628540203047)) (node (lf 96768768655502) (lf 972895731106496662) (lf 3457393) (lf 96768768655502))) (node (node (lf 7674638247921714299016) (lf 32439015923739) (lf 7315742797) (lf 7674638247921714299016)) (node (lf 103914654638229) (lf 127008023060679) (lf 3285391) (lf 103914654638229)) (node (lf 12416524455) (lf 12396576851988690042896) (lf 3162439) (lf 12416524455)) (node (lf 1466419) (lf 104576584825608357357961242) (lf 3416479) (lf 1466419))) (node (node (lf 99516339658901) (lf 4094124085) (lf 13651140117479000129618) (lf 99516339658901)) (node (lf 88521357615255) (lf 1663051) (lf 3490079) (lf 88521357615255)) (node (lf 10994736874783114616842) (lf 14698602707) (lf 3211609) (lf 10994736874783114616842)) (node (lf 4094074931) (lf 14832738461) (lf 117657945423896) (lf 4094074931)))) (node (node (node (lf 5033287691) (lf 828762948696850582) (lf 1612345848116068390) (lf 119858981978166)) (node (lf 118209782210711) (lf 4228243487) (lf 7852466233) (lf 118209782210711)) (node (lf 88521290514576) (lf 6241787981) (lf 3162419) (lf 88521290514576)) (node (lf 26941189316623) (lf 52232775721031) (lf 3457383) (lf 26941189316623))) (node (node (lf 81605370651179753903570950) (lf 466969) (lf 59930564976683) (lf 119861129461846)) (node (lf 10404368998033204142090) (lf 1630279) (lf 1810621) (lf 10404368998033204142090)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 3375425) (lf 100617059377319)) (node (lf 3288719401) (lf 1777753) (lf 3228021) (lf 3288719401))) (node (node (lf 1269909) (lf 94905178124558541550665770) (lf 15906726061) (lf 1269909)) (node (lf 8117414157133615939724) (lf 126458200129735) (lf 3416479) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 1728595) (lf 3342667) (lf 11879653513)) (node (lf 1378164161762459699) (lf 120960977617098) (lf 3441023) (lf 1378164161762459699))) (node (node (lf 30238650343447) (lf 4094009373) (lf 134706483716307) (lf 30238650343447)) (node (lf 87971601793166) (lf 50033081278475) (lf 3178789) (lf 87971601793166)) (node (lf 129205167038635) (lf 5973385299) (lf 3490139) (lf 129205167038635)) (node (lf 7852236853) (lf 6376054863) (lf 102265050841116) (lf 7852236853)))) (node (node (node (lf 112710479126669) (lf 101167352037526) (lf 127558852821158) (lf 133053121708086)) (node (lf 6789122479188201341064) (lf 3825606689) (lf 206715166064696) (lf 6789122479188201341064)) (node (lf 1482921) (lf 14832738507) (lf 3408183) (lf 1482921)) (node (lf 11142112670088899641358) (lf 12617996333166656897094) (lf 3391851) (lf 11142112670088899641358))) (node (node (lf 113811198713999) (lf 101716906541208) (lf 13355992207350703931434) (lf 126458467762266)) (node (lf 12550643867) (lf 56630687948871) (lf 1007679) (lf 12550643867)) (node (lf 100067236446375) (lf 936862535504150670) (lf 3522881) (lf 100067236446375)) (node (lf 3288702993) (lf 12691760790363645214744) (lf 3252619) (lf 3288702993))) (node (node (lf 1466519) (lf 103916399583387) (lf 202317388120144) (lf 1466519)) (node (lf 18144022454295) (lf 14027399367) (lf 3547567) (lf 18144022454295)) (node (lf 1400875) (lf 63228026216531) (lf 3539279) (lf 1400875)) (node (lf 12550840499) (lf 120410617757850) (lf 86871082516496) (lf 12550840499))) (node (node (lf 47830836371463) (lf 103916399599773) (lf 134156727894194) (lf 47830836371463)) (node (lf 2214846493) (lf 12175328513094859710474) (lf 3326245) (lf 2214846493)) (node (lf 128655344107691) (lf 7852499029) (lf 3277149) (lf 128655344107691)) (node (lf 12685090997) (lf 63229100089443) (lf 102265185058846) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x192e2f281bd0c1d 0xd02326c2e70569 0xeb2327c34505be 0xad4165865186e2) (w 0x174c2c846538606 0x13a232bc5370cab 0x196e29b86598ba6 0x19762ca85c50a1d)) (q (w 0xec232fc4270c85 0x174c29b46618112 0x199602e82648cc7 0xfc333c3510681) (w 0x126c26d85c68cd3 0x1864209822d0b2e 0x137c29f45c78c86 0xaa426e853c8a7f))) (q (q (w 0x197c2e3453d89de 0xff423b83b1012a 0xb2c15a8303088a 0x12bc24282b705a2) (w 0x170a2e3c3b7091a 0x19b629c866b8b8a 0x171e1db85c70ca1 0x39c328c0b50c49)) (q (w 0x181c13283f50206 0xc1c31e809300ba 0xb9c1e3466f80ea 0x111419e8477075a) (w 0x1722338c48d095e 0x19bc278849d09be 0x172611b848500be 0x197c339c4070839)))) (q (q (q (w 0x5e43124675884a 0x19de14682890c1e 0x19dc2e483710769 0x17c425984af088e) (w 0x18922e4c6710b8e 0x19bc13186798512 0x11dc23c8443076a 0x170427084e90b92)) (q (w 0x17c411b86710942 0x19d42e384b3090a 0x13a604483b48943 0x194c2e4c3c30569) (w 0x13a423b84450606 0x142a274c48d095e 0x19642e046538ba6 0x19c621384988cdf))) (q (q (w 0x130a33ac05f0905 0x170233dc4e10ba2 0x13a4250467d8ba6 0x13a632a85c08943) (w 0x19fe21386710826 0x1702294c5d30a51 0x165a340c49d0cf6 0x1a1620c868389b6)) (q (w 0x53c09181750281 0x190a343c2210436 0xc0c22283fd0cfe 0xadc16882cb056a) (w 0x12bc24285c70942 0x7a409f44a1891a 0x10740a9812302ea 0x142a2e3c2cd0846))))) (q (q (q (q (w 0x19f428e450b8cc6 0x1a2618383d68cfb 0x19be24d866f01cd 0x10c2250c4a10c71) (w 0xc74326468b82a6 0x16aa347c3430d1b 0x11942e886918ba6 0x1912349c4270986)) (q (w 0xd4c15a44a18942 0x18c241469586a2 0xd1432782d68d2f 0x1a6e26f84f08d33) (w 0x13e434ec5bf0b49 0x151a34fc11b08a6 0x1a7615684530d3a 0x66a350c1790361))) (q (q (w 0x11dc22246a3825e 0x12bc183847787ae 0x79c13146a58962 0x1aa60dd82a88d4f) (w 0x136429c86770c1e 0x28407e849b0b86 0x4fc10d8223047e 0x18402d812302ea)) (q (w 0x10940a982ed05d6 0x171c20e84230906 0x111418182b5059a 0x123c2468485080e) (w 0x7a4343405b895e 0x170e02d8642847f 0x130a2e3c0870d0d 0x137c2ee46778bb6)))) (q (q (q (w 0x13b2278c4f10986 0xd12355c5110b62 0x17407b46ad856e 0x31413246af81f2) (w 0x21411f46b183d6 0xef411685f10c32 0x13842e086710936 0x189425684c30ba2)) (q (w 0x123c25984850d62 0x186211fc3f10cbe 0x8b40e785f10b8e 0x19c424d825d077a) (w 0x138426b85c10a56 0x2d426185d10baa 0xfc40af8485095a 0x8b4040866e89af))) (q (q (w 0x17e434380ff0c32 0x99405480bf00ba 0x181c26b862503d6 0x197c31e83f1047e) (w 0x1a9424784b3090a 0x17fa11fc5c300b6 0x1a1a26bc5fb02f2 0x1ac430881e90122)) (q (w 0xa3c144828b09ae 0x12cc02d823f051a 0x5340a1405b891e 0x10411fc1ad0362) (w 0x49410c861889af 0x126c20a8223045a 0x138426c85c10b2a 0x12b426185d10bae)))))) (q (q (q (q (q (w 0x190c32f863d07e2 0xff424286250512 0x12cc13184af088e 0x16c223840708f2) (w 0x191435284af0942 0x12a4255862280b7 0x18e41f8863c88f3 0x138605a80e88943)) (q (w 0x181a2e1c68f0689 0x6722e3c63d07ea 0x4142f245fb82ce 0x13dc2e585168c47) (w 0x3ea0ebc11b03ae 0x8b41074517812e 0x6dc21784608cdf 0xb7c17383b2836f))) (q (q (w 0x164634885908d0f 0x14da347c6ab01d1 0xe0434646918a52 0x1a962df85468d1b) (w 0x3aa355c13d083d 0x1ace14782a70cb6 0x3da35ac28304c9 0xa2415346b78082)) (q (w 0x156e2d8855a8d73 0x144c2aec5850ab9 0x148626c85208a27 0xcf2295c5cf0a55) (w 0x175c26146bb85a2 0xf9c18083dc8baf 0x17261e085c88d7b 0x67c35fc4db0a21)))) (q (q (q (w 0xfdc31c46c18a76 0x1b0e020860e87ef 0x174c28e46c58c5e 0x1b1e33e82128a3b) (w 0x14da364c66d0939 0x1b3610986cb8a3a 0x13bc10984dd0a49 0x15a62e285688d9f)) (q (w 0x17042b3c5d30acd 0x1b4e29084ea8da3 0x130c28885b10bb1 0x145236ac19f0a23) (w 0x4f4110451589be 0x1b661f382b48daf 0x186226ec4dd09dd 0x133c28c44ef845a))) (q (q (w 0xab2267c4fb03b2 0x135427f45198a86 0x18c13144d58236 0x1b6e0b984ff84ce) (w 0x31436ec08501e9 0x1b861fc86068dbf 0x1862371c1790355 0x10407d46e58516)) (q (w 0x147e295851e8dcf 0x3d2374c407088d 0x173c2b946eb818e 0x1bb620384828ae7) (w 0x105a377c2cb0685 0xa8226cc4d90b2a 0x1902150c6190d9a 0x11e623c8629095a))))) (q (q (q (q (w 0x1742320c13d0361 0x174626182a70cc6 0x3aa331c427082d 0x18e2378c28f0a7a) (w 0xffc32246e18dc2 0xec237ac6470de7 0x176a37bc3c106d2 0x13c407545db8b0a)) (q (w 0x21c0f2821a8df3 0x1bf626d85ae8df7 0xaa22cec5d30b39 0x174e26081b90d82) (w 0x1bfe177835707bd 0xc2a2dac5c50b69 0x1c061ed83df063e 0x174a381c1e504c9))) (q (q (w 0x170424f4705825e 0x7e40ff82648e0f 0xa9434882588e13 0x18bc1f9863c8e17) (w 0x1c3e2e584c48e1b 0x1c4608d800109ee 0x16ca0b1c16302d2 0x59c0d041698b9e)) (q (w 0x67428582a68b67 0x1c560e782168e27 0x131626384c50001 0x127a263c52b0b25) (w 0x5fa295c2130cfa 0x1a4412d45938316 0x12f40ea825c8e2f 0x4bc0d047198982)))) (q (q (q (w 0x137e26f85308e37 0x148a298c12f0831 0x1134223471d89b6 0xc1c317471f82be) (w 0xaa2390c3f70942 0x109c24f4723845a 0x136e26d853a8e4b 0x1c9e31783fb0c0d)) (q (w 0x1c2a394c5c7060e 0x1c2e26084bd04e6 0x1c2a26dc4db0b5d 0x12e422245af83aa) (w 0xf8e1f186d88973 0xfdc31746d987ae 0x1c6e260871a8e17 0x1242395c06101e9))) (q (q (w 0x1b2c108472d8712 0xf6a398c2a50e5f 0xb2c1f147338196 0x168239bc3d70e6b) (w 0x10fc29785a18b62 0x191c31281670e32 0x6440d645b1897a 0x5340d64739831a)) (q (w 0x165e38e85968e77 0x1c762608419041e 0x131e20c84c70e31 0x167a39ec1d504b1) (w 0x137c12b459f8b9e 0x1cfe1f183dc8b9f 0x18923a0c0c904d5 0xc1c1ef4743818a))))))) (q (q (q (q (q (q (w 0x1d1e03283dc8e8b 0xdb41ef474987ae 0x16562e285948e97 0xad22e2c2d10689) (w 0x1a1c1d8874d870e 0x31c07d474f864a 0x1a3634683b28ea3 0x84a28fc51f0421)) (q (w 0x105a2cbc4170b2e 0x10f22c8c4650b22 0x53c0a047538b42 0x8843aac21b0283) (w 0x24407a80630eaf 0x1c640ea851e8eb3 0x1c3c2a1451f8982 0x1c422a1c2ad0002))) (q (q (w 0xff423f470f83a2 0x1d6e0f382208e33 0xec23aec1e704d5 0xc141ee475f86da) (w 0xe3423e43e787ce 0xcf21b5c36b07b6 0x1b2c154438d860e 0x133c08d46cb8422)) (q (w 0xf7c18f83da899f 0x1d8e0f384828ec3 0x17520edc1db0435 0xbdc2a147658ae6) (w 0x1b4c075476785e2 0x11ec24847698422 0x1b2415241fd83fa 0x10fc12784748923)))) (q (q (q (w 0x2d414880e6849f 0xab435285608d93 0xd642a1434f869e 0x1a9616883b48ac3) (w 0x6c23b5c05b0901 0x14d42ab473b8e76 0xbfe00082ff09a6 0x11122abc237093d)) (q (w 0x1dbe181876d88aa 0x8423b8c11301f1 0x176c2b547738da6 0x13c436445db8986) (w 0x175426144f1895a 0x15362a682ac8bab 0x15aa3bac0fd01e9 0x137c2ee456b8b0a))) (q (q (w 0x976261825d0eef 0x149a3bcc05f0761 0x8442ee85278a82 0x1ec11885418986) (w 0x1df629382148ef7 0x104a3bfc08101cd 0x151c1564781884e 0x107434584228a8f)) (q (w 0xed404783c68d17 0x152c1564783875a 0x61e0c3869c8a97 0x130a2bbc5850aed) (w 0x20410845858eee 0xe3e038838e8d3b 0x9623bbc3090889 0x1d941e745858b0a))))) (q (q (q (q (w 0xb441d643cf8986 0x1b46368839e8ecb 0x423c2c22b0551 0x1b14370401182a2) (w 0x1bde04486f68d8b 0x19ba364c3f50d91 0xa543bf466f8516 0x1da614a87688eff)) (q (w 0x2150c6e50541 0x134c00044d189a2 0x1326264800089a7 0x2265c4cb0001) (w 0x13dc08d4001899a 0x13de27c811a899b 0x46a27cc4fb0235 0x1514156411b89fa))) (q (q (w 0xab62a482ac89f7 0x130a27ec5dd0985 0x172c2c344c38bb2 0x15262e5854e8a8b) (w 0x1412280c5cb0a01 0x173426445058b96 0x13ee2e684fa8993 0x16da2a7c5bf0b11)) (q (w 0x16fc26545878b7e 0x13de2df84f68997 0x162a2a3c5bf0a8d 0x16a400045898b52) (w 0x13e62d484f88003 0x158a156c5a90559 0x160c26845638b06 0x152e2c1854a89a3)))) (q (q (q (w 0x7f2269c53509a5 0xfdc36241fd870a 0x160e1fc877e8a6b 0x162e1dd83b90a95) (w 0xa922d4c6d10ce1 0x1843ab45b784e6 0x172e0c6817c8b7f 0x14da2e6c26b04ca)) (q (w 0x134428d45d98cf6 0x177605685828a37 0xe1623f83850905 0x150a362c30d0679) (w 0x163a15cc2c10572 0x176415446d189a6 0xaa4336849e8bb3 0x1c660e787188cdb))) (q (q (w 0x1dfe33b84dd01cd 0x16323c3c05d0761 0x136c23247898b16 0x19c2df44db8552) (w 0xfb41f782b48b7f 0xfbe252867687db 0x1e2e1d980610759 0x100c1b085630b19)) (q (w 0x158e203844486c3 0x7d624f81f50915 0xd9e246836708f9 0xeca0fac1f50931) (w 0x123c23f4499811e 0xcca3c7c1dd0f1b 0xc2a3c8c3170626 0x3041ed430b8642)))))) (q (q (q (q (q (w 0x119418d81868f27 0xeca0c3c42708be 0xc4c21c4795856e 0x32c1ef431b8636) (w 0x1e660f584828f2f 0x1e6e21182e3083d 0x9923cec4b704c9 0x19c23f479f8186)) (q (w 0x1e8e1b787328f43 0x12023d2c05d0769 0x78423f47a78962 0x14dc15441e1891e) (w 0x1eae03580688f53 0xe7a3d6c0630435 0xb3c3c547af857e 0x1ec617783dc8f17))) (q (q (w 0x8623d9c4a70cf5 0x15405347b583ce 0x48a3dbc0a500ab 0x13542de47b98502) (w 0xfa41f282b48f77 0x13dc283816e87cb 0xfa609f841e82df 0x141e1c383250c99)) (q (w 0x11ba326c3050ed9 0x882237c5d70b6a 0xd7c3d7476d83ca 0x120a2edc4a50bb6) (w 0xc9415a47af86e6 0x1efe0f382648f7b 0x11f23e0c0c904cd 0xe0434447a18f42)))) (q (q (q (w 0x5ee0c7817a8f87 0x1d9416880610765 0x1f0e1c387c28f8b 0x1a223e3c1fd0975) (w 0x1a23a3c3070e8e 0xbac34547c980da 0x154627d85508f97 0x1f360e081c509a9)) (q (w 0x10ae215812b0829 0xd023e7c08101d5 0xc7c3a647d185de 0x1e5e1b987968e9b) (w 0xcf2333c3030ccd 0xacc1e247d38606 0x20436442b3855e 0x1b261778344878b))) (q (q (w 0x16ea3eac1eb04d5 0x5ac21f454b8a96 0x16ee1b9879282d7 0x1e4e032805d0d49) (w 0x10723c5c78b0d15 0xd7c1d047cb8f96 0x1f660f582648faf 0x10323edc09101e9)) (q (w 0xabc345833d0606 0x1f7e26f825a8fbb 0x3e23f0c08b01f1 0x13bc24d47e3807a) (w 0x1f9e05c86dc8fcb 0xdbc1da833b07bd 0x1fae0bc826a8fd3 0x19a23f6c50b0339))))) (q (q (q (q (w 0x7ec13546698606 0x30c13347ef84ce 0xe241c0847c8fe3 0x1fd60bc82668fe7) (w 0x1b223fbc4070fe5 0x21407d46c98046 0x5c17f47f9818e 0x1ff611b849c8ff7)) (q (w 0x164e0d785930361 0x1c1a3ffc139083d 0xc7418648018ace 0x111c19083089007) (w 0x195c20a43098896 0x6ec213866c8caf 0x127c27484168cdb 0x201611b842709d3))) (q (q (w 0x201e06b805701b5 0x3a2404c1390355 0x117a056c0ad07ea 0x15741a48333062a) (w 0x166632a85ab0b32 0x202e18083e30e91 0x1c9c1da82cb0b92 0x1b841b7805d0762)) (q (w 0xb2c405480d8b8e 0x1c9c1b7805d076a 0x6c2405c5c70dc2 0x1c740af860f024a) (w 0x1bd428f85b103aa 0x8c4177833b0c8e 0xe243a486450902 0x202c15a83870f86)))) (q (q (q (w 0x189440685f100ee 0x18c06580a90c0e 0xadc3c986430762 0xdbc02e83b50596) (w 0x186437087270b8e 0xf6602e83d88a3f 0x1b822d8c3e307b5 0x165420a471d812a)) (q (w 0x141c1ec85c69017 0xe3428383ac87b3 0xdbc39b880d8d12 0x171c39386e10e52) (w 0x155627b85548e6f 0x108c21281250a55 0x17c240480f883a 0x17c4118880f081a))) (q (q (w 0x203426083c10712 0x1c7430c83b700ea 0x1a942e382d10eca 0x1b1a1c4c7270dc2) (w 0x1084118849d024a 0xc0424282b505d6 0x1d4260874b0902 0x1e4c38e8619076e)) (q (w 0xe2404485f100be 0x1a942e382d10eca 0x1aea363c7270dc2 0xbac15a830107b2) (w 0xe24363840d083a 0xb443528765101a 0xe262e387270dc2 0xeb41da83d90679)))))))) (q (q (q (q (q (q (q (w 0x1c921ecc7270dc2 0x1c9628e86c78b82 0x754312879d0e65 0x17402f87250422) (w 0xe2432184c10c8e 0x18641188075076e 0x17242f883b50e3a 0x171c39383d90602)) (q (w 0x102433a86e1075a 0x1c9c370880d076a 0x1b621d6c3890b8e 0xeb416583d98602) (w 0x19d62e386e10e4e 0x10243f987790709 0xe2433a82b50e6e 0x1b8439383ad0596))) (q (q (w 0xe1e1c383da870b 0x19d602f80630762 0x171c39387350759 0x195436346d98dc2) (w 0x88411181250832 0xec4363c3b70436 0x1b641ed805d0a3e 0x1bd415b85c70cea)) (q (w 0xeb41c48643070a 0x1e1c1ef43858dc2 0x171c1c287290f86 0xad21c2c7270dc2) (w 0xeb4165838507b2 0xe162e387270dc2 0xe121c4c5150339 0xe1637085c706de)))) (q (q (q (w 0x16c21c3c3870569 0xeb61da83b105c2 0x1c34049836f018e 0xe140ca80410a6a) (w 0x147e049875087b3 0x9cc29ac7170d71 0x6bc0d881b302be 0x171e07e84bd0982)) (q (w 0x19d6260822b0e61 0x120436cc4b107b5 0x1c3428f870a8dc3 0xf6a28fc3d9070a) (w 0x99403086f5896e 0x1d407e8675039e 0x32407d80850be2 0x19d61c283d90c4a))) (q (q (w 0x3ec33a80910c31 0xe1431283d90192 0x1c5e04983848ceb 0x1c7638b874301f5) (w 0xe141ec86750942 0xe141ec871c8ceb 0x1b2e11586ca8e3b 0x3ec392c05f04c9)) (q (w 0x1c7425080c90e4f 0xf641c2867504da 0x1d0c07b46758c4a 0x19d61ec8675070a) (w 0xf7c1ee83830f79 0xac42d8438385be 0x5fa158c05d00c2 0x164c11f8143023a))))) (q (q (q (q (w 0x1074370840c823b 0xd0c15882b505d2 0xc0402e806100be 0x2440498721023a) (w 0xf6428f86750482 0xb342d8417f870a 0x24c390811d02fe 0x90402e809100c2)) (q (w 0xf641c2851f0cea 0x1d4402e806107be 0x16420bfc3d9070a 0xdc434b42b18cbe) (w 0x12841c280fb0812 0x1b1a174c3d902fe 0x1941da83b1056e 0xba432383ff00c6))) (q (q (w 0x9043c98643023a 0x19141c280fb0cea 0xf6428f817f0942 0xba64018342823b) (w 0x274180c8050be1 0xed41d882b7076e 0x194321823f0436 0x128428f879300c6)) (q (w 0x49407c80fb02fe 0xd0a04ec3d9070a 0x1bdc180423f8d1a 0xc061db82b7024a) (w 0x19a42f281c70561 0x4741a38301056a 0xec43c98643024a 0x1941da82cb056e)))) (q (q (q (w 0x147c1ec838501f6 0x462158c17f0942 0x17240108011009e 0xb2c15883410606) (w 0x68c0ba83b50762 0x3ec04e80b900ca 0x5fc250811d01f2 0x461c283d90a3e)) (q (w 0x4405c85c70bf1 0xe1407d80f90152 0x191a008c67507b2 0x1b3415240218906) (w 0x12840498010813b 0x1baa008c38502fe 0xb8416a411d8126 0xdbc0bfc3b50762))) (q (q (w 0xac61b684828347 0x1b2a180c1830e21 0x31c1c243d98982 0xe1a2c8c70d0a3f) (w 0x4f410f43878ec2 0x19a604880fa8b8f 0x276260822d0139 0xe14049879301e9)) (q (w 0x4fa33ac4a10e1a 0x4fe20e842302a6 0x75420ec6d10809 0x10640b381650006) (w 0x66c0cf8213041e 0x14dc329851d0caa 0x1a3609784c10552 0x186234bc1670c89)))))) (q (q (q (q (q (w 0x67c092812f0442 0x9cc35c85370ca6 0x17942fc81b90212 0xf43a180b900c6) (w 0x24c07c80f50046 0xe1426086750c86 0x4430784a10e1a 0x31c3ed83848ceb)) (q (w 0x1892363c675070a 0xf7c13583070d2e 0x14dc329819d02be 0x17c4115810b0552) (w 0x3d4042805f00c2 0x1b1c30c86750982 0xf42f281b90046 0x1a5e008860f070a))) (q (q (w 0x3da28fc51f0ce9 0x147e28f83850d2e 0x3d233ac3eb0bf1 0x1c2c2c886978126) (w 0x111228fc3850a3e 0xd020bdc44b02f6 0x131a1c1c3450706 0x131e097816707fe)) (q (w 0x1b1e00881bb0c1d 0x10cc26384090041 0x131e008860f0c86 0x1dac27785af0c8d) (w 0x3f42fc8619098e 0xadc00887570152 0x147c1c280ef076a 0x1d0c05c806300ca)))) (q (q (q (w 0x11ca077c3850f26 0x141426644c783aa 0xb1e2a882c68a0b 0x66a239c16908e5) (w 0x75410745518a2a 0xe1438b80fa8b5f 0x6ec3c240ef81de 0x1b36008860e8d97)) (q (w 0xb442e2823f0d49 0xe041d485c2847f 0x142e285819a8da3 0xeca370c2d10841) (w 0x83a171c2eb05c6 0x3ea375c5370a3a 0x24c07783850b22 0x1bfc23a40ef870a))) (q (q (w 0x14342cf8169087e 0x16461ff84bd0e36 0x68a37fc3b70f29 0x3bc28f838501e6) (w 0x8dc33647178e1a 0xb3c1c3471b8982 0xeca1c3c3b50762 0xdbc1c3471d859e)) (q (w 0x3c43868717070f 0x147c1c280ef01e6 0x57c13687128e1b 0xc9422484bb0e2f) (w 0x1f7418184550e5a 0x10c415a811f0d9a 0x10841c0840705c6 0xb4435283b30846))))) (q (q (q (q (w 0x3cc01180fd0982 0x1c34008803d0c96 0x47e1c2851f01de 0xecc1da83810569) (w 0x147c1c280ef01e6 0x1dbc1b8840a85c7 0x1c6c32147298e1a 0xb8c1e185f10d9a)) (q (w 0xed41d983b70e52 0x147c07780f301fa 0xedc38d42e3870a 0xda437b83b10be2) (w 0xe1428f80f301fa 0x166a38dc0ef0d9a 0x1124209815f0712 0xad43b7845507fa))) (q (q (w 0x1b3432184270e36 0xf432580230982 0xcec16582b70022 0x1c341c2811f05c6) (w 0xdc4206411f81de 0xb8e16886a50d16 0x8c07e822d0e09 0xf42f286cd0a3e)) (q (w 0xe261c280ef0e1a 0x88c1d883b70cd9 0x18643ab821f00ce 0x1b3417186430712) (w 0x3cc07e80110982 0xe14077870d0a3e 0x1fa436242e3823e 0xb8c15786870596)))) (q (q (q (w 0x3bc07980f1023e 0x47e386851f070a 0x17940dec1bd0d99 0x1c341c280ef007a) (w 0x9ac38b82648597 0xff423a81d50c4a 0x4425e8207027e 0xd5c16880f101fa)) (q (w 0x1a941b8864700ce 0x147c1c280f30e1a 0xb2c0cf850d02d2 0x1304366811f024a) (w 0x174a165c0ef0046 0xb2c30c821b0446 0x8c07e86a500ce 0x147c079811f024a))) (q (q (w 0x1c3401e85e50d9a 0x1912165c38501de 0x49420c83ff02f6 0x191c20581e50c86) (w 0xed419d82b703d2 0xb2c0a2875700ce 0xe14079811f0022 0x516077870d0a3e)) (q (w 0x166c28a81bd033d 0x130436685e5028a 0x47c092803d0046 0x3be1c280ef0e1a) (w 0x47e05e83eb07b9 0x88411181250ba5 0x3f41ef80670436 0x6f61a38462828b))))))) (q (q (q (q (q (q (w 0x128438587210705 0x33408c42cb81de 0x139c01b80b70096 0x1324000808b09c6) (w 0x130411b82a88003 0xde363851f01fa 0x12ec24283bd0ff9 0x1674335843d089a)) (q (w 0x59c01b85370a72 0x17c417783070c8a 0x17e408783eb023e 0x147c1c284bd04e6) (w 0x18e436684a10e16 0xe8a01bc26d01de 0x108415b848106ae 0x190c24284250c8e))) (q (q (w 0x127c09281cf03aa 0x2741ec866d0922 0x1b34260807b077a 0x14dc2b380ef0c72) (w 0x1b1c35c85390cd6 0x147c116803701fa 0x59c3d8843e813b 0xb3432283e3018e)) (q (w 0x107c21083fd080e 0x1c2c3668385097a 0x1c3a05bc0ef0942 0x83c0b08165004e) (w 0x9e260819b0ba6 0x59c32287210e7d 0xb8e36680ef0942 0xb8c0ce80230ff1)))) (q (q (q (w 0x49421082cd018e 0x190c212842f004e 0x1c2c260866d093e 0x194c07786cd0942) (w 0x14e433585370a3a 0xdc07e86c70d72 0x17c408985e5045a 0x9e28f8385013a)) (q (w 0x119424583190a95 0x2dc21287e508c2 0x4940ea81d10c8e 0x1a3415082110c86) (w 0xee41dd83970732 0x1b34260822d004e 0x167428e80ef0c72 0x1bf429c866b0a6e))) (q (q (w 0x1b1c30c86b90a76 0x9e01b851f01fa 0x14054800101f5 0x66c12d80230026) (w 0x37425e84c1033a 0x3bc25083c907ee 0x194c1c280270d9a 0x1b1c35c85370a52)) (q (w 0x601b851f01fa 0x3cc01e81450bc9 0xd1c1a0802301e2 0x1c84224844d08c6) (w 0x40af81670c8a 0x3f435c853b0dfa 0x3bc250870b0a3e 0x9c01b86c70d9a))))) (q (q (q (q (w 0x17c10c4001870a 0x86a01bc21f004f 0x5f204ec06100ce 0x63438980230596) (w 0x994135826d02be 0x3f400884c103ca 0x32436386cd0a3e 0x12840008625070a)) (q (w 0x4fc32140b781de 0xcec322840d0b22 0x57c32383df060e 0x99c0e781eb00ce) (w 0x324366801104ca 0x186425080010c4a 0xe143858023016e 0x19c37a40b781de))) (q (q (w 0x128400086250192 0x3c605b80ef070a 0x3c4135815f0e25 0x130401180b704da) (w 0x1b1c366851f01fa 0x431283850192 0x9aa05bc0ef0942 0x4402f80c90b96)) (q (w 0x32405b80fb0596 0x12841c280010c4a 0x2dc07d872501de 0xe1400086250192) (w 0x190a000c0ef0942 0x1842404011825e 0x111c190844a816f 0x3c61a6846481df)))) (q (q (q (w 0x1862079c0350df1 0x2041d040118022 0x5f62e784fc828b 0x5b60b684d10a11) (w 0x3ea12dc0c70db9 0xf7a150c085018a 0x1e6c16942cb80ce 0xc86203841e85c7)) (q (w 0x6aa19dc1ff04c5 0x13fa1c2c155029e 0x53c11e43898502 0xe5e0318220847b) (w 0x5d41ccc457088d 0x5cc39c82668747 0xcee0fc833a87b3 0xcca1fbc2890e85))) (q (q (w 0x2e434b449185ea 0x12f61b8817e8943 0x48a260c0c50d2d 0xffc30d44c98e12) (w 0xc260bc830889c7 0x1182273c72b0e01 0x147e0dd850d884e 0x1fc2294c00f0141)) (q (w 0xbd41e8453b8506 0x159e0b3843a8a97 0xbae17582e10ce5 0xd0209fc195027d) (w 0x1a142614591860e 0x17c22cec4a307fe 0xe5c3ed45cb877a 0x172c31c43978122)))))) (q (q (q (q (q (w 0x174e20484828b9f 0x54e0ac8153035d 0xc36157830d0c9d 0x181a329c1a704d5) (w 0xd430946238c46 0x5161fc81448ce7 0x1382342c3f10fad 0xfe43e744e187ea)) (q (w 0x159e255856687f3 0x1b2a2edc3f30bb5 0x31c27346878516 0x1a2e146871289cf) (w 0x93a336c28d0cd9 0xa44270424f894e 0xfe614a83f88523 0xe20c7c18f08b1))) (q (q (w 0x105201cc4cb09ca 0xc1c1c144cb87fe 0x139615f841689c3 0x1f6a0fdc1fb0435) (w 0x7a4110468d8172 0xc3416b46978122 0x107c3cd843085af 0x1b1e03a82168d8b)) (q (w 0x1b2e04887ad0fb5 0x18ba366c08b01e9 0x108a36ec5e5069a 0x2443d642e385c6) (w 0x10fa37ac0910dce 0xe04051470585ea 0x13fa036c06d00d2 0x23c10d438182f2)))) (q (q (q (w 0x13e627c85328e13 0xb2e06582cb04c9 0xf72299c36d08f9 0x9f43dc470b8186) (w 0x1c4e17783de8e1b 0x86238bc0950435 0x1ec2954219827a 0x171a118c231077a)) (q (w 0x754108452b812e 0xcec1c281228e37 0x1c8613e82648677 0x1ca61f7855d0671) (w 0x1cae318812f0c25 0x18f232ec65d033d 0x18a2396c62f05ea 0x17ba398c4a70946))) (q (q (w 0x165a2f7c08100ee 0xa242d74597825e 0x17a403c86148b5f 0x1dc2f945ef8bde) (w 0x4042f245f3825e 0x67428983348203 0x15462a884fc8a27 0x84a1d6c36d0759)) (q (w 0x5418046158102 0xac239ac19f0336 0x12c41eb473780c6 0xa242c243d788fa) (w 0xd243c484048b0b 0x19ac19987810ce2 0x14b415f855b0d06 0x1cdc12a86390a5e))))) (q (q (q (q (w 0x111c31782ef02be 0x18f4322805b07ae 0x42c284ad0956 0x121424181cf08ce) (w 0x11f425780a90512 0x13bc092803687af 0x165424d84170446 0x14b6207865f0cd6)) (q (w 0x9c435c80fd0f6d 0x8cc11a87cd0236 0x19542e0849b0446 0x15342c684050f02) (w 0x173c1dc858b001e 0xb64207865f076e 0x14e42468305056a 0x156419986dd0692))) (q (q (w 0x1914256863d0a5a 0x18bc31c82bf090a 0x12ac02d800105de 0x118216cc4a70c8e) (w 0x9bc13887cd08a6 0x163c2a783d70b4a 0xd5c1fe840507b6 0xd2416c85a90cfe)) (q (w 0x14b42ac85ad0666 0x12b431e800105de 0x12c4242840f0cbe 0x16c3178639057e) (w 0xb6625386470956 0x121433f82b70f49 0xff416c836d07b6 0x191425784b108ee)))) (q (q (q (w 0x191c256863d0956 0x1e1c1db8737094e 0x11dc16c836d07b6 0x129c32384af0962) (w 0x12ac32284ad0c7a 0x18c02f83ac85b3 0x12b431e836d0902 0xcce16c84a70c8e)) (q (w 0x4941ebc1ab0c1d 0xa8c33781b30376 0x1e042cd853f0a4e 0x18bc2fc82bf04e6) (w 0x13bc183844307d6 0x7a41ef83db0c32 0x12b431e84bf00c6 0xccc31c84ab0c8a))) (q (q (w 0x12040e7847d07fa 0xdcc16c84a70c8e 0x12b431e84a70c8e 0xb640f5862485b3) (w 0x11de03287ea8667 0x6ec09786570545 0xff420484770c1e 0x103c199847f0902)) (q (w 0x13bc30c8427097e 0xb6431284b304da 0x4bc28582a28667 0x57c0bc860f0376) (w 0x102c2518645088e 0x9b425a83330c8e 0xb6431284bf081e 0x1052199c4ef0c32))))))))) (q (q (q (q (q (q (q (q (w 0x19ac2ca849b08d2 0x66c38f846088d3 0x1914234850f0b5a 0x103c323840b0946) (w 0x11a60dd8427097e 0x10d41fe84470c89 0x1a0c2308415089a 0x73c10785230dfa)) (q (w 0x189425f815f04c6 0xccc277842705b2 0x10d630c812f0376 0x19bc20a84850e31) (w 0x19ac29085950936 0x10d40cd850f08ef 0x12fc0dd812f08d2 0x10d62778619084e))) (q (q (w 0x18f432380cb0fb1 0xe0432284a90946 0x189419984350c1e 0xdcc3b1433385b2) (w 0x128c204863d0c8e 0x48a21ac4330952 0x88410d8469829e 0x13fc02e827d0502)) (q (w 0x10d432281790fd6 0x40c336443583ca 0x5dc1cc44af8b9e 0x8dc37d85f08733) (w 0x40c30344b18446 0x173c048866d0a1f 0x1bec38b821b0be2 0x79420784350c1e)))) (q (q (q (w 0xb6431283330962 0x25425786068a5b 0x1db404385f10122 0x183c258852d0282) (w 0x18942078333086a 0x5dc353414185b2 0xcce0dd82a685b3 0x10d60f480b70435)) (q (w 0x18ba05bc05f016d 0xd7c26344af806a 0x131e14786068963 0xcd415f82f50c91) (w 0x55c0e6452d866e 0x17620e6c051009a 0x79c240452f845a 0x8ac39786868a9f))) (q (q (w 0x156e03387788ab3 0x14dc2d2c0010cf5 0x16b639280f48b53 0x66c0cf801502e1) (w 0x67400281348bb3 0x9c2e346558336 0x4f4362815b004f 0x2409946578d56)) (q (w 0x107c0a986c48cff 0x8bc11384d482a7 0x1aae05f82648d0f 0x195237dc0230b21) (w 0x1cca32ac4cd0a02 0xfc2c9471786e6 0x8c3e84719827a 0x1c9601d80f68e3f))))) (q (q (q (q (w 0x131221dc5a10875 0x1f7c27e472f8162 0xc1618284488e67 0x1312078c1c701e1) (w 0x1404266473780fa 0x1cfe2c784008e73 0x13f23a1c0010ba9 0x129c39e44fd8002)) (q (w 0x42c2473d8512 0x1d462d482a48e97 0x1d861178127041d 0x5f23b1c72f0999) (w 0x159a0bec28902ce 0xac268476588a2 0x17bc30147798062 0x1e1620382e28c07))) (q (q (w 0x11d2013c13d004d 0x49410e478787fe 0x1e26203878e843b 0x126c24f837d0915) (w 0xcfe177833e8917 0xa242fd802301f1 0x167c21f478f8a2a 0xa422eac3ff0baa)) (q (w 0xa243d94795806a 0x1e960f487ae8f3b 0x17d221ec71f0879 0x146c0ec45f5845a) (w 0x146e0d7860e83b3 0x6cc0118125032e 0x1eb60e182a88e3f 0x1dce04087730b05)))) (q (q (q (w 0x133213cc4f904f1 0x7240d644f9844a 0x19ce33985fc8f5f 0x17a611682370bd1) (w 0xe442f7807b0bcd 0x1ede01a80ea8f67 0x1ee60e58137035d 0xbfa3dec1bb0ba1)) (q (w 0x4bc36a47cf8626 0x1f4625486448dab 0xc2a3ebc22d0bc1 0x197420b430b8882) (w 0x494111821e882f 0x2b2220c19f0552 0x7406b40ad89ba 0xa1406a40d7850e))) (q (q (w 0x14440d0465d80de 0x14460dd852e8343 0x48a355c1e50d55 0x7542c247dd8476) (w 0x139609784e48b0b 0x48a3efc22d0c25 0x1fa61438285850a 0x1fc60d9802300a1)) (q (w 0xf4a3f9c35b0a85 0x1fe625480b305f6 0x132a0c5c18b0245 0x129c2c247fd825e) (w 0x200e253860c8b0b 0x1e2a2a5c4a90a95 0x1c1a3c5c2d10f96 0x12b4316467b8cf6)))))) (q (q (q (q (q (w 0xb841e347078c42 0x19ea1e3c3b1076a 0x21c0ed47cb884e 0x1a3e347819c83b7) (w 0x1eca402c0c70fb5 0xa2412c47b3840e 0x956144825484b3 0x17ea12bc28904ad)) (q (w 0xfcc24845fb8512 0xfd61fa87f88923 0x7ea332c05f0cc9 0x129425841fb83fe) (w 0x5f6255817c83ff 0x1b52258c2950ee5 0xa4c28846d58526 0x976144825c8a23))) (q (q (w 0x15622cbc2930b2d 0xfc429645598526 0x14b6145852e87e3 0x1cca079c3fb01e5) (w 0xfcc39443fb8512 0x1ca6203847c8a5f 0x1c6a30ac2950c29 0xa34354471b8512)) (q (w 0x1cce14987608d53 0x152a34ec2950d39 0xa5c07943f387e6 0x152e25185d481e7) (w 0x1b8a2eac2bf0c7d 0x14542fd46e3826e 0x18fe286863e8ec3 0x191a3b9c8030bfd)))) (q (q (q (w 0x19123fcc625094e 0x19b2401c6250956 0x6ec0cd466d846e 0x79c3aa875a901b) (w 0x1f6e08887da8eab 0x1dc2407c1130dbd 0x19c11047718076 0x1aae14186aa9023)) (q (w 0x2da08cc03b0231 0x16b2409c6650966 0x1a2a2d6c0c50506 0x99440ac15f04da) (w 0x142c153481784d6 0x1ac08a809e8a17 0x206e183817a9033 0xfb406b828501a9))) (q (q (w 0x3e035800d001e 0x5e440ec1e504d5 0x2086219876a903f 0x1a62411c3eb07b5) (w 0xd7c3c34825860e 0x1eb611a87ac8f0f 0x28e17082e50145 0xb9603180650905)) (q (w 0x1b02241c0950345 0x180a360c6a90376 0x2343b846038f66 0x17c408086068f67) (w 0x209e08885e48203 0x42e2f8810b0bc9 0x686000812f0341 0x4ae117812b0425))))) (q (q (q (q (w 0x8be31e87950c0d 0x1e562fc80ff0c0d 0x1b3e00086cf01cd 0x20a603580890141) (w 0xa8a415c2330999 0x17a4154482d8376 0xcce1468332905f 0x1efa418c1eb0b99)) (q (w 0x2fc3ec4833817e 0x20de1fe817a906b 0x20e6152826d09fd 0x182223bc22d08ed) (w 0x20d241dc12f0be6 0x41e7483d8506 0x3d408c80fa879f 0x437886008233))) (q (q (w 0x210632d8332907f 0x39a421c0950441 0x407540e78002 0xe7e000839e81d7) (w 0x3b2074c00101d1 0x41e840ed8002 0xf3600083cc87a3 0xe9a1d2c0010749)) (q (w 0x41d043a78002 0xf4e00083d28743 0xcda19ac0010669 0x419c43378002) (w 0x1ace00086b28673 0x1bc237cc0010df1 0x43b446f18002 0x150600085408ed3)))) (q (q (q (w 0x1a023bdc0010ef5 0x42eb46818002 0x19de00086768baf 0x972261c0010985) (w 0x43bf425d8002 0xfbe00083ee8eff 0x1e723c8c0010f21 0x42cc479d8002)) (q (w 0x1676000859c8b33 0x144a237c00108dd 0x429645138002 0x5f6000817c8a5b) (w 0x152a2e8c0010ba1 0x42a8454b8002 0x1b5600086d48aa3 0x14421fdc00107f5))) (q (q (w 0x43de45118002 0x161600085848f7b 0x1f2a347c0010d1d 0x433d47cb8002) (w 0x1a4e00086928cf7 0x1eda278c00109e1 0x2b433b40018002 0x1ede2bb8676815b)) (q (w 0xe92422c1ad0c1d 0x180c2fe48478ad6 0xfc431d45ef8bde 0x9c30743f185ea) (w 0x9e19982a50446 0x6ac17181750819 0x196c07446038392 0x196e0a4819a8c77))))))) (q (q (q (q (q (q (w 0x6400481490601 0x3ac074819f033a 0x260f9869b0a2a 0x114a00cc5bf02fd) (w 0x196c32a414982ce 0xaa400482a68603 0x145422040098a7e 0x9bc15144418a7e)) (q (w 0x594268811b044a 0x674093812d02c2 0xa2c29f8515033e 0x28428380528b7f) (w 0x196e34d84fc80a7 0xc9c224484981da 0x1ef614687bc8893 0xe32425c16704b9))) (q (q (w 0x9aa173c2e705c2 0xf4a1c6c1e500ba 0xba41a245738ae6 0x213609d876c868b) (w 0x213e252835f079d 0x12c2428c2390435 0xd7c1e948538156 0x144e014851290ab)) (q (w 0xe9a3d4c5a50f51 0x16dc2fc485786be 0xc743bb48598c4a 0x1bf42614445888a) (w 0x118e0e3846290b7 0xe9a0bac1750f5d 0xe7419c47af8ad6 0xcd242ec55d01da)))) (q (q (q (w 0x11cc3a143f187e2 0x217e01a80ec88e7 0x3a23a9c7530985 0x1ac069453d8a7a) (w 0x218e2d084c290c3 0x6ec35480350fd9 0x83c0f784ce8fdb 0x70429f8527054a)) (q (w 0x7be3d484fd038a 0x19da267c1791071 0xbd43a948658aba 0xbd41e947538952) (w 0x1874434c35f10cf 0x187e30f86170c26 0x181430588690c19 0x125c0ff46058c02))) (q (q (w 0x149c04081450e36 0x15d42da85690af2 0xd242a6414586be 0x211c33b41ff8696) (w 0x5e43ea4497857e 0x2b625280ac8aeb 0xa940df81c31055 0x15841cf41bf854e)) (q (w 0xd0c170874c8387 0x131c3a142e18682 0x182e431843e8af3 0x13f2306c4c70f51) (w 0x75412e474d8efa 0xe9c1bb83628efb 0x9bc08d4363874a 0x9c43b180e886ef))))) (q (q (q (q (w 0x1a6c03e82250452 0x13f437c87a90ba2 0x96413784cc8ec7 0x13e2415c0e50e6e) (w 0x20ac3bf85410e5e 0x13e627e84df0e1e 0x9c4114802d0066 0x14dc15382a90ec6)) (q (w 0x90c152472f8b4a 0x52e0a3814b041e 0x1a2e347824d0d15 0x92c129863b0d71) (w 0x181a125c0350d16 0x6ec1254253852a 0xfac385424b8512 0x45608a85288c77))) (q (q (w 0x1bc2294c3070c9d 0x1a82327c22b00ee 0x6b60bc81ad029a 0x1a2e14180bb04cd) (w 0x191c35cc4a50c79 0x2a40af868e8e17 0x1a3e25f881704c6 0x3a23b1c0bf01a1)) (q (w 0x1a3c054826d1082 0x1a3e0dd84bf102e 0x18aa405c80b0bad 0x18d431986310f0e) (w 0x17c2315c70b0c5a 0x1bcc321450f8a1e 0x18d615f88568c67 0x19da18ec31d0891)))) (q (q (q (w 0x5e42234449851a 0xa4632d82908de7 0x18f2278c28909e1 0x17436b465b895a) (w 0x13260a784c8902f 0x94e06e82531091 0x3e2415c07b0749 0x210602086b700ba)) (q (w 0x1b9a423c28d0c1d 0x211c303809107ee 0x31431048498dca 0x3ec42486070512) (w 0x194c42348578c0e 0x88442482890c42 0x188442b80c503ca 0x1b9430382891092))) (q (q (w 0x1b9630386e50122 0x1b9637280dd098d 0xed2424c5690bad 0x215e1688371012a) (w 0x2dc21a84c90441 0x1efc3ae818d03ce 0x132221ac54f00ca 0x11fa0c6c75d031a)) (q (w 0x10d2264c1e70966 0x1e54360454f8966 0x106c1a282230046 0xb64065860f0eaa) (w 0x1efc41986db0d62 0x10d410181230a9e 0x88410d814f024a 0xb943df420383ce)))))) (q (q (q (q (q (w 0x80e10182d98992 0x18bc101854f0cc9 0x6343df42038dca 0x6360f3821b0442) (w 0x10d60c7838908b1 0x116625f86eb0d51 0x191c251c4a30c89 0x153e332821a8993)) (q (w 0x632358c8130991 0x18f426486b10196 0x1e52358c6450952 0x208c3ca46e587d6) (w 0x1ac635888028dd7 0x18f23cfc2830f3d 0x8e40ed47d18fa2 0x614b800083b7))) (q (q (w 0x1a8a11cc0b90fb5 0x12a438242978526 0x40e081864e8d47 0x2032144c2890b6d) (w 0xa5436745b7851a 0x193e14686c0852b 0x142a360c4a90f0d 0x1c2c30f450b851a)) (q (w 0x5260c281488c3f 0x1102004c28f0011 0xa4c0d04441851a 0x6604a80188343) (w 0x17f204ac28f0fd9 0x1ec419a428f845a 0x132438b88028d9f 0x104620882c88e0b)))) (q (q (q (w 0x13243cb83d50f4d 0x7621eac7051006 0x1a7413a8013000a 0xa941fc85830c2a) (w 0x9d629f869b0a4e 0x1f42382c71f0c29 0x31c1d643d587aa 0x1e1e05785f88e2f)) (q (w 0xfc419b85d50c6d 0x191c319880a87e3 0x17aa2eac4c90c86 0x56440445eb846e) (w 0x2d431046378ffe 0x219a300c6010c5a 0xdc43cc462d816a 0x7660f681d88f2f))) (q (q (w 0x18423ccc65f0fc9 0x12b414847a7845a 0x1f6e26e80e88523 0x20622efc1c70bbd) (w 0x172441447e58112 0x1b8c0aa87b48fdb 0x12bc3034137826e 0x202e15f839e8dc7)) (q (w 0x1b5a406c0fd0d19 0xff42058475039e 0x204304481388ce 0x4242f248198c36) (w 0x12fc20b48338bf2 0x12fe32d8624882f 0x179a32dc1410c85 0x1ac3b14863846e))))) (q (q (q (q (w 0xdc442b85d28ec7 0x2042cb45d383d2 0x1c8c30e4857857e 0x1ede3db83f28e47) (w 0xafc433c3ff0f01 0x29410080a090d3 0x21ae0e783d48403 0xfea42ec4dd10b9)) (q (w 0x164069486d82ce 0xb041b1486f80c6 0x112442e85728583 0x131c25482f50af2) (w 0xd342314363806a 0x2bc13983fa88c7 0xc4418c8438815f 0x15ce0f488168623))) (q (q (w 0x17e240bc40705c9 0xffc3134871820e 0x138c30e48738c52 0x21d60b3829689c7) (w 0xb9e3e182e70569 0x5c219cc55d0671 0xe6c10941718a12 0x10142c786870cf6)) (q (w 0x149c2618683082a 0xbac15a439b89fa 0x7ac26442eb8fee 0x2d41e9450987aa) (w 0x216c232468786be 0x1ab635683a68f87 0xbf23fbc32d0405 0xbf618a81890aaa)))) (q (q (q (w 0x1f0a18ac66d0be1 0x5ea2aac1bb0cbe 0x1841ef466d8606 0x1c2c183838d04be) (w 0xe3633287f70992 0x102a40ec0cb1039 0x7ec09184b9109a 0x20740bb83dd0e06)) (q (w 0x13243858307071a 0x1fdc38580cb0fee 0xf521c6c7f903f7 0xe340f483731042) (w 0xe340fd84be871b 0x18402e874483f7 0x6cc0dd8844871b 0x1fde0dd87a88973))) (q (q (w 0xb941b986d908f9 0x208625987d88db3 0x1b1620f815b0d89 0x576176815d0861) (w 0x149c154870507f1 0x17c2176c53f0d36 0x18ba118c6190462 0x1a9a382c6450f6e)) (q (w 0x1d1438547b78506 0x132427e48458992 0x1be42d0843c8993 0xc6434f443d8986) (w 0xef61de882a8d3f 0x6a20fcc1f90dad 0xbbc3a4482b82be 0x5640a68420909b)))))))) (q (q (q (q (q (q (q (w 0x6460c8833a829b 0x1dfc3a882450a81 0x8640c882628843 0x11220c8c13d0356) (w 0x6ec2fd485b89ba 0xf74177824e90ef 0x93e41183eb06ae 0x1a0c265845d0aa1)) (q (w 0x2194248445d8986 0x126c14f846490cb 0xac6158864690f3 0x144a19bc55f066d) (w 0x1794317864b0e5a 0x144e30786dd0c8a 0x4432184270461 0x123e24786468463))) (q (q (w 0x157e38586ed07a9 0x191a325c7db0ced 0x12f432346ed8faa 0xb94410847e897b) (w 0x177c306470b83d6 0x56c05345df851e 0x19ea053c15d0862 0x10b41a58465053e)) (q (w 0x192a0adc5a50b56 0x1ec2f84431806a 0x2cc17b83d28c1b 0x7540cc874c85ef) (w 0x191a149c2930efa 0xdb4323464b8dd2 0x7760ee864686db 0x191a0f1c1e30c8d)))) (q (q (q (w 0x11f4323447f88fe 0x1206240864688fb 0x191a203c4070c8d 0x119c20641eb83d6) (w 0x12362468646881b 0x191a02dc05b0c8d 0xdc4323437386e6 0x11ee23d864686e3)) (q (w 0x191a0f3c1e70c8d 0x119c20541e983d2 0xdae1b586468817 0x191a374c75b0c8d) (w 0xd9c323474d8ed6 0x158e2b1864686cf 0x191a3adc7a10c8d 0x1f6432345bb8b76))) (q (q (w 0x14ce29986468ed7 0x191a353c6a70c8d 0x1e3432347a18f6a 0xeb61d686468f1b) (w 0x191a0f0c1e10c8d 0x1e2432340b7816e 0x1ca639486468f13 0x191a3dac4670ff1)) (q (w 0x119c3b947a58f4a 0xb9617286468ee7 0x191a3eac8350c8d 0x20c4323447788ee) (w 0x1d763ae86468fb3 0x187a301c4670c05 0xc84323461f88ce 0x1efe3df86468643))))) (q (q (q (q (w 0x191a302c4670c09 0x119c31542038406 0x6360c686468c57 0x191a2eac4670ba9) (w 0x20f432347178e2e 0x174e2e986468fb7 0x191a3cbc7970c8d 0x4dc32347558eaa)) (q (w 0x1ede3db8646826f 0x191a3fcc8170c8d 0x15d432342eb85d6 0x1d7e3af86468aeb) (w 0x21122b9c5730c8d 0xb64323481788ce 0x1b6636c864685b3 0x191a34bc6970c8d))) (q (q (w 0x119c26447858f0a 0x1326385864688cf 0x9c412a8181054d 0x8a41128209099a) (w 0x18f2104c4df0a7e 0x197c078425586be 0x191e05c883281e3 0x1c02385c3ff0d45)) (q (w 0x8b43a8482186da 0x130407e88318516 0x1e8a41ac4ff04da 0x5e432244b7896e) (w 0x9b441847a3906a 0x1ca418c06704ca 0x26c1c580cf040a 0x1a613283b100d2)))) (q (q (q (w 0x8b428e85371071 0x107c09281a70cde 0x1a40e781eb081a 0x1b9c145883102fe) (w 0x1e8c21984c101fa 0x1a6062809301f6 0x31426080fd1061 0xedc116867a80e7)) (q (w 0x1cc212828b0762 0x1db2034c09300d2 0x3ec30c81e50ca6 0x1a606280690126) (w 0x15d43fa84b70d71 0x1a603480c50a12 0x10ea039c0c7070d 0x189a04dc4c307fe))) (q (q (w 0x132a067c6290b3a 0x1ff43084205884e 0x15021c3c6290c4e 0x754425438b83aa) (w 0x10ee01980ec883f 0x1a12182c4550609 0xec0d744b79092 0x1202265c1390396)) (q (w 0xd5c23e4653839e 0x1a16242849a8cdf 0x18f23d1c4ef10b1 0x19fc10747878f0e) (w 0xa4c129467f8422 0x20c643885f08527 0xac4172805f0759 0x194e2428652906b)))))) (q (q (q (q (q (w 0xd6e1ad837f08dd 0x20f6132805901a9 0x21160a9804105c5 0x464169833b0145) (w 0x17c02c870d029a 0x1fd40d5868b0082 0x10340bc86a10fd6 0x10630780c5108a)) (q (w 0x1c9a051c70d09fd 0x31405181a70e1a 0x10630780410272 0x11ca051c22d0549) (w 0x14fc151411986be 0x1ae425b414d89fa 0x3f411186ca8357 0x16a40dd85d1105a))) (q (q (w 0xcee3d7867685a7 0x1fda239c0230689 0x73c23f44b7851e 0xeac1e085c28b53) (w 0xe2e3da838a8757 0x1ea22e1c4ef0d39 0x1094342468b8416 0x1fe41b987448d0b)) (q (w 0x1f1428386ba8f5f 0x1aee065881e8a0f 0x2ce01680b301d1 0x21260e381050f51) (w 0x50e35081ad0285 0xc1625183050d71 0x6b41ec87ef0245 0x1d425e46a182f2)))) (q (q (q (w 0xda61b487c890b3 0x85430a801303b1 0x1a6c293858307f2 0x41e08382888f93) (w 0xc8423fc68508fd 0x73c09283d5080e 0x148433582110426 0xf5403183ac8d0b)) (q (w 0x193417548718fa2 0x1c7243dc4070ebe 0x12fa38ec2b505d6 0x21c4203887b0f2e) (w 0x18f4057862490e3 0x16425980d90bf2 0xdc43cb80210e52 0x158c191831f05ca))) (q (q (w 0x1c74077845502be 0x21c4203836710f6 0x2be3ef87f68043 0x8fa06cc5110c31) (w 0x129408c42e580ea 0xc40cb87c88233 0xa3437c84fd0f52 0x24407c428d8102)) (q (w 0xfde1fb84c6863f 0x131c04884c701f6 0x19e4048876c88ab 0xfdc13544a5898e) (w 0x12921fbc67903ca 0x211c22a83f7034e 0x1ca20d3c28b0c32 0x1e442a1428b891e))))) (q (q (q (q (w 0x14bc1e683d30026 0xd7c1dd83b90ece 0x69c33b43cd834e 0x11560d384fc87ef) (w 0x69c10886d301cd 0xdc4219874c891f 0xba617485c4894b 0x1642263c1950ead)) (q (w 0x10241738689064a 0x174158875f097a 0xe9a158c06500c6 0xb9e0d3859d041a) (w 0x1a5a27ec1a7109d 0x24c0104563827a 0x44608887248b23 0x67a250c0fd0941))) (q (q (w 0x69c0ce419f834e 0x66e0d3819a833b 0xa9a154c1a70551 0x69c15142a7834e) (w 0x39e0d380e68547 0x3a2075c1a701d5 0x69c07640e9834e 0x8460d3821081db)) (q (w 0xa92109c1a70425 0x69c10742a5834e 0x8560d38214841f 0x15022e2c1a70df1) (w 0x69c3bd4541834e 0x16960d385a48cef 0x175a33cc1a70d01 0x69c3a145d7834e)))) (q (q (q (w 0x130e0d384c28d03 0xfba344c1a70efd 0x69c2ed43ef834e 0x16760d3859c8bb7) (w 0x1762237c1a708dd 0x69c39a45d9834e 0x14be0d3852e8d2f 0x152a2e8c1a70ba1)) (q (w 0x69c2a8454b834e 0x1b4e0d387ca8aa3 0x19ea32ac1a70ca9 0x69c26d467b834e) (w 0x1a4e0d3869289b7 0x20e237cc1a7105d 0x69c1e7471d834e 0x4ae0d3812a879f))) (q (q (w 0x9a180c1a70601 0x69c3d44027834e 0x7be0d381ee8e53 0x1eb227cc1a709f1) (w 0x69c0df4735834e 0x125e0d38496837f 0x52a397c1a70e5d 0x69c056414b834e)) (q (w 0x182e0d3860a815b 0x133a3a1c1a70ea5 0x69c13a44cf834e 0x17560d385d484eb) (w 0xa423a6c1a70ea1 0x69c42e4291834e 0x1c8e0d387228ea3 0x1c122aac1a70aa9))))))) (q (q (q (q (q (q (w 0x69c3fb4705834e 0x1d5e0d387c28ea7 0x10f2176c1a705d9 0x69c1cd443d834e) (w 0x14d60d385348737 0x1172289c1a70a25 0x69c218445d834e 0x8260d382088863)) (q (w 0x1082118c1a70461 0x69c4324421834e 0x1d9e0d3882c8ebf 0x56a233c1a708cd) (w 0x69c25b415b834e 0xb4e0d382d2896f 0xcea051c1a70145 0x69c1c5433b834e))) (q (q (w 0x1db60d3885e8717 0x26a21dc1a70875 0x69c2d9409b834e 0x33e0d380ce8b67) (w 0x19fa0a6c1a70299 0x69c1ad467f834e 0x1a2e0d3868a86b7 0x2122059c1a70165)) (q (w 0x69c29e477b834e 0x1dfe0d387a28a7b 0x6aa3d1c1a70f91 0x69c34241ab834e) (w 0x2be0d380ae8d0b 0x6ba08cc1a70231 0x15020d3c60f0366 0x6aa329c6790ca6)))) (q (q (q (w 0x1a402041ab8792 0x1eb634d84548f53 0x3a415382490339 0x115426e853f0a2a) (w 0x2ac1fd44498892 0xa940e387d68f87 0x115429f85d10f93 0x1f5e28a84548f97)) (q (w 0x16923fbc06501a5 0x1bfc331482d8d72 0x6140b646ff8da6 0xbd425486a30872) (w 0x6e4014819c82db 0x6e60f3854e830b 0x8b424e846d0421 0x964111871483cf))) (q (q (w 0x12143374259854a 0x5aa236c6711016 0x9bc388416b85f2 0x127600a816e85f3) (w 0xa1e00e828701b5 0x137c38d829b04ad 0x7542eb84550a42 0x26e22e809a84af)) (q (w 0xce615f833907ed 0x1ca2039c09300e5 0x7e42e3445d8446 0x1cf434880a283f3) (w 0x1d413686b28953 0x19be218860e8a9f 0x188a004c00908a9 0x1c415a41c98392))))) (q (q (q (q (w 0x1a46120838a80e3 0x48a351c7790235 0x1542143c06b050e 0xeac3e245518022) (w 0xb3c15a43ab847e 0x18943b08454859f 0x183a38ac6451006 0x5540c547618b26)) (q (w 0x1baa0c5c1af0362 0x6be3ca836f0182 0x3e23bcc0fd023a 0x1912417c08d01fa) (w 0x2a425e87f910da 0x161416986189073 0x9cc417803d1072 0x183c31280a90bf2))) (q (q (w 0x20c404688330ee2 0x20c404680fd01ea 0x20be34a834085a7 0x1a42169c4a105a5) (w 0x2182250c5850536 0x3a192c3250652 0xea4348c82900ca 0x143c311879501fa)) (q (w 0xd1c3af43a985a6 0xadc31787790c7a 0x106c43782209053 0xc9c4148645088a) (w 0xec43a785c90652 0x143c07e808f0752 0xb5416987790f2a 0x194192408f85be)))) (q (q (q (w 0x1df405483248443 0x101c1aa831d02be 0x191431280fd088a 0xd1c15b86190ebe) (w 0xb7c16a863d0c5e 0x1de4169850f0f2a 0xc741938354863b 0xed2047c2df011e)) (q (w 0x17243ca80fd0442 0x143c04780890a1e 0x714266422185a6 0x88404483b285bf) (w 0x23e169850f011e 0x4941df82db0cc5 0x57c3e681a90ae2 0x1d2c1fd867b03e2))) (q (q (w 0xfc0d9829d053e 0x197c307846510f2 0x16ac2e085950aaa 0x181c05a85a50bae) (w 0x17241ba87c50c86 0x18f404c83510d2a 0xe4428786230c4a 0x23c1a382d30ef2)) (q (w 0xf3c1ab8660811f 0x88c38484ee8353 0xc7601f860e8443 0x8840a687670972) (w 0x1d2c1fd81cf02be 0xd3a110c5a50a6e 0x1b4c18c82dd06f6 0xa7414d846508c2)))))) (q (q (q (q (q (w 0x12c196865f0442 0x2d40d485a50b56 0x189430386430c46 0x6a616987790c7a) (w 0x165432288670ba5 0xff43c042218bae 0xadc110830302f6 0xf0c1e082b50f06)) (q (w 0x6a432185d70b2a 0x57c1fe80ee8443 0x8c15b81a10832 0x175c2ca86670fa6) (w 0x1fc42d940ef825e 0x4bc077864510ea 0x115428a82210c32 0x190c31280fd0c1e))) (q (q (w 0xf0c1e082b5003e 0x6a43ca808f0c46 0xa1440340ef85a6 0x144170800d0392) (w 0x3f4077803f009a 0xf0c1e082b5003e 0x6a43ca808f0c46 0xfb4069404d85a6)) (q (w 0x7c026806b00ca 0xf041e18795056a 0xb4c31180fd0352 0x143a026c2d30a1e) (w 0x13542a6405185a6 0x11c4244848701df 0x126430c81d50856 0x11443c082b70576)))) (q (q (q (w 0x175c2ca83ff089e 0xb5434883ae8343 0x3f43bb82af0112 0x10e20d4c6230f2a) (w 0x6861ff82f50342 0xdf41df84fb0add 0xd241a586d30936 0x1134286845f053e)) (q (w 0x109c0d086450352 0x18f420580990722 0x167c41685c10b56 0x18bc321857902d2) (w 0xb4c02680510c4a 0x1fdc0bf40998ef2 0xfb400f808900d6 0x188c04c83c30b92))) (q (q (w 0x13416980fd0f2a 0x22425e409980a2 0x13602680510132 0xd82028c3c30229) (w 0xf441e9843906f2 0xfdc2bc85770b3e 0xc3c17a832b089a 0x2a420787f90c8a)) (q (w 0x73204cc62f0c7a 0x161430c86d70092 0x12613680fd0326 0x18620c9c6e30a5d) (w 0x64c30786d70b0a 0x264024832b05de 0x18f41da862f056e 0x18c3c9826d0c4a))))) (q (q (q (q (w 0x34c06d80a900ca 0x14415a83ed003e 0xb4c3bc80fd0722 0x13437b8089011e) (w 0x1e54169862300d6 0x126169850f05a6 0x12425f80fd0239 0x1340d784be809b)) (q (w 0x9ec06840498092 0x9fc3b1404d80de 0x143c02480fd003a 0x14a00ec6230f2a) (w 0x48c00687e502aa 0x224035804d01a6 0x143c02480fd017e 0x13600e86230f2a))) (q (q (w 0xad409181df06d1 0x2240358115001a 0x7c2e487ed017e 0x1e54311801d009a) (w 0x7602480fd0a1e 0x12400e80fd0981 0x7e1158212803b 0xed2004c1bb0011)) (q (w 0x175a024c3b30da2 0x183a026c39b09b2 0x152416440519082 0x1d443840538a32) (w 0x14003859c80df 0x2660b9860e811f 0x183a068c3d90c1d 0x9c418040d3835a)))) (q (q (q (w 0x456350860e81b7 0x14842b481e70741 0x133c307411d8cd6 0x5ce328863c82ab) (w 0xfdc26e86190b06 0x187a0c9c6390d72 0x6cc15341a18b06 0x62e0c585c68353)) (q (w 0x1eaa0d6c0810d11 0xdcc0f480870182 0x7263e482a6835f 0x67a0e6c7390cfd) (w 0x7e40c541e78376 0x8dc083418b827a 0x1d4011818a820f 0xfdc26e868901d2))) (q (q (w 0x204010863883f3 0x8c172422180ea 0x13f43e7885484f7 0xac018823f0c72) (w 0xa442bb80750046 0x8fe05a83ef09e2 0x9ee278827b0521 0x6fc39a827106ed)) (q (w 0x7e20dfc4c509a2 0x9fe05a866f016a 0xa1621881f90c1d 0x189431e80b50c5e) (w 0x71427c42a78d72 0x1f4148852d005a 0x754254848f04e2 0x2d4317861909de)))))))))) (q (q (q (q (q (w 0x18f415386b90c4a 0xabe2218640854f 0x9c4164c1670601 0xccc0dd823f0466) (w 0x14fc28a860f0d52 0x1ae4207845503f2 0xa9c05a8207065a 0x189211fc63d0c4a)) (q (w 0x8fc153819304f6 0x1d410e41938c7a 0x183c371876d033e 0xa7c3a581cf0432) (w 0x145406e82230536 0xcea10cc4550d36 0x204c1ad80750572 0x7431c865707fa))) (q (q (w 0x134c39f8474843b 0x1d9c0ce807f0486 0x183c37181bb0eda 0x103c06e8219043a) (w 0x1a6c28a853f0c72 0x128210ec01d08aa 0xbc410e86190102 0x5a41e9862d05ee)) (q (w 0xfdc2bc84fd0aee 0x189431e817306be 0x18e435c80dd0c5e 0x131210ec193003a) (w 0x3b42bd8007002e 0xd6c03a83e10676 0x1a6c32b83fd1026 0x15dc1e9831308aa)))) (q (q (q (w 0x2d427e835f07ee 0x1c1dc8052847f 0xcec0d580ed05b6 0xc4c22a869b0eda) (w 0xd7c1fb857707a6 0xa6c2a0405389fa 0xbfa13dc1d50b0a 0x1fc2fd819d0036)) (q (w 0x183c0dd805301c6 0x5a41e9823f0626 0x15e427e85150aee 0x103c06e845507ee) (w 0x7431c835f01fe 0x1ab200dc625065a 0x183c177856b007e 0x1c6c14983d30a4a))) (q (q (w 0x18642778081028a 0x188c0b9835f0036 0x1ae406e86250c7a 0x8740c9801d0c72) (w 0xa4401183aa8037 0x5160c5860e80a7 0x9fa0c5c4070cad 0x1a8a0c9c625095a)) (q (w 0x876119823504e2 0x7e430787530f7a 0x188430087070522 0x64e31e80dd0326) (w 0x1cdc138826f05bd 0x13bc30c874d0e52 0x12b414884f1005a 0x18f431781930c4a))))) (q (q (q (q (w 0x8fe0fd81f88327 0x1ef40dd821d0891 0x2d411f860f0ea6 0x8760c981fb0c4a) (w 0x183c3a981bb0591 0x87610e863c847f 0x13ba13fc03f05d1 0x19ac23f4293843a)) (q (w 0x49427581cf0642 0x88414a83c50962 0x18e405a84070c32 0x101c312878b0526) (w 0xa4e10e81930036 0x1792029c0530bd1 0x1d4c307827f0ef6 0x13c2029c2d100a6))) (q (q (w 0x14c31c86190102 0xa4c23c821d0326 0x1e12029c63d0c4a 0x14540cf8193824a) (w 0x183c0dd803508aa 0x87600e818b0c5e 0x4f413fc0230b25 0xd8c316860f0ea2)) (q (w 0x374317864505ea 0x15dc05a801d0c72 0x12b410e84ad07ee 0x18f4029801b0c4a) (w 0x149c0c98614816b 0x6c25f84ef08aa 0x14c00e86390c32 0xf84201831a8327)))) (q (q (w 0x134c1bc858d0b02 0x10ec316802d09a2 0x5cc322870504a6 0x1e54066862f0c4a) (w 0x1a6c31c86190102 0x167c1fb857708aa 0x7406e84790af2 0x2d40c9801b081e)) (w 0x5ac63d00a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10551893420373096783894),(4,549464995210190862),(7,5903665253401217867913),(8,126456051392551),(12,1035946125621125294),(13,1040451373173202975),(14,1761313),(15,1396146123604959254),(16,1058472920454709362),(19,1441278886632980512),(27,12349530278),(28,2877899249878648832006),(32,69823362131476081516896302),(36,968387732626915470),(38,2474736254014832464897840439984166),(40,113810192195630),(41,1040451373172523039),(42,7969822190145161584776),(45,134704066871402),(52,118210050777247),(54,64382089098023535004270728),(55,1040449719677894679),(56,918844285683703957),(57,127008291610783),(71,517972787932028935),(74,2914837791066583990303),(76,102815948431406),(77,36876480731324931157344294),(78,14161477815),(81,175925887426592),(83,8597155625830064529556),(86,4243160982113554243598),(87,7600878280575960866848),(89,10551947481160811274251),(90,1040451374515961887),(91,16375799922),(103,70730646787462470421659686),(104,842268248410013742),(105,1058448728111824942),(107,8117346603139205382289),(108,100063745794080),(109,50180425797706665224329715836525076522),(115,1288047087694594070),(116,1288047087694594062),(117,1288047087694561294),(118,1288046537603203086),(119,3099395317540793450536),(120,202325575196689),(121,4501361364196363853846),(128,86871620321313),(129,247724369865023502),(131,175925820104729),(133,10201727009),(136,788217356501598353),(138,1058448727105191982),(140,522480784801194034),(141,222104838832168),(142,15532676472404940611606),(143,120410080534685),(149,1396172513025007638),(155,8670811988390866919538),(159,1040455772025569327),(160,1007719),(161,8671005645374336917646),(162,1040432129304018990),(164,13429720619805338624043),(165,792375319070627035314632597536),(166,67074236284976),(169,1040455770481934478),(170,11806974655894640771104),(173,549487538353020961),(174,1908873),(177,3947837444795876573190),(180,3416435),(181,109412288162616966941990923),(182,7342497225312352008643822783381510),(183,32038452888361113923944458),(184,14905446625006609326090),(185,119859249930267),(186,1058442131310518414),(189,1058470170803519662),(190,481918149437308975),(191,1035946125889749142),(194,1360130521329647633),(195,111225086578211405045563464),(197,1058472918307430514),(198,842273745968218226),(199,130307833036971),(200,8523238035801391882410),(205,1360113478899417126),(206,1360113478899417102),(207,1360113478899384334),(208,470998320466051795553780915749505871372314),(209,1035948325248549014),(211,91268994965550),(212,175933739204640),(213,517963990832963606),(214,4501397397391429328922),(215,986388934245425266),(219,202317387653161),(220,846779546632380530),(222,202324166148144),(223,11806181937145454870534),(225,6936809416135599331503817682403334),(228,1441251945980854304),(230,6287799533827022899667315317899304),(235,4206100871776381009960),(236,4206118888923669282822),(237,12282405017),(238,100617462112370),(240,124257364779122),(241,12148170866),(243,166029410222094),(244,12282388594),(245,12550824050),(247,36876443617134564010672160),(250,13873626945170107465812),(252,69822218379272819682041882),(253,13893034107),(254,16443400371),(255,224306009874511),(256,7969808679346279465096),(257,102816619053134),(258,1612351895698726950),(260,1072173342002614473207792746519),(263,1396146674501828646),(264,1396146674501828630),(265,1396146674501730326),(266,1396146124410372118),(268,38385637007790727605003496164688125978),(272,8671010108833265868823),(279,86446239594474299149639712),(280,1035927980054601775),(284,100615985537169),(286,101717040857255),(287,50181886282241321707481494858183835680),(293,4538254858941859364895),(295,61484137579594074254026127533993844763),(297,4501253269008811212814),(298,119854485659731),(299,36876480515125760428875798),(300,53175488961148411875201283828660568090),(301,120407261962393),(302,549471593488007194),(314,8782565635006407011434389515264029),(316,2250764014361208225820),(317,36876480515125759824838678),(319,1053944579131490319),(322,69822218140558399931408410),(323,66497561663363848913232017),(324,1441184320109936669),(325,1058472920119418994),(326,2474736248270737509586795371954207),(327,100066161795102),(328,409860003831472142),(330,16926990787607296603275286),(331,11142297321521979711530),(336,102815008759950),(337,175925887434800),(338,175925887434784),(340,175925618933792),(342,220457719136328),(343,71032915320550245952512142),(344,8486488680432690905202),(345,14564376781),(348,3210111814629971255306),(352,846853145309220564802562342919),(355,25995004526041467670028294),(356,50180527311265766704083018114509692972),(357,120410080772283),(359,1040449725651321031),(363,70730646931632093518160014),(364,124257364795506),(369,1040455773099507878),(371,6936868843000473018281953585455155),(373,1058472920589369458),(374,15975272211790069760031),(380,2250768513562520403974),(382,269898132273184108093777444874),(386,112711351361651),(388,8670987648019868377263),(389,130305953980587),(390,1053962173465305230),(392,13355992207350703988813),(394,684603774115110944),(397,13355992207350704087117),(398,113809185431598),(399,100616052662414),(400,1058473471284396146),(409,175925887361056),(410,1504246261309063182),(411,1945599024791339022),(412,4501469472580807770126),(413,549486988798509078),(415,936862535235256395),(418,1053962173465280654),(423,3099417838839076028432),(429,4501523521824589799509),(435,124259244089458),(437,1017933926604423282),(438,120410953375858),(440,14430134386),(441,14698569842),(448,129205234262191),(449,986402131404865678),(450,101716571013289),(451,7261682063565781206096727329161263),(452,12550774954),(453,6862706741816452374550),(454,129207314800791),(455,73752592536779443454320793),(459,100616455323807),(460,129207784399021),(463,1540279456911474758),(464,1540279456911474710),(465,129207784300717),(466,1540279456911376406),(467,1540278906820018198),(470,986406526230118514),(478,1540278906014588953),(483,968390482211307670),(486,57495885444597360721666251019245895686),(487,549489738181656602),(488,12765696388745191309338),(489,12765696388194831515674),(490,15704932475),(491,96768433111086),(497,14832853192),(498,121510733349021),(499,129207314784410),(500,8560329705972183711912),(502,14832697501),(504,827014676889565655717609332750),(505,12765628834750780792858),(506,12765628834200420605963),(507,3506298),(508,10551929453568162258958),(509,549472143847800858),(515,129208120270962),(517,15436898419),(518,15705333875),(520,98531328466168114862940166),(523,304564685535858085533243981838),(526,513468638280368134),(527,36876480731300742438445082),(528,36874414466278705405878294),(536,4501361364196363853850),(538,130307833036987),(541,10551893411576601034759),(542,4219253741612034072489199617171478),(544,130872972157180921396854798),(554,3539066),(556,37176535236211573042495520),(558,101713013243936),(561,202317387915281),(563,28992946291),(564,101716906573991),(566,931034281038624805823571484751),(567,549502933931933778),(569,1053962173465280527),(571,15532671977602480005158),(572,128657491705979),(573,134704335839346),(574,134155586912370),(576,134154512908402),(577,1035948325248549047),(581,13873626945170107203636),(582,16443416690),(584,12322906976431257542726),(587,4501469473131100495894),(590,32038452888361113923944463),(593,15704481907),(594,1058464123825045618),(599,113252852031503),(603,6715326478644764999710),(607,14631256187),(609,3473530),(610,26105430022),(611,1035928531555762223),(612,15168135282),(613,1040427732532715665),(614,213308745809960),(616,27179171846),(617,27447607302),(618,224853617901608),(619,8486434619096563007647),(621,468418345470132256),(622,3514655),(623,3547451),(624,1058466322848104590),(625,8634112154473641828406),(626,108202698242195238399959087),(627,1053962723153674399),(628,3837386686476415598630),(631,1491001),(632,409860003831472150),(635,218256548134952),(636,20271923734073286491629319845203492870),(638,517964540790104090),(639,12617998506),(640,3186983),(642,164380478373928),(643,1040453024387555530),(644,15705006203),(645,2213825487468602114080),(646,202317388111920),(647,10604445729),(648,67073900666912),(649,8634058124476212707370),(650,3547439),(651,968374535870169230),(652,213310893555784),(653,96768164479022),(654,3383607),(655,202317388111919),(656,3449143),(659,3547447),(660,1058466322848489614),(661,8523364137141049614495),(662,67073900675104),(663,4243161007954963513358),(664,13208332681418425950255),(665,1099002568590942322),(666,36874451373273804087492634),(669,120409073991837),(670,2066251526631850197006),(671,3547457),(672,549469944556175382),(673,378344154972897286),(674,3187043),(675,218258695880776),(677,517972787932512298),(679,6973549329796370259982),(680,8486321996112006078506),(683,206715166064665),(684,2029367053930090143766),(685,14497276083),(686,3514703),(687,1040451374784331899),(688,27506272503542194532073478),(689,1040432130981879922),(691,13355929156955920621615),(692,3449175),(693,3514711),(697,1040432130981847154),(698,1058448728514576498),(699,3514715),(700,27918581882),(705,10551929453568162258970),(706,517946946456313882),(707,3252597),(708,3285347),(709,222657078026316),(712,1058472920454783090),(714,3449191),(715,31435871654542306642878486),(716,1616849446132883526),(719,3416427),(720,3481963),(722,3383418),(724,134155586125875),(726,102815075917981),(727,11437499272096421175334),(728,120410617741466),(729,11142315338119445266446),(730,3449203),(731,166029410254886),(733,120960977182834),(735,15975146110450277933070),(737,11437801028664550637599),(738,549456748805799950),(740,119311441690777),(741,10201276503),(742,1053945129088696474),(743,14362542169),(744,67074236219424),(746,1053968764360261670),(747,3440762),(748,747805852612901954708832616486),(749,4243215057748501389391),(750,86441553801710807428620317),(751,6715326490744426070046),(756,12215058489),(757,102264782405689),(759,963870386419859479),(761,69518842685763405895426071),(762,100066027577372),(765,11142315338119512449038),(769,571992983282041853086264336499),(770,57493857441348988631825441946956185626),(773,549497984988561450),(774,83568722632727),(778,11437373169657520111647),(785,10604380193),(789,7505070978810781986970028349177906),(790,856691383370994500845236084767),(793,128658296430691),(794,103367400792108542871592982),(795,1040455770481967273),(797,120410080764061),(799,13577839586018541125680),(803,87421577461793),(805,1062978720179241074),(806,129207784661197),(807,252227420206399502),(809,63473107048780756593074198),(810,6125540256393235927987932551790632),(811,127008761110703),(812,3383583),(813,1884283),(814,8117382631936224346265),(815,1884265),(817,196819494158374),(818,12617998487),(819,1058459725644046478),(820,100615985512590),(822,8670987641972487307438),(824,206715971493976),(825,7600878300365559554063),(826,14832853020),(827,549486986986405913),(828,67077994643512),(829,67077189337144),(830,3088695),(832,3407994),(833,3481959),(834,127247965464207204538572822),(835,856691383666142408773032435743),(836,549456748805832726),(837,4501253278355532546071),(838,100616052662429),(839,56523849661842749355450382),(841,67077122162736),(842,116562259992721),(843,747734221765796391423100370950),(844,1035945575932575886),(845,3547423),(846,11437373169657520209951),(847,4021867634162894471208),(850,1040449725517127830),(851,846779546565165170),(852,175925618925600),(853,12550856861),(855,10738720910),(856,15704973435),(857,2213825479221526577166),(858,102816283861146),(859,932341340871843994),(860,14630740083),(861,1058466321506164911),(862,120410416455834),(863,3481903),(864,111829881547431942942285874),(865,113810124955694),(866,127008761127078),(867,828762948696850455),(868,113812741644303),(869,101167351988383),(870,824246703410593945),(871,100953423491586954449510414),(873,67077122228280),(874,4501469454986541129742),(875,1040432131183337622),(876,15168397426),(877,103366643802285),(878,13825605713),(879,102815075917977),(880,1044962121573064870),(881,113260301246479),(882,121510733004833),(883,932341340804694166),(884,842273746773524594),(885,986403777719517217),(886,102815746965618),(887,968388282987126926),(888,2066251526631850164238),(889,1062978719843836079),(890,932346290217803935),(892,1441251946517626912),(893,1058466322915647503),(894,3481969),(895,108206793631068027470938150),(896,1053962723422486682),(897,103366643867802),(898,8634004035095692533786),(901,109412029908202684592807978),(902,12685107368),(903,17833685210871661313736710),(904,234211372563513350),(905,120410617364555),(906,1053944570607689742),(907,986406526565662834),(908,70730683775565250262589585),(909,11437499272096421175318),(910,1441254696504721440),(911,3288653839),(912,102816485359770),(913,11806970149549589790752),(914,788217906391629969),(915,846779544954421390),(916,67073967783968),(917,8486430115490425069607),(918,119860592730187),(919,36875152349552453743804447),(920,128655343706227),(921,1396146124410445865),(923,1751930493697449994),(925,96218677321870),(926,11585073225236054728730),(928,986391134678106271),(929,486447589735653418),(930,1058466323049865370),(931,129207382008015),(932,14765744330),(933,549472143847866394),(934,67074236284960),(937,67073967775776),(938,8486344547653704138866),(939,67077189271600),(940,1035928531287408799),(941,16376414322),(942,842273747041992818),(944,1053944578527313966),(946,13355924648405873582125),(947,175925887434799),(948,16926990841650492131688462),(949,103366643630194),(950,10551893420373029634070),(951,129207784562893),(952,788217356233130129),(953,837756400364838942),(954,87421510402081),(957,67073967644689),(958,4501523500381562552346),(959,1441254147555033120),(960,196819494387782),(962,8671010163818981802098),(963,119857236893723),(964,1058472918307479666),(965,127008761372879),(966,124256962101362),(967,1072104436920664117441204715567),(968,1504253408134668358),(969,127008023109787),(970,10604478497),(971,124259243876466),(972,206723622551668),(973,127008761258150),(974,27716902971),(975,120409074057373),(976,842274297670320242),(977,71946777681972486200700469567958466566),(978,124259512279154),(979,102266795671609),(980,69822365953252905672663086),(982,2351226),(983,1058472920723611762),(984,120960977158219),(985,968370137823649937),(986,12483256435),(987,842273747042017394),(988,824254950418817166),(989,205062408601640),(990,67074236211232),(991,846779546565034098),(992,986391685037899935),(993,4501275802401184669725),(994,127008090284239),(995,1062970472500002995),(997,819734305206403104),(998,27447951409),(1000,15705260155),(1002,103366643654770),(1003,2482298),(1004,1053945128820097138),(1005,12550643826),(1006,833266548458487961),(1007,113261912113209),(1008,824246703410585742),(1009,932333094467453073),(1011,87971601817753),(1012,12684951709),(1013,1058448728716075162),(1015,102816485294234),(1017,34759827421229969580310534),(1018,1058449279075868826),(1020,129208119681138),(1021,3911061066183834984454),(1022,108203104088588605979025455),(1023,1044962122311000233),(1024,188573224206392),(1025,15704998011),(1026,120408805474463),(1028,1040428282691272873),(1029,12618036865563303231567),(1030,100615985537057),(1031,102815008759953),(1032,116010759012502),(1033,916144242363741077015062536274),(1034,6973639401789924311054),(1035,945869731537051763),(1036,8486322015906839584791),(1037,8670987648569691291822),(1038,120409074098346),(1039,1058448729051619482),(1040,8634062633025789968498),(1041,120410617389210),(1042,8671005662968670707854),(1043,88521357631504),(1045,792729752825872427),(1047,954876934013198478),(1048,10470228001),(1049,10470162465),(1050,124259512541298),(1051,1058456975590146147),(1053,69519064483545852848431127),(1054,8117414171977224265882),(1055,510079051633395754579089604622),(1057,118209782366374),(1058,8523413693229088161951),(1061,4501487471584208085018),(1062,14765744203),(1064,824258249557745814),(1065,215419400557778545337688121373),(1066,104576584920183399508426778),(1067,257522661221303457866307723295),(1068,1035946125620559895),(1069,19261243439),(1073,86871619608606),(1076,13208386729563971575887),(1077,15704481843),(1078,4501487472134567878682),(1080,1040449721489907826),(1081,8634112156672665083962),(1082,91277847448039477437923375),(1083,1360145915297783822),(1084,13873608931871109546017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc843cd8071014d 0x192a038c2eb080e 0x16dc091815f08ae 0x29e3c481250276) (w 0x115428a866d00e2 0x101c0c5850f0c1e 0x6c06e879501fa 0x4ee05a81fb00a6)) (q (w 0x113c1dd83b9069d 0x10bc0db867b0eae 0xa6c138826f03ae 0x183c0dd884b10da) (w 0x19142d285ab0e32 0x18e4312862302e6 0x41400d80dd003a 0x7ec103832d00a6))) (q (q (w 0x1c209dc13b016a 0x149c3338615024a 0x20412984550046 0x12fc311817309de) (w 0x3743ca80fd0a1e 0x4ec30c80b50036 0x6e029801d0c72 0xac09382710e1d)) (q (w 0x1413f860f0ece 0x14fc2938615024a 0x13bc12984550a82 0x1864040862502e6) (w 0x6c23c801d0c72 0x195a00dc0530276 0x8c01a860f055e 0x1c632b860e80a7)))) (q (q (q (w 0x11d402983fd0012 0x208c1f5835707ba 0x9cc05482450bf2 0x14dc2538027050a) (w 0x7140e640538f3a 0x1cbc05ac27104de 0x13bc0ea85110146 0x149c0b480530c32)) (q (w 0x1e7422a85790a6e 0x37431284a70c5e 0x160a029c01b081e 0x14e427580a3049a) (w 0xb401984f88277 0x1cbc2e281c1038a 0x64e1f585ba82d3 0x183c01a824b0011))) (q (q (w 0x4ec31c418b8316 0x20d411081690d0a 0x18940c5861909de 0x14e02984070036) (w 0x18ba053c0a70f09 0x18c3a2405380a6 0xe3409e86d71022 0x62e1a386fa8277)) (q (w 0x9cc1c180c10bf1 0x189400487bd0046 0xc1c0fd813b0c1e 0x19d209dc01b00a6) (w 0x1d24283863910a6 0x189430c84ef03aa 0x6c02983070276 0x14e00d80530f5e))))) (q (q (q (q (w 0x4ee20387f906d5 0x1d340dbc6850a71 0x13ac2c141d78146 0x10840eb8685049a) (w 0xee415c41d7845a 0xf6c1ab833b0742 0x13743b680a90162 0x1f72058c3f70ad6)) (q (w 0x4f4301803703b6 0x2a41a486ce806f 0x157426e876d0162 0xe5433d40b187ee) (w 0x100409a8475085e 0xa8c2c685030486 0x37c03f821909a2 0x6740cf81650162))) (q (q (w 0xdc30786e30376 0x14dc2da85150dca 0x81c3ce85d708aa 0x18e400d8433081e) (w 0x7431186250a1e 0x14c06e862f0f6a 0x13bc040838a806f 0x18e401b80b18c32)) (q (w 0xde029801d0c4a 0x4d616683530679 0xc1c09a83e50e91 0x188c3ca801b006e) (w 0x16ea01bc0dd00a6 0x1e5400d81658dca 0xde01b805301ba 0x183c029c6e30011)))) (q (q (q (w 0x128c20680dd0cae 0x2d405141db806e 0x144429681d5016b 0x1484312861909de) (w 0x76c2d285d70a6e 0x76e01b84a3081e 0x7431280b10c71 0xd40dd87148163)) (q (w 0x18bc05886570c1e 0x76e01b840d03b6 0x189413882c90c89 0x1d4c0dd87bd03e6) (w 0x103c10386570c1e 0x128c20684550a2a 0x75434e41f3806e 0x7cc312861909de))) (q (q (w 0x1e2c31c85d70a42 0x76c01b84a3081a 0x9b4070886c83e7 0x3040dd80d50bf6) (w 0x145438c860f00d6 0x191423380b10dca 0x143c31287950c46 0x128c06e81f301fa)) (q (w 0x76e00d81db006e 0x9241f587b10c15 0x2a405580270bf2 0xff42d281f90a6e) (w 0x14a0f9c6450cae 0x7cc307405381ba 0x6c312880300a6 0x5943ca41f9806e)))))) (q (q (q (q (q (w 0x76c06e81f902cb 0x1f407541f98036 0x75e04081d68433 0x20d426883fd02d5) (w 0x18e42cf826f0236 0x1d340e081c500fa 0x1cbc0b481d70af2 0x1894317861909de)) (q (w 0x6c06e88030c8a 0x5a60fc81db006e 0x1c3c2de842f0915 0x94c21d802d09a6) (w 0x16942e08271048a 0x15040e883f709ba 0xb043b38132843b 0x1f3426685650a02))) (q (q (w 0x14dc0a681c1038a 0x8741fb856b0b4a 0x150429081d10c2a 0x20425584ef0bae) (w 0x1894322862f0c32 0x7e40b4801d0c72 0xdc00d83c9081e 0x7cc11f413383b6)) (q (w 0x1454013827104de 0x18942d284550a6e 0x81c01b840f0c8a 0x5a600d813303f6) (w 0x5a428781af0f29 0x5a600d81db01ba 0x8b435280750ca5 0x1f1430c836d076e)))) (q (q (q (w 0x6bc0eb8638835f 0xdc40186250c32 0x6c0ed81690266 0x37400d81db02ca) (w 0x4ce382863c8037 0x17e20b2c2730f85 0x5a605480ab049e 0x27409282230dfd)) (q (w 0x27635c817f1022 0xd7c40582bf0799 0x6040a5816e835f 0x1e643be852d0912) (w 0x6bc31c809d0c32 0x13c4059803300ea 0x190c317822f0522 0x14dc06e863d02e6))) (q (q (w 0x157426e85a50b82 0x14841fb85770ad6 0x6c35c85d70b2a 0x1c7c22e821e8297) (w 0x12415b8663024a 0x5be01185d70b2a 0x13f434383130ff5 0x71424e41818006)) (q (w 0x1df428884890382 0x5bc30c87990a5a 0x13c403a81810c72 0x18f40b986430522) (w 0x17042bb814b065a 0x10cc00d85a507ee 0xce20a5c6250d72 0xd5c177833b01ca))))) (q (q (q (q (w 0x17e41f5882307ba 0x60615f80a90156 0x9c42d1834908a5 0x96426287570a1a) (w 0x1d403f802d0e3e 0x4940c0868901d2 0x120c31c82bf0cc6 0x14dc32184270866)) (q (w 0x1374312879d0b56 0x137c2eb859507ee 0x60631787b508aa 0x1f3422681ff08bd) (w 0x1224243826d0976 0x14b405183eb090a 0x60430c877f0f32 0x190c21387b50c5e))) (q (q (w 0x17042d585370296 0x60600d86250f3a 0x5942fc83eb0e8d 0x604183844b02be) (w 0x6c20586250f6a 0xd7428c414b8296 0x18b415d831b098a 0x15dc317813302d6)) (q (w 0x191431e84a307ee 0xadc0058023068a 0x190c3c08291040a 0x18f40b986450c4a) (w 0x167c2eb85950c66 0x52c06e84a30af2 0x144405a400b8036 0x186c0ea852d045a)))) (q (q (q (w 0x175c29085a50a6e 0x9bc01582fc816b 0x20aa094c1290c16 0x183c232843f0366) (w 0x18bc029832f0662 0x4ce01185a50b56 0x147c0b381290f79 0xcb43b085a50b56)) (q (w 0x3a409280230266 0x5a43c082050cbe 0x18cc32286250c86 0x16d42cf800b0792) (w 0x175c2bc84dd0b2a 0x3740a584a307ee 0x62434f400b8036 0x8d414c850d08ca))) (q (q (w 0x117a094c4270466 0x1d4a099c311089e 0x183c0a5c7bd0252 0x5a641185f882cb) (w 0x13bc30c80810841 0x5a400583728303 0x5cc31280a90156 0x62600d865a8157)) (q (w 0x6be34a86ef0569 0x75e26a85bd0915 0x1dec01287370411 0x6fa0edc68908aa) (w 0x21640734025804a 0x2c055801b0f5a 0xb420e8780837f 0x10cc321862f057e))))))) (q (q (q (q (q (q (w 0x1a2403f85d70b2a 0x7ce1fb84dd01d2 0x18f4316839508d9 0x102432286430c5e) (w 0x17042b5857703e6 0x18e42d283f70d12 0x1894005801b037e 0x160c30c41bf8156)) (q (w 0x5bc32141f98c72 0x774428416f80ea 0x5d43dc812283bb 0x942f281dd02ca) (w 0x16ac29b86430be2 0x1d421980230b4a 0x5bc31c80790006 0x1a241fb84dd01d2))) (q (q (w 0x8c16b8472804b 0x941fb84dd01d2 0x1a2426e80e902de 0x1894005801b07ee) (w 0x972012c1bf0156 0x76c1068039002a 0x12415b86630c32 0x8c03a832d032a)) (q (w 0xfdc26e80e90006 0x1262eb85950d12 0x190c02480d90c1d 0x1240c086388093) (w 0x2ac00d81bf004a 0x5fa012c4bf0c4a 0xac41d6404986da 0x8c344807500f3)))) (q (q (q (w 0x5961fb84dd01d2 0x7cc0b7c4090f49 0x20920bac1650c72 0x5940ba816f0046) (w 0x6c1fb84dd01d2 0x59601280ab0016 0x7e20b7c3b70da5 0x1d4005802500f2)) (q (w 0xfdc26e80e90046 0x2ac00d81650d12 0x1fc1e6400b8312 0x15742ed82bf0c6a) (w 0x961fb85770ad6 0x7434c803f02f5 0x1fc07640798c46 0xf842bd84c5011e))) (q (q (w 0x191431983f506b6 0xc4c012862f00f2 0x13742bb885505de 0x1ed407f83f709fa) (w 0x37400d86430816 0x2c00e863906be 0x158203cc63d02e6 0xcc01684970776)) (q (w 0x18e41e9833901c6 0x162c0fa407f803a 0xf3c1e8835905e2 0xfdc2bb85a50b82) (w 0x23e2c485b90b1a 0x1fc2c583cb1015 0x15742c6808f0f22 0xafc1fb85770ad6))))) (q (q (q (q (w 0x1fa047c01d0c72 0xafc1f982f50f22 0x101203fc01d0c72 0x109c3c0807f011e) (w 0x7431c862f057e 0xfdc2bb855d0c7a 0x3b203fc5d70b2a 0xadc1ce83430046)) (q (w 0xaac18b8186811f 0x151c1dd81f48157 0x5961f0857d0b0e 0xf4c1e883790156) (w 0xfc41b40ab884e 0x23c1a0803f8f02 0xa7c0b7838e811f 0x1a5423283ed091a))) (q (q (w 0xd5c047834706a6 0x23e213801d0c72 0xcf41a082b7007d 0x61c1dd86d2807f) (w 0x1a542328375053e 0x23c1e7803f068e 0x18e421980ab05de 0x17042d580ff003a)) (q (w 0xfdc2bb84dd0b4a 0xfe21385d70b2a 0x23e1f082ad0afd 0x594227831708bd) (w 0x16ac1e983d106f2 0xfdc2bb85a50b82 0x158400286628157 0xe541dd839301da)))) (q (q (q (w 0x19c4242847c800b 0x23a002c357000a 0x23a0b2c3bb0772 0x19c41cf837f057a) (w 0xbec00283cf02ca 0x102432280ab05e6 0x1e5407f8639007e 0x16942e086230a1e)) (q (w 0x16541fb856b09ba 0x190c213801d0bae 0x1fc06e800b0036 0x6c321863d00f2) (w 0x160058173097e 0x7431c83bb02b5 0xedc03580a0807f 0x48c1d0800d00c2))) (q (q (w 0x1bac32e80d706ae 0x7431c80fd0cea 0x1e5428783f70ad6 0x37c05480dd0c46) (w 0xd2443c407981fe 0xe9c01687f308d6 0x7431c80ed0876 0x13742d285c10b56)) (q (w 0xb601f83f70ad6 0xb4071884d0671 0x1e0421380ff0cea 0x190c15f85d70b2a) (w 0x1e52016c01d0c72 0x18bc01680dd0b76 0x3fc33a801b00f2 0xa1a016c0050016)))))) (q (q (q (q (q (w 0x21c32e809f0476 0x3f4060806b001e 0x3e31187950a1e 0xfec24582710f75) (w 0x74401c8015084e 0x84407680110262 0x13bc040812b0c2a 0xcb400780b10c32)) (q (w 0x41431c8675005a 0x13742d285c101fe 0x742eb852107ee 0x189403c80dd0c86) (w 0x196c00d800b000a 0x71415440058036 0xcc10c400b8452 0xecc1b282ce801f))) (q (q (w 0xbaa016c5c90762 0x1c33140398566 0x165403e81310b8a 0xb140b140078bae) (w 0x33c21481d30136 0x189c0978387042a 0x165429086290c22 0x76410940798bae)) (q (w 0x4c0978031042a 0x1fe268817080fb 0x149c073807d01d5 0x20041de407d8d36) (w 0xd5c389860a8137 0x2862eb85b508ea 0x183a055c2db01dd 0x65402340b182f2)))) (q (q (q (w 0x10e0ca8042808f 0x183a060c1b10c1d 0xec30740cf827a 0x35e0d2860e8077) (w 0x183a06ec1390c1d 0x1cec30740df8396 0x39e0ca83e881c7 0x183a076c1950b99)) (q (w 0xe1430740ef9012 0x4ae184860e820b 0x183a09cc6e70c1d 0x14ac307413d8dea) (w 0x59636d860e82b7 0x206a0b7c1950eb1 0x207c3074171832a 0x5d60ca87d882e7))) (q (q (w 0x620bcc7250c1d 0xe043074019832a 0x6063fa860e82f7 0x183a0c3c7eb0c1d) (w 0x1adc30741898746 0x6c6379860e834b 0x183a0dfc7b30c1d 0x1dc430741cb8ffe)) (q (w 0x766409860e83a3 0x183a0edc1950ea9 0x4dc30741f38c6e 0x7d626b860e826f) (w 0x183a0fcc5750c1d 0x65428941ff8ae6 0x6460c8860e832b 0x183a104c8450c1d))))) (q (q (q (q (w 0x132c307415382a6 0x1a6034860e841b 0x183a10cc7a90c1d 0x50c307421d8d76) (w 0x87e2b1860e8287 0x18e2088c1110c1d 0x143034221803a 0xbbc42a863e8453)) (q (w 0xa74223844b089a 0x2a43be873d02be 0x15dc26f80750eea 0xfdc22a85410b56) (w 0x8b435c840b0f3a 0x69a117c1d50442 0x149c2d78729024a 0x8ee116823388aa))) (q (q (w 0x8cc01d81c70bc9 0x8b410380d90a5a 0x3f412d4233894e 0x150411982210c1a) (w 0x8fe0ea84a7045a 0x189411f822f0465 0x3f4028422f8452 0x5840da819a8467)) (q (w 0x109c22a804d0a2a 0x9bc0eb404d825e 0x1d342e081c50382 0x58611685a50a5a) (w 0x8bc321865f0282 0x8a411981418c4a 0x136c0c584be8337 0x197c28881bb0c9e)))) (q (q (q (w 0x66c11682070022 0x166c29f82a28317 0xff42fc841504e6 0x12fc1838171023e) (w 0x4432f81bb009a 0x66c0c582210c86 0x8a42198207045a 0x17e208fc625045e)) (q (w 0x173c04d417184e6 0x191a04dc6390be2 0x21407a818b83a2 0x18bc32f82bf0136) (w 0x74110822d0c86 0x8a408f814101fa 0xee41dd85428137 0x13a4041802f0b32))) (q (q (w 0xafc2cb841709ca 0x18bc32f804d0376 0x8b431286430022 0x10cc10381410442) (w 0x13604d811f045e 0x16a204dc7e71065 0x1fa07ac20f090a 0x84c00a80030306)) (q (w 0x4bc36a82970b5e 0x44200ac1bb0ece 0x1d43ba407f8172 0x47e09782148223) (w 0x50602680370c0d 0x17940cdc1c70e51 0x189425384ef036b 0xec11d41c5840e)))))))) (q (q (q (q (q (q (q (w 0x18942538607038a 0x7320e2c04d006e 0x16bc138826f028e 0x1154293874d0e52) (w 0x4420a3c4a703aa 0x15042f880750316 0x754110822d0cee 0x504312818b894e)) (q (w 0x4c3be4141838a 0x16fc08d819909a2 0x9c413785af0e66 0x8840a685270106) (w 0x6ec0ea84550a82 0xa3c2ff87730ea6 0x1ec08e414d840e 0x129c2888140823b))) (q (q (w 0x6642df41c58c4a 0x2a43a5877d053a 0x149c03a85af0eea 0x129c0ea84550a82) (w 0xdc0a0814d0c4a 0x50611681c5009a 0x536041812d0429 0x48c14580670f19)) (q (w 0x101c0c4820901ba 0x13401b86070b22 0x94428541898282 0x14440dd8459048e) (w 0x193415a879b024a 0x5040c484070276 0x4ee1168625009a 0x62409d84bf0a21)))) (q (q (q (w 0x19e429380f48277 0x109419040f588aa 0x101c07a867b024a 0xc840a880e681eb) (w 0x8f2073c40702ba 0x2140aec0a50402 0x4ec07e80370c0e 0x1340a0818901ce)) (q (w 0x21405241c5840e 0xdc30381c50d8a 0x101c073813b01fa 0x81c02681410312) (w 0x3d40c984be806f 0x8b401b88310b9e 0x13409d801d0072 0x6ec23040378282))) (q (q (w 0x2160638138809b 0x2a405e81710b09 0x49410a80750272 0x1cc422a85270ec2) (w 0x29636181d5006e 0x1c6c16b808d0bd1 0x1df4054813900ea 0x2940fa815f068a)) (q (w 0x115429382070d86 0xbe2046c0370e62 0x1ca43a681310382 0x2c22a85270b5e) (w 0x18bc0b585a50a6e 0x191405a83ff09de 0x234340859f040e 0x189411480370e62))))) (q (q (q (q (w 0x29607e84e6811b 0x3dc03a80a904f5 0xfc205ac0fd01f2 0x2d4011803b0dba) (w 0x16d41fb855d0c56 0x2940ea801d0bae 0x23407e862500a2 0x23601b87310452)) (q (w 0x232052c1c70ba1 0x2d601b87310a22 0x4bc43a82990b5d 0x11ba05ec1d502fa) (w 0xe740b1847503e2 0x14c421480830b6e 0xe1c3148079025e 0x1454103862710e6))) (q (q (w 0x175c2da859508aa 0x1e604680370e62 0x14dc324822d0029 0x115429385150b4a) (w 0x20e04680370e62 0x95c05481111031 0x20c0b3841f017a 0x81c05a822100f2)) (q (w 0x1cc422a85270a2a 0x51a03cc08d006e 0x1e4312840f045a 0x1e400d86068107) (w 0x3f404d810a811b 0x62c046409b8076 0x12da041c0830c4a 0x1cc403c80830036)))) (q (q (q (w 0x1aa200dc207006e 0x81c2d285370f4e 0x1e601b87310106 0x3da046c1bb0e45) (w 0x1be42fa8023021e 0x14dc0dd86a90bf6 0x9cc22a85150b4a 0x107c05482070f7a)) (q (w 0x169429b8207011a 0x6c01b87310106 0x1ac06a401b80f2 0x49c388406b87d6) (w 0x4c2db826f04e2 0x1c540b3841f02fa 0x7540a685150c8a 0xdc39884550a4e))) (q (q (w 0x20c31281bb0442 0x17c43840138036 0xd3421b83348037 0x1e60c284630052) (w 0x4c312865f02c1 0x3f404d86ae8107 0x20c002809b8c0e 0x2d60dd85508107)) (q (w 0x18940418167040e 0xdc40180370c8a 0x17e403f85e48107 0x8b42968289038e) (w 0x8a431285a50a6e 0x1404d807f8a22 0x13dc20187648137 0x2f627984f50a8a)))))) (q (q (q (q (q (w 0x5c2c581c305f9 0x10fc2168411089e 0x16f4201848b0ace 0x135408d858f0aa6) (w 0x167c1fb856b0b82 0x49c0dd85fb0d02 0x14540b385b7025a 0x1d9c138826f08aa)) (q (w 0x5e2d28537045a 0x2f438786770219 0x9c400b8079005e 0x49c096827304de) (w 0x6ec2db87670bf6 0x14dc110840f045a 0x115428a85a50b56 0x1a042cf83f70aba))) (q (q (w 0x189404d864502ce 0x1fc0098083000a 0x4e01b8803006e 0x189405c81710e99) (w 0x24409c813d0446 0x4c114861903f6 0xbe0098618802f 0x181a01bc0910109)) (q (w 0x5c07e800500a2 0x178c2f5819a802f 0x1e616b834480a3 0x4a203fc31d0a35) (w 0x1ef43a985a50b56 0x16ac0a586428107 0x10cc0fd80858b4a 0x8a204dc017005e)))) (q (q (q (w 0xbc04d80fd02de 0x52c324409b802e 0x212a05ec5a50b56 0x35626380a9039e) (w 0x3ea07ac0970a2e 0x8c43b40d581aa 0x190c2e7831481ef 0x35404580f501f3)) (q (w 0x7ec04d80bd0c4a 0x3560178229002e 0x6ec028808b0881 0x354011803d01ee) (w 0x2f411484550a2a 0x5c04d802f03f6 0x181c07e831e80a3 0x2f60178051000a))) (q (q (w 0x178c084868d0bed 0x191405e803d01ee 0x7ec22a851501fa 0x26c01780510c0e) (w 0x522002c017000a 0x125402687570632 0x163c2d3840108e2 0x16d432a84d50486)) (q (w 0x9c411a85ab0a2a 0x169422a85d704de 0xf60dd87bd0ea6 0x1d4c28a826f01b5) (w 0x1360dd84550f7a 0x103c00b80130079 0x18940fd8433000a 0x16c3ad4051805e))))) (q (q (q (q (w 0x1402dc433080e 0x59c026405180a2 0x1894026c0130c8a 0x144002840f002e) (w 0x14d2002c02f03f6 0x22c3f1401784e6 0x1a3407e88331062 0x8a4002861901fa)) (q (w 0x4d402140058026 0xc1c3a483e30a52 0x14604581d08087 0x1432184830139) (w 0x6d204dc0130c32 0x56c0a282230076 0x25c2eb85950136 0xee3da80130c32))) (q (q (w 0x1442e585570be1 0x26e078865f0bca 0x20440ec816904a9 0x9cc2fc80910172) (w 0x26c03880cf004e 0x18bc31280130c32 0x16942e085ab0a6e 0xec31c85d70b6a)) (q (w 0x9e3da80050452 0x17e201dc441066d 0x9cc01486cb104e 0x1d4c3de84410446) (w 0x24604b81bb08aa 0x1b742f280290075 0xf2014c1bb0c5e 0x22c087878f0252)))) (q (q (q (w 0x6ec30c82370be2 0x1e742d5875308aa 0x1ed43de82730bf2 0x8a400980270c4a) (w 0xbc10f8228804f 0xee04b8716805f 0x29a01ec4070db1 0x41c2f8409d800a)) (q (w 0x18e411c81bf0bf2 0x1704078809b0bca 0x11542d286fd0a7e 0x189400986190986) (w 0x196c053c0050c5e 0x31c36640bd8452 0x3e415f80290226 0x1431780490c72))) (q (q (w 0x9c00986190452 0x1e3a014c0bd0c86 0x115407c86dd0226 0x12fc04880850d26) (w 0x4c30c82290052 0x6ec002862f0c4a 0x3e2014c643017a 0x8a401480970116)) (q (w 0xa605e80130c32 0xbe0148027005d 0x8e42fc8787002d 0x843228167032a) (w 0x6ec04b803b10e2 0x1894401804c802f 0x860178029081e 0xf404e84bf0fad))))))) (q (q (q (q (q (q (w 0x5c01080130c32 0x18643128029005e 0x1411480270026 0x29c06384be800b) (w 0x8a407e816f02f2 0x5e00980050c32 0x186407e868d1065 0x5c010c013000a)) (q (w 0x2e441840178452 0x9e07e805102f2 0x8c1cb812503cd 0x4c30c80fd0fc2) (w 0x189425384c30d7e 0x1f5c2d94029800a 0x157c01487f90c8a 0x20140318065024a))) (q (q (w 0x1b343f08023072e 0x8e431280271062 0x1864114801701fa 0x8a2002c013000a) (w 0x904002c0050042 0x1e5427781548027 0x169429b80b10a76 0x1410e865b000a)) (q (w 0x7f421a84ba802f 0x1e7c1f588230d7a 0x8600280c30506 0x1e0424382db058d) (w 0x1c36982ed0266 0x13bc32f86330f32 0x186430386430c8a 0x16942e085ab065a)))) (q (q (q (w 0x115426185a10d06 0x1f1a013c0170946 0x1e7c1f588230616 0x1406182830c76) (w 0x121c13b80aa8053 0x1b4c09984130912 0x18cc3cc800b0146 0x186432184ef0cbe)) (q (w 0x9c32280290bf2 0x16942e085ab0a6e 0x128c26185a10d06 0x840144027802e) (w 0x8600b80270f2a 0x14dc013c4ef0e39 0x1425187950b4a 0x14ec3ca8026805f))) (q (q (w 0x128c2d285370042 0x12010c005002e 0x9f4002402783be 0xf60bb80048077) (w 0x12024c0b10009 0x32c002404d83d6 0x18e061800480a3 0x12042c0c90009)) (q (w 0x2ec002409184c2 0x2760628004812f 0x12053c0bf0009 0x99c00240ab84c6) (w 0x2e613480048163 0x1205dc2650009 0x9ac00240bd8506 0x26604c8004817f))))) (q (q (q (q (w 0x12061c1e50009 0x97c00240c58502 0x32636f8004818f 0x12065c6e90009) (w 0x13fc00240d58dda 0x3b6076800481b7 0x12078c7c10009 0x4ac00240f58542)) (q (w 0x346068800481ef 0x1207dc53b0009 0x1a9c00241078cca 0x42e3d080048213) (w 0x1762086c2cb0009 0x1c84002410f8026 0x44e0b280048223 0x9e208dc1e10009))) (q (q (w 0x1c3400241298026 0x4b60b980048257 0x12098c80f0009 0x1f5400241338e06) (w 0x4ee0ba8004826b 0x1209ec75d0009 0x604002414182f6 0x51e0c38004828b)) (q (w 0x120a4c01303dd 0x1efc002414b8362 0x34e0698004829b 0x120aac1550009) (w 0x1e7c002415b8406 0x58e1cc800482c3 0x120b2c01304e9 0x63400241678e4e)))) (q (q (q (w 0x5ae347800482d3 0x120b7c3890009 0x76c00241718f2e 0x4de09b800482e7) (w 0x120bac1f90009 0xb640024177903a 0x5ee284800482f3 0x120bec4c90009)) (q (w 0x1fbc00241818322 0x61e2d68004830b 0x120c4c7410009 0x20f4002418b8fb6) (w 0x6463b58004831b 0x12034c0690009 0x10400241938432 0x6563db80048083))) (q (q (w 0x120a1c1430009 0x4c3d14115822a 0x6c6009828c8337 0x5b20dac6ab0009) (w 0x6e4002416d8026 0x1635a80048373 0x48a009c01300f9 0x2942f0407d81c6)) (q (w 0x614068807c814b 0x63c23d84ba81a3 0x5841f586bd1046 0x18e2071c063017a) (w 0x17e424281650a66 0x59630c84ef0f32 0x170422a80e30812 0x5c01086070b4a)))))) (q (q (q (q (q (w 0x5920c7c01702f6 0x169422a86070b82 0x63c014816582f6 0x63e00b84090042) (w 0x5920dfc04d07a9 0x8400b840901f6 0x38c07d4165831e 0x59401080170f2a)) (q (w 0x59401487948043 0x3ec3ca40218042 0x85a010c1650042 0x1d341ef822300c2) (w 0x182c092826d05de 0x197c31985d50176 0x56c06180510c8a 0x282014c15f065a))) (q (q (w 0x18e442181cf0122 0x18cc2ea8869024a 0x1a0c322864302be 0x18bc32f87a50986) (w 0x8400b84090052 0x5c01086b102ee 0x18608881228053 0x5da071c1610f29)) (q (w 0x7a41ff80a102be 0x18c32280e3039e 0x1ac401486430f2a 0x1d3200bc0170042) (w 0x12d40a5402189de 0x2862058029828a 0x6bc34a8323009d 0x224006806d105e)))) (q (q (q (w 0x72411185e9063a 0x4441368123054a 0x1ae422a853f0176 0x1b4c321400d8132) (w 0x342ad83b709de 0x1862006c0170d72 0x1e4303802307f2 0x115434d800d0c72)) (q (w 0x3600b80a10d72 0x74311831d00f1 0x3600b80a1001a 0x115429f84ef0551) (w 0x5c00681b30d72 0x2f41f6818c809f 0xc3402780fd0f2a 0x5c050800d01ae))) (q (q (w 0x2c405e802e801b 0x82006c0a1001a 0x18f2017c6b904da 0x191431786430e16) (w 0x1ae426185a102be 0x5c205800d01ee 0x2f43ca802e801b 0x3600b800d0162)) (q (w 0x1fa017c18b0f29 0x1ca42f281250366 0x13bc3e8877b0292 0x5c02486190c0e) (w 0x3406a800d005e 0x2c0fb8710809f 0x186401080070166 0x115434d853f0c86))))) (q (q (q (q (w 0x17043cc802f000f 0x1f443a185a508a2 0x181c31786450c7a 0x3400b815f0092) (w 0x3600680d5009e 0x50a027c04d0155 0x1e52036c0e90046 0x1c7c331407f817a)) (q (w 0xd1427782b70e52 0x1a0c07480230286 0x5c22a84c30d36 0x196c32186070152) (w 0x29c3ca4089801a 0x22600680890143 0x13bc32c853702a9 0x1a036c0a900da))) (q (q (w 0x170415487990382 0x11542d284ef0a7e 0x1b4317863d0fa2 0x3430380890142) (w 0x2040524007802e 0x102c07b400d8b8a 0x2b401180d280db 0x2ac3ca85f90256)) (q (w 0x1c09680c3014e 0x5c31e86070092 0x4dc09581088113 0x22600380490112) (w 0x1dec2e282230d8d 0xc742f286230186 0xadc09283450046 0x130c3418781040a)))) (q (q (q (w 0x18cc32286070d62 0x1c00b80890c86 0xcc161852e814b 0x9411080b302da) (w 0x1914319872d0c5e 0x168430386430c7a 0x29422a84c30d36 0x1c00b80890d62)) (q (w 0x1c044840902f2 0x48c0628112800f 0x960428028802f 0x3c4177815f0a95) (w 0x1914010826d021a 0x102c01284a30c86 0x6942734021800e 0x214012802101fa))) (q (q (w 0x50a010c0070816 0x1e2012c06d0d86 0x1a401080250d86 0xd7c1734029800e) (w 0x191431782bf0d82 0x16d430c86430c7a 0x18e401485d70ad2 0x1a401080250d72)) (q (w 0x2740ba4021800e 0x5f2012c021000e 0x8601284090042 0x18e42d585c10135) (w 0x196c2d2402580d2 0x1c01b862f004a 0x173c0d540258042 0x27409c80750116))))))))) (q (q (q (q (q (q (q (w 0xcb40ad863d0c72 0x124c237402980d2 0x1a0c1af85db0826 0x1914261817907fe) (w 0xafc31e86b10812 0x4b2019c6390c86 0xa43178033013a 0x840038069004a)) (q (w 0x1241b78700800f 0x3600685de8043 0x442012c0a30c2d 0xc74006402983c6) (w 0x3c3ef400d8046 0x20429386150336 0x55c0a883d6801f 0x3a400186888067))) (q (q (w 0x146a001c3f709ba 0x1b606e80378352 0x115429f800d00c2 0x1e2c31c809907aa) (w 0x9b40a3840d000e 0x1862030c0e30176 0x1fa42fa863d0bba 0x9b4006874d00da)) (q (w 0x14fc1fb84dd0c0e 0x10343c5863908aa 0xd7c040833a80db 0x1e631c863d0c32) (w 0x51c1ea806d0175 0x1e415b834480db 0x1b43118607063a 0x1c3c583d500c2)))) (q (q (q (w 0xda030c147081a 0x18e422a800d0a7e 0x12cc06e848106e2 0x9b40a383d50256) (w 0x184003802f0176 0x174401181a6806f 0xfdc26e860707f2 0x92030c6390c32)) (q (w 0x17e40a98023015a 0x48c06e80610042 0x2640038111000a 0x181c22a853f081a) (w 0x51c1ea803704da 0x143ca40218176 0x182010c021000b 0x9b40a383d506e2))) (q (q (w 0x37405d84b30902 0x26401081110246 0x1605f8005000e 0x181c15b85b100f1) (w 0x1e2c25184230f36 0x3740338049081a 0x26400280270246 0x170c30c4021800e)) (q (w 0xedc277867a804b 0xb8c0e5855b084a 0x1c013812301ba 0x124251840d0132) (w 0x402010c0050042 0x840264027813e 0x17bc3594021800a 0xde3038117013e))))) (q (q (q (q (w 0x6cc06f80450d4a 0x5c07781050066 0x4540118007017a 0x614033814504da) (w 0x14010805f00b2 0x344136800c802f 0x1c3c586390162 0x5c251840d0042)) (q (w 0x5bc0c28122801b 0x37c02240178042 0x5c06e80ef0182 0x360108007001a) (w 0x37c02c805f004d 0x5c07781050066 0x14003800d01fa 0x1601080d50042))) (q (q (w 0x18e4006c1ad0c31 0x2a4303840d0f16 0x14024809107aa 0x1440024017800e) (w 0x124422d87428043 0x13bc317863d093e 0x17041fb855d0c8a 0xec415b83b70b4a)) (q (w 0x57c02e8065076a 0x9e002809107aa 0x1660108049002e 0x16431c81a10c09) (w 0xfdc26e85770042 0x2441ea80a9002e 0x1e5200bc049000a 0x28400b405980c6)))) (q (q (q (w 0x343034017800a 0x2a43c9800d8c72 0x124002809107aa 0x1240134061800e) (w 0x2a4006802100c2 0x124002809107aa 0x31c09a8794801b 0x3600b800d000a)) (q (w 0xcc0d98057006d 0x8c18e80ef020a 0x9b401d807d0246 0x1402e816f014e) (w 0x564370800d000e 0xec09180dd01de 0x34003814102de 0x37c02280d2802f))) (q (q (w 0x4ac0a0402181de 0x1c00680170042 0x48c01d80da802f 0x5bc003840d03e6) (w 0x140508017001a 0x1942598480802f 0x5c006804d009e 0x30c0c04005800a)) (q (w 0x36038840d0092 0x2da00bc007000a 0x33c065814d0966 0x1c002801703fe) (w 0x2640c9818a800b 0x1f2a00bc007000a 0x5ec13680171066 0x64c091820d0322)))))) (q (q (q (q (q (w 0x1400380490132 0x1a40b78040802f 0x3540028007002e 0x64c0144017802e) (w 0x1400380170242 0x3400bc005013a 0x1400b821f000e 0x20ec2a04005800e)) (q (w 0x1e2eb8521041e 0x1e5432d87bd0009 0x12006c26d017a 0x8632d801781b2) (w 0x3405d80670dd6 0x2f43ca87bc801b 0x9e00286b904da 0x1dbc2e485e9000d))) (q (q (w 0x142ad817f0c32 0x1e02f81cf0816 0x19c00380250c71 0x175c29080bb039e) (w 0x9c35c8005096e 0x20408f4007801a 0x2ec3038643039e 0x9c35c85d70a42)) (q (w 0x18641108005001a 0x128c05a400d800e 0x360af8005001a 0x128c3de826d0161) (w 0x1e0068005000e 0x1432184ef0029 0x14dc35f85210c32 0x562d284c30bae)))) (q (q (q (w 0x1bac033807f0171 0x190c32f87fc804f 0x130c3418015000a 0x1c30c80270d72) (w 0x14140874007801a 0x894107400d8306 0x2f4035401583a6 0x9e07e87950a1e)) (q (w 0xadc1a3833f0c15 0x8143c086930332 0xa601184c30d06 0xce26186bf0339) (w 0x2c112820b0d2d 0xc35483330376 0x130c35f85a50a6e 0x1c05480050d12))) (q (q (w 0xde02886b88007 0xcca001c0070006 0x6ec00585b7001a 0x14dc35f8521002a) (w 0x10cc2d284c30bae 0xc304812f006e 0x20a001c007000a 0xc002861b0866)) (q (w 0x12001c007006e 0x3600184a30a22 0x186c27181bb0051 0x3a421886130c3a) (w 0x115434d80070152 0x17f400184a3000a 0x89434b4003801a 0x1aa43de800b0d16))))) (q (q (q (q (w 0x14dc01886890376 0x1e22a85150b4a 0x1ef400581bb0d2d 0x115428a85a50a6e) (w 0xc410a821303da 0x10f2005c4550a4e 0x362d285ab037a 0x1c440e982270a81)) (q (w 0x49c07280310056 0x6640068451000a 0x394002800b032e 0x1e00284a3000e) (w 0x2e2518035015d 0x1400580070119 0x1e25185a50a6e 0x1422a851503cd))) (q (q (w 0x2c10586a88017 0x142e285a50a6e 0x1425180088017 0x128c00284b7000e) (w 0xf9c01640078c32 0x17c4182802c8013 0x1d403b809502be 0x1bc2006c6b9000a)) (q (w 0x1400680158376 0x22006c00b045a 0x20fc2f680a900ea 0x6ec3ef81030a7a) (w 0x2c35c8005001a 0x2600180070c0e 0xfe432c85370d51 0x181c0048639045a)))) (q (q (q (w 0x1430384af000a 0x10c35c85108013 0x240018007000a 0x30c0b540038c32) (w 0x1e00180050dc6 0x181c00380530009 0x30c083821a800f 0x1d4c3de822304da)) (q (w 0x1c00181fb000a 0xc02c80268007 0xcc0c18128800f 0x23a004c1d3024e) (w 0xf3c08c82f106fe 0x2ac05481cf07a6 0xfdc2bb80bd0162 0xcc0af803f06be))) (q (q (w 0x18bc31e86e30376 0x3fc11086b90f2a 0x2e0028003000e 0x15dc12986c907a5) (w 0x384004400d87ee 0x3401286150ece 0x149c15b81bb045a 0x7422a80790a7e)) (q (w 0xd7c3ca80cd0d72 0x88430c80810c7a 0x240da87948013 0x2c0038003000a) (w 0x8c01940038c0e 0x62440a80ba800f 0x59c0af80068013 0x2e13680078162))))))) (q (q (q (q (q (q (w 0x3603380230011 0x61c41981311061 0x68a012c00301fa 0x9e001809300e6) (w 0xa6098804701e9 0x14e430c811d0be1 0xa40dd85cb0df2 0x362014c0050006)) (q (w 0xa431c80270d72 0x6ec0034027800a 0x1e35c87bd04da 0x128c40b800d09c1) (w 0x1ef2006c003000a 0x140dd800d0016 0xc00280070006 0x1e001809d004e))) (q (q (w 0x30c00480230cd1 0x140dd8003000a 0x9b40994009800e 0x1ae400380050f7a) (w 0x94001809d0012 0x1cac00f85ec8007 0x263b48618800f 0x362005c40702e1)) (q (w 0x143c002800b0cb6 0x19cc075400d8006 0xe942b6869b001e 0x1e1409f8125056e) (w 0xc00284070c0e 0x17bc2e782310c72 0x143c002800d0c72 0x19cc01a8006801b)))) (q (q (q (w 0x6ec29b86f10a3a 0x101c0be40078d52 0x2a409e400f8006 0xd404a853d02be) (w 0x6ec001815b0c0e 0xd42a7401f800a 0x88c43181730372 0x56c00281bb003e)) (q (w 0x5a200fc50f0006 0x407480750152 0xd4001815b000a 0x6001815b000a) (w 0x36006800f003d 0x7e2f6822b0c25 0x5600280350029 0x184c05781b70d51))) (q (q (w 0xc3038005002a 0x5403780d88047 0x962f48003000a 0x9e3a9886b0ab1) (w 0x17b4309801f00ee 0x52012c005004a 0x7c01340158bd2 0x17bc00a85ed0c26)) (q (w 0x143c002800d004a 0x1c2f9864e802b 0x17a40028035002a 0x1f42003c6190a1e) (w 0x4c05484551042 0x18c400f8077052a 0x1c2f686130e56 0x143c002800d0006))))) (q (q (q (q (w 0x73c0044007802a 0xd407985e907aa 0x1c31785ef000a 0x1e303850f001a) (w 0xfdc26e80010c0d 0x1c287800d0d62 0x88c092810a800f 0x140dd86a9033e)) (q (w 0x196435f85370006 0x14000803509da 0x20c2004c00302b6 0x25c09d400d830e) (w 0x4e00180051062 0x11da00ac0030b21 0x186400886430cbe 0x5400fc003000a))) (q (q (w 0x1400e86a90a72 0x8c200ac5e9000e 0x5431c8005001e 0x9603d8026802b) (w 0x9a014c5f10c32 0x17c430c872900de 0x140dd801d0006 0x7c2f480150057)) (q (w 0x1400e86a90a72 0x4c014402d8bd2 0x542f4802d0c72 0xf52009c007000a) (w 0x1200ac0030036 0x3c07c800f0032 0x3b200cc013000a 0x7a40038005013a)))) (q (q (q (w 0x6600c80030026 0x1c00c880d1061 0xc25240078026 0x4e0018007009a) (w 0x16a00cc2310c71 0x64002401b8006 0x6c001832d02b6 0xaa009c013000e)) (q (w 0x1c196815b0bd2 0x84200cc0130006 0xdb428e83c700ea 0x1f4429b81cf0c32) (w 0x143a986a907aa 0x1c196815b0bd2 0x6420483670006 0x6c200cc0030026))) (q (q (w 0xa60028003037e 0x186401480270bcd 0x4c00285ef0c72 0xcb40ad80190bd2) (w 0x4e2878003000e 0x5600280150ea5 0x5431c80250009 0x56c30c85e90036)) (q (w 0x17c40018007065a 0x17a400287530cb6 0xc003832d02b6 0x3f40068012800f) (w 0xc0054007800e 0x20411680228017 0x2c31c801b0c0e 0x7c29c400b8c32)))))) (q (q (q (w 0x2c002822d0d52 0x24303400b8c32 0x19f410940098016 0xc3c2400b893e) (w 0x53c02a815c801b 0x58c08d8123001a 0x101c00d803901ce 0x7407e8007000a)) (q (w 0xd3a006c0030012 0x1bf428f84650632 0x215c15e85230772 0x197c2cb82130016) (w 0x6ec00686430022 0x188c0258081045a 0x1400482210c32 0x21c003400b8c0e))) (q (q (w 0x86c0ee8468801b 0x65401e800d0196 0x2c003800303d2 0x1442004c0090f2a) (w 0x1864004800502f6 0x1442d80008017 0x181c004800b0d62 0x5ea000c003005e)) (q (w 0x322002c017001e 0x1c002800981fa 0x1c00480210002 0x2740b440058002) (w 0xc00080050116 0xe 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h48 h55 h59 h67 h73 h95 h97 h112 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u82 Z1328 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3969⟩,⟨Z531,(R u126 Z1535 126),(R (R Z2961 u123 123) u125 125),Z531⟩,⟨Z782,Z1880,Z3498,Z782⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3749,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4053⟩,⟨Z613,(R u32 Z1627 32),(R (R u60 Z3097 60) u64 64),Z613⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3575,(R u82 Z910 82)⟩,⟨(R Z1155 u55 55),(R Z2193 u59 59),Z3806,(R Z1155 u55 55)⟩⟩,⟨⟨Z346,Z1447,Z2736,Z4128⟩,⟨(R u73 Z651 73),Z1764,(R u63 Z3246 63),(R u73 Z651 73)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3620,(R (R Z966 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2253,Z3858,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1490,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u73 (R u65 Z447 65) 73)⟩,⟨Z726,(R u98 Z1827 98),Z3341,Z726⟩,⟨Z1025,(R (R Z2088 u9 9) u33 33),Z3691,Z1025⟩,⟨Z1268,(R (R Z2355 u48 48) u62 62),Z3901,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1344,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3975⟩,⟨(R u73 Z542 73),(R u63 (R u32 Z1557 32) 63),(R u60 Z2969 60),(R u73 Z542 73)⟩,⟨(R u32 Z791 32),(R (R Z1900 u69 69) u97 97),Z3524,(R u32 Z791 32)⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3769,(R u18 Z1094 18)⟩⟩,⟨⟨Z310,(R u32 Z1399 32),(R u56 Z2654 56),Z4060⟩,⟨Z618,(R (R u32 Z1631 32) u64 64),(R u63 Z3138 63),Z618⟩,⟨Z924,(R u98 Z1944 98),Z3589,Z924⟩,⟨(R Z1176 u95 95),Z2198,Z3823,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1455,(R (R Z2750 u119 119) u125 125),Z4153⟩,⟨Z660,(R Z1769 u33 33),Z3319,Z660⟩,⟨(R u18 Z972 18),(R u56 Z2014 56),Z3637,(R u18 Z972 18)⟩,⟨Z1211,Z2276,Z3864,Z1211⟩⟩,⟨⟨(R u73 Z455 73),(R Z1498 u125 125),Z2917,(R u73 Z455 73)⟩,⟨Z748,(R u98 Z1837 98),Z3460,Z748⟩,⟨Z1039,(R u73 Z2094 73),Z3719,Z1039⟩,⟨(R u73 Z1277 73),Z2364,Z3923,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1364 u59 59),Z2604,Z4034⟩,⟨(R u73 Z550 73),(R u63 Z1569 63),(R (R Z3015 u114 114) u124 124),(R u73 Z550 73)⟩,⟨Z805,(R u34 Z1906 34),Z3540,Z805⟩,⟨(R u82 Z1113 82),Z2170,Z3784,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,(R u60 Z1404 60),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4108⟩,⟨Z632,(R u98 Z1736 98),(R u128 (R u126 Z3215 126) 128),Z632⟩,⟨Z937,Z1971,Z3596,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3830,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z403,Z1465,(R u56 Z2757 56),Z403⟩,⟨Z718,Z1789,Z3325,Z718⟩,⟨(R u82 Z999 82),Z2041,Z3644,(R u82 Z999 82)⟩,⟨Z1236,Z2300,Z3880,Z1236⟩⟩,⟨⟨Z498,(R u32 Z1502 32),(R Z2934 u59 59),Z498⟩,⟨Z752,Z1854,Z3467,Z752⟩,⟨(R Z1048 u17 17),(R u73 Z2106 73),Z3732,(R Z1048 u17 17)⟩,⟨(R u18 Z1297 18),(R u63 Z2394 63),(R (R Z3931 u48 48) u112 112),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R (R Z4041 u48 48) u112 112)⟩,⟨Z565,(R u32 Z1617 32),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z565⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1917 34),Z3559,(R (R Z829 u96 96) u112 112)⟩,⟨Z1141,Z2177,Z3791,Z1141⟩⟩,⟨⟨Z323,Z1423,(R Z2721 u55 55),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u73 Z645 73),Z1751,(R u126 Z3223 126),(R u73 Z645 73)⟩,⟨Z950,(R Z1984 u55 55),Z3616,Z950⟩,⟨(R u32 Z1190 32),(R u60 Z2226 60),Z3847,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1470,(R (R Z2802 u114 114) u120 120),(R u73 (R u65 Z440 65) 73)⟩,⟨Z722,Z1799,Z3333,Z722⟩,⟨(R u82 Z1009 82),Z2065,Z3683,(R u82 Z1009 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R Z2324 u111 111),Z3884,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z519,(R Z1525 u62 62),Z2947,Z519⟩,⟨(R (R Z775 u95 95) u111 111),Z1868,Z3491,(R (R Z775 u95 95) u111 111)⟩,⟨Z1064,(R u34 Z2122 34),Z3741,Z1064⟩,⟨(R u82 Z1316 82),(R u63 Z2401 63),(R (R Z3952 u48 48) u112 112),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3970⟩,⟨Z532,(R u126 Z1536 126),(R (R Z2964 u123 123) u125 125),Z532⟩,⟨(R u32 Z783 32),Z1881,Z3505,(R u32 Z783 32)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3756,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1394,(R (R Z2646 u119 119) u123 123),Z4055⟩,⟨Z615,(R (R u32 Z1628 32) u64 64),(R u63 Z3135 63),Z615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1938 98),Z3577,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1156,(R Z2194 u59 59),Z3810,Z1156⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1452,Z2745,(R (R Z4135 u48 48) u112 112)⟩,⟨Z654,Z1765,(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64),Z654⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3632,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),Z2258,Z3860,(R u32 Z1199 32)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1495 u95 95) u125 125),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u73 (R u65 Z449 65) 73)⟩,⟨Z729,(R u98 Z1828 98),Z3384,Z729⟩,⟨Z1027,(R (R Z2089 u9 9) u33 33),Z3704,Z1027⟩,⟨(R u73 Z1271 73),(R u126 Z2361 126),Z3902,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1349,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3976⟩,⟨Z544,(R u63 (R u32 Z1560 32) 63),(R (R Z2990 u50 50) u62 62),Z544⟩,⟨(R u32 Z794 32),(R (R Z1901 u69 69) u97 97),Z3536,(R u32 Z794 32)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3771,(R u82 Z1103 82)⟩⟩,⟨⟨Z314,(R u32 Z1400 32),(R u60 Z2656 60),Z4103⟩,⟨Z621,(R u34 Z1719 34),(R u63 Z3139 63),Z621⟩,⟨Z926,Z1955,Z3591,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),Z2205,Z3826,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1456,(R (R Z2752 u119 119) u125 125),Z353⟩,⟨(R u73 Z663 73),Z1777,Z3321,(R u73 Z663 73)⟩,⟨(R u18 Z981 18),(R u56 Z2017 56),Z3639,(R u18 Z981 18)⟩,⟨Z1214,Z2281,Z3866,Z1214⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1499 u95 95) u125 125),Z2920,(R u73 Z486 73)⟩,⟨Z749,(R u98 Z1839 98),Z3463,Z749⟩,⟨Z1043,Z2096,Z3722,Z1043⟩,⟨(R u73 Z1280 73),(R u126 Z2365 126),Z3924,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1366 u59 59),(R (R Z2615 u55 55) u59 59),Z4038⟩,⟨(R u73 Z551 73),(R u63 Z1571 63),(R u60 Z3085 60),(R u73 Z551 73)⟩,⟨Z808,(R u34 Z1910 34),Z3542,Z808⟩,⟨(R u82 Z1120 82),Z2172,Z3786,(R u82 Z1120 82)⟩⟩,⟨⟨Z318,(R u60 (R u32 Z1407 32) 60),Z2700,Z4109⟩,⟨Z633,(R u98 Z1739 98),(R u128 (R u126 Z3216 126) 128),Z633⟩,⟨(R Z940 u17 17),(R Z1979 u55 55),Z3602,(R Z940 u17 17)⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3835,Z1182⟩⟩,⟨⟨Z405,Z1467,(R (R Z2778 u50 50) u62 62),Z405⟩,⟨Z719,(R (R Z1794 u67 67) u97 97),Z3327,Z719⟩,⟨(R u82 Z1000 82),Z2044,Z3651,(R u82 Z1000 82)⟩,⟨Z1239,Z2302,Z3881,Z1239⟩⟩,⟨⟨(R Z511 u66 66),(R u32 Z1503 32),(R Z2935 u59 59),(R Z511 u66 66)⟩,⟨Z755,Z1860,Z3469,Z755⟩,⟨Z1051,(R u73 Z2109 73),Z3735,Z1051⟩,⟨(R u18 Z1299 18),(R u63 Z2396 63),Z3934,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1390 u95 95) u123 123),Z2636,Z4044⟩,⟨Z604,(R u32 Z1618 32),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z604⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z3560,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1151 u55 55),Z2179,Z3792,(R Z1151 u55 55)⟩⟩,⟨⟨Z334,Z1428,(R Z2722 u55 55),Z4119⟩,⟨Z647,Z1752,(R u126 (R Z3228 u125 125) 126),Z647⟩,⟨Z952,Z1997,Z3617,Z952⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u60 Z2231 60),Z3848,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1471,(R u56 Z2871 56),(R u73 (R u65 Z441 65) 73)⟩,⟨Z723,(R u34 Z1801 34),Z3335,Z723⟩,⟨(R u82 Z1011 82),Z2067,Z3684,(R u82 Z1011 82)⟩,⟨(R u73 Z1264 73),(R (R Z2325 u111 111) u125 125),Z3885,(R u73 Z1264 73)⟩⟩,⟨⟨Z522,Z1532,Z2948,Z522⟩,⟨(R (R Z776 u95 95) u111 111),Z1872,Z3493,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2128 34),Z3742,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R u63 Z2402 63),Z3963,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1331 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3971⟩,⟨(R u73 Z539 73),(R u126 Z1545 126),Z2965,(R u73 Z539 73)⟩,⟨(R u32 Z785 32),Z1886,Z3517,(R u32 Z785 32)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3763,(R u18 Z1083 18)⟩⟩,⟨⟨Z302,(R u32 Z1395 32),Z2647,(R (R Z4056 u48 48) u112 112)⟩,⟨Z616,(R (R u32 Z1629 32) u64 64),(R u63 Z3136 63),Z616⟩,⟨Z917,(R u98 Z1942 98),Z3578,Z917⟩,⟨Z1158,(R Z2195 u59 59),Z3813,Z1158⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1453,(R (R Z2747 u119 119) u125 125),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u73 Z656 73),Z1766,Z3317,(R u73 Z656 73)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3633,(R (R Z969 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2270 u112 112) u124 124),Z3861,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1496 u95 95) u125 125),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u73 (R u65 Z450 65) 73)⟩,⟨Z735,(R u98 Z1829 98),Z3385,Z735⟩,⟨Z1037,Z2091,Z3706,Z1037⟩,⟨(R u73 Z1273 73),Z2362,(R (R Z3909 u48 48) u112 112),(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨Z184,Z1355,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3978⟩,⟨Z545,(R u63 (R u32 Z1562 32) 63),(R u126 Z2997 126),Z545⟩,⟨(R Z799 u48 48),(R (R Z1903 u69 69) u97 97),Z3538,(R Z799 u48 48)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3773,(R u82 Z1107 82)⟩⟩,⟨⟨Z315,(R u60 (R u32 Z1401 32) 60),(R u60 (R u56 Z2664 56) 60),Z4104⟩,⟨Z622,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3140 63),Z622⟩,⟨Z934,Z1958,Z3593,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3828,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z401,Z1457,Z2753,Z401⟩,⟨Z671,Z1778,Z3323,Z671⟩,⟨(R u82 Z997 82),(R u56 Z2021 56),Z3641,(R u82 Z997 82)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2297,Z3868,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u73 Z489 73),Z1500,Z2922,(R u73 Z489 73)⟩,⟨Z750,(R u98 Z1841 98),Z3464,Z750⟩,⟨(R Z1044 u17 17),Z2102,Z3724,(R Z1044 u17 17)⟩,⟨(R u18 Z1290 18),(R u126 Z2374 126),Z3928,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1367 u59 59),(R (R Z2616 u55 55) u59 59),Z4039⟩,⟨(R u73 Z554 73),(R u63 Z1572 63),(R u60 Z3086 60),(R u73 Z554 73)⟩,⟨Z814,(R u34 Z1911 34),Z3543,Z814⟩,⟨Z1129,Z2174,Z3787,Z1129⟩⟩,⟨⟨Z320,(R u60 (R u32 Z1412 32) 60),Z2709,Z4111⟩,⟨Z634,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 (R u126 Z3218 126) 128),Z634⟩,⟨(R Z941 u17 17),(R Z1982 u55 55),Z3613,(R Z941 u17 17)⟩,⟨(R u56 Z1186 56),(R (R Z2222 u111 111) u123 123),Z3837,(R u56 Z1186 56)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1468,(R u126 Z2787 126),(R u73 (R u65 Z434 65) 73)⟩,⟨Z720,(R (R Z1795 u67 67) u97 97),Z3328,Z720⟩,⟨(R u82 Z1007 82),(R (R Z2058 u112 112) u120 120),Z3665,(R u82 Z1007 82)⟩,⟨Z1248,Z2307,Z3882,Z1248⟩⟩,⟨⟨Z512,(R u32 Z1512 32),(R Z2938 u59 59),Z512⟩,⟨(R (R Z773 u95 95) u111 111),Z1866,Z3471,(R (R Z773 u95 95) u111 111)⟩,⟨Z1053,Z2117,Z3737,Z1053⟩,⟨(R u18 Z1303 18),(R u63 Z2398 63),Z3944,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z287,(R Z1391 u123 123),(R (R Z2641 u119 119) u123 123),Z4045⟩,⟨Z610,(R u32 Z1620 32),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z610⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3572,(R u82 Z906 82)⟩,⟨(R Z1153 u55 55),Z2185,Z3801,(R Z1153 u55 55)⟩⟩,⟨⟨Z335,(R (R Z1442 u96 96) u124 124),(R Z2724 u55 55),(R (R Z4124 u48 48) u112 112)⟩,⟨Z648,Z1754,(R u63 Z3239 63),Z648⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3618,Z961⟩,⟨(R u56 Z1192 56),(R u60 Z2233 60),Z3849,(R u56 Z1192 56)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1473,(R u56 Z2872 56),(R u73 (R u65 Z443 65) 73)⟩,⟨Z724,(R u34 Z1810 34),Z3337,Z724⟩,⟨(R u82 Z1012 82),Z2070,Z3686,(R u82 Z1012 82)⟩,⟨Z1265,(R (R Z2326 u111 111) u125 125),Z3886,Z1265⟩⟩,⟨⟨Z529,(R u126 Z1533 126),(R (R Z2959 u123 123) u125 125),Z529⟩,⟨Z777,(R Z1874 u33 33),Z3495,Z777⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2131 34),Z3745,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),Z2488,Z3964,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1341,Z2525,(R (R Z3972 u48 48) u112 112)⟩,⟨(R u73 Z541 73),(R u126 Z1546 126),(R u60 Z2968 60),(R u73 Z541 73)⟩,⟨(R u32 Z789 32),Z1892,Z3521,(R u32 Z789 32)⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3765,(R u18 Z1089 18)⟩⟩,⟨⟨Z306,(R u60 Z1398 60),(R u60 (R u56 Z2652 56) 60),Z4059⟩,⟨Z617,(R (R u32 Z1630 32) u64 64),(R u63 Z3137 63),Z617⟩,⟨Z922,(R u98 Z1943 98),Z3579,Z922⟩,⟨Z1167,(R Z2196 u59 59),Z3817,Z1167⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1454,(R (R Z2748 u119 119) u125 125),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u73 Z657 73),(R Z1768 u33 33),Z3318,(R u73 Z657 73)⟩,⟨(R u18 Z971 18),Z2011,Z3635,(R u18 Z971 18)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2275 u112 112) u124 124),Z3862,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1497 u95 95) u125 125),Z2912,(R u73 (R u65 Z452 65) 73)⟩,⟨Z747,(R u98 Z1836 98),Z3446,Z747⟩,⟨Z1038,Z2093,Z3716,Z1038⟩,⟨Z1274,(R u126 Z2363 126),Z3919,Z1274⟩⟩⟩,⟨⟨⟨Z185,(R Z1363 u59 59),Z2594,(R (R Z4025 u48 48) u112 112)⟩,⟨Z548,(R u63 (R u32 Z1563 32) 63),(R u126 Z2998 126),Z548⟩,⟨Z804,(R (R Z1904 u69 69) u97 97),Z3539,Z804⟩,⟨(R u82 Z1109 82),Z2166,Z3774,(R u82 Z1109 82)⟩⟩,⟨⟨Z316,(R u60 Z1403 60),(R u60 (R u56 Z2665 56) 60),(R (R Z4105 u48 48) u112 112)⟩,⟨Z628,(R u98 Z1735 98),(R u128 (R u126 Z3214 126) 128),Z628⟩,⟨Z935,Z1965,Z3594,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3829,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z402,Z1464,(R u56 Z2756 56),Z402⟩,⟨Z709,Z1780,Z3324,Z709⟩,⟨(R u82 Z998 82),(R Z2033 u48 48),Z3642,(R u82 Z998 82)⟩,⟨Z1235,Z2299,Z3875,Z1235⟩⟩,⟨⟨Z497,(R u32 Z1501 32),(R Z2933 u59 59),Z497⟩,⟨Z751,Z1852,Z3465,Z751⟩,⟨(R Z1046 u17 17),(R u73 Z2103 73),Z3726,(R Z1046 u17 17)⟩,⟨(R u18 Z1293 18),(R u126 Z2375 126),Z3929,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1388 u95 95),(R (R Z2619 u55 55) u59 59),Z4040⟩,⟨Z557,(R u63 Z1573 63),(R u60 Z3087 60),Z557⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1916 34),Z3553,(R (R Z827 u96 96) u112 112)⟩,⟨Z1135,Z2175,Z3789,Z1135⟩⟩,⟨⟨Z322,(R u60 (R u32 Z1413 32) 60),Z2710,Z4114⟩,⟨(R Z640 u9 9),Z1746,(R u128 (R u126 Z3219 126) 128),(R Z640 u9 9)⟩,⟨Z948,(R Z1983 u55 55),Z3614,Z948⟩,⟨(R u56 Z1189 56),Z2223,Z3845,(R u56 Z1189 56)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1469,(R u126 Z2788 126),(R u73 (R u65 Z437 65) 73)⟩,⟨Z721,(R (R Z1796 u67 67) u97 97),Z3331,Z721⟩,⟨(R u82 Z1008 82),Z2064,Z3670,(R u82 Z1008 82)⟩,⟨(R (R Z1259 u9 9) u17 17),(R (R Z2323 u111 111) u125 125),Z3883,(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨Z518,(R u32 Z1514 32),Z2946,Z518⟩,⟨(R (R Z774 u95 95) u111 111),Z1867,Z3488,(R (R Z774 u95 95) u111 111)⟩,⟨Z1058,(R u34 Z2119 34),Z3739,Z1058⟩,⟨(R u18 Z1306 18),(R u63 Z2399 63),Z3945,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4047⟩,⟨Z612,(R u32 Z1623 32),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z612⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3574,(R u82 Z907 82)⟩,⟨(R Z1154 u55 55),(R Z2191 u59 59),Z3803,(R Z1154 u55 55)⟩⟩,⟨⟨Z336,(R (R Z1446 u96 96) u124 124),(R Z2726 u55 55),Z4127⟩,⟨(R u73 Z650 73),Z1763,(R u63 Z3240 63),(R u73 Z650 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2006 u111 111),Z3619,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1196 32),(R Z2245 u48 48),Z3854,(R u32 Z1196 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1481,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u73 (R u65 Z446 65) 73)⟩,⟨Z725,(R u98 Z1826 98),Z3339,Z725⟩,⟨Z1023,Z2076,Z3688,Z1023⟩,⟨(R u73 Z1267 73),(R (R Z2328 u111 111) u125 125),Z3897,(R u73 Z1267 73)⟩⟩,⟨⟨Z530,Z1534,(R (R Z2960 u123 123) u125 125),Z530⟩,⟨(R u32 Z780 32),(R Z1875 u33 33),Z3496,(R u32 Z780 32)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2134 34),Z3746,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),Z2499,Z3965,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
