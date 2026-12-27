import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 868387) (lf 90119) (lf 90119)) (lf 127005875314855) (lf 12322848423588720623686) (lf 1941693)) (node (node (lf 43432789794823) (lf 15435874394) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 12617996333166656897094) (lf 3277113)) (node (lf 10671562887) (lf 1515577) (lf 53332555800609) (lf 3211625)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 62129722712141) (lf 95667712540696))) (node (node (node (lf 1171591) (lf 126455514972206) (lf 1171591) (lf 1171591)) (lf 11879653543) (lf 62127843434513) (lf 3326211)) (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3178821)) (node (lf 963870386419810438) (lf 136901614297241) (lf 860261) (lf 3482023)) (node (lf 53328528777233) (lf 7047028807) (lf 13577380161132188794928) (lf 10940022812))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 95669055742114) (lf 50033618231379) (lf 3490077)) (node (lf 7674638256168252850316) (lf 63225610002451) (lf 977398781112287384) (lf 3162451)) (node (lf 50029859676187) (lf 499741) (lf 1044962122311188646) (lf 3219847)) (node (lf 417827) (lf 58829979639883) (lf 2007157) (lf 10940039198))) (node (node (node (lf 95118293082253) (lf 13825294414) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 7852433491) (lf 3309863)) (node (lf 1220629) (lf 12148170901) (lf 12839352759550854397980) (lf 3244381)) (node (lf 86871821664394) (lf 11953940565911115726914) (lf 132506789404841) (lf 9664225296)) (node (lf 1876149) (lf 7315628109) (lf 13872528070710125068344) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 933923) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 114912858267791) (lf 1056863)) (node (node (lf 81605370651179753903570950) (lf 16643981402) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 96218677297294) (lf 14564384979) (lf 3440955)) (node (lf 14429659271) (lf 8120639543) (lf 106390194929471084095537232) (lf 3391851)) (node (lf 1318945) (lf 113812943986823) (lf 16175177933) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 136351119769646) (lf 1630343) (lf 1630343)) (lf 11879653513) (lf 53331750363153) (lf 3514795)) (node (node (lf 113811198828687) (lf 16643981413) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 53332287234073) (lf 3293509)) (node (lf 10330573028833030774804) (lf 1116994424494424216) (lf 1908965) (lf 3424627)) (node (lf 6509830169) (lf 14027399367) (lf 132507057660081) (lf 113260167282716))) (node (node (node (lf 13624254603) (lf 1876035) (lf 13624254603) (lf 13624254603)) (lf 3288703019) (lf 50033618214931) (lf 3440927)) (node (lf 1812111379) (lf 98968060313746) (lf 51133398212635) (lf 3473751)) (node (lf 2080595987) (lf 4094107681) (lf 66528037642343) (lf 3408255)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 13724918087123332661300) (lf 113260301500446))) (node (node (node (lf 918820095555379338) (lf 14362034262) (lf 918820095555379338) (lf 918820095555379338)) (lf 8707709976289488486540) (lf 7852499029) (lf 3457327)) (node (lf 86321931657363) (lf 16443187381) (lf 121510263619740) (lf 3375457)) (node (lf 6936696433977169445004) (lf 1745101) (lf 136905372803241) (lf 9664462864)) (node (lf 56628003282983) (lf 15906480331) (lf 136905641107641) (lf 13825761358)))) (node (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 114363102445710) (lf 1056889)) (node (node (lf 87420906365063) (lf 868448) (lf 87420906365063) (lf 87420906365063)) (lf 3288719377) (lf 1777753) (lf 3350935)) (node (lf 14429905043) (lf 3825541145) (lf 1859683) (lf 3539307)) (node (lf 2214846489) (lf 127007486173319) (lf 1080994217999302828) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 12214550582) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 132505178595529) (lf 3293455)) (node (node (lf 1187857) (lf 15435972710) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 136903762043093) (lf 3342663)) (node (lf 12416393365) (lf 3422904347) (lf 57731273482311) (lf 3277173)) (node (lf 88521357598865) (lf 14564335817) (lf 132506990543024) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 933955) (lf 11476885643) (lf 11476885643)) (lf 3288702989) (lf 118211795902611) (lf 3178789)) (node (lf 1220755) (lf 4094074931) (lf 12765570287955624935450) (lf 3342681)) (node (lf 6107160603) (lf 1441222253529727024) (lf 66527500754985) (lf 3539327)) (node (lf 1384611) (lf 13826089098) (lf 1117027413064843444) (lf 10604027934))) (node (node (node (lf 25839664226311) (lf 126458199326806) (lf 25839664226311) (lf 25839664226311)) (lf 25841409253391) (lf 14295916693) (lf 3162419)) (node (lf 117110136316053) (lf 1499191) (lf 6510338079) (lf 3539297)) (node (lf 8117414155484147122316) (lf 1630279) (lf 9150666052578913616040) (lf 9664544784)) (node (lf 56628003266567) (lf 14027432077) (lf 136905573990584) (lf 1335386)))) (node (node (node (node (lf 2617368583) (lf 11677679662) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 53331750412361) (lf 3162371)) (node (node (lf 113810124972175) (lf 15435874405) (lf 113810124972175) (lf 113810124972175)) (lf 7583703085) (lf 53332287348809) (lf 3473729)) (node (lf 14429905031) (lf 101717107974297) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 6509830175) (lf 1035945575462789254) (lf 62129722499121) (lf 10201481240))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 7181033515) (lf 132505178546321) (lf 3375385)) (node (node (lf 114910844690577) (lf 16643981418) (lf 114910844690577) (lf 114910844690577)) (lf 3691421747) (lf 136903762043033) (lf 3440975)) (node (lf 119307280490633) (lf 172626681348122) (lf 1612345298024710182) (lf 3375481)) (node (lf 88521156264080) (lf 15638012041) (lf 1666395641519816786) (lf 131951865233436))) (node (node (node (lf 86321394720907) (lf 13825212494) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 14363025554) (lf 3309861)) (node (lf 1269907) (lf 7852204085) (lf 53332555817037) (lf 3473755)) (node (lf 87421711769747) (lf 581699) (lf 108807751456828358694338600) (lf 9663963152)) (node (lf 1482921) (lf 7315497035) (lf 66528305946681) (lf 131951999451166))) (node (node (node (lf 25840603750411) (lf 136353804124246) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 16443416725) (lf 3473719)) (node (lf 954862087519248530) (lf 170428060852262) (lf 6376054863) (lf 3424615)) (node (lf 1288081172622204954) (lf 47834057990151) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 2007277) (lf 1335397))))) (node (node (node (node (node (lf 155655) (lf 1335402) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 12322848423588720623630) (lf 1810621)) (node (node (lf 43433863536647) (lf 868442) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688294) (lf 1540282755513507922) (lf 3326265)) (node (lf 12282224793) (lf 3825655861) (lf 70925010313297) (lf 3260777)) (node (lf 10805829775) (lf 98531217821732469624815622) (lf 62129722712109) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 11677810734) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 62128917192781) (lf 3350935)) (node (node (lf 96217938911367) (lf 16108003440) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 66526963769429) (lf 3195205)) (node (lf 1253401) (lf 136901614280857) (lf 893029) (lf 3506545)) (node (lf 6509830173) (lf 5973352521) (lf 13577380161131920359472) (lf 95667980976156))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (lf 94569476931722) (lf 63227757764691) (lf 3522845)) (node (lf 7674638256168252850312) (lf 7717937171) (lf 1117012018828214424) (lf 3359063)) (node (lf 1946378259) (lf 12685058205) (lf 127558852591782) (lf 3416479)) (node (lf 811043) (lf 50033081278475) (lf 66528306159701) (lf 95668115193886))) (node (node (node (lf 112710479126669) (lf 131955220676686) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 6241853525) (lf 3244331)) (node (lf 15944596496403) (lf 16443154611) (lf 12839366271999003951132) (lf 3277149)) (node (lf 1286173) (lf 1679561) (lf 136904835915977) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 6241755149) (lf 13872528070709319761976) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 1335410) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 114363102478534) (lf 25636634718)) (node (node (lf 87420906365067) (lf 827488) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 14564384967) (lf 3473723)) (node (lf 14429905049) (lf 66524279136281) (lf 106390194929471084095537184) (lf 3441003)) (node (lf 18144022470681) (lf 127008023060679) (lf 16175177901) (lf 10201284632))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 62128917192721) (lf 3547567)) (node (node (lf 6420178585566483398790) (lf 16644874360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 66526963769369) (lf 3342661)) (node (lf 10330573028833030774792) (lf 4094058539) (lf 1941733) (lf 3506547)) (node (lf 6509830161) (lf 14564270279) (lf 132506789224625) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 15435874371) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 63227757748243) (lf 3473695)) (node (lf 5570207763) (lf 100067571941522) (lf 50033349713947) (lf 3490135)) (node (lf 50029859659795) (lf 4094042145) (lf 62129454243913) (lf 3441023)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 16712114389) (lf 117658348077086))) (node (node (node (lf 918828891648401546) (lf 14362083414) (lf 918828891648401546) (lf 918828891648401546)) (lf 1433647) (lf 14564368595) (lf 3506479)) (node (lf 117108525670547) (lf 16443220149) (lf 6510338139) (lf 3440993)) (node (lf 8117288054694580748428) (lf 1876173) (lf 132506789159081) (lf 9664503824)) (node (lf 56628540153895) (lf 13758980237) (lf 136904835801273) (lf 14362001443)))) (node (node (node (node (lf 89070240874630) (lf 11677491246) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 113813011087502) (lf 8657969249)) (node (node (lf 96216999387271) (lf 16107044960) (lf 96216999387271) (lf 96216999387271)) (lf 7583703087) (lf 53332287348821) (lf 3375425)) (node (lf 12282224775) (lf 8120639529) (lf 63229100089443) (lf 3178861)) (node (lf 53328528793625) (lf 127008023044231) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 12214599734) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154485291) (lf 114912858284177) (lf 3326223)) (node (node (lf 82209907429036952849055752) (lf 136354877866086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1080961229026328744) (lf 119311441764505) (lf 3342667)) (node (lf 14563877013) (lf 172627352502314) (lf 1612345848116297798) (lf 3309941)) (node (lf 88521223381137) (lf 15638077641) (lf 132506722107568) (lf 15369207836))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 14363033811) (lf 3195173)) (node (lf 10403094675) (lf 7852171315) (lf 12765570287405265141786) (lf 3359067)) (node (lf 6107127827) (lf 1441222253529727008) (lf 66528037642313) (lf 83572547584016)) (node (lf 1417379) (lf 1679437) (lf 2039929) (lf 15369224222))) (node (node (node (lf 25840603766799) (lf 14362165334) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417126) (lf 14832836821) (lf 3359031)) (node (lf 117110136348821) (lf 31339772796967) (lf 6376087639) (lf 3162467)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 59930565173323) (lf 131951059927056)) (node (lf 56628540137479) (lf 15906611405) (lf 1121530463204868280) (lf 786467)))) (node (node (node (node (lf 4764852231) (lf 11677728814) (lf 4764852231) (lf 4764852231)) (lf 3288670217) (lf 44535523123217) (lf 3187075)) (node (node (lf 113811198713999) (lf 15436914790) (lf 113811198713999) (lf 113811198713999)) (lf 3288670225) (lf 66526963769431) (lf 3506497)) (node (lf 819742003801768070) (lf 136901614297269) (lf 15302680738) (lf 3285391)) (node (lf 2214830105) (lf 1646665) (lf 62129454063665) (lf 136349643374616))) (node (node (node (lf 2885804043) (lf 12214681654) (lf 2885804043) (lf 2885804043)) (lf 7181000715) (lf 941365585509941392) (lf 3490073)) (node (node (lf 6493974569610265067656) (lf 16107061360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7717953587) (lf 136903762026649) (lf 3457359)) (node (lf 7969822190145161560200) (lf 1548349) (lf 128108608413863) (lf 3424633)) (node (lf 1335331) (lf 1663051) (lf 1666395641519816754) (lf 10469916700))) (node (node (node (lf 95117487743115) (lf 13825253454) (lf 95117487743115) (lf 95117487743115)) (lf 15906218155) (lf 1744981) (lf 3326245)) (node (lf 1466515) (lf 4094074901) (lf 53332555816989) (lf 3490139)) (node (lf 87421711769739) (lf 614467) (lf 108807751488355205353373736) (lf 10939924496)) (node (lf 1876137) (lf 6241787981) (lf 66527500640313) (lf 10604134430))) (node (node (node (lf 43432789794827) (lf 786522) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 9003002018649834406036) (lf 3506487)) (node (lf 10671562899) (lf 170427993702438) (lf 6376054815) (lf 3457383)) (node (lf 10551960966121102983182) (lf 56630151012359) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 100617059377319) (lf 44535523139655) (lf 2007261) (lf 1876131))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 12322848423588720590862) (lf 16443613405)) (node (node (lf 43433863667727) (lf 16107044954) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688270) (lf 1540282755513507910) (lf 3359035)) (node (lf 14429708441) (lf 3825655849) (lf 53332555735073) (lf 3309929)) (node (lf 10671579279) (lf 118211393167559) (lf 13429720636300764741676) (lf 10201096216))) (node (node (node (lf 13355835527) (lf 131953073193006) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 53331750395921) (lf 3449251)) (node (node (lf 113810124955783) (lf 933989) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 53332287332377) (lf 3227973)) (node (lf 48932092846101) (lf 136901614182553) (lf 958565) (lf 3539313)) (node (lf 2214797329) (lf 7047094345) (lf 132507057856721) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 737347) (lf 10403029131) (lf 10403029131)) (lf 95668988559498) (lf 63228026200147) (lf 3359007)) (node (lf 7674638256168252833928) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3408215)) (node (lf 50029725442067) (lf 12684992669) (lf 127008761233574) (lf 3359103)) (node (lf 1368227) (lf 58829174300683) (lf 66528306159669) (lf 100066161770526))) (node (node (node (lf 112711552868493) (lf 13825359950) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 7852466261) (lf 3359023)) (node (lf 46731190542357) (lf 12685090997) (lf 14832803997) (lf 3293533)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 136904835915945) (lf 117657408552976)) (node (lf 1368103) (lf 14027432139) (lf 136905641238745) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 936862535504150670) (lf 8658034801)) (node (node (lf 96216999387275) (lf 1876064) (lf 96216999387275) (lf 96216999387275)) (lf 3288719405) (lf 14430134471) (lf 3506491)) (node (lf 12282224787) (lf 3825639449) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 2214846493) (lf 127008023109831) (lf 132507057627309) (lf 10201333784))) (node (node (node (lf 92918464454791) (lf 113261912113206) (lf 92918464454791) (lf 92918464454791)) (lf 15637881001) (lf 132505178595533) (lf 3383707)) (node (node (lf 7600770206283894702214) (lf 15435907174) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030833297) (lf 103971162662587912732344344) (lf 3162439)) (node (lf 10805780629) (lf 4094058523) (lf 2007269) (lf 3178869)) (node (lf 88521357631641) (lf 15638012103) (lf 132506990739664) (lf 10469720092))) (node (node (node (lf 11476787339) (lf 868419) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 63228026183699) (lf 3490079)) (node (lf 3422773267) (lf 1482805) (lf 12765570287955625001034) (lf 3539287)) (node (lf 2080595979) (lf 3825606689) (lf 62129454243881) (lf 3473791)) (node (lf 368681) (lf 113813212455051) (lf 16712114357) (lf 10603937822))) (node (node (node (lf 1171471) (lf 14362124374) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 14832804051) (lf 3522863)) (node (lf 99516339658901) (lf 16443154581) (lf 6510338135) (lf 3490145)) (node (lf 8117414157133615939732) (lf 1876181) (lf 8855486620552901755048) (lf 15369109520)) (node (lf 30239724199943) (lf 14832771277) (lf 136905574121688) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 113261375242286) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 1712209) (lf 1056881)) (node (node (lf 113809185431687) (lf 933984) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 66526426882133) (lf 3408193)) (node (lf 14429708423) (lf 8120639513) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 2214846481) (lf 963883583378350214) (lf 62129722695761) (lf 10201415704))) (node (node (node (lf 900812294652502150) (lf 12214640694) (lf 900812294652502150) (lf 900812294652502150)) (lf 7181017131) (lf 132505178595473) (lf 3490065)) (node (node (lf 97316511015053) (lf 16107044970) (lf 97316511015053) (lf 97316511015053)) (lf 1080961228892078224) (lf 136903762043081) (lf 3359055)) (node (lf 12416458905) (lf 172627352502298) (lf 1612345848116297766) (lf 3342709)) (node (lf 88521290514576) (lf 14027399305) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 117661972979858) (lf 3227941)) (node (lf 12013707411) (lf 4094107701) (lf 1810525) (lf 3391835)) (node (lf 6107127819) (lf 1441222253529661472) (lf 66528037642281) (lf 85771570872336)) (node (lf 1482915) (lf 5436448843) (lf 66528306077785) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 131955757547606) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417102) (lf 16443449557) (lf 3408183)) (node (lf 810733705035423890) (lf 1396146674501828646) (lf 6376087631) (lf 3342691)) (node (lf 1302559) (lf 56630151028807) (lf 59930565173291) (lf 9664610320)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 136904768684216) (lf 1335392)))) (node (node (node (node (lf 4765048839) (lf 11677769774) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 62128917192783) (lf 3195139)) (node (node (lf 96217938911371) (lf 868453) (lf 96217938911371) (lf 96217938911371)) (lf 7583703081) (lf 53332287348761) (lf 3522881)) (node (lf 963857191877623942) (lf 101717107875993) (lf 1876069) (lf 3375473)) (node (lf 53328528777241) (lf 5436416071) (lf 13577380161132188991568) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 131953610063926) (lf 5033287691) (lf 5033287691)) (lf 90068884478223274941366282) (lf 1080978823225868432) (lf 3162395)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 136903761928345) (lf 3490127)) (node (lf 1269787) (lf 499765) (lf 127558852821190) (lf 3449251)) (node (lf 319523) (lf 50033081294923) (lf 1666395641519685682) (lf 136349911810076))) (node (node (node (lf 112709673787531) (lf 15369617486) (lf 112709673787531) (lf 112709673787531)) (lf 12685025453) (lf 5973385299) (lf 3162407)) (node (lf 1728659) (lf 7852236853) (lf 53332555767837) (lf 3539291)) (node (lf 86871888846994) (lf 680003) (lf 136905372803303) (lf 95667175669776)) (node (lf 1482925) (lf 7315529805) (lf 13872528070710125199448) (lf 136350046027806))) (node (node (node (lf 43433863536651) (lf 827482) (lf 43433863536651) (lf 43433863536651)) (lf 97318524477583) (lf 1761367) (lf 3522871)) (node (lf 12282175635) (lf 12416639143) (lf 6375989279) (lf 3506535)) (node (lf 1288081172622204942) (lf 56630687883271) (lf 1630361895557480490) (lf 10200834072)) (node (lf 127005338443943) (lf 44535523139599) (lf 2007229) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 12322848423038629232654) (lf 134156258083004)) (node (node (lf 81604190059559036492267526) (lf 933978) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 96768768655502) (lf 1540282755446358086) (lf 3391803)) (node (lf 12282175623) (lf 3825655833) (lf 53332287299617) (lf 3342697)) (node (lf 87971601793166) (lf 127007486189767) (lf 13429734148748914294828) (lf 113259898847256))) (node (node (node (lf 1368199) (lf 11677876270) (lf 1368199) (lf 1368199)) (lf 12416589993) (lf 62128917192777) (lf 3482023)) (node (node (lf 113811198697607) (lf 1876082) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 66526963769417) (lf 3260741)) (node (lf 48932092846089) (lf 833265998702641304) (lf 1876195) (lf 3391859)) (node (lf 53328528744465) (lf 7047159881) (lf 132507057856689) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 786499) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 63228026216531) (lf 3408159)) (node (lf 1204243) (lf 100617462112403) (lf 51133398278171) (lf 3424599)) (node (lf 6107144219) (lf 4094107697) (lf 1908841) (lf 3383707)) (node (lf 1400995) (lf 58829979607051) (lf 13724904574675183108148) (lf 10603749406))) (node (node (node (lf 112711552966797) (lf 136353267253326) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 5973385237) (lf 3440943)) (node (lf 10182981059645284720658) (lf 12416622741) (lf 14832738461) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 136905372803273) (lf 9664413712)) (node (lf 30239724216359) (lf 14832738507) (lf 136905641238713) (lf 13825064995)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 114363102478478) (lf 8658034785)) (node (node (lf 113809185431691) (lf 15435874400) (lf 113809185431691) (lf 113809185431691)) (lf 3288719401) (lf 118761685926086) (lf 3522875)) (node (lf 14429708435) (lf 8120639541) (lf 106390194929471083827036192) (lf 3506539)) (node (lf 18144022437905) (lf 118211393151111) (lf 15906480301) (lf 10201374744))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 114912858316945) (lf 3211535)) (node (node (lf 7600842271574514024582) (lf 131956831289446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030800529) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 10268876937) (lf 4093992987) (lf 1892455) (lf 3228021)) (node (lf 88521357631633) (lf 13490512009) (lf 132506990739632) (lf 10469769244))) (node (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (lf 4094042157) (lf 102158438002440724053245970) (lf 3522847)) (node (lf 5570256915) (lf 3825639475) (lf 12765570287955625000986) (lf 3211609)) (node (lf 50029859659787) (lf 1441184869865881632) (lf 66527500755017) (lf 3506559)) (node (lf 10773348927599370633250) (lf 13691871370) (lf 16443416757) (lf 10603986974))) (node (node (node (lf 17043571204103) (lf 15369683030) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 16443416787) (lf 3211569)) (node (lf 117108525703317) (lf 9002857885867424759956) (lf 6510338127) (lf 3514795)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 56628540203047) (lf 15906513101) (lf 136905574121656) (lf 737315)))) (node (node (node (node (lf 1006706695) (lf 117659421818926) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 53331750412365) (lf 1056865)) (node (node (lf 96217938927759) (lf 16643981408) (lf 96217938927759) (lf 96217938927759)) (lf 3288702993) (lf 48934106603545) (lf 3440961)) (node (lf 14429905055) (lf 94300641405253634983526424) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 62129722695729) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 15369420854) (lf 1138699) (lf 1138699)) (lf 3154468875) (lf 132505178579089) (lf 3277077)) (node (node (lf 114909770817679) (lf 933994) (lf 114909770817679) (lf 114909770817679)) (lf 1466419) (lf 119311441666201) (lf 3408207)) (node (lf 14563877001) (lf 172627352436762) (lf 1612345848116068390) (lf 3252619)) (node (lf 88521290481808) (lf 15638143177) (lf 64329148555347) (lf 10469851164))) (node (node (node (lf 7453250302387237781643) (lf 13825163342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 14228807826) (lf 3260709)) (node (lf 14161191059) (lf 3825639445) (lf 53332555817045) (lf 3440987)) (node (lf 85232590831888008332066826) (lf 1441222253261226016) (lf 108807456308923179341512744) (lf 86871082516496)) (node (lf 1417385) (lf 6241755211) (lf 66528306077753) (lf 10604068894))) (node (node (node (lf 43433863553039) (lf 14362230870) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 14564368533) (lf 3424567)) (node (lf 954862087250813074) (lf 170428060852274) (lf 6376087583) (lf 3408231)) (node (lf 18144022454287) (lf 56630687948871) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 1876003)))) (node (node (node (node (lf 13355786375) (lf 15369355310) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 53331750412305) (lf 3293443)) (node (node (lf 113810124955787) (lf 1876074) (lf 113810124955787) (lf 113810124955787)) (lf 7583703057) (lf 48934106505241) (lf 3547567)) (node (lf 963870386017157254) (lf 136901614297257) (lf 827491) (lf 3457393)) (node (lf 2214830097) (lf 5973286983) (lf 13577380161132188991536) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 12214747190) (lf 2885902347) (lf 2885902347)) (lf 96218878664843) (lf 1728595) (lf 3391773)) (node (node (lf 7674638247921714299016) (lf 16643981426) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7717969971) (lf 1117012018962530504) (lf 3539279)) (node (lf 2080612379) (lf 499757) (lf 127558852821158) (lf 3187075)) (node (lf 352291) (lf 58829979623499) (lf 1666395090623021106) (lf 10603487262))) (node (node (node (lf 95118293049483) (lf 126457662455886) (lf 95118293049483) (lf 95118293049483)) (lf 11879686285) (lf 6241820755) (lf 3211559)) (node (lf 12013756563) (lf 12685058227) (lf 53332555702301) (lf 3178845)) (node (lf 86871888846986) (lf 811075) (lf 132506789404873) (lf 100065222246416)) (node (lf 1876141) (lf 5436448781) (lf 13872528070710125199416) (lf 11677319203))) (node (node (node (lf 25840603750407) (lf 1876058) (lf 25840603750407) (lf 25840603750407)) (lf 96218744414351) (lf 48934106587207) (lf 3211577)) (node (lf 14429659283) (lf 101167352135846) (lf 53332555800657) (lf 3539303)) (node (lf 1288081172555055118) (lf 98530627489893313900199942) (lf 1941613) (lf 10939990040)) (node (lf 100616656707719) (lf 44535523106831) (lf 1941725) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23063b482951035 0x1d72461c5230b09 0x1002462c29f0526 0x14ca463c41d09de) (w 0x14d2464c35906be 0xdba465c1bd0386 0xea420748cd8762 0x1d1c32248cf8826)) (q (w 0x199e39e86668c8b 0x23464478549112d 0x1a4a469c4ab0f25 0x12ac3cb48d58e8e) (w 0x5e246bc8bd1126 0x236e0cc88d982a2 0x237644487dd09d6 0x223a34ec62b0d39))) (q (q (w 0x1a6a469c8b311a6 0x237e32683570c52 0x1a5c39dc73d0e75 0x238625b836e8d2f) (w 0x143a332c7470cc9 0x1772471c19909e2 0x1d1430548e58a92 0x1d1c39c462d8c5a)) (q (w 0x23a63a386e891cf 0x1ba4475c7470e89 0x23be28788ed8c16 0x1dba342c7470d09) (w 0x1962478c8af0856 0x23ce0e786a90dce 0x189c37d48f586c2 0x1ce247cc53911ef)))) (q (q (q (w 0x239430588eb91d6 0x239e473867291f7 0x104247ec2250ae1 0xf9446648ff8042) (w 0x1c72481c4111203 0xdba482c7450e8e 0x193a483c42f0866 0x1cdc38a49098c56)) (q (w 0x73c2c286551217 0x161448586a4921b 0x1bbc31a458586c2 0x242e0f782728c6b) (w 0xd5a487c6650e39 0x136c3dc49118526 0x1d3c3054913910a 0x182c3158750922b))) (q (q (w 0x1c84325464f8c9e 0x13b446d49178cd2 0x24661b8841091b7 0x246e21581a70a1d) (w 0x21a248ec0a9050d 0x21ea48fc4eb09da 0x247e48f886b09e6 0x104a490c15102f5)) (q (w 0x13c43e649039206 0x13dc3e7492389d6 0x9d2492c92310f6 0x24a63e189278472) (w 0x24ae0cc81950ed1 0x143c2edc5db0b45 0x1a4c374871d06ae 0x21a41c68880925b))))) (q (q (q (q (w 0x194439f8670925f 0xbd2162c1cf058a 0x14ec2b746718612 0xf342054931875a) (w 0xfbc2d74933885a 0x10b41b749358b66 0x5ea49bc3a9072e 0x1a143494939922e)) (q (w 0x24f62ae85ae9277 0x17d249fc2050a7d 0x41440b49418972 0x41441749438f86) (w 0x2a40c349458206 0x25263f68012928f 0x274009494b813a 0x1bb24a6c8110fca))) (q (q (w 0x254634d894f8dde 0x1c8435d49538a1a 0x255630b87ce8d77 0x1af24abc6170f19) (w 0x256633586bd8dde 0x1b4a312c6250ced 0x256e37486d38e8e 0x1a1a4aec6290d19)) (q (w 0x257e32386878e86 0x21ea4aec95d0db5 0x1fc400949618c2e 0x254e4a983548fe3) (w 0x195a3fac7f50025 0x39c0e786370e36 0x18de1c6840a81cf 0x23823a5c74b0c15)))) (q (q (q (w 0x2a442b48e18966 0x27c42b49639032 0x189c33449658fe2 0x25a634c827712cf) (w 0x25ae3fa809f10b1 0x5760af800d02b9 0x57e1b787fb0025 0x1fee44684eb10fd)) (q (w 0x1a4c339c7470ce5 0x19ea4b7c2f912db 0x1cf436349718c52 0x1b0e3a386c28d8f) (w 0x1c924b9c6250c91 0x4a4bac5a30c56 0x1c843a647e58fca 0x19a6305866912ef))) (q (q (w 0x18ac336497984ee 0x25f636386b892f7 0x25fe417830910f1 0x20cc417849b1081) (w 0x260e36186e89303 0x17c2326c6290c99 0xc2444b49858972 0x194a4c4c833130f)) (q (w 0x19fe0e7867f0e82 0x18a631486ed0a19 0xa124c5c09f030d 0x1fb40f1498d8152) (w 0x1a841b047ed90de 0x73c311865a931f 0xd8416b88f28c47 0x23ce04e81868cb7)))))) (q (q (q (q (q (w 0x26463fa84eb0fe1 0x19d24c9c95106a9 0x1d1c35a49958d0e 0x1d0c36a46b58dd2) (w 0x192a362c6c50e8f 0x184444b49978d76 0x199c33b49998c2e 0x19de39e86b88ccf)) (q (w 0x1544cdc2050511 0x284208840f0732 0x22c42238880933b 0xd5446a8744933f) (w 0xd043da48d58c16 0x268e1a087ba9343 0x5f24d2c5490a6d 0x19fc18b48df91be))) (q (q (w 0x4a4d3c8a90cff 0x1fa400949a98fc2 0x26ae28987d68fd3 0x144c44849ad8fb6) (w 0x1ebc0a0887a935f 0x139c1a281709363 0x8360e2820c9367 0x16c42d783b30add)) (q (w 0x26de17182c8936b 0x5f23a7c6ef0e9d 0x14b42f7464f8c9e 0xedc2d949b98a52) (w 0x189c38f49bb8762 0x205c24d8828937b 0xd941b4843c937f 0x270e1c884109383)))) (q (q (q (w 0xd5a4e2c29106ad 0x25a6304829112d2 0x1ca2487c90f0b3d 0x89c15849c78e7a) (w 0x7bc4b487669393 0x13ac42b89630132 0x22024b1c06d09de 0x178a4b4c83103de)) (q (w 0x43c00949cb8e72 0x105420849cd822a 0x27463498352939f 0x274e42c84f510f5) (w 0x19444eac73f0c31 0x1c9a4ebc1cf000a 0x8e413c47278e86 0x276e18488b893b3))) (q (q (w 0x186630d86190009 0x104230dc3a90731 0x186c20749dd8052 0x95c121461b8826) (w 0xc1c184879a93bf 0x278e11c882893c3 0x215a4f2c3091021 0x274e4e984eb09de)) (q (w 0x1a3a4f3c43106dd 0x189c33c462b8c56 0x16c41d9843a8d1f 0xc241ab49e98b5e) (w 0x1c7c313869893d7 0x1c7e4ca82f48c4f 0x9d24cac2bf0b7d 0x11d42e8490f921e))))) (q (q (q (q (w 0x27be390870c93db 0xa12345c57d0d16 0xa124f8c25904ba 0x1a3c37d49f38442) (w 0x27d615f83348d1f 0x1c224fbc2390af5 0x27e633a87098e86 0x10424fdc4350371)) (q (w 0x16a42c849fd8862 0x1ca439e870a93ff 0x28062dc85770e53 0x16b2501c62b0665) (w 0x13ac4b24a058abe 0x274c1fc80a512d6 0x281e0f782f492cb 0x2202504c28b0b65))) (q (q (w 0x220a505c88f09d6 0x1b02506c89109d6 0x26a2360c6a10e7e 0x1dca507c0a50152) (w 0xa4c508c8250522 0x23145084a1384d6 0x1cf639e86f89423 0x61a50ac38d0825)) (q (w 0x11cc1b74a1780a2 0x286e28985389433 0x15ba50ec0a9081d 0x287e2d685b10456) (w 0x17d2510c1d70651 0x15b2511c3010a8e 0x28962f685f1045a 0xad4113822b0be9)))) (q (q (q (w 0x289e1438289047e 0x9d2514c9ef0af5 0x2a42094a2b92ce 0x19b64ba866c945b) (w 0x1a823bfc77f0025 0x1a861b0800513aa 0xae615c82bd13ad 0x61a0e8c1d10025)) (q (w 0x51c3d542bd8116 0xeac1ca497590d2 0x264e4c9850a93ab 0x1c8a517c42b0a1d) (w 0x8b42f847238dde 0x25b41ab4a318bda 0x13ec0bc496d85ee 0x28d63a186469467))) (q (q (w 0x23ae30588eb0bc1 0x1d22476c8ed0a15 0x182c2668a378e8e 0xef41e186a09473) (w 0xecc1d485429477 0x28cc4af8336947b 0xcc42df495f827e 0x122c23d4a3f8afa)) (q (w 0xebc01a4a41891a 0x15742d9401f803e 0x12144c1850e875f 0x1b5651a86d49487) (w 0x112622484410d41 0xa2c51ac5470b65 0x291618a83570bc6 0x133438687210db1))))))) (q (q (q (q (q (q (w 0x78a36cc3c10afa 0x81c0fe8013047e 0x16bc2c6836e8e1b 0x4fc0bc47219376) (w 0x27ce4f98288948f 0x2926029804b081d 0x292e267895b0a15 0x1b6c2dc86ef0e55)) (q (w 0x188434886b28e57 0x1bb21e4c0050792 0x25c436546ed8e46 0xbda4b8c2f70e47) (w 0x10742ce4a4d92e6 0x1f0c0ad87a2949f 0x14fa528c193033a 0x143a529c2010ac2))) (q (q (w 0x8841064a558832 0x29660c9878094af 0x1d3e305874f0d95 0x1d243054a5b890a) (w 0x1aae35583608e93 0x14cc30589770df5 0x1e0237dc8250a92 0x16942f649778216)) (q (w 0x297e0d48a4294bb 0x1d163a288e90a11 0x1d42365c6ef0d95 0x182c19c88e98c56) (w 0x19f634f867c94c3 0x298e30582f70ea2 0x23b2532c029091d 0x942054a678352)))) (q (q (q (w 0xa42094a69881e 0x29b633e82fa94d7 0x29be5328397091d 0x29c63ae80990f85) (w 0x29ce2058a690731 0x83253ac41d0b41 0x14ca53bc2ff004e 0x5b43d14a798e7a)) (q (w 0x29f60cb87c294f7 0x24143054a7f8eba 0x2a062a48532920b 0x159429f82230be9) (w 0x2a16100853e9507 0x1a941b04a878aca 0x14fc01583948d4b 0x23f42a24a898a7a))) (q (q (w 0x15742f648fd8a7a 0x296652c87c29517 0x1f8400989cd01fe 0x27360a883388fc3) (w 0x15b2546c1ab0eb9 0x5442684a8f844a 0x123c08584c29523 0x1aa635483609527)) (q (w 0x156a54ac2530b09 0x2a5e2998539042e 0x29c60cc81ab14e1 0x250a3a2c7450c15) (w 0xd8254cc47d0332 0x1bbc36d46c18d82 0x23a6474860a8db7 0x209254dc5470a65))))) (q (q (q (q (w 0x1bec4104a9d91f6 0x2a7654e88208df7 0x206a54fc0ef08f5 0xcd2550c81909d6) (w 0xc544bb48e991d2 0x19dc37c49e593ca 0x182c51b84ce8cef 0x28de1bb84008df3)) (q (w 0x123a551c377118d 0x15742d64aa5871a 0x2aa603a817a954f 0xb22555c30706ad) (w 0x71410542c98392 0x8460e282108417 0x146a2e8c52d0ba1 0x71c120451b8396))) (q (q (w 0x90e0e382428483 0xb2a107c1c5041d 0x14a449842cb8392 0x9160e382449263) (w 0x15b22c8c52b0b21 0x14a42b8456d8a52 0x15be294856e8ae3 0x24924dbc1c9136d)) (q (w 0x27c507496592ca 0x27b629689ec941f 0x8f24efc1c713bd 0x1834472423d837e) (w 0x155e290855691cb 0x238a2e3c5250b8d 0xd641c148e38c2e 0xf2e1ad83ca8707)))) (q (q (q (w 0x156a2acc5210ab1 0x14942e4455b8a42 0x7d60de81f48b93 0x113a2c3c5230b0d) (w 0x6f40fc444f86ba 0x7de0de81f683f3 0xdfa1c0c3590701 0x70c28b437f86b2)) (q (w 0x14560e185148a2f 0x26ca28cc1c30a31 0x14ac4ff49b380ce 0x236627b88d893ff) (w 0x28ba48dc6131235 0x7041624a2f8c26 0x269e40689a6858b 0xf22386c1c70e19))) (q (q (w 0x258c49143c986b6 0x258e2768a429247 0x264a51dc35b1475 0xd7422449938c2e) (w 0x290e2758a4a8893 0x24b2525c49d14bd 0x274513492d8c22 0x187e30f8004944f)) (q (w 0x12310c6210009 0x19440e740058c3a 0x194632981ce8c3b 0x73a329c655039d) (w 0x19640e746558cae 0x195e3518360839f 0x182a1b0c6a706c1 0x1d3430546598ea2)))))) (q (q (q (q (q (w 0x18fe3a1863e8c17 0x190231dc6ef0c75 0x1a7c32146418dde 0x1a7e39f86f28c87) (w 0x18f2351c73f0d59 0x1cfc32e463d8e7e 0x163a080048cbb 0x195a328c7410ca1)) (q (w 0x1cdc39746578e82 0x194e39b86528d4f 0x1c0a352c7370d49 0x1c6c32a46ad8e36) (w 0xd8638d83608cab 0x1b92318c6e70c61 0x1b9c30f46e58dce 0x1aa637386a88c3f))) (q (q (w 0x1a0a319c6910c65 0x1a4431046838d22 0x7160e280128c43 0x4a0eac1d50025) (w 0x6ec00941cb8396 0x71e0e380128377 0x4a0e4c1c90025 0x1fe400941d383a6)) (q (w 0x1b9e3e080128d23 0x4a377c7ff0025 0x201c00946f39016 0x1c6e3d080128e07) (w 0x4a397c80f0025 0x1d6c00947379006 0x2e00581e28027 0x78a007c00f03c5)))) (q (q (q (w 0xd7c28b40118022 0x14561af851483c7 0x78a28bc35f0a31 0x147c28a41e38a3e) (w 0x145e28f85168a2b 0x24c228cc5270a35 0xfbc4ff451b844a 0x1d06003899c8e7f)) (q (w 0x296a3a1c18b12bd 0xdc4205474d89f6 0x1d6e1e08a368ea3 0x23d23d0c34106a5) (w 0x1a4a2a7c54f0aa2 0xf3c53547c18c5a 0x1ffe0a08a328ff3 0x5ea401c589143d))) (q (q (w 0x1f0a403c407132e 0x13c1e7480b82f6 0x24c6208840b101f 0x257e1bc83730d41) (w 0xd5a4cec21d0c45 0x1a5c2f149ff8f82 0xa2c2a3869786ae 0x26a251bc5b10b5a)) (q (w 0x296e00780110016 0x26a252fc7090aed 0xbfa535c1110232 0x19340bc4aad8442) (w 0xdc42004aaf922a 0x2ace36d86fc9563 0xf041bb8533099a 0x1c1cc8410956b))))) (q (q (q (q (w 0x29cc1e78ab7809e 0x2aee0bc87c29573 0x10fc2628ab1091d 0x2afe01181c4957b) (w 0x1c12560c5c10b71 0x1c042ab4ac38d52 0x27bc3644ac58ca2 0xddc28984810aee)) (q (w 0x26a2563c4470782 0x1b448c4ac9809e 0x4f40b64919890a 0x2b3622388169597) (w 0x2b3e31086b10701 0x189e1ab86270b45 0x1332568c9c70dad 0x34c07b472b8e56))) (q (q (w 0x16b2569c17302de 0x2a341aa4ad58a8e 0x16bc2d6828b086e 0x15dc126858695af) (w 0x207c52d4ad98afa 0x2b6e0d1899294b7 0x120a227c6c1089d 0x28e2360c74b0d8e)) (q (w 0x6c1c14a398782 0x107420188c715bb 0x1d1620e874495bf 0x1774570c21f0aad) (w 0x1cec28985b711d6 0x1c0438a8ad90e96 0x28e422286570d4a 0x2b8e3a487090782)))) (q (q (q (w 0x1f0c0d481050f01 0x2b9e2858ae58332 0x208c1e085130aed 0x18843584ae98afe) (w 0x2b7c22680390036 0x133426888c70806 0x139c1b74aeb883a 0x5dc3e14aed89ca)) (q (w 0x1344201850d020a 0x24543a386bd129e 0x16720bbc3c10e92 0x15dc56f88c70a62) (w 0x18b438486bd0e3a 0x1c62298c749122a 0x111c3604aef8c46 0x2bc651f84d28d83))) (q (q (w 0x2bc4222844d0d41 0x16742be85810476 0x20842a4851306ea 0x100c1b8801b11fa) (w 0x207c412841d118e 0x20a43ef8813103a 0x10c4d44af38782 0x3ac532818702de)) (q (w 0x11ec40b87c30f46 0x111c09e8151028e 0xf0451c84d1087e 0x2b7257ac7490e8e) (w 0x195c20184010d5e 0x16ca57bc4a709fe 0x158420a853f0442 0x3cc1b88a5b0802)))))))) (q (q (q (q (q (q (q (w 0x134a57cc47b091e 0x2b2e21f84711596 0x2be440b89bf0d81 0x2bd426d87a31596) (w 0x162c574836f1042 0x17e430085ff0b12 0x26f457983c1103e 0x1c2448a86bd0c16)) (q (w 0x1d2c4e387490e8e 0x2bd641388230a32 0x250c57384ab0f01 0x13442238151102e) (w 0x1d243a383c11472 0x2bc2573c915129e 0x13fc57b8abd0a26 0x11f426b84d90782))) (q (q (w 0x2be64f285e2957b 0x100420a85ad0a8e 0x1e0257dc48f06e2 0x250c57ec3530352) (w 0x2b2c19d815113ca 0x279621f84d308fa 0x2794565c0dd08ad 0x204c40e8abd15f6)) (q (w 0x271c32c869d0782 0x1c243a3874b0e76 0x135448a86bd0e92 0x209c57384db0f46) (w 0x111c24149e59032 0x2bee40b89bf15cf 0x26f45798af513c9 0x1c2448a86bd0c16)))) (q (q (q (w 0x1d1c57d8519138e 0x20a43a586c70e92 0x279640c88271046 0x29ee09e814714f5) (w 0x134c2db831511d5 0x238423b878114f6 0x17fc2c4857706de 0x208c40f857f0c02)) (q (w 0x209c3a487090e8e 0x105c57145b78922 0xd4a53dc5090832 0xcec18a8ae38352) (w 0x11d425986070f02 0x151c1f885ac95eb 0x27b417685dd02e6 0x2bfe24886070b82))) (q (q (w 0x143c2b08415143d 0xd0c52d8a9915ae 0x130c57f833b068a 0x136c3d18af506de) (w 0x12442db8a7b09aa 0x2bcc2c98afb13ca 0x1c2435e894f137a 0x1b1c4e3873b0e8e)) (q (w 0x1d2448a860b0d3a 0x14641e086590e96 0x207440f88271046 0x2054414881b1026) (w 0x27961fc85b79032 0x1e040d988c51259 0x143c26d84ab0f46 0x123a56bc1890a1a))))) (q (q (q (q (w 0x5dc4114af3887e 0x26fc2558781083a 0x2bc257ac8290e8a 0x15f401d8621089a) (w 0x100c57b837b0a26 0x126c41183c1118e 0x271c36d86bd0fbe 0x1aac3a487090e96)) (q (w 0xe6c409881d09b2 0x24544a78ad713ca 0x135c414841d0c5a 0x84c0e74af795ea) (w 0x239429a85a30b8a 0x2b7c2c185490a26 0x1cec39e841d0a62 0x2b9c30589bd0e96))) (q (q (w 0x1abc57b88230782 0x136426b86570d52 0x2b5c4f2839b15ea 0x18b435e86cb129e) (w 0x204c40e841d122a 0x123a298c8290fbe 0x50455749e59596 0x6cc0d887a30f86)) (q (w 0x624286841f0eba 0x2b5e2af853c9597 0x144c56c4adf8716 0x20942db8adf1042) (w 0xfe428c87490e12 0x105c35287150782 0x1e04565882302ee 0x26fc25384a30956)))) (q (q (q (w 0x253c2988813103a 0x208a0bbc829122a 0x24544a7817714f6 0x14c44148813103a) (w 0x29ee085820a82ef 0x271c3848abd1045 0x1d2c3a486bd0db6 0x20a4409881d122a)) (q (w 0x2af64df849102ee 0x1d740d98a450f01 0x6242878415083e 0x208456f8acb8b6e) (w 0x253c1fc8ae90a32 0x2792574c829122a 0xd9425b85ad075a 0x107c3ae81b30b6e))) (q (q (w 0xfe454c850f082a 0x143c20a8a448b6f 0x2ba42db87810352 0x16de4148915129e) (w 0x157c54cc5190a79 0xddc1b888211596 0x16dc40b84470902 0x253c34e873b0e12)) (q (w 0x19643a587490d96 0x1e8c41483f9122a 0x14c4412817709b6 0xe2c29e4177957a) (w 0xeb41d485ac8a63 0x16c41d985ae8b6f 0x100c56e8400957b 0x2b762c4836e9597)))))) (q (q (q (q (q (w 0x17742f182d90b8d 0x5de0bb882695d3 0x2bd61ed83d70801 0x178257bc4190d51) (w 0x1382570c5dd15c2 0xf2a370c6a50dc2 0xf2e2028401007a 0x1f8408a810914b1)) (q (w 0x29660828aba8fc3 0x16742d183e11529 0xf5c2bb4a958a92 0x188c3834afb87c2) (w 0x5de0bb881895ff 0x14fa580c02f045d 0x14ca581c545075a 0xd0456d4ad595aa))) (q (q (w 0x42407f89a895b7 0x2c1e1bb8480960b 0x2c261b283a913c9 0x2c2e1b2838b13c9) (w 0x28ea586c43f0b79 0x34407c4b0f86f2 0x5dc40d40f98276 0x2c46180835282ef)) (q (w 0x8f632986630479 0x1e0404581a70eb9 0x1f0c4a181870fc2 0x2452329c189102e) (w 0x2b0c2ac46298c52 0x250e03681868cc7 0x14fc29e802b0415 0x2c5624885f09627)))) (q (q (q (w 0xc041ab4b178602 0x2c6e22584869633 0xdba58ec56706dd 0x14f258fc4b50962) (w 0x158c2984b218ac6 0x14f41d58a888a63 0x2c6634e8b189647 0x2c9625e84bb06dd)) (q (w 0x233623983ed1199 0xe9c331c21d0cc5 0x17ba593c59d0b42 0x1aaa594c5cd0636) (w 0x18843594b2b88be 0x10141e5807b0102 0x16e21e5c3771636 0x14f2359c74b138e))) (q (q (w 0xdc44634b2d8a8e 0x2cbe21f84cb091e 0x17b2598ca8314b5 0xc7c2fa4b338b96) (w 0x188259bc565166b 0x134c355803902a6 0x2ce600d844706e6 0x2cee1a1834514b5)) (q (w 0x2cec30385cb13c9 0x136c3d18b39102e 0x204c40e84d509ae 0x2ce61b888270fbe) (w 0x1d14223839f15d5 0x15fc2c08b391472 0x1074463859d0806 0x14bc2ae8565104a))))) (q (q (q (q (w 0xf040bb87df1026 0x18b438e85471036 0x208c48a86db0d7a 0x1882575c8271032) (w 0x1aac578823b089a 0x204c40e84d909ae 0x28e259ec57d0fbe 0xdd440b8b3d15e6)) (q (w 0x14cc1b8837706f6 0x1c2457588210a26 0x1d2436d873d138e 0xf0441389150e96) (w 0x151c40d88191046 0x134459784cc95d7 0x2cc62c58b30965f 0x16842ce83a10cc5))) (q (q (w 0x2cc4412841d118e 0x174c409881d0afe 0x105455846638a5e 0x1502558c5ad0a7a) (w 0x100c1b88b390446 0x2ac4412841d118e 0x17b42fa85cd0cc6 0x2bf22a0c4d709b2)) (q (w 0xcac15f88110642 0x17d42e083010b76 0x2084289857d0bda 0x1b6c4e387090a82) (w 0x1d24349871d0d7a 0x209c31689150e96 0x206441183c10a32 0x150657581771036)))) (q (q (q (w 0x2cbc558cab11049 0x2c2c1b783d30cc6 0x1b6c2238445102e 0x245451c871d0d7a) (w 0x1464413881f0c5a 0x206c40c88230782 0x17b42e685cb0a82 0x16ea331c17715d6)) (q (w 0x15f42f685c10662 0x1b6c4e3870909a2 0x144c48a874b0e92 0x2bac2a086631042) (w 0x208c1e0882702ee 0x45c55d45419032 0x2aee1e088228cc7 0x1e8c575cb3b0c0d))) (q (q (w 0x167426a84db0afe 0x209438e841d0e8a 0x17942ae85650c5a 0x150424888190a8e) (w 0x163c558474582ee 0x2a1c1b88a5b118e 0x207c58f8b290a7a 0x1af43a2854102ee)) (q (w 0xfe45914ab1922a 0x2bf628c87450a82 0x100441284150b65 0x2c4c1b88221118e) (w 0x2bf4558853d0a7e 0x1d1428c89150d7a 0x1d1640d88191576 0x2c1a463c1a90a15))))))) (q (q (q (q (q (q (w 0x231c40d4ab1888e 0x12e43c0862d0dd2 0x1b2c5588817118f 0x12443a28821122a) (w 0x5dc2a088271032 0xdec1ba8b3c82ef 0x2cf22a0c5130782 0x101c29c84190032)) (q (w 0x144c0bb85410802 0x271c38488230782 0x1d2435e86db0e7a 0x1d1441089150e96) (w 0x5de41388191036 0x1d2a2a0c74f1561 0x2a0c5894745938e 0x1d461dd87508e9f))) (q (q (w 0x2aee04c81af030d 0x5440a387c30f46 0xe3429e4afd827a 0x194c52887e0960f) (w 0xeac53946538326 0x11f43294a518816 0x231e24888c68ca7 0x209c46386c1102d)) (q (w 0x283c40548c78922 0x231c40c480b80da 0x2cbe28c8544918f 0xdc441085130a65) (w 0x2ce620586371663 0x10fc5528b31091d 0xa84328866e9663 0x19be1c788fe8543)))) (q (q (q (w 0x133247fc5cb1449 0x2cc659c83bb1662 0x1aac52d82470c45 0x2094408854b063e) (w 0x17e42d682bb057e 0x151c3ef8813103a 0x85c22283d30b9a 0x14e42dc85bb06de)) (q (w 0x27942898371070a 0x2c1c2e085cb1042 0x2cc42a385ed0bea 0x205440f88230a32) (w 0x1cf448a86db02ee 0x85e413874b138e 0x204247fc36511fd 0x11bc1b74b3983e6))) (q (q (w 0x1ba4572850c967f 0x231c10b84150c5a 0x23c4d442179036 0xdc42434ae5812a) (w 0x2d060bb88150816 0x18642a3837d0a65 0x16fc2e080cd0bda 0x17225a1c5130b72)) (q (w 0x2d162dc85bf05a6 0x2a2c21885cb06dd 0x15cc5938825085a 0x10545a18821168a) (w 0x263c1b087311682 0x207440f8823077e 0x5dc40a87df1026 0x1c7424984990ba6))))) (q (q (q (q (w 0x271c39e86cb0c5a 0x1041dd86c10e96 0x245436d84cd099e 0x85c40b8827088e) (w 0x120a020c8c71036 0xc843a74217893a 0xb0431048c78bea 0x1ac42df8811006e)) (q (w 0xdfc21f810b0fc2 0xdc41cf801d091e 0x1f7c40985330a6a 0x10440c42c1902e) (w 0x19bc56484108083 0x2792358c38d0c6e 0x103a564c365070a 0x2c143c04b27809a))) (q (q (w 0x29ac1054b058956 0x18dc208804f0046 0x2c1c1c68545044a 0x29ae0bb88150a32) (w 0x1424375873b15f1 0x10542a388291036 0x14645838a6b0082 0x29ea375c177102a)) (q (w 0x12ac5828781000e 0x151411286eb14d7 0x20a440d838d160e 0x5dc40a85190082) (w 0x29ee36088188dd7 0x1bac4df8827102e 0xdfa375c0411036 0x14d432b801d0d5e)))) (q (q (q (w 0x152421384230b86 0x207441286fb153a 0x1cf441081771026 0x13c3f04af98e96) (w 0x103a3f0c40b0822 0x15fc2bb83bb14e2 0x207c3f08385143e 0x23b42848af90fc3)) (q (w 0x1ba42898177102a 0x20843a487090c5a 0x2cc257cc47d1052 0x5dc40a88250a92) (w 0x1d2c39e89150db6 0x124440c88271042 0x15dc2658a58960b 0x287c2ea857f0b72))) (q (q (w 0x1e0458287e11662 0x2be424884ab1592 0x5dc40a881f1032 0x245436d864d0a26) (w 0x1c243a589c70e7a 0x209c41488210e92 0x1d740828a7c8fc3 0xb042a48825086a)) (q (w 0x143424884ab0f02 0x11f43f084150a12 0x1ba42898177102a 0x1d2c4e3873d0c5a) (w 0xb0641388291042 0x160c2cf82490af1 0x14d43548215039e 0x108c2e185c50bc6)))))) (q (q (q (q (q (w 0x209454e8549084e 0x144c3ef8813103a 0x1cf431687390e3a 0x20843a487090e96) (w 0x205c4df8a7a8fc3 0xb0641388230582 0xb0253ec6570d5d 0x106020881b0dd6)) (q (w 0x188a160c36509d1 0x14d2274c299053a 0xb122a8c55103d6 0xeec20742c5859e) (w 0x25de32989768dd7 0x102a50cc3e71431 0xfa42d64a9d875a 0x2be6216855d0c6e))) (q (q (w 0x279a582c9210f85 0x203c2084b31885a 0x12fa407c38d0c6e 0x61a25fc36306d2) (w 0x1cca5a0c41300a6 0x1bb42874b438d52 0x2c1a5a4c59d168f 0x15845354b4b8aba)) (q (w 0x29ae1c68b070a8a 0x20a21c8c3910825 0x15f2535cb4b14d6 0x1b45824b4d8476) (w 0x10543ae84110132 0x1ba4326850f145e 0x5dc40a862d122a 0x11ac22b4b05904a)))) (q (q (q (w 0x2d4606e8aa4969f 0xe3440d8b051031 0x2c1640b8177102a 0x5c410580d71525) (w 0x1ac41f5802306d2 0x89431b8411101e 0xe3428c853d0a8a 0x11bc23a8aa481af)) (q (w 0x10b42d2836f0c0e 0x2b7c1128b3b01ae 0x14642a2853d1696 0x1e8c26a881f160a) (w 0x206c020881909b6 0x205c0bb8815071a 0x2a4e1f283ce81af 0x2424405841300a6))) (q (q (w 0x1ac420a850f0de2 0xe3406b813d01b2 0x5dc40a88171036 0x14d400e853281af) (w 0x13142bb8b3d0b2a 0x208428987e1168a 0x1c9c38489150db6 0x1ccc3a5873d0e92)) (q (w 0x207441284270d52 0x206c26c84d71026 0x1ba428788230082 0x1882358c81b0c5a) (w 0x14cc38c844d003a 0x161c578823b0a6a 0x15f42d6824d0a8e 0x24c41dd85890aee))))) (q (q (q (q (w 0x13643ef88130816 0x208c28985931032 0x3ac2e08a408fbf 0x1314207880b0b72) (w 0x15dc1b783bb0992 0x151c2d6857f0b12 0x1f7c1b883850a66 0x1c9c39e850f082a)) (q (w 0x1ba432686db0e12 0x18b448a87490e96 0x208435888230a26 0x205c413881f01ae) (w 0x206c40c84db0f46 0x5dc40a804109aa 0x3ae17e85f081af 0x23f411280270416))) (q (q (w 0x14f453589e508de 0xe345528b0b0a8a 0x2ce2358c491103e 0x13142638b3d0cc6) (w 0xe9c2f685c10b72 0x14cc29c88290a8e 0x1244020881b0df6 0x245436d864d0a26)) (q (w 0x1cf43a487270e12 0x2d12331c8210e96 0x7429a854915e6 0x1aa4351873306fe) (w 0x198c1b8839f131e 0x1364409881d104a 0x205c40d804109ae 0x1c9c289849102ee)))) (q (q (q (w 0x20843a5873d0e92 0x28c452e8aea8cc7 0x1bc59e46fb8b96 0x29643e184c902fa) (w 0x129c2558781020a 0x1d741b786fb1052 0x1f7c21a842d0862 0x136c3d184d5103e)) (q (w 0x208c28984911032 0x16e42628ad88df7 0x1c1438b8a970baa 0xdc429983a70d52) (w 0x1cf433185930df6 0x193436d87090e4e 0x144c48a87490e96 0x208c28c86b11042))) (q (q (w 0x204c40e881701ae 0x135c26c8177102a 0x206c0208819104e 0x14f41db88fc81af) (w 0x35c53d88268bab 0x159419285f48cc7 0x134c57e88c48d63 0x16742d18b450ae6)) (q (w 0x1d2438e86db0e4e 0x2054412862d122a 0x206c02084d702ee 0x231c2ae85471046) (w 0x2d122b9c8270a32 0x208c28987490e4e 0x1e0439985731042 0x26fc24c849d0d52))))))))) (q (q (q (q (q (q (q (q (w 0x198c24884ff0936 0x135c06b847d088e 0x204c40e881909b2 0x35e41380411036) (w 0x82a1c3c3871641 0x2d0c5a245738442 0x1bee1f7836e8cc7 0x143c2f1859b06ad)) (q (w 0x18b44a7873b0d26 0x168a3efc9150e96 0x10ac51786ed8dda 0x2b945078a7e8fc3) (w 0xe3456684d29017 0x29c420784110776 0x245436d8a8d15fa 0x206c06b88271032))) (q (q (w 0xe4240ec177102a 0x2aec0ad89a9079e 0xe4640581990f86 0xdc41c68485102d) (w 0x341e78a710826 0x1b2c546842f0722 0x1e8c40e8501122a 0x35c020881909b6)) (q (w 0xe460bb88151036 0x205c59e89771671 0x14cc29c84470a96 0x10441dd837109a6) (w 0x245436d8825081e 0x1c243a589c70e7a 0x208441185130e92 0x206c06b804115fa)))) (q (q (q (w 0x26a2405c177102a 0x1f0c55d815b0ff2 0x3fc3c047c38332 0xf3c20983990ca6) (w 0x10cc3e18009001a 0x35c538880b085e 0x206426d87a3104e 0x5dc40a80411036)) (q (w 0x8a459d43918722 0x1640b780c1017a 0x111c24046539492 0x35c1c88a8c8f87) (w 0xbb40b943919036 0xabc59d8a5b0c0e 0x16241f585b1055a 0x29c42078653079e))) (q (q (w 0x1e8c1c884350312 0x10426a881909b6 0x206c06b8177102a 0x206c06b81ab0eba) (w 0x35e4ae83368083 0x24c20bbc2b705fd 0x181a1c8c3630756 0x17342f846538bca)) (q (w 0x1e8e30b881a8ebb 0xcda3fcc6bd0e1d 0x1e8c020480b8c56 0xdbc1f985ac8083) (w 0x207634785328f47 0x16b240fc55d0a79 0xfac03548218bca 0x208e0a384ce87d7))))) (q (q (q (q (w 0x209601380dd0389 0x119c16b80cb01cd 0x133c10c8251024a 0xd4c1aa816702ca) (w 0x1ba434e86430da6 0x196a065c3410de2 0x86412883df08ce 0x1f92073c16702ca)) (q (w 0x68c419412582b2 0xb5e18a884084a3 0x71a233c1050f05 0x12ac233464380a2) (w 0x196e420898108cf 0xa12462c4db1065 0x56c092495d8462 0x5240a68620824b))) (q (q (w 0xa34147861c92ef 0xcf418683529353 0xa3414781ce937f 0x4400787e4941f) (w 0xc4c3114a59906e 0x8c13e857294d7 0x29c626d8a428ae7 0xa1a52cc00b14b1)) (q (w 0xcec3034a7b8126 0x2a36152828494ff 0xa2254bc0a10825 0xf22566c9f3041e) (w 0x277c14443c9807a 0x96c12149df850e 0x2b7e155828695b3 0x1042572c1fd0a7d)))) (q (q (q (w 0x1b142404aeb8152 0x2d0c57446c589a6 0x296641b8a5895d3 0x7a578c6171229) (w 0x7e05e80c10452 0x1a5a579c09b050d 0x5ca34bc2930a92 0x83a069c16f01a6)) (q (w 0x9742d84afd844a 0x1d7c04c882c960b 0x1aa590c42b083a 0x98e0b5816d04c6) (w 0x2ce606c8a490fc9 0xc1c4c484b90f19 0x2cf60f282889677 0x14d256ac8f715a9))) (q (q (w 0x2d4e3858b438e7a 0x123a5aac2bf0b75 0x1a3c29c4b57904a 0x75c15289b48d1f) (w 0x19b6336827696b3 0x274a5a9c1e516a5 0x25b25adc9250152 0x25bc1ab496d860e)) (q (w 0x2d7e06d81c896bb 0x2d86003802713bd 0x28b4549ca930821 0xa2402889de96c7) (w 0xbdc15f889496cb 0xc1c1ab86930ce6 0xa2c02881870312 0x1e3430482870512)))))) (q (q (q (q (q (w 0x1fd408b8833020a 0x2d8448f8925021e 0x286c44a4b6796b6 0x28b41b8838d1416) (w 0xa2c14280551122 0x19cc47b869306ae 0x62418382f90cf2 0x1e34304815b030e)) (q (w 0x1fd408b8833020a 0x2d8448f8925021e 0x2d9c0f28b5b13a6 0xc1c4b783529437) (w 0x6244b7c6090682 0x45c41981050f1a 0x2d9c0f2891f124a 0x2b3250dca1b0f5e))) (q (q (w 0x14c0288a2d071a 0x1fd450d8b67830e 0x247c5b08117021e 0x286e4928b5b13a6) (w 0xa224b6c60912d9 0x2b325adc1c7038a 0x1044207838d00aa 0x2da62d585ec96c3)) (q (w 0x1e2c4b682bf110d 0x249408b8831020a 0x286c27684eb10d2 0x2d724b6c28b0312) (w 0x1a3c17d4b5d860e 0x24bc44382bf0a26 0x1544418a2d06e2 0x25b4143828503ca)))) (q (q (q (w 0x1fc408b88310152 0x13b44348115021e 0x24944e98a1b09d6 0x45c08787f116ce) (w 0x274c0548869022a 0x249450d84ed09d6 0x25b604f8b408d1f 0x286e08a810f0fe1)) (q (w 0x274c1c6892512da 0x8941054b41923e 0x1e2a105c53d0a8a 0x2dae0d48b67820a) (w 0x247c492830716cd 0x56c4b787ac96cf 0x61c0828a1b0f16 0x1e2a491cb6b1246))) (q (q (w 0x2d9c4914b6b8352 0x21ec48f892503de 0x2d04505868f1032 0x247c08b89249033) (w 0x2d0611c88829247 0x20c25b3c23904e5 0x224240cc9231032 0x4543fa49238472)) (q (w 0x24941c6896d021e 0x2064275891f13a6 0x1ebc0cd896e96db 0x1e34419815b03de) (w 0x45408281170fea 0x247c4928965030e 0x1a3c40c84eb1036 0x24940878b6d1416))))) (q (q (q (q (w 0x2cec4194819923e 0x224c21a87689037 0x15f24b2c2930522 0x1c7c19a496f8a22) (w 0x1e24087877e8e3f 0x2db61c685449677 0x16fa5b7c38d0415 0x7a44eb4b71887e)) (q (w 0xafc2de4b7383e2 0x2dde4dc88aa96eb 0x29f61ac8a7d06fd 0x10f25aec29316b9) (w 0x13ac4184b7987da 0x249408b8b7b9066 0x2dfe39385bc96fb 0x2d725c0c97b04e5))) (q (q (w 0x18240c48b7d03de 0x13ac3c54b7d9032 0x2df45504b838f1a 0x2494082868f1706) (w 0x2e1615f82f496fb 0x149c2948b071135 0x2aae1498aaa970f 0x45c08a85190415)) (q (w 0x282c347838d124a 0x1a3c5504b7d96fa 0x224c27588849543 0x225427588869713) (w 0x261c27588889717 0x104449989e6930f 0xdbc1e6840e9267 0x24cc1c68385126e)))) (q (q (q (w 0xbec15f8b8a870b 0x7bc29b86ff0cfa 0x2dec1b8838d1416 0x151c4928aa1022e) (w 0xccc289868a8dff 0x181c15f8a0b0676 0x14645c582390416 0x1694237846d141a)) (q (w 0x104c208848f0776 0x45c5bd868f0dfe 0x43c4c883851542 0x2df45c48925022a) (w 0x17d44c3468b8ff6 0x225a37fc3010616 0x15f2499c88909d6 0xdc411c84130776))) (q (q (w 0x2c1c50585130a72 0x283455085191716 0x282c1c68542926f 0x261e55081e503de) (w 0x24da4f3c51916dd 0xbe433c89ef11ee 0x2e0c34586ff130e 0x249408b8b7b020a)) (q (w 0x178c2a389368d17 0x19cc47b89ef0e72 0x18240f782f90cf2 0x24cc18584911542) (w 0x2e0c3fd83850962 0x264408b8b7b020a 0x1a2c4928115021e 0x282a185cb7d1712))))))) (q (q (q (q (q (q (w 0x45c347830b13ce 0x9da185c925022a 0xc2c4e9438580ee 0x8c01285448617) (w 0x182639385be804b 0xc2a345c38d165d 0xc2e40c89250306 0x1a3e089810d1291)) (q (w 0x1bfe003800d023d 0x9cc19981e502ed 0x1fee4bd862b02ef 0x206617f811316bd) (w 0x223a185c30b123d 0xe244fe491f83de 0x24962ae853e8713 0xe62499c1e504e5))) (q (q (w 0x105451a49378862 0x264605289c2930f 0xe624e1c3e7079d 0x9a400749d3875a) (w 0x27f61d5839893cf 0x38e0a280e302c9 0x16b20a2c5130b75 0xa4c4874a0b8ace)) (q (w 0x2143ab490f8c2a 0x1cc3b14a0d80ee 0x2d22506ca0d0f92 0x20ca51ac613083a) (w 0x25c410b491f923e 0x281e503804092e3 0x24aa550c2270bdd 0x100a5a4c189018a)))) (q (q (q (w 0x184c5274b7b883a 0x280e5018658949f 0x229c007800b0de5 0x71c0e2828296fb) (w 0x2afa5c1c00f0016 0x2afe14282830096 0x1b9a5c1c0111705 0x443e9800b001e)) (q (w 0x2c0c1ca4b898fa6 0x89c11182829717 0x2e2e5c58b2e971b 0x218a5acc58b16b1) (w 0x1de25c7c41f0856 0x1e2a5c8c7bd0956 0x14fa5c9c8890956 0xf042004b958a32))) (q (q (w 0x2e661e08402972f 0x28c04b809d0025 0x2e7628988389737 0xef61e183bd0891) (w 0xf0e1b385291511 0x1b9a532ca650235 0xa1a5cfc093011a 0x2a3a5d0c021004e)) (q (w 0x2e8e2f785f1076e 0x10ea5d2c5cb0be1 0x2543734ba786d2 0x10742864ba9811e) (w 0xa1c02682429757 0x88c0eb8b8d175b 0x15242cf4b8d844e 0x2e225d8c293175f))))) (q (q (q (q (w 0x10025d9c2ad055e 0x18725dac48112fa 0x1af42014bb78d46 0x2ee627a83c1122a) (w 0x1d2c5ddc9c70b7d 0x89c2d94bbd8c2e 0x185c4774bbf8ad2 0x26b43a285ba9783)) (q (w 0x14fc3e287d5057e 0x17d428c8223063e 0x185c3ed85c10ad2 0x1d163e78a310616) (w 0x11ea5e1c5cd0bd9 0xdbc4e382bf16e2 0x16243a587db135a 0x113a5b8c7d30c0e))) (q (q (w 0xf7c07283a3093a 0x594286850b057e 0xcd441180e302ce 0x1a14369863f129e) (w 0xd4c34986950d36 0x1f343ce8341028e 0x6a45b884d515da 0x1f1418587cf0c2e)) (q (w 0xb9c191831b0ef6 0x1f1c3e9830105ca 0x173454587d50fa2 0x17345e185f10ace) (w 0x23b2071c7451712 0x1e7426d86170346 0x39630383430f9a 0x1f3415b84471779)))) (q (q (q (w 0x18043ed89ad05de 0x2c7c1b787cb08ee 0x12443e980e50b12 0x159c3e7830b0bd6) (w 0x3962ae87d50bca 0x12442d8828b15b5 0x16243ce87cf0616 0x2bb4466847306de)) (q (w 0x159c5c480e509aa 0x39607187d30ad2 0x23340b2c5ff0b59 0x59e07280e30fa6) (w 0x16b42d985f91541 0x1f3c0d58bc087bf 0x12445d987570616 0x23ba227c3df082a))) (q (q (w 0xc2c3e786170352 0x16bc2c48b250ef6 0x105424887d3089e 0x3940718b8907be) (w 0x181c17285ee87bf 0xafc4b8444f8b9a 0x1f343e28301088e 0x173459485ef0fb6)) (q (w 0x1f2c3bd87cf0616 0x113c2c48b1f164a 0x38c072816707be 0xf043e640e38fa6) (w 0x59e1e084d081cb 0x14ca1efc43906dd 0x241cb463f8cee 0x15c234ac45713ca)))))) (q (q (q (q (q (w 0x1b4e2f5822d076e 0x14fa3a2c2390af1 0x14c0b049718aca 0x2b6e2fa87dc9543) (w 0x29cc1cc83e71261 0x2bb41a2860696e3 0x185c18389fe977b 0x23e43054bc18352)) (q (w 0x128439748f98a26 0x12843c64bc38efe 0x127444b44a18936 0x1e22250c4a10f36) (w 0x1dea3cdc86b0956 0x16ac1424bc58956 0x21e25e3c3b30ada 0x2152250c4a10f36))) (q (q (w 0xbfa3cdc787093a 0x4443734bc985c6 0x123c1d68a6e9797 0x224424e8794979b) (w 0x1e6424e8894979f 0x2f4e026828297a3 0x36e17f80db0591 0xa1a5b0c0a116c1)) (q (w 0x8941434bd397a6 0x2f1c2084bd58456 0xf3c4674bc793a6 0xeb42fa4bd786c6) (w 0x17d42504bd9891e 0x13042f64bdb8922 0xd9c296836d0a52 0x1d5c0d587ce97bb)))) (q (q (q (w 0x1074416492b9256 0x68c4a94bdf907a 0x4043f249538682 0xee409d4be181f6) (w 0x13021dcc56f076e 0x1cfa2b7c36306d2 0x1241f5473f84c2 0x2a3e2948a8e87d7)) (q (w 0x2ea2347c1170d1d 0x40c5f04ba98132 0x2a4627b8a9097c3 0x120a5f1c4311415) (w 0x13cc5734be589f6 0x2d660ef8b5895cf 0x2aa23adc4f50eb5 0xec45844aa989fa))) (q (q (w 0x248627b89209613 0x2c6a558c4f51561 0x62c3ff4b1b89f6 0xe461d8839097cf) (w 0x2bc227dc4fb02f9 0x13bc51a44f189e2 0x2bc63098baa946b 0x2b8a5d5c60d1761)) (q (w 0x12d45ec4ae38c2e 0x292e2768a4a9763 0x150247fc36d11fd 0x1c5b0454189ea) (w 0x2e8e4dc8ba296c3 0x23ea5dec1df1779 0x13d436c48fb8c1a 0x1c860ef87208db3))))) (q (q (q (q (w 0x2dca362c4f30d89 0x14842a74b73837a 0x2ed627c8bb48a9f 0x2ad2533c61714cd) (w 0x184451b4ab589f2 0x29163088a44946f 0x85a1e5c4fd0795 0x13cc3e1421789da)) (q (w 0x2b2625a8ac88f87 0x2bc25bdc4ef16f5 0x185c5254af189de 0x2aae30a8aaa9497) (w 0x2d8a51cc4f51471 0x13e45634b638152 0x2d7630a8b5c958f 0x2f1a34bc6150d2d))) (q (q (w 0x183454a49f393e6 0x32e0a380ca952b 0x16425e3c34111a9 0x1dc2024bd984b6) (w 0x13b62768377083e 0x17ba5f4c25511e9 0x144c29a45fd8bfa 0xac29d8afc97d7)) (q (w 0x2fbe00e81f497db 0x2fc63aa841f0f51 0x2b625f9c05515b1 0x14da56cc28317a6) (w 0x7941434bf586ee 0x14645814bf780da 0x28b25fccb2f072a 0x83249bca1d126e)))) (q (q (q (w 0x16ba50ec2c90012 0x16ba516c5290a56 0x7ec4da4bfb8c02 0x2eb41414bfd840a) (w 0x2ffe5eb8398975b 0x15430d4c0196c6 0x2afe0288abe9807 0x15c629f8b030ae1)) (q (w 0x56c0c34c058a32 0x302604d8410980f 0x15620fac65f03e9 0x2941c44aff95fe) (w 0x4340898b5a9817 0xbae17585ee981b 0x303e3b4842110b1 0x304605380a10dcd))) (q (q (w 0xbfa609cb5f05fd 0x8145ca42c7858e 0x305e0088b5a982b 0x2c00780110e5d) (w 0x2a46064c199156 0x21ec573886a981b 0x15f260ec8951837 0x840564c1f8782)) (q (w 0x2fa056c28717a6 0x111c2dc40bf8136 0x308e03482689843 0x2c00780110395) (w 0x440e24c258a4e 0x1dd42108864984f 0x15b41d98a9c8843 0x30a62a485de953b)))))))) (q (q (q (q (q (q (q (w 0x1aaa615c2ab0509 0x4645e54c2d89d2 0x30be085877a9797 0x7d2618c7270b75) (w 0x8ac2b841f58ca2 0x30d610282fe9867 0xbda61bc3770f91 0x45459d4c39857e)) (q (w 0x44c3bf4b3b88fa 0x443bf4c3b821a 0x1e440058791001e 0x3c0058736987b) (w 0x71a61fc89f0022 0x1fa2620c0110016 0x2174008800f0016 0x217c0f7882c9887))) (q (q (w 0x311e09f87ac988b 0x16ea624c17b1242 0xafc28987450e52 0x312e2ae8b128e53) (w 0x21ea626c5131101 0x311a627c8590782 0x27e417a4c4782a2 0xafc28981ef0e8a)) (q (w 0xf642308ac293f3 0x16ec1d0821d0ab6 0x14d429c857d0b7e 0x144c11c89f904e6) (w 0x19e44f788f712ce 0xafc17a86750e4e 0x83c5e9467583de 0x914611467983a6)))) (q (q (q (w 0x2b0e11c883a93f3 0x23b2611c60f0c51 0x22543cc860f0956 0x136c3f84c518616) (w 0x1fd2629c71b0fea 0x315600780110016 0x2c38d81a10025 0x1aa0d0c00f0022)) (q (w 0x1ae0b9816d008a 0xa1262bc60f11dd 0x316600380230486 0x316e0a381510f39) (w 0x2e6641d8b991059 0x63e0c781930ed1 0x317613a89171241 0x315262fc00f0025))) (q (q (w 0x2c3774c55911a 0x226e44d800f0022 0x7bc13986671709 0x20cc448888f0472) (w 0x445be4667912a 0x9d44ac840296fb 0x31860398c5c92b3 0x16fa5c0cb810cb1)) (q (w 0x10d42d94c63819e 0x13f627e880698cb 0xd52403c8c30b3d 0xb640e74c678526) (w 0x266216cc525042a 0x21442c4c698b9a 0x31b63658c1c98d7 0x2c525bac44716e9))))) (q (q (q (q (w 0x14a42f64b158b82 0x10c4f34c6f8a5a 0xf0445649e7809a 0x31c6202840306ee) (w 0x249c41d81ef1159 0x8a41594c7384ee 0x27fa114c0c1017a 0x2f4c40c42b38612)) (q (w 0x31d604b8c2a93ff 0x288263bc3770809 0x35c2684a2183ba 0x31ee26a816e98f3) (w 0x254c63ec4db10d1 0xc2c30b816f0f56 0x2bb43d54c7f882a 0x185c43784d512a6))) (q (q (w 0x318611c8c6092a7 0x2522640c31515c5 0x2fa2641c18702b6 0x32162d1859f0846) (w 0x1a4c643c30b0c59 0x128c25386a89913 0x323627487349917 0x177c25182dd0b8e)) (q (w 0x322a647c3530bc6 0x26f42ce8c570b02 0xa9c3f6459d8c16 0x129c52a4c8b8546) (w 0x24fc1028c3294ab 0x9d400c81f89867 0x170c2ee41f984e6 0x29aa642cc850946)))) (q (q (q (w 0xd54488833f067a 0x2f542b84a6b8526 0x19740fc4bd58a7e 0x11a44724c918c3a) (w 0x128c32e88ed03f2 0x1964355861d12f6 0xd5411c8a6b067e 0x23964888313061e)) (q (w 0x61a535c06d0dd5 0x2fbc29a4c93812e 0x16125f7c5491502 0x165c2bc458587c2) (w 0x27bc2bc4c958656 0x32660508284992f 0xaf264dc0251715 0x53430c4c9d82b6))) (q (q (w 0x32862ae85ee993f 0x19620fec1fd12e1 0xa943f6480b9016 0x66443549718552) (w 0x32960f282809947 0x329e1a183450fd9 0x30b2074c0e90241 0x8c57e4ca98846)) (q (w 0x32b60f282829957 0x1722657c4db1045 0x197430e4cb188c2 0x32d646c88689967) (w 0x1f2c43584f10c9a 0x32de30b886a89e3 0x1d2265cc58b0fd9 0x17045864cbb8616)))))) (q (q (q (q (q (w 0x1f2c65184f0961b 0x61c07d894a997b 0x32fe18586589297 0x320a660cc8906a5) (w 0x2522641c0fb0202 0x320c4a5809d02b2 0x252e65e81ad0202 0x298a641cc8906ad)) (q (w 0xafc1838cbd8616 0x20bc4a5878910ee 0x25d4474494b996e 0x20bc1858877057e) (w 0x252e4a587ab0682 0x252a661c30b11d1 0x1a144fa494b996e 0x2de42074cc58d26))) (q (q (w 0x2e3465c4b79919e 0x30a63068c289973 0x1c82663c4db0c51 0xe842ad4cc988ea) (w 0xdba1d0c5350a72 0xfce2d889bb07e6 0x187464fc149193d 0x280e11c8a029997)) (q (w 0x2cc2666c2bf10e6 0x32c42df4ccf8b96 0x1cd428a8cb18b76 0x334630e86230d3e) (w 0x21da669c3050606 0x252c40b882f199a 0x333643586170616 0x298a66ac67d05f1)))) (q (q (q (w 0xc2c4178877057e 0x25fe4bf886b0c2e 0x21dc531c2bf05f5 0xc2c0f786590cfa) (w 0x334a66bc86b0c2e 0xcfc17a834716ce 0x55443442f5857e 0x187c0a9886896cf)) (q (w 0x145411c8a6116ce 0x188c34f87351962 0x7b40f381cf0c3a 0x1c9c4bd867d05ea) (w 0x21dc15f87490cb2 0x1fac436884319ae 0xcfc43586170616 0x33344bf85d3067a))) (q (q (w 0x79e4a58817105e 0xbd603f80790c3d 0x16842cf83a50ab1 0xfca2acc24f04aa) (w 0x8e443943f388e6 0x9d2417c6870672 0xc7c3f6494b922e 0x1b3c257497f8636)) (q (w 0x163458e44af8cae 0xf7a2c6c5b10b66 0x16362c683df886e 0xb12367c2390665) (w 0x33619b8333019a 0x2d7a162c547127d 0x81417f8bd31742 0x291420a88ee963b))))) (q (q (q (q (w 0x1a4c43c87890942 0x21ac30b862d0e72 0x144c2df4b678616 0x19644848cb4999b) (w 0x79c0818b66996b 0x1432278c87509e2 0xd4c34d894f18fa 0x10545de87ab0682)) (q (w 0x16bc2d88abd0bce 0xc6c4bf89711972 0x31f60f386170602 0x235453fc4d514fd) (w 0x169c2f8849111da 0xa2c4b88b290b9a 0x25c60f388750c2e 0x32d265cc151155d))) (q (q (w 0x33243f64cb58c2e 0x151c59485f50bde 0x144c3a5873d0a6a 0x21c40f281fb10ee) (w 0x21cc4b88b1d13fe 0x13c463e8cb50f96 0x185c18581e710ea 0x323c1ab44f190d6)) (q (w 0x25c630b86930e72 0x79c5c682051809 0xcf46598bee980b 0xd4c289829d0532) (w 0x1a4c4b8873d06ae 0x21c42a4862d0e96 0x79c17887eb10da 0x30144b8c8790c2e)))) (q (q (q (w 0x21ac185830110e6 0x301640b84f10b26 0x24b42138c8510ed 0x210c1458c7d91aa) (w 0x1ce438e87eb10da 0x332642c6170c5a 0x2154289809b12ba 0x167432f841d17de)) (q (w 0xd1c0e786510eca 0x21b44218299053e 0x79c40b82f10fd6 0x18ac18783130a92) (w 0xc2c3a5873d0cb2 0x321463e886b0c2e 0xc4c187871d0e72 0x21c44b885490c5a))) (q (q (w 0xc2c3f5886d1086 0x33643c886b0c2e 0x164c58e85191865 0x301443980cd03ce) (w 0x187a066c81709e2 0xf1c29a8533003a 0xcac2bc857d0b2e 0x73c39a8cb10586)) (q (w 0xd4c4df829d09d2 0x1c24393873d06ae 0x18b43a4874b0d26 0x21c443b88690a26) (w 0x185c3f5886d1086 0x1e2418088730ba6 0x79c4bf82470642 0x26f416285a28b2f))))))) (q (q (q (q (q (q (w 0x1d9434c842b0a32 0x185c1458c8b06ae 0x10ac4a942c583ce 0x181c04d8765053e) (w 0x2c0c01285e71716 0x2b6412c8519127e 0x81416282870506 0xc0418d897f0b2e)) (q (w 0xedc2f842c583ce 0x165e59485cd0ada 0x23bc47684231655 0x17d415d84910c46) (w 0x153412385bb0d66 0x1fb42e085470a96 0x7940fd8ba30a6a 0x1fac436884301b6))) (q (q (w 0x1c9c43b81e70b26 0x21c43a5873d0e92 0x16740ec85968b3b 0x79c43888770a26) (w 0x16762c9886b0616 0x1d0405c88cd18fd 0x26c4cd8051008e 0xe5415a85f116be)) (q (w 0x7742e682df0052 0x36c5438b030a8a 0x2c7417f828b0a32 0x21cc162859d040a) (w 0x205c2788593019a 0x185c18581e710de 0x8b454240cd90d6 0x13c621c8a04858b)))) (q (q (q (w 0x177c2f184650b8d 0x1676577858688cb 0xd5c19f833d0626 0x171e316869311aa) (w 0x215422d83750d49 0x10dc1b787150a66 0x1d942c38547086a 0xa342d785b1157a)) (q (w 0xf642e3828b0522 0x144c3a2857d0afe 0x21b4421859310ee 0x8e443c87eb10de) (w 0x1cf43a4870910e2 0x21ac30b830b0e96 0x108c21388e48b8f 0x21d4149865f925a))) (q (q (w 0x18b434987390b8e 0xbc43f5886d1086 0x21ac30b830b03ce 0x161a2e3c87310f2) (w 0x1d142be869987b2 0xc4c64848178e12 0x25ec19f833d06ae 0x18b432c88d50d26)) (q (w 0x79c17887eb10da 0x21e443586170616 0x2c42472c52f0472 0xb4388822f0d3a) (w 0x28f41ca85110e8a 0x319429f85430afe 0x158410085af0b66 0x157c21c85b2805b))))) (q (q (q (q (w 0x6cc076816c872b 0x4f44ba8ca715da 0x21bc01683370fda 0x150e1ca823903ce) (w 0xdbc15b85cf05dd 0x5cc09e8063105e 0x79c18c80ed02da 0x157e0d9886f15da)) (q (w 0xcec6538975066d 0x2bb40d9816e905f 0x150c09e897500c2 0xe5411c886f066e) (w 0x5cc23c85d08a87 0x162c0308bbd12a7 0x2bb40d9855f0fda 0x20bc2a183410f56))) (q (q (w 0x1d245b3862b14a6 0x1d941ca85190cb2 0x21bc472828b0522 0x21ac30b830b03ce) (w 0xe562e388730472 0x18b434987390cbd 0x10322a1c2930c2e 0x150c43a455f8776)) (q (w 0x210c43c8873072a 0x79c17887eb10da 0xe56066886b0616 0x9cc1ec81e90b39) (w 0x1c244b387450afa 0x21dc28987490c16 0x21b446a833f067a 0x150e11c85930fd6)))) (q (q (q (w 0x188c1ec87190b0d 0x1c2415d87450afa 0x21dc28987491406 0x8e42c987eb10da) (w 0x171e2a1828d051e 0x21dc28988170e91 0x171c19e86230e32 0x8e42a1828f051a)) (q (w 0x1fac436887110e6 0x2e522a1c5930c2e 0x1a4c332827303ca 0x1fb22e3c23906aa) (w 0x24f43b2858b005a 0x2ca42e3828b0522 0xb643981e70aba 0x16dc5448ccf1779))) (q (q (w 0x14f43f6858b154e 0xd043d58519150e 0x150c2ae8b29005a 0x21ac30b830b10de) (w 0xcec46a402d83ce 0x32c22a1c2930c2e 0x197e16185c78e6a 0x85401e8b730c46)) (q (w 0xd5c2be892704e6 0x1a4c384872712ce 0x144c31687490c16 0x1fac436884310ee) (w 0x235419f833d0472 0x21d414985d310e2 0x1a140bb47eb90e6 0x185c1aa86930cca)))))) (q (q (q (q (q (w 0x25fc43982390526 0x103c42a417783ce 0x28d41f783e900da 0x181c2bf8591121e) (w 0x158c2f88aed0922 0x1fb459485cd0a8e 0xd043d58519150e 0x8e4437897f02ee)) (q (w 0x21d42a187eb10e6 0x21ac30b81e7005a 0x185c46a41778616 0x34c4a445918526) (w 0x10541fb81b3079a 0x143c57680670eca 0x2c8c260836f145e 0x17d42e584910756))) (q (q (w 0x1a4c1ab83010bde 0x9cc3358665129e 0x14fc29e81e50412 0x21ac30b830b10de) (w 0xb443a829303ce 0x26462e87ca8cd7 0x21543b2841100da 0x168c20a841d0856)) (q (w 0x14ec13986650e3a 0x179c06d886903ca 0x19ac2a38563177a 0xa4c0f3886b0c2e) (w 0x19ae0ee802d10ea 0x36a342c6170cd1 0x151c2cf87251632 0x1a1413981e50a7e)))) (q (q (q (w 0x1eac28c866b0afe 0x5dc0ee85910682 0x21cc11c85430fd6 0xe5401688750526) (w 0x185c18581e7019a 0x12f42fa402d90d6 0x15f2066c3210ac6 0x5de28987490e12)) (q (w 0x6a43e581030f11 0x21ac0f3802d0332 0xb7c17282fe805b 0x12f60428920872b) (w 0x36a2a1c3c113ed 0x79406d459183f6 0x8e4499853e8cd7 0x1eae18487a48d0b))) (q (q (w 0x22ea3f5cae70de5 0x15a441e4817854a 0xd74243482f94b2 0xa1c020486b86b2) (w 0xa2c03681e504de 0x243e1b8840c91cb 0x24ce182829b06ad 0x18724a4ca4d1465)) (q (w 0x97449e495d8606 0x157441e426584ca 0x10743b949719072 0x215a4bacb8f0ec6) (w 0xabc2d9497f883e 0x1e0a4fbc4350ad2 0x235216bc9e105ae 0x3c6204a058526))))) (q (q (q (w 0x173419185f0947b 0x241648285a2949b 0x25e2542c58b0b61 0x884589497983de) (w 0x2c461b887c295df 0x2c663af842b1079 0x1d7a595c8a716f9 0xa445afc7770612)) (q (w 0x29d25b3c35506a6 0x71417f4a758526 0x2e3e30c871296fb 0x137626f84dd0d55) (w 0x134426680cf0c31 0x1f6041807d07fa 0x17721fec20101b5 0x73a26fc5250a42))) (w 0x1aa41878313067e 0x2fbe21489c511aa 0x602c55d0be9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,62871485144761566481203340),(18,127008760782983),(22,1753174),(32,11677712430),(53,544755279439118145865691332752),(62,529536853946572257977050633234223793979407),(86,7600851288121161269392),(95,62871780364736984255660168),(101,58654781710055101314142536607662866461),(102,1121523314298642585),(105,8117414157133615882380),(107,190769294295066),(109,101167352152230),(113,1121528809910419486),(114,711627570298839070),(115,212523165492200682788326650029407069528578917757329434),(116,64684246675880554179764358),(117,1121530462130856103),(124,534854176828936409132123234440),(146,6715331001493094449206),(162,13651113095330943262770),(174,10604478619),(175,7822338331537795268742),(178,132506722214096),(179,104576031423286146071388186),(187,38689869460746878073782314),(199,79167052046361),(208,564555065922452715531917860897),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194621209362531),(243,14362787926),(250,2028374673607142817089751238328326),(251,10847144907794660253702),(252,747804643539490373091471999016),(254,1121523315976298665),(261,8523413684433464967302),(262,1035923583082487942),(263,1035927981128999046),(264,1035927981531652230),(267,1540284404713799705),(276,594274089419844137426158207116),(286,2150183021712667094620374800023562),(288,11678351531),(289,11544125578),(290,11678343306),(296,100059182276637),(305,544755278406032920444406988938),(306,1121528813870096557),(336,2271877479334687806636249575604240),(345,4722911470105294929952),(348,2028404385074964498368057458114566),(350,720663361889640587),(352,121509726724252),(354,1040455771153162409),(355,828762948898177171),(356,12081062034),(357,12215279762),(363,136351656902713),(364,14905496164052754554914),(373,1121523863249158325),(378,122406174417886809864421391),(389,95),(432,14794739153262386675778),(447,12027664488512367419398),(448,12027736546106405347334),(449,12027736550504451858438),(450,11142189231282564939793),(451,1121523315976560841),(452,1085481323139809415),(456,14564319433),(458,103916131229862),(464,891425031574052344718489354278),(471,1121528813870252208),(476,614088687900872197106937569428),(478,2028466291749516073564784185065478),(481,1040457423172321486),(484,262466865186225991416331493382),(485,31243321878943707634555287773012210295862385197087),(495,1085492868750647441),(501,111611974123661),(505,8892357585753643548848),(510,1040432681274736809),(528,927820695726858321),(548,2028466291749516060052333485178886),(551,1121526065158389941),(562,931043344366741608341088698420),(563,64986478135268016132923446),(592,136353804386393),(599,2434136767347830231678982132613144),(606,10551947481161817915423),(607,136354006221005),(622,123314123386407213708361757),(623,1693423836756484184),(628,15089945614031377539106),(630,100949106403997718168330257),(632,1085497268072161425),(637,1288077324331507726),(638,23879015370781403396653070),(650,194620672491619),(651,194621209395299),(652,227),(653,136355079839911),(664,1121523315976626377),(672,38689869442725882091987023),(673,13355929156955451023407),(679,2454431560583041301546289728946210),(680,13208413748962376736809),(683,13282160193960348811304),(684,7464818089662154145019176805572648),(685,13282196226605859799080),(687,936862535235256395),(694,1080992019110232232),(695,119311374590104),(696,9150666051479267508390),(697,100067437764751),(706,269902968788200383292715319340),(707,1639371844329504812),(710,75264524628591469214933137),(712,828762948831142057),(715,75264487744095128357609640),(718,277331515718200797126260490274),(731,132506990485703),(739,123324084731801904668377138),(740,1675405039931916340),(744,136355885252788),(746,74962256293719262833090758),(749,911162559004888571988586995760),(766,136904768463032),(772,1878064273109434418),(773,28455207006),(780,14351864145614343323654),(781,8486466158039661658246),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,3449143),(787,38689795660247137419395104),(788,4722803383716721328160),(789,3547451),(790,27717009502),(792,3318031),(793,3350799),(794,3514641),(795,1040449725382910154),(797,3514649),(798,3186971),(799,1508763056686776390),(800,3514653),(801,94018647244934),(802,3383583),(806,3514655),(807,576512431497666574),(808,14499591230488700059682),(809,9187541526327286505660),(810,14794739135668052885538),(811,14499591248083033849922),(812,28992077918),(813,9150404803109803728950),(814,3186983),(815,123324084731801904668377107),(817,61479228978961233119319965065135325250),(818,3383599),(819,8486321981818891796527),(820,20335034462),(821,101167352152103),(822,316946806048744545341571121166),(823,118211460325511),(824,1396182408629731366),(825,3383607),(826,19940752691209069401735408180477222959),(827,2941263),(828,569507430690109531080629567622),(830,3547447),(831,2434136757675242939008448914014232),(833,3350841),(834,91282459710610469839831087),(835,3416379),(837,127008023109798),(839,100615985381462),(840,80273610948709),(842,69521204589671502350762184),(843,36574175471422334782791712),(844,1639371844329496620),(846,3547457),(847,3187043),(848,2028448957264014187361744988487686),(849,3187015),(850,14647165200672710262850),(851,3252597),(852,14942313105852063088706),(853,15052993570294320398402),(854,3285353),(856,1121523315305160857),(857,4722888963654916227154),(858,2892111),(861,3481935),(862,3514703),(864,4722884448509946953815),(865,3383639),(866,27506309415048039130251290),(867,3449175),(869,3514711),(871,1414189110893363247),(873,131957033476281),(874,2842911),(876,32342381650910976496230442),(877,3514715),(880,247616118703174372530829410332),(882,3318109),(883,711649014735487006),(885,114363101986891),(886,13023977838920633810992),(887,1035908187906162790),(889,80273610948722),(892,4722789871818260496410),(893,1067478470241165512),(895,117659959230603),(897,1080944184179867760),(900,3416427),(902,69823878608786598065922194),(909,702641815480746012),(911,2213861520664204460058),(912,8892375597952793968813),(913,2810167),(915,3416435),(916,35063092006408789804113967),(917,287236849347507371761057022026),(919,1116972981198831736),(923,80273610948714),(925,3449209),(926,3449191),(927,15906513073),(928,64685206127272410331078795),(929,3210003707894929006617),(930,1630362445917470767),(931,3416411),(932,27918336094),(933,28186771550),(934,576509136654090271),(935,75264192600716640590938286),(936,114363101438023),(941,100949254004974105169363023),(942,136903694680245),(959,684627416971264024),(973,7896134288640320413774),(976,1441222253261094941),(977,72846340947973834312122568),(981,819740902209036316),(992,21542994014),(993,12618090910408166268998),(1007,316949224232501754411876810784),(1008,2596428235151942711924780267995153),(1010,819735405792378934),(1012,927821796849270862),(1013,103368544647890739590266967),(1014,963869287847886934),(1016,80273610948698),(1018,80273610948704),(1020,2974031),(1021,130873009199294453656182826),(1023,10551947485558857785373),(1025,74962293182703809416765640),(1027,7464827993182210142120247191535660),(1029,576512433376804890),(1031,1040449725382910156),(1035,797233352922775664),(1036,828762947891486858),(1037,977399328853983289),(1038,1400676665629884486),(1039,1121528813870399686),(1040,9187582063123053093072),(1041,12765570287955625000989),(1042,14161338506),(1047,75264229273503114548084790),(1077,188022797295683),(1101,1035926881885814886),(1120,783705507583754289),(1121,1639370194860736556),(1122,819706265579470877),(1123,75264192600716640590872729),(1124,196819561537603),(1125,196819561537571),(1126,125359158403281),(1127,113813011112078),(1128,1117019159009239136),(1129,1117019161626460249),(1130,576512433376854048),(1131,1117024659184681049),(1132,157236269940767),(1133,1288082825849528351),(1134,1288165843473989729),(1135,38689094467781960545853454),(1136,1026940026482163865),(1137,1585320401054597151),(1138,51680335159311),(1139,3088695),(1140,576512433376870426),(1141,4722911482202540408888),(1142,4722803383716721393696),(1143,4722803383716452892704),(1144,8855473062466563088465),(1145,788217906391629963),(1146,2028448957264014187371642338213922),(1147,3481959),(1148,38689869460746878073749542),(1149,4464634545523806421080),(1150,74962256293719262832951494),(1151,1121528264047395029),(1152,1026940026280878283),(1153,8412692695292820635790),(1154,4722875446808451612720),(1155,1026937277300465809),(1156,3547423),(1157,11142297321521979711530),(1158,269902968788123804504984715298),(1159,936862535503691847),(1160,11806492730052581908512),(1161,1080949679992873053),(1162,28723642462),(1163,2482463),(1164,103370832354882263429341199),(1165,106389641527148872540037137),(1166,932341891634348191),(1167,1035927976296177703),(1168,1288079523354763278),(1169,6442836011),(1170,1121528813870399654),(1171,1360145914559586318),(1172,91280319559469721832374286),(1173,10604380193),(1174,1020099166546597750554042433568),(1175,932354531118497878),(1176,114363102494918),(1177,11806492698165737947153),(1178,132506722082992),(1179,596756620066319953411897024646),(1180,11179150264627227738126),(1181,2629947),(1182,1121528814205984944),(1183,1044962122311065775),(1184,1121523864993988761),(1185,87971601793039),(1186,87421442768950),(1187,932341340871843994),(1188,26296202859679909463449626),(1189,1292559484488859662),(1190,55011991514685236757053486),(1191,3514721),(1192,2892097),(1193,614092314309414180515849937036),(1194,10604257310),(1195,10201604120),(1196,232756908816962640674497576974),(1197,2892123),(1198,117269494108169190139822114),(1199,16617114724944771795730637837180223498),(1200,1056858),(1201,38689205292383034577305632),(1202,941366128016760879),(1203,3481903),(1204,1035927975893524519),(1205,5866722219609308266574),(1206,932353985255563403),(1207,1630427866859126826),(1208,9187527987483609186358),(1209,2547999),(1210,1080977169931051089),(1211,15089733908563597942790),(1212,38689426680315922522431502),(1213,3547439),(1214,2810191),(1215,927794855592730641),(1216,1117010367546597430),(1217,2892119),(1218,1121530462063755417),(1219,132502963167313),(1220,136351656443961),(1221,932333094467485835),(1222,932341891634380959),(1223,14315123807345938333762),(1224,1040445877024710791),(1225,29319919527920163138961440),(1226,1666395090623021111),(1227,2744607),(1228,2031745),(1229,1040432130981970062),(1230,123616539322239865447612450),(1231,126450683011155),(1232,126454307012669),(1233,10469916733),(1234,13208413754460270542886),(1235,614054529363309102598229131288),(1236,14315123789751940145186),(1237,711631969956159518),(1238,86868331618334),(1239,63228831621216),(1240,85768349671451),(1241,923333041904107668),(1242,74962293209726508034556072),(1243,16443138194),(1244,16711983288),(1245,132505715417264),(1246,3481969),(1247,1441222253059768345),(1248,131955691233424),(1249,14832722058),(1250,11806492698715896414225),(1251,3449203),(1252,833263249520951440),(1253,15200693644016407478328),(1254,1414180314129186847),(1255,113812742193233),(1256,1855553419247812640),(1257,1049465171377447046),(1258,977398780709625990),(1259,2028404384168011861222355525255174),(1260,1360145914492403726),(1261,136346555850807),(1262,114363101986951),(1263,96218408665226),(1264,136349642858551),(1265,1116988373153439787),(1266,118761685942470),(1267,584376614251204040031361687691),(1268,8892393606303452627088),(1269,11806492734450561318944),(1270,136355885293748),(1271,3481963),(1272,103915594293390),(1273,576949579437753854169768378502),(1274,1414193508939915290),(1275,1121528812259319953),(1276,4787153802823830214726680507973770),(1277,8892272009660383592600),(1278,1035947225669755014),(1279,6789226074625692450975),(1280,35063092006408789468790858),(1281,4722848419710847303727),(1282,4722875441308611502112),(1283,93698170950993854387904562),(1284,132506722107441),(1285,1121528814205796553),(1286,927828394320977935),(1287,14905419600110645796898),(1288,131953073455153),(1289,131951059410991),(1290,1040449725315760270),(1291,770203507882049675),(1292,1026942225639629000),(1293,118208171425882),(1294,8486313020257289437351),(1295,74962293209726508034818248),(1296,136351858401432),(1297,136903694032953),(1298,75264635363109006095352008),(1299,616566683083077915697698963595),(1300,1914089222441615402),(1301,1914056233065988110),(1302,16175112368),(1303,106389641527148872540094481),(1304,136905573990569),(1305,1288077324331507738),(1306,34156139369260888915304480),(1307,72846488431799447536992288),(1308,4722848418613416312911),(1309,2028466290842674116885172300431366),(1310,1026919682631098536),(1311,916185041101089603360561643547),(1312,9003002018100078502036),(1313,316941969902793790644325449754),(1314,931027632500442595834974175257),(1315,1288081172622204957),(1316,114363102093451),(1317,436896997980028953),(1318,136903694655641),(1319,13577312604388730871887),(1320,8486479672687237652682),(1321,1085494518957400233),(1322,871548477747684348346489184288),(1323,1035925232752582790),(1324,819754099772031030),(1325,810743601982406702),(1326,9187577559523492823249),(1327,1878060425422848074),(1328,576512432705716250),(1329,170432020275238),(1330,65289927304997658451706002),(1331,436900847076179993),(1332,114363102478471),(1333,114363101437967),(1334,238047958810662),(1335,8486475169637500305608),(1336,316941969865886788396133883930),(1337,8486466158589753508040),(1338,111225898279994891749154863),(1339,8486331036855090659496),(1340,1896072624640639046),(1341,792729752825897095),(1342,247614002861602096447494873094),(1343,134156257042493),(1344,13208413754460270772294),(1345,1121523315976634537),(1346,132505111232685),(1347,1121523315976364201),(1348,8560329705974331457736),(1349,1121530463808970968),(1350,1085463729074946190),(1351,1080992019110232231),(1352,1558296054712582175),(1353,932356736584630410),(1354,500915750973232424705161973518060919259202),(1355,932356186829086859),(1356,15571148998),(1357,1612416766616289350),(1358,8855486620551492485288),(1359,73752592536779443454320793),(1360,111611034689682),(1361,100949475365906288218857546),(1362,1040450275608510671),(1363,1121528814205984976),(1364,10551893412126692425745),(1365,11806425144171730042905),(1366,828762948696940713),(1367,576512431497666586),(1368,103367400792108542938767439),(1369,2941275),(1370,2170475350252355925755882562535503),(1371,69521130771167260804972683),(1372,8486466158589753524424),(1373,932332544577454225),(1374,132506990485680),(1375,792729752087707787),(1376,1666466560019808338),(1377,100059182391339),(1378,2271889873848535090615370251567138),(1379,284758853980834210783664201807),(1380,136903627759817),(1381,6775131975356348764950071230414920),(1382,8486322025257252274310),(1383,2068998919981883390543564107759622),(1384,3039579),(1385,544757697290793403921059741836),(1386,128457260727661745998151750),(1387,1085494518957547718),(1388,130303940485286),(1389,8560262128886417915934),(1390,1085497817626738888),(1391,1085463728604979342),(1392,7627077366491404415415201427030088),(1393,1441205211099496473),(1394,1044962122311000233),(1395,1540294300586934359),(1396,511805949951477851509452113648690531991618),(1397,936862535235526815),(1398,125359158263965),(1399,70126220951324129169359015),(1400,12987016787981905813536),(1401,932341891634348177),(1402,12322848430735546228806),(1403,1002761658545695085601533558850),(1404,9187564043225576104141),(1405,1630361895557636173),(1406,1049465169229701254),(1407,2434149150677748454006948261855266),(1408,70124486732194071539032209),(1409,127008761258150),(1410,1085497266528559277),(1411,1044962122311327951),(1412,14430118089),(1413,127008090284233),(1414,1666466566462398514),(1415,16617195862012337906097615703833329682),(1416,12618469225971206258775),(1417,8560329705972183711912),(1418,136901546647641),(1419,136905572950073),(1420,8855256889684113629238),(1421,12618090908207934595091),(1422,1040432681274704047),(1423,1121521666105204940),(1424,55011991501157942717718582),(1425,8560329705974532849870),(1426,1121521666105114777),(1427,936862535503929483),(1428,136904768413877),(1429,98967590600818),(1430,127008761233513),(1431,15503769766),(1432,1085492868750647503),(1433,136904768684245),(1434,1121523865061089449),(1435,1121523315305275561),(1436,7674777879852000264246),(1437,968361341260742680),(1438,96218677100583),(1439,1103507267192979656),(1440,6040182827),(1441,1896072624640639014),(1442,112443752355270242096283730),(1443,111528129662833257819537440),(1444,7674638245172531699743),(1445,9187564043226314367183),(1446,1630361895557480459),(1447,14564352146),(1448,1040450275608486035),(1449,1634898480936575074),(1450,1666395641519816759),(1451,972895730300936330),(1452,1117025214175502509),(1453,788210208669253766),(1454,4169211884478937694233),(1455,1116992772810154000),(1456,7933036814229268979851),(1457,932353986262196362),(1458,96218408771726),(1459,792356585258722914493660520480),(1460,9187577559522083479729),(1461,83569394008097),(1462,1040455773166624934),(1463,69823804979453883109982342),(1464,69521389052606440527167622),(1465,2089335797133173826439968242941962),(1466,13651113095329869389879),(1467,15369437304),(1468,8855432564711244300430),(1469,12322934001327489499150),(1470,6789226075723257692294),(1471,1878064824006098994),(1472,4722789847626051567654),(1473,8412526042313250930856),(1474,1396179110161997862),(1475,125908511481958),(1476,810742502202261534),(1477,8523413693231168536710),(1478,12416573609),(1479,13466420430076284846086),(1480,9150287705671201398812),(1481,1116976276981891161),(1482,15571148966),(1483,100949253964441708053258310),(1484,827006212637382408263510179854),(1485,788217355763310608),(1486,8486321992267675230262),(1487,6457072074813548388382),(1488,11812593799),(1489,9187577558973266985127),(1490,136903694917816),(1491,959381633421082768),(1492,932325396946477086),(1493,13577348635934797389871),(1494,96768768704678),(1495,111225898316026438285582384),(1496,1121514518809747640),(1497,8892141388778314014750),(1498,26599578134329822517215302),(1499,12064621012759039246370),(1500,4722848418062922276878),(1501,1896078671618916402),(1502,1099008064873668765),(1503,1121528812326559913),(1504,436900844592824345),(1505,74959009283906837427200087),(1506,5829855740962542395422),(1507,576512432571416605),(1508,1103483076057931942),(1509,968374535802929182),(1510,8597218685024632193230),(1511,83569997979735),(1512,83570534850647),(1513,96768768655499),(1514,74962256293718159898493070),(1515,113812943519882),(1516,131957301805227),(1517,1044952773643403353),(1518,136904567341208),(1519,8855364996965891448886),(1520,87421443194934),(1521,1121528814205788361),(1522,1540279456911474719),(1523,10551947485558790660121),(1524,18112759891526742782501747786997104674),(1525,13208386729564038815782),(1526,128106460790951),(1527,1961690084333363158372389939711608533112758728707461611537),(1528,7600761199081552486428),(1529,15906463915),(1530,13208337187767973437478),(1531,96768767614991),(1532,1040449175492542598),(1533,132506721951920),(1534,614091105974070521880817033383),(1535,69521130766659259036942470),(1536,569517103240364572985693126790),(1537,69521130766643865874161798),(1538,1121528813870317752),(1539,720663362090942603),(1540,936862535235526801),(1541,1085481323139948679),(1542,932345739924988042),(1543,927820695659610193),(1544,7637740263321761865758),(1545,828762947891314822),(1546,127558852468911),(1547,564555066033151200969620537478),(1548,1116991675178483832),(1549,1540348728023187544),(1550,188030850433112),(1551,13355924648408021327914),(1552,13651113095330339184727),(1553,4464548966684787605536),(1554,124806650757288),(1555,68915413320611904489603206),(1556,13872496542763753201720),(1557,1085463728873414798),(1558,2292159898610742275262896285294626),(1559,968374535802044440),(1560,1878064824006230066),(1562,1040432681274720431),(1563,7600770183740147687454),(1564,170432020283447),(1565,824246153184886808),(1566,810742502202212376),(1567,98967590600810),(1569,927840490828922958),(1570,8486430115490425069607),(1571,10469236763),(1572,10552240223382927564814),(1573,75264524642109965081100456),(1574,1035891143395270746),(1575,113256879095883),(1576,684613671464960032),(1577,702641815480746077),(1578,98967590600800),(1579,4464548966684519170080),(1580,792729753228730503),(1581,86871888322587),(1583,564555065922452710034360025104),(1584,32342123198311368346558481),(1585,13651108582381641228307),(1586,1085495067438088337),(1587,11806492730052850343968),(1588,16443154561),(1589,927794302950825999),(1590,235859606241368),(1591,16711983320),(1592,827013462945659626067772170254),(1593,11142869348493644128270),(1594,1085463728873529489),(1595,100949106390486919353589774),(1596,28413151371721600210911258),(1597,6936696433977169379421),(1600,1441218407722090521),(1601,70372502667296),(1603,3383424),(1604,2629760),(1606,13761780040724289822754),(1608,411078048925814595148352666896638757109794),(1609,788217906391629969),(1610,896302744545095595916033155121),(1611,1914089222441812010),(1612,932341891634380939),(1613,8523413693231168536719),(1614,720663362090967179),(1615,14351864145615215878150),(1616,1121530463808970936),(1617,117653515804703),(1618,792729753094307879),(1620,18777373921608059924081185396179214370),(1621,1049465169229701263),(1622,96768768688167),(1623,12765583799854018740253),(1624,112443752355270242096021554),(1627,14362353750),(1628,576512435457097759),(1629,3408000),(1630,70372502724658),(1631,3539072),(1632,70372771168288),(1633,70372771119130),(1634,1445718706331508762),(1635,38689205319406831364472861),(1637,2028404384168011861222356397809670),(1638,13651108587333000773682),(1639,9187582063122516156623),(1640,503637843795665278203456558679590902759458),(1642,238048025960486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1342619c14b0d41 0x1d24314874707aa 0x1840b743d589b2 0x2c0088c5e89a3) (w 0x13461a284d08e93 0x2a861fb80d31541 0x5b2620c0ef02d5 0x2df262ec0ed0686)) (q (w 0x136447a41c98392 0x317e4f188b896fb 0x31f61ac835b09f9 0x281263fc0590179) (w 0x2a840b74a058c2a 0x321615f88e89543 0x322e0d181ab0ea9 0x2fd2647c0fd0dcd))) (q (q (w 0x126c2f14ca783de 0x14e2659c6170612 0x2a6c2fa4cb586ee 0x1eae3d587bc9537) (w 0x3326416830910cd 0x306652c83091831 0x16fa669c1a30f51 0x2f1a66bc2bf088e)) (q (w 0x23d25e3c6170346 0x336643e87ef108a 0x2014450884f11e9 0x54c0aa861e99b7) (w 0xdc45968a4e99bb 0x337e22186a0965b 0x2a9a4e6c2391399 0xf1c2694ce18b12)))) (q (q (q (w 0x95c51e414f829e 0x33960f78bea99c7 0x22d2673c2391171 0x144c3a24ce98472) (w 0x33b60d4879699d7 0x33be0cc81a90ef5 0x44007800b0fe1 0x1e1c255886699e3)) (q (w 0x21fe43f8cf099e7 0x1d22678c31b0eb9 0x107446b47498eda 0x33d6285850d19e6) (w 0x33de0cb81a70ef5 0x33dc3ab81930ea5 0x33de24e87928327 0x33e642b80770ecd))) (q (q (w 0x6763cb819d0f71 0x246267dc39501b5 0x10543a5864f0d8e 0x11a4574491991de) (w 0x33f620e88ee95d3 0x203c31b83e90b61 0x1cc0a88766901f 0x130a67fc17d02f2)) (q (w 0x107c3ba44c386d2 0x24844424d0190ca 0x175458588fc9a07 0x1756297838d170e) (w 0x27921fec1d907f9 0x23f61c68aa508de 0x309e007800b184d 0x181a4e5c62d1395))))) (q (q (q (q (w 0x54442b4d0595da 0x5f40bc80851a0f 0x342e2a489ca9a13 0x1f32686c38d1205) (w 0x2ba2687c79d09b6 0x23ec39c8423084e 0x15243168c5711da 0xa424589d495d3)) (q (w 0x34463658ae693ab 0x2412689ca4903a5 0x287406d49058a92 0xa543f04a1d94ee) (w 0x291c46c87ac852b 0x804115853e8fc3 0x24e649c82749a2b 0x345e3cb849d10e9))) (q (q (w 0x262a5e7cbcf10e5 0xed401a498b82b6 0x1c0a1dac0bb0182 0x3466377872f1a16) (w 0x346e3bb807710cd 0x2cea608c0a91821 0x40c61d4d1d820a 0xb660de82d89877)) (q (w 0x2e5a27cc4f918ed 0x13ac6574b9789ea 0x53e27b814e89d7 0x244227bc1af1939) (w 0x13bc52a49118c2a 0x295608b8bca89df 0x26d25d7c60d175d 0x148457f49b5945a)))) (q (q (q (w 0x1616291858495ff 0x31c22cec5230b39 0x7342ac44f389e6 0xae60e082b8839b) (w 0x19e22acc1df0b19 0x13d403e458d83ae 0x13be30784ee80fb 0x29d20b3c4f502cd)) (q (w 0x184415944f58c2a 0xfce51683f28567 0x13e22acc2ad0ab1 0xd945d34611883e) (w 0x29d65d788848cf3 0x29c25d3c25b1479 0x254c3034a71828e 0x250e4a1892692a7))) (q (q (w 0x1f525e5c1470f6d 0x13dc3fa4c37986e 0x2f0e5e18d1898e3 0x22020c5c18b148d) (w 0x12145738c7786ee 0x21ae4358842993b 0x32be3da81471101 0x29f268cc2050ae1)) (q (w 0x23d268fc535003a 0x1eba47ac54d0a96 0x8c419b4d219722 0x7642c84d23850a) (w 0x220453a88888b23 0x24a649487d694eb 0x224a556caad14ed 0x349645e88750936)))))) (q (q (q (q (q (w 0x2e4a693c4db1111 0x311c3e64d2991b2 0x248443d4d2b98b6 0x13e2696c7cf010a) (w 0xc5434b4d2f883a 0x34ce18a877e9a63 0x244269ac29304e5 0x34de28786f10d3a)) (q (w 0x2f0a69cc1ab1735 0xc546854bc39a66 0xb2699c8810f16 0x1bba69dc10b090a) (w 0x1dbc3ea810d09ee 0x13dc3814d3d8f6a 0x6644828d3c9a7f 0xa4c28381a30356))) (q (q (w 0x109c03f8c329a7b 0x193c55785c309b2 0x30ce47d88ed18ae 0x1a5c14a83150ea5) (w 0xc5469b42958a92 0xa5614a879311e2 0x214496864502f9 0x1e62478c293083a)) (q (w 0x1e143be878f1866 0x1b043e64c338f16 0x323a360c7db0f96 0x2b9c4d14c8f8206) (w 0x24545028d330d96 0xb4250829509ee 0x1dea14ac041022e 0x1a5e34b83151866)))) (q (q (q (w 0x30ce3ea8cb91101 0x12ac5c98cb90ef5 0x10414a8c330d2e 0x32e442b4295806e) (w 0x1b0447889190d2f 0x40c085802d0936 0x168a14ac041052a 0x148c5f448f1968e)) (q (w 0x23244658313061e 0x1cf44888bab0846 0x2814349871d125a 0x1524149862d0e96) (w 0xc457684d0968f 0xdba114c0bd0452 0x10cc2178aed1882 0x8a602c808f0452))) (q (q (w 0x134608182bd0ea5 0x1f2420e89050fa9 0x24ac3ce87d30452 0x6640d484d119de) (w 0x10414981a30356 0x23ea114c2950312 0x148c2518ae90b86 0x109c5d588c9168e)) (q (w 0x1d2c482871d0e7a 0x13462a482930c5a 0x32e43ea4b478082 0x2d1c3778881021a) (w 0x2aec3f44b478452 0x1c6e373871b0026 0x2fa608680fd19dd 0x1c6e482841d0e36))))) (q (q (q (q (w 0x1f52620cc8f0efd 0x6a4620810d0e36 0x2d1c0d181ab0332 0x8a602082290526) (w 0x8a426880d90ddd 0x1de214ac2950082 0x34ea268c15b0206 0x107436587c9121e)) (q (w 0x1f544828915082a 0x12c02984d119de 0x6640d180410526 0x1c6e11482950352) (w 0xa5438d8d3d0081 0x6a406c8c408e37 0xa5438d8199121f 0x284c5f742298452))) (q (q (w 0x244c26b84f70ee6 0x201462b88ed07b6 0x18b434988a1109e 0x251446b4295910a) (w 0x10414a82f10936 0x1f6465c8884852b 0xa5611482950e37 0x22140868cb90fb1)) (q (w 0xa5611482950e06 0x1dcc3ec810d1a7d 0x68c0d581990f72 0x217a114c229052a) (w 0x2b9c1b88ae915d6 0x105426f886b090a 0x315c67e87390d96 0xb4699862d122a)))) (q (q (q (w 0x8a408b81030942 0x235412a8bae852b 0x11a435584e90c46 0x342c47d8313061e) (w 0x1c742a488c91196 0x1ce426f874b0e7a 0x108c2138c330c5a 0x1dea46bcc5711da)) (q (w 0x11924a2c10b1a52 0x25140164b47991a 0x193446b849b0956 0xb214ac295122a) (w 0x42c3bf48d7822e 0x754091832897df 0x2fbe5f781c903a2 0x32360d181990f39))) (q (q (w 0x323e24d81990d81 0xb2685c1990f91 0x6244798d29991e 0x6244798cef0216) (w 0x34de0cc87d49a67 0x664620c1a91881 0x8a45f48d331a77 0x6a43bc4d33852a)) (q (w 0x34f6081815b0346 0x34a6677810b1a51 0x40c5e14d3f9a7a 0xa546998d3f01b2) (w 0xa546998d3f0d1e 0x2f0e0cc86e68d1f 0x34cc69f868f01b2 0x2bac4314295852a))))))) (q (q (q (q (q (q (w 0x315c1b88377082a 0x1b2c43a8d25090a 0x8a44578915022e 0x18ac6914229852a) (w 0x272c19f854e8d1f 0x1a4c18a8c81137e 0x8a438d4c818c5a 0x40c3ec4229852a)) (q (w 0xa541148ced0332 0x15342a58b7c8453 0x28bc2d1862908c6 0x18b438e86e90856) (w 0x23740d782bc852b 0x203444482950eee 0x245432688a910a6 0x1ef4502833d067e))) (q (q (w 0x20a445e8293178e 0x201a14ac2291166 0x73c139854d13c6 0x1e417a8b730e2e) (w 0x1f740a8892107aa 0x22a4429880d021a 0x1934316871d018e 0xcfc32c897b122a)) (q (w 0x20a41498a05067a 0x22f414a872f1112 0x30b214ac2291166 0x23a4213845d059e) (w 0x13ac1a988ed07aa 0x136c5e38147198e 0x1b6c31686930682 0x128451742cf922a)))) (q (q (q (w 0x23cc55d81ad0eee 0x193431686e911ba 0x222416787bd122a 0x117640688531152) (w 0xa5422e811711b9 0x8a445e89150c9a 0x136426b88f4852b 0x219c20e8af10b46)) (q (w 0x235419f833d052a 0x1ba44548853101a 0x22f4459862d0e3a 0x237214ac2291112) (w 0xa5414f877709ee 0x203444482cf0f7a 0x245432688a910a6 0x188a14ac229117a))) (q (q (w 0x111c45f445d867e 0x1b430d83bb09a6 0x4343ee81511242 0x193443c82950e5e) (w 0x8a444489150db6 0x2bc4262848689d7 0x13ac43383771546 0x18b437488791112)) (q (w 0x22cc48a86cb0d7a 0x1cbc0888229117a 0x237214ac229052a 0x222416787bd02b6) (w 0x19344548853101a 0x8a445e8295122a 0x13ac06c872e89d7 0x1cba14ac229052a))))) (q (q (q (q (w 0x1ddc3ee810d09ee 0x68c0d581990f7a 0x2192114c229052a 0x1f044e2429586ee) (w 0x7040e185be89d7 0x196602a8b268383 0x22c238dc4471999 0xa565738485052a)) (q (w 0x25123e0c1171865 0x20a62558807822e 0x20241be839d0891 0x22c457384850906) (w 0x1cec26c84df15ce 0x1d2c4768c570d96 0xb424d8037122a 0x1f1c640877a806f))) (q (q (w 0x42c3e08cb90f7e 0x45c47684d909ae 0x12ac4a2437d806e 0x45c48a864d06fa) (w 0x200c1b74037806e 0x1b2c08687ea86fb 0x1b02224c02d122a 0x112601b84491972)) (q (w 0xdc224811117dd 0x12ac403802c806f 0x245432680370936 0xdac1f48a1e806f) (w 0x1126498840b06c6 0x1f061b4842d06f9 0x32743e6891910ad 0x1e2c48a86cb0206)))) (q (q (q (w 0x1a4c39c8415148a 0x126c443862d11de 0x1fae01b8229005a 0x10540858a450f15) (w 0x18b439c869311de 0x245432688290452 0x102a01bc0370fd6 0x25fc3b3462d9662)) (q (w 0x14c025861a8fd7 0x6ac0d487529007 0x62408182bd100f 0x323c65186c0857b) (w 0xb424d8037057a 0xdc5f480371a76 0x43415e8c408d83 0x42c36042bd82ea))) (q (q (w 0xaf601b82bd19de 0xdc69e8175121d 0xde01b8d29057a 0x1f4a15ec513183d) (w 0x128457346c18332 0x1b1c08b88790206 0xdc44488bf0e96 0x214e2258cde9053)) (q (w 0x1f740cc8cb91111 0x277a414c0371052 0x21e610180a7814e 0xcda474c0a916b5) (w 0x40c19448f58472 0xca60ea81d10392 0x243e294852b0b59 0x2db248cc3ad072d)))))) (q (q (q (q (q (w 0xe345a88b570396 0xb1616283fc928b 0xff63b981a50f2d 0x2c8a4bfc007079d) (w 0xf3c20949e38aba 0x2d4656c85b0964f 0x1d560ca818d0ea9 0x32e432780750ecd)) (q (w 0x2df618586970616 0x64c3c6818f0f9d 0x64e6858858831f 0x1d8a5f4c1991121) (w 0x1d9a5f7c8590356 0x6ac3b84c2d8356 0x31060cc87cc9867 0x1de25f4cbe90fad))) (q (q (w 0x6a43ca4c818322 0x30ce6198890991f 0x201c3c681a50ed1 0x32760d487f4900f) (w 0x9e2651c6d502cd 0x9e618581ef0cd2 0x2cd2334cc4110f5 0x13dc39b4c418ad2)) (q (w 0x28966378a24999b 0x2212640c18d1901 0x224266fc857083a 0xd0463c4c8f991e) (w 0x1ebc6278239028e 0x2742627c30b1122 0x6343e749d18682 0xb0263ccc8d0f5e)))) (q (q (q (w 0x10743ec42c186c6 0x68c3d64c8d8f92 0x348e14983509a17 0x1e72694c2d706ad) (w 0x3206640877b0336 0x5ea53dc20714f5 0xe0a651c30b1946 0x81c2a243838d46)) (q (w 0x11cc53742078726 0x7bc41e4d3388da 0x67c3ab4d3b915e 0x334c42c4d3d8f3a) (w 0x225c0cc87dc99a7 0x20cc0cc87c49a7f 0x1be618586f89a83 0x34f2072c0e50fad))) (q (q (w 0x34cc34a47558eaa 0x4440e34d3d94de 0xc2c0bc4d438232 0x5f6185817c82f3) (w 0x143a240c30b0901 0xc2c285450f8616 0x5ee185817a8a17 0x246a0bfc30b02fd)) (q (w 0xc2c267491b8616 0x133618584cc899f 0x1422286c30b0a19 0xc2c24245098616) (w 0x121e1858486890b 0x134a241c30b0905 0xc2c49644d38616 0x100e1858402925b))))) (q (q (q (q (w 0x1002202c30b0809 0xc2c20344018616 0x193e185864e880f 0x23b246fc30b11bd) (w 0xc2c4c948ed8616 0x28be1858a2e9327 0x23aa523c30b148d 0xc2c3a548eb8616)) (q (w 0x245618589148e97 0x1caa305c30b0c15 0xc2c565472b8616 0x29861858a609597) (w 0x2bd2557c30b155d 0xc2c0654af58616 0x10618580408197 0x281a477c30b11dd))) (q (q (w 0xc2c4114a078616 0x23e618588f89047 0x299a359c30b0d65 0xc2c5e04a678616) (w 0x18a618586289783 0x2e6247dc30b11f5 0xc2c4ac4b998616 0x31261858c4892b3)) (q (w 0x315a159c30b0565 0xc2c6114c578616 0x280e1858a029847 0x331a46ac30b11a9) (w 0xc2c0bb4cc78616 0x2e061858b8082ef 0x25e265cc30b1971 0xc2c47249798616)))) (q (q (q (w 0xf5618583d491cb 0x33d2405c30b1015 0xc2c5e34cf58616 0x28161858a04978f) (w 0x2ba2642c30b1909 0xc2c49c4ae98616 0x1f8618587e09273 0x62a67fc30b19fd)) (q (w 0xc2c4e5418b8616 0x34261858d089397 0x23c2435c30b10d5 0xc2c01b48f18616) (w 0x13ae18584ea806f 0x8a214ac30b0529 0xc2c67e42298616 0x1f7e18587de99fb))) (q (q (w 0x1a5a482c30b1209 0xc2c16746978616 0xc2e1858828859f 0x2452414c58b1279) (w 0x185c44a4d458db6 0x352636584849a8f 0x18fe1bb863f080d 0x2dc453980071385)) (q (w 0x2dc6011820e9387 0xa126a5c06d09f1 0x21ca655c2831956 0x20c2279c3c109e6) (w 0x21ce4408869194e 0x2a2a653c05902d5 0x12a43554d4d8b96 0xba41934d4f894a)))))))) (q (q (q (q (q (q (q (w 0xf0411c89589aa3 0x25464a8850e92b3 0x1026a9c5891279 0x2f242f84d55963a) (w 0x29ec5fc4bc98636 0x23c2084d578546 0x356e2c58b2a9ab3 0x16826aec5fb02e1)) (q (w 0x1ba438e850d07c2 0x159c59f4d5f8846 0x101259fc5f50be2 0x13642864d61810a) (w 0x23343294d63882e 0x359611385908ca7 0x4724a5c94b02f9 0x2caa6b3c007001a))) (q (q (w 0x33c3504d699652 0x85413946a188be 0x35b626b88869ad7 0x2c126b7c90902f9) (w 0x159c2d94b058b16 0x158418e8b009ae3 0x9841d742018402 0x25444e2431d954e)) (q (w 0x2c061568b2a92a3 0x2bfa6b9c2391185 0x35ac6484aff843e 0x4a406481789aeb) (w 0x40427b86f28193 0x1eec3ba8d7781f6 0x68c0d587db0f32 0x1bca6bcc1990352)))) (q (q (q (w 0x1ba26bdc10101f6 0x102c4324d7d990e 0x36064848cbe9aff 0x2745464d8382fe) (w 0x35e66bc88949b0b 0x2afa63fc08f18fd 0x56c0b54abf801a 0x8e45304d8780b2)) (q (w 0xdbc23a85ee9b13 0x159429f83870446 0x362e54984128acb 0x2b462df8ad109a5) (w 0x25f627c897d1561 0x10f26c6c2050a89 0x111c37c443d8172 0xafc09f89489b1f))) (q (q (w 0x364615f8948827f 0x1f726c9c44709a5 0x1b542694d9581c6 0x365e2898ab48dab) (w 0x5ea5c7cb8f0b0d 0x305a6ccc6bf1212 0x134a60bc00f0016 0x1d1c3848727147e)) (q (w 0x366e1e085130d6e 0xac26cec1050371 0x60c0c089b3182e 0x36740d6810f01ee) (w 0x305e30b8c548303 0xfdc1e680ff03a5 0x6040da81b700ce 0x31a460b866f0bf6))))) (q (q (q (q (w 0x5bc0698d128303 0x31843e74d1389ce 0xfda630c7691122 0x31826cec3cd0bf6) (w 0x24ac4b08c618c2e 0x367e15280410516 0x368652483cd00ad 0x43441983070ccd)) (q (w 0x74c4b58da09b47 0x367c30b878d1b46 0x2c1412f8d1301f2 0xa9412b80410302) (w 0x19bc1b78033182e 0x159c2b485a718d2 0x17d460285f11662 0xce14583f918de))) (q (q (w 0x162c2f68c69182d 0x6065f1856701f3 0x185c1a783410f5d 0x31243228693069f) (w 0x1b40548c791b2a 0x2d8430389df09ce 0x305c18d82e5041e 0xa2c33785d31392)) (q (w 0x16b42f38af90602 0x89c0c0836f0b12 0x26640198c6f1662 0x31864958c609a27) (w 0x318408b86170ccd 0x344c152804112c2 0xdbc57c83010516 0xcc63782270302)))) (q (q (q (w 0x159c56e40339332 0x2cc401985b30b62 0x224a019c99918de 0xcc56ec6170c2a) (w 0x4c406880f48067 0x259433340f588f6 0x4242c680410c2e 0x4c660b8301064e)) (q (w 0x104630861712c9 0x4c408b82fd0506 0x258430180f508a2 0x2ef4582825d04b2) (w 0xd941728c170b16 0x35342e585f11462 0x3d60198add1332 0x224444a86751065))) (q (q (w 0x4c64458847111e 0x180e020858d8c2e 0xc6c0ea820f17a6 0x169c2d28c170cde) (w 0x114423686070b16 0x28c42f685d30b26 0x35342e585f10602 0x30e2228cadd1332)) (q (w 0x22544198513103a 0x151c30b888f1122 0x19d62f883010bda 0x144c0c58a790c91) (w 0x22543d7878d0f9e 0x2ef430b888f1122 0xc6c08b8c170b16 0x123c1b886750642)))))) (q (q (q (q (q (w 0x17c42a380f508a2 0x172c6a685ed1462 0xcc1b28add1332 0x18b402787f48067) (w 0x122c08c81111206 0x3d62588add111a 0x225446c89731871 0x3d440d883312c2)) (q (w 0xcc49586170f9e 0x62e58282b081eb 0x7840ed81df182d 0x20762458aea8ceb) (w 0x102a53cc6171121 0x2c1430383e70916 0x17942b4881d0562 0x16242d885ad01ea))) (q (q (w 0x2b742588b1f1662 0xce4cc80330cea 0x3d62d58b331661 0x95c1f3c6590485) (w 0x2b7433a80f484af 0x208a07ac99904ae 0x111c1a0814701ae 0x35e30b88950f5e)) (q (w 0x300a411c4d50462 0x90412180070142 0x10c4576882295f3 0x28b44b08033196e) (w 0x223a411cadd01ea 0x9643034b338c2e 0x208c57c8c038b16 0x28b459885cb1a9a)))) (q (q (q (w 0x3d44cc803315ba 0x159c1e78a729047 0x16c42d986590b12 0x3d44118add075e) (w 0x20ca07ac9990066 0x208e30b88951b22 0x1cf40208cad0a69 0x2f9c3a186490472)) (q (w 0x22543d7878d0a26 0x208c19086170e87 0xc044958c5b12aa 0x2f9e14180409047) (w 0x259419b893b069d 0x51c4c680410472 0x185c3b487af033e 0xb9460b8bbd1046))) (q (q (w 0x151c2b485f10602 0xcc65b80f50b5e 0x2da46a68b3312c2 0x10c4216836f0b96) (w 0xcec53c89990cea 0x10b41b785cb14ba 0xd3e4cc86750862 0x1354576823901ad)) (q (w 0xdbc2e58a5d0c0e 0x29e433a8431085a 0xa0c17e8caa81af 0x208c06b80409047) (w 0x2da41a785f10bda 0x25840198cb701ea 0x10b41b78d4d0b96 0x35e4cc86750862))))) (q (q (q (q (w 0x16cc2c485671571 0x305a07ac5b1075e 0x181a1a7cb0505ca 0x15742d385e71386) (w 0x17b2411c0f50ace 0x3e42d6493b98d2 0x2efc019834f1046 0x351a07cc99901ae)) (q (w 0x8e459985790a26 0x185c41949c394f2 0x2da62d385f49573 0xc14181859d0e51) (w 0x185c3f988951066 0xa940208a1d0b1a 0x17042e68c17048e 0xf4c53c8b330be2))) (q (q (w 0x29cc2b48ab7079e 0x2da45f18aa70b5a 0x164c06b80f501f2 0x35e4cc85d30066) (w 0x3e60a086d50ffd 0x180a06bc0d715b9 0x17da0a0c301171a 0xd3a2fbcc690646)) (q (w 0x35a301c999177e 0x9f45ca47298722 0xdbc23a8ca11392 0x1574553831d0b12) (w 0x2664539840f01ea 0xcc06b87290cea 0x2a662ae8a988fff 0xc0418d8b851571)))) (q (q (q (w 0x162c13286069573 0x1b3433e8ab9182e 0x159429f87c303ca 0x2a641b885191a8e) (w 0x32dc248855d1942 0x10b446689610066 0x35c33a8b3108ea 0x2a6618388328acb)) (q (w 0x26340208a1d0b1a 0x185c3c687430f9e 0x9742d785470bd6 0x300c3038bbd0676) (w 0x1ca40ee81d70b16 0xcc65b85d30b26 0x29e406b847512c2 0x2a64098425d9666))) (q (q (w 0x1f3c4c6804114ee 0x2be430b878d0e86 0x181c19d82df0686 0x15a42d285ab182e) (w 0x174c2c985ef0a8e 0x4c65998a79196e 0xb9460b822717f5 0x8c18d820e8e87)) (q (w 0x2e3456c8285182e 0xc7c18d8c168047 0x2be401180410b1a 0x17ac3a186070b52) (w 0x164c12e81310602 0x2c9446689610ba6 0x15945988475085a 0xcc06b86750ffe))))))) (q (q (q (q (q (q (w 0x181a011cadd1332 0x16b42f285690316 0xcc216858901ea 0xa44fe418b81ae) (w 0x1b1c57345a995d6 0x4c42f587428fff 0x1c2c2bb857f0c0e 0x351c12e85130ffe)) (q (w 0x124448084750976 0x32dc56e89990776 0x286459989610066 0x224439480d70046) (w 0x2552098c6170cea 0x16a43d7892b01f2 0x305c22386070686 0xa941548d470bca))) (q (q (w 0xf3c1f4818b0b5a 0x28640988ab701ea 0x2b7433a8cb712c2 0x35c01986171332) (w 0x3e601183bb0e52 0x111c0c38c5b0d89 0x180c0b88d470372 0x11d423b83711942)) (q (w 0x2c94498804f00a6 0x16241f583cf06de 0x1594553831d1432 0x2b7433a8cb712c2) (w 0x35c24880331332 0x3e401183bb0e52 0x220c3678bca8047 0x8c21a8adc8067)))) (q (q (q (w 0xc6c180858c81af 0x305c2e98aa70be2 0xab415580411332 0x17ec2d885ad0456) (w 0x164c06b80230bfe 0x180c30340f995ba 0xab460b8c690be2 0x3e44cc89f70b62)) (q (w 0x4c656e802301ae 0x208c173845108f5 0x305c1b785ed0be2 0x162c2c486010bf2) (w 0x26644fb81810262 0x19d406b802301f2 0x27bc4e140f995ba 0x1b240208b291626))) (q (q (w 0x3d43e182ab0b4e 0x24c458f8371196e 0x15fc2c58589182e 0x124433a851901ae) (w 0x27dc6a3896101f2 0x4c656e80231332 0x2c7c4fe897f14a1 0xdc448141819262)) (q (w 0x1cf4639853300da 0x62e388870b12f6 0xeec1fb80b5081d 0x6041b4818b0afa) (w 0x144c11c82df14ee 0x2ccc60b80410c0e 0xaac2a385e50bd6 0x16b4553828b055a))))) (q (q (q (q (w 0x351c4fb81310b62 0x35c011899914f2 0x2d607c8add0cea 0x8e425c8c811271) (w 0x1b404c80e318b6 0x25842ae804113a6 0x29a4207899914f2 0xa2c15682ab0c5a)) (q (w 0xfcc50c8aed0b5a 0xe4405a85ff08e6 0x35c56e867501f2 0x185c42c40238046) (w 0x2b5436440b58046 0xddc5638ab10afe 0x106c3b440d78a26 0x117c281835d0d4a))) (q (q (w 0x32c4198816709a6 0xa943538c17059a 0x161c02087150556 0x2e5c60f82350472) (w 0x1af436d87090e4e 0x174c29986fd0dee 0xf0456e85931332 0x3e62918513016a)) (q (w 0x186466e844d09a5 0x8d42c387130e2e 0x1c2460f81bf0476 0xf0437e86f70db6) (w 0x11341618ad08263 0x8ec11a8b8e8317 0xcdc53f816684bb 0x1c3c31586db05bf)))) (q (q (q (w 0x62c12e8c1f0e22 0x11a42dc43eb8782 0x111438586d9138e 0x186412e898f183e) (w 0x232c1f5815502a6 0xd641ba837b0262 0x2b742c9852301f2 0x2802098c513016a)) (q (w 0x271c2638b4508d2 0x222a1f5c5770e16 0x8ec16f43f38c2e 0x54c0c5423b82aa) (w 0x134c1f584cc8317 0x188439a86ab088a 0x741ba823b0316 0x232446585350a66))) (q (q (w 0x1c3c315873d0db6 0x4c42bb87110e16 0x16b42a385e50ad2 0x2c7c1e985890b62) (w 0x124428980d7196e 0x26642e9867515ba 0x351c05a83c107e6 0x35e5998a7912c2)) (q (w 0x162458f85191645 0x8c06b855d154e 0x35e33a8add1332 0x1dc098c6170ed1) (w 0x25644b0423b816a 0xfae05a82df94f2 0xfce06b828b082a 0x2ccc6a3897d12c1)))))) (q (q (q (q (q (w 0x2d456e8999127a 0x1c242a1441b882a 0x25841e084030d6e 0x15fc53c8415016a) (w 0xf7c2588cb70836 0x124433a83f31332 0x24d220dc0d715ba 0x15f2228c6070bca)) (q (w 0xf0411c84030ff2 0x258405a8a790a26 0xfbc6a3893d1666 0x8c1f9841b0876) (w 0xec420a8add1332 0x207c59943f381ae 0x111c5da837106ee 0x32dc20a84911a8e))) (q (q (w 0x25841e089990962 0x19d406b8a7907be 0x106e28c80b515ba 0x305a1f9c3f30476) (w 0x24f40fe844f054a 0x11de56e89990aba 0xa94154844f182d 0x11ee56e89990b56)) (q (w 0x79420186770a69 0x27c425dc28300da 0x12ec14245039806 0x307c5a98bd28977) (w 0x140c25d82310486 0x29e428989610782 0x11442d785470bca 0x146423b8b3308f6)))) (q (q (q (w 0x106c21d83ef1a8e 0x23341d883f30082 0x19d405a80d7082a 0x35e011899915ba) (w 0x1af429a8bf70805 0x307c385870f0e7a 0x12ea1f9c3c10a26 0xf0428983f30462)) (q (w 0x106e15f871e87e7 0x2a2c21dcbcd0bd9 0x157423b874e8977 0x17e42fd85b714de) (w 0x35c24780230976 0x8c2fd84ba88ef 0x146423b450381ae 0x111c4cc8cb7022e))) (q (q (w 0x25846a3843f15ba 0x35c2fd85ec88ef 0xf7c11d45659332 0x17b453c85cb12b2) (w 0x1054145847b0082 0x35c2b285ad0b5e 0x258433a899915ba 0x16a634a84528acb)) (q (w 0x10465b81170b19 0x10542d583f30eb6 0x2cfc3038301069e 0x366c2d483690b96) (w 0x164c06b802314f2 0x25842e9867508ee 0x2ccc2b485670a8e 0x351c56e85650aba))))) (q (q (q (q (w 0x172c2d4434f9332 0xd3c23685a88b1b 0x8c2b285670aba 0xd3e4cc8add01ae) (w 0x2324269837b19b9 0x1b6c39985331196 0x1c2c38785c90e7a 0x351c28985771402)) (q (w 0x305c599845b059a 0x159c2b4855d06de 0x174c33a8add0a8e 0x159653c83c11332) (w 0x144c50085c10bd9 0x266406b8d470782 0xdbc1c584528b93 0x17245998d4d0a7a))) (q (q (w 0x162453c85650a32 0x35c1a7857f0b16 0x19d44cc847715ba 0x17e4545434f92c2) (w 0xa2c20a82de8717 0x305c15280410476 0x17342ae85f5044e 0x2a9c1ef893d1516)) (q (w 0x35c4cc8d4d0716 0x1bda16fc67515ba 0xf6c29980f914be 0x32dc3ad8377156a) (w 0x16c42a38bcd1b36 0x11dc06b80230b5a 0x29e428989610782 0xd3c6a382df1666)))) (q (q (q (w 0x1d6c65b40f995ba 0x35c0118bcd1b36 0x8ec1f5438b9666 0x305c2e580410ab2) (w 0x113c2f6828b08f6 0x2b7406b838b0b5e 0x11dc07c84151332 0x351c16f8a7912c2)) (q (w 0x5042fa40f9869e 0x31044cc85d301ae 0x164c06b80f90ad2 0x3e656e899905be) (w 0x17046cb85470bd9 0x1354281872b196e 0x29e41e0851301f2 0x2ccc4b0847701ae))) (q (q (w 0x26641a78d4705be 0x12ec65b40f995ba 0x1c2c39e853306ee 0x28042bb85470b82) (w 0x29e41e085130b92 0xb7c59980f90afe 0x26644b0834f1a8e 0x11dc56e80d70046)) (q (w 0x14cc55984d281f3 0x8ee14b86228283 0x121a14bcd990805 0xddc3ad86b90d8e) (w 0x111c289814085bf 0xddc1e081511a8e 0x16cc599854714f2 0x25544cc8add075e))))))))) (q (q (q (q (q (q (q (q (w 0x111c6a3414181f2 0x35345998a7905be 0xaac0a0841507be 0x21403a80410262) (w 0x35c33a895512c2 0x5064cc80f915ba 0x29e42a383f31a8d 0x172c6a685ed1666)) (q (w 0x19d406b841507be 0xb7e56e82ab1332 0x162c2c4843f0ac9 0x16cc2d88bcd0afe) (w 0x2b7406b8023075e 0x4c415582df1332 0x32dc04280750082 0x3e456e895512c2))) (q (q (w 0x6444ab41318282 0x9c074414192aa 0xbc4a0822f0276 0x15a462082af064a) (w 0x38c09884fa81d3 0x266456e80f903ae 0x8be1e08a788277 0x192c35d840712c2)) (q (w 0x4ee09883770276 0x2cca16fc5191505 0x266416f8cb70276 0x265c203413b81ae) (w 0x258453c83c102fa 0x28c42e589e506e2 0x75c07181310276 0x266406b8add01f2)))) (q (q (q (w 0x31e407481408277 0x3e456e80d71256 0x3a609d81891332 0x305c2c582ad0b5d) (w 0x2b7406b85f70277 0x50449580e91332 0x172c2ac432581f2 0xe2e2c58bbd069f)) (q (w 0x159c1c58a4d182d 0x24ac63c8141064a 0x266407c8add01ae 0x144c52f414181d2) (w 0x24846a3857f0c8e 0xd0c53c86070782 0x2ccc192cc1718d2 0x2b742b3855d0716))) (q (q (w 0x50407481311332 0xfae4b080f912aa 0x4ec1f9c0d71275 0x3a44cc8add07d6) (w 0x11ec63080408277 0x162c2d685af0516 0x3e456e83f3182e 0x4ec4b080e91332)) (q (w 0x2f3431f8cb68277 0x16346a383c10a26 0x8c2c58bbd14f2 0x151c4b0813101ae) (w 0x4ec2ae8b330ace 0x2ccc192899915ba 0x266456e813b0aba 0x25540a080e90262))))) (q (q (q (q (w 0x972011c96101f2 0x15dc2be8afb1196 0x1c2439e837b0316 0x31f465184fd0a26) (w 0x5446a386470c92 0x164c53c83c11892 0x3e44aa81410262 0x2ccc2a3802312c2)) (q (w 0x3a64cc8add0aba 0x32da09dc6171361 0xdc4269844713ca 0x35c6a3896109fa) (w 0x4ec0bd86470e8e 0x25540a081310046 0x17b42e5822f01f2 0x3a44b0899901ae))) (q (q (w 0x266406b85ec8047 0x4ec6518a7881af 0x2b7406b856715da 0x19d40a081311332) (w 0x13544b080f912aa 0x8e01185fb0046 0x2d206bca5d0c0d 0x1a1443040238046)) (q (w 0x271434986650a32 0x2fbc14582a5102a 0x162c2ac893d0ec6 0x15746a680231886) (w 0xc0454585cd05be 0xe1c0af40b5980a 0x44007800b0b12 0x2cc418e8aa7184a)))) (q (q (q (w 0xb7c29685cd016a 0x17b205aca8b1a9a 0x15da074c5ad0bf2 0x1cf438485330ea2) (w 0x2cac289874b1976 0x15fc2c58c3f1136 0x3a42b485470046 0x30f40d48c5481f3)) (q (w 0x724180832106ae 0x1cf429a81ef105e 0x296c643874b0d26 0x3c00885470046) (w 0x4c659585130016 0xd5c575819501c5 0x14cc2dd82f306e2 0x1a4c39e89c70a6a))) (q (q (w 0x7244178c870e96 0x151c01185f10b82 0x1cdc0988b2b0a26 0x15a400780110016) (w 0x315209dc593121e 0xc0464181418356 0x4c415580130276 0x3c005889b0e6e)) (q (w 0x243c2c980230022 0x16c414580e90ad2 0x414193413181f2 0x45c1b785cb0be2) (w 0x27c2078ab7079a 0xc044958c828277 0x36741b7418b8046 0xa2c0c585f10b96)))))) (q (q (q (q (q (w 0x4ec2d8825f055a 0x159c2b480f90262 0x4c40e9890f01d2 0x36c08888228277) (w 0x208a0c5c5b114ae 0x6562b4832701fe 0x33fc3ce8bc70f9d 0x364068892b1366)) (q (w 0xdbc20889d3021e 0x243c0ca85f10b96 0x1b448a864d0ace 0x104305896718e6) (w 0xab4152813b0316 0xa2c0988b0501d2 0x34601180f90b62 0x14cc0f78513107d))) (q (q (w 0x2f043c9413b8a6e 0x20ea0c5c88f1072 0x65629b81ef0276 0x259c639806d13b9) (w 0xa2c01180410c16 0x4c406885b1054a 0x208c556422f81f2 0x16c433782a5160a)) (q (w 0x344004822f0592 0x34607480f90262 0x17fc07a8a411261 0x16241b785a705ce) (w 0x17342f8890f0ace 0x320a07cc0e901a2 0x8be64081318046 0x9765b080a913bd)))) (q (q (q (w 0x62c1b8873d0329 0x10404c84110e96 0x2bb4117825d0562 0x3e42d886070516) (w 0x8c411866f041e 0x29340ee85690a8e 0x17c4172831b0602 0x3a42b380d10b9a)) (q (w 0x111c24340d1921e 0x34605a80d081d3 0x24ac07cc0231981 0x62e19d80d1086a) (w 0x1ba40cac023190d 0x9765d28b30845f 0x10d449584150c51 0x223412e42b18046))) (q (q (w 0x3440c583010562 0x8c3d087ae8317 0xc04158c62904bb 0x2cc42e585f11912) (w 0x24ac20a802303be 0x18a462a4325886a 0x24ac20a8023064a 0x172c06b4325886a)) (q (w 0xdee2188b3115da 0x3440c5832518de 0x2cc42e58a308317 0x62e068818b03b6) (w 0xc962e682e50be1 0x143437889090fc1 0x26c455743eb882a 0x38c192837b07d6))))) (q (q (q (q (w 0x8c0c581dd03c2 0x62e06884351256 0x3e2192c52d199d 0x10d4180892b0676) (w 0x135419280d70be2 0xfce011835287d7 0x62e06883eb0315 0x315457681a10c51)) (q (w 0x4d437f41a18046 0xfae0038803030e 0x2c009814109d5 0xfaa005c0230022) (w 0x2a0a0c09f020a 0x4040a0800b83a6 0xc04172832701f6 0x27e40a0832687d7))) (q (q (w 0xc8c403414183ba 0xac426a81410342 0xfac06b837b09aa 0x17c451885ab0602) (w 0xc943498a5d0bda 0x1054011826b190e 0x31bc2168431086a 0x6860038d8a8283)) (q (w 0x16ac1438afd17da 0x10405483250bda 0xbf414341418282 0x1c59342b18152) (w 0xf3c08b861a864f 0x6e4401818686f7 0xdec0078bbd022e 0xc8418d8c410226)))) (q (q (q (w 0x43400541b98be2 0x1040dc809f014a 0x10b421884350562 0x16ac52e8c4118de) (w 0x17c418d83010bda 0x3440c583250282 0x694275400b816a 0x5060a388f481a3)) (q (w 0x6e6223811710a9 0x1ea40cd8c8713a1 0xc041908bbd0f0e 0x162c2f685f10ace) (w 0xac66208cf11886 0x1acc0dc86970f91 0x218442b8bef0a26 0x17042e588650ab2))) (q (q (w 0x31046788c430562 0x2d4005885f0046 0x10fc25d88548373 0x16ec2df8cd70b82) (w 0xafc289874b138e 0x217c430885710ca 0x2d400581b9105a 0xa4c31340b58046)) (q (w 0x2a241d4853c8563 0xea64de860a86f7 0x182c64189bd0bb5 0x114e0c88a3287d7) (w 0x100a23bc6cb090d 0x2dfc65d447b89e6 0x6fc0e1857c89e7 0x140e042817e89fb))))))) (q (q (q (q (q (q (w 0x182a2acc4350b61 0x1a4c48845659452 0x15862b085b28b93 0x17d2175c2e505d5) (w 0x182a2edc5ed1aa2 0x2dc414145f793de 0x10742874603850a 0x18fe2898cb08c4f)) (q (w 0xa1a33ac21d1589 0x146e0548b630a36 0x2452179c2f30741 0x15cc20846778d7a) (w 0x1a1604c84108ae7 0x134a2b2c3c10ac9 0x20ec22386958782 0x1a5e41f8831105a))) (q (q (w 0x2f9461c85d916e9 0x271c36386dd0cfa 0x1aaa352c4470dae 0x1d6a353c4930932) (w 0x1ce452246b78cee 0x8c46a46b98d26 0x1b260cf83410d8b 0x1b5e1bb8d491229)) (q (w 0x5c12782db13ad 0xd5c06481290436 0x14e200bc17d0256 0xd4a064c51703e2) (w 0x6644494017802e 0x44408c87028257 0xb6e0118cba8437 0x221228bc5f70af9)))) (q (q (q (w 0x15414245f782a2 0x2d845838a150b56 0x32fa36cc09d022e 0x162c4da46dd94da) (w 0xafc53046f783ae 0x12143918c388dfb 0x1c3e24d88948e17 0x3012327c0230c9d)) (q (w 0xc243cc88bf164a 0x1c464538301060e 0x2abc65e8c9f12b9 0x20415cc0230572) (w 0x193c19f830500f6 0x321c349835506ae 0x2dac43d47138046 0x1c7e5a1874a8e2b))) (q (q (w 0x2152394ca350f9d 0x2194430885f0e36 0x6443e7472b90ae 0x223a3a1ccef0f1a) (w 0x12743a9474f935e 0x3a61bb80e88ea3 0x1fe658f8b250239 0x51644381451105)) (q (w 0x1d963b786d70ec9 0x1dbe36b899f0905 0x224a3ffc0231229 0x35243ff48159a2e) (w 0x16f42238144903f 0x208e23784568b7b 0x17c2394c7290fb1 0x2232411cb4f1046))))) (q (q (q (q (w 0x303c44946c18d82 0x2ec495482f92ea 0x30c416d40bb8312 0x21563ed87d5135a) (w 0x1032464c48b0731 0xf34464805707e2 0x103600387f906c6 0xed6003805b0769)) (q (w 0x1fe64dc832117b9 0xa5e44883c1052d 0x1302464cd811241 0x328460284751376) (w 0x232e24e848488eb 0x200a47ac0d9128d 0x122c4fe4803800e 0x2e0c0fd8bac9203))) (q (q (w 0x104c1f2841083f7 0xea61d485a287cb 0x103249ac13d02d5 0x51c444440d811e) (w 0x14ee29d8a8e9273 0x16ca49dc49b0a15 0x2c7c00549558ad2 0x14ac5d3400b87f2)) (q (w 0x13462688c3a92af 0x8024aec61518cd 0x8fc6c24201855e 0x25d60d78d8692c3) (w 0xda313c6130c4d 0x184c6af40378c1e 0xed60eb83b492fb 0x29ca487c90f143d)))) (q (q (q (w 0x184c478497f956e 0x265e1b28d3291e3 0x19d211ec1bf0479 0x2a460046758a42) (w 0x183630689049333 0x1a82228c58908a1 0xd7442946a186ba 0x1f7e30b87de90a7)) (q (w 0x35ca482cc4f10f5 0x1854158424d849a 0x16362f2858c8563 0xb3a206c00d0819) (w 0x8c1aa42cf8346 0x1856014890086ab 0x165a01bc5d3006d 0x184c67e45978636))) (q (q (w 0xb3e30b82ce8c27 0x1f12480c371090d 0x34345ab49ad8612 0x2db4012838d000e) (w 0x1bec207402596de 0x31dc43446fb919e 0x31ea23dc47b080a 0x21a626984cd027a)) (q (w 0x1dca1d6c3ad0a75 0x23041c2453b80ee 0xa443b443858ed2 0x22543a7871e9183) (w 0xfe40c5471f911e 0x1c9c2de899e919f 0x4440e945bd89e6 0x1140b941118232)))))) (q (q (q (q (q (w 0x1512022c16102ba 0x1f220aec393004e 0x54434a43939a0e 0x1f3c65c887a8d2b) (w 0x26be58f8b34933f 0xf424d8c04b02c1 0x107c31443d1809e 0x5bc63c4197832e)) (q (w 0x26b43ee49b58312 0x20f418488bc935b 0x21ec14b88589377 0x19340bd42978f9e) (w 0x27466be8cf49387 0x1d5a4e9c239183d 0x1f3a4ebc7d9053e 0x33cc69849f998d6))) (q (q (w 0x217c431878710ce 0x116022816c9403 0x1d9a0b6c54f0ce9 0xc441ab454f8522) (w 0x1aa435581cf09d2 0x23343d14a19895e 0x67c3b4447388e6 0x25523d1cc8b0f5e)) (q (w 0x284446a49558552 0xfc124823c9423 0x1f7201fc3350666 0x30ba124c77b062a) (w 0xe8c0734335822e 0x8cc19f87fa81cf 0x20843034233851a 0x20c438988568747)))) (q (q (q (w 0x1fbc422887d0f9a 0x1f5c4ac87cc9043 0x20ec4f588b8943f 0x59e6a2816693d7) (w 0x2a02514c3c10805 0xd043d44a318a26 0x294611c88609483 0x1e2a52dc2391015)) (q (w 0x5444184a5d860e 0x29b6036864e94bf 0x8c402081e50512 0x189419c89cd05f6) (w 0x1f8432386490d0e 0x1edc3ce8c470f5a 0x2512323c7bb057e 0x19bc31b8411009e))) (q (q (w 0x19be68f85328c93 0x202a53cc1a3112d 0x1dda53fc1470682 0x1faa544c8970356) (w 0x23b44778bf109b6 0x1ef40d787768fd7 0x87c10a85349533 0xdbc5988d70955b)) (q (w 0x1de40d1878c9567 0x6a40cd87ae956b 0x2e7441d4ab7956a 0x2b1624d88ee9573) (w 0x2b1e41989490f9d 0xa24566802b0341 0x8e4485402b8152 0x40407d86428343))))) (q (q (q (q (w 0x312a321cc9318ea 0x242e492893d0442 0x23ba568cbfd050d 0x1d0a0d3c41f034e) (w 0x1cc6b74ad58226 0x2294610886c80e7 0x21b6292851f10fa 0x1f5a2dec5bd1975)) (q (w 0x2b763ea87cd0e36 0x2be648a88ef18d9 0xea43068d3711a1 0x2bf669f80230526) (w 0x2bf4095c12b0fb1 0x21e6003887895fb 0x114a039c073197d 0x44c4d487d9193e))) (q (q (w 0x213c4508805137e 0x193434e82930f2e 0x8c3ff8cbf1906 0x28ca229c041002a) (w 0x44c3e749a9993e 0x281419f861d1352 0x1e3444989bf0622 0x8c423888b0fe6)) (q (w 0x2abc3bd49a9802a 0x10544ee4b05893a 0x1a9a591c02311de 0x1df43c2877b12ee) (w 0x1274582897d0f1e 0x2c8a4bbcc87102a 0x8c1a389770042 0x44c083802d002a)))) (q (q (q (w 0x26fc6658a3292ef 0x20143ec828f051a 0x23543cb884f1142 0x25dc65f869d140a) (w 0x5422989a90226 0x1ffc3268107005a 0x32fc34e88790082 0x844ee40158046)) (q (w 0x25de275876888a7 0x143c24e84eb0ea5 0x10540118977045e 0x1040168453086a) (w 0x4640838ad510f2 0xfe424881b8845f 0x181c2d285ee92ef 0x1ebc19d8aed064a))) (q (q (w 0x1da44b286c911aa 0x25dc4778431086a 0x10456a822f0602 0x46443c810717ba) (w 0x8be0118453082a 0x5611781190029 0x54117c10715a9 0x11265988448802b)) (q (w 0x18b22d2c29311e1 0x123c59f846f079a 0x196402b462d9372 0x23c52483cd00ba) (w 0x1760d484d080af 0x315a268c2931905 0x15c21f5c29307d6 0x2492116c53f045a)))))))) (q (q (q (q (q (q (q (w 0x15ca364cc27184a 0xe345838b6d0b56 0x23c61f2836e8ae7 0x23c24bbcb870049) (w 0x1332478c38d170e 0xa45c5495b92b6 0x223a4d4c519165e 0x44c5c549dd99ee)) (q (w 0x9946554ad5840a 0x9fc6c54b0584b2 0x216213fcb6d071a 0x14320b3c89102ce) (w 0x43439746ed8dda 0xa14101809d1647 0x1f74118828b0506 0x79417d4b2f98be))) (q (q (w 0x19f4420828b0506 0x24e454c4b33997e 0x1f7409e87771926 0x6ac44b493998be) (w 0x2cbc5994a9991aa 0x8c401189391532 0xcc6197833118be 0x5f40bc806f193d)) (q (w 0x13dc08786f29273 0x26fc6654a99822a 0x28c04e86f2965f 0x1bae375857a9667) (w 0x11a41d2841702d9 0x272c47782dd049e 0x33046288c8311d6 0x6a401188511012)))) (q (q (q (w 0x5b63cc84ab062a 0x2cd64fb8d5b0ab1 0x1aa46a7841911dd 0xa3c19e8a0f0c46) (w 0x6a45e08cc1051a 0x2643754b3f860e 0x32e430587db13de 0x15642bf88b70472)) (q (w 0xc1c26888bb086a 0x2f02375c023104e 0x2cfc43286eb0516 0x214440484d709b2) (w 0x8c0d48827114a 0x2d3e5e087989687 0x6a45a7828b0dd5 0x2cfa375c799110e))) (q (q (w 0x23b431484a5082e 0x214440486eb10ca 0x6a40118827114a 0x1bae3cc88871686) (w 0x22fc2ae831d1ad1 0x1a743a5873b148a 0x8c28c8cbf14a6 0x2c0459a4b3f8352)) (q (w 0x9042064b0193ee 0x1bcc1708a4912ea 0x77418d82c714ee 0x540dc820d1602) (w 0x1eec52288bf13ee 0x135426d873b0d26 0x2cfc476874b190e 0x6a401188a7086a))))) (q (q (q (q (w 0x1aaa106c3f9110e 0x135c26c842708ba 0x23b44778311061a 0x83445d84d1140a) (w 0x209c45288511012 0x83644381a90046 0x1a4c4be833f1431 0x13445028c87061a)) (q (w 0x229442888090526 0x12940d48023104e 0x22ea206c4ab0952 0x12ac45f840d0372) (w 0xfe4106849117a2 0x6e6375883f0f32 0x172c26a849101ad 0x10541ef862911de))) (q (q (w 0x2cac145833b150a 0xc6c18f835715c6 0x1a4c0d488a70602 0x287206bc023190e) (w 0x22fc06b8b2b1052 0x6e4432859302da 0x8363cc86eb107e 0x21dc2ad826d17e9)) (q (w 0x15fc4d787010aca 0x22c42da84510cae 0xf7c26a84d70832 0x172c47688ef14a6) (w 0x17bc2488519116e 0x229442885691882 0x358c3a5873d114e 0x164c0118915129e)))) (q (q (q (w 0x209c147828b117e 0x16742a188b688a3 0xcec228820d059a 0x35c30589ef1012) (w 0x358c2c9816d117e 0x8c0d48915129e 0x1bac41f81b910ca 0xa341458799110e)) (q (w 0x2bda06bc827051e 0x353c47688ef09ae 0xd4c1868a0f0c46 0x2024146828f01ae) (w 0x321c34988a510a2 0x209c48a894f1ac6 0x219444387990352 0x1aaa06bc0230372))) (q (q (w 0x23b447784d70832 0x24544a78d631a9e 0xa3419f88d482db 0xd5a106c023104e) (w 0x2024311830d01ae 0x22940b68c870d26 0x221c011820d10a2 0x1e640d481b910ca)) (q (w 0xa3c1888c8281af 0x184c5e8840c88a3 0x219422880d71176 0x6a401188270372) (w 0xf8c05940d78f32 0x18a447781271a9e 0x23b2059c9150c6a 0x10a46a786a91ada)))))) (q (q (q (q (q (w 0x188c0e780b3084a 0x2024275830d041a 0x6a401188a510a2 0x49e41387750522) (w 0x6a418a84ab12a1 0x35c09387988373 0x6a42758774824f 0x1e6406b81270622)) (q (w 0x35e44a8023104e 0x49e0118d791971 0x52c557420d910e 0x1f6c6bb80d687c7) (w 0x5043dd440d841a 0x22dc65f840d0c56 0x221c01182910eea 0x35e401188d5104e))) (q (q (w 0x3ec60386f28283 0x50420689a2884b 0x1b40808424881b 0x35c4d18927035a) (w 0xa440a0820d0fb6 0x32fc4bd840d0eea 0x35e45b88270046 0x2d1a0a0c4ab0fbd)) (q (w 0x8364528809068e 0xa52206c3dd1219 0x1bcc5e8802916c6 0x56443b8d7b110e) (w 0x13dc0d78c931532 0x2cc44a442581ae 0x22944288c0d0842 0x2ce3ba8d7901ae)))) (q (q (q (w 0x56c02f80f71ab9 0x2e8c2e580b3001a 0x16442cb8b2b01b6 0xc1c188883f0c46) (w 0x35c45288090f32 0x1dd414f83570b26 0x2ce6bc8c870d26 0x35ec07bc15b11e5)) (q (w 0x1e62210c0d7035a 0xc2418a883f020e 0x187410e846488bb 0x330439d824f067a) (w 0x2294404874b0566 0xbba127c72d0046 0x5ec3ed44658646 0x156e06b806d0152))) (q (q (w 0x2cc457685cf0c0d 0x30d441f44318862 0x15a618080d70e22 0x1f6c30281ad00d5) (w 0x1e64076817905de 0x20fc59488bf062a 0x1192035c301056e 0x22fc3cc85cd01da)) (q (w 0x1aa2e7c309060e 0x173c15585a70b12 0x35c15482a51656 0x1c3c2ee406b856e) (w 0x21dc2e085cd117e 0x151c076810b05de 0x17342b38d048c0b 0x18143cc8315117e))))) (q (q (q (q (w 0x173c41f8301114e 0x1e6421087da8c0b 0x22fc43283151552 0x18142d68b290862) (w 0x320c2e7883f00d6 0xaa43ba8b2b1346 0x229c14582ab054a 0xcec48a864d01ae)) (q (w 0x1ae15b874b0e76 0x179405a816d1129 0xc5418888bf0c46 0x5e43ed84210f32) (w 0x193445288511012 0x1d6c43b4431922a 0x163405a88b1179a 0x22fc2ae83250bca))) (q (q (w 0x170444384310bbe 0x2bb420a88b70c0e 0x16bc55e85b10a8e 0x1cec48a86bd114e) (w 0x353c3cc44318e96 0x143c14d80ef0c46 0x11c44a877502e2 0x90c20a8435157e)) (q (w 0x156c37d8285081e 0x221c2b283bf10ca 0x229442888090bfe 0x162c2bf80d7114e) (w 0x253c32683bb116e 0x15fc45b857b122a 0x1ac19f89a30862 0x2984405833b05a2)))) (q (q (q (w 0x22fa14dc60b13de 0x24dc3cc800b062a 0x15943ed88650842 0x320c2b4888702f2) (w 0x31642bd83bb0536 0x162c2c48ad9116e 0xcfc4d184310afe 0x245432680d7114e)) (q (w 0xadc30589ef0676 0x202c530806b05a2 0x83c29781e280d7 0x162c56c857918b2) (w 0x78e45b80d70afe 0xa6e0eb82251759 0x1ffa035c02300d5 0x8c40543bf8c9a))) (q (q (w 0x15a626284008863 0xdea2c6c37b0b65 0x331a2e7c31d0aba 0x1546c546058346) (w 0x1545eb46358826 0x21da1ccc3990c36 0x10845998bd1021e 0xa1403688c90fb6)) (q (w 0x1bae0118d7901ae 0x14bc379c8ff13c9 0xf045cb8acb06e2 0x2e3408b820e8e1f) (w 0xa1c1d6838d0bea 0x219408a80a90c6a 0x263c35186eb0e1e 0x12ac2548877117e))))))) (q (q (q (w 0x1f6c210879917a2 0x136c3dd88b7024e 0x35c452885109b2 0x118c248860b0d76) (w 0x35e401188ef0c52 0x19c2093c8870b26 0x54403543ad8656 0x1bac21082310fb6)) (q (w 0x1e6444384db0f76 0x18a447788bf0956 0x49c45d80231af2 0x54c0aa86208e1f) (w 0x1bac355823100d6 0x2e5c3dd839f0036 0x221c26c84db1452 0x35e445288511012))) (q (q (w 0x1aec38780b508c6 0x18a447784910c16 0x49c45d80231af2 0x42c41f406b916e) (w 0x21dc035828b0566 0x23bc25587990936 0x49e45f8d790046 0x8ac2d188171655)) (q (w 0x35c3ae85f50a8e 0x49c64183010516 0x23bc248806b0516 0x8c643871d1af2) (w 0xd7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,9187564041576308662476),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,136903090692231),(11,29233222134318968871025431756408151786084712521738),(15,62871485144761566481203340),(17,129),(18,571997215260460432665081200814),(21,8486434619096563007647),(22,1753174),(25,94906432701313936800473115),(27,1035928528602734689),(31,6368939089060312347606961734664232),(32,1425454),(34,66497856775239131735425170),(43,936862535705043083),(46,6752224488537108783132),(53,7651205200),(57,576486592974413841),(62,64640729236572871077548868048787881999),(83,932341341274325127),(86,7600851288121161269392),(89,22747184072582923079946785503728592392545100005420),(90,136905372663886),(93,6493965560761608634401),(95,62871780364736984255660168),(100,886472062269703258505560317959),(101,7160007532965636818155542445031453),(102,1121523314298642585),(104,576491541783322641),(105,8117414157133615882380),(107,1425522),(109,101167352152230),(113,1121528809910419486),(114,86866720808990),(115,25942769225122153660669548427196984680334556897306),(116,12618090917005437362255),(117,1121530462130856103),(122,9187564033879257505968),(123,788217906391654539),(124,4026990624),(136,118209782325386),(146,6715331001493094449206),(149,131951999451169),(152,3758489632),(157,108205575952294483059064879),(159,34759827299621232085032989),(160,4464621025925676662809),(162,1666395640714444850),(167,12765628834200420605963),(174,127008761372807),(175,7822338331537795268742),(178,132506722214096),(179,7600635071903371583514),(182,8275540061166663158907882950623257),(187,4722884455657577725994),(188,157232310509594),(189,1288047087694594062),(190,157232310509582),(191,157232243359758),(192,75264118800224598531629260),(197,9187564034978701623374),(199,86871620321313),(201,113260301500449),(202,413),(203,4722803382616336883729),(206,8855139800492855271457),(208,11142315362309238030383),(211,4722803380417313579025),(220,38690090776627118776459281),(221,80273610948643),(224,203417369329699),(226,91819019944070),(227,94018043199622),(228,828762946549137542),(229,124804368777350),(230,911232676960712175905661231149),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,7343108810916243950927780128899114),(243,14362787926),(250,2028374673607142817089751238328326),(251,10847144907794660253702),(252,747804643539490373091471999016),(253,8412539555311223431340),(254,1121523315976298665),(256,8892371075658583056529),(259,1040455773166362759),(261,8523413684433464967302),(262,7626502960197297546709815563550769),(263,1035927981128999046),(264,1035927981531652230),(267,1540284404713799705),(269,1080982120350957680),(276,74962256289190918019350625),(278,9150666051479267647654),(279,12282028065),(281,1950159806002487341),(285,123616354638624696366809105),(286,262473513392659557448776220682),(288,11678351531),(289,11544125578),(290,11678343306),(292,1116979579207491614),(294,1639370192847233067),(295,14315218399429445214240),(296,100059182276637),(299,114363102273707),(302,1441237649108434976),(305,544755278406032920444406988938),(306,1121528813870096557),(316,4722830383870988599310),(319,69823804979453882640195722),(330,12618608887587433807959),(331,62265509313670241556054030),(333,128104917229737),(336,2271877479334687806636249575604240),(344,4169432579003828789280),(345,66524144861216),(348,16616688722531993402845825810275844102),(350,109412029908202684592807978),(352,14832705692),(354,127008761110697),(355,828762948898177171),(356,12081062034),(357,12215279762),(359,34155844189827212159238173),(363,136351656902713),(364,1819518574713471015),(365,416),(367,136904701575337),(373,136904768463029),(377,59822521210098784730594229708680224808),(378,122406174417886809864421391),(389,9150620989088540393569),(398,1121528813870252205),(402,1121531013564604623),(403,932357286340444295),(404,9150409306712719835270),(408,1116958681171476507),(410,118209781153816),(423,1121531013564309649),(426,175925887369248),(432,14794739153262386675778),(445,8560329705974331482318),(446,74962293182703809685225672),(447,12027664488512367419398),(448,12027736546106405347334),(449,14352026303791855362054),(450,747768377314694175176274599974),(451,1121523315976560841),(452,1085481323139809415),(453,9187564026180326891665),(456,14564319433),(457,113260301500443),(458,103916131229862),(460,69521130766659260983132294),(464,891425031574052344718489354278),(465,75264524664624667032158396),(468,576522881690370096),(470,11437526294793629818918),(471,1121528813870252208),(474,53199119357152700186869899),(476,614088687900872197106937569428),(478,2028466291749516073564784185065478),(479,287),(481,1040457423172321486),(484,262466865186225991416331493382),(485,31243321878943707634555287773012210295862385197087),(488,13826089103),(490,4722803382066446860314),(495,1085492868750647441),(497,576510782230224915),(498,113813212414094),(499,114363102232747),(501,38690090848694060877996064),(505,175925887434784),(510,1080947483117223969),(512,1504246261309063238),(513,1504246261309063182),(514,1504246261309030414),(515,1504245711217672206),(518,269902968788146322503121567778),(525,4243021383720855978010),(528,87421711753330),(530,12618608861753340207218),(536,4026875930),(541,75264635318065312367788238),(542,8855378519866314465441),(548,74962293182703809685217478),(551,1121526065158389941),(552,576486593578401817),(553,13960339591),(558,74225155981369),(562,75264635128894884081246356),(563,64986478135268016132923446),(569,8892375604000712237256),(570,75264524642103368145567896),(571,235851083300934),(573,12323460986805389221902),(576,1540279456911474758),(577,188022394642514),(578,188022394642502),(579,188022327492678),(592,136353804386393),(599,2434136767347830231678982132613144),(605,75264635367604908268863694),(606,10551947481161817915423),(607,136354006221005),(609,1117012018358452376),(614,1558296054712647754),(615,1558296054712647706),(616,576522878468874272),(617,1558295504352788506),(622,123314123386407213708361757),(623,1693423836756484184),(628,15089945614031377539106),(629,576491541783379985),(630,100949106403997718168330257),(631,12987052816778052313120),(632,1085497268072161425),(633,576524531696025650),(634,13577312604388260962351),(635,87421711687819),(636,12322888959833724805134),(637,1288077324331507726),(638,199018785882147),(641,1288072927291629594),(644,12987084341976316444752),(645,12987084341976316444704),(646,12987084341976316379168),(647,12987084341976047943712),(650,194620672491619),(651,576519582752784426),(652,227),(653,74961997931187249117126794),(664,1121523315976626377),(669,8855085735304879267855),(672,38689869442725882091987023),(673,13355929156955451023407),(679,79170877399087),(680,13208413748962376736809),(683,13282160193960348811304),(684,1085497266461343889),(685,10552469933907461275674),(687,936862535235256395),(688,1085494517749383337),(690,4722852930459380867114),(692,100948737442092447257190470),(694,1080992019110232232),(695,119311374590104),(696,9150666051479267508390),(697,72846304045475188767637681),(706,32947139713123221101887532),(707,1639371844329504812),(710,72846340961487382107504816),(712,101167352111273),(715,9187559539074045223080),(718,33853944681719847509622818),(722,34155991763778153507840032),(724,8486475167988299972808),(731,132506990485703),(734,8486078798438089809970),(739,123324084731801904668377138),(740,1855545172642095136),(743,75264524642109967228846253),(744,136355885252788),(746,9150666051479267893455),(749,9187523502580377649304),(763,131948911779867),(766,136904768463032),(769,8486322025807343861928),(770,576514084724932637),(772,1878064273109434418),(773,3473536),(774,544997684231667760),(776,100949106403997718168084494),(777,508960090113040416),(778,15436816583),(780,14351864145614343323654),(781,8486466158039661658246),(782,14315123789751604543522),(783,14942159955973048975366),(785,15089887040847405711394),(786,3449143),(787,12987016787981637378080),(788,576514084792041504),(789,3547451),(790,5050926654774266365506549070626955),(792,3318031),(793,3350799),(794,113812742430862),(795,1040449725382910154),(797,3514649),(798,3186971),(799,921139219294373828201833463858),(800,3514653),(801,8892118861434395500689),(802,3383583),(803,711654506722754588),(804,8523368657784785199302),(806,3514655),(807,2147737614),(808,14499591230488700059682),(809,75264340183677529101050044),(810,14794739135668052885538),(811,14499591248083033849922),(812,114363102224523),(813,9150404803109803728950),(814,3186983),(815,123324084731801904668377107),(817,61479228978961233119319965065135325250),(818,3383599),(819,8486321981818891796527),(820,10603937825),(821,101167352152103),(822,316946806048744545341571121166),(823,59485062437019639940397353020015870024),(824,1396182408629731366),(825,3383607),(826,277330306866150144393750085666),(827,2744448),(828,117112015798416),(830,3547447),(831,2434136757675242939008448914014232),(833,3350841),(834,936862535235395729),(835,3416379),(837,127008023109798),(839,15975673097583686287386),(840,80273610948709),(842,12765628834200420999199),(843,12766074740591645081626),(844,1639371844329496620),(846,3547457),(847,3187043),(848,2028471242300489109506482273075206),(849,3187015),(850,104878779481598909382844447),(851,123314123386405015691821122),(852,14942313105852063088706),(853,15052993570294320398402),(854,3285353),(856,1121523315305160857),(857,576524531696156754),(858,2892111),(859,38689574294820702671994959),(860,124528251687765581851000857),(861,3481935),(862,3514703),(864,15369224225),(865,3383639),(866,4026925088),(867,3449175),(868,75264524642111064458494120),(869,3514711),(871,1414189110893363247),(873,131957033476281),(874,1292583126337929242),(875,576517383058546767),(876,596756922740532746384017973387),(877,3514715),(878,70372435574822),(880,247616118703174372530829410332),(882,3318109),(883,711649014735487006),(886,316946806048821130726706905120),(887,1035908187906162790),(889,9187559539076260094150),(891,1117025214175510701),(892,576511335945879578),(893,8744783628215493673102),(894,576523977913352218),(895,117659959230603),(897,1080944184179867760),(900,3416427),(901,4243147501553859362871),(902,69823878608786598065922194),(905,247611886577231386005752512543),(906,10201284641),(909,111829881547431942942285874),(911,1035898290019500070),(912,8892375597952793968813),(913,2810167),(915,3416435),(916,594258975411822452470303686686),(917,13651626560120932646962),(919,1116972981198831736),(923,80273610948714),(925,3449209),(926,3449191),(927,15906513073),(928,64685206127272410331078795),(929,10604445729),(930,1630362445917470767),(931,3416411),(932,810742502202146832),(933,3440768),(934,576509136654090271),(935,126451555524704),(936,5608458770086332391440),(938,86871888756769),(941,100949254004974105169363023),(942,136903694680245),(946,69521130482893446225453072),(951,12618608844706278989903),(959,684627416971264024),(973,7896134288640320413774),(976,1441222253261094941),(977,10470162465),(981,1116992773615460380),(992,74962293182703809349656776),(993,12618090910408166268998),(1007,4464621025927824343072),(1008,157240632016927),(1010,819735405792378934),(1012,927821796849270862),(1013,62265435742893121473282080),(1014,963869287847886934),(1016,80273610948698),(1018,80273610948704),(1020,136904567341239),(1021,130873009199294453656182826),(1023,428),(1025,1035945575932190859),(1027,10201727009),(1031,8892371093253386789040),(1034,1080981568514555993),(1036,828762947891486858),(1037,977399328853983289),(1038,8006855316272932315295),(1039,5906292806),(1040,7600878300367975481376),(1041,136903359135890),(1042,14161338506),(1047,131955220938833),(1065,2332724718724998253256490438705158),(1066,1035914783498846238),(1076,856711332602670283501880361034),(1077,22952984643),(1078,24832032869),(1081,886434589258986293865833160751),(1084,113811735830663),(1087,98967590600794),(1101,1035926881885814886),(1120,79171280052271),(1121,1639370194860736556),(1122,819706265579470877),(1123,75264192600716640590872729),(1124,576510782230224910),(1125,1540284404713701401),(1126,125359158403281),(1127,1121528812863611038),(1128,1117019159009239136),(1129,1117019161626460249),(1130,70372771102752),(1131,12282224726),(1132,157236269940767),(1133,1288082825849528351),(1134,1288165843473989729),(1135,4722618710839204765710),(1136,1026940026482163865),(1137,1585320401054597151),(1138,3288653839),(1139,3088695),(1140,7637740263871517638790),(1141,576527280542253112),(1142,576514084792107040),(1143,576514084523606048),(1144,69823399137573463825432678),(1145,788217906391629963),(1146,932341340871843987),(1147,3481959),(1148,4722884455657577693222),(1149,544999334170386520),(1150,1103508916796055759),(1151,1121528264047395029),(1152,188029843726418),(1153,8412692695292820635790),(1154,927827291588493359),(1155,1026937277300465809),(1156,3547423),(1157,75264524664630714949877934),(1159,9150670557827942711496),(1160,1441214006924009504),(1161,1080949679992873053),(1162,3506304),(1163,2482463),(1164,1049465170840576134),(1165,12987016787981636935697),(1166,932341891634348191),(1167,1035927976296177703),(1168,1288079523354763278),(1169,6442836011),(1170,1121528813870399654),(1171,1360145914559586318),(1172,11142617133720371707918),(1173,10604380193),(1174,124523824041332732282142752),(1175,932354531118497878),(1176,114363102494918),(1177,11806492698165737947153),(1178,8117288054694178029595),(1180,117578587792389118355562513),(1181,106390195037559124419862560),(1182,1121528814205984944),(1183,1044962122311065775),(1184,1121523864993988761),(1185,91279803055165100075122735),(1186,8523368657784717525126),(1187,932341340871843994),(1188,26296202859679909463449626),(1189,1771099123350495289358),(1190,55011991514685236757053486),(1191,3514721),(1193,614089594226320047600206848140),(1194,1121528812326477993),(1195,130304208887976),(1196,32342123342444149682331662),(1197,1589821252104241226),(1198,1441214007192444960),(1199,16617114724944771795730637837180223498),(1200,1085463729074856075),(1201,38689205292383034577305632),(1202,941366128016760879),(1203,3481903),(1204,1035927975893524519),(1205,5866722219609308266574),(1206,932353985255563403),(1207,1630427866859126826),(1208,9187527987483609186358),(1209,2547999),(1211,571996610391708742179544744038),(1212,4722830383871055749134),(1213,3547439),(1214,15200626076826045120544),(1215,8486466158589753491595),(1216,1117010367546597430),(1217,2892119),(1218,1121530462063755417),(1219,132502963167313),(1220,136351656443961),(1221,932333094467510411),(1222,932341891634380959),(1223,14315123807345938333762),(1224,1040445877024710791),(1225,3579082729847909646368),(1226,1666395090623021111),(1227,1035949424760234190),(1228,69521130766646066038259846),(1229,1040432130981970062),(1230,123616539322239865447612450),(1231,86870009315360),(1232,126454307012669),(1233,10469916733),(1234,13208413754460270542886),(1235,614054529363309102598229131288),(1236,127007955992742),(1237,711631969956159518),(1238,1116992773749678110),(1240,86871821664399),(1241,923333041904107668),(1242,8117414156033902870561),(1243,16443138194),(1244,16711983288),(1245,1117024661197946937),(1246,3481969),(1247,1441222253059768345),(1248,131955691233424),(1249,1932061834408574990),(1250,11806492698715896414225),(1251,3449203),(1252,833263249520951440),(1253,576527279736946744),(1254,11585037213480861949983),(1255,113812742193233),(1256,614090802635468669987398058016),(1257,13355924648408021327919),(1258,14564311239),(1259,1080950781651591198),(1260,1360145914492403726),(1261,136346555850807),(1262,1035911484024758359),(1263,96218408665226),(1264,136349642858551),(1265,75264524642109967430238414),(1266,118761685942470),(1267,584376614251204040031361687691),(1268,8892393606303452627088),(1269,96723215973956401953636384),(1270,136355885293748),(1271,3481963),(1272,103915594293390),(1273,576949579437753854169768378502),(1274,1414193508939915290),(1275,1121528812259319953),(1276,927828391099752463),(1277,8892272009660383592600),(1278,1035947225669755014),(1279,6789226074625692450975),(1280,5030631862445306618670890688569376),(1281,576519580202450991),(1282,62126433886240),(1283,11437765008663691845682),(1284,132506722107441),(1285,1121528814205796553),(1286,927828394320977935),(1287,14905419600110645796898),(1288,8855220860889174868000),(1289,131951059410991),(1290,1040449725315760270),(1291,770203507882049675),(1293,118208171425882),(1294,8486331036855224877224),(1295,47755521709640407924850702),(1296,136351858401432),(1297,136903694032953),(1298,9187577558973267247304),(1299,616566683083077915697698963595),(1300,12322906976431257542670),(1301,1914056233065988110),(1302,16175112368),(1303,12987016787981636993041),(1304,108203325485551235583762502),(1305,1288077324331507738),(1306,34156139369260888915304480),(1307,72846488431799447536992288),(1308,4722848418613416312911),(1309,2028466290842674116885172300431366),(1310,1026919682631098536),(1311,916185041101089603360561643547),(1312,113260167282749),(1313,316941969902793790644325449754),(1314,931027632500442595834974175257),(1315,157232310509597),(1317,436896997980028953),(1318,136903694655641),(1319,13577312604388730871887),(1320,113254932537387),(1322,118209782038558),(1323,1035925232752582790),(1324,819754099772031030),(1325,576519580202426394),(1326,83568923975735),(1327,100059182260251),(1329,170432020275238),(1330,65289927304997658451706002),(1331,53332488683545),(1332,114363102478471),(1333,114363101437967),(1334,9596829727),(1335,8486475169637500305608),(1336,38689205305894383349137437),(1337,8486466158589753508040),(1338,111230326070596805665177648),(1339,8486331036855090659496),(1340,136347495178269),(1341,1040428282691068039),(1342,247614002861602096447494873094),(1343,70374851428381),(1344,13208413754460270772294),(1345,1121523315976634537),(1346,132505111232685),(1347,1121523315976364201),(1348,136349106503713),(1349,1121530463808970968),(1350,1085463729074946190),(1351,1080992019110232231),(1352,1558296054712582175),(1353,932356736584630410),(1354,500915750973232424705161973518060919259202),(1355,932356186829086859),(1357,108208048306936699987705926),(1358,8855486620551492485288),(1359,73752592536779443454320793),(1360,4787193422950786419168146399404172),(1361,100949475365906288218857546),(1362,1040450275608510671),(1363,1121528814205984976),(1364,10551893412126692425745),(1365,11806425144171730042905),(1366,1612345298024603689),(1367,70370891915290),(1368,103367400792108542938767439),(1369,75264524628591471295561904),(1370,85772107784216),(1371,10470228001),(1372,1035927977571672118),(1373,932332544577454225),(1374,132506990485680),(1376,1666466560019808338),(1377,100059182391339),(1378,4722911471756710117408),(1379,450657930411919904025178538010),(1380,136903627759817),(1382,8486322025257252274310),(1383,2068998919981883390543564107759622),(1384,614091105974070521880817033358),(1385,544757697290793403921059741836),(1386,69823804974949733793915039),(1387,1085494518957547718),(1388,130303940485286),(1389,8560262128886417915934),(1390,111834124528259073936080926),(1391,1085463728604979342),(1392,7627077366491404415415201427030088),(1394,1044962122311000233),(1395,1540294300586934359),(1396,21270102386405180730532719012201644064),(1397,936862535235526815),(1398,125359158263965),(1399,70126220951324129169359015),(1400,12987016787981905813536),(1401,932341891634348177),(1402,1504253408134668358),(1404,963840694907699232),(1405,1630361895557636173),(1406,74962256289177170499461153),(1407,297137347494716231541116469282),(1409,127008761258150),(1410,616566985941785177053134708909),(1411,1044962122311327951),(1412,14430118089),(1413,127008090284233),(1414,1666466566462398514),(1415,16617195862012337906097615703833329682),(1416,12618469225971206258775),(1417,8560329705972183711912),(1418,136901546647641),(1419,136905572950073),(1420,8855256889684113629238),(1421,12618090908207934595091),(1422,1040432681274704047),(1423,1121521666105204940),(1424,55011991501157942717718582),(1425,9150409306712182931576),(1426,1121521666105114777),(1427,932357286340444298),(1428,136904768413877),(1429,98967590600818),(1430,911193692718559914615343013959),(1431,3568293472953451918435111562800651405808050182),(1432,1085492868750647503),(1433,788217355763310706),(1435,1121523315305275561),(1436,7674777879852000264246),(1437,968361341260742680),(1438,96218677100583),(1440,6040182827),(1442,112443752355270242096283730),(1444,7674638245172531699743),(1445,9187564043226314367183),(1446,1630361895557480459),(1448,1085481871218172070),(1450,1666395641519816759),(1451,972895730300936330),(1452,1117025214175502509),(1453,788210208669253766),(1454,4169211884478937694233),(1455,1116992772810154000),(1456,7933036814229268979851),(1457,932353986262196362),(1458,96218408771726),(1459,792356585258722914493660520480),(1462,1040455773166624934),(1463,69823804979453883109982342),(1465,2089335797133173826439968242941962),(1466,13651113095329869389879),(1467,15369437304),(1468,8855432564711244300430),(1469,12322934001327489499150),(1470,927820696665718815),(1472,576487143736950822),(1474,1396179110161997862),(1475,125908511481958),(1476,810742502202261534),(1477,8523413693231168536710),(1478,12416573609),(1480,9150287705671201398812),(1481,1116976276981891161),(1483,12322906976431257542726),(1484,100952906816085069752877070),(1485,788217355763310608),(1487,6457072074813548388382),(1488,11812593799),(1489,9187577558973266985127),(1492,932325396946477086),(1493,13577348635934797389871),(1494,96768768704678),(1495,13577348635934797389872),(1496,1121514518809747640),(1497,8892141388778314014750),(1499,12064621012759039246370),(1500,4722848418062922276878),(1501,1896078671618916402),(1502,1099008064873668765),(1504,53330005327897),(1505,5829828728713110102049),(1506,5829855740962542395422),(1507,6509953053),(1508,1121515066753458342),(1510,8597218685024632193230),(1511,117657945587801),(1513,96768768655499),(1514,74962256293718159898493070),(1516,131957301805227),(1517,1044952773643403353),(1519,8855364996965891448886),(1520,87421443194934),(1521,1121528814205788361),(1523,96768433111086),(1524,10604068897),(1525,13208386729564038815782),(1526,128106460790951),(1529,15906463915),(1532,1040449175492542598),(1534,614091105974070521880817033383),(1535,69521130766659259036942470),(1538,1121528813870317752),(1540,936862535235526801),(1541,1085481323139948679),(1544,932341339932188702),(1545,828762947891314822),(1546,127558852468911),(1548,9150404814659709632569),(1549,1540348728023187544),(1550,188030850433112),(1551,13355924648408021327914),(1553,544988887400448032),(1555,1026919682631073959),(1556,13872496542763753201720),(1557,1085463728873414798),(1558,79171347496993),(1561,9664544801),(1562,1040432681274720431),(1563,8486430102296889712670),(1564,170432020283447),(1568,1121528812863414441),(1569,927840490828922958),(1570,8486430115490425069607),(1571,10469236763),(1572,1288115257482665998),(1573,75264524642109965081100456),(1574,1035891143395270746),(1576,684613671464960032),(1577,702641815480746077),(1578,98967590600800),(1579,544988887132012576),(1580,792729753228730503),(1582,8117382631936224346265),(1585,13651108582381641228307),(1586,1085495067438088337),(1591,16711983320),(1592,5866771760855215292512),(1593,11142869348493644128270),(1594,1085463728873529489),(1596,10604478497),(1599,62871780292669494613074056),(1601,70372502667296),(1602,576523978249003034),(1603,3383424),(1606,8855364983771751915550),(1607,10201415713),(1608,411078048925814595148352666896638757109794),(1609,788217906391629969),(1610,896302744545095595916033155121),(1611,1914089222441812010),(1612,932341891634380939),(1613,8523413693231168536719),(1614,657601420891267097),(1615,14351864145615215878150),(1616,1121530463808970936),(1618,792729753094307879),(1619,66496823744058005491163275),(1620,18777373921608059924081185396179214370),(1621,8597218666330316988586),(1623,126454307012635),(1624,112443752355270242096021554),(1625,13872496536165609562167),(1626,13208332681419566997542),(1628,70374851346463),(1629,3408000),(1630,70372502724658),(1631,3539072),(1632,70372771168288),(1633,70372771119130),(1634,1445718706331508762),(1636,1117005969499996217),(1638,5866771760855215292522),(1640,503637843795665278203456558679590902759458),(1641,113260167282721),(1642,238048025960486),(1643,13651108582384393183287),(1644,27203930336646697224339496),(1645,594245071879327059109264850984),(1646,14942272563556993163270),(1647,1080977166776877137),(1648,1121528813870252237),(1649,1026919682966642856),(1650,108203104088588605979025455),(1651,136347495292971),(1652,131948911910955),(1653,13355960682703672369199),(1654,1080947480969617441),(1655,86871619936289),(1656,136903694672053),(1660,927820694115704847),(1661,103916198355110),(1663,1288108661419540511),(1664,927820695726727249),(1665,10552618535647231336462),(1668,1288142746280001567),(1669,85768417263649),(1671,711654509541826590),(1672,1932107468168167511),(1674,1040455771018895529),(1676,74962256293718160435437736),(1677,9150512881256066572303),(1678,118208171425816),(1680,1116978479696125980),(1681,11806492730052850417711),(1682,1117024663345430617),(1683,1116958684795871261),(1684,96723215973969597569564704),(1685,10604478491),(1686,10552249231684848181280),(1687,100949475365906288218857486),(1690,1360149213027319846),(1691,1035914782559707169),(1692,6457076578413041164321),(1693,8855473083357954695207),(1694,8486497688185728516296),(1695,136350046027809),(1696,100066161770529),(1697,118209782309002),(1701,12323069112615382417487),(1702,1121528813870317781),(1703,123314123386405014953541657),(1705,1121528813870227632),(1706,1040432681274703918),(1707,69823362217046124644319377),(1708,936862535235281035),(1712,12322785372643577421855),(1713,106390194929469433955590176),(1714,100617193644201),(1715,117658348617867),(1717,11142090152090762821673),(1719,238046415151118),(1722,411078048925822023393198867443441444667426),(1724,933921),(1727,936859786455957582),(1729,70370824765454),(1732,576519579531337754),(1733,113812742193290),(1734,1040455772025577647),(1735,4722884447410435317786),(1737,12765664862997775466522),(1738,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec264855b081d 0x35e42b2857b10ca 0x2454326860b13de 0x28bc55988ba824f) (w 0x181c3ba8d010b96 0x5c412f826700c2 0xb2406f80d51366 0x3566bc88a703ba)) (q (w 0x169c142810d1665 0x32e445d82310fb6 0x15fc443859f024e 0x173459486070a8e) (w 0x321c38e8d791656 0x37e06b88b709aa 0x2cc0e489611175 0x80c2108425021a))) (q (q (w 0x2ce06b81dd01b6 0x2cc3ed8cb9110d 0x37c06a8c350167 0x1d2c36380d70b22) (w 0x1ac20a8c870dd2 0x320c18082d50676 0xcfc4d188ed09aa 0x3566bc802311aa)) (q (w 0x25045b08bed13bd 0x10441b8874d10ee 0x193c389806d10ca 0x2f043cc84210fb6) (w 0x214440480d5107e 0x1ac20a80d7114a 0x23544d18c830602 0x120a06acd790046)))) (q (q (q (w 0x32e443b84e108be 0x108437287db0216 0xc4c41f8799039e 0x35445f82b3062a) (w 0xf6c4d18341067e 0x1b1c452880911da 0x235416a806b0e96 0x3566bc80231906)) (q (w 0x314424d810b10ed 0x37e03584ff1af2 0x36c59582050165 0x37c45f8cf10b22) (w 0xcec3a586c701ae 0x1244641830105aa 0x235419f89a301aa 0x221a059cd790046))) (q (q (w 0x219420783bb1522 0x1f6c327871300da 0x20fc5e087990842 0x214440489a30166) (w 0x105465d8747114a 0x13fc6bc802311aa 0x22ea059c06b01aa 0x1f7c2a380d58b66)) (q (w 0x1cec6bc80df0bc6 0x1ac20a80230e96 0xda06fc0b30516 0x37c1808b1d08ba) (w 0x22fc059828b01ae 0x49e2cd820c81bf 0xa6c0f283ad03c5 0x22ec2d885b316a2))))) (q (q (q (q (w 0x93c19e869f024e 0x1d2c312873b01ae 0xa2c20a860b13de 0x35e441f830906a6) (w 0x8c06f8c870d26 0x37e45f80b300d6 0x10541b883fb1afd 0x2bcc3ba41278776)) (q (w 0x22ec20e842b10ca 0x78e20a80d716a2 0x10ac4328c090ee9 0x83620a80d7083a) (w 0x219458f837710ed 0x16240fd893119e2 0x83445d85b10b16 0x814458853706e2))) (q (q (w 0x35c45381e303ca 0x1054011874b0e7a 0x7945a841e380d6 0x8c42bd81270a6e) (w 0x15fc45b88b10c06 0x35c4aa85b1075e 0x182c4f7874b0e7a 0x78c03584150046)) (q (w 0x15ec45b41278516 0xa1420782310776 0x166443287750136 0x49c45d841d0856) (w 0x8c30589ef01ae 0x35e145806b082a 0x35c2a3859b01a9 0xa2c035841501be)))) (q (q (q (w 0x81401b406b8166 0xcb465e40b38406 0x3560118aaf1982 0x3302035c06b1129) (w 0x288206bc0230bae 0x37e12181d301fa 0x1922093ca13124d 0x19dc5cb41e3871a)) (q (w 0x177c1a685a2841b 0x56c0ac81c6849f 0x141c1de840084cf 0xddc36b84870932) (w 0xb2648a86cb0d7a 0x28ec04183790809 0x141c2498501099a 0x13644c743538932))) (q (q (w 0x20c16443ad89ae 0x245435e850709f2 0xb262b485088107 0x101c1e080c90779) (w 0x14144c7869f00fa 0x23dc1648419082e 0x1ffc30586db129e 0x1f61bb8441088e)) (q (w 0x2ad4064c4f71675 0xb26403878d19de 0xef626c84170a11 0xb243c4844700d5) (w 0x1b6c1a984828593 0x31c1a9c6bd0d96 0x1e24048877f122a 0x1e3c3be80c9030e)))))) (q (q (q (q (q (w 0x2460c48c930f02 0xd4e30b83531229 0x13dc67786170121 0x120c3c4409199de) (w 0x1be436585010192 0x4f46778617122a 0x1e3455a82c90122 0x54c37c4091900e)) (q (w 0x7a164c61706a6 0x2c9c21783e500c6 0x68200fc0290312 0x7c3bf43538526) (w 0x26427b8abb02b2 0x33bc55a80910f0e 0x1e2c00fc8070f1a 0x1f7462b87ce8123))) (q (q (w 0x1006307850e87f7 0x79a203c7290f91 0x19cc31c4421888e 0x11761b8855e884b) (w 0x14fa280c4470999 0x270c48a450595de 0x156e4eb81308a13 0x142601180850a11)) (q (w 0x5ba2afc0231a45 0x8c1d4405f80be 0xafc181803e8753 0x9c436e403f8432) (w 0x9c601186fd057e 0x1f7229dc53b10c5 0x14645894569978a 0xd5e01183568b33)))) (q (q (q (w 0x143a1a8c02306a1 0x8c285450f8046 0x177e01185e08a17 0x17722f0c0230bc5) (w 0x8c2d045dd8046 0x167e011859e8b43 0x168a286c0230a19 0x8c46f45a38046)) (q (w 0x183e01189628bc7 0x32f230bc02311d9 0x8c52146218046 0x19de01188ea8c73) (w 0x32fa34fc02315c1 0x8c3a546dd8046 0x182e011860a8dcb 0x2aba375c0231471))) (q (q (w 0x8c2a0470f8046 0x32e01180ca8a83 0x23ba388c023137d 0x8c5dc47298046) (w 0x1d3601188f88e97 0x18a2359c0230d65 0x8c66146298046 0x1e060118a028eeb)) (q (w 0x5da0e6c0230399 0x8c5c041778046 0x1e660118cb88f13 0x271226fc02309bd) (w 0x8c4bc47bb8046 0xf5601183d48fb7 0x3212404c0231265 0x8c574480b8046))))) (q (q (q (q (w 0x209e0118a70902f 0x13aa414c0231395 0x8c11444eb8046 0xc2e011830a8453) (w 0x34a213cc02304f1 0x8c37c483f8046 0x21460118b7c8df3 0x358a336c0230cd9)) (q (w 0x8c6c748658046 0x34601180d090ef 0x1e8237ec0230df9 0x8c5b347a18046) (w 0x5e0118016910f 0x145a36bc0230dad 0x8c2b245178046 0x1ade01186b68acb))) (q (q (w 0x1dba44ac0231275 0x8c6c1476f8046 0x1d960118764914b 0x13ca38fc0230e3d) (w 0x8c3f544f38046 0x229e01189d08fd7 0x29fa458c0231421 0x8c6c448b78046)) (q (w 0x22fe01188c89177 0x27aa464c023133d 0x8c22848d58046 0x1ce011807288a3) (w 0x6e246fc02314b5 0x8c0b341b98046 0x134601184d082cf 0x65a376c0230dd9)))) (q (q (q (w 0x8c1f541978046 0x16f601185bc87d7 0x2cba0b6c02302d9 0x8c0d348eb8046) (w 0x23b60118af8834f 0x18121f1c02307c5 0x8c56246058046 0x836011820c91df)) (q (w 0x20a127c023049d 0x8c03e40838046 0x8e01183bc80fb 0x1f3c3ec82cf0f99) (w 0x31e43f087bf0f3a 0x34d21dec7ff0c9a 0x23e644288830472 0x1b41ff890310c1))) (q (q (w 0x9dc2cf83a90aea 0x259c4de82931a6a 0x1fd2481c3710c16 0x1894372490d821a) (w 0x1ef46938896922b 0x24de18380f89267 0x1f9249dc4910be5 0xa8c0074951822e)) (q (w 0x1a3c37842a7854e 0x1a3e4c9850b0516 0x26324aac9151709 0x2a450a88e900aa) (w 0x25b4584843c92c3 0x2bac1f289610db2 0x2740068007071a 0x258e16b81308db3))))))) (q (q (q (q (q (q (w 0xafc48ac91505f5 0xa124bac53f03ca 0xa2c3ae82870e1a 0x107430983a90922) (w 0x2743c886d90f0e 0x41408782070efe 0x1e342a3855d0f2e 0xc1c16b89750122)) (q (w 0x81e08b81050602 0x81c36cc2bf0c41 0x1d762b2882c840f 0x1cfc5b04975942a) (w 0x83c2b28287105a 0x1c2bf81d912ea 0x231443b49759076 0x1e940a3897503ce))) (q (q (w 0x8144d448c59062 0x182c2898c9692eb 0x263642f886112f3 0x27bc2b28c4d0af1) (w 0x6443cc49938c16 0x267e44187d70f2a 0x268e43d849b1111 0x2634118857f1325)) (q (w 0x29ba4c9c57f0462 0x3a444145a98b52 0x26a63ff86cb005a 0x26be3eb89b50f31) (w 0x20ec3ca83071871 0x17fc4d78117020a 0x19f44d488830c02 0x90c02880470dba)))) (q (q (q (w 0x15fc4c68993115a 0x20ea4c6c25b0462 0x264e28c8117040e 0x34624d4c2310df9) (w 0x122c4ab85a71792 0x24fc6c682c5050e 0x9040268519040a 0x26a441d49af84b6)) (q (w 0x264c3eb8151135e 0x264e12d8241131a 0x25d441d81511351 0x96c120898d1326) (w 0x4b409a82ee9353 0x26a43eb88f30dfe 0x25d45c582cb0e1a 0x263428c852b1326))) (q (q (w 0x1804028800d000e 0x4b612d82410bf2 0x220a09ac1510df9 0x4b612d8243025a) (w 0xbbe56c85a70a7d 0x20c433e83091709 0x15962b286dd1112 0x2552079c0f302e1)) (q (w 0x15962b2882d1992 0x79409682310afe 0x90428c82ef040a 0xdea2d3c98d04b6) (w 0x15741d78a8b163e 0x1624177827b0b4e 0x9044c685190a56 0x20ca13dc5f904b6))))) (q (q (q (q (w 0x169e4168971146a 0x19f4531875d1061 0x15fc0f282050dba 0x904096898d0462) (w 0x4d42d3475d84b6 0x29345324135880e 0x26d441081350922 0x17c41808130826b)) (q (w 0x4d447981890916 0x14fc5c5828b135e 0x255c3ae8ad90a8a 0x1464118857f03fa) (w 0x144003898d0a5e 0x180412d8241008e 0xda422b85f90bfe 0x4d6006827b17b2))) (q (q (w 0x2f540f282050ac9 0x8c42bf827b026a 0x134096898d0a32 0x17b209ac25b0482) (w 0x8c42bf856513aa 0x79429e85f9025a 0x14644c6893f0a7e 0x4d42a3825b0482)) (q (w 0x4b6035825b0486 0x189423286711111 0xccc3c5868901e2 0x20c41a082bf1496) (w 0x1432078c7ad10f6 0x1ef426d88270196 0x32e454880d112e 0x126c44a89830f85)))) (q (q (q (w 0xd0420d413589b6 0x4d44c48833028e 0x19c439187c2826b 0x1e943d782bf0936) (w 0x32e22380cb026a 0x2314366867d1709 0x328424883010f86 0x1e8c07880cb016a)) (q (w 0x1c3401682cb01e6 0xfe41188a15040a 0x17e42ff860100d6 0x1bec0238051001a) (w 0xdc421a84150a56 0x7945f9804d0826 0x4b432c873f17a6 0x32e12d82410486))) (q (q (w 0x1ed2078c8b70f5d 0x3c430287b70e9a 0x4a6212812881e3 0x22443ca82f90956) (w 0xbe209ac8b91076 0x20e43c988d30252 0x62416b81350e9a 0x5bc0fd80e101de)) (q (w 0x24ba070c0f302e2 0x38407888830e9a 0x32c30d847d0016 0x1cfc1b88bd303ca) (w 0x196420986fb082a 0x1c0288047009a 0x1624121824117e6 0x14ac03586010bfe)))))) (q (q (q (q (q (w 0x11e096825b0462 0x11c5ec83ef07cd 0x13ca023c25b025a 0x18ac15d86cf05ba) (w 0x5840b7404d8dba 0xc2431040cb81a6 0x222441880e1857e 0xb2079c06b01e3)) (q (w 0x1784248847f091e 0x170c21f8cd90626 0xb3415b81450b7e 0x1ac28980db05fe) (w 0x21ea094c3711106 0xc042f081310a0e 0x168c1ce81e50252 0x160c2c08a8117d6))) (q (q (w 0x220453a85130a92 0x14641458d651a32 0x23dc4de88851106 0x1cec16d87270c16) (w 0x4a603588890dca 0xbf45e980df0505 0x2f4c60940df9742 0x22042a48beb03ca)) (q (w 0x4a45d080df163a 0x182c47b88851106 0x37e079806b1112 0xe42898c6316e5) (w 0xadc2b888bb1102 0x36c17f833d03b2 0x211428c82330ff6 0x79416d872710fa)))) (q (q (q (w 0x3cc149827511f2 0x37c0208239110a 0x1ac36e897b1106 0xe742e18cd881e7) (w 0x7a461485811502 0xcfc19e85130c1a 0x8b42af888114ea 0xa4c0f280f30602)) (q (w 0x146406f804111f2 0x25ec34e88851106 0x182c47b89bd0dba 0x1ac44486e50e76) (w 0x3ce2a48bea81bf 0x79410288f90081 0x4d65d680408253 0x33e20b0c6d900d5))) (q (q (w 0x121c0c381af125e 0x50c06787cd0f5a 0x160c30e8619193e 0x1b447280390b3e) (w 0x1b2c43e87ef108a 0xdc430589bd0ffe 0xa4c49340cf827a 0x22ec36782d5019e)) (q (w 0x854315897b03da 0x33e36e867d05f6 0xa0c11883470665 0x55c37e41fb8516) (w 0xd041a480190c9e 0xc00085750666 0x197439a81f71962 0x160c30e86230c7a))))) (q (q (q (q (w 0x10418181fb0b3e 0x14fc2a28547019e 0x58417d81e5042a 0x21f43f785190a5e) (w 0x37c2e988851106 0x1b74315867d057e 0xb6c393860b137a 0x8ac14d400180d6)) (q (w 0x33942b680410007 0x17bc2f88547076e 0x182c47b80df1106 0x444081450b82) (w 0x1ac16d8727057e 0x418082f68003 0x1ac15f86dd0cfa 0x1c4427485c68003))) (q (q (w 0x1e2c38a80cf86ae 0x17042f783010642 0x174c43e87ef028a 0x55e441806b0a26) (w 0x27bc1ab8c9501f1 0x17ec02241fb8c16 0x3f4099810318f2 0xc842fa85ef0bfa)) (q (w 0x1b82115c1890e2a 0x1ca41ed845f09ba 0x1a0418b887b14ce 0x21fc12386550c46) (w 0x1acc47c80410b22 0x36c24885c103ca 0x7ec18085f50bde 0x2ca40ab82bb0456)))) (q (q (q (w 0x21142a3854d0a96 0x174c442887d0fde 0x144c000883101be 0x25ec0ca86931106) (w 0x1ac16d87270dba 0x7ee0ec859682af 0xd5c268821303e9 0x1e2c38a82470e22)) (q (w 0xc0418f832110fe 0x79400e81fb01b6 0x23dc0ab8beb0a66 0x654289860b0d26) (w 0x21f43f7806b0a5e 0x20c406f88851106 0x2ef43d641578002 0xa2c1a0804115b2))) (q (q (w 0x179c09880f909a2 0xc04442853f1606 0x2204162831b10fe 0xc8438a851902ae) (w 0x7d606f80011062 0x81433285c90081 0xc8438a81f50252 0x20c406f88850602)) (q (w 0x7d60ab88810002 0x4a4115c9670c15 0x55c44080011062 0x122c40f802c845b) (w 0x36c1b88bc90922 0x22040fa822d0a8a 0x37c000883102ae 0x1b2c3ff40018a32)))))))) (q (q (q (q (q (q (q (w 0xedc001856c82af 0x7d668887fe8007 0x1b44e7422d8922 0xa4c119cc730752) (w 0x1ac11680008483 0x109c654422d805a 0x1c4413dc4d704b7 0x6a45338bc10e52)) (q (w 0x20e414dc6dd0d3a 0x22bc44781170597 0x1ff444c884b0f26 0x8b425c84910002) (w 0x1a7455b825c859b 0x163c5de425d8dba 0x1041a9883285bb 0xc6e4488b8d063e))) (q (q (w 0xafc0b98189019d 0xb9c227883307ea 0xc6c62a859705ca 0xdbc12e8aed05ba) (w 0x1fcc445874f0f1a 0x174c035888d1126 0x1a7437289c70602 0x7a12ec6dd12f6)) (q (w 0x33ac45a401f8352 0x15fc56c804109a2 0xa2c19d84d50c0e 0x4c407c861705bb) (w 0x27bc166825d003e 0x1244000806b0c16 0xc0425884b9096a 0xb3611685e90da6)))) (q (q (q (w 0x3e430b89ef05b9 0x1ac12e860b0262 0xc0425884b50922 0xb343a185e90da6) (w 0x9ea12ec22d0972 0x3e43948617067a 0x22bc447827b8262 0x9743fe88991096)) (q (w 0x12e424880010e86 0x976166822d0602 0x31c2166c01f18a9 0x201c00f82dd822a) (w 0x43a18ab7021e 0x185c46442e58972 0x1ac2e086b3098a 0x20b41208d3a85cf))) (q (q (w 0x33940ec837101b6 0x151c2b68beb0a66 0x145c60f82e70bde 0x403582390a26) (w 0x97417284b50922 0x25ec372873d045a 0xcfc64842418dba 0x11444ae8aab0526)) (q (w 0x22643c988af0e22 0x267c11c82410ffa 0x1c2411682e50972 0x1b744bd869d05b6) (w 0x1e4c16588ae8483 0xb2e3fe88991096 0xdbc03187990ead 0xc6e3ff894f145e))))) (q (q (q (q (w 0x232418d87990fb1 0x17f42fd85cd15a6 0x90402080030bde 0x9745bb82e50002) (w 0x12d425c84b10ba6 0x1e9218dc491045a 0x232430b84db0c8e 0xc2f785cd01b6)) (q (w 0x418d82410082 0x1244116825d05ca 0x1ec43d3829a8483 0x244c3bc879f0f4a) (w 0x2e6c143431b89b6 0x2f04183828b140e 0x1d4a1a9c6e50c4a 0xd4e08783530192))) (q (q (w 0xd8438887311961 0x22d442787970a26 0xd4c51784291142 0x1ffc4a7806b057e) (w 0x1b7434e86e5138e 0x185c26b872907b6 0x2ce21a9c0010922 0x184c0c3882d022a)) (q (w 0xc6c1a9883d1642 0x1ca430b82cb082a 0x33a1a9c4910002 0x206c3c68833057e) (w 0x224c3f9888b0e9e 0x1b944e3806b06a6 0x90408b86dd0d3a 0x8b425c85d305ca)))) (q (q (q (w 0x9060fd80da819f 0x1dac3ac87610535 0x253c517875f0ea6 0x144c5aa429b8ffe) (w 0x6bc14d88b5107a 0x271c30b82cb0636 0x2d54419429b8dca 0x1b944e3829b0e9e)) (q (w 0xafc3cc88548537 0x109c2ca866e8637 0x20f417385770c26 0xc6c41d88351572) (w 0x185c1ed84d70596 0x170414d88c90e52 0x12e423e84910002 0x1cf4067822d05ca))) (q (q (w 0x90430589ef0dca 0x14da067c06b04ba 0x7bc45a85351206 0x1b9439e806b19ca) (w 0xb2e165888e8537 0xa4c1b882331889 0x20cc09d8beb0c26 0xb2c14d883b107a)) (q (w 0x17bc2a380030082 0x1b7439e897b019e 0x12e424880010dca 0xb942e98b770962) (w 0x1ac12e8241045a 0x15145b689d48007 0xe28c822d0006 0x2f82067c2bf1175)))))) (q (q (q (q (q (w 0x51c43b413b89ee 0x8ce45b8830845b 0x124430b84db1061 0x90641987a50346) (w 0x20f212ec3630985 0x1c44274429b8c26 0x4e609c80bc8597 0x120c28885d50059)) (q (w 0x188c355845f0d66 0x20e44168355067e 0x20f447d86270b36 0x1a4c41587e3106a) (w 0x1ffc36581950dd2 0x1244419861707b6 0x175c189830f074a 0x297c21842e59082))) (q (q (w 0x1382173c235067e 0xb9c32a86e30f32 0xc3c18985c31076 0x1f8c41a85e10bba) (w 0x1ce4420824102c6 0x1244471861707b6 0x1f140cc81950dd2 0x267409842e79066)) (q (w 0x35c2eb86ab067e 0x1aca06bc5c30b8a 0x1a7c22f852f1572 0x194431187010d56) (w 0x124441587e3106a 0xc6e2c981950e72 0xc6c19f8a0906a9 0x19dc187831305ca)))) (q (q (q (w 0xb9c2a383a501ae 0x238c30b841507b6 0x65434986e90332 0x20ac3f188351082) (w 0xb963e288330922 0x105430985b11079 0xb9e24888330e52 0x20ca18dc6e90a1d)) (q (w 0x20ca1a9c7830352 0x4ec6a043e78356 0xfbc12887a487df 0xf9c3af425186a6) (w 0xcc4199425184a2 0xd4e2c58a0a8663 0xa9402080770fb5 0xab42da43e78516))) (q (q (w 0xab42d843ef8872 0xdbc5de87a3086e 0x162c0ef81dd0ba2 0x101e53c87bc87eb) (w 0xedc1d881650c0d 0x27b42c58bbd068a 0x41455b43b183ba 0x10962db89e48837)) (q (w 0xec44a984e515da 0x774156825f0f46 0xec62c5818903be 0x43c0e989e70769) (w 0x77c0eb81dd020a 0x1840698044876b 0x57433c83b518f2 0x181c4f6847911fa))))) (q (q (q (q (w 0xed221bc18903ba 0x13943d18c7902ba 0x1bdc28c83f5086e 0x162c1d88a85157a) (w 0xc24203415d8312 0x16c50b82688763 0x16e2c582ad0116 0x30b424d81f500d5)) (q (w 0x3ec0e9805b1512 0x5740f389e10202 0xbc40c481611312 0x26240cc89ac8117) (w 0x22e04582f102c2 0x22c0b083450761 0xb24041807c8117 0x1e7c3d887a70f6a))) (q (q (w 0xca03ecd0b0346 0x1ac15f880b0f02 0x31d402086dd0c56 0x9641a2833b0f46) (w 0x34f2019c34518f2 0x241403e81e711c2 0x334c17884d50582 0x1f41a7860680fb)) (q (w 0x104122826900ca 0x31e40c4864300b6 0x24f455b860b0d76 0x77c3d182ad0ab2) (w 0x16e2c5808b0066 0x162c1c5856707dd 0x56c08081d280cb 0x27a203ec0d302de)))) (q (q (q (w 0x1f412f80671566 0x162c0ef86070b96 0x1f6032892b0312 0x16d42de8b0903cd) (w 0x17042b3806b127a 0x34e08281e68107 0x17b42e084f3088e 0x139c5768b250ace)) (q (w 0x6a404882bf00fa 0x24ac03581df05e2 0x16c0198065185a 0x2c2c210415b8116) (w 0x20c1f3888f09e6 0x159c05a85ed0b82 0x1f42738aed164a 0x1da443d8807057e))) (q (q (w 0xbc402d806502b6 0x162c019806b03be 0x68444740338116 0x1b74394897b1122) (w 0xa2c15280410b32 0x17941d18721082a 0xcc0eb82f10922 0x16e2c586070b96)) (q (w 0x16f203ecb090b51 0xbc403e81e7057e 0xa94625407d87f2 0x21ca041c1d7127a) (w 0x151c0f3804116ea 0x1cf44e385a9054a 0x1b9450585b10b5a 0x2d41fc808300fa))))))) (q (q (q (q (q (q (w 0x17042e5851900b6 0x162c03582f10c0e 0xd4c576405b868a 0x79a03ec05b03be) (w 0x8343ad837113ca 0x1aec43d8891111e 0x139426a860b0c52 0x17ec545408b816a)) (q (w 0xbc403e84150116 0x307203ec05b0066 0x2c7c37286170d8e 0x1354273807d0922) (w 0x16e01981df00b6 0x2bb203ec5b715ad 0x162c28c807d03be 0x56e4c486d88117))) (q (q (w 0x18843ee810513c1 0x111c279415d8f32 0x222415f815d03ce 0x22c30385c101c2) (w 0xd142c5803305e2 0x684459408b80b6 0x1a744bd88d50566 0x1bdc020828b0dba)) (q (w 0xcc178808b16b2 0x1ef202dc06b00b6 0x18e2045c7dd027e 0x252424d87cd088e) (w 0xbc415f8d2b158e 0x2b1c4a48d0e827f 0x22c15f8d2b027e 0x1c3a045c2f103ce)))) (q (q (q (w 0x1c34143413f9a56 0x142407f80411856 0x1bdc2d88cc9016e 0x26b469582ad0ab2) (w 0x162c0ef81dd036a 0xbc402d8033020a 0xa4413a40b782c2 0x1eb20b7c23902bb)) (q (w 0x73c30c8cdd0286 0xbec0de82150c3a 0x5bc01c807110d6 0x1b1c4e38b5f10da) (w 0xb540d8897b0cfa 0x1e0469586dd0dca 0x1c615f82f11176 0x105431488ef1265))) (q (q (w 0x1c402082a50b62 0x26244ed80b703ce 0x162c12382f102c2 0x1c6035805b0066) (w 0x2de3d4834101f1 0x50e178828b12c5 0xdc420288e512c5 0x182c35d81e50a8a)) (q (w 0xbc416b8519170a 0x5be20a86dd0cfa 0x16c40b789fb016d 0xcc2c581430dee) (w 0x1c416b806b00b6 0xd04662407185e2 0x220c3db81470f42 0xbc416b81608287))))) (q (q (q (q (w 0x1eb4472874a82c3 0x2dc33e8341170a 0x2de36e80f90262 0x1eac4448605112d) (w 0xcc17880b70612 0x250a05bc06b00b6 0x1b7409e8d2b12f6 0xa2c1528041019e)) (q (w 0x404204820a82df 0x4f46958187128e 0x22c09f89ac836b 0x146c034826904fe) (w 0x3262034c51905e2 0x31244d6408b847e 0x7943268625170a 0xa0c036868d0d12))) (q (q (w 0xcec12c89f113ea 0x104045851b00d2 0x156421681b5019e 0x16c42d78415016e) (w 0x162c178816f0dee 0x1ac28c805b0066 0x50a034c16100e2 0x16c019806913b6)) (q (w 0xd04405403380d6 0x16c44187b7028e 0x307c3d6406980d6 0x32bc19985130682) (w 0x182c37e862b13de 0x2d2038c2bf0dba 0x2c1411880710ca6 0x16c0ef81d70c06)))) (q (q (q (w 0x1ac28c80330106 0x16bc2d8806905e2 0x1cf467240718b16 0x10406786e5195e) (w 0x16c2d7854700e2 0x1ac28c80330106 0x1c603482f10b16 0x8e465781ef0f11)) (q (w 0xa2c1528041019e 0xcc041805b00e2 0xbc42c5806b0a32 0xbcc658403380d2) (w 0x195431187310e0e 0x16c202dc303060a 0xb2034c589085a 0x123c33388290936))) (q (q (w 0x34fc18083190082 0xa2c1558547076e 0x2af42d68a0b0772 0x2bb41ef807d0b6e) (w 0x17fc0f081d908ae 0x1d0c07684e50a32 0x1c6495818918f2 0x10439c8cb30ccd)) (q (w 0x2ba045cc2b032a 0xb404584490556 0xedc69f830113ca 0x282c1dc828b0a8e) (w 0x1f42db8abd0b5a 0x2bb41ef824304a2 0x1c4004800d01fa 0x31e43a184e501da)))))) (q (q (q (q (q (w 0x6242ff892b0a32 0x260f081dd03b2 0x3615680610189 0x44157856b0b65) (w 0xf7c0188009001a 0x24ac360874315da 0x4663c84e50312 0x34157800918a9)) (q (w 0x360c48c790062 0x30c02c80210fe9 0xc40c4800d1692 0x24ac1ef81990e86) (w 0x1394273801106de 0x84057400d98f2 0x30c02c8ba9173e 0x245d94061818a))) (q (q (w 0x1d0c1ef803100c2 0xdbc00881891256 0x31e427284e7001a 0x9c445240098d82) (w 0x2b9c48d8766801b 0x46365894f1836 0x2162030c1a91835 0x4f40a98abb161e)) (q (w 0x1b6c24384cf099a 0x1ffc44587f30d96 0x125c43d8447100e 0xb4048849d093e) (w 0x182038c74309aa 0x186048807102ae 0x1b62038c13d02d1 0x45c128407d860e)))) (q (q (q (w 0x1843a1809100fa 0x10543944061956e 0x1f6419849104a2 0x120c55884430dc1) (w 0x278c41588351072 0x107420c883d0a32 0x9040b1849107f2 0x2c7c0f383db1066)) (q (w 0x1734650408b906e 0x2b941ab8a590602 0x157428c828b0a0a 0x1a4c03e83af063a) (w 0x24c2057c251032a 0x1f405780011622 0x20b441b8b1f03ce 0x1ca437286c70116))) (q (q (w 0x94424888330c2e 0x2de41b8180815f 0x4fe22184690d65 0x22c41680af016d) (w 0x944394861700fa 0x1b9436388330922 0x87410f813080fb 0x14bc128841d0aae)) (q (w 0x26c2d88b188117 0x23c41f4802504fa 0x2b9c0f3863716da 0x10542978837105a) (w 0x7e2012c36906c6 0x204441483131586 0x2a9c14582ab1082 0x20f43af85890b62))))) (q (q (q (q (w 0x9420e841f0116 0xeb4354865d0e0a 0x1464415883509ae 0x105437286c70a5e) (w 0x20cc30b872907b6 0x1b744bd82510922 0x23840fa81e6804b 0x124403e883705ae)) (q (w 0xe9406b408b9062 0x20d404588290cee 0x1364394882b0fc6 0x20cc30b807d1082) (w 0x1f641882510922 0x79c045c1f51061 0xb9205bc491015f 0x1f412e82410276))) (q (q (w 0x20b401287c081af 0x10ac20f8429107a 0x124439480d70ebe 0xd8c419883704a2) (w 0x131433140d780fa 0x145c21484d7138e 0x2ae439486170dca 0x20ec128882b106a)) (q (w 0x143c35a8b988287 0x25dc416841f00ee 0x146456181430a5e 0xf4c1b4881104a2) (w 0xabc17341438ba6 0x16241d1834314b2 0x94420e883d0716 0x90427383631066)))) (q (q (q (w 0x29620a9c41500fa 0x16241d189f70686 0x58627383630716 0x2b0c0128ab90a2d) (w 0x204403e83bb1076 0x20ec5618978804b 0x18dc1fb88390afe 0x58441e8427004a)) (q (w 0x18c20a8153105a 0x35c24881430ebe 0x90427380b71062 0x1ca4419807d1022) (w 0x9641982510922 0x20c43e282510f31 0x35e3cc8830816f 0x41412e41438f8a))) (q (q (w 0x45405b4153897e 0x105440e882c82c3 0x6bc3af8729034e 0x1e0c41982510922) (w 0x1f401281530972 0x25420a9c241016e 0x5840a980f7021e 0x54e01280b70482)) (q (w 0x13040d680f717c1 0xda41b1824102a6 0x9601280b700fa 0x2740518d390fe9) (w 0x20b414d883280fb 0x136c116409d84a2 0x2de3bc878d0f16 0x1fd20a9c9c70dc9))))))))) (q (q (q (q (q (q (q (q (w 0x33420b0c0130356 0x149c1e1416f867e 0x74e3cd8858836b 0x13aa0ecc7510ed1) (w 0xba436441dd862a 0xaa41528c051516 0x8b616f85da83f3 0xfca120c4d11125)) (q (w 0x1a741a842458612 0x107c28742598dba 0x1f4c0d6894684bb 0x21e401b425f8f22) (w 0x20dc081879084d3 0x1b1415f81a90d82 0x9fe020888d0f02 0xa6e44f8a2d0516))) (q (q (w 0xaac3b681ab0d89 0x223414d8a2d0516 0x40407d815e8537 0x1b04030874909ee) (w 0x59420a86290356 0xd0430387b309aa 0x14b41b3829b0676 0x14ac294836d06d6)) (q (w 0x22340ef81e103b6 0x126c3ef406180d6 0x464114415f8612 0x14a4293893f02cb) (w 0xb3214dc061111a 0x7840ed86c1020a 0xdc451842a983be 0x31bc4f28b871156)))) (q (q (q (w 0x185c578849110ba 0x1cf4446836d0552 0xab603088a30dca 0xeec0548abb16f1) (w 0x1bac26687d310ba 0x21dc223813d02a2 0x1ba426a82ad0fda 0x1ecc16d8747032a)) (q (w 0x76c42487f7059e 0x18445181df03c2 0x8a2156c88d0a3a 0x149c49f87f910f2) (w 0xb06030888d0a52 0x236c10b813d04bd 0x242416088371016 0x1ecc37286c70dba))) (q (q (w 0x228c42487f7059e 0x181c19d888d0a3a 0x14b4295889f055a 0x4035844708fa) (w 0x1adc44d425f80c2 0x97c42e81b5083a 0x77c0ed81e108fa 0x18400088a3111a)) (q (w 0xa6c60c41b5913e 0xaa41f983011372 0x181c19d81b510de 0x14b40ca8693055a) (w 0x77c0f081db0a56 0x18444f800100d6 0x337422686f8836b 0x18740e783c70c32))))) (q (q (q (q (w 0x226c28981e90a2e 0x249c29f84d50032 0xcfc4bd81e50c0e 0x1b743c4833b067a) (w 0x104149823904fe 0x1ac000889f036a 0x14a428e852d0a4e 0x76c42487f70a56)) (q (w 0x18445181df03c2 0x6d6190894080c3 0x1d5c30582911455 0x1fd20edc06d1752) (w 0x24ac04781df9786 0x344180882283c3 0x1f7402083350eae 0x8406e8c11006e))) (q (q (w 0x9dc0f4867e81a3 0x1b14125896705aa 0x76c091860b09d6 0x1f5401b80d1023a) (w 0x1efc3e882f100da 0x304402082910042 0x3463ab81ab01ba 0xe041258215176d)) (q (w 0x9d413b8499003a 0x259c16a8483090e 0x182c27586c50d8e 0x10fc0d582910dca) (w 0x14bc3ab87bf0fa2 0x476020806d0f96 0x7943ec85470cd9 0x14645b68b4b160e)))) (q (q (q (w 0x105419a81b90fba 0x474373804f0c6e 0x1d5c14880d10042 0xfe406e8c110082) (w 0x37422c40d180da 0x2894075868a823b 0x1f74124814081d7 0x1f3c19a87d901d6)) (q (w 0xd94237810b0e86 0x14320a0c11d0912 0x5ac3ce84db12b6 0xeec0248053082a) (w 0x3440db84130822 0x464373848d087e 0x42c3a187cf01ba 0x4743e6846d08e2))) (q (q (w 0x34421a8d5881a3 0x47408c86e7091a 0x37422b814101ba 0x1dfc0c8864e81a3) (w 0x374209806d011e 0x27920a0c10b0232 0x193c06841ab8912 0x5ac3aa41b980da)) (q (w 0x12c02181b90312 0x11b423880d10282 0xa2c2f141ab8356 0x6e60e482830602) (w 0x20940e380ab031e 0x46406e806d0356 0x104c06881410216 0x63e0a886d48283)))))) (q (q (q (q (q (w 0x1cc1dd876719fe 0x3440a0892b087e 0x1d9c0c788d88357 0x76e3a382da831f) (w 0x134c62381b710d1 0x23aa0edc1db087e 0x5f40bc831100de 0x1b7434e890906ae)) (q (w 0x1fbc43e878b067e 0x24ac19d81db108a 0x1bc49586c480df 0xa14145818f0092) (w 0x37408c8b5b00aa 0x42c49581ab0082 0x10fc06881410776 0x71c0dc80aa80df))) (q (q (w 0x1bc036804f104a 0x46406880dd1256 0x134410d406f8282 0x10445ad84350082) (w 0x29b406e81190602 0x34406e877f0322 0x2ae037810b0232 0x1d0c47f830b0481)) (q (w 0x241c21a868b0082 0x122408c84110512 0x23c17e83010216 0x15403080ab00de) (w 0x8a2055c1410156 0x271c2df874f11fe 0x1a2c17f82b70dca 0x1ac2448119087e)))) (q (q (q (w 0x223c2a4871e81a3 0x17cc18588971126 0x17520a0c1e5151e 0x464068814101d6) (w 0x10cc28c846f0912 0x2ac2088907086a 0x724030806f011e 0x47406e81190156)) (q (w 0x2ae029841280df 0x346024805302d5 0x329a075c4770ffd 0x63e3f081418366) (w 0x1bc0c8c48d0239 0x84014832680df 0x11541b4806f0242 0x18d4144412181ba))) (q (q (w 0x1ac4d589948357 0x1f5437289c7087e 0xef20dcc06f0f8a 0x1f1c3e889c10282) (w 0x7242b98c988393 0x304454b863500a6 0x2d5c013811b16de 0x1464238846d16da)) (q (w 0x3740dc864913ca 0x484246848900de 0x28431a8c988373 0x72628c8b6f0ae6) (w 0x84405086351599 0x1c3a0e4cb570392 0x50463c81db988e 0x2704047841300a6))))) (q (q (q (q (w 0x9c08d89310392 0x3740dc806f16ae 0x2794236847106d2 0x23e0908489091a) (w 0x33fa0a0c0a10355 0x10c209418f831e 0x5fa021c16b01a2 0x9440218c4704e2)) (q (w 0x2aa021c18f0312 0x1ffc32680430096 0x1c08d81410082 0x11b423880dd0372) (w 0x23c244848d13ca 0x2eea021c06f0242 0x1bbc28986e5057e 0x84209404b8e6e))) (q (q (w 0x8402587e48043 0x37421f8043079e 0x122424689e506d2 0x1464090808f16da) (w 0x114a010c06b00de 0x1342021c0611662 0x1162025c7d9135a 0x1be01080dd022e)) (q (w 0x2d2047c6c30635 0x10e1fc804308d6 0x1882055c47d0239 0x1d3c28b80f90656) (w 0x20cc448878d060e 0x344103820a81a3 0x454246806b0a32 0x8441980ab03ce)))) (q (q (q (w 0x23a055c3bb00de 0x12842298483082a 0x37421f81e7023e 0x5c45c8408f80de) (w 0x143419d8b9309b6 0x1a4c37483f30a1e 0xf3c0298049032a 0x2cc4216847108da)) (q (w 0x4a024c061082a 0x1a14020804f09d6 0x3740248aeb0822 0x84047848d022a) (w 0xfe424480b48027 0x2a4a009c0ab0026 0x47c37f80a50052 0x1bc01080dd0026))) (q (q (w 0x374021811e8027 0xc1c3bf404380de 0x12342f8862d0fca 0xb5c02181150912) (w 0x8406e80130602 0x7bc5ae401380de 0x23a43f286ef0082 0x37438189451a3a)) (q (w 0x1224010811500de 0xb5c06e88228087 0x23e17c80498602 0x7bc69d8aab0f25) (w 0x124268408f811e 0x1b94312808f107a 0x102024c1950d26 0x1bc024808f959a))))))) (q (q (q (q (q (q (w 0x84021809f022a 0x258421e88f28093 0x14645838b6f0766 0x1bc06e804903c6) (w 0x840218489022a 0x10c02983cd00aa 0x1bfc1e740138026 0x1152021c06f0026)) (q (w 0x374009804306d2 0x4c08284588027 0x79a009c0dd0042 0x10fc1b8848d090e) (w 0x1260d680f68087 0x18a2029c23904f1 0x25ac20a826318a6 0x2640c2809f0306))) (q (q (w 0x11c423684130816 0x116422b811506d2 0x3741fc80130322 0x134c3f840138042) (w 0x4f40c284130776 0x2ae01080dd087e 0x61c03689d90e6d 0x1b6c4bd80430156)) (q (w 0x6243ff86dd0d96 0x1bc009825103de 0x8406e88e90082 0x82c1b880ea8087) (w 0x1bbc5b781e7087e 0x72c01088e90086 0x362a021c06f01ba 0x8402180a50052)))) (q (q (q (w 0x1bfc246896c8087 0x10c009818900de 0x41408e40138042 0xdba009c0210026) (w 0x184470402180c2 0x3e030800e8087 0x2332037c061163d 0x18459240a580c2)) (q (w 0x3460308aec8157 0x28f206ec06117f9 0x1841be411b80c2 0x47e03087c0823b) (w 0x602090c06107bd 0x184671414180c2 0x606030890682e3 0x2a0c1c061184d))) (q (q (w 0x184239400b80c2 0x63e03086c8830b 0xa9a0c8c06115a1 0x1840fc41b980c2) (w 0x5a6076816880c3 0xd6c02082390a2d 0x4c55241c986be 0xd741af899483c7)) (q (w 0x20aa0a9c06b02a6 0x12020fcc153022e 0x210c1ae835902ae 0x182416d415783f2) (w 0x127408187848417 0x210c0a9882b02ae 0x82a0abc84703f2 0x7e6035835d06be))))) (q (q (q (q (w 0x1f1c0cc832d0d89 0x7e60ab81f9108e 0xa2c13782871025 0x1b429c81e503f2) (w 0x1b94327870f0e7a 0x1f1c0cc835f06b2 0x7e6425884702ae 0x72613581c91099)) (q (w 0x145c1188a6d1335 0x1f1c0cc835f06b6 0x211c0a9882b02ae 0x21340e4881303f2) (w 0x7d42e08b1682a7 0x46a0abc4f30c42 0x171433a411b8632 0x120a0e4c5e10bbe))) (q (q (w 0xa3c2ce41f98d42 0x188a105c2530526 0x3e4228828d05a2 0xc1c5e0816d0c42) (w 0x1e82108c1530352 0x6943dd421b8336 0x1ca426d8cde834b 0x26ec07c42418c2e)) (q (w 0x92e0ca869312ba 0x54c0b684510c45 0x33b43cb88051142 0x97e19f833d1126) (w 0xe40a5801b159d 0x193c38780eb0932 0x52e0a9844703ea 0x1ff2131c31f0b21)))) (q (q (q (w 0x70e0de81c3196a 0x1002137c9dd10e1 0x23bc3ee42718936 0x9fe24e850e84f3) (w 0x13fc1d6839f0419 0x54c4af428582a6 0xa6e16380da851f 0x5e617b897302f1)) (q (w 0xa9e0f184b90ba9 0x187a154c5cb0041 0xbdc17d82d903e6 0x15fc30341f382a6) (w 0x8ae1158926855b 0xb1e02082c1916a 0x1e5c4498815034d 0xb2628988b4834f))) (q (q (w 0xb364318a291169 0x692168c1af1925 0xc1c10d41a5860e 0x104145891c8437) (w 0x1dcc1fe81a506ae 0xbe43dc81e51576 0x19f43cb83070436 0x20f40ca86930dba)) (q (w 0x36607d80d9021a 0x1c5c21882550b0d 0x33a435481550a86 0x11041b9828f116a) (w 0x205410b88cb0046 0x1e5c45088051126 0x1b2c0ca86e910c6 0x21d430589ef0ffe)))))) (q (q (q (q (q (w 0x31c649804102a6 0x43c442815901b2 0x69c3b9402381f6 0x218c07d810f0046) (w 0x8ec0b6402381b2 0x224c5e088090e22 0x8c0c481af0ee6 0x228440281950d26)) (q (w 0x218c44280fb0f2e 0x20f2011c15301b2 0x902011c023021a 0x6740878893102a) (w 0x36401187b91126 0xafc0bc402381f6 0x54c30f40d98bee 0x5e60a98a9482b3))) (q (q (w 0xd820cec1530dc1 0x54c35441a582a6 0x85e0a9898e834f 0x195a10dc1530d55) (w 0x54c30c423b82a6 0x160a980048483 0x2dca147c1530795 0x54c17a42d982a6)) (q (w 0xb9e0a98c9e85cb 0x1372174c1530b09 0x54c66e42f382a6 0xc660a9881685eb) (w 0x353a167c153059d 0x54c15c431b82a6 0x5e0a980168573 0x12ba18fc1530e25)))) (q (q (q (w 0x54c353432782a6 0x96e0a9825a866b 0x5b2073c15301cd 0x54c49c416d82a6) (w 0x54e0a9827a869f 0x1ee213dccd50db9 0x5d463c419f833e 0xd6662c8bac86a7)) (q (w 0x9d21adc2c31175 0x25ec0bd8355065e 0x1ffc36e864d0d3a 0x1d5c148892886bb) (w 0x359415a435f8082 0x75e0eb820e856b 0x9d2107c3ff0909 0x182a1b0c29100ee))) (q (q (w 0x1a821b1cbeb11ee 0x2b7a1b3c39d07b6 0x2d421b5c2050136 0x2b7a1b6c2050556) (w 0xf145a640938126 0x23dc4e3805a86df 0x1b940988513067e 0x22d415986c50c16)) (q (w 0x8f21b9c8051142 0x1bf445f833f0076 0xc0c18282bf0eea 0x23a401380a68077) (w 0x23d4474402791ea 0x1f62053c98b0202 0xd24199423d8332 0x1b74312862b1872))))) (q (q (q (q (w 0x277a1bec2bf0dca 0x1d320ebc24303ae 0x151c56d438b83ca 0xea449683010922) (w 0xe8e0ca81310c26 0x189c16a83a715fd 0x1a4c374835506ae 0x100c1eb8628874f)) (q (w 0xeb63ff86bd082e 0x35321d8c2af0ac1 0x9541d343b38962 0xba21dac5a30b42) (w 0x143427a84a50952 0x35bc37887250c4e 0xa82174c41d010a 0x19c419e833f0426))) (q (q (w 0xb721dbc2450566 0x8ac44842dd821e 0xee64ef80408457 0x42608481150e85) (w 0x5c21decd37111d 0x5c61438289044e 0x106a113c181081d 0x7c50d43c385ba)) (q (w 0x106c27b83c3020a 0x7c0828806803f 0xf0e63a8040803f 0xf2e40583490db1) (w 0xd0e1a28343001d 0x64c33484150419 0x7c5f4801f06e2 0x96414580ba879b)))) (q (q (q (w 0x5ac184833b1362 0x3fc0998251008a 0x31e40c481370216 0xfc405284b91a7e) (w 0x29600f87430086 0x123c23689350795 0x2ee077806b0312 0x2ec1e680a513c9)) (q (w 0x31e408481df00b2 0x29408582511256 0x3fc00f8743079a 0x2a7a052c01f0e86) (w 0x30a42e080d10026 0x8a44d681950e72 0x66463c87431a7e 0x42447f83bd047a))) (q (q (w 0x78c47f401383c6 0x12b41cf89a48177 0x13a414086d103ca 0x10c441482d30462) (w 0xa2c1a5834d0eea 0x1042d1824f0136 0x2ec69f8afd11a2 0x1b9438e87390e7a)) (q (w 0x1f3c4498151032a 0xef400987f31116 0x604021845b03c6 0x48c21784350866) (w 0x11f43a1892b0cd2 0x4e0528415003e 0x102052c0d118f1 0x2fcc61540bb8136)))))))) (q (q (q (q (q (q (w 0xa22091c09b121e 0x24ac04d828704ae 0x26940f28013003e 0x10441b881230256) (w 0x1b9439e809b081e 0xef469f80131256 0x3fc0f04123803e 0x42c12841338212)) (q (w 0x3045f4828b0342 0x4cc07f81df00b2 0x1b744bd81230082 0x4c49581090312) (w 0x48e00f83bd18f2 0x31fc099c0ff03bd 0x62463c81230062 0x7c009892b0212))) (q (q (w 0x1d0a091c01f0e86 0xd942124137803e 0xf4459e423d921e 0x18c09583f701e6) (w 0x12dc021811d01a2 0x23409940438966 0x4ac07981e50512 0x15fc0208043047a)) (q (w 0xaf42bb82310472 0x4245f485130782 0x34fc334892b18f2 0x1b9439e82db0e12) (w 0x86a021c193077a 0x7c021411d8c46 0x1ac09b81230026 0x2f401783428087)))) (q (q (q (w 0x5ac0b989b10247 0x31e456480d08267 0xc0436c8250826f 0x279448c85f50216) (w 0x4240358137132e 0x250209bc7430972 0x1b641808823179a 0x3fc25c810b04a2)) (q (w 0xd0c022416b8e86 0x77c63f802f025e 0x31e4084816b01fe 0x62409b87431256) (w 0x1ac00f80130086 0x31e458580d08087 0x10209bc01f0086 0x624099416b8556))) (q (q (w 0x3fc0ef80590026 0x7c4958c790212 0x10744ac4133826e 0xabc5f482c70456) (w 0x6e403683430082 0x4bc06280bd0516 0x64c33480130312 0x77c02c804303c6)) (q (w 0x3b4495810901fe 0x10e00f8c790266 0x3c01082611541 0x2f4060802f0062) (w 0x3bc02189b51362 0x16409b813301da 0x62463c892b03be 0x3fc009801f0212))))) (q (q (q (q (w 0x5cc4d881388063 0x24ac63c8189136a 0x16425b801301a2 0x31e408480ff03be) (w 0x10e00f80311256 0xfdc2bf854317d1 0x16416d8709014a 0x64c020892b18f2)) (q (w 0x4c0f0804f011a 0x12cc25b80210cd2 0x24ac08480ff03be 0x10c091801f0062) (w 0x31e449581df00b2 0x7c084818901fe 0x4e00f87430026 0x34740f7830704f5))) (q (q (w 0x23a45b780410dde 0x7e08a81cb0fca 0x1a4468e82110fe1 0x43c3f4810f0376) (w 0x13dc00f87e50082 0x7e08b8115021e 0x19f417c828b1949 0x32436e83071782)) (q (w 0x71c00f8105012e 0x43c16e84f70fca 0x1e5a00fc117022a 0x124440d87870c26) (w 0xc0400985f51282 0x10e4fc82968063 0x1edc08080fb1999 0x2fa46478c330346)))) (q (q (q (w 0x85c3518380809f 0x1ca44c38828814b 0x6400d874c817b 0x31610c8d6a8183) (w 0x5a064c30101f1 0x150441c40178072 0x35d207fc82d1062 0xcfc1aa4109867e)) (q (w 0x4be1458bac8247 0x183c36184150d71 0x193c365820e8267 0x7e209bc7290ffe) (w 0xe7400d803907b6 0x1c3c32786170d96 0x23b443d87ff103e 0x4e60fa87ef10fa))) (q (q (w 0x1ca442d87e706cd 0xe400d81370c2e 0x1b2c241870f0c9e 0x1a4c00b40398ffe) (w 0x193c52e863b0c9a 0x20c43ff81950e1e 0x121200bc7ef10fa 0x1b5c36588590072)) (q (w 0x4dc44740398ffe 0x207a01cc03910be 0x215a01cc039186e 0x1b9436381f50ede) (w 0x68e5468040826f 0x5660fb81590cc1 0x5ea0ddc15110f5 0x19341ea8d930792)))))) (q (q (w 0xfa0e3c7ff0db6 0xb1468c403f868e 0x17844738b8483bf 0xf5c14741e18a8e) (w 0x7de5518af1083a 0x7e642f8613115d 0x83e016849b11b9 0x14cc1208521042d)) (w 0xf1427c85130102 0x10740fb8af51636 0x70c57883771546 0x3ef)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,1769933346462318598),(4,132505983500321),(5,1121528812796502220),(6,517944196871741466),(7,98967590600843),(8,1062217236551385927838107099161),(9,1761313),(10,136903090692231),(11,55011733008036382275526681),(15,118208171581585),(16,14228750536),(17,131952066846832),(18,119309226369078),(19,932341340871843978),(21,8486434619096563007647),(22,1753174),(24,616566683673553892033274781720),(25,16174653495),(27,1035928528602734689),(28,8486430102296956952608),(29,19109802622441665772706000367025119258),(31,777461105199692868154357588014),(32,1425454),(33,62265509313670242562736154),(34,66497856775239131735425170),(35,1941675),(36,788217356501590155),(37,74962256073004386170961950),(38,517972786523054127),(39,7114334241),(41,481941788668846094),(43,936862535705043083),(45,4126125166018348756271647798104106132606124066),(46,6752224488537108783132),(47,66497856833787026402918539),(48,9187564043225642967215),(50,1121528809977520273),(52,132505044361392),(53,114),(55,136903762043084),(56,6936696433976766726171),(57,25840670990353),(62,788217355763310625),(65,75264524664630714949877933),(69,819718360006320182),(71,8486322022506594091054),(72,10200817688),(73,1085463728604979335),(78,1080977172481114166),(82,252569994259112268749202841606),(83,7637740264422146023577),(85,136903761952921),(86,7600851288121161269392),(87,963870383533654070),(89,824254950284402785),(90,136905372663886),(91,702645112471740440),(93,113809185431598),(94,72844274430684240670031904),(95,62871780364736984255660168),(96,517972787932028935),(98,1360118426701742121),(100,12415631392),(101,66497856775239131735359626),(102,1121523314298642585),(103,517972784711065626),(104,14832697501),(105,100066229690454),(106,30790016827423),(107,100059182268447),(108,72539792432448651961565215),(109,101167352152230),(110,74962293209700666021634215),(111,16644964442),(112,8121114679),(113,1121528809910419486),(114,86866720808990),(115,3166841946426044148029137236295895989476368410),(116,12618090917005437362255),(117,5839142982),(120,136351656599642),(121,108203325485551235583762470),(122,9187564033879257505968),(123,788217906391654539),(124,4026990624),(127,69520835506117905887191094),(132,411078048925831927820281320187855823519778),(136,118209782325386),(141,6826119560573819879577),(142,247613398103517349159771635746),(143,9150670554527864299720),(144,132505379938449),(145,175925082038304),(146,6715331001493094449206),(147,11142914363603156328462),(148,11142914411437013393498),(149,131951999451169),(150,15906488491),(151,96218811514929),(152,3758489632),(153,6957463217725043616763841419149337),(154,96768567328814),(155,1035941171711115351),(156,7895724425889186054175),(157,716158662683533366),(159,517967839459205205),(160,9187514495932623872204),(161,100066161770528),(162,1666395640714444850),(165,2332729673507765141262236760932383),(167,12765628834200420605963),(169,279804675603064534104583454752),(171,75259875432023019672231986),(172,252553672137058329290067755014),(173,1116992770864316471),(174,1360112928807854094),(175,4464621025927757226016),(176,657604719695413281),(178,9150666050928773619809),(179,927794305971216410),(180,56826191963904516446953612),(181,132503030603822),(182,123314123386406114666217497),(183,503637843795665278203456599213087463374882),(184,833264898855452814),(187,517972787932512298),(188,61146942257474661218891842470466420808),(189,1288047087694594062),(190,157232310509582),(191,157232243359758),(192,116562259992721),(193,98967590600871),(194,1085495068377948360),(197,9187564034978701623374),(199,9187564043223227007144),(200,74962293209700666021634190),(201,113260301500449),(202,413),(203,436899746691670033),(206,30226576990133590396829724),(207,1080949679992348689),(208,11142315362309238030383),(209,1085462629361762350),(210,1805998431794724936),(211,1824012830304206920),(213,932353986262253710),(218,1121523864993980569),(220,810745251450986635),(221,6442704923),(224,203417369329699),(225,1612415116274950179),(226,91819019944070),(227,1282437144757820672137991676139454007936696326),(228,511804786755282129721090455014657052999714),(229,124804368777350),(230,111234457600773039487164461),(231,14905419600110310195234),(232,92918531571846),(233,963883580156223566),(234,99515601338502),(235,69519950030907960386994310),(236,684626314170916880),(237,10469244959),(238,544961395582771217),(239,9150666051479267631279),(240,70424393622580326555901990),(241,127008090284239),(243,14362787926),(249,6287836686233079832536956499279882),(250,63228026224727),(251,17979777379814286993750223145476576928367898370335355424735263),(252,72544035606949261717733408),(253,1121528264047124661),(254,1121523315976298665),(256,8892371075658583056529),(259,69823804979436289379950647),(261,4021732510230953451554),(262,481935193277063238),(263,10552654620527799574617),(267,1747451636638908488),(269,1837523629186318408),(275,954876934013198478),(276,9150666050926625734753),(277,52779779743758),(278,9187523510828996673688),(279,12282028065),(281,100059182350365),(285,1769969634775760968),(288,1751918947952836614),(289,11544125578),(290,1441218405239021600),(292,1116979579207491614),(293,9150666024530091565088),(294,1639370192847233067),(296,12214255649),(300,4026990640),(301,279804675603033005058632851490),(302,12986944725439192760337),(303,72541157491529349532721199),(305,136901480013993),(306,1121528813870096557),(307,770202957992124550),(308,8486434619646318420065),(311,1035945572240769113),(312,12987052816778589241376),(316,74959230424131299029811230),(319,12986944724889504055321),(322,960673812940915499691307376719),(330,12618608887587433807959),(333,101167352037523),(336,2271877479334687806636249575604240),(339,8855477611153751400601),(340,136905641001160),(342,134155184078957),(344,4169432579003828789280),(345,66524144861216),(346,8855261411430918094992),(348,2028377147069148342651763315261446),(350,109412029908202684592807978),(352,1080925486441685006),(354,127008761110697),(356,1080927140004552803),(357,1012731670370424782762872668185),(358,100954161302780018669781006),(359,4169414573953516847133),(360,788217356501598353),(363,136351656902713),(364,255045873156951779398740230154),(365,416),(367,136904701575337),(370,14942074387581001416719),(371,1751918948825391110),(372,2292174757820333181436095495397401),(373,136904768463029),(375,8892398123648451731622),(377,15052993577442286829597),(378,1824007879146037254),(389,1117019163707097185),(396,299615948062349129859136684064),(397,15052993577442018426905),(398,1121528813870252205),(399,30226060323653745543217183),(402,1121531013564604623),(403,297135835857889432578000748568),(404,9150409306712719835270),(408,94909826965273894141018139),(410,15052993577442018517068),(417,103915124400267),(423,14352854937533304528913),(424,175925887434800),(425,10469253151),(427,175925618933792),(428,96768768704647),(429,517972784174022675),(430,216198622784774158),(431,11142617133726814158862),(432,1360130521329647633),(433,517972787999858726),(437,8892371088853662294161),(438,8892371089403418108049),(439,1630361895557521419),(441,72539792432474490484949024),(445,8560329705974331482318),(446,63225609928737),(447,12027664488512367419398),(449,14352026303791855362054),(450,747768377314694175176274599974),(451,1121523315976560841),(452,1085481323139809415),(453,752164366870962246),(456,14564319433),(457,113260301500443),(458,103916131229862),(460,69521130766659260983132294),(464,891425031574052344718489354278),(465,391223208147612961846082142238),(467,560805281397815644977811022251331831480352),(468,62129386946608),(470,436892599731879950),(471,1121528813870252208),(472,1085494517749325969),(473,1121528813870309589),(474,4594454426482128090202614201080814515964362784),(475,435612939698086789559021423934553819709456),(476,91268995694638),(478,126454441230369),(479,287),(481,1085460979356147758),(485,63225609855002),(497,50029926801427),(498,113813212414094),(501,4464621025927287398432),(509,9150296677684942733342),(510,1080947483117223969),(514,1504246261309030414),(518,269902968788146322503121567778),(541,75264635318065312367788238),(551,1121526065158389941),(552,25841274978329),(558,936862531476611143),(563,64986478135268016132923446),(570,75264524642103368145567896),(573,12323460986805389221902),(577,188022394642514),(578,188022394642502),(579,188022327492678),(592,136353804386393),(605,75264635367604908268863694),(606,10551947481161817915423),(616,62126165450784),(617,1558295504352788506),(623,206716307021912),(628,15089945614031377539106),(629,30789479956497),(630,100949106403997718168330257),(631,12987052816778052313120),(632,1085497268072161425),(633,63779392602162),(634,13577312604388260962351),(635,87421711687819),(637,1288077324331507726),(638,199018785882147),(640,12765664863547799822410),(641,1288072927291629594),(642,8560329705972183736494),(645,1585320401323098144),(650,194620672491619),(651,58830449360938),(652,227),(664,1121523315976626377),(669,8855364976076176875535),(673,13355929156955451023407),(679,79170877399087),(680,13208413748962376736809),(685,8855148803290304872478),(692,9150296712870456139806),(695,119311374590104),(696,9150666051479267508390),(710,72846340961487382107504816),(718,33853944681719847509622818),(719,1657386792527921200),(721,1657386792259289136),(722,34155991763778153507840032),(734,1035891693687857202),(743,75264524642109967228846253),(744,136355885252788),(746,9150666051479267893455),(749,9187523502580377649304),(753,252227969559552014),(763,131948911779867),(770,53332421509149),(773,424),(774,544997684231667760),(776,100949106403997718168084494),(777,508960090113040416),(778,15436816583),(779,53332488683552),(781,8486466158039661658246),(782,14315123789751604543522),(785,15089887040847405711394),(786,3449143),(787,12987016787981637378080),(788,53332488618016),(789,3547451),(792,3318031),(793,3350799),(794,113812742430862),(795,1040449725382910154),(799,921139219294373828201833463858),(800,3514653),(801,8892118861434395500689),(802,3383583),(806,3514655),(807,2147737614),(812,114363102224523),(813,9150404803109803728950),(815,123324084731801904668377107),(820,10603937825),(821,101167352152103),(823,59485062437019639940397353020015870024),(824,1396182408629731366),(825,3383607),(826,277330306866150144393750085666),(830,3547447),(833,3350841),(835,3416379),(839,433321934195562145398305062938),(842,12765628834200420999199),(843,12766074740591645081626),(844,1639371844329496620),(846,3547457),(850,104878779481598909382844447),(854,3285353),(856,1121523315305160857),(859,3948067152569081397327),(860,124528251687765581851000857),(861,3481935),(862,3514703),(866,4026925088),(869,3514711),(871,1414189110893363247),(875,56630755123279),(876,7717978167),(877,3514715),(878,432),(882,420),(883,711649014735487006),(886,34155991763780352531103776),(887,1035908187906162790),(889,9187559539076260094150),(891,1117025214175510701),(894,63225609928730),(895,117659959230603),(897,1080944184179867760),(900,3416427),(901,4243147501553859362871),(903,2147737626),(904,175925417476121),(909,111829881547431942942285874),(911,126450817302566),(915,3416435),(916,53332220182560),(917,13651626560120932646962),(919,1116972981198831736),(923,80273610948714),(926,3449191),(928,64685206127272410331078795),(929,10604445729),(930,1630362445917470767),(931,3416411),(934,517972787932479526),(935,126451555524704),(946,8486466123397394456592),(959,684627416971264024),(960,58827899027503),(964,26391433527334),(972,6107168799),(973,7896134288640320413774),(976,175925618802717),(981,1116992773615460380),(993,12618090910408166268998),(1010,819735405792378934),(1012,927821796849270862),(1013,7600761199081552543776),(1018,80273610948704),(1021,130873009199294453656182826),(1023,428),(1025,1035945575932190859),(1027,10201727009),(1029,63225945579546),(1031,8892371093253386789040),(1034,1080981568514555993),(1036,828762947891486858),(1037,977399328853983289),(1043,3579078226249758539805),(1044,66527433523256),(1047,131955220938833),(1055,11807033199947459985440),(1064,113259361599519),(1065,2332724718724998253256490438705158),(1074,12986944727088460570656),(1078,24832032869),(1083,517964540790104090),(1084,113811735830663),(1087,98967590600794),(1091,96723215973965194959642656),(1098,12987052816778924843040),(1107,74962256181087482048905248),(1112,1080959577744703520),(1115,6107250717),(1117,58827227914266),(1119,50029926801422),(1120,79171280052271),(1121,1639370194860736556),(1123,75264192600716640590872729),(1127,1121528812863611038),(1128,1117019159009239136),(1129,1117019161626460249),(1130,11807033199944372977696),(1131,12282224726),(1132,157236269940767),(1134,1288165843473989729),(1135,58827899002906),(1137,1585320401054597151),(1143,544988887064903712),(1144,69823399137573463825432678),(1145,788217906391629963),(1147,3481959),(1151,1121528264047395029),(1152,188029843726418),(1156,3547423),(1157,75264524664630714949877934),(1158,824246152245330016),(1159,9150670557827942711496),(1160,1441214006924009504),(1162,3691397158),(1163,2482463),(1167,1035927976296177703),(1168,1288079523354763278),(1169,6442836011),(1170,1121528813870399654),(1171,1360145914559586318),(1172,11142617133720371707918),(1173,10604380193),(1174,124523824041332732282142752),(1179,32989040082969),(1181,1121530463204606041),(1182,1121528814205984944),(1183,1044962122311065775),(1187,932341340871843994),(1189,1771099123350495289358),(1190,55011991514685236757053486),(1191,3514721),(1202,941366128016760879),(1203,3481903),(1204,1035927975893524519),(1207,1630427866859126826),(1212,517973337956999210),(1213,3547439),(1214,15200626076826045120544),(1215,8486466158589753491595),(1216,1117010367546597430),(1218,1121530462063755417),(1220,136351656443961),(1221,932333094467510411),(1224,1040445877024710791),(1228,69521130766646066038259846),(1229,1040432130981970062),(1232,126454307012669),(1233,136345482371159),(1235,614054529363309102598229131288),(1237,711631969956159518),(1238,1116992773749678110),(1243,16443138194),(1246,3481969),(1251,3449203),(1252,833263249520951440),(1254,11585037213480861949983),(1257,13355924648408021327919),(1260,1360145914492403726),(1263,96218408665226),(1264,136349642858551),(1265,75264524642109967430238414),(1266,118761685942470),(1271,3481963),(1273,576949579437753854169768378502),(1274,1414193508939915290),(1275,1121528812259319953),(1278,1035947225669755014),(1279,6789226074625692450975),(1280,5030631862445306618670890688569376),(1282,62126433886240),(1286,927828394320977935),(1287,14905419600110645796898),(1289,131951059410991),(1294,8486331036855224877224),(1295,47755521709640407924850702),(1297,136903694032953),(1298,9187577558973267247304),(1299,616566683083077915697698963595),(1300,12322906976431257542670),(1303,12987016787981636993041),(1305,1288077324331507738),(1307,72846488431799447536992288),(1311,916185041101089603360561643547),(1312,113260167282749),(1314,931027632500442595834974175257),(1315,157232310509597),(1319,13577312604388730871887),(1320,113254932537387),(1322,118209782038558),(1323,1035925232752582790),(1324,819754099772031030),(1326,83568923975735),(1327,100059182260251),(1329,170432020275238),(1332,114363102478471),(1333,114363101437967),(1335,8486475169637500305608),(1337,8486466158589753508040),(1339,8486331036855090659496),(1341,1040428282691068039),(1342,247614002861602096447494873094),(1344,13208413754460270772294),(1345,1121523315976634537),(1347,1121523315976364201),(1349,1121530463808970968),(1357,108208048306936699987705926),(1358,8855486620551492485288),(1364,10551893412126692425745),(1365,11806425144171730042905),(1366,1612345298024603689),(1371,10470228001),(1372,1035927977571672118),(1373,932332544577454225),(1376,1666466560019808338),(1377,100059182391339),(1380,136903627759817),(1385,544757697290793403921059741836),(1386,69823804974949733793915039),(1390,111834124528259073936080926),(1391,1085463728604979342),(1394,1044962122311000233),(1397,936862535235526815),(1400,12987016787981905813536),(1402,1504253408134668358),(1405,1630361895557636173),(1409,127008761258150),(1411,1044962122311327951),(1414,1666466566462398514),(1418,136901546647641),(1422,1040432681274704047),(1425,9150409306712182931576),(1428,136904768413877),(1430,911193692718559914615343013959),(1435,1121523315305275561),(1440,6040182827),(1442,112443752355270242096283730),(1452,1117025214175502509),(1456,7933036814229268979851),(1457,932353986262196362),(1458,96218408771726),(1462,1040455773166624934),(1466,13651113095329869389879),(1469,12322934001327489499150),(1474,1396179110161997862),(1476,810742502202261534),(1477,8523413693231168536710),(1481,1116976276981891161),(1484,100952906816085069752877070),(1489,9187577558973266985127),(1493,13577348635934797389871),(1495,13577348635934797389872),(1496,1121514518809747640),(1507,6509953053),(1510,8597218685024632193230),(1511,117657945587801),(1513,96768768655499),(1517,1044952773643403353),(1519,8855364996965891448886),(1520,87421443194934),(1521,1121528814205788361),(1523,96768433111086),(1524,10604068897),(1532,1040449175492542598),(1535,69521130766659259036942470),(1538,1121528813870317752),(1541,1085481323139948679),(1545,828762947891314822),(1546,127558852468911),(1551,13355924648408021327914),(1553,544988887400448032),(1563,8486430102296889712670),(1564,170432020283447),(1568,1121528812863414441),(1569,927840490828922958),(1571,10469236763),(1572,1288115257482665998),(1573,75264524642109965081100456),(1579,544988887132012576),(1582,8117382631936224346265),(1586,1085495067438088337),(1596,10604478497),(1606,8855364983771751915550),(1608,411078048925814595148352666896638757109794),(1613,8523413693231168536719),(1614,657601420891267097),(1616,1121530463808970936),(1621,8597218666330316988586),(1623,126454307012635),(1624,112443752355270242096021554),(1625,13872496536165609562167),(1643,13651108582384393183287),(1645,594245071879327059109264850984),(1647,1080977166776877137),(1648,1121528813870252237),(1651,136347495292971),(1652,131948911910955),(1656,136903694672053),(1661,103916198355110),(1665,10552618535647231336462),(1668,1288142746280001567),(1674,1040455771018895529),(1677,9150512881256066572303),(1680,1116978479696125980),(1682,1117024663345430617),(1686,10552249231684848181280),(1687,100949475365906288218857486),(1690,1360149213027319846),(1695,136350046027809),(1697,118209782309002),(1701,12323069112615382417487),(1702,1121528813870317781),(1705,1121528813870227632),(1706,1040432681274703918),(1707,69823362217046124644319377),(1712,12322785372643577421855),(1715,117658348617867),(1722,411078048925822023393198867443441444667426),(1733,113812742193290),(1734,1040455772025577647),(1737,12765664862997775466522),(1738,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ea108c4270e51 0x1c9c0e08a330296 0x111c3ff82db0c9a 0x260404e414b83ce) (w 0x20d418c8840847b 0x107435b424f9072 0x222445e88b31172 0x2254433425790ce)) (q (w 0x31e4387426195e2 0x1d9a13dcc4702ea 0xa0620a841f06da 0x308c2518af50339) (w 0x36341b8828118ae 0x13bc43e86bd0a32 0x1e6444487ff129e 0x3c2140c70f0376))) (q (q (w 0x9ec0b182810f32 0x9ee34a8be881e3 0xb43348281888e 0xb6c3a380f10026) (w 0x128c10d40f182ea 0x10404288be851f 0xa04016429781e2 0xb6c3a382970026)) (q (w 0x19a4684428182ea 0x193407880410502 0x1ac1fc81750ffe 0xa0c6ab811a81e3) (w 0xaac1028201163a 0xa060ba86688237 0x5d4141c3930e1d 0x10d4145880e852f)))) (q (q (q (w 0x8e44bd876704e6 0x79402086dd00e6 0x14644418b6d1b1a 0x1b44ec4073871a) (w 0x9ce2a2841103ca 0x21ec09cc20f0271 0x1cc01686dd1212 0x3c43cc885702ea)) (q (w 0x7940f0407380d6 0x78c5b68b070922 0x9c41d281c883c3 0x1fbc43d89a31966) (w 0xd5c19f88890612 0x253c3498739048a 0xb417b867b0ce6 0x164c297851903c2))) (q (q (w 0x222418480f110ae 0x1e640398831057e 0x5d40c9407380d6 0x134c53589268393) (w 0x237c36d897b0696 0x6ec5f487ff0dba 0x7241b58041086a 0x111c0ba892b01e2)) (q (w 0x664009802d0502 0xf2a078c06b00e6 0x66407882510376 0x77a039c06b00e6) (w 0x10ac49640f18a32 0x78c01641e1853e 0x102107c4910936 0x1cc06f40f181e2))))) (q (q (q (q (w 0x1b6c13d40df8f32 0x64c33484470ffe 0x37c009802d02ea 0x6c01e824084e3) (w 0xb0c075817f0dbe 0x144409f85bf09c6 0x70436e890903be 0x1ffc36d84d307ae)) (q (w 0x9ee0a88877088e 0xe7c00d84950149 0x140c07581f502fe 0x134c1eb86dd1212) (w 0x21dc22387ff0db6 0x33ec1708044814b 0x3ae14d82ff01b6 0x1c9c13d80a50081))) (q (q (w 0x6340cc852f05b6 0x5d469f8013005a 0x104a052c1991116 0xeec365809b1202) (w 0x34269867b0082 0x9444c486a51872 0x24ac0dd8447014a 0x1cc0ba8d3f0cd2)) (q (w 0x37c0098199005a 0x168a006c06b04e2 0x167a039c41d074e 0x35d2052c5210a46) (w 0xe540b440df8472 0x6e402880591ace 0x81414389df1336 0x1ca04dc09b02d3)))) (q (q (q (w 0x77c02040738e3a 0x1ec04082b88373 0xc7c3278299053a 0x1a4c091807283bf) (w 0x48e6c6804080e7 0x98644a82611179 0x9c61f08b2d15e9 0x9ee2908523149d)) (q (w 0xcca140ca470339 0x81460942af846a 0xb4e19d88de858f 0x201216ec6751051) (w 0x102170c1bd1a6a 0x59c43d41918322 0xbe63cc888282cf 0x21ec18cc119006d))) (q (q (w 0x1ffc32688d91112 0xe446c89a286ab 0xb43ff864d02ea 0x35c0068355001a) (w 0x65c1d682808073 0xedc27785c300ea 0x21f44448881028a 0x1ba434987990fde)) (q (w 0x18943ff864d032a 0x1d615f86e5138e 0x2204441808500a5 0xeda029c79900ea) (w 0x222c44b8d2d1552 0xa5c02981bb0fe6 0x19340ca8693057e 0x5d437286250ffe)))))) (q (q (q (q (q (w 0xe62c98039001a 0xb2029c7991111 0x10541c7807591de 0x47c1e7840f0826) (w 0xd7208fc0070712 0x1b404a89210a9e 0x1043ff864d023e 0x34029803710f2)) (q (w 0x1e6443d40398072 0x65c01c80d6832f 0x14c18480d48073 0x5d446e40398072) (w 0x86a029c7ff0c9a 0x128c0bc428189b2 0x10743098af109de 0x4e4016417984f6))) (q (q (w 0x1ffc32682290232 0x35c006803902ea 0xafc18482f681af 0x189402980d70273) (w 0x111410b40538dca 0xdd457d83e30482 0x21640b3836f0d2a 0x224443d87ff0db6)) (q (w 0xb6206bc88b0fe6 0x1e42c1833d0586 0x59e5d58a05139a 0x59c0d5c1ab0081) (w 0x7403681e501ae 0x2a0445f80f306e2 0x222c44b888f1126 0x1d3c43d81bb1122)))) (q (q (q (w 0x1cf40ca871d00a6 0x1c2436e862b0dca 0xe6006803905b6 0x22b444c87fd01bd) (w 0x189409c883880a7 0x2bec53e40d78dca 0x23bc611845b094e 0xfe420a81810e52)) (q (w 0x4e6173861c81bf 0x145a0b3c2690081 0x32c419585790d32 0xcfc31187190e6a) (w 0x85e37289c7067a 0x8d611a82530af1 0x85c10e821306c5 0x84e28980f90262))) (q (q (w 0x1cd4658832d0e1d 0x271c19e833f0c46 0xd3c150421d8dca 0x95420642538c3a) (w 0xc4c1a38baf0b46 0x86a12ac549061e 0xc341294269873e 0xe403542198432)) (q (w 0x281412a84d08073 0xa7414c82b884a7 0x10203dc31f00f6 0x3040bf425590f2) (w 0xb0c27186df0482 0x1d3c38d814f027e 0x271c6c983d71122 0x1b9443b864d0db6))))) (q (q (q (q (w 0x341de818d0ffe 0x111c0cc87f302ea 0x6ec01c8013005a 0xe40cc81750cd2) (w 0x3534010403980d6 0x245c624414f80de 0x6dc5068ad304ee 0x99415281b50082)) (q (w 0x88422781830106 0x16241f683f10516 0x53c1b48d5319c2 0x7942ae81750a62) (w 0x2722041c039124a 0x278c1d78c0500c2 0x53e2ae837b0b9e 0x20e01c85190106))) (q (q (w 0x63c1558b291895 0x157418e83af0762 0x4841d9837a82ff 0x20c090c55d02fe) (w 0x5c2041c0390a32 0x1c3a0bfccf1040a 0x1e6466f418d8bee 0x326c0b880da8333)) (q (w 0x6d667882050a32 0x6660418199032d 0x178a110c2050005 0x1b40468111025e) (w 0x81406d81710602 0xc0415882cc811b 0xdc44f285cb0be2 0x12f432586bb080a)))) (q (q (q (w 0x8e44a54111810a 0x2214123829305d2 0x214088887f0f16 0x4460858cf1166e) (w 0xc3437686230501 0x91c25484a50622 0x310c2d282b10526 0x216c43187e70f0e)) (q (w 0x33c459b811110ae 0x244468141118216 0x358435f869d1212 0x1914684412f810a) (w 0x4bc43189110d26 0xc042e589e506e2 0x4442a385f50bda 0x10e0dd80428223))) (q (q (w 0x33c404680410222 0x2424684408d82ea 0x10c24888e30de2 0x5d404682210082) (w 0x1ffc3268d088087 0x10411081b4811b 0x362021c043011a 0x20f4405831f068e)) (q (w 0x17dc43188051142 0x1fbc43e81de811b 0x1c3c06cca5f02a2 0x21440cc8043011a) (w 0x5d414180830072 0xc1414e83568087 0x206040817c8107 0x1e2a046c04300d5))))))) (q (q (q (q (q (q (w 0x164c13582190216 0x1672088c87d0fde 0x1b3c3a282bb075a 0x21636e862b010a) (w 0x1b5c1bb84911535 0x2140208111005a 0xc0410b86c5046a 0x220c2898213155a)) (q (w 0x21f43f785930ba6 0x1cf43ff864d10ae 0xb6c38488810dca 0x1ac3cc808d0072) (w 0xe6c1cb86f2810b 0x76c0b1887d033a 0x7da088c0390232 0x2bec088802d0932))) (q (q (w 0x1cf438488830a26 0x124423186bd0d96 0x1ffc37282db0dd2 0x22140ca87290c52) (w 0x1e644408cdf10ae 0x65c0358085011a 0x1ec06c817a810b 0x215c41888850102)) (q (w 0x1ffc32687ef10fa 0x12e400b878a80f7 0x5e21f84bb0922 0x5c016844b03e5) (w 0x8d40a285bf0b82 0xc7c15f851306de 0x21f442b88311106 0x18943cc88810fde)))) (q (q (q (w 0xb6c38486e5138e 0x1e6403d40178072 0x1ac042808d002e 0x1ee090814e802f) (w 0x1ea040c1b50081 0x1464090407b8a32 0x24f42c58a58810b 0x301403085db0646)) (q (w 0x1862ae802505be 0x144c109823500b5 0x1c741da86c4811b 0x10fc56040d9832a) (w 0xdca088ca6f144a 0x6f40ac408d811a 0x30e40a482fb042a 0x12c44784119857e))) (q (q (w 0x20c2090c52f03c6 0x13c448412f8296 0x516311831a809f 0xab20a5c4a70421) (w 0x1324279857b0b82 0xb6c38484d5098e 0xac028802682b3 0x132c19c4051928e)) (q (w 0x1b7431582bb009a 0xb6417a835a809b 0x160c1e3804d039e 0x20d455c89790afa) (w 0x7a416d87090fc6 0x229a0b8c83903e2 0x323413c417b820a 0x135c0a5866e832f))))) (q (q (q (q (w 0x219c289854909b2 0x217c42d885710c6 0x214a0ccc6e50e7a 0xb469784990182) (w 0x16fc2e0843f0876 0x12441b78afb0b76 0xafc3098af11356 0x1efc3e487d50fb2)) (q (w 0x1ffc4a786bd0fa2 0xb6c38486e5138e 0x12440f188d28183 0x76e5648120836b) (w 0x1f542e089ab0b75 0x271c56481e3144a 0x6d425041df8dca 0x7ce1018040836b))) (q (q (w 0x102051c0a30081 0xa2402041f7850e 0x81610280408407 0x10204bc0970081) (w 0x284020421184fa 0x2a605480408143 0x10210ac2a30081 0x1d040204219847e)) (q (w 0x8fe51380408443 0x102120c26b118d 0x2d8c020427996c2 0x9f65ac804084f7) (w 0x102140cbd30081 0x2bac02040dd81ba 0x2fe05f80408507 0x102143c99b0081)))) (q (q (q (w 0x27cc02042899332 0xa6649f8040852f 0x10214ec9ff0081 0x9ac53b42a186b2) (w 0xa961358c4a8547 0x24a2155c26b1439 0x23cc02042ad84d6 0xae61358a568563)) (q (w 0x1020fec1fd0081 0x32ac02042bb94f6 0xb364a380408587 0xe12174cae50081) (w 0x9ac458430d84d6 0xc6e135890a8623 0x102015c02b0081 0x190c020432d95aa))) (q (q (w 0xd3e56f80408673 0x141207bc0f70081 0x2cc020435584d6 0x12602480408167) (w 0x1021acc68f0081 0xbbc0204207840e 0x1f603e804085df 0x1021adcb650081)) (q (w 0xad402042d185a2 0x9ae135835e856b 0x1020ebc1d70081 0x29c02040938126) (w 0xd7e60a8040814f 0x102131c2630081 0x2b4020417f82fe 0xb1e1638040815b)))))) (q (q (q (q (q (w 0x102013c0270081 0x144020411b8236 0x186030804080a3 0x10204dc09b0081) (w 0x4c016404182d2 0x55e223815682d3 0xaa62b182a90be1 0x124424e81e303cd)) (q (w 0x29e0d680a686c7 0x2f321b2c1010e05 0xd9e2fa85f1161a 0x2b2403788ff0041) (w 0x149428f85ba8043 0xd9e25c836686d7 0x28cc00c81bd0271 0xce209cc4fb14c6))) (q (q (w 0x7ac31141b18362 0x24dc3888b85067e 0x654349816d060e 0x271c1b586dd0cfa) (w 0x1bba0f5c2bf0dca 0x1cba19cc10101f6 0xdb6024810101f6 0xb721b7c1ed05f5)) (q (w 0x2014692828d067a 0xc2426882b301f2 0x23bc1d2882885bb 0x134416e88931a4a) (w 0xb7618482f103ce 0xaa605582a90be9 0x5ba1bdc2930b3d 0x134450280830606)))) (q (q (q (w 0x1ac4191818e82df 0x1b62055c0ab180a 0xbc401c8323935a 0x1f3c06087d68703) (w 0x1cb431f40c18702 0xb9c0a681190606 0x19f44848a3305ee 0x1b944e382bf0dba)) (q (w 0x220c0a8803a85cf 0x271c15f836b01aa 0x12e452e403b8dca 0x1c3c07c8a2502a2) (w 0x144c2dd821d0b82 0x271c15f836b0ba6 0x65434980830dca 0x35446c888081ab))) (q (q (w 0x35601d86dd1212 0x13f43f784cb0df9 0xec06a81bf0382 0xb6c38486e5138e) (w 0x84c1a3880a8077 0x22bc45a83730bee 0xdac16d8709100a 0x35637289c7057e)) (q (w 0x174c06a8ac90075 0x6f417388828077 0x13ec53188d90032 0x2424178803b03ce) (w 0xee2e986dd0cfa 0x12e40a983070ef5 0x2b740f381df0922 0x1f3c3ec87cd0f7e))))) (q (q (q (q (w 0xdac1c082f10076 0xee37289c7057e 0xee01d80170181 0xef42898cd70cd1) (w 0x271c01d816917d2 0x2e411f403b8dca 0x41413c828105ae 0xbec1cc81d703ca)) (q (w 0x18d430a80291872 0xbc405480510056 0xa615f86dd0cfa 0x22e443081791159) (w 0x1c743748891116a 0x9840f340c1832a 0x35c45940d582f6 0xc9c1ba820c81af))) (q (q (w 0x1b642ec83071112 0x1ba40cc8627083a 0x16fc230836b032a 0xafc37289c70b76) (w 0x144c16d870915f6 0x95a0a9c2f101ae 0x336a0a9c15302be 0x15442e284ef046a)) (q (w 0x54c45e837310c6 0x65437480d515f6 0x118416d87090e7a 0x35c28985bb0b7e) (w 0xafc37289c705e2 0x30617880c102b6 0x12408080fb0e6d 0x7ac16787950f6e)))) (q (q (q (w 0x22d443088ad1106 0xafc1b588911002 0x20ba06ac6e5138e 0x12443d48729003e) (w 0x1f9c42b843b059e 0x1b944e3836b0e56 0x12640d3873281af 0x10ec18181e71962)) (q (w 0x2bc42488afb0db2 0x11842e080d70c4e 0x144c2df85bb087e 0x1c240ca86e905e2) (w 0x271c15f836b05b6 0x9a206bc5d30dca 0x13a4432820d09ae 0x2204181841d15e2))) (q (q (w 0x1b640fc885f00e6 0x65437480d70ffa 0x1b944e382bf06d6 0x22ba06bc0d50ba6) (w 0x1c2439e8805011a 0x271c15f836b05b6 0x206c21d408d8dca 0x79c21f85c10db2)) (q (w 0x1d3c38d85bf0b76 0x23406b888f10f6 0xa406085d301aa 0xec37289c705e2) (w 0x4f41e54029857e 0x11ea046c189030e 0x2340368097105e 0x271c3ff86bd0e56)))))))) (q (q (q (q (q (q (q (w 0x14415f80130dca 0xbc401d80290312 0xee16488ae8053 0x202a060c13903cd) (w 0x65434982450662 0x35615f86dd0c56 0x22b406bc1ef1229 0x2e1209cc029057e)) (q (w 0x1e040f781a1068e 0xbd44b44153857e 0x20c69a81cf03da 0xcf419f8153115e) (w 0x8e4067878105c2 0xbc415f836b0272 0x19f44bd81950d26 0xa437289c70dba))) (q (q (w 0x56e11c837c82a7 0xa601481530272 0x28cc0a680190231 0x1ef208cca6309f6) (w 0x27844d6834106da 0xc24178800d01aa 0x28bc3a941398db2 0x124440d87970176)) (q (w 0x14c40f182a70242 0xd1c2ba83328243 0x1f6438e8a4f00e6 0x1dec4c285c10b76) (w 0x1efc3e487d70f9e 0x48401885470086 0x18ac0ca86e905e2 0xafc37289c70dba)))) (q (q (q (w 0x1b6418383090602 0xa409c85190a5e 0x2dd458a81f48063 0x79c37289c70f9a) (w 0x79c08c812185e2 0x19f448482f10062 0x14bc36c83010dba 0x79a018c0290272)) (q (w 0x1464103414d82ae 0xbc40188001029a 0xc60148139057e 0xc8a0a6c0a70dfd) (w 0x54e01482f1001a 0x5a40a981570cd1 0x201a0a9c031057e 0x1f604b807d01f6))) (q (q (w 0xc40a9808d811a 0x36006804a8063 0x1e643bd82a70241 0xa400685190002) (w 0x24441808aab05e2 0x12e01881950d26 0x1efc3e780730f91 0x14bc149804b002e)) (q (w 0xc400685d3032a 0x33a006c2f10052 0x3445a87d90bee 0x6fc170400d8062) (w 0x22d414988d48097 0x1b40d6818680e7 0x2444493883f0f56 0x25ec0ca86930526))))) (q (q (q (q (w 0xbc412583410dba 0xb7400f8a1281f7 0x3ec3dc88bd0566 0xd0403980cf027a) (w 0x1a4c29782f10496 0x5bc45a4073832a 0xafc1b581950d26 0x25ec02586e5138e)) (q (w 0xbd400040fb8dba 0x20c69a81cf03da 0x271c1b581950d26 0x1b744bd804b0dca) (w 0xcfc19e80cf0472 0x3a041c2bf0f02 0x1c0c0d68c5d00be 0xd8c4c88a830f2e))) (q (q (w 0x18a430b84150922 0xe1c068888502b2 0x3e011813d0a32 0x22141e081590a01) (w 0xd843b9801f03ce 0x224c3dc800f10c6 0x1e0419d83410106 0x174c07d8239019e)) (q (w 0x25ec29782f100e6 0xafc3ff86db0dba 0x3600680310052 0x34018815b009d) (w 0x2a40ed400d80d6 0xa607b8364801f 0xc603680e516f5 0x1dcc0cf80230051)))) (q (q (q (w 0x4d2014c18907fa 0xacc02fc1e50516 0x16c10940738ce2 0x22e440688b30a26) (w 0x164c06a833f00e6 0x1b7433e80390066 0xdac16d87090e7a 0x3415f86e5138e)) (q (w 0x1ac1c0808d0272 0x20e070806a80e7 0xc140e782f51111 0xcfc19e836f0db2) (w 0xe406a82bf019e 0x1cc40688b91152 0x1ac04186dd0cfa 0x13c0ad806a8107))) (q (q (w 0x11d2039c0730106 0xb7c11182a900de 0xc6c15283550b12 0x1464041c55d0a7e) (w 0xcfc25c80c0819f 0x5c18f86c50316 0xbc4400803f0f2a 0x1b74315867d1212)) (q (w 0x1b944e382bf06d6 0x1b6418283070606 0x1cc2e980331b2a 0xabc02d40c1801a) (w 0x18ac289821d00b7 0xafc1b5873d0dba 0x35618286e5138e 0x79c00b84b9119d)))))) (q (q (q (q (q (w 0x242417887930232 0x1b6418386dd0cfa 0x1cc2e980331b2a 0x1ab41d040e1801a) (w 0x35465881bd0e62 0xc1406080e10a26 0x164c6ca86d90606 0x271c39e85d30066)) (q (w 0xafc039800d0dca 0x2e1402f81308183 0x3436e867d0066 0x79c6a5808e80bf) (w 0xd9c0808243083e 0x1dc4053804910c2 0x1e545e381b10f6e 0xbc444888ad007e))) (q (q (w 0x1af436e862b0066 0x271c15f836b0ffe 0xc0400680730dca 0x85c02d403f860e) (w 0x1cf436e862b0a26 0xafc1b582db0e12 0x16e18286e5138e 0x27d206ac0490671)) (q (w 0x1e4c06a89a1195e 0x18ac2e9859300b6 0xc1c00680730dba 0x6f417d40d580be) (w 0x30402f803f01aa 0x1ac36e867d057e 0x2e141808ca0807f 0x14fc0c781e50b9a)))) (q (q (q (w 0x1574019851903fa 0x1b7433e803f00d6 0x220201fc073001a 0x283c37e805f85ea) (w 0x7bc0f6833d04da 0x2e1407c8131037a 0xafc1b586dd0cfa 0x30601f86e5138e)) (q (w 0x17a06ac2bf01ad 0x73c49387890032 0x22ec3c0833f068e 0x35445687fd0472) (w 0xdac0608303060a 0x271c36e897b057e 0x33c035803f0dca 0x1cc00682f1007e))) (q (q (w 0x1bc38581e6807f 0xc040c2844f0b12 0x2a2c65084910756 0xba41b8818f0b9a) (w 0xbc428c80830a7a 0x34039855d0066 0x6fc02d83bc8067 0xd243c08333011a)) (q (w 0x1b7431582bf0db2 0x1cc2e9800d0b26 0xcc035803f009e 0x714492400d80d6) (w 0x59c3e740338396 0xe400687c50fba 0xdc406f8282807f 0x1524299875f003a))))) (q (q (q (q (w 0x20ec55c81e101e6 0x20f441988411072 0x1cf40ca800d106a 0xfc16d87090dca) (w 0x7941b881aa803b 0x224446880f30a66 0x224c44788970e9e 0x2a400e82550452)) (q (w 0x1ac372873d007e 0x79c4c0808a803b 0x3428c81b90baa 0x23a00ec06b003a) (w 0x340a1405b83ae 0x28bc2a6814480bf 0x16042c185330e22 0x25e41b887830ebe))) (q (q (w 0x8c431a80a7035e 0x4167802b0f4a 0x20ec41e88350fc6 0x1a4c3ff894f1572) (w 0x1b9439e8839032a 0x20cc02f80510152 0x85405f4051801a 0x19c56981b70302)) (q (w 0x2033c36901a2 0xd4033406f8f32 0x5456480210216 0x861a281fb04c6) (w 0x1ffc36d8a3f1b25 0xb6c38486e5138e 0xc042ad4035888e 0x186c54e80bb0bde)))) (q (q (q (w 0x16e42e080350776 0x1e74010802d088e 0x1f5c5c489ab059e 0x1f543df87d10f9e) (w 0x1b944e3806f0fb2 0x40fd8263002a 0x7d2010c051003a 0xa5c08182fd17b6)) (q (w 0xa2430d80550406 0x540008117005a 0x7402880210152 0xfe4097402180d6) (w 0x9429787c503c6 0x156a028c00d0042 0x5fc03680bb117e 0xc67880db0602))) (q (q (w 0x144102801d0002 0x29c3c140038042 0xb3c0fa87a506c6 0x20cc00088350fc6) (w 0x3c016800d107a 0x3e010801d0006 0xb3432c80b90569 0xd6c0fb83b90432)) (q (w 0x2a40078205050e 0xe03580210006 0x19a2007c8030561 0x144c30d83bb006a) (w 0x4c49583bd0176 0x9a00ec169045e 0x3e0098189001e 0x13c007801d00d5))))))) (q (q (q (q (q (q (w 0x86006800304a2 0x624495809b18f1 0x13e00682510026 0x13c03e835b0599) (w 0x6241288021040a 0x362a001c00d0006 0x9405a402197fe 0x1ac01c800d00a3)) (q (w 0x315a033c00307f2 0x196420a806f8cb6 0xc08f802b00b6 0x210403387c50152) (w 0x2d40068833001a 0x3400183f9004a 0x4cc243402b80d6 0x5343c1827b06e2))) (q (q (w 0x111c41387a5014e 0xb441989811062 0x1f14420802503c6 0xfe400180510072) (w 0xae035802b001a 0x68c14b8b290305 0x844fe80550356 0x8600182550c36)) (q (w 0x84005861507c9 0x1ca43e7400b8006 0x50420a83bf02fa 0x62c005806d0922) (w 0xfc13183f90006 0x17ac60940218056 0x1a421685ad0422 0x2c05080210b12)))) (q (q (q (w 0x62c015826304aa 0x861fc803f0006 0x1d3c43d80351121 0xb430d83bb0616) (w 0xac054811704aa 0x2c05a40558042 0x84054805504c6 0x1ac015800307f2)) (q (w 0x28dc07e84a08017 0x8145b6800305de 0x48c20480390fba 0x1b9c180800b0056) (w 0x146412a83b9058e 0xe4005802b040a 0xa042d582208043 0xee4054802080ab))) (q (q (w 0xa645b68b0300aa 0x2c10280030a32 0x146449240218056 0x814001802100b7) (w 0x1f3a005c02b0016 0x1f741178021806e 0x2c007803e8057 0x154013804e807f)) (q (w 0x81428c82991606 0x4c0c48003007e 0x9e006800b04a2 0x944007801d17d1) (w 0x16a007c00d0016 0xc013800f040a 0x1ac006800b04a2 0x2e01c802a8007))))) (q (q (q (q (w 0x128c01e8177049d 0x52c0f0821b0112 0x249c2c086311066 0x25ec1bd8623039e) (w 0x7a419e833f0e3a 0x65436e854903e2 0x20ec12582930f12 0x20f456188411072)) (q (w 0x343f1883504a2 0x3e001803907f2 0x9243e781070451 0xc01c87d909a2) (w 0x105422e401d801e 0x1834540823902ee 0x223c3a788910526 0x1b9439e8893112e))) (q (q (w 0x94c45640278006 0x65438e889d116a 0xfe36e897b0096 0x9e0078229004d) (w 0x9d46738927007d 0x9c03680991426 0xc36e897b003a 0x76007801d0226)) (q (w 0x9e0368099024d 0x1eba00ec01d00d5 0xfe40387f509ee 0x43409e88df0682) (w 0x22440c48103030e 0xc01c802b0452 0x2244013800f003a 0xac36e897b0452)))) (q (q (q (w 0xc01c800f003a 0x3c00e802b0226 0x15fc487400f8072 0x7653483bb0af6) (w 0xe2401688ef082a 0xdc16d87090632 0x1f143ee800f0f9e 0xc3eb8239001a)) (q (w 0x254135402b8072 0x1f3c01b802b00da 0x1f143ee86dd12f6 0xae01c8003001a) (w 0x51c30280e70a15 0xd045e387a109b6 0x1a4c3ff894f0c82 0x1214069404f832a))) (q (q (w 0x104435c83710f06 0x210432d8c57082a 0x20cc3ff86cb032a 0x156006802b001e) (w 0x9d413b823705b1 0xa4419e833f018e 0x27c3af88870fca 0x25ec02a806d0132)) (q (w 0xac0ca86dd0d26 0xc0068839106a 0x23bc08a81e680ab 0xa443c4891f1082) (w 0x7420a84350ebe 0x1c246058ac31076 0xc00682db00aa 0x1ef2007c02b001e)))))) (q (q (q (q (q (w 0x5dc035401d809e 0x8e408b861b0776 0xc2c02ac891111e 0x16e001802b001e) (w 0x1dda033c8c10455 0x19a039cce702ba 0x16c03ec06d0132 0xc007802b0616)) (q (w 0x16c089802a80b7 0x2c128400f801e 0x2c8a005c00d001e 0x44c486402b806e) (w 0x61a015c02b00b7 0x44c015809f1006 0x62400982510016 0x932005c00d001e))) (q (q (w 0x175c1bd83a907ba 0x1bd438c85150b76 0x271c64886230656 0xcfc189871d12f6) (w 0x65436e86e5067a 0x3e1498a0509a2 0x13444bd833d0211 0xae14986dd140a)) (q (w 0x18dc13983bb12dd 0x1f32041c239071a 0x20c016806b03ea 0x315c4bd8709082a) (w 0xc3eb86dd05b6 0xe43ee800b041e 0xea2041c0390f9e 0xbc2a380c3082a)))) (q (q (q (w 0xbe2b8853f1a2a 0x18bc1d485530475 0x89c044841508b6 0xeec01e83d9081e) (w 0xbc28885170e8a 0xfe43a1892b0162 0x1c240c487d10fba 0x1b40f2829305b6)) (q (w 0x8e43ec8d350032 0xa4c15686dd12f6 0x1b744bd800b0fb2 0x1f1404180030fae) (w 0x9ca00cc039001a 0xbe28c87c306e2 0x1b2c0b487cd00d6 0x1f5c36e897b0ffe))) (q (q (w 0x1f3c107892b086a 0x20c00187dd0016 0x2ba00cc0190072 0x2c107802503c6) (w 0x20cc035800d1082 0x7d4094403d801a 0x15c436e802d12f6 0xf428c82c50baa)) (q (w 0x1e2a036c00b041e 0x291401681f50206 0x1a740368019022e 0x1ce439484150dba) (w 0x2c107803d032a 0x6d40fa88d680db 0x14bc03688890206 0x1b601e80190016))))) (q (q (q (q (w 0x1da4145854718c9 0xc5427581311052 0x224c08181b50f1a 0x1fcc44882390056) (w 0x3403688971116 0x64005852f0006 0x8e4015400b807a 0x1fcc4488893007b)) (q (w 0x1aa036c00d1116 0x40c55b400b8016 0x4344c583288107 0x9440c481130106) (w 0x2e00680190016 0x134410e897b0189 0x1f8c55c86dd140a 0x174c0358251106a))) (q (q (w 0xc561883d0016 0x14bc0154019801a 0x20d43f18ac30032 0x3441e87c504a2) (w 0xfe402840198006 0x146006800b00d6 0xc8415440198032 0x71c1ce837e8113)) (q (w 0x1c7c29b83a91106 0x1e242a68239065e 0x1b9439e82d9039e 0x1fc17280050d5e) (w 0x65438e80a500f2 0x1e60a4870e800b 0xb5419f800500a5 0xa4c50284d106ba)))) (q (q (q (w 0x25ec00183f9001a 0x87419b40058dba 0xec2fb8213018a 0x22844578ce9116a) (w 0x25ec0258079000a 0xb6c36e86870e12 0x16001800b0ba6 0xf1c311865f05b1)) (q (w 0xb5419f81e90e4e 0x1b143c482db0a2e 0x1f5c14982390262 0x1f643ea89ab0f9a) (w 0x174c00287bf0fa2 0x1603580030016 0x2943cc8b410055 0x14bc001800d0526))) (q (q (w 0x12c0c681950e3a 0x1400186dd12f6 0x1f6401e87d680a7 0x14bc02987bf0fa2) (w 0x16001800d000a 0x8e428980c50439 0x34d201ec6dd12f6 0x1d0c19081fb0cd6)) (q (w 0x25ec5f482390032 0x2c09580030dba 0xb4c0654053800a 0x18c334805702a2) (w 0xe1c04480d1085e 0x624001800b00a6 0x24ac3a1801906a6 0x15e002851917d2))))))))) (q (q (q (q (q (q (q (q (w 0x1054283802f0cd1 0x14c29f85470752 0x1e24365897b03ca 0x5a428c87ff0dba) (w 0x8e43ec8293000a 0x15c3e780030fae 0x33ec303400580d6 0xae42d685eb0bca)) (q (w 0x10540a080690b12 0x5430b872909aa 0x62c24880030032 0xbe1fc800b000a) (w 0x6ec109803d11bd 0xbc44587f3111e 0x174c16d870905f2 0x2c00280030b26))) (q (q (w 0x9941928606807b 0x14e0c1858b063a 0x61428c8925150e 0xfe40c58b290722) (w 0x2c01e80578aba 0xf603580050032 0x15c01e802f0f9d 0xbe00280190016)) (q (w 0x15fc1dd8be314e5 0x8e4035897902ee 0x10d400983bd17d2 0xbac0b9403d9256) (w 0x2ac0c782ed00c6 0x3346028ca1030a 0x27dc01e855d063a 0x31e44958321086a)))) (q (q (q (w 0x1400180190e86 0x1601781890016 0xa4c3c481711061 0x3441e8ac31076) (w 0x16f446b40198006 0x2e8c69a85c10656 0x281418080db03ca 0x640fd800509a2)) (q (w 0x2c00186dd12f6 0x85c10587fa805f 0x2ab41ec804d0602 0xec4bc85170426) (w 0x22bc4428ce9116a 0x1c24025802f1142 0x1b9416d897b0e7a 0x6400185d30dba))) (q (q (w 0xaa00cc06b0016 0x1f8c41a883d1586 0xc00c852f001a 0x3142ba88c2805f) (w 0xc5c1bd85b9039a 0x151c2e087050e2e 0x17d42f881a70d06 0x1264249849d066a)) (q (w 0xb422381f50922 0x29418082d5022e 0xa4c2688a0512fa 0x142e98003001a) (w 0x25ec0ca871d0a5e 0x2c37289c70dba 0xb440a81f48077 0x22d401381db0206))))) (q (q (q (q (w 0xbc000806b0076 0x1b744bd80050032 0xc036800b0006 0x14400cc0190a5e) (w 0xbe08b8004804f 0xae42b783211031 0x105407a814112fe 0x54001802f0e52)) (q (w 0xfe405a83910922 0x640058027000a 0x2ca40c28052805f 0xbc2ae8925150e) (w 0xfe405a83910a32 0xbe00580270032 0x54002807d00a9 0xc017800b004e))) (q (q (w 0xa2c4b283ae802b 0xee0f28788804f 0x540138519124a 0x6401788910472) (w 0x2aea001c00b0006 0x262c0b0805b00ba 0x44c0418163021a 0x1400182510312)) (q (w 0xc640164003801a 0xc3ee81970372 0xc9c165821a800b 0x26ac57d81110736) (w 0x1f643e887bf0faa 0x1a4c23e85d30fae 0x2e2318491032a 0x2c102828114a9)))) (q (q (q (w 0xe8c38487270516 0x107416d86130c52 0x143ec80030f92 0xc00b87cf0a32) (w 0x19ac3a6400b80be 0x1dec3ea8c370642 0x124424e8cf10102 0x1f24005802d0c26)) (q (w 0x1f3c00287d70fb2 0x17c28c8003002e 0x1414983a2800b 0x1f243ec87cf083a) (w 0x160358003002e 0x210411e84670139 0x2e0028003001a 0xee200ac0f102c9))) (q (q (w 0x8a400381f30146 0x540018519065a 0x2ec2005c0050016 0x2d14098843f0602) (w 0x694388873109d2 0x4441cd83270436 0x1f8c2e98ab915f6 0x20ec012883d106a)) (q (w 0x654349846308fa 0xb6c38486e5138e 0xe0a00ac003001a 0x834142801b073e) (w 0x5429780011452 0x2743ff86290d7a 0x20ec41688350016 0x11f4006800317be)))))) (q (q (q (q (q (w 0x20e435b8830802b 0xde40aa80868033 0x83451486970c66 0x3640008335053e) (w 0x1b6c00c852f04e2 0x1ffc314871d0d7a 0x540168195013a 0x20b45ef85191076)) (q (w 0x343f18835107a 0x174c00281750006 0x45c00240018016 0x40c3cd40158002) (w 0x73a00cc0030e52 0x96c0d38131155a 0x1e1c30b8711027e 0x310c123810303a6))) (q (q (w 0x64213842303f6 0x1f9c42d885f0a26 0x14196826310c2 0x65434985190002) (w 0x5401686e50e7a 0x1e2a005c00b0006 0x40c5e7826f0d6e 0xc0168519065a)) (q (w 0x1074309827f083a 0xb40ca86e90016 0x2e0008005002a 0x22bc08188150dad) (w 0x45c016800310c6 0x2e00280010016 0x2c00ac5190659 0x140018001022e)))) (q (q (q (w 0x3408b88328003 0x66074887a8017 0xc00dc859111e 0xb400a87ff0d96) (w 0x3400088330016 0xea2000c0050006 0x9414984d11446 0x45ef83eb1082)) (q (w 0x2e006883d0006 0x294200ac005022e 0x40450040278006 0x8a400280030002) (w 0xcfc4d3402f8016 0xea410f82d5093a 0x1344502861307d6 0xb4006802f083a))) (q (q (w 0xbe0008293002a 0x216c0158239001d 0xc00688670fce 0xfac40680d8801f) (w 0x14bc007841d0526 0x1e1a007c001005e 0x40c27b8bdb0022 0x36c11281ff038a)) (q (w 0x29040fd810d0556 0xc0400187ff000a 0xb40008a0509a2 0x153434183168023) (w 0xea413f80d9066a 0xb544be841d0c26 0x1c7405284d1140a 0x35d2015c293032a))))) (q (q (q (q (w 0x4419f852f004e 0xb54052804b0056 0x28144a7871d12f6 0x1ffc0ca86dd09a2) (w 0xb4149800f0ba6 0x2c000800d002a 0x40c12f8310801f 0x221402787b909ee)) (q (w 0x8c43181130e06 0x2c00788051142 0x2e0018001000a 0x20cc18a81030f19) (w 0x13dc186400f89a2 0x36c0ff81d103ca 0x216444981fb0556 0x344198003021a))) (q (q (w 0x44297806c8023 0xd043d7800f112e 0x1344502897b0602 0x400588930dba) (w 0x60358005001a 0x16006810704a1 0x9443e787430452 0x2e01c8001001a)) (q (w 0x1f240c480310081 0x182c35d800d04a2 0x400180390026 0xc3c19e8258801f) (w 0xea42c185551922 0x3c14984f50472 0x2fa430589bd12ce 0x343e78c79191a)))) (q (q (q (w 0x1f443df80010fba 0x14bc00180390f92 0x2e000892b0016 0x41288103100d) (w 0x13dc194400f801a 0x44c0418011821a 0x3400082510016 0x54007800a802b)) (q (w 0x40c0cd87968017 0x3e08980110f72 0xa429d8a130581 0xe400587d9001e) (w 0x3400082510006 0x26dc49d86d68017 0x14cc17f829b0a8e 0x2fa43a6851303ca))) (q (q (w 0x64c1bb87430642 0x5a41de860b11ee 0x4128800b0006 0x2007c06b001a) (w 0x41c5fc40159256 0x3c0098003040a 0x3400082510e86 0x16403888ba801f)) (q (w 0xa6c07681d5056e 0x79467d80db05fe 0x41c5f482391a6a 0xc8463c80150312) (w 0x3c00682510e86 0x4095860b12ce 0x6a401f400b8016 0x24455b8163021a))))))) (q (q (q (q (q (q (w 0x3412881130206 0x6000800b001f 0x1f12005c0b30125 0x1f1401b800d020e) (w 0xe43ee87cf001a 0x46c1408d42802b 0xc059816b17ce 0x3401c87c50fba)) (q (w 0x3bc2e840238002 0xd0c022860701da 0x34407e80390dce 0x1f342a1857f09e2) (w 0x80400187c90fae 0x1f3c011800d0f8a 0xb6c38480010072 0x343e28107002a))) (q (q (w 0x15a405e40238072 0x1f74098828b0f9e 0xe4013c0010492 0x6cc01340238046) (w 0x82011c0390046 0x4c414586f70542 0x1f7400080150492 0x8601c800d0f8a)) (q (w 0xcfc25384a30239 0xfec013c30f0626 0x1f7427583ad0d8a 0x107c14887d10f7e) (w 0x1d5c50687c90f9e 0x8c01080390006 0x3408587c48043 0x1f3c014c41f00ea)))) (q (q (q (w 0x1d5c00187c90fba 0x2b2015c0390046 0x81400183570516 0x972017c00d0f8a) (w 0x253c018c7cf0ad2 0xac124802f0d36 0x8c3ab80030f92 0x1b12010c0390042)) (q (w 0xfec09883ad004e 0x1f3c3e887bf0fba 0x28343e487cf083e 0x1d5c01082910006) (w 0xda010c0390046 0x922005c7cf0016 0xe41a080f9002a 0x5ac0648d54802b))) (q (q (w 0xa43ab40238002 0x343e287dd0046 0x541a080030f92 0x1f3c01c80210f3a) (w 0xc43ab40278072 0x1f2400687c50046 0x253c00a83410006 0x9c12487a10d36)) (q (w 0x5601c80210f3a 0x308c30b8417051d 0x188c3e784ef05e6 0x253c1878313051a) (w 0x1f743ff80f90d8a 0x1f241a087d10f7e 0xe43ce80030072 0x24aa00ac021002a))))) (q (q (q (q (w 0x1f143ee80010016 0x2e00a800d0072 0x24ac00080030235 0xe43e287430016) (w 0x2e00a8013001a 0x1f3c24d86d702d1 0x5a400187c90fba 0x8601c87d5002a)) (q (w 0x151c28c828b0b19 0x4001882906a2 0x1f7424d81950d26 0xec5c540238072) (w 0xc5f485190472 0xd3400280278026 0x1f3c00981690046 0x82429f40058072))) (q (q (w 0x20a42a38519004e 0x1f14002834b0692 0x5a43e7849b001a 0x2c00a80390fba) (w 0x1600a87430042 0x188a005c003002d 0x26ac1238213155a 0x1f340b680e30fae)) (q (w 0x1f443df85d30b26 0x1a4c388860b11ee 0xb6c384806b032a 0x1dec3ea80030f92) (w 0x343e280010216 0x2c3e7800b000a 0x39401a87cc8027 0xc3e487d71356)))) (q (q (q (w 0x4c01687d500d6 0xd7c030400b8016 0x4e000855d001a 0x1ac00580030085) (w 0x10541488a1e802b 0x21418e8757141a 0xc3e4800101c6 0x54002800b0026)) (q (w 0xe2c5f4400b80d6 0x624000800901d6 0xddc63c800d04a2 0x9443a18321077a) (w 0x7240b48005001a 0x38a004c00b0006 0x463c892b00ca 0x26002800b0012))) (q (q (w 0x2400280030109 0x2c495806b0002 0x1e0c25580bc800b 0x34419884105ae) (w 0x11c0c840098002 0x99c168400b8002 0x5ac0058008802b 0x141e180970362)) (q (w 0x107c03740098002 0x20cc41688410ebe 0x40c005c003001a 0x28c1218202802f) (w 0x372003c00703e6 0x15dc1458be70afe 0xaf41e081310462 0x1e3443d8891062a)))))) (q (q (q (q (q (w 0x216444b888f0e9e 0x9f400b80070616 0x14004800b0002 0x1e001860b13de) (w 0x20ec56182bd1061 0x20b441c860b13de 0x1ca004c003001a 0xc2a00bc0031a36)) (q (w 0x2242004c0090226 0x216443d874f13a6 0x86001860b13de 0x8e3c381dd0ec5) (w 0x1400380090041 0x136c0a38358800f 0x1e0c3d284ab0682 0x81441988411062))) (q (q (w 0x5ac15d8015069e 0x341e180970362 0xcb2004c0050002 0x240058519022e) (w 0x1e00380050006 0x34016898103e9 0x1dc20f8b988013 0x1e94004801f0ebe)) (q (w 0x20c4305804f0d76 0x1f8c41a8833105a 0x1c0028003001a 0x2e08180048013) (w 0x34843be878f009d 0x1de200ac4ab1726 0x1ae43be878b009e 0x5439484df082a)))) (q (q (q (w 0x65439c80010016 0x1400481130022 0x203400e88888017 0x44c008800b1152) (w 0x22da005c009000a 0x2c43d87af1246 0x2408980070022 0x1ae43a9400b800a)) (q (w 0x12844778415083e 0x5c08b8023005a 0x1c00080030206 0x65400580050012) (w 0x19a004c6dd12f6 0x2442c876900ee 0x1e00180070016 0x24408984f71939))) (q (q (w 0x140868103100e 0x26006800704a2 0x3412880830009 0x2f82003c009000e) (w 0x307c0ce40098092 0x2ae441d823115f6 0xb4087894d011e 0x243c1827f0952)) (q (w 0x107c394862908c6 0x58c09282d10ebe 0x1ba4001882d106a 0x182c4f7800d032a) (w 0xb424e80fe8013 0x4043c18003022a 0x344198009001a 0x18443c940098026))))) (q (q (q (q (w 0x22005c7870ea6 0x14003800f022e 0x1e2c07487928023 0x127400c40158f0e) (w 0x5409b81d304de 0x4401687ff0d96 0x4c00180090206 0x260038005001e)) (q (w 0x1d7a008c1050059 0x20cc00884ed0276 0x182c35d8839000a 0x240068003105a) (w 0xf6410586c48023 0x2b0c3a282170afa 0x11443888ab91076 0x1a4c4f780110f06))) (q (q (w 0x174c2c981950c16 0x1441a87e3001e 0x240068001000e 0x157428c82408023) (w 0x8b4000800d004a 0x24008855d002b 0x340128001000e 0x1bbc24e86d68023)) (q (w 0x67200bc7e90efe 0x120c21483db0886 0x1d8c30b8729052a 0x1ffc365885b03a6) (w 0x1d9200cc02d0006 0x9fc005401d83b2 0x6400e8077083e 0x1ba40b1801709ee)))) (q (q (q (w 0xc30586bb032a 0x1ffc365801b005a 0x45c0168003021a 0x13dc28c814e8017) (w 0x40c08b800b0066 0x4340038001001e 0x2400280030022 0x2600280110226)) (q (w 0x17d416182310465 0x1b1407c828b0602 0x943d280130682 0x40c005c00d04a2) (w 0x4600280070012 0xf0c0b5812d0b61 0x127413f87eb082a 0x1ba40008003016e))) (q (q (w 0x3c08b802d032a 0x1c00280090016 0x1d3c29c40118022 0xa2c180829d03ca) (w 0x182c36280f911ee 0x223c016834106ee 0x3c08b88590f5e 0x1c004800b0006)) (q (w 0x1eda005c011000a 0x4c00540118426 0x13c418400b800e 0x243d288350fc6) (w 0x34419800d04a2 0x1ea402788568027 0x5e00188590fce 0x17c415182e30555)))))))) (q (q (q (w 0x1ed200cc0011882 0x1a4c3d087b10022 0x4630589ef032a 0xc00c8491026d) (w 0x164c18080108033 0x5c0e185d30002 0x23dc37289c710da 0xb400c802d0c16)) (q (w 0x1c0058009022e 0x1400780050026 0x3401280148013 0x2408b80010aba) (w 0x1600280070016 0x14000800300f5 0x3580070012 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h75 h95 h96 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4007 u117 117),(R u1 Z8 1),(R u1 Z8 1)⟩,Z952,(R Z1979 u55 55),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z318,(R Z4127 u109 109),Z318,Z318⟩,(R Z1176 u95 95),(R Z2191 u59 59),Z3585⟩,⟨(R u75 Z543 75),Z1394,Z2448,Z3794⟩,⟨(R u75 Z751 75),Z1769,Z2756,Z3922⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4028,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u82 Z997 82),Z2021,Z3327⟩,⟨⟨Z342,Z4145,Z342,Z342⟩,Z1205,Z2233,Z3632⟩,⟨(R u75 Z564 75),Z1430,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z792,(R u34 Z1802 34),(R Z2883 u55 55),Z3942⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1071 u93 93) u117 117),Z2065,Z3456⟩,⟨Z403,Z1251,(R Z2271 u112 112),Z3697⟩,⟨Z622,(R u32 (R u29 Z1503 29) 32),(R Z2644 u123 123),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2965,Z3962⟩⟩,⟨⟨⟨Z287,(R Z4109 u117 117),Z287,Z287⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3505⟩,⟨Z459,(R u82 Z1322 82),(R Z2354 u62 62),Z3745⟩,⟨(R (R Z670 u93 93) u109 109),(R u34 (R Z1729 u2 2) 34),Z2680,Z3904⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R Z3094 u59 59),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,Z1991,(R u63 Z3235 63)⟩,⟨⟨Z322,(R Z4131 u109 109),Z322,Z322⟩,(R (R Z1181 u95 95) u119 119),(R u75 Z2200 75),Z3593⟩,⟨(R u75 Z547 75),(R u32 Z1401 32),Z2456,Z3803⟩,⟨Z777,Z1779,(R u126 Z2793 126),Z3929⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4032,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u82 Z1008 82),Z2029,Z3337⟩,⟨⟨Z346,Z4149,Z346,Z346⟩,Z1215,Z2241,Z3639⟩,⟨(R Z588 u11 11),(R Z1446 u96 96),(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨(R u32 Z796 32),(R u98 Z1826 98),Z2901,Z3949⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4088,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1077 18),Z2077,Z3463⟩,⟨(R u1 Z411 1),(R (R Z1286 u93 93) u121 121),Z2285,Z3721⟩,⟨(R u29 Z630 29),(R u32 Z1618 32),Z2652,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,(R Z2991 u62 62),Z3969⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4114 u109 109),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1126,(R u34 Z2134 34),Z3540⟩,⟨Z486,(R u82 Z1329 82),(R (R Z2377 u109 109) u112 112),Z3758⟩,⟨Z718,(R u98 Z1739 98),Z2691,(R Z3909 u112 112)⟩,⟨Z924,(R u98 Z1937 98),Z3113,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R (R Z2009 u111 111) u119 119),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z331,(R (R Z4136 u112 112) u117 117),Z331,Z331⟩,(R u32 Z1190 32),Z2223,Z3613⟩,⟨(R u75 Z554 75),(R u32 Z1411 32),Z2488,Z3809⟩,⟨(R u32 Z783 32),Z1791,(R Z2802 u117 117),Z3933⟩⟩,⟨⟨⟨Z185,(R Z4040 u109 109),Z185,Z185⟩,Z1023,Z2043,Z3388⟩,⟨⟨Z353,(R Z4155 u121 121),Z353,Z353⟩,(R Z1229 u96 96),Z2252,Z3651⟩,⟨(R u75 Z594 75),(R u29 Z1464 29),Z2597,Z3847⟩,⟨Z808,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4097 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1088 18),Z2094,Z3488⟩,⟨(R u75 (R u65 Z434 65) 75),(R u18 Z1293 18),(R Z2300 u61 61),Z3732⟩,⟨(R u29 Z634 29),(R u32 (R Z1628 u31 31) 32),Z2656,Z3886⟩,⟨(R u82 Z901 82),(R (R (R Z1904 u97 97) u109 109) u117 117),(R Z3015 u121 121),Z3973⟩⟩,⟨⟨⟨Z306,Z4118,Z306,Z306⟩,Z1141,(R u98 Z2152 98),Z3553⟩,⟨Z501,Z1341,(R u63 Z2392 63),Z3764⟩,⟨Z722,Z1746,Z2699,(R Z3913 u117 117)⟩,⟨Z936,(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4024 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),Z2016,Z3317⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,(R u32 Z1197 32),Z2228,Z3617⟩,⟨(R u75 Z558 75),Z1423,Z2513,Z3817⟩,⟨(R u32 Z787 32),(R Z1796 u97 97),Z2875,(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u29 Z1038 29),Z2056,Z3432⟩,⟨⟨Z399,(R Z4160 u117 117),Z399,Z399⟩,(R u29 Z1236 29),Z2259,Z3683⟩,⟨Z606,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨Z275,(R Z4105 u112 112),Z275,Z275⟩,(R u82 Z1107 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3495⟩,⟨(R u75 (R u65 Z443 65) 75),(R u18 Z1303 18),Z2331,Z3738⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2671,Z3898⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3087,Z3977⟩⟩,⟨⟨⟨Z314,Z4122,Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3577⟩,⟨(R Z510 u66 66),(R (R (R Z1366 u11 11) u31 31) u59 59),(R u63 Z2399 63),Z3787⟩,⟨(R (R Z747 u11 11) u31 31),Z1764,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z941,Z1958,(R u126 (R u125 Z3208 125) 126),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4008 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,Z960,(R Z1982 u55 55),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z319,(R (R Z4128 u109 109) u117 117),Z319,Z319⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2193 u11 11) u59 59),Z3587⟩,⟨(R u75 Z544 75),(R u32 Z1395 32),Z2449,Z3797⟩,⟨(R u75 Z755 75),Z1770,Z2757,Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4029 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z2025,Z3328⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,Z1211,Z2235,Z3633⟩,⟨Z565,Z1436,(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨(R u32 Z793 32),(R u34 Z1810 34),(R Z2884 u55 55),Z3943⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4081,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1074 u93 93) u117 117),Z2067,Z3458⟩,⟨Z404,(R u29 Z1254 29),(R Z2275 u112 112),Z3716⟩,⟨(R u29 Z624 29),(R u126 Z1545 126),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2968,Z3963⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,(R u82 Z1119 82),(R u34 Z2128 34),Z3521⟩,⟨Z460,(R u82 Z1323 82),(R Z2355 u62 62),Z3746⟩,⟨Z671,(R u98 Z1735 98),Z2681,Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1923 34),(R Z3096 u59 59),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z328,(R Z4133 u112 112),Z328,Z328⟩,Z1182,(R u75 Z2205 75),Z3594⟩,⟨(R u75 Z548 75),Z1404,Z2458,Z3805⟩,⟨Z778,Z1780,(R u126 Z2794 126),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z2031,Z3339⟩,⟨⟨Z347,Z4150,Z347,Z347⟩,Z1218,Z2242,Z3641⟩,⟨(R Z590 u11 11),(R u29 Z1452 29),(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨(R u32 Z797 32),(R u98 Z1827 98),Z2904,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4091,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),Z2080,Z3464⟩,⟨(R u1 Z415 1),(R (R Z1287 u93 93) u121 121),Z2294,Z3722⟩,⟨Z631,(R u32 Z1620 32),Z2653,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,(R u126 Z3003 126),Z3970⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4115 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1129,(R u98 Z2145 98),Z3542⟩,⟨Z492,(R u82 Z1332 82),(R u63 Z2385 63),Z3760⟩,⟨Z719,(R u98 Z1740 98),Z2692,Z3910⟩,⟨Z926,(R u98 Z1938 98),Z3117,Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4020,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63)⟩,⟨⟨Z332,(R Z4137 u112 112),Z332,Z332⟩,(R u32 Z1191 32),Z2224,Z3614⟩,⟨(R u75 Z555 75),(R u32 Z1412 32),Z2499,Z3810⟩,⟨Z784,Z1792,Z2859,Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4041 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u29 Z1025 29),Z2044,Z3390⟩,⟨⟨Z379,Z4156,Z379,Z379⟩,(R Z1230 u96 96),Z2253,Z3670⟩,⟨(R u75 Z595 75),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z814,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3489⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),(R Z2302 u61 61),Z3733⟩,⟨(R u29 Z637 29),(R u32 (R Z1629 u31 31) 32),Z2664,Z3895⟩,⟨(R u82 Z902 82),Z1905,Z3071,Z3974⟩⟩,⟨⟨⟨Z308,(R Z4119 u117 117),Z308,Z308⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3572⟩,⟨Z504,Z1343,(R u63 Z2394 63),Z3765⟩,⟨Z723,Z1751,Z2706,Z3914⟩,⟨Z937,(R u98 Z1948 98),(R Z3121 u123 123),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4025 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z982 18),Z2018,Z3318⟩,⟨⟨Z336,Z4142,Z336,Z336⟩,(R u32 Z1199 32),Z2229,Z3618⟩,⟨(R u75 Z559 75),Z1424,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3823⟩,⟨(R u32 Z789 32),Z1799,Z2878,Z3938⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4045 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u29 Z1043 29),(R Z2059 u112 112),Z3437⟩,⟨⟨Z400,(R Z4162 u121 121),Z400,Z400⟩,(R u29 Z1242 29),Z2265,Z3684⟩,⟨Z617,Z1500,Z2630,Z3860⟩,⟨Z830,Z1852,(R (R Z2934 u59 59) u61 61),(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z276,Z4106,Z276,Z276⟩,(R u82 Z1109 82),Z2117,Z3496⟩,⟨(R u75 (R u65 Z446 65) 75),(R u18 Z1305 18),Z2333,Z3739⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),Z2673,Z3899⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3091,(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z315,(R (R Z4124 u109 109) u112 112),Z315,Z315⟩,Z1156,Z2166,Z3578⟩,⟨(R u75 Z539 75),(R (R (R Z1367 u11 11) u31 31) u59 59),(R u63 Z2401 63),Z3789⟩,⟨(R Z748 u31 31),Z1765,(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨Z948,Z1959,(R u126 (R u125 Z3209 125) 126),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R Z1983 u55 55),(R u126 Z3220 126)⟩,⟨⟨Z320,(R Z4129 u109 109),Z320,Z320⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2195 u11 11) u59 59),Z3589⟩,⟨(R u75 Z545 75),(R u32 Z1399 32),Z2450,Z3799⟩,⟨(R u75 Z761 75),Z1777,(R Z2778 u62 62),Z3926⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z2026,Z3333⟩,⟨⟨Z344,(R Z4147 u121 121),Z344,Z344⟩,Z1212,Z2236,Z3635⟩,⟨Z581,Z1440,(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨(R u32 Z794 32),(R u34 Z1811 34),Z2897,Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4083 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1075 u93 93) u117 117),Z2070,Z3460⟩,⟨Z405,Z1259,Z2281,Z3718⟩,⟨Z625,(R u126 Z1546 126),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2969,Z3964⟩⟩,⟨⟨⟨Z289,(R Z4111 u121 121),Z289,Z289⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3536⟩,⟨Z472,(R u82 Z1325 82),(R u126 Z2374 126),Z3747⟩,⟨Z694,(R u98 Z1736 98),Z2682,Z3907⟩,⟨Z917,(R u98 Z1932 98),Z3111,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4013,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R Z2006 u111 111),(R u63 Z3269 63)⟩,⟨⟨Z329,(R Z4134 u112 112),Z329,Z329⟩,(R u32 Z1184 32),(R u75 Z2211 75),Z3595⟩,⟨(R u75 Z550 75),(R u32 Z1406 32),Z2459,Z3806⟩,⟨(R u32 Z780 32),Z1789,Z2795,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,(R u82 Z1011 82),Z2040,Z3341⟩,⟨⟨Z348,(R Z4153 u117 117),Z348,Z348⟩,Z1224,Z2245,Z3642⟩,⟨(R u75 Z592 75),(R u29 Z1453 29),(R u98 (R u82 Z2587 82) 98),Z3842⟩,⟨Z804,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4093 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),Z2083,Z3465⟩,⟨(R u1 Z423 1),Z1288,(R Z2297 u61 61),Z3724⟩,⟨(R u29 Z632 29),(R u32 Z1623 32),Z2654,Z3884⟩,⟨(R u18 Z890 18),Z1882,(R u126 Z3004 126),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,Z1130,(R u98 Z2148 98),Z3543⟩,⟨Z497,(R u82 Z1334 82),(R u63 Z2388 63),Z3762⟩,⟨Z720,(R u98 Z1742 98),Z2696,Z3911⟩,⟨Z934,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R u18 Z972 18),Z2011,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z333,(R (R Z4138 u112 112) u121 121),Z333,Z333⟩,Z1192,Z2226,Z3615⟩,⟨(R u75 Z556 75),(R u32 Z1413 32),Z2511,Z3813⟩,⟨(R u32 Z785 32),(R Z1794 u97 97),Z2871,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4042,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u29 Z1032 29),Z2047,Z3397⟩,⟨⟨Z382,(R Z4158 u117 117),Z382,Z382⟩,(R Z1234 u96 96),Z2257,Z3680⟩,⟨(R u75 Z597 75),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1838 98),(R Z2911 u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4103,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R (R Z2112 u97 97) u109 109),Z3491⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2329,Z3735⟩,⟨(R u29 Z638 29),(R u32 (R Z1630 u31 31) 32),Z2665,Z3896⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z3085,Z3975⟩⟩,⟨⟨⟨Z309,Z4120,Z309,Z309⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3574⟩,⟨(R Z506 u66 66),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3774⟩,⟨Z724,Z1752,Z2707,(R Z3915 u121 121)⟩,⟨Z938,(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),Z2019,Z3319⟩,⟨⟨Z340,(R Z4143 u117 117),Z340,Z340⟩,(R u32 Z1200 32),Z2230,Z3619⟩,⟨(R u75 Z560 75),Z1428,Z2541,Z3826⟩,⟨Z790,(R u34 Z1800 34),(R Z2880 u55 55),Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1046,(R Z2063 u112 112),Z3441⟩,⟨⟨Z401,Z4163,Z401,Z401⟩,(R u29 Z1247 29),Z2269,Z3686⟩,⟨Z618,(R u32 (R u29 Z1501 29) 32),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z277,Z4107,Z277,Z277⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3498⟩,⟨(R u75 (R u65 Z447 65) 75),(R u18 Z1306 18),Z2342,Z3741⟩,⟨(R (R Z667 u93 93) u109 109),(R u34 (R u1 Z1668 1) 34),Z2678,Z3900⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R Z3092 u59 59),Z3979⟩⟩,⟨⟨⟨Z316,(R Z4125 u109 109),Z316,Z316⟩,Z1161,Z2170,Z3579⟩,⟨(R u75 Z541 75),(R u75 Z1375 75),(R u63 Z2402 63),Z3791⟩,⟨(R (R Z749 u11 11) u31 31),Z1766,(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨Z950,Z1962,(R u126 (R u125 Z3210 125) 126),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R Z1984 u55 55),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z321,(R (R Z4130 u109 109) u121 121),Z321,Z321⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2196 u11 11) u59 59),Z3591⟩,⟨(R u75 Z546 75),(R u32 Z1400 32),Z2453,Z3800⟩,⟨(R (R Z774 u95 95) u111 111),Z1778,(R Z2779 u62 62),Z3928⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z4031 u121 121),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u82 Z1007 82),Z2028,Z3335⟩,⟨⟨Z345,(R Z4148 u121 121),Z345,Z345⟩,Z1214,Z2240,Z3637⟩,⟨Z585,(R Z1441 u96 96),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨Z795,(R u34 Z1813 34),Z2898,Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4085 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,Z2076,Z3462⟩,⟨Z406,Z1264,Z2283,Z3719⟩,⟨(R u29 Z628 29),(R u32 Z1617 32),Z2647,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,(R Z2990 u62 62),Z3967⟩⟩,⟨⟨⟨Z293,Z4112,Z293,Z293⟩,(R u82 Z1121 82),(R u34 Z2132 34),Z3539⟩,⟨(R Z483 u2 2),(R u82 Z1328 82),(R u126 Z2375 126),Z3756⟩,⟨Z695,(R u98 Z1737 98),Z2690,(R Z3908 u109 109)⟩,⟨Z922,(R u98 Z1936 98),Z3112,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63)⟩,⟨⟨Z330,(R Z4135 u112 112),Z330,Z330⟩,(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3596⟩,⟨(R u75 Z551 75),(R u32 Z1407 32),Z2460,Z3808⟩,⟨Z782,Z1790,(R u126 Z2799 126),Z3932⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,Z1021,Z2041,Z3384⟩,⟨⟨Z352,Z4154,Z352,Z352⟩,Z1227,Z2247,Z3644⟩,⟨(R u75 Z593 75),(R u29 Z1455 29),Z2594,Z3845⟩,⟨Z805,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4095,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1087 18),Z2088,Z3467⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),(R Z2299 u61 61),Z3726⟩,⟨Z633,(R u32 (R Z1627 u31 31) 32),Z2655,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u126 Z3010 126),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z305,Z4117,Z305,Z305⟩,Z1135,(R u98 Z2151 98),Z3546⟩,⟨Z498,Z1337,(R u63 Z2390 63),Z3763⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3912⟩,⟨Z935,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4023,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),Z2013,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z334,(R Z4139 u112 112),Z334,Z334⟩,(R u32 Z1196 32),Z2227,Z3616⟩,⟨(R u75 Z557 75),Z1418,Z2512,Z3816⟩,⟨Z786,(R Z1795 u97 97),Z2872,Z3936⟩⟩,⟨⟨⟨Z194,Z4043,Z194,Z194⟩,(R u29 Z1037 29),Z2053,Z3417⟩,⟨⟨Z388,(R (R Z4159 u117 117) u121 121),Z388,Z388⟩,Z1235,Z2258,Z3682⟩,⟨(R u75 Z600 75),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1839 98),Z2920,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z244,(R Z4104 u109 109),Z244,Z244⟩,(R u82 Z1103 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3493⟩,⟨(R u65 Z441 65),(R u18 Z1302 18),Z2330,Z3737⟩,⟨Z640,(R u32 (R Z1631 u31 31) 32),Z2670,Z3897⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3086,(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z310,(R Z4121 u121 121),Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3575⟩,⟨(R Z509 u66 66),(R (R (R Z1364 u11 11) u31 31) u59 59),(R u63 Z2398 63),Z3786⟩,⟨Z726,Z1763,(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z940,Z1955,(R Z3123 u128 128),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z2020,Z3325⟩,⟨⟨Z341,(R Z4144 u117 117),Z341,Z341⟩,(R u32 Z1202 32),Z2232,Z3620⟩,⟨(R u75 Z562 75),Z1429,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨(R u32 Z791 32),(R u34 Z1801 34),(R Z2881 u55 55),Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4047 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1052,Z2064,Z3452⟩,⟨⟨Z402,(R Z4165 u121 121),Z402,Z402⟩,(R u29 Z1248 29),(R Z2270 u112 112),Z3688⟩,⟨(R u29 Z621 29),(R u32 (R u29 Z1502 29) 32),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,(R (R Z2938 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z281,Z4108,Z281,Z281⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3500⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2344,Z3742⟩,⟨(R (R Z668 u93 93) u109 109),(R u34 (R u1 Z1669 1) 34),Z2679,Z3901⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R Z3093 u59 59),Z3981⟩⟩,⟨⟨⟨Z317,(R Z4126 u109 109),Z317,Z317⟩,Z1167,Z2172,Z3582⟩,⟨(R u75 Z542 75),(R (R Z1389 u95 95) u123 123),Z2446,Z3792⟩,⟨(R (R Z750 u11 11) u31 31),Z1768,Z2753,Z3921⟩,⟨Z951,Z1965,(R u126 (R u125 Z3211 125) 126),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
