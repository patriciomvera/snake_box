import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577756 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14765744282) (lf 128657491050586) (lf 141838208024582)) (node (lf 18144022421519) (lf 68727597867061) (lf 18144022421519) (lf 18144022421519)) (node (lf 16443154611) (lf 3522871) (lf 16443154611) (lf 16443154611)) (node (lf 5973352521) (lf 3391869) (lf 5973352521) (lf 5973352521))) (node (node (lf 13892837519) (lf 6375989279) (lf 13892837519) (lf 13892837519)) (node (lf 10805829789) (lf 1693419988130267192) (lf 10805829789) (lf 10805829789)) (node (lf 66524279136281) (lf 3490127) (lf 66524279136281) (lf 66524279136281)) (node (lf 43435743043599) (lf 86871887822876) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 100615985504407) (lf 7047274569) (lf 100615985504407) (lf 100615985504407)) (node (lf 15503646887) (lf 778303) (lf 15503646887) (lf 15503646887)) (node (lf 4094124061) (lf 3514795) (lf 4094124061) (lf 4094124061)) (node (lf 50033618214931) (lf 133051511095326) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 102815008792731) (lf 15906717868) (lf 102815008792731) (lf 102815008792731)) (node (lf 11611234445) (lf 3522847) (lf 11611234445) (lf 11611234445)) (node (lf 4228309023) (lf 3359091) (lf 4228309023) (lf 4228309023)) (node (lf 14497276054) (lf 1753174) (lf 14497276054) (lf 14497276054)))) (node (node (node (lf 4765048839) (lf 68725718605901) (lf 138553901154406) (lf 4765048839)) (node (lf 86441664369572614550798350) (lf 136355885498548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 30239992635415) (lf 3375425) (lf 30239992635415) (lf 30239992635415)) (node (lf 58829174317131) (lf 3383707) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 99516339658901) (lf 14765654176) (lf 99516339658901) (lf 99516339658901)) (node (lf 10805813401) (lf 2072701) (lf 10805813401) (lf 10805813401)) (node (lf 33539064487963) (lf 3408215) (lf 33539064487963) (lf 33539064487963)) (node (lf 12322848423038629232654) (lf 119857237147676) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 7969822186296669536392) (lf 59930565173323) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 3260675) (lf 15637881001) (lf 15637881001)) (node (lf 8389107765) (lf 3408231) (lf 8389107765) (lf 8389107765)) (node (lf 7852433491) (lf 1490998) (lf 7852433491) (lf 7852433491))) (node (node (lf 102265185861787) (lf 202317388120144) (lf 102265185861787) (lf 102265185861787)) (node (lf 11409866894) (lf 3260709) (lf 11409866894) (lf 11409866894)) (node (lf 466977) (lf 3342709) (lf 466977) (lf 466977)) (node (lf 66526426882073) (lf 1982578) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 5033287691) (lf 14832853149) (lf 5033287691) (lf 5033287691)) (node (lf 87971601793174) (lf 2039991) (lf 87971601793174) (lf 87971601793174)) (node (lf 11437260579116744491030) (lf 3178821) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 58829979607051) (lf 3506559) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 47832447000599) (lf 1892455) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482925) (lf 1711436585663037500) (lf 1482925) (lf 1482925)) (node (lf 11584834533905444192282) (lf 3539287) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1695886) (lf 100066161770526) (lf 1695886) (lf 1695886))) (node (node (lf 50029859676187) (lf 1630361895557480490) (lf 50029859676187) (lf 50029859676187)) (node (lf 163831125205002) (lf 3449251) (lf 163831125205002) (lf 163831125205002)) (node (lf 139100906021037) (lf 3391851) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232775721043) (lf 1523770) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 85837127663781805736280084) (lf 1666395641519816786) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 32439284441139) (lf 3211559) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834058006599) (lf 3424633) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354006220952) (lf 119860592590926) (lf 136354006220952) (lf 136354006220952)))) (node (node (node (lf 43432789794827) (lf 6376087631) (lf 43432789794827) (lf 43432789794827)) (node (lf 1318945) (lf 1892567) (lf 1318945) (lf 1318945)) (node (lf 1515577) (lf 3162439) (lf 1515577) (lf 1515577)) (node (lf 6241787981) (lf 1245208) (lf 6241787981) (lf 6241787981))) (node (node (lf 30238650327047) (lf 1612345298024710182) (lf 30238650327047) (lf 30238650327047)) (node (lf 161631833481222) (lf 139104597409980) (lf 161631833481222) (lf 161631833481222)) (node (lf 103366643761306) (lf 3490139) (lf 103366643761306) (lf 103366643761306)) (node (lf 1513254010252525640) (lf 117658348077086) (lf 1513254010252525640) (lf 1513254010252525640))) (node (node (lf 32437673615371) (lf 1941613) (lf 32437673615371) (lf 32437673615371)) (node (lf 129205167038635) (lf 3383707) (lf 129205167038635) (lf 129205167038635)) (node (lf 516151) (lf 3408241) (lf 516151) (lf 516151)) (node (lf 12617996333166656897094) (lf 128655343566906) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 8117414157133615939724) (lf 2007157) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11289920813158069854226) (lf 3162419) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 56630151012359) (lf 3539321) (lf 56630151012359) (lf 56630151012359)) (node (lf 12765570287955625000986) (lf 136353267253326) (lf 12765570287955625000986) (lf 12765570287955625000986))))) (node (node (node (node (lf 1543626759) (lf 1794202) (lf 136354072559706) (lf 1543626759)) (node (lf 17044242358287) (lf 13724918087124272185396) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058197) (lf 3391803) (lf 12685058197) (lf 12685058197)) (node (lf 7047094345) (lf 3416479) (lf 7047094345) (lf 7047094345))) (node (node (lf 1543675923) (lf 14765719760) (lf 1543675923) (lf 1543675923)) (node (lf 10805829785) (lf 1693419988130136120) (lf 10805829785) (lf 10805829785)) (node (lf 8120639541) (lf 3244369) (lf 8120639541) (lf 8120639541)) (node (lf 12322848423588720623686) (lf 100066027552796) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 118208171548823) (lf 1621361843598311496) (lf 118208171548823) (lf 118208171548823)) (node (lf 126456052383911) (lf 25636356158) (lf 126456052383911) (lf 126456052383911)) (node (lf 8389107771) (lf 3260771) (lf 8389107771) (lf 8389107771)) (node (lf 63227757748243) (lf 136350046027806) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 120407194837147) (lf 16913375404) (lf 120407194837147) (lf 120407194837147)) (node (lf 15906218155) (lf 3178789) (lf 15906218155) (lf 15906218155)) (node (lf 499769) (lf 3391859) (lf 499769) (lf 499769)) (node (lf 1777753) (lf 1785946) (lf 1777753) (lf 1777753)))) (node (node (node (lf 11342651529) (lf 68725718605853) (lf 136355146301546) (lf 11342651529)) (node (lf 86441664369572614550765582) (lf 2040051) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11437260579666835947558) (lf 3440961) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 58829979639883) (lf 3408255) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 12080873621) (lf 14497218720) (lf 12080873621) (lf 12080873621)) (node (lf 1319069) (lf 68727329366109) (lf 1319069) (lf 1319069)) (node (lf 11584834534455804051498) (lf 3424599) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1704143) (lf 126454307012636) (lf 1704143) (lf 1704143))) (node (node (lf 7969822190145161576584) (lf 1630362445917470794) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15637749897) (lf 3293443) (lf 15637749897) (lf 15637749897)) (node (lf 8389107741) (lf 3424615) (lf 8389107741) (lf 8389107741)) (node (lf 6241853525) (lf 113261912113206) (lf 6241853525) (lf 6241853525))) (node (node (lf 119857371906203) (lf 1990771) (lf 119857371906203) (lf 119857371906203)) (node (lf 1392782) (lf 3309861) (lf 1392782) (lf 1392782)) (node (lf 1441185969646010400) (lf 3252619) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 16711885015) (lf 2031736) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 2885902347) (lf 16980353181) (lf 2885902347) (lf 2885902347)) (node (lf 87971601793166) (lf 1990887) (lf 87971601793166) (lf 87971601793166)) (node (lf 12416639143) (lf 3227973) (lf 12416639143) (lf 12416639143)) (node (lf 12175256455500821782538) (lf 3539327) (lf 12175256455500821782538) (lf 12175256455500821782538))) (node (node (lf 30238650327059) (lf 1612345848116297798) (lf 30238650327059) (lf 30238650327059)) (node (lf 12081004712) (lf 1711436585662906428) (lf 12081004712) (lf 12081004712)) (node (lf 102816351084699) (lf 3359067) (lf 102816351084699) (lf 102816351084699)) (node (lf 1712209) (lf 102265185058846) (lf 1712209) (lf 1712209))) (node (node (lf 50031738724379) (lf 1933547) (lf 50031738724379) (lf 50031738724379)) (node (lf 163834346430474) (lf 3482023) (lf 163834346430474) (lf 163834346430474)) (node (lf 139100906021021) (lf 3457387) (lf 139100906021021) (lf 139100906021021)) (node (lf 48934106587207) (lf 113262180548666) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 121508719730843) (lf 1666395641519816754) (lf 121508719730843) (lf 121508719730843)) (node (lf 32439284424723) (lf 3162411) (lf 32439284424723) (lf 32439284424723)) (node (lf 56630687899719) (lf 3449251) (lf 56630687899719) (lf 56630687899719)) (node (lf 1794139) (lf 126457662455886) (lf 1794139) (lf 1794139)))) (node (node (node (lf 43432789794823) (lf 6376087583) (lf 43432789794823) (lf 43432789794823)) (node (lf 2214846493) (lf 1892535) (lf 2214846493) (lf 2214846493)) (node (lf 3825655861) (lf 3342667) (lf 3825655861) (lf 3825655861)) (node (lf 7315529805) (lf 119856968712216) (lf 7315529805) (lf 7315529805))) (node (node (lf 47830836371463) (lf 15571148966) (lf 47830836371463) (lf 47830836371463)) (node (lf 161635054706694) (lf 139104597278908) (lf 161635054706694) (lf 161635054706694)) (node (lf 102816283967642) (lf 3244381) (lf 102816283967642) (lf 102816283967642)) (node (lf 1712335) (lf 119857371365406) (lf 1712335) (lf 1712335))) (node (node (lf 50029859659787) (lf 8389501035) (lf 50029859659787) (lf 50029859659787)) (node (lf 15772115115) (lf 3277083) (lf 15772115115) (lf 15772115115)) (node (lf 516127) (lf 3441009) (lf 516127) (lf 516127)) (node (lf 12617996333166656897046) (lf 136351925076026) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 1302559) (lf 68727597867123) (lf 1302559) (lf 1302559)) (node (lf 133053122248883) (lf 3359031) (lf 133053122248883) (lf 133053122248883)) (node (lf 12027664488512367419398) (lf 3187075) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 12765570287955624935450) (lf 138552290541646) (lf 12765570287955624935450) (lf 12765570287955624935450))))) (node (node (node (node (lf 2617368583) (lf 1810525) (lf 138553095848026) (lf 2617368583)) (node (lf 52228882915351) (lf 13724936101522781667380) (lf 52228882915351) (lf 52228882915351)) (node (lf 16443220149) (lf 3522875) (lf 16443220149) (lf 16443220149)) (node (lf 7047159881) (lf 3441021) (lf 7047159881) (lf 7047159881))) (node (node (lf 5570224147) (lf 120960776274080) (lf 5570224147) (lf 5570224147)) (node (lf 10805829785) (lf 1693419987324829752) (lf 10805829785) (lf 10805829785)) (node (lf 8120639513) (lf 3342675) (lf 8120639513) (lf 8120639513)) (node (lf 12322848423588720623630) (lf 102265050841116) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 118209782210711) (lf 16644907176) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416524455) (lf 3162371) (lf 12416524455) (lf 12416524455)) (node (lf 68723570860085) (lf 3309923) (lf 68723570860085) (lf 68723570860085)) (node (lf 12470404365078758055954) (lf 138549069316126) (lf 12470404365078758055954) (lf 12470404365078758055954))) (node (node (lf 120409073885339) (lf 893033) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906349229) (lf 3195173) (lf 15906349229) (lf 15906349229)) (node (lf 4094107681) (lf 3424627) (lf 4094107681) (lf 4094107681)) (node (lf 66526426882133) (lf 1884262) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 1812062219) (lf 12839352759550854397980) (lf 138554169589866) (lf 1812062219)) (node (lf 86441664369572064459407374) (lf 2040039) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11437260579666835947542) (lf 3522881) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 50033081278475) (lf 3441023) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 1237015) (lf 63229100089443) (lf 1237015) (lf 1237015)) (node (lf 2392116) (lf 68727329235005) (lf 2392116) (lf 2392116)) (node (lf 11584834534455804051482) (lf 3473751) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13960339598) (lf 128653330300956) (lf 13960339598) (lf 13960339598))) (node (node (lf 1269787) (lf 1630362445917470762) (lf 1269787) (lf 1269787)) (node (lf 1400875) (lf 3326211) (lf 1400875) (lf 1400875)) (node (lf 103916399665309) (lf 3457383) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852499029) (lf 119858981978166) (lf 7852499029) (lf 7852499029))) (node (node (lf 119859250954395) (lf 64329148555347) (lf 119859250954395) (lf 119859250954395)) (node (lf 1360014) (lf 3326245) (lf 1360014) (lf 1360014)) (node (lf 630857) (lf 3375481) (lf 630857) (lf 630857)) (node (lf 14564384921) (lf 2064508) (lf 14564384921) (lf 14564384921)))) (node (node (node (lf 5033517067) (lf 138553297944732) (lf 5033517067) (lf 5033517067)) (node (lf 87971601760398) (lf 1990871) (lf 87971601760398) (lf 87971601760398)) (node (lf 12282388631) (lf 3293509) (lf 12282388631) (lf 12282388631)) (node (lf 12175328513094859710474) (lf 85772107743256) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 47830836371475) (lf 1612345848116297766) (lf 47830836371475) (lf 47830836371475)) (node (lf 1368103) (lf 1711436585126035516) (lf 1368103) (lf 1368103)) (node (lf 103366643826858) (lf 3391835) (lf 103366643826858) (lf 103366643826858)) (node (lf 5436465229) (lf 1294366) (lf 5436465229) (lf 5436465229))) (node (node (lf 32437673615379) (lf 15839617194) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550774955) (lf 3514795) (lf 12550774955) (lf 12550774955)) (node (lf 139100905971869) (lf 3285391) (lf 139100905971869) (lf 139100905971869)) (node (lf 48934106587159) (lf 119859250413626) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 121508719730837) (lf 1666395641519685682) (lf 121508719730837) (lf 121508719730837)) (node (lf 63225878470707) (lf 3244331) (lf 63225878470707) (lf 63225878470707)) (node (lf 56630687948871) (lf 3473785) (lf 56630687948871) (lf 56630687948871)) (node (lf 51133398278219) (lf 128656685744206) (lf 51133398278219) (lf 51133398278219)))) (node (node (node (lf 1302671) (lf 6376054863) (lf 1302671) (lf 1302671)) (node (lf 2214846489) (lf 1761463) (lf 2214846489) (lf 2214846489)) (node (lf 3825655833) (lf 3440975) (lf 3825655833) (lf 3825655833)) (node (lf 7315628109) (lf 126454038577176) (lf 7315628109) (lf 7315628109))) (node (node (lf 47832447049751) (lf 1908841) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282306727) (lf 139104060407996) (lf 12282306727) (lf 12282306727)) (node (lf 1548349) (lf 3342685) (lf 1548349) (lf 1548349)) (node (lf 50033618231379) (lf 126454441230366) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 50031738740763) (lf 8389501005) (lf 50031738740763) (lf 50031738740763)) (node (lf 128655344107691) (lf 3490077) (lf 128655344107691) (lf 128655344107691)) (node (lf 4228341815) (lf 3457393) (lf 4228341815) (lf 4228341815)) (node (lf 12617996333166656798742) (lf 138550948364346) (lf 12617996333166656798742) (lf 12617996333166656798742))) (node (node (lf 18144022454295) (lf 66528306159669) (lf 18144022454295) (lf 18144022454295)) (node (lf 7852204085) (lf 3408183) (lf 7852204085) (lf 7852204085)) (node (lf 5973286983) (lf 3219847) (lf 5973286983) (lf 5973286983)) (node (lf 12765570287405265141786) (lf 119861129461846) (lf 12765570287405265141786) (lf 12765570287405265141786))))) (node (node (node (node (lf 2617434119) (lf 68725718605909) (lf 136354877866086) (lf 2617434119)) (node (lf 86441664369572614550798358) (lf 13724936103172250435636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1499191) (lf 3350935) (lf 1499191) (lf 1499191)) (node (lf 50033081294923) (lf 3359103) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 5570256915) (lf 14765719712) (lf 5570256915) (lf 5570256915)) (node (lf 1319071) (lf 1121530463204868280) (lf 1319071) (lf 1319071)) (node (lf 1531963) (lf 3359063) (lf 1531963) (lf 1531963)) (node (lf 12322848423588720590862) (lf 1277980) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 117659959279767) (lf 1925227) (lf 117659959279767) (lf 117659959279767)) (node (lf 15637749927) (lf 3187075) (lf 15637749927) (lf 15637749927)) (node (lf 68723570860061) (lf 3342691) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820755) (lf 102266795671606) (lf 6241820755) (lf 6241820755))) (node (node (lf 120409073901723) (lf 860241) (lf 120409073901723) (lf 120409073901723)) (node (lf 1392806) (lf 3227941) (lf 1392806) (lf 1392806)) (node (lf 499745) (lf 3277173) (lf 499745) (lf 499745)) (node (lf 66526426882121) (lf 1917034) (lf 66526426882121) (lf 66526426882121)))) (node (node (node (lf 2885804043) (lf 16980353243) (lf 138555109113976) (lf 2885804043)) (node (lf 720663361889681550) (lf 2040023) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11437260579666835849238) (lf 3547567) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 58829174300683) (lf 3473791) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 30238650343447) (lf 194621209395299) (lf 30238650343447) (lf 30238650343447)) (node (lf 1417385) (lf 1711436585663037532) (lf 1417385) (lf 1417385)) (node (lf 11584834534455803985946) (lf 3490135) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 13960339598) (lf 138548935098396) (lf 13960339598) (lf 13960339598))) (node (node (lf 32437673631771) (lf 1630362445917274154) (lf 32437673631771) (lf 32437673631771)) (node (lf 58827831861259) (lf 3350935) (lf 58827831861259) (lf 58827831861259)) (node (lf 139100906021045) (lf 3342697) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761367) (lf 126456051843126) (lf 1761367) (lf 1761367))) (node (node (lf 119859250970779) (lf 64329148555315) (lf 119859250970779) (lf 119859250970779)) (node (lf 1466419) (lf 3162407) (lf 1466419) (lf 1466419)) (node (lf 178126521466952) (lf 3408249) (lf 178126521466952) (lf 178126521466952)) (node (lf 16711884953) (lf 117661569302606) (lf 16711884953) (lf 16711884953)))) (node (node (node (lf 1171471) (lf 6376087639) (lf 1171471) (lf 1171471)) (node (lf 87421510402190) (lf 1990839) (lf 87421510402190) (lf 87421510402190)) (node (lf 828762948696850582) (lf 3342661) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241755211) (lf 102264782405656) (lf 6241755211) (lf 6241755211))) (node (node (lf 47832446984211) (lf 1612345848116068390) (lf 47832446984211) (lf 47832446984211)) (node (lf 56628540137479) (lf 139104597410012) (lf 56628540137479) (lf 56628540137479)) (node (lf 103366643826842) (lf 3473755) (lf 103366643826842) (lf 103366643826842)) (node (lf 5436465225) (lf 113260301500446) (lf 5436465225) (lf 5436465225))) (node (node (lf 50029859659795) (lf 1925290) (lf 50029859659795) (lf 50029859659795)) (node (lf 15772000427) (lf 3547567) (lf 15772000427) (lf 15772000427)) (node (lf 516155) (lf 3375473) (lf 516155) (lf 516155)) (node (lf 52232775721031) (lf 126456320278586) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 8117414157133615939732) (lf 1666395090623021106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 63225878437907) (lf 3309867) (lf 63225878437907) (lf 63225878437907)) (node (lf 47834057990151) (lf 3506553) (lf 47834057990151) (lf 47834057990151)) (node (lf 12765570287955625001034) (lf 133054732320846) (lf 12765570287955625001034) (lf 12765570287955625001034)))) (node (node (node (lf 1695887) (lf 6376054815) (lf 1695887) (lf 1695887)) (node (lf 2214830105) (lf 1693419988130267224) (lf 2214830105) (lf 2214830105)) (node (lf 8120639543) (lf 3457359) (lf 8120639543) (lf 8120639543)) (node (lf 1695823) (lf 128653061865496) (lf 1695823) (lf 1695823))) (node (node (lf 47832446984199) (lf 8121032807) (lf 47832446984199) (lf 47832446984199)) (node (lf 15503532199) (lf 1139544861982818492) (lf 15503532199) (lf 15503532199)) (node (lf 4094124085) (lf 3318163) (lf 4094124085) (lf 4094124085)) (node (lf 63228026216531) (lf 128653464518686) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 85232590831888008332066826) (lf 16913375466) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992683) (lf 3490079) (lf 12684992683) (lf 12684992683)) (node (lf 4228341791) (lf 3482023) (lf 4228341791) (lf 4228341791)) (node (lf 12617996332616565440534) (lf 1687630) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 18144022454287) (lf 68727597867093) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685058227) (lf 3424567) (lf 12685058227) (lf 12685058227)) (node (lf 7047028807) (lf 3375485) (lf 7047028807) (lf 7047028807)) (node (lf 1802459) (lf 126458467762266) (lf 1802459) (lf 1802459))))))
set_option maxRecDepth 65536 in
private def p2577756 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10460ad805d010d 0xdc2186c2d70619 0xc2e185841386e6 0xd6e1b8837306b5) (w 0xf5a1b8c23f053d 0xb0a20ac3ff00ba 0xb7c16a84178722 0xb641c382c28833)) (q (w 0xe1a20ec36d0837 0xb4c1a6441f8712 0x107c1b642398472 0x107e20e8370869b) (w 0xe1e1c3838906ad 0xb821bbc2d506ed 0xb5c1c942e185ae 0x8407544218586))) (q (q (w 0x109602e80888847 0xbe2213c0a70129 0x2b407c82e306f6 0x37c07182b881f3) (w 0xc4e1b5831285f3 0xcee106816f0676 0x24a214c0430129 0xb641bf442b8042)) (q (w 0xc7e1af831e85b3 0xc82153c1ef054d 0xb4417f43218682 0xbfe10b83ba85a3) (w 0xc0a199c3890665 0x1941f1442d8706 0xccc1bf442f87a2 0x5bc16783168667)))) (q (q (q (w 0xe34161443185da 0x10862108300871b 0xff2219c02107e1 0xbea21ac219043a) (w 0xddc15142fb8712 0xc2e18582a286ef 0xcaa17dc2fb0611 0xe24193432b86e6)) (q (w 0xcba1c4c36d064f 0xcac18e437786ee 0x10de1c18380863b 0xbb216ac2d505bd) (w 0xf8a167c0ad059e 0x5641e442df80ce 0xcd61c1833485db 0x1d401543298652))) (q (q (w 0xbfc1dc402b8206 0x87c10d83fc80eb 0x87c1f0407580ea 0x6fc1ff4103876a) (w 0x50c0a083ae85ff 0xf5c0a083aa875f 0x8de11f82368757 0xee61e1822107f1)) (q (w 0x22a1c8c3410721 0xb4c1ae408b8832 0x9a41ad82a485a7 0xd761b9836486b7) (w 0xad2089c11301d9 0xb641b0436584b6 0x3d40a382730566 0xd861b682a485b3))))) (q (q (q (q (w 0xd6e12d823f06b5 0xb8c21cc37b0589 0xf0a21dc0ad0002 0xe0c1b1443d84f6) (w 0xd8c1c18348887f 0xd8e21e83c48693 0xb1616382c50001 0x9d2163c43706b1)) (q (w 0x96c157435984f6 0x110612d824a887b 0x110e16080f50261 0xaca16bc2d70609) (w 0x8fc152430584f6 0x9e409e82ba888b 0x112608f83ea888f 0xbee0b582fb0219))) (q (q (w 0x4b21a9c35f06a5 0xe0c1a8435f81ea 0x112e16b812a86a3 0xfea226c0b50475) (w 0x8f4226444f84f6 0xd2e1b9834a889b 0x8a21b9c0210359 0xd4c12744518142)) (q (w 0xdce0dd8372849f 0x5bc00084390621 0x3c4079843a8623 0xf8c10c83de81e7) (w 0xfc410b83ee8873 0x8741f04453886a 0x10c4056445587be 0xb0c1a682a28863)))) (q (q (q (w 0x115e19a838a869b 0xc4222cc2c303ee 0x5aa22dc187031a 0xc4c191430b8616) (w 0xc420dcc1b902de 0x21a189c1c1037a 0xc6a191c15f009e 0x40ca82cd060e)) (q (w 0x28e0518094832b 0x432175c2eb0159 0x106404344218842 0x11161b684448833) (w 0xcba22ec23f0465 0x7741c8c2c30722 0x11861c582c288bf 0xe041c1836f06e1))) (q (q (w 0xe041c1838a88c7 0xc5c0b743818586 0xe2e04c8090862f 0x117a197c341065d) (w 0xe4a22fc03d02c2 0x4c6161813105ae 0x9a2180c30f0601 0xe3c161430f8366)) (q (w 0x21e01e8086871f 0xaba1c3c3870585 0x1182163c269058e 0x4bc181c3030706) (w 0x5be18a816e8707 0x43218ac3410671 0xc0c0964339807a 0xb0c22b81f88607)))))) (q (q (q (q (q (w 0x11960ba81a288af 0x21a208c21b0821 0xb2c000408782c2 0xb3616680008597) (w 0x2b2000c2c90001 0xb9405642c985c6 0xb9617380ac85c7 0xb0a056c2e90159)) (q (w 0xd0416e42c38726 0xb9e1bd831885bb 0xbca174c37b05dd 0xdf417142ef86f6) (w 0xb961b582e485c7 0x2179c3550685 0xd54056400186aa 0xb2e19f82ca815b))) (q (q (w 0xb320b7c33f02dd 0x87c04342cd860e 0x87e10f845e810f 0x5be0f381e502dd) (w 0x7f40ef80830351 0xe3c19a832b063e 0x1192183c461071a 0x58c15043198316)) (q (w 0x106c21b836d0562 0x106c222431f88c2 0xa8c1c481da8657 0xc7618e81a8867f) (w 0x982194c32903f9 0xc42072c2bb01ca 0x9a21a0c17702e2 0xb40474343870e)))) (q (q (q (w 0xd56186816a811f 0xaba19fc031067d 0x10dc0fb82710492 0xdae12c82528493) (w 0x94c12b80e304c5 0xcfe090833e86f7 0xdf60bb817108b5 0x10a2196c3530659)) (q (w 0xb404a4387814a 0xe4e12e84308713 0x7e2072c0e5056d 0xa220fcc0510416) (w 0x41615b82bd020a 0xa1215bc18b08b1 0xa1614f82a501fa 0x68e0cc81970345))) (q (q (w 0x92e0ce81970495 0x10f21a7c2cf069d 0x3fc07d442984f6 0xa8207fc13b0272) (w 0x9fc1c9413984ca 0x9fe15a82b30502 0x7621c9c03b08b5 0x364131443d82ea)) (q (w 0x9a206cc25704a6 0x5aa129c1b504ba 0x34a131c34d088e 0x5aa172c2e505ea) (w 0x3ec09a42f58286 0xb2417780d0888b 0x10f60df843c85df 0x107415243918722))))) (q (q (q (q (w 0x10760678250854b 0x762223c1bf03b5 0xdfc13f4459837e 0x117e050809084ff) (w 0x5aa232c0db0275 0xaca233c1230292 0x11a60a4816b01fa 0xaf2235c0670405)) (q (w 0x440ca415382a6 0x65605080928023 0xd8215ec01d0125 0xc7421e4361864e) (w 0xca421e431d82ea 0x6ec1144329837e 0x3a605a80e8887b 0xbea138c34904e1))) (q (q (w 0xbee0a082c1023a 0x9d21a4c4130541 0x3d40854275887e 0x3c40a2812a8827) (w 0x3d417d414582ba 0x6bc0dd845282bb 0x1d421a82170866 0x8b4139407588a6)) (q (w 0x50c22582c2835f 0xbde16582f685f7 0x8fc1a440d181a2 0x56c1da4349870a) (w 0xcde11c833682b7 0xae20a8c1510889 0x38c13042b984c2 0xe1600e80ea81c7)))) (q (q (q (w 0xbb2219c0410145 0x44e0ad801d0226 0x89a21ac29d05d9 0x61c1894215842a) (w 0x36c12b4445831a 0x114e0f182268897 0x62c0fd446d840a 0x11c6032820088df)) (q (w 0xd0a138c2710465 0x7a419f434384b6 0x6ec00f81ac867f 0x8b411c838e835b) (w 0xe640f483ea8473 0x31e06380ec88e7 0x62c116833703f9 0x112c1f343378582))) (q (q (w 0x6fc0ba833708eb 0xa5c06083e907ca 0x5641b983df0792 0x13416f843507c2) (w 0xcde04b80c1816a 0xf8203ac1cf00e9 0x85c2234045808a 0xc6610c8318886b)) (q (w 0x10920fcc21b03f1 0x8641c844258436 0x57604f815c8723 0xbea194c2190651) (w 0x88418342fb82ae 0x57e0af8424860f 0xada10bc21708b1 0x87418e42b78432))))))) (q (q (q (q (q (q (w 0x8d61168234863b 0x10221a3c347045d 0x2e2212c3fb02ea 0xd3c12140b985e2) (w 0xbc600e84268487 0xaca1a7c18b04a1 0xa820fcc1f90666 0x52c1b24333847e)) (q (w 0x111e14482b8884f 0xeda1c0c3810609 0x3d4086445982ea 0x4de0a7813688ef) (w 0x11e620b83210351 0xea602e804f0751 0xe82209c1570825 0xe3a23dc05300ba))) (q (q (w 0xf4087447d82ae 0xc0e0ab830288ff 0x7e207ec0fd05d5 0x69a0fcc14b0416) (w 0x1c05d448182ea 0x4e609c82b0800f 0x2ee16482e90175 0xb12241c3530499)) (q (w 0x13404b448580b2 0x12261028222890f 0xa1a245c0390589 0xba416441c98392) (w 0xba60ab835e850f 0x122a02ac0550909 0x72413b40338066 0x8b413b41c984e6)))) (q (q (q (w 0x121602082f086bf 0x84c15d82790665 0x122e08f816a8577 0xdb40b582ad0545) (w 0x123608d82c882d7 0xc4205ec0bd01d9 0x1741e3448f80ae 0xa40aa80768923)) (q (w 0x124e07a830282ab 0x9da24ac00f0595 0xb1a24bc0f5037e 0x6440fe42c784b6) (w 0x174202419180b6 0x55c152440587ba 0xf941f583d1047e 0x12660218398854b))) (q (q (w 0x4ba096c1570259 0x55c095412f82ae 0x87610e84808257 0x4c20c8c21b0321) (w 0x55c1c1413182ae 0x11e610c84788707 0x11da23fc16108fd 0x58419c447782ae)) (q (w 0x86610c846e8673 0x922237c22d07c9 0xef2124c335087e 0x5d41ff445988b2) (w 0x4b2240c1dd086a 0x12760a3849b809e 0x28a24fc1250731 0xa741f044a1803a))))) (q (q (q (q (w 0xae01580488947 0x1252024c061074d 0xd7a24ac2eb0006 0xc24131435f837e) (w 0x28404a42638836 0x7440eb8270894b 0xef411083f283a3 0xf1411083fa83af)) (q (w 0xed410d83e284e3 0x129e14e81028437 0xfd2254c22107ed 0xf02255c3bf0442) (w 0xb4c18743c18952 0x78c1b883750356 0x7fa169c23f04b6 0x9ec1694371841e))) (q (q (w 0xfac1f383e507d2 0xa5c1b8837b07da 0x127c239835a85a7 0xf841f583e707ca) (w 0x89c0d980a507da 0xdec25382d30446 0x74423142d386e2 0x96c157823f045a)) (q (w 0xf9c1f283e904f6 0xdec1f683e107d6 0xb4c102829706e2 0xa4414e8455053a) (w 0x74403a83e083a3 0x45409d4075853a 0xf4c11083b28277 0x1d614d807483a3)))) (q (q (q (w 0x1d41d882210795 0x86a169c11f0443 0xa3c1dc435b83fe 0x10a2169c2d306eb) (w 0x9ec14c81d70692 0x12ac1078271040a 0xb4c1e0837506b6 0x51c04283a08693)) (q (w 0x36c0e884770886 0xabc12c8255019a 0xc0416b84370566 0x8fc150837906de) (w 0x81413d829903ae 0x9c411083c10422 0xd6c1698349041e 0xfaa042c1ab06ea))) (q (q (w 0xa54042414783d6 0x9ec11f82c6810b 0xfa41f583e507ce 0xa3c14c837b07da) (w 0x6cc1ad820f040a 0x86c0818295010a 0x2140538228810b 0x6ae03a83c88207)) (q (w 0x9ec0a5809f0615 0xb041f483ed074e 0xa54108820f03c6 0x7b41cc81470242) (w 0x40e08181ab0872 0x57424c41ab8446 0xf441d383c9005a 0x7841f4820305be)))))) (q (q (q (q (q (w 0xa540f9808500ea 0x10e408181ab0422 0xdcc042410388aa 0x2d420941038206) (w 0x6ae052822682bb 0x74608181bb0871 0x8b41e882d9074d 0x19c031827b040a)) (q (w 0xfa40ff83e50792 0x1d41f583e70406 0xa6414a81d1010a 0xa3c0e8837107da) (w 0xdec08181bb08aa 0x7b402181e080cf 0x19c1b884388087 0xbd2033c1030376))) (q (q (w 0x19c230407582ae 0x31e0638244810b 0x4d2081c3350109 0x19c22b407380e6) (w 0x75e03381d883a3 0x232044c0670111 0x19c0fd408d80ce 0x7ae03381f683b3)) (q (w 0x77a0eec06703b9 0x19c0ed41df80ce 0x7ce03381fc83b7 0x69a0d2c0670349) (w 0x19c0d441a780ce 0x22e033808a8353 0x10820fbc0670645 0x19c20d41fb80ce)))) (q (q (q (w 0x83e033834c83fb 0xb0a10dc067063d 0x19c1c6422180ce 0x9560338416848b) (w 0xcfa138c067071d 0x19c09842b380ce 0xb0603384188263 0xbea0d1c0670345)) (q (w 0x19c1a142c380ce 0x8e60338238858f 0xe02169c067083d 0x19c18142d980ce) (w 0xbee033847c85eb 0x124a181c0670705 0x19c195430b80ce 0xc8e0338480863f))) (q (q (w 0x922152c0670549 0x19c131424980ce 0x98e19781dc80cf 0xc42195c04f0111) (w 0x117a0e3c1c7004e 0xb84110433f80c2 0x9fa1a1c08d05c3 0x9fe0ab814303fa)) (q (w 0xc0a1a4c4370109 0x6fc0e8434d8286 0xdd60df81f286b7 0xc741948017090d) (w 0x84c0558226863b 0xe06102821886f3 0xe0e10980a1044d 0x77a1c6c28f07c1))))) (q (q (q (q (w 0x5cc119438f837e 0xf0607a81fa8773 0xac21e5c32f04a9 0x56c04244178692) (w 0x9d613a80848833 0x81c0f98191091d 0x5dc0b883350412 0x62c1838085056e)) (q (w 0x6840ef4171837e 0x8820c8c1f3011a 0x93c13841a186aa 0xc1e1a98270849f) (w 0x95219ac25b082d 0x62c12743558642 0xad61a482b4849f 0xb040448495025d))) (q (q (w 0x214216825505aa 0xd5418c412f82ae 0x6dc0da83168633 0xd560a083028693) (w 0xcb41a7441780a6 0x5d41318254865b 0xad60a182b484c7 0x94218ec18b0639)) (q (w 0x47c1ed4251860e 0x106e0b48476860f 0xa0a098c0f50261 0x50c15a82b1039a) (w 0xb22141c1fd06fe 0x20c019812d027e 0x7ec02a848c8067 0xb5c07980330582)))) (q (q (q (w 0x5841da40338442 0x84c054822881e7 0xfcc1af83ee82c3 0xfbe1f883f707ea) (w 0x57a1c7c175071d 0x6ec1ef42e185c2 0xfd623482c88377 0x3ce03d80f30685)) (q (w 0xed21a1c03103b9 0xed21fbc3df06e6 0x1ec0ad441f803a 0xa740f843f787ee) (w 0x984058815083e3 0x84c22840e381c6 0x9860ab832a82a3 0xad2060c0c102b5))) (q (q (w 0x38c12f42b582ae 0x97e08f83b081c7 0xedc1f8805d07a5 0xec612f83c28657) (w 0xf72183c307078d 0xebe1d783a50296 0x75a03bc06f00ed 0x4c17243c782ea)) (q (w 0xcea1f8c12d0256 0x62c0d2433b833a 0x5d4116845c8843 0x14423d83a48853) (w 0xe9a028c3a907aa 0x4741cd43a58136 0xea624883cc8737 0xffa12cc259061d)))))))) (q (q (q (q (q (q (q (w 0x100c20083fd0852 0xf360928394861f 0xff61ec822d07ad 0x7ca200c3210351) (w 0xefa21cc1bf00ba 0xeee1de83bb06be 0x5aa0efc3cb03bd 0x5ae1988327061a)) (q (w 0xaf2198c15707a1 0xda414140a7814e 0xb0c167826f0507 0xd4c12d8145049a) (w 0xcd411082d705f6 0xa0a0a2c1570286 0x432126c157059e 0x3c403a82f500fa))) (q (q (w 0x884180830d0236 0x832137c14302ae 0x3d4174849d00ba 0xb5c167824d067a) (w 0x6640a181570442 0xf820ccc26f056a 0x9b40eb820d8532 0xc0ee41d7865e)) (q (w 0x64c0e282cb034e 0x9dc22081f5004e 0x614120840703ae 0xcbc190831702fe) (w 0x10fc17d835304aa 0x50c19a81cd010a 0x33c12d82b502ae 0x9e192831b07b6)))) (q (q (q (w 0x5b4125822d0485 0xbec1a98267004e 0x96c12682cf056a 0xfe2013c2eb07b6) (w 0x6641a483c30846 0x3d41748027058e 0x514167824d019a 0xcd40e6822105ae)) (q (w 0x96c15a81570286 0xe2a013c3db0816 0xbd41e1802d009a 0x3c41378075021a) (w 0xc0418680270236 0xf6c0a181570442 0xf0c0668384804f 0xb0401281f2819f))) (q (q (w 0x3c612a831500ae 0xd0a0a2c3010441 0xd40c8416d83d2 0x4a40fd417f8382) (w 0xfa2094c2c10342 0x84c1134185852a 0x64e0b482a08323 0xfa20a2c145021d)) (q (w 0xa2c1f441998526 0xbe0178398838b 0xf9a0e6c3a50769 0x50c09640d981b2) (w 0x15c0bf41d780ba 0x5fe1be81a480af 0x69607a811b07e1 0x3d4026808f03f5))))) (q (q (q (q (w 0xfa2047c1570262 0x9ac1444157852e 0x3ee13580fa83bb 0x111a082c26b0209) (w 0x9ac071424384d6 0x92e13583ee81c7 0xd3a07fc26b01fd 0x11bc128424d845a)) (q (w 0x9460668299030a 0xb7c1ef818b070a 0x5641b9844b07ce 0x3fa133c29d0792) (w 0x41c133818b04a2 0x9460ac837307be 0x614128846b07c5 0xa741e4425188ea))) (q (q (w 0x120a128c25104cf 0xf5a135c271045a 0x1e2136c3d90472 0x8fc11a407980de) (w 0xc1419d82b0846b 0x33c095426f84f6 0xe9c04f8398819f 0x11fc20983b2813f)) (q (w 0x434003810a8507 0x4360c183b8800f 0x59406680e90215 0x91416882e90262) (w 0x3a607a8085085a 0xf22085c27b0565 0x62c1ef41838892 0x13416f837507ce)))) (q (q (q (w 0xcdc04b81030513 0x2d40a283c88207 0xf840818183005a 0xdcc076844b05da) (w 0xa6c1468103803a 0xd6c1568274828b 0x9d607a81bf0616 0x11c212dc25b04d5)) (q (w 0x8440ff426b8422 0x76a034c0690517 0x5fc0d3429386c2 0x39e09980e682ff) (w 0xe62099c1410935 0x24a04ec3b5013a 0x11ac0ad41a7802e 0xc741f142958662))) (q (q (w 0x112c23983e7052a 0xf840ab83f7014a 0xa6c14883e5053a 0x45a14ac15b0662) (w 0xa5404880c101ce 0xcb2060c33102b6 0xf9c1f18323045a 0x1141f284730406)) (q (w 0xfdc232813b019a 0x10401683310536 0x454148815702b6 0x62c1f340e78182) (w 0xf94239844b0652 0x39c02682df008a 0x30402081570522 0xcc40ad83f70536)))))) (q (q (q (q (q (w 0x1060ac83c90226 0x7cc00681a30621 0x79422d847903d6 0x3602081bf03ce) (w 0xb2a022c0410441 0xce408880fd016e 0x5fa060c041007a 0x6cc02082550642)) (q (w 0x226020808881cf 0x43a046c0410119 0x10408840fd8082 0x22e020808a821f) (w 0x7f2088c04103f5 0x10410741138082 0x45e020821a822b 0x21209dc0410489))) (q (q (w 0x10412a40858082 0x56e020827082b3 0xb020bfc041056d 0x1041c841eb8082) (w 0x7f6020846683f7 0xb4a107c0410471 0x10416c421b8082 0x8e6020831e8443)) (q (w 0x742033c04100cd 0x1041ad41d18082 0xce0208032848b 0x5c212ac04104c5) (w 0x10412741718082 0x98e0208318849f 0xb820d0c0410341 0x1041fa42718082)))) (q (q (q (w 0x5ae020816a852b 0x4a2078c04101e1 0x10402b41298082 0xa5e020848a80af) (w 0x77a12dc04104b5 0x1041e041df8082 0x3a602080e8855b 0x1a136c04104d9)) (q (w 0x10413a40078082 0x14603d80508083 0x40a0f8c29103e1 0x13c181410384a2) (w 0x2be05780c284eb 0x562068c0d1069d 0x76e0ed82b3865e 0x4b20c7c18f0839))) (q (q (w 0xb92009c12b0026 0xa34063412b801e 0x26415e40c78476 0xf404b83b4825b) (w 0xc040224097805a 0x25c0268130856b 0x33405a82b5021e 0xf240cc80c701ea)) (q (w 0xf420f409787a2 0xad42248476821f 0x25c1e8810f051a 0xf2204bc20d020e) (w 0x25e0cc80970536 0xf84087c2050489 0x36c071829902a6 0x49c21780970536))))) (q (q (q (q (w 0x25c0cc8137009a 0x38c1b8806a81c7 0xa3409b81990206 0xae2035c0970536) (w 0x53c06d806b0202 0x11ca035c0970162 0x90c07281e30056 0x324065803d0526)) (q (w 0x8ec1da8047047a 0xf2422580bf0206 0x2cc0ee83e107d6 0x77422481bf05f2) (w 0x25c14c819907c2 0x1ac14d83c907c6 0x7aa015c371051a 0xe9414c83e1007a))) (q (q (w 0x80c026806500d7 0x11ac1da829b0792 0x5fc06c40b1812e 0x2fe0df822b0376) (w 0x2fc0f183770869 0x11240fc83a70152 0xf413d810b0732 0xa341f083eb037e)) (q (w 0xac1f680970532 0xa6c1e480b107c6 0x32622482a2817f 0x78c21a832706da) (w 0x42c1cc80a9044e 0xfac0df803d04f6 0xe9c14c828d07c2 0xfb405f82050416)))) (q (q (q (w 0x66405883e30056 0x5aa05fc29b0792 0xb42248435025a 0x82c1d38049067e) (w 0xa641f0828d07d6 0xf9a024c1e30792 0x10dc12482af06d6 0x32c1b780c88197)) (q (w 0xfac13d81e30092 0xa641f081bf051a 0x113407e40498792 0xdbc17e84490542) (w 0x81419f80cb005a 0x2940248227042a 0xfac085839904f6 0xf841f181bf051a))) (q (q (w 0xed41e483ed0532 0x25c0588199017e 0xf7a015c02b0536 0x5540f84049835a) (w 0xfb410980ab06f2 0x2f40a183a70166 0x4c418183c90282 0x35c1e8806f00ba)) (q (w 0xd4c12683e701b6 0xf9402480cd02b6 0x1be03d83e30056 0xf404bc18507c1) (w 0x60418981de8163 0x98c0ba82550336 0x6141f383e1049e 0x20c02e83d10896))))))) (q (q (q (q (q (q (w 0x6c01583e5019a 0xf22041c0490032 0x20c0f580b102ae 0x1be00b806f07c6) (w 0x20e06e80af01d9 0x13412a846d0431 0x2940518093005a 0xf840ba816d0732)) (q (w 0x9441e483e707d6 0xf8c0ab844b038a 0x1240ac8315065e 0xdea057c02b07ca) (w 0x1b412a81e30706 0x2940518093005a 0xf840ba816d0732 0x20c0e283eb030a))) (q (q (w 0x1240ac832f0792 0x1b6057802b07ca 0x1bc1da801702ae 0xe9c01684a48107) (w 0xa741f08417071e 0x28e0ac832f002e 0x1340298195074d 0xf4405183c90262)) (q (w 0xd4c12683e701b6 0x1bc1da808302b6 0xac1f28049019a 0x69a029c3e3002e) (w 0x4c4036406f8132 0x1bc026806107a2 0x14c00b80cd0792 0x77c0df815680c3)))) (q (q (q (w 0x18414e83e102ea 0xf8c01583e50092 0x1be219809e80c3 0xf84053844b0511) (w 0x105c1c383d100da 0xf8c0cf80cd013e 0x1bc0ac8315074e 0x14c00b80610092)) (q (w 0x14c04c80170712 0x7bc023804a80c3 0x2c0628449051e 0x3b405a80c301fa) (w 0xb4404c83c9013a 0xe0403c400b8276 0x35407080df07ce 0x11e1f1804901ae))) (q (q (w 0x4f41f6821300ed 0x12e1e883030286 0x55c225824d07cd 0x11c05980290096) (w 0x2c05e809d074a 0x5640ad831506a6 0xac1f28049019a 0x1fc1da809907c6)) (q (w 0x14c03083b50102 0xd341f6400b802e 0xe92014c3d106e2 0xed403f802904d6) (w 0x7ac01182c48053 0x1341028071052a 0x52c16e830906fe 0x564089820303fe))))) (q (q (q (q (w 0xdc413583ed074e 0x6c00c80cd0052 0x8e024800b076a 0x8c014c0690405) (w 0xd541d340238016 0x334101804d00c6 0x8c023c46b07a2 0x11c014400b8016)) (q (w 0x1341d280888047 0x56416a826b0406 0x8c02383b50016 0x5d420081588047) (w 0x17405383b4808f 0x12e0a18303009a 0x62c1268047012d 0x2c066844b07ce))) (q (q (w 0x8c0ad835307c6 0x14e01583e50092 0x5940f181ef0549 0x26404e8303044e) (w 0xb541da815f00ba 0x23a030c3d102b2 0x6141338449003a 0x6cc10e83e1051e)) (q (w 0x84c03080a102a2 0x105c1d3804b07da 0xf441f281590642 0x2c01183e300a6) (w 0x2e066802b0092 0x8e00d81790351 0xfac01681210559 0x73c1c681e1030a)))) (q (q (q (w 0x5a411c402b87a2 0x802025c1e30093 0xebc18540538422 0x1a60f681e080c3) (w 0xe6414e802b0791 0x8e414c83e48057 0xac0f18147093e 0x1f41da402b8086)) (q (w 0x103a021c169055a 0x10c1854027804e 0xf2401583d102ce 0xab2015c185053a) (w 0x442021c30b02ca 0xb41e4813501de 0xe340f0829d0306 0xac0e7814d0016))) (q (q (w 0xe92036c1cd03da 0x2c07d80ff00e6 0xa740c28227076a 0x1b40f6802b0132) (w 0xae0158251013a 0x111416683470219 0x1be00b80ea80db 0x95a038c1630349)) (q (w 0x1c403a40738016 0x21421681130612 0x1f4087822480e3 0x26410b81df03c6) (w 0x1d60df8159065e 0xc4a003c287000d 0x574063407780b6 0xc0400b83c90892)))))) (q (q (q (q (q (w 0xa6c1e8804504e2 0xf4021401787c6 0xf4402e804280f3 0x1fe01583e1007a) (w 0xf54201811f0559 0xa6c1e4803d00fe 0x66400b802b07c2 0x1fe17b80d2802f)) (q (w 0xa5c003c13f000d 0x6400d80328107 0xa400b40338116 0x1ec014401780f6) (w 0x9e08f80268053 0xb22044c14104e9 0x65c008405580aa 0xc1228439006a))) (q (q (w 0x3d408f80828023 0xb440898309079e 0xbc23b40358276 0x8e40f484a28107) (w 0xf9415d83950746 0xb44089836d0106 0x23e0a0813d0276 0x84c054845300cd)) (q (w 0x5040b1808f074e 0x224095826080cf 0x8a2047c15905aa 0x84c055810504b2) (w 0xe7411f808f079a 0x494091811306ae 0xc07b807e811f 0x7dc1308133001e)))) (q (q (q (w 0xb5c0ac82d50112 0x7ec0084003808a 0xf8402e841102be 0xdc40f181ed07c6) (w 0xe9c10980a9044e 0x684047800307ca 0xb541f5824700ce 0xf4400b8159062a)) (q (w 0x8cc00480b88007 0x8fc11a822d05c6 0x3e1d583ad0013 0x9e41118259057d) (w 0x8fc11c833303c6 0x20c007821307ca 0xb44089836d06ae 0x50409e813b0696))) (q (q (w 0x8e2007c163027e 0x2a411383e503c6 0x58c00783a70426 0x241ce400f8282) (w 0x3dc0974009873e 0xb5c1d3804f0266 0x460d08123008a 0xf9411f82590209)) (q (w 0x24008821302c2 0x68414b8123024a 0xfac1e88003001e 0xd2c08983570612) (w 0xe1f680170276 0x128a004c1ed07c1 0x974175800f82de 0xa8408b81fd060e))))) (q (q (q (q (w 0x44c11f830906da 0x4613d83d70436 0x994175800f053d 0x48c08f836d0792) (w 0xac4110819d0342 0x9ec0a1811306fe 0x5c1f5801107d6 0xe402a40038006)) (q (w 0x47c14b8129027e 0xea2007c1130612 0x174201800f02ae 0x134101800307a2) (w 0x460018156801f 0x6141f080870791 0xc008815905aa 0xec0064003801e))) (q (q (w 0x7ec0ba8057071e 0xc54197832105aa 0xe3c201400d82b2 0x50c137400f880e) (w 0x79420a838f07aa 0x644202800f03ce 0x144195832303c6 0xf8404c807b00fa)) (q (w 0xcbc089837f0136 0x39a007c02b02b2 0x7ec03a81cb0102 0x5d4122838f00ae) (w 0xf84203840307f2 0x56418a832f05aa 0x5c1f240118056 0xe400683e28073)))) (q (q (q (w 0x3c008802b07c2 0x361ef80170006 0x3e1e8805d07c5 0x26412282050879) (w 0x3c1f1802b07c2 0xc4a006c003001a 0x6c00c825503ce 0xf840f980470102)) (q (w 0x79c1c9400f8056 0x3c0fa83c703be 0xcbc02b8209040e 0x5d40ac831505aa) (w 0xa12008c02b07c2 0x7640de818702de 0xc54089836d03a2 0xbcc1b3834502b2))) (q (q (w 0x5bc0fa83c6808f 0xd1402381a3001e 0x56418a832f0642 0x11e01583e102ea) (w 0x8640c581a3001d 0x3e01583e102ea 0x2341898005046d 0x160ea81e703a6)) (q (w 0x14609182810271 0x87202ac05d07a1 0x634040803b00da 0xc54190800f04aa) (w 0x70409d834b02b2 0x64201dc02b07c2 0x8ba025c0990096 0xc54190800f008e))))))))) (q (q (q (q (q (q (w 0xfec212845d02b2 0xac1f0823f0096 0x4ec1a5807b039a 0x634002803a801f) (w 0xd5c01583e104a6 0xd2c11f82d50226 0xc540ec81d10276 0x15400783df02b2)) (q (w 0xc006803907d6 0x1442184005802e 0x1241e981e70286 0x1410482070022) (w 0x44c1bf836d07c2 0xfac0068055001e 0x5c001802b0072 0x73402583ec800b))) (q (q (w 0xc01c83eb00f6 0x79c10f80f8801f 0x75c13f805102e6 0x7440e083d10286) (w 0xb5c089837f06da 0xaac0c94011808a 0x1240f381b904d2 0xf840088209040e)) (q (w 0xac089836d06ae 0x14007823f033e 0xe400683eb00aa 0xe01483e30006) (w 0x160db81b50625 0xf4a006c0710819 0xacc1eb83d5071e 0xbc01e8008801f)))) (q (q (q (w 0xf8c02983a68013 0x46026805d009e 0xb400481e107c1 0x56416a81eb010e) (w 0x6ba004c3d10022 0x461f983f9089e 0xe82014c02b07c1 0x8e40a081e306f2)) (q (w 0x6440e640398342 0x12841cb403b8132 0x2d407e802d0062 0x74022830101da) (w 0x11e0f7809c8063 0x13407440498076 0x8604c80210856 0x1e2025c03d0719))) (q (q (w 0x13e01483c5080a 0xfc02f800105b5 0x44417a8013006e 0x682000c04505ae) (w 0x3d40228301000e 0x9f405d8282800f 0x44408a8301007e 0xf12009c0f5008a)) (q (w 0x78c0ea83590076 0x10640888013087e 0x3d4083825f0052 0x29a009c3c30766) (w 0x46c1774037809a 0x30402c80428077 0xa40228301007a 0x5a4000403f81ea))))) (q (q (q (q (w 0x9cc24b803f0286 0xd7411682770386 0x601480f50276 0x10ea01ac035080d) (w 0x68405b8025027e 0x114180841308ee 0x18201fc18f004b 0x10a028c04d00c6)) (q (w 0x254049804d005a 0x52417740438132 0x14c01d81a080a7 0xf7412d8441002a) (w 0xf5c1fe83d906e2 0x56039808506a2 0xd8a004c0090769 0x12c019403b8006))) (q (q (w 0x8b41de83f3006a 0x9c01f404b820e 0x9dc04283510022 0x1cc09d835d045a) (w 0x144053401181ea 0x5600a83710012 0xe2004c3730011 0x41c00183c30762)) (q (w 0xeec01e8032804f 0xd7407a83e10496 0x9c01a40338276 0xa3c0194027820e) (w 0x541e88009004e 0x1cc1f3402780e6 0x5f40c7817a8073 0x117411c8025016e)))) (q (q (q (w 0xd9c0e4811f046a 0xd2c16480ad05ce 0x8b413b808506a2 0x4fc07a813b06ba) (w 0xc2414b80ce807f 0x3d402282d70226 0xd7c187824a80a7 0xd4029803f039e)) (q (w 0x4ec1ae834b020e 0xa9a01fc0f500e6 0x8cc08c839b047a 0xd7c0c78175004a) (w 0x9e414783e10496 0xd2c116827704e6 0x2141a8813b06ba 0x8140bf402581ea))) (q (q (w 0xf840f781ab05fe 0xffc08e828f073a 0xfc012800707e6 0xf4400482a90072) (w 0x9c03d8073002a 0x9cc147803a804f 0x4ec1ae804b0066 0x54004800d01ea)) (q (w 0xce1e88073004e 0x4608380110069 0x10241ff80370081 0x44147802507c2) (w 0x54004800d0066 0x261e88073004e 0x841dd80490005 0xdc401483d101ea)))))) (q (q (q (q (q (w 0x36039813b06ba 0x5d41af810904d9 0xf641ea800f07a6 0x10a007c07307ae) (w 0xc1dd8011803a 0x1cc09d835d0052 0x44024401581ea 0xdc4006800f002a)) (q (w 0x24014813b06ba 0x26c00083ec801b 0x2dc12081c6801f 0x8cc18583650312) (w 0x63c0a18441041e 0x3c1db83c508b2 0x44c1bf822d04ee 0xa404283510696))) (q (q (w 0xf9409d835d01ea 0xb420d400f87ce 0xc0400780510122 0xf440d68099008a) (w 0x3e0398009001a 0x26c0b8800107fd 0xa402783bb07ce 0x340d680f50496)) (q (w 0xac1e8813b06ba 0x440398009001e 0x832000c00907a2 0x5c18383b30062) (w 0x2004c001020e 0x1a004c009051a 0x2414682310892 0x5c00940078002)))) (q (q (q (w 0x41188049001b 0x1c1e88011000e 0x4118800c801f 0x11c1134001800e) (w 0xfb40a18365040a 0x3c1e8800107ce 0x44c1bf80070132 0x24003801100e6)) (q (w 0xc1da4001838a 0xe12000c0010007 0x61e480010016 0x11cc12a40078522) (w 0x121401683e507be 0x6b414e83e105e2 0xa6c00380030002 0xe09380018002))) (q (q (w 0x2003c0650001 0x944000400988d6 0x60a28000801b 0x8b4011800301a1) (w 0x1ac1e440038316 0x80c02680070536 0x72c0ed4007876a 0x5dc1a0807702fe)) (q (w 0x6a402d81b7036a 0xf40c580f30842 0xcbc16a80570642 0x1bc007c159062a) (w 0xa641f383c907c2 0x1c1f180730536 0x1e00583df076a 0x1c00680010331))))) (q (q (q (w 0xfb410284268003 0xa2c1b881ff074e 0xba003c07307ce 0xf84045802d00d2) (w 0x612005c00f0052 0xa41f080f10006 0xd440ac8321076a 0x1cc1f3818b010a)) (q (w 0x98c00281de8007 0x6c001803d02ea 0x1cc1f3800b0032 0x21421b800707c6) (w 0x10a42514003876a 0xf240ab829107d6 0xf9c09d834b0006 0x41f283df00e6))) (q (w 0x8640f184888007 0x29c016804d04aa 0x98c18a81b305e2 0x341f383e102b2) (w 0xc00483e300e6 0x61ef800107ca 0x7c00040038362 0x6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577756 : (runProg 5 (evenMask 217) (s2577756,get4 s2577756 0) p2577756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h97 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R u97 (R Z3905 u8 8) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577756 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z2325 u105 105) u111 111) u125 125),Z4128,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z729,Z2978,Z729,Z729⟩,⟨(R u82 Z1323 82),Z3579,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1810 34),Z3874,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u87 Z346 87),(R u63 Z2402 63),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u112 Z807 112),(R (R Z3093 u59 59) u64 64),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1404,Z3686,Z1404,Z1404⟩,⟨Z1971,Z3940,Z1971,Z1971⟩⟩,⟨⟨Z544,(R u56 Z2653 56),Z544,Z544⟩,⟨(R u87 Z961 87),(R u63 Z3246 63),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u32 Z1503 32),Z3763,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2077,Z3978,Z2077,Z2077⟩⟩,⟨⟨Z647,(R (R (R Z2802 u102 102) u114 114) u120 120),Z647,Z647⟩,⟨(R u82 Z1108 82),Z3467,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u63 Z1572 63),Z3833,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2218 u99 99) u105 105) u111 111),(R u97 Z4082 97),(R (R (R Z2218 u99 99) u105 105) u111 111),(R (R (R Z2218 u99 99) u105 105) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2337,Z4157,(R u1 Z104 1)⟩,⟨Z748,(R (R Z3015 u106 106) u114 114),Z748,Z748⟩,⟨Z1355,Z3614,Z1355,Z1355⟩,⟨Z1855,Z3881,Z1855,Z1855⟩⟩,⟨⟨Z497,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z497,Z497⟩,⟨(R u112 Z816 112),Z3177,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1453,Z3718,Z1453,Z1453⟩,⟨(R Z1984 u55 55),Z3951,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨Z615,Z2706,Z615,Z615⟩,⟨(R u82 Z1011 82),Z3323,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u32 Z1513 32),Z3786,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u34 Z2125 34),(R u97 Z4037 97),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),Z3493,(R (R (R u87 Z1178 87) u88 88) u119 119),(R (R (R u87 Z1178 87) u88 88) u119 119)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z3849,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2233,(R u97 Z4098 97),Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u112 Z2359 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R u127 (R u123 Z3051 123) 127),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1367 u59 59),Z3632,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1872,Z3885,Z1872,Z1872⟩⟩,⟨⟨Z522,Z2594,Z522,Z522⟩,⟨(R u82 Z910 82),(R (R Z3199 u61 61) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1473 u61 61),Z3724,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3964,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z622,(R (R Z2726 u55 55) u61 61),Z622,Z622⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),Z3333,(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨Z1535,Z3803,Z1535,Z1535⟩,⟨Z2171,(R u97 Z4052 97),Z2171,Z2171⟩⟩,⟨⟨Z694,(R (R Z2933 u59 59) u61 61),Z694,Z694⟩,⟨Z1236,Z3500,Z1236,Z1236⟩,⟨Z1751,Z3860,Z1751,Z1751⟩,⟨(R (R Z2273 u100 100) u106 106),Z4104,(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨Z315,(R u63 Z2396 63),Z315,Z315⟩,⟨Z777,(R u127 (R u123 Z3061 123) 127),Z777,Z777⟩,⟨Z1394,Z3642,Z1394,Z1394⟩,⟨(R u34 Z1916 34),(R u97 Z3927 97),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z529,(R (R Z2620 u55 55) u59 59),Z529,Z529⟩,⟨(R (R (R Z938 u17 17) u20 20) u23 23),(R (R Z3225 u125 125) u128 128),(R (R (R Z938 u17 17) u20 20) u23 23),(R (R (R Z938 u17 17) u20 20) u23 23)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3739,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2033 u8 8) u48 48),Z3970,(R (R Z2033 u8 8) u48 48),(R (R Z2033 u8 8) u48 48)⟩⟩,⟨⟨Z632,Z2753,Z632,Z632⟩,⟨Z1058,Z3341,Z1058,Z1058⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3827,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2191 u59 59),Z4060,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨Z721,Z2965,Z721,Z721⟩,⟨(R Z1259 u17 17),Z3553,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1765,Z3864,Z1765,Z1765⟩,⟨(R Z2299 u61 61),Z4112,(R Z2299 u61 61),(R Z2299 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z4131,(R u1 Z99 1)⟩,⟨Z735,(R Z2989 u50 50),Z735,Z735⟩,⟨(R u82 Z1331 82),Z3591,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u34 Z1811 34),Z3875,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u72 Z808 72),(R (R Z3094 u59 59) u64 64),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u32 Z1407 32),Z3691,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z1979 u55 55),Z3944,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨Z545,(R (R Z2671 u20 20) u50 50),Z545,Z545⟩,⟨(R (R Z967 u67 67) u81 81),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1504 32),Z3771,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2080,Z3979,Z2080,Z2080⟩⟩,⟨⟨Z648,(R (R (R Z2805 u102 102) u114 114) u120 120),Z648,Z648⟩,⟨(R u82 Z1109 82),Z3488,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z3835,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2223,(R u97 Z4084 97),Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z2339,Z4160,(R u72 Z184 72)⟩,⟨Z749,(R u127 (R u123 Z3045 123) 127),Z749,Z749⟩,⟨(R Z1363 u59 59),Z3616,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1866,Z3882,Z1866,Z1866⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨(R u112 (R u72 Z818 72) 112),Z3194,(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨(R Z1469 u61 61),Z3719,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3955,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z616,(R (R Z2721 u55 55) u61 61),Z616,Z616⟩,⟨(R u82 Z1012 82),Z3325,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u32 Z1516 32),Z3787,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u34 Z2128 34),Z4038,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2912,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z3495,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨(R (R u32 Z1629 32) u64 64),Z3854,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u112 Z2255 112),(R u97 Z4100 97),(R u112 Z2255 112),(R u112 Z2255 112)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u112 Z2371 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z774 u95 95) u111 111),(R u127 (R u123 Z3055 123) 127),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u123 Z1376 123),Z3635,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R Z1874 u33 33),Z3886,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩,⟨⟨Z524,(R (R Z2615 u55 55) u59 59),Z524,Z524⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3200 u61 61) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1490,Z3733,Z1490,Z1490⟩,⟨Z2011,Z3965,Z2011,Z2011⟩⟩,⟨⟨Z628,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z628,Z628⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),Z3335,(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨Z1536,Z3806,Z1536,Z1536⟩,⟨Z2172,Z4053,Z2172,Z2172⟩⟩,⟨⟨Z707,(R (R Z2934 u59 59) u61 61),Z707,Z707⟩,⟨Z1247,Z3517,Z1247,Z1247⟩,⟨Z1754,Z3861,Z1754,Z1754⟩,⟨Z2276,Z4108,Z2276,Z2276⟩⟩⟩,⟨⟨⟨Z318,(R u63 Z2398 63),Z318,Z318⟩,⟨(R u32 Z780 32),(R u127 (R u123 Z3062 123) 127),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u32 Z1395 32),Z3670,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u34 Z1917 34),Z3930,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨Z530,(R (R (R Z2643 u99 99) u113 113) u119 119),Z530,Z530⟩,⟨(R (R (R Z940 u17 17) u20 20) u23 23),(R (R Z3226 u125 125) u128 128),(R (R (R Z940 u17 17) u20 20) u23 23),(R (R (R Z940 u17 17) u20 20) u23 23)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3745,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u112 (R u72 Z2046 72) 112),Z3971,(R u112 (R u72 Z2046 72) 112),(R u112 (R u72 Z2046 72) 112)⟩⟩,⟨⟨Z633,(R u56 Z2755 56),Z633,Z633⟩,⟨(R u87 Z1064 87),Z3446,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3828,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2193 u59 59),Z4063,(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩,⟨⟨Z724,Z2966,Z724,Z724⟩,⟨(R (R Z1285 u73 73) u81 81),Z3572,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R Z1768 u33 33),Z3866,(R Z1768 u33 33),(R Z1768 u33 33)⟩,⟨(R Z2300 u61 61),Z4113,(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2329,Z4132,(R u1 Z100 1)⟩,⟨Z737,(R Z2990 u50 50),Z737,Z737⟩,⟨(R u82 Z1332 82),Z3596,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1813 34),Z3876,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R u1 Z421 1),(R u112 (R Z2483 u111 111) 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u112 Z810 112),(R (R Z3096 u59 59) u64 64),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u32 Z1413 32),Z3706,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z1982 u55 55),Z3945,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨Z557,(R (R (R Z2699 u100 100) u114 114) u120 120),Z557,Z557⟩,⟨(R u82 Z998 82),Z3317,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1507,Z3773,Z1507,Z1507⟩,⟨(R Z2086 u33 33),Z3980,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩,⟨⟨Z654,(R u56 (R u24 Z2872 24) 56),Z654,Z654⟩,⟨(R u82 Z1120 82),Z3489,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1618 32),Z3837,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2226,(R u97 Z4092 97),Z2226,Z2226⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z2351 u48 48),Z4161,(R u1 Z205 1)⟩,⟨Z750,(R u127 (R u123 Z3049 123) 127),Z750,Z750⟩,⟨(R Z1364 u59 59),Z3619,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1867,Z3883,Z1867,Z1867⟩⟩,⟨⟨Z512,Z2499,Z512,Z512⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),Z3196,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨(R Z1470 u61 61),Z3721,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z3956,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z618,(R (R Z2722 u55 55) u61 61),Z618,Z618⟩,⟨Z1023,Z3327,Z1023,Z1023⟩,⟨Z1532,Z3789,Z1532,Z1532⟩,⟨(R u34 Z2134 34),Z4040,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2920,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z3496,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨(R u34 Z1719 34),Z3858,(R u34 Z1719 34),(R u34 Z1719 34)⟩,⟨(R u112 Z2256 112),(R u97 Z4102 97),(R u112 Z2256 112),(R u112 Z2256 112)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2380 u102 102) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R u127 (R u123 Z3056 123) 127),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u123 Z1383 123),Z3639,(R u123 Z1383 123),(R u123 Z1383 123)⟩,⟨(R Z1875 u33 33),Z3918,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨Z525,(R (R Z2616 u55 55) u59 59),Z525,Z525⟩,⟨Z917,(R (R Z3201 u61 61) u64 64),Z917,Z917⟩,⟨(R (R Z1495 u95 95) u125 125),Z3735,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u56 Z2014 56),(R u97 Z3968 97),(R u56 Z2014 56),(R u56 Z2014 56)⟩⟩,⟨⟨Z630,(R (R (R Z2748 u113 113) u119 119) u125 125),Z630,Z630⟩,⟨(R u87 Z1051 87),Z3337,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1545,Z3823,Z1545,Z1545⟩,⟨Z2174,Z4055,Z2174,Z2174⟩⟩,⟨⟨Z716,(R (R Z2935 u59 59) u61 61),Z716,Z716⟩,⟨Z1248,Z3521,Z1248,Z1248⟩,⟨Z1763,Z3862,Z1763,Z1763⟩,⟨Z2281,Z4109,Z2281,Z2281⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),(R u63 Z2399 63),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u32 Z783 32),(R u127 (R u123 Z3063 123) 127),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u32 Z1400 32),Z3683,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u34 Z1922 34),Z3934,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z531,Z2647,Z531,Z531⟩,⟨(R u87 Z948 87),(R (R Z3227 u125 125) u128 128),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1500,Z3749,Z1500,Z1500⟩,⟨Z2065,Z3975,Z2065,Z2065⟩⟩,⟨⟨Z634,(R u56 Z2767 56),Z634,Z634⟩,⟨(R (R Z1074 u69 69) u81 81),Z3456,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u63 Z1566 63),Z3829,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2195 u59 59),Z4064,(R Z2195 u59 59),(R Z2195 u59 59)⟩⟩,⟨⟨Z725,Z2969,Z725,Z725⟩,⟨(R u18 Z1303 18),Z3574,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 Z1801 34),Z3868,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨(R Z2302 u61 61),Z4114,(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z2335,Z4156,(R u1 Z102 1)⟩,⟨Z747,(R Z2991 u50 50),Z747,Z747⟩,⟨Z1341,Z3613,Z1341,Z1341⟩,⟨Z1854,Z3880,Z1854,Z1854⟩⟩,⟨⟨(R u1 Z424 1),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u112 (R u72 Z812 72) 112),(R Z3123 u128 128),(R u112 (R u72 Z812 72) 112),(R u112 (R u72 Z812 72) 112)⟩,⟨Z1447,Z3716,Z1447,Z1447⟩,⟨(R Z1983 u55 55),(R u97 Z3948 97),(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2700,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z1000 82),Z3318,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1510,Z3774,Z1510,Z1510⟩,⟨(R u34 Z2122 34),Z4034,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨Z660,(R u56 (R u24 Z2878 24) 56),Z660,Z660⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z3491,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨(R u32 (R u24 Z1620 24) 32),Z3847,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨Z2231,(R u97 Z4094 97),Z2231,Z2231⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u112 Z2358 112),Z4167,(R u1 Z206 1)⟩,⟨(R Z772 u111 111),(R u127 (R u123 Z3050 123) 127),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1366 u59 59),Z3620,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1868,Z3884,Z1868,Z1868⟩⟩,⟨⟨Z518,(R (R (R Z2513 u17 17) u33 33) u50 50),Z518,Z518⟩,⟨(R u82 Z906 82),(R (R Z3198 u61 61) u64 64),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1471 u61 61),Z3722,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2009 u99 99) u111 111) u119 119),Z3960,(R (R (R Z2009 u99 99) u111 111) u119 119),(R (R (R Z2009 u99 99) u111 111) u119 119)⟩⟩,⟨⟨Z621,(R (R Z2724 u55 55) u61 61),Z621,Z621⟩,⟨Z1043,Z3328,Z1043,Z1043⟩,⟨Z1533,Z3800,Z1533,Z1533⟩,⟨Z2170,Z4044,Z2170,Z2170⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2921,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1235,Z3498,Z1235,Z1235⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3859,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2268 112),Z4103,(R u112 Z2268 112),(R u112 Z2268 112)⟩⟩⟩,⟨⟨⟨Z300,(R u63 Z2394 63),Z300,Z300⟩,⟨(R (R Z776 u95 95) u111 111),(R u127 (R u123 Z3057 123) 127),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1388 u95 95),Z3641,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u34 Z1910 34),Z3924,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z528,(R (R Z2619 u55 55) u59 59),Z528,Z528⟩,⟨Z937,(R (R Z3224 u125 125) u128 128),Z937,Z937⟩,⟨(R (R Z1496 u95 95) u125 125),Z3738,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u56 Z2017 56),Z3969,(R u56 Z2017 56),(R u56 Z2017 56)⟩⟩,⟨⟨Z631,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z631,Z631⟩,⟨(R u87 Z1053 87),Z3339,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3826,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2175,Z4059,Z2175,Z2175⟩⟩,⟨⟨Z720,(R (R Z2938 u59 59) u61 61),Z720,Z720⟩,⟨Z1254,Z3524,Z1254,Z1254⟩,⟨Z1764,Z3863,Z1764,Z1764⟩,⟨(R Z2297 u61 61),Z4111,(R Z2297 u61 61),(R Z2297 u61 61)⟩⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),(R u63 Z2401 63),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u32 Z789 32),(R (R Z3092 u59 59) u64 64),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u32 Z1401 32),Z3684,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z1958,Z3935,Z1958,Z1958⟩⟩,⟨⟨Z532,(R u56 Z2652 56),Z532,Z532⟩,⟨(R u87 Z950 87),(R Z3228 u125 125),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u32 Z1501 32),Z3756,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2076,Z3976,Z2076,Z2076⟩⟩,⟨⟨Z640,(R (R (R Z2800 u102 102) u114 114) u120 120),Z640,Z640⟩,⟨(R u82 Z1107 82),Z3465,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 Z1569 63),Z3830,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2196 u59 59),(R u97 Z4080 97),(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨Z726,Z2977,Z726,Z726⟩,⟨(R u82 Z1319 82),Z3575,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 Z1802 34),Z3873,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z4127,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577756 ok2577756)
