import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 136355146301546) (lf 56628540153895) (lf 56628540153895)) (lf 1646787) (lf 958565)) (node (node (lf 25840603750411) (lf 1335320) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 8634058123378647646346) (lf 9298226494919463764140)) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 50033618214931) (lf 1925307)) (node (node (lf 8043618172539944263826) (lf 16913006656) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 33539064487963) (lf 136903762043081) (lf 3457327))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 98531217821732469624815622) (lf 127558852591782)) (node (node (lf 113811198713999) (lf 2064408) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 30238650327047) (lf 105564793733166) (lf 30238650327047) (lf 30238650327047)) (lf 12685090997) (lf 5704933397) (lf 1056833)) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026797) (lf 14698569931) (lf 3440955))) (node (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (lf 15637881001) (lf 5973352521) (lf 136904835915945)) (node (node (lf 10035389090457605750796) (lf 16912711708) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 62126769446929) (lf 113813078204559) (lf 139104933028083)) (node (node (lf 31337759301641) (lf 126456051843126) (lf 31337759301641) (lf 31337759301641)) (lf 100617327796375) (lf 9003002018649834406036) (lf 3244301)) (node (node (lf 88521357631633) (lf 128657222615126) (lf 88521357631633) (lf 88521357631633)) (lf 139100905971869) (lf 995415378645057692) (lf 3260741))) (node (node (node (lf 15944059559947) (lf 102264245534736) (lf 15944059559947) (lf 15944059559947)) (lf 8633913991695816810658) (lf 58829174317131) (lf 1062978719843958954)) (node (node (lf 5570224147) (lf 131951999451166) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 7583965201) (lf 136905641238745)) (node (node (lf 50029859659787) (lf 131953878499386) (lf 50029859659787) (lf 50029859659787)) (lf 35737953443865) (lf 118761685827734) (lf 3473695)) (node (node (lf 434217) (lf 15705350250) (lf 434217) (lf 434217)) (lf 869298094524989600) (lf 12987084340327049003088) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 56628540137479) (lf 16913399920) (lf 56628540137479) (lf 56628540137479)) (lf 1745097) (lf 2007269)) (node (node (lf 43432789794823) (lf 548888) (lf 43432789794823) (lf 43432789794823)) (lf 1433647) (lf 7315497035) (lf 62129722499121)) (node (node (lf 116560313360530) (lf 15435874339) (lf 116560313360530) (lf 116560313360530)) (lf 1482805) (lf 118211795902611) (lf 16980549853)) (node (node (lf 1286173) (lf 14630469699) (lf 1286173) (lf 1286173)) (lf 1414163272302936090) (lf 136354006204616) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 96217938911367) (lf 102265050841116) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 8707854109071898132620) (lf 16443662563)) (node (node (lf 100615985488019) (lf 126455514972206) (lf 100615985488019) (lf 100615985488019)) (lf 9002857885867424759956) (lf 7852499029) (lf 3227907)) (node (node (lf 17044242358287) (lf 119860592590926) (lf 17044242358287) (lf 17044242358287)) (lf 11658630518499183001628) (lf 1810525) (lf 3178813))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (lf 58827026571307) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 114910844559497) (lf 100066161770526) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849709) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 10330573028832560988168) (lf 136351656640566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 101167352037526) (lf 47834326425623) (lf 3490065)) (node (node (lf 88521290514576) (lf 16913186902) (lf 88521290514576) (lf 88521290514576)) (lf 9298023808194401697948) (lf 778331) (lf 3293515))) (node (node (node (lf 95118293049483) (lf 117657408552976) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 58829174300683) (lf 13429720636300764741676)) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 132505178595529) (lf 136905574121688)) (node (node (lf 87421711769747) (lf 12885450816) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 5973401673) (lf 3195173)) (node (node (lf 1417379) (lf 1982693) (lf 1417379) (lf 1417379)) (lf 106115221553312) (lf 1585337443887546448) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 1876181) (lf 1612345848116068390)) (node (node (lf 81605370723237347941498886) (lf 14630469656) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417126) (lf 5436448781) (lf 13577380161132188794928)) (node (node (lf 17044108140551) (lf 16107044899) (lf 17044108140551) (lf 17044108140551)) (lf 3825639445) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 10478164998020038606868) (lf 15435874371) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12685107371) (lf 51133398212635) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 127007486173319) (lf 66528037642281)) (node (node (lf 6420178585566483398790) (lf 117658213859356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416622121) (lf 44535523106831) (lf 134706483585203)) (node (node (lf 118208171532423) (lf 16912859182) (lf 118208171532423) (lf 118208171532423)) (lf 30239992635415) (lf 16443416787) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 128656685744206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 139101174472891) (lf 6241820701) (lf 3440961))) (node (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 14564335817) (lf 1630362445917470762)) (node (node (lf 7674638256168252850316) (lf 13087522846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 5436465225) (lf 9298262528114529304756)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813337) (lf 12617996333166656798742) (lf 3424537)) (node (node (lf 319523) (lf 128657491050586) (lf 319523) (lf 319523)) (lf 35738222010417) (lf 6376087639) (lf 3457359))) (node (node (node (lf 918828891648401546) (lf 128652524994576) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 14161207443) (lf 12483584058) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 132505178546321) (lf 2072819)) (node (node (lf 120407060603027) (lf 119859653066816) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 66526426882073) (lf 3326245)) (node (node (lf 1876137) (lf 2064613) (lf 1876137) (lf 1876137)) (lf 680003) (lf 13060772240729089523746) (lf 3318163)))) (node (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 56630687899719) (lf 127008828350631)) (node (node (lf 87420906365063) (lf 15704342552) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510375) (lf 14832738507) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 16643981347) (lf 47832447000599) (lf 47832447000599)) (lf 12416622771) (lf 8929188018558074372242) (lf 1056889)) (node (node (lf 121506840682637) (lf 16107724912) (lf 121506840682637) (lf 121506840682637)) (lf 12550824091) (lf 12765570287955624935450) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (lf 15637749927) (lf 8486466154191170060422) (lf 136905372803303)) (node (node (lf 1187857) (lf 128653330300956) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 12322848423038629232654) (lf 133605898215603)) (node (node (lf 963857191810515078) (lf 113261912113206) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396146124410372118) (lf 14564368533) (lf 3547567)) (node (node (lf 87971601793174) (lf 16913121358) (lf 87971601793174) (lf 87971601793174)) (lf 139101174472885) (lf 121510733389981) (lf 3547567))) (node (node (node (lf 11476885643) (lf 86871082516496) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 14564270217) (lf 15906726091)) (node (node (lf 1812111379) (lf 10604027934) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 7583965261) (lf 13872528070710125199448)) (node (node (lf 50031738724379) (lf 12483076154) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 119311441649815) (lf 3490077)) (node (node (lf 1368227) (lf 16913219674) (lf 1368227) (lf 1368227)) (lf 106115557171377) (lf 6376054815) (lf 3244369))) (node (node (node (lf 25839664226311) (lf 16912613392) (lf 25839664226311) (lf 25839664226311)) (lf 15906218155) (lf 120410416439435) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 1597603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 1080978823360086160) (lf 1990891)) (node (node (lf 120407194820755) (lf 128655746220096) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628740264) (lf 5973286937) (lf 3326247)) (node (node (lf 1026919682631073954) (lf 136354877866086) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1728707) (lf 8929278099347788546210) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3342691) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 30239724199943) (lf 16913350762) (lf 30239724199943) (lf 30239724199943)) (lf 1679555) (lf 1876195)) (node (node (lf 43432789794827) (lf 12214255640) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 1679437) (lf 9298240007367613317292)) (node (node (lf 117110136348821) (lf 14630469667) (lf 117110136348821) (lf 117110136348821)) (lf 8929061901273753084066) (lf 12470386349580669698066) (lf 1794235)) (node (node (lf 8043618172539944263818) (lf 13826023502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 33539064422427) (lf 119311374647496) (lf 3506479))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 118211393167559) (lf 127008761233574)) (node (node (lf 96217938911371) (lf 86871887822876) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688270) (lf 14027432077) (lf 132506990543024)) (node (node (lf 47830836371463) (lf 13087653934) (lf 47830836371463) (lf 47830836371463)) (lf 12416622741) (lf 6241853525) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 2064451) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026781) (lf 120410684874907) (lf 3473723))) (node (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 7047094345) (lf 136905372803273)) (node (node (lf 10035389090457605734408) (lf 10603487262) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 91882494649641645356941328) (lf 114363102478534) (lf 136905641320661)) (node (node (lf 48932092846089) (lf 128655075131446) (lf 48932092846089) (lf 48932092846089)) (lf 101167352135846) (lf 1761367) (lf 3162383)) (node (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 1135028616763703452) (lf 3293509))) (node (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (lf 8633913990596238000266) (lf 58829979623499) (lf 1941613)) (node (node (lf 5570453523) (lf 16241639454) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 101553901283135817486237712) (lf 136905641238713)) (node (node (lf 50031738740763) (lf 16241868858) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 118211594469526) (lf 3490079)) (node (node (lf 827433) (lf 16107044965) (lf 827433) (lf 827433)) (lf 106115490054320) (lf 1585318752055656528) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 16644980856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1876169) (lf 1892455)) (node (node (lf 43433863536647) (lf 1597464) (lf 43433863536647) (lf 43433863536647)) (lf 26941189349415) (lf 5167996941) (lf 62129454063665)) (node (node (lf 1237015) (lf 15436374118) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 133605361361107) (lf 16980549821)) (node (node (lf 51129237069845) (lf 14631329882) (lf 51129237069845) (lf 51129237069845)) (lf 1414162721943142426) (lf 1794139) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 118210990497927) (lf 62129454243881)) (node (node (lf 113810124955783) (lf 105563585773596) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622125) (lf 1695823) (lf 16443662547)) (node (node (lf 118208171532435) (lf 131953073193006) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 6241820693) (lf 3260675)) (node (node (lf 1288081172555055126) (lf 13825253454) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 106115557187765) (lf 6241869909) (lf 3277117))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (lf 58827831877675) (lf 14564270279) (lf 9150666052578913616040)) (node (node (lf 114910844690577) (lf 102265185058846) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783081) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 1269787) (lf 16912924726) (lf 1269787) (lf 1269787)) (lf 100617260679318) (lf 12617996333166656897094) (lf 3227925)) (node (node (lf 105563922088092) (lf 14630559834) (lf 105563922088092) (lf 105563922088092)) (lf 9298023808194401632412) (lf 778327) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 119856431841296) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 58829979607051) (lf 13429734148748914294828)) (node (node (lf 14161191059) (lf 12214255651) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 114912858284177) (lf 136905574121656)) (node (node (lf 87421711769739) (lf 13087801408) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297269) (lf 8120901719) (lf 3227941)) (node (node (lf 1482915) (lf 16643981413) (lf 1482915) (lf 1482915)) (lf 1597507) (lf 1585337443753328720) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1026937276964864194) (lf 1612345298024710182)) (node (node (lf 87420906365067) (lf 827416) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417102) (lf 7315628109) (lf 13577380161131920359472)) (node (node (lf 30238650343447) (lf 16107462768) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 133605092909203) (lf 1056863)) (node (node (lf 10478164998020038606860) (lf 15436636262) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12685107355) (lf 52232909840411) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 127008023044231) (lf 108807456308923179341512744)) (node (node (lf 7600770206283894702214) (lf 119857237147676) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62125695688745) (lf 12322848423588720623686) (lf 16309313747)) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828646) (lf 14295916693) (lf 3449251)) (node (node (lf 88521357615255) (lf 131955220676686) (lf 88521357615255) (lf 88521357615255)) (lf 103916399665309) (lf 6241755165) (lf 3473729))) (node (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 15638077641) (lf 1630362445917274154)) (node (node (lf 7674638256168252850312) (lf 113260301500446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 7583965263) (lf 9298276040562678857908)) (node (node (lf 50029859676187) (lf 113262180548666) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558569) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 352291) (lf 131956025983066) (lf 352291) (lf 352291)) (lf 1441222253865304120) (lf 6376087631) (lf 3490127))) (node (node (node (lf 918828892453707914) (lf 131951059927056) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 12013756563) (lf 12885426211) (lf 12013756563) (lf 12013756563)) (lf 11289650596080848748562) (lf 1080978823360118984) (lf 2072811)) (node (node (lf 102814874558603) (lf 12885729344) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184565) (lf 8120901717) (lf 3162407)) (node (node (lf 1482925) (lf 128658296356966) (lf 1482925) (lf 1482925)) (lf 811075) (lf 133606435250403) (lf 3375457)))) (node (node (node (node (lf 1006706695) (lf 3539307) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 56630687948871) (lf 127558852821190)) (node (node (lf 113809185431687) (lf 16107044888) (lf 113809185431687) (lf 113809185431687)) (lf 97318524477583) (lf 15906480331) (lf 132506789224625)) (node (node (lf 30238650327059) (lf 16644333688) (lf 30238650327059) (lf 30238650327059)) (lf 12685058227) (lf 8929206032956583854226) (lf 8658034753)) (node (node (lf 6936696433977169445004) (lf 1982531) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 12765570287405265141786) (lf 3522871))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416589993) (lf 1646665) (lf 132506789404873)) (node (node (lf 26939175854089) (lf 131951865233436) (lf 26939175854089) (lf 26939175854089)) (lf 62126769446957) (lf 114912858300615) (lf 1099011914909499570)) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107957927) (lf 16443482325) (lf 3383707)) (node (node (lf 87971601793166) (lf 119861129461846) (lf 87971601793166) (lf 87971601793166)) (lf 106115557073053) (lf 139103053717661) (lf 3178821))) (node (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (lf 129205167055019) (lf 15638012041) (lf 15906726059)) (node (node (lf 3422724115) (lf 15369224222) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 5436448785) (lf 13872528070710125199416)) (node (node (lf 32437673615379) (lf 15369453626) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136281) (lf 118211661586583) (lf 3359007)) (node (node (lf 1400995) (lf 15435874405) (lf 1400995) (lf 1400995)) (lf 106115557171361) (lf 6375989279) (lf 3162451))) (node (node (node (lf 25840603766799) (lf 10469212184) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 129206509461643) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 13825064995) (lf 1220629) (lf 1220629)) (lf 102816619585683) (lf 1080978823225868432) (lf 1990875)) (node (node (lf 102815008776331) (lf 131954281152576) (lf 102815008776331) (lf 102815008776331)) (lf 1116998273120764072) (lf 8120901657) (lf 3359023)) (node (node (lf 1368103) (lf 16913317990) (lf 1368103) (lf 1368103)) (lf 1859779) (lf 827491) (lf 3514795))))) (node (node (node (node (node (lf 1138823) (lf 3408231) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 16242311280) (lf 56628540203047) (lf 56628540203047)) (lf 1745091) (lf 1908965)) (node (node (lf 43433863536651) (lf 12482723864) (lf 43433863536651) (lf 43433863536651)) (lf 15906218125) (lf 5436448843) (lf 1974385)) (node (node (lf 98966516703378) (lf 14631067738) (lf 98966516703378) (lf 98966516703378)) (lf 8929061900174174208146) (lf 120410953392339) (lf 1135040162709586106)) (node (node (lf 8043618171440365453450) (lf 14362001475) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414163272303001642) (lf 136354006221012) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 127007486189767) (lf 1908841)) (node (node (lf 113810124955787) (lf 10940022812) (lf 113810124955787) (lf 113810124955787)) (lf 96768768655502) (lf 15906611405) (lf 132506722107568)) (node (node (lf 47832447049751) (lf 113261375242286) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 7852466261) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 2064579) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064438813) (lf 14698504347) (lf 3506491))) (node (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 5436416009) (lf 136905372803241)) (node (node (lf 114909770817679) (lf 10940039198) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783085) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 10330428896601853558792) (lf 131953610063926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101167352135830) (lf 48934106587159) (lf 3211535)) (node (node (lf 106113677910161) (lf 16242098262) (lf 106113677910161) (lf 106113677910161)) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 3342661))) (node (node (node (lf 9887797121271134789642) (lf 13087408144) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8633913991695749628042) (lf 58829979639883) (lf 62129722712141)) (node (node (lf 10134659219) (lf 136350046027806) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 132505178595533) (lf 136905641107641)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 1777753) (lf 3522847)) (node (node (lf 10773348927599370633250) (lf 16108003440) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 106115490054304) (lf 1585337443887579224) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 2064626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1745101) (lf 1612345848116297798)) (node (node (lf 43433863667727) (lf 13825064984) (lf 43433863667727) (lf 43433863667727)) (lf 26941189349391) (lf 6241787981) (lf 13577380161132188991568)) (node (node (lf 17044108140563) (lf 15704342563) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 133604958691475) (lf 16980484317)) (node (node (lf 51131384569877) (lf 1597541) (lf 51131384569877) (lf 51131384569877)) (lf 103916399648939) (lf 51133398278219) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 113811198697607) (lf 13087506460) (lf 113811198697607) (lf 113811198697607)) (lf 26941189365777) (lf 44535523139655) (lf 16443662515)) (node (node (lf 118209782145171) (lf 16241770542) (lf 118209782145171) (lf 118209782145171)) (lf 31339772796951) (lf 14564368595) (lf 3293443)) (node (node (lf 1288081172555055118) (lf 15369617486) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 106115557187757) (lf 6241869901) (lf 3350935))) (node (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 15638012103) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 105563719991326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1712209) (lf 136905641074869)) (node (node (lf 17044376608787) (lf 105565599039546) (lf 17044376608787) (lf 17044376608787)) (lf 1515577) (lf 103366625961301253300994070) (lf 3211543)) (node (node (lf 105563922088080) (lf 15369715802) (lf 105563922088080) (lf 105563922088080)) (lf 9298010295745849426076) (lf 778319) (lf 3359055))) (node (node (node (lf 112711552966797) (lf 15369109520) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 99739700883462732043010058) (lf 139104396091627)) (node (node (lf 10403111059) (lf 12215148598) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 132505178595473) (lf 136905573990584)) (node (node (lf 120407194837147) (lf 113262583201856) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 5973401625) (lf 3260709)) (node (node (lf 1417385) (lf 16644874360) (lf 1417385) (lf 1417385)) (lf 581699) (lf 1859683) (lf 3490139)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 1630279) (lf 128108608643239)) (node (node (lf 96216999387275) (lf 1875992) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899384334) (lf 6241755149) (lf 132507057856721)) (node (node (lf 47830836387863) (lf 1982499) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 8929206034056162730178) (lf 25636634718)) (node (node (lf 103914654638235) (lf 15705071722) (lf 103914654638235) (lf 103914654638235)) (lf 102816351084699) (lf 12765570287955625001034) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524455) (lf 7896134315035445444742) (lf 108807751456828358694338600)) (node (node (lf 7600842263877932630150) (lf 15369207836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622097) (lf 12322848423588720623630) (lf 16309313715)) (node (node (lf 118209782145159) (lf 105565330604086) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828630) (lf 14832836821) (lf 3482023)) (node (node (lf 88521357615247) (lf 16242032718) (lf 88521357615247) (lf 88521357615247)) (lf 103916399599773) (lf 12839352759550854397980) (lf 3506497))) (node (node (node (lf 11476787339) (lf 9663873040) (lf 11476787339) (lf 11476787339)) (lf 129204361732267) (lf 14027399305) (lf 1630361895557480490)) (node (node (lf 7674638256168252833928) (lf 117658348077086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 5436465169) (lf 2039929)) (node (node (lf 32437539397651) (lf 117660227125306) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558553) (lf 119311441748167) (lf 3522841)) (node (node (lf 417827) (lf 16242131034) (lf 417827) (lf 417827)) (lf 1441222253865304112) (lf 6376087583) (lf 3539279))) (node (node (node (lf 1171471) (lf 16241524752) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 113813212455051) (lf 139104396091565)) (node (node (lf 14161240211) (lf 12886237248) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 941365585509941392) (lf 2072795)) (node (node (lf 120407060603019) (lf 15369502784) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184553) (lf 5973385241) (lf 3211559)) (node (node (lf 1876141) (lf 131956831289446) (lf 1876141) (lf 1876141)) (lf 1630403) (lf 8634112179769926238370) (lf 3440993)))) (node (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 47834057990151) (lf 127558852821158)) (node (node (lf 96217938927759) (lf 1982488) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 13758980237) (lf 132506990739664)) (node (node (lf 47830836371475) (lf 2064419) (lf 47830836371475) (lf 47830836371475)) (lf 12148170901) (lf 5973385299) (lf 1056881)) (node (node (lf 8117288054694580748428) (lf 1982659) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 121510733439131) (lf 3326265))) (node (node (node (lf 109962438189190) (lf 3449251) (lf 109962438189190) (lf 109962438189190)) (lf 15637815465) (lf 5436416071) (lf 132506789404841)) (node (node (lf 44533509398543) (lf 16241623068) (lf 44533509398543) (lf 44533509398543)) (lf 35737416572945) (lf 114912858300559) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 119858981978166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107957911) (lf 14832803989) (lf 3227913)) (node (node (lf 87971601760398) (lf 15369683030) (lf 87971601760398) (lf 87971601760398)) (lf 139101174472877) (lf 139103053652125) (lf 3195205))) (node (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (lf 129204361715851) (lf 1663051) (lf 15772442827)) (node (node (lf 1812127763) (lf 126454441230366) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 7583965257) (lf 13872528070710125068344)) (node (node (lf 50029859659795) (lf 126456320278586) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542169) (lf 118761685926086) (lf 3408159)) (node (node (lf 1466531) (lf 15436914790) (lf 1466531) (lf 1466531)) (lf 106115557105825) (lf 6241853521) (lf 3359063))) (node (node (node (lf 43432789811215) (lf 10603446296) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 8043708269824413548682) (lf 9298240007368016167084)) (node (node (lf 29139004497941) (lf 13825761358) (lf 29139004497941) (lf 29139004497941)) (lf 133603213631667) (lf 1728595) (lf 1990843)) (node (node (lf 120407194820747) (lf 16241918016) (lf 120407194820747) (lf 120407194820747)) (lf 1531963) (lf 103972048106303450790821912) (lf 3408175)) (node (node (lf 30239724216359) (lf 131957099724906) (lf 30239724216359) (lf 30239724216359)) (lf 696393) (lf 860261) (lf 3539297))))) (node (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 56628003266567) (lf 136355548954736) (lf 56628003266567) (lf 56628003266567)) (lf 1679561) (lf 1941733)) (node (node (lf 25840603750407) (lf 12885426200) (lf 25840603750407) (lf 25840603750407)) (lf 8707709976289488486540) (lf 6241755211) (lf 62129722695761)) (node (node (lf 116558702747794) (lf 1876131) (lf 116558702747794) (lf 116558702747794)) (lf 8929061901273685835922) (lf 133605092925651) (lf 16980549869)) (node (node (lf 8043618172539877081226) (lf 14362894422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272303001626) (lf 136354006221000) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 113812943986823) (lf 66528037642343)) (node (node (lf 113811198697611) (lf 100066027552796) (lf 113811198697611) (lf 113811198697611)) (lf 96218677297294) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 84023517546404981246148614) (lf 119858445107246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443220149) (lf 5973385237) (lf 3195139)) (node (node (lf 1302559) (lf 117661569302606) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 990912328639266970) (lf 3522875))) (node (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (lf 32438747504683) (lf 7047159881) (lf 8855486620552901755048)) (node (node (lf 114910844559501) (lf 95668115193886) (lf 114910844559501) (lf 114910844559501)) (lf 97318524526737) (lf 114363102478478) (lf 134706483601589)) (node (node (lf 10330573028832560988180) (lf 16241836086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 828762948696850582) (lf 48934106488855) (lf 3244303)) (node (node (lf 106113677893777) (lf 136353804124246) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808194401697964) (lf 1135028616360984732) (lf 3162439))) (node (node (node (lf 86321394720907) (lf 113259361976336) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 50033081278475) (lf 62129722712109)) (node (node (lf 10403094675) (lf 16912728094) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 114912858316945) (lf 136904835801273)) (node (node (lf 50031738707979) (lf 16912957498) (lf 50031738707979) (lf 50031738707979)) (lf 94300641405253634983526424) (lf 5973401685) (lf 3178789)) (node (node (lf 1384611) (lf 1982565) (lf 1384611) (lf 1384611)) (lf 106115489988768) (lf 1585337443887579216) (lf 3211609)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 16913465464) (lf 100617059377319) (lf 100617059377319)) (lf 1876173) (lf 1612345848116297766)) (node (node (lf 81605370651179753903570950) (lf 14362001432) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 26941189316623) (lf 7315529805) (lf 13577380161132188991536)) (node (node (lf 30238247673875) (lf 15704809578) (lf 30238247673875) (lf 30238247673875)) (lf 4094107701) (lf 133605361377491) (lf 16980484285)) (node (node (lf 10478164980977407000588) (lf 1876163) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12685107379) (lf 51133398278171) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3178869) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 113811198828687) (lf 113260167282716) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688749) (lf 44535523139599) (lf 134706483716307)) (node (node (lf 100615985488007) (lf 136351119769646) (lf 100615985488007) (lf 100615985488007)) (lf 31339772698647) (lf 14832804051) (lf 3326211)) (node (node (lf 1288081172555022350) (lf 126457662455886) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 106115557187741) (lf 6241869853) (lf 3375425))) (node (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 13490512009) (lf 59930565173323)) (node (node (lf 7674638247921714299016) (lf 10603749406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 5436465229) (lf 9150688575524852891828)) (node (node (lf 17044376608779) (lf 12482797626) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558581) (lf 12617996333166656897046) (lf 3277079)) (node (node (lf 105563922071696) (lf 126458467762266) (lf 105563922071696) (lf 105563922071696)) (lf 1581121) (lf 778271) (lf 3408207))) (node (node (node (lf 918820095555379338) (lf 126453501706256) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288702989) (lf 99740291179273090748661770) (lf 132507057873101)) (node (node (lf 12013723795) (lf 12482723875) (lf 12013723795) (lf 12013723795)) (lf 32439284441139) (lf 132505178579089) (lf 136904768684216)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 48934106505241) (lf 3309861)) (node (node (lf 1482921) (lf 2064485) (lf 1482921) (lf 1482921)) (lf 614467) (lf 13060754226330580041762) (lf 3244381)))) (node (node (node (node (lf 873787397950750854) (lf 3441003) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875364007) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 113809185431691) (lf 15435874328) (lf 113809185431691) (lf 113809185431691)) (lf 1360112928808026126) (lf 14027432139) (lf 132507057856689)) (node (node (lf 30238247673863) (lf 1982627) (lf 30238247673863) (lf 30238247673863)) (lf 7852236853) (lf 8043744303020015894674) (lf 8658034801)) (node (node (lf 103914654638221) (lf 16107044931) (lf 103914654638221) (lf 103914654638221)) (lf 12550824107) (lf 12765570287955625000986) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (lf 11342766217) (lf 8486430125394151096454) (lf 108807751488355205353373736)) (node (node (lf 7600842271574514024582) (lf 126454307012636) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446959) (lf 12322848423588720590862) (lf 16309182643)) (node (node (lf 819742003734659206) (lf 13087719478) (lf 819742003734659206) (lf 819742003734659206)) (lf 1396146674501730326) (lf 16443449557) (lf 3514795)) (node (node (lf 88521357582479) (lf 136353267253326) (lf 88521357582479) (lf 88521357582479)) (lf 106115557138589) (lf 121510733455517) (lf 3522881))) (node (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 15638143177) (lf 15906726115)) (node (node (lf 1204243) (lf 119857371365406) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 62127843434513) (lf 66527500640313)) (node (node (lf 32437539397643) (lf 119859250413626) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023607) (lf 119311441748119) (lf 3391773)) (node (node (lf 811043) (lf 136354072559706) (lf 811043) (lf 811043)) (lf 1441222253865271344) (lf 6376054863) (lf 3178833))) (node (node (node (lf 17043571204107) (lf 136349106503696) (lf 17043571204107) (lf 17043571204107)) (lf 12684992683) (lf 129207314800843) (lf 132507057627309)) (node (node (lf 14161436819) (lf 1597475) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 1080978823360118928) (lf 2072763)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 864792845495992488) (lf 8120901705) (lf 3309863)) (node (node (lf 1876149) (lf 16242229350) (lf 1876149) (lf 1876149)) (lf 1663171) (lf 8929260084949279064226) (lf 3473761)))) (node (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 56630687883271) (lf 1044962122311188646)) (node (node (lf 113810124972175) (lf 16643981336) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688294) (lf 14832771277) (lf 132506990739632)) (node (node (lf 47832446984211) (lf 2064547) (lf 47832446984211) (lf 47832446984211)) (lf 16443154611) (lf 6241820755) (lf 8657969217)) (node (node (lf 8117414157133615939732) (lf 16643981379) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 121510733373595) (lf 3391803))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 5973286983) (lf 136904835915977)) (node (node (lf 10035244958226898321416) (lf 136349911810076) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 62126769446953) (lf 114912858267791) (lf 1675403389523623988)) (node (node (lf 31337759301653) (lf 12214640694) (lf 31337759301653) (lf 31337759301653)) (lf 101717107859607) (lf 16443416725) (lf 3293449)) (node (node (lf 87421510402190) (lf 126458199326806) (lf 87421510402190) (lf 87421510402190)) (lf 139101174472861) (lf 1135028616763703500) (lf 3227973))) (node (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6862972516324592599178) (lf 50033081294923) (lf 15772442795)) (node (node (lf 3422740499) (lf 128653464518686) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 5436416017) (lf 13872528070709319761976)) (node (node (lf 32437673615371) (lf 128655343566906) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023605) (lf 118761685926038) (lf 3440927)) (node (node (lf 1859747) (lf 15704342629) (lf 1859747) (lf 1859747)) (lf 106115288670369) (lf 8657805393) (lf 3408215))) (node (node (node (lf 43433863553039) (lf 286744) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 8634004080183119200394) (lf 8855504637150434525356)) (node (node (lf 10182981059645553156114) (lf 14362001443) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133602945163411) (lf 50033618231379) (lf 1925339)) (node (node (lf 120409073901723) (lf 136352327729216) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 136903762043093) (lf 3440943)) (node (node (lf 56628003282983) (lf 16242262122) (lf 56628003282983) (lf 56628003282983)) (lf 11953940565911115726914) (lf 893029) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2482508c5ff0cd1 0x218a490c2b90582 0x2176490885d056e 0x134c490c5cd0965) (w 0xfb41f9860c9427 0x7440eb860e942b 0x28662288412942f 0x286e2658449098d)) (q (w 0x1dfa3adc8490eb5 0x15ec44b4a1d907a 0x288642487ae943f 0x288e503857b1135) (w 0x1724512c1630355 0x1ede39c87b6944f 0x287c4fc4a2987ae 0xf5c39b87b4943f))) (q (q (w 0x20f441d4a2b8ec6 0x16223d8c7b1145b 0x21243bd4a2f88a2 0x20ec41e87f49463) (w 0x28ce36e883b8bd2 0x1b6251ac5cf0bd1 0x1d6c3f94a378c4e 0x1c5251dc1af1473)) (q (w 0x211a51ec73b108e 0x1c543f98a3f9092 0x21ba521c5e91483 0x2162522c9f509c2) (w 0x2022523c8e109c2 0x1ec4374a498e6a 0x28fe51f883890df 0xd123bdca210ef5)))) (q (q (q (w 0x8e43254a4b869a 0x293e01484c8949b 0x1324528c4971431 0x211c424882494a7) (w 0x139c275841294ab 0x296623a841294af 0x207a52dc7390ec9 0x19a43b58a5d906e)) (q (w 0x19a452e87be94bf 0x1fec3a4466987fe 0x297610282908e93 0x22ea530c2b707ad) (w 0x1c52531c9d30b5e 0x1ce44294a6590a2 0x1d823b2c7650e2a 0x22ea533c7811052))) (q (q (w 0x10542644a698746 0x29b6085834494d7 0x26ea537c4e10bd1 0x6b2538c5c90b96) (w 0x294c2654a7382c6 0x17242e788d694a7 0x29de127829294eb 0x223a463c8c71196)) (q (w 0x29ee2b58a798af6 0xf5c2f486d70d25 0x29f63d787f3104a 0x29fe4dd842d139d) (w 0xbcc3b388410f15 0x4cc0df478b83ca 0x2a0e1ab83329503 0x2a1622686170c91))))) (q (q (q (q (w 0x2a1e27284750985 0x1a7a544c3250da5 0xf2545c6a50942 0x11442b04025804a) (w 0x10a410f4a8d8892 0x13942094a8f8066 0x6ba548c449086e 0xc641804a938226)) (q (w 0x2a5e336869c952b 0x1d2a54cc6390d3d 0x2bc0dd474b906e 0x261c48080169537) (w 0x2a7e1df88e6953b 0x1fec3fc4aa1919a 0x179c552c7b51547 0x1f4641487d0954f))) (q (q (w 0x1f4a554c2df07d1 0x2aae3c187d38ff6 0x179a399c7330f29 0x21243f44aad9472) (w 0x1e92557c7f30fd3 0x21143cf4ab18e6e 0x1fb255ac75d1567 0x241400b4ab19562)) (q (w 0x2a9c1ea49059316 0x247c4d28016954f 0x25ac47a8016956f 0x2544478801691eb) (w 0x2ae60b4816b11e3 0x1dc41ff87310f89 0x2af621684c29577 0xf9a426c84d0e29)))) (q (q (q (w 0x2bc4d44abf84fe 0x2944d44ac1924e 0x1cd43c04ac3920a 0x1ecc563c295158b) (w 0x60c00681809593 0x60e48380168303 0x17244e649078826 0x2b362e489d89597)) (q (w 0x1ebc567c8490f21 0x1cdc3cc4ad1866e 0x1f82569c763066e 0x15443af87e1907a) (w 0x2b5e42487dc95ab 0x20b256cc7330ebd 0x5a416c6930e72 0x213a476c93711da))) (q (q (w 0x1e0638a87811052 0x1ce43c24937852a 0xa8a56ec29515b7 0xb141f34adf84a6) (w 0x85c1a54ae1877a 0x24ec2b5894895c7 0x2b9e56b87f295cb 0x7e23b1c7370ec5)) (q (w 0x28843ee4ae98472 0x1cdc3fc85e68fbb 0x2bae05281ba8e6f 0xa8a576c2c503f1) (w 0x24040fc4aef815e 0x1eec1ff4901937a 0x27c448f81f8937b 0x7943988770923f)))))) (q (q (q (q (q (w 0xffc18887c50e63 0x1dc605181ba8623 0x2bb2578c6c10dd9 0x1b145744aed8596) (w 0x76437686ef0c12 0x2bce2ad84ca95d3 0xf5257ac5c91209 0x5fc0df4af7954a)) (q (w 0x7640ee834a95f3 0x5ec0bb890495f7 0x28c0df4afd82fe 0x158a580c17b15ff) (w 0x6fa581c3f507f2 0xb4c1f14b05815e 0x297e52f81e4960f 0x6e2584cab30f25))) (q (q (w 0x21243e64b0b82f2 0x1faa586c7f30f9b 0x1f7e3ef8b0f908a 0x2c464fd86391411) (w 0x2c4e49882d31411 0x1d8258ac6c10dd1 0x1c644724b178fa2 0x2c6e38c89489633)) (q (w 0xf9a3caca1d0f29 0x2c761de8a1d85b2 0x2c7e0ec81dd0685 0x132426180570161) (w 0x2c8e1fa84389643 0x85c576831b0685 0x85c3104aed963e 0x2c9610b82a6963f)))) (q (q (q (w 0x1324263843900ba 0xe8c4604b27814e 0xf5451088469653 0xe8c45b48478e2a) (w 0xe8c4b14a2192ba 0x1bf44be4b2b917a 0xfd41fd8622965b 0x2cc63138610965f)) (q (w 0x5a515ca2b035d 0x5a474c8e91246 0x5a57dcb0315f6 0x238a47ec98311fa) (w 0x1c644fc4b338b9e 0x2cde12c82a2966b 0x299c0d74b39814e 0x2a443524b3b852a))) (q (q (w 0x16f41e181a2967b 0x139433b86a0967f 0x2d06284855e8d43 0x192210fc1d9043d) (w 0x2d0e351869f08a6 0x2d1618f86ad0609 0x2d1e10782cb0549 0x6ba428c7fb10a1)) (q (w 0x1c645034b498eca 0x18243754b4b8e3a 0xbec1a24b4d8c0a 0x114422b86a4969f) (w 0x2d4e24b84fa96a3 0x2d5626484cb08a2 0x1a0a5abc735104d 0x13ea5acc6070942))))) (q (q (q (q (w 0x204a5adc409081a 0x10c426448139092 0x7b40f983789093 0x2d7e15a83d696bb) (w 0x1c4c15a8ac907ad 0x2d86331869e9593 0x1a9434f84a10d01 0x21aa5b1c1f10482)) (q (w 0x2b0404f82051592 0x17342e489a912e2 0x8144e74ac180ea 0xc841e64ac9927a) (w 0x2d9e41c86de96cb 0x1a025b4c4cd0991 0x1e541994b6b8c0e 0x1e5414b4b6d852e))) (q (q (w 0x2dc6420872296df 0x2dce0f280030ece 0x254c465809f10c1 0x2dde2bd86dc96eb) (w 0xa5a5bcc2a90d45 0x1dec1ea4b7b849e 0x1c8c001477b8526 0x112459147238e4a)) (q (w 0x2df62bd85ea8e4b 0xa425bfc0310991 0x1c942634b81958a 0x9d413147258996) (w 0x1e7c422877c9707 0xd541ab889e8f3f 0x2e1e1e683e2970b 0x7b40f78b8985be)))) (q (q (q (w 0x2594127892e9717 0x2e362e689b4925f 0x2e3e2e485cd1351 0xa5a5c8c4e90825) (w 0x1ce43d34b93840a 0x1e9e1ad8b768e73 0x17da5bbc10b037d 0x6f22fbc1df0c06)) (q (w 0x1cd43cb4b958156 0x2e6623b84ca972f 0x29c423b85cb134d 0xae43494b9b8b9a) (w 0x189c36f4b9d89c2 0x209c39a87b2973f 0x1ece1ab88cc8e6b 0x209e02c80550375))) (q (q (w 0x20625d0c5370d9d 0x9ec15148199052 0x8cc151482984ee 0x20265cb88089747) (w 0x20525cbc24f0ca5 0xdb41f14815908a 0x2e9e27484c8974b 0xe125d4c6990cfd)) (q (w 0x17245614bab8e72 0x2b0e5c784ab0156 0x1a925d6c5c912ad 0x17244e74baf8552) (w 0x2ece2e489d09763 0x1f6e3dd88410fb5 0x2ed649582b510e5 0x2ed25dbc289056e))))))) (q (q (q (q (q (q (w 0x1c4c5cf4bb590ba 0x2ee637d897c973f 0x201a5ddc35b12fd 0x8d41a24807907a) (w 0x10b42654bbd843e 0x2ee42e48970977f 0x2f0602984c69773 0x2f0e01780330ac5)) (q (w 0x157c5e2c5350825 0x131a5e3c49f151a 0x108c2614bc9815e 0x2f360f982ea9797) (w 0x1a74351823d0c91 0x2f46378897c979f 0xa425e9c42f0ac5 0x198c5bc47958f2a))) (q (q (w 0x2f5605584ca96f3 0x1b425ebc52f0825 0x2f6637486ef064a 0x20fa5e8cbd11301) (w 0x2bcc2d34add95ba 0x2f6e23884c495e7 0x20263088809066d 0x191a5eec6250ddd)) (q (w 0x2f7e37486ed0482 0xa9a5f0c23d0ddd 0x20643294be384ba 0x2d641418abe97cb) (w 0x2d6605784ca957f 0x2b761028add173d 0x87a3c2c82d0f09 0x2ef41a5482d846a)))) (q (q (q (w 0x222c4408016973f 0xfa419083e69103 0xc5b887ba977b 0xbc45b947bb87fe) (w 0x79c00b4b7185de 0x2f9e15c8adc83cf 0x7925f4c0930375 0x9ec1f24abb9576)) (q (w 0x8144964beb87d2 0x1e4419b8bed93ee 0x1c4c1eb87af0e76 0x1e463ca83388e77) (w 0x26022fac6030be9 0x112c21a47958e42 0x2bde57b85e497df 0x170e2e1840d0b89))) (q (q (w 0x157a2e2c7fb1055 0x9043764bf18a1e 0x28e42f24bf38dd2 0x4540d54bf58356) (w 0xbdc1a24bf78bb2 0x2fee422875c97f3 0x28fe38a8a3f0db9 0x1eea5feca410bc9)) (q (w 0x18825ffc45f08ce 0xe22600c4530892 0x5445fb8ab5956a 0xcd456c81ae9807) (w 0x1a062528680980b 0x301e2ad85590a81 0xf2604c2df0d3d 0x8fc227c027089e))))) (q (q (q (q (w 0x302e31c86a4847f 0x30362a88ae70bd1 0x28943f5cbfb0fd5 0x1eea512c1630b32) (w 0x1a9227fc50109fe 0x1b7c1548bfb8c4a 0x1662607c36507ae 0x1a02608c46502a6)) (q (w 0x1a06352869d04fe 0x6aa609ca390bd1 0x20ec36f4c1582a2 0x158a60bc6270af6) (w 0x2e8c1534c19885a 0x13240158b209747 0x2f0602d8bc09837 0x30762cb8aaf0bc9))) (q (q (w 0x11bc39787ad0f95 0x27c2644c1f8006 0x17162e287f89843 0x12ca0b6c16d0375) (w 0xcd23fcc5e9161a 0x304c0d54c2395b2 0x49456a81aa9827 0x84c31e861c95ab)) (q (w 0x309e26885e8984b 0x87a614c57b0bc9 0xefc1f24c2b8466 0x1c5442887e2985b) (w 0x212c38a48518aa2 0x1f163e283fe9097 0x1f8a34ac6950dd1 0x49442847e38ff6)))) (q (q (q (w 0x30be39c885290a3 0x1e6a618c7150716 0xcd4429879b8f72 0xc42af4c338e2a) (w 0xb42614c358aba 0xd341f44c37898e 0x30d421b855c9873 0x130c61b84389877)) (q (w 0xd14017821e8873 0x58c6184c3d8686 0x310655785e6987f 0x1c52621c1250355) (w 0x1fc44194a5594aa 0x31161ff86bf0f86 0xd22623c6270c19 0xdb41a14c498476))) (q (q (w 0x313607883449897 0x190430e82350ddd 0x1efe3df83fe989f 0x186c30e80330869) (w 0x314e218862298a3 0x293630d8a4d0c45 0x132262ac6390dd1 0x58c1c54c578056)) (q (w 0x316e11c864698b3 0x157262ec1630b31 0x1f0c1ff4c5f8b12 0x19a613886688f87) (w 0x183430982290c6d 0x1f6e3ed83fe98c3 0x1c523f6c7fb0fd9 0x12ca617c387185e)))))) (q (q (q (q (q (w 0x106c5094c638836 0x3196216855c9427 0x6b2633c6390d39 0x105425b4c6980fa) (w 0x31b61aa83d698d7 0x17da637c36f0dd9 0x8dc01245f787f6 0x17d60ef85f4804b)) (q (w 0x872182c1dd0609 0x764111421d83b2 0x145e1fc85168447 0x1b42367c6090d9d) (w 0x77c2fc46d18c12 0x10d61fa84348bf3 0x97a28dc3f90a35 0x76c130425f83b6))) (q (q (w 0x98e0ed826284c3 0x145223ec3f708f9 0xfe428c451587f2 0x8860ec82208a33) (w 0x2a12183c1dd060d 0xfd421b4a858c0a 0xc0e0ee8302886f 0x2a22180c1dd0601)) (q (w 0x18243694a898c12 0x9960ed82648da7 0x19fa240c3f70901 0xfdc23f467f8c0e) (w 0x29461fb8a5088ff 0x192a323c6050c8d 0x181c341464b8c0a 0x19ee303867a8d07)))) (q (q (q (w 0x192233ec6070cf9 0x77454a46498c0a 0x2d160ee8b44952b 0x29d25dac3cf1769) (w 0x18245d04ac39586 0x2e0e0ed8b829743 0x2a3a5f7c3f517dd 0x1c5c51b4a8f83b2)) (q (w 0x18ce2fe8632946f 0x28d235fc6010d7d 0xfb42104a358e42 0x11be1f7846e8843) (w 0x18d2236c3ef08d9 0x17f431b46358bfa 0xbce0ea82f28c6f 0x19aa105c1d10415))) (q (q (w 0xfc4281466b8bfe 0x8360e8820c8a07 0x17c22f7c1d70bdd 0x173c54945f183ae) (w 0x1b60368b3e9527 0x2ea23d3c7190f4d 0x28c5f14b3f8c0e 0x29be38e8a6e9753)) (q (w 0x29ca548c3f51521 0x7543c54a738b9e 0x2bb61ec8aec8f17 0x307a5e3cb03178d) (w 0x445934c1f87de 0x2b065608a74964f 0x2ffa606c5cb1819 0x1c8457b4bff87de))))) (q (q (q (q (w 0x1fe62e687f895ef 0x304a27fc3f109fd 0x172460e4c138b9e 0x2cf61fa8b3c983b) (w 0x29f260bc719182d 0x13842f54a7d8e36 0x1cb6396800298e3 0xa397c72f0005)) (q (w 0x1ca400147278e4e 0xe39580028e53 0x792395c76703c9 0x1dac0f247678ed2) (w 0x1dae3b681e48ed3 0xffa0f2c76f03c9 0x1f041ff476d8f7a 0x1dbe429871487ff))) (q (q (w 0x1d5a38ac84f0e29 0x20f43a84757908a 0x1d4e3fd87528ea3 0x1d523acc7fb0eb1) (w 0x21043ff47558f72 0x1ef642087c68f73 0x1dca3a1c8410e85 0x210c39347739082)) (q (w 0x1d9e42187668e4f 0x1cf23b6c8430ed9 0x20dc394473d906e 0x1da641b87688e53) (w 0xa3dfc8370f7d 0x208c3b540039046 0xffe41183fe8ed7 0x1f2239fc7f10e7d)))) (q (q (q (w 0x1fc439647c18fe2 0x1f0e3f887c28e5b 0x1e723bcc7ad0ef1 0x1eb4397479d8f5a) (w 0x7660ec80168e5f 0x5a0f5c1eb002d 0x76c00b41df83be 0x7760ee801683b7)) (q (w 0x5a0f4c1e9002d 0x242c00b47ad918a 0x1f2648b80168f8f 0x5a3f8c913002d) (w 0x246c00b47fb914a 0x208e48780168fff 0x7e200bc85b002d 0x3c0fc40098012))) (q (q (w 0x4e00981f8801f 0x17ba0fcc8f903f1 0xfcc2f845ef87e6 0x17be2fd85ee8be3) (w 0x60a2f8c5fb0be1 0xfec2fa4183931e 0x17e630185f88beb 0x77a41bc2391509)) (q (w 0x263c0fc41df87f6 0x20f62508b3e83f3 0x1f1a3d6c8d10f59 0x26743e447c79326) (w 0x1fc64cc87f08f93 0x1ffa3fdc8ad0ff5 0x265441147ff9342 0x5e43280169047)))))))) (q (q (q (q (q (q (q (w 0x2892420c5d91885 0x1459348438baa 0x213e2ec8850908b 0x1f3a428c46518c5) (w 0x19243524853961e 0x216e5b5827f03da 0xac1a54865979e 0x3c00481dc914b)) (q (w 0x23161d183d2915b 0x2aea47cc4a50d45 0x2e7a317c62d0c5e 0x1eba485c00701e2) (w 0x155c1a2490f947a 0x12e458b81ac9227 0x246e02b8480922f 0x2daa4c7c4c90986))) (q (q (w 0x264e34e86a504fe 0x48c512c11d0e5d 0x1b0c62a4123835e 0x2c9e1dd83e6950b) (w 0x145a59fcb0f1095 0x243c1eb4c4381e2 0xf5c3d886de98c7 0x31ce00381848f63)) (q (w 0xd1263ac15317ed 0x292a63bc2ff0252 0x8cc1a14c7985da 0x31f6219856298f7) (w 0x31fe53287630355 0xf4a640c34d07c9 0x2c8c2644c83921e 0x1204642c057000a)))) (q (q (q (w 0x4642a74c878872 0x322e01581d89913 0x18ca536c2ed14d9 0x32363b38633901a) (w 0x29aa647c0990379 0x6f2535c55100ea 0x9ec1744c918216 0xf9a649c3e907ca)) (q (w 0x157a64ac2d9075a 0x1cd43494c9789fa 0x3dc485473587ae 0x68407381089217) (w 0x1f6c28140e7834a 0x108601084208a07 0x16ee2dd85bd0825 0x24b22dec7311041))) (q (q (w 0x146a3edc9310de2 0x20862b0855d01e2 0x3266214863b0c35 0x186a64dc2e307cd) (w 0x114c34f4c9d8852 0x10842594c9f8d46 0xc4c35f4421896a 0x12ca189c6d90dbe)) (q (w 0x1cba243c48d090e 0x12dc2598047003a 0x328e26887c29943 0x16d63df87ef0b69) (w 0x31f23dfc3b7001d 0x124c33447ef826a 0x19a6313868d0d26 0x1872408c7311021))))) (q (q (q (q (w 0x2bda63ec623089a 0x10cc2b04ca58746 0x32a63d783d6994f 0x1a9a655c0f30689) (w 0x10a44104cad8cc6 0x18ec4c94caf8812 0xbf41a14cb1880e 0x32d658b84b49967)) (q (w 0x104a65bc34d07a5 0xfa22dbc5b90b6e 0x10ac2b045b985c6 0x1cde39b8a649973) (w 0x6ea65dc36f07c5 0xcc10e4cbd80ea 0xc1265fc61d0c36 0x33061a583490632))) (q (q (w 0x31aa661c12f0436 0x33160df856100ea 0x104a528c52d14a1 0x15fc2094cc78c86) (w 0x18fc30d4cc98b02 0x327631f8c9c9997 0x304a666c135194d 0x14ec5ec4ccf822a)) (q (w 0x14d424f8a1899a3 0x334e36886ec9433 0x3356365836b0dd5 0x335e204845317b1) (w 0xd2a3e5c72f0f95 0xdac3764cd985f6 0x33761b886ee99b7 0x191434f823b0ddd)))) (q (q (q (w 0x7bc3684cdf8cda 0x13343524ce18c8e 0x2ffe08f8bfe99c7 0x32c266dc6c519b5) (w 0x44c0d54cb188a2 0x339e1d683e299cb 0x1caa64ec5f31939 0x7040dd4ce98f72)) (q (w 0x8f43234ceb813e 0x19be337841299db 0x6ea677c42d0c35 0x293c2b04cf1813e) (w 0x1b245ef4a4f885e 0x14c42094cf38812 0x26c04b88e899eb 0x191431c821e99ef))) (q (q (w 0x32262b68c8899f3 0x33ee20484231041 0x306267ec055098d 0xafc3984cff825a) (w 0x4940d74d018576 0x341622e84c69a07 0xf92683c1c707c9 0x12645e24d0986de)) (q (w 0x29943f68598978b 0x343622684c29a17 0x157a687c47b098d 0x344e2898d11825a) (w 0x2af468ac49b0d39 0x160a68bc4e50c72 0x14b42c14d198d86 0x347623984c29a37)))))) (q (q (q (q (q (w 0x264a68fc4e51721 0x348620984e90c86 0x157a5e5c4e91795 0x1bec2404d238a26) (w 0x349e26687369a4b 0x10b455e891b0991 0x34a62b28bfc9237 0x132c695c05b0375)) (q (w 0x34be211898e9a5b 0xc0242dc49b10b5 0xa0c1f34d318636 0x34d668a89929a67) (w 0x264a42dc85b179d 0x1bec37c898f089a 0x2f5a69bc4e9080e 0x10542a84bd78932))) (q (q (w 0x34ee3e188329a73 0x17a269ec5c50bd1 0x13042d34d3f8ad6 0x86c6294d418ac6) (w 0x350e10d862098a7 0x351610d84310c41 0x31926a3c52d0a35 0x3526216856101e2)) (q (w 0x352e07a80ed1831 0x353630d84571499 0x872665c4251995 0xd7c3984d4f8466) (w 0x1b7c34583d69aa3 0x2a8c51687af0bd2 0x354e532884d147a 0x29bc2e2c5c50d25)))) (q (q (q (w 0x4a40dc4d5589c2 0x2ac655883889aaf 0x1bb26acc2ed0685 0x44c6024d5b8d96) (w 0x357639c8388980b 0x1bba6afc6390c35 0x19843824d6186ea 0x359615483e29ac7)) (q (w 0x1bac6b3c5370da1 0x35ae19386ea9ad3 0x1c26b6c09f0379 0x5642cb4d6f893a) (w 0xbc07881d89ae3 0x35d621785609ae7 0x9bc24885270621 0x6460c981910456))) (q (q (w 0x15820c9c3651291 0x220a137c7cd18d6 0x1202188c9490af6 0x132a248c4cb09ce) (w 0x149e5e9842f0b46 0x10bc2b0852d14a5 0x57c3974c6b97a6 0xac43954d7782b6)) (q (w 0x5843964d798556 0x123c3354d7b82ba 0x32962d78ca49afb 0x35fe1cf835d07a5) (w 0x360615582b103c9 0x353e015829b1a9d 0xa8a6c1c5af1839 0xb241514d8585aa))))) (q (q (q (q (w 0x362637d89469b0f 0x8841534d8b927a 0x2e0c1534d8d9746 0x98c14f4b83854a) (w 0x251c378894a9b1f 0x364e37b82629b23 0x1a8a6cac2d50549 0x2bc2644d978cb6)) (q (w 0x310e2968c429b33 0x152a6cdc4970901 0x12d23efc59b0fbe 0x10242c34b0d961a) (w 0x34ec18945858b0a 0x2c9e16b8b268b0f 0x299269dc3b707c9 0x2841524d9d8e42))) (q (q (w 0xadc31387b09b3f 0x368611c82208f63 0x1a8a6d1c1c507d1 0xae41494da584f6) (w 0x54c2ea81ac9b4f 0x36ae29886ce9b53 0x2cca6d6c39d0711 0x131253aca750df6)) (q (w 0x1322599c42f0136 0x1ba26d7c42f0136 0x33845ef4cd199a2 0x35cc2b04bd997b2) (w 0xb245a14ce18aba 0x1b9c3244db183da 0x1c4c3c282949b67 0x2e3c37d8b8c8f0b)))) (q (q (q (w 0x36de24b84f49b6b 0x36e60958179037d 0x15826ddcad107ad 0x10bc5e98dbd9a8e) (w 0x370607781dc9b7f 0xbc5ac8b9b1705 0x29d400281310062 0x366e6cd84c89737)) (q (w 0x1645c14dc396b2 0x29442b04dc5854e 0x2d646e3c4c914a3 0xf4a6e4c42f17a6) (w 0xe8c1aa8ad195a2 0x4ac5854dcb8e26 0x373622584369617 0x2dca6e7c5630abe))) (q (q (w 0x85c1a44dd184d2 0x146424f85a69ba7 0x187434d8b5b09f6 0x1bec15285f90196) (w 0x112459182170dfe 0x2a7423c8b591792 0x4cc094812f130e 0x2bc0df81bb0b96)) (q (w 0x6fa28cca751b6a 0x3428c8dd58276 0x375e53a8db5015e 0xb4c0e789e90b6d) (w 0x156c2d3849f09f6 0xa940658dd70df6 0x4405781bf0376 0x11e45ac8bc90892))))))) (q (q (q (q (q (q (w 0x2b426ebca751b6a 0x259a568c713170a 0x252c5688dd99652 0x33441e683e31772) (w 0x7c411a86f50b6e 0x169c129829903de 0x36346d082210e06 0x1bec216855b0ab2)) (q (w 0x4405781bf0216 0x11e45ac8bc90892 0x1bec4e24ad183f6 0x36d42e58dd715a2) (w 0x271228cc51914ea 0xa9a568c6fb0b96 0x2d62668c1db03b2 0x33426ebc3f507ee))) (q (q (w 0x2bc28c8ad11b72 0x146653a8db51bae 0x6fc28c87031735 0x14666da8a75015e) (w 0x10bc5e985a316b1 0x5e46688b9b15a2 0x2bc28c817f02fa 0x146653a8db51bae)) (q (w 0x168e05781311b91 0x36325cdc2d3039d 0x1324263842d00ba 0x376e3788acc9b93) (w 0x172428c8ddd93aa 0x36ee1aa8dba8a33 0x2412696c0a51a59 0x2b0a6efc1310256)))) (q (q (q (w 0x377c0de81b91a96 0x2e3c2168a751a5a 0x8e410e4de194e2 0x2b0a10ec61b0c46) (w 0xd544484de381ea 0x255c6e588b29bcb 0x377c57e889102d6 0x2b040de81bb0216)) (q (w 0x379e2178ac1879e 0x158a560c1311581 0x2b040de81b91bc6 0x29d41028de51bce) (w 0x14644938a71171e 0x2e7a560cde11762 0x6e456180ab01e6 0x146453a8133037a))) (q (q (w 0x378e6f08a71171e 0x275c3528be713a5 0xd341ba823b0482 0xf9438583cc97cf) (w 0x189431389d70dd6 0x379627082b90f0a 0x2f9c6f28aa913a5 0x2f9e10281ef03da)) (q (w 0x184c2f686bb13a9 0x4c3bf8327100e 0xf9415482d9052a 0x249c649820507d2) (w 0x1842d887ba9bcb 0x17ac4488483022e 0x2a8c66483370182 0x1e0c4eb87330e92))))) (q (q (q (q (w 0xa5456e86290efe 0x1c4c27082b90f0a 0x262448189cb1316 0x1b4a314c565040a) (w 0x1aec29b83250dca 0x184c2f689d50de2 0x36cc35246d3900e 0x1b4c3bf82950552)) (q (w 0x37941a6862913a6 0x108c25f856517ce 0x22cc2b1855f082a 0x2bf40b480f301ea) (w 0x377c06b886b0372 0x294561809f0156 0x2e3c5658a7500ea 0x1464493820514e2))) (q (q (w 0x2b045dc8de11762 0x2d92314cde3127a 0x1bcc4e983e70ce2 0x17b443586610572) (w 0x105411f8613019a 0x93c15489d11a5a 0x1340b58b93052a 0x255c0dd805b00b2)) (q (w 0xcdc3cb8a49158a 0x8140de810b069a 0xa346d683e68da7 0x2d941f3428d8552) (w 0x1bcc55f86710d32 0xa4412789d10cc2 0x184c2f68957051a 0x1b4c5e08d2d082a)))) (q (q (q (w 0x1e4c5628a491566 0x8141a683370f2e 0x52c0de810b124e 0x6ec02d805902d6) (w 0xa443cf8388851b 0x275437c89d1049e 0xfa41f282a9073a 0x52c57e8957051a)) (q (w 0x6f40dd81311bbe 0x8145608bb90c52 0x37845d88de3127a 0x2e3c28c8a75124e) (w 0x1582146c5c914e2 0x18a62178bd30a5a 0x212234cc5ed0ca9 0x1e7c1c246d38156))) (q (q (w 0x1e4e09581b88f0b 0x22023cfc4570c41 0x188a481c88f0256 0x2b441464abf885a) (w 0x2b76216821c9583 0x1bec05280ab0f91 0x29d41468ac11616 0x2bf614686fb171a)) (q (w 0x6f40be81310f91 0x2b045858afd0376 0xa3653a828d0df6 0x5e4560c6fb0f91) (w 0xc141a24afd82fa 0x330410f81ef046a 0x29d457e8dda9617 0x29d457e85c913aa)))))) (q (q (q (q (q (w 0x81c0ff8b7295fb 0x2e362e48ddc840f 0x2bf45818acb18d5 0x149c1468a750366) (w 0xa3453a81b315fa 0x149c0df8a748a4f 0x2e3e5a689ec95fb 0x2f9e37c85f70cc1)) (q (w 0x13ea6d6c2b71b75 0x131c2118db3893e 0x2ee40e28dbb8996 0x11e41028af31b5a) (w 0x1c4c55b89311142 0x42c342828d0a32 0x149c0df81310256 0x362a566cacd14ea))) (q (q (w 0x149c5408acd0b92 0x362e37a8acd94ea 0xa426edc5c913a9 0x17244354ddd95b6) (w 0x2b343788dda9bbf 0x17244484acd9b16 0x249e2e489269b17 0x180c3028cef13b9)) (q (w 0x87423c81de93bb 0x1cea6f0c42d177e 0x7145dc82b706aa 0x250408586851b76) (w 0x2bcc37d88971252 0x2a046f087c708f2 0x6fc6dc81310a32 0x149c53a828d159a)))) (q (q (q (w 0x24a615b8c6c8e77 0x2d54636c6b318c9 0x1edc4948bb9038a 0x2eb412786551036) (w 0x117434287130dfa 0x2ecc2f6828d1b16 0x4ac57a847b0bf2 0x149c5408131043a)) (q (w 0xfdc28c842d14ea 0x2b3439d8bb1177e 0x36e62e4893c843b 0x3062493c519124d) (w 0x36e4493821d14a2 0x2ec42168bbf0992 0x2a0456689dd0e76 0x306210eca750a4e))) (q (q (w 0x1cee2168bbf1b8e 0x2946296855514a5 0x275a566c5c913a5 0x2a1c5c84dc78b92) (w 0x131a543c0110992 0x108c548841308ea 0x2a1e0088a87085a 0x93c1488b790ca5)) (q (w 0x131c22e847b1766 0x17ec5b94b79924e 0x1f2c2364b9187e6 0x19441f785930912) (w 0xe2403c8b910caa 0xa4203cc24f1726 0x2ecc1278079055a 0xf8c1ce8ddb0df2))))) (q (q (q (q (w 0x7146ef8b790d36 0xd440ea82f11772 0xce41a6835506b2 0x1e6c39c8815066e) (w 0x1844405880515b6 0x10542168bb1040a 0x149c5408db90956 0x42c10e8acd124e)) (q (w 0x2bd401f8d8b051a 0x29d457e81310256 0x141c6ed40798c4a 0x2bd454380790aba) (w 0x29d457e81310256 0x1e6565821d159a 0x376a156c2d919cd 0x1e603c8bad0dfa))) (q (q (w 0xd341ad86ef1b8d 0xfbe37c8dda86a3 0x1e9c4eb86c31bb5 0xcdc56788390b92) (w 0x14c46328bb1040a 0x2a1c08589270d7a 0x874566812b15ea 0x362c03c83511596)) (q (w 0x2a046dc8afd0262 0x17aa236c52714ea 0x15044c985a9099a 0xfbc6ed85070de2) (w 0x1d4c551814701f6 0x42c38983370f32 0x4ac57a8a87081a 0xd44565821d159a)))) (q (q (q (w 0x149c5408db90262 0x11b43748dc70af6 0x29d457e8d8b00f2 0x2ec453f862086a3) (w 0x150c1a881fb040a 0x29d42938a811b72 0x188203cc079124e 0x7ec1028bb1085a)) (q (w 0x172403c4351924e 0x2e4c05d829080f3 0x376c37e8bad049e 0x1e6456287530292) (w 0x249c10283370f2e 0x371c1ad85650216 0x362c5658a870afe 0x2ecc2938a811b72))) (q (q (w 0x4ac57a84cb08f6 0x13b46ef8a750262 0x2bf403c85590992 0xd4205dc21d159a) (w 0x28b419b86df0c4a 0x195440d88170f36 0x17e437e8bad049e 0x2ec5d88add0bda)) (q (w 0xd6c22e847b1766 0x15942ac8dc70996 0x1c4c54380790afe 0x2a046dc8acb0a32) (w 0x87456689270a4e 0x2bd40088d8b0216 0x29d457e81310256 0x22ec6e58bb880f3))))))))) (q (q (q (q (q (q (q (q (w 0x25846dd85b7038a 0x87414689e51136 0x2bcc3818a750216 0x108c1fa852700f2) (w 0x2a8c5be40bb8996 0x1c4c1ad83370f32 0x18444fb421d8b52 0x189419b87971492)) (q (w 0x282c37686e9069a 0x1054548853b043a 0x66402f421d899a 0x7d420882610b8e) (w 0x22721a8c28d0a32 0x378408580bb043a 0x1464540812b0262 0x131c2ac86fb14ea))) (q (q (w 0x149c03c8af30996 0x1bec54089470177 0x1bd4263849f06a2 0x2bcc53a86ff0e06) (w 0x2fb210ec0790a4e 0x378410e89470a32 0x1464540812b0262 0x149c03c86fb14ea)) (q (w 0x1f1c10280ba843b 0x87447488ed0306 0x1e409581311bc2 0x146453a85271502) (w 0x2ec23c87c88177 0x1e409581310df6 0x29d429381bf14ea 0x115c226856080f3)))) (q (q (q (w 0x1e603c8db48177 0x60e13c828500bd 0x158c2af802d1b99 0x2c2c0158cc0843b) (w 0x11b63c2829686a3 0x1226015802d0c45 0x2ac0528ac11585 0x149e53a80791b6a)) (q (w 0x17ac2c9c4e11409 0x18944f488750d02 0x1e0c4038aa30c22 0x1c4c1278b930efe) (w 0x1e46da809f00ea 0x27fc10285a914ea 0x1c0c4b186f50df6 0x1bec28c892d0df6))) (q (q (w 0x6d46a086fb13ee 0x36d42b184bf082a 0x149c288855f0aca 0xa3453a8079036e) (w 0x27c42db45c79b12 0xd242c4836f039e 0x157c29a84230b8e 0x144437a8d410ac6)) (q (w 0xa340db8b03036a 0x29d403c8db5013e 0x16242af45278a4e 0x142429a855e8b8f) (w 0x101c5468d2e8bd7 0x149e2938b8c8d03 0xfbe29386ff07dd 0x1acc0ef85111bb5))))) (q (q (q (q (w 0xfbc2168c190c46 0x2ac052828d036e 0xfbe53a80791b6a 0x76460c85131bb5) (w 0x2c0c6da80ab014a 0xfbc1468a75036e 0xbfc6ed452780f2 0x14642938223173e)) (q (w 0x2ac05283ef03b2 0xa3453a81b71606 0x2dd2293c0791b6a 0x1ebc1ea8b2918e2) (w 0x1c4c3c18a311546 0x15942d484ab034e 0x2ee45048bb50abe 0x108c2db83cd07c6))) (q (q (w 0x88c5cf82f703da 0x35042f58b3d046a 0x7c411c85630466 0x1bd42888c19043e) (w 0xfbc0ec85270e06 0x6d458180ab014a 0x29d46da809f036e 0x1e1628c828d00f2)) (q (w 0x2ed43c282951261 0x16dc1e683e31772 0x8d411c8233167a 0x2e7c17b81ed03e2) (w 0x88c10f85eb0846 0x1bd460c8d410ac6 0x76429385110e06 0x27c05583ef03f6)))) (q (q (q (w 0x6dc5818db5014a 0x29d403c8075036a 0x2a7203cc28d0a32 0x4ea111c12f0252) (w 0x6fa146c005001a 0x2b4453843ef8446 0x7ec6ac407980f2 0x2b6c39c8291070a)) (q (w 0xd0c0978dc08a23 0x109c5d345198692 0x264c22684c88a4f 0x18e430e45b789d2) (w 0x1e160fd82908bd7 0x1f2e0f68233170d 0xd0c097821f03de 0x13a45914805868a))) (q (q (w 0x1096212879e9017 0x1202337cb510cdd 0x1134591479f8932 0x249e2258b2291d3) (w 0xf12498c16b0375 0x18c5b943c58dee 0x23442c406180c2 0x1ec433406380fe)) (q (w 0x12da031c06311a6 0x2345a44a718836 0x134c58685e894eb 0x134c25a4a7f8e3a) (w 0x2b065d5876e950f 0x2b0e43a82d112f9 0x27a400780090f91 0xb2c16280089597)))))) (q (q (q (q (q (w 0xb2c16288ac959b 0x2b4613b8262959f 0x76c14f4af3853e 0x7640fc800f0012) (w 0x23c257ac00f0012 0x2bf64ad800f0012 0x12d257ac1f915e9 0x14c6454b7990a6)) (q (w 0x1fca5bec2a3053e 0x4c57e426f84de 0x2bd60098af495fb 0x16762ce852f0a35) (w 0x236c004800f0f59 0x23d246dc8db0026 0x25d4004800f0026 0x2e362508b6a970f))) (q (q (w 0x76a5c8c69f0d4a 0xa7c15282530152 0x31f421a4b938592 0xd2c0798d56974f) (w 0x2eb62f986229757 0x2ec611d8235053d 0x2e0a5d9c52f0a2d 0x36c25dcc2a704aa)) (q (w 0x2a40df4bed8cea 0x135427089b298e3 0x35062d788c09917 0x8726acc215054d) (w 0x14b42c44d898fde 0x22fc2bd887a9b17 0x275c2bd889090f7 0x36e605d86489b6b)))) (q (q (q (w 0x11fc6ddc5a70e09 0x305e2708c1688ff 0x22a26e3c4bf0ac5 0x19b434f4dcb8b5e) (w 0x2a411a82209b9b 0x258a6edc2a3053e 0x17ba6efc9670de2 0x119425948039006)) (q (w 0x37860b487928967 0x1e4a6f1c5131b9d 0xcc6de479382ee 0x4c46384de59786) (w 0x37a60998afa9bcf 0x2bea6f5c2150695 0x37b609980930132 0x2ac0168dbd1b11))) (q (q (w 0x36f60bd817f15f6 0x146a6f7c1a3039d 0xb40df4df18dfa 0x37d605a81be9be7) (w 0x4c46f94df79b82 0x15842968df09be7 0x146c2e34df18ac6 0x27622e3c407081a)) (q (w 0x15ec44e4d419a82 0x37ee29a85c09bf3 0x119e233845f09fd 0x66c0cf84a700e1) (w 0x37f601781bc894f 0x18726ffc37507d1 0x380638086fd0bf2 0x380e014802f0549))))) (q (q (q (q (w 0x1bac376845718b5 0x102462d86ee9c0b 0x381e70286d10a6e 0x13de27b840709f1) (w 0x1eb227cc40d09e9 0x179a704c0970136 0x1541314e0b89a6 0x8d40f68bb1054a)) (q (w 0x189c34742358476 0xf8a706c2b71763 0x1c845fe4e0f8762 0x1b245f94e1180f2) (w 0x385637888e29c27 0x1b2c38883210dd5 0x386623285989c2f 0x28a2278c4f10825))) (q (q (w 0x1c21b4a298552 0x192a70dc51b1042 0x3876373824108ae 0x61a70fc24f0ca1) (w 0xdc55d4e2180b6 0x7cc1e540378072 0xdbc67340398792 0x2c8c24c898e8793)) (q (w 0x1c6450743cb8872 0x31d451c85e28933 0x1c4e2b687130b5e 0x31d62dd83c30e21) (w 0x318a711c36f0685 0x342a712c72106aa 0xcc6704d0b82b2 0x38a6229864a9c4f)))) (q (q (q (w 0x38ae0fa82831685 0x227a716c36f0ddd 0xfa2717c56b0ada 0x38ce1658e3186da) (w 0xc125d5c1291755 0x1ac618f86b101ee 0xa8a71ac341054d 0x38de22986470d36)) (q (w 0x29e67178a79138d 0x38e6446856d134d 0xd1271dc31f0685 0x2bec54e4e3d8d62) (w 0x15742268c3a9c7f 0x22662b688989c83 0x2714721c56d1139 0xb141de83e29c8b))) (q (q (w 0x392602a829e9c8f 0xd241a180ef0609 0x393633f87109c97 0x3722727c6f911c5) (w 0x39241524dc9814e 0x1bac29b866e9c93 0xd0a337c6ef1722 0xa92728ce4b071e)) (q (w 0x38fa729c23d0472 0x4cc540817b02ee 0x23a471b84c89cab 0x16de20385b69caf) (w 0x396620384811435 0x1bba72dc6451721 0x2d3a72ec55d089a 0x28c59b4b4f8252))))))) (q (q (q (q (q (q (w 0x15943778a78966f 0x18142c186e89cbf 0x398620586090822 0x28de51b8a3d1071) (w 0x2a9a039c05100e5 0xfec2fc4aa78746 0x20f613f883c8bf3 0x310a6b9c3f91ae5)) (q (w 0x3d42ce4c438aae 0x35be0288d6e8b3b 0x33da62dc60518b5 0x4cc1114cf78142) (w 0x2f161fb8bc48447 0x38225ebc3f917ad 0x175462e4e09813e 0x22b600988ac98bb))) (q (q (w 0x37aa5f6c1f517d9 0x174c6084deb826a 0x21462e988509823 0x340a634c5db18d1) (w 0x173c6ce4d038bb2 0xfbe54083ee9b3b 0x3832705c71d1c15 0x1c841e94e0d8e2e)) (q (w 0x39762c08e5c9cc7 0x33ca281c3f10a05 0x1c6614cf38822 0x37260028dc89987) (w 0x3812528c3f914a1 0x7d463a4e05969a 0x36260148d8898eb 0x28da72dc1ed1cb5)))) (q (q (q (w 0x17443ef4a378e2e 0x31ae0058c6a8fbf 0x18ba103c1d1040d 0x1764091462f8bfa) (w 0x303e38d8c0e8247 0x3222456c1f91159 0x160467d4c898b96 0x2a1e2e68a8699f7)) (q (w 0x382a6f8c7031be1 0x17246524e0b8b9a 0x29fe2e68a7e994b 0x24a26d8c1f51b61) (w 0x2bc6e149298e3e 0x36b638f8dac9b87 0x395a3d8c71f0f61 0x1c5c3344ba39746))) (q (q (w 0x395e1d188468cd3 0x12da732c2790cfd 0x172c20d84d500fe 0x1ca43a380908b97) (w 0x16c2cf84809ccf 0x256e4ad8afc8b3f 0x1a7a57ec2151981 0x2b4414e4e698dce)) (q (w 0x4040b484a695a3 0xf92253c00d076e 0x2dda735c3731ad6 0x9cc55d4e6d80ea) (w 0x31ce0028c729577 0x3682737cb5d07c5 0x1792738c0330c2e 0xee41f14e739546))))) (q (q (q (q (w 0x2bd473bc3691ceb 0x26e426a88789cf3 0x215c26a88ae9cf7 0x39fe13c82629cfb) (w 0xf8a740c29f1c92 0x101c5b54e8386d2 0x3a1e37a89709d0b 0x2fe2744c41b0c21)) (q (w 0x202c5ac4bf98252 0xc6c1a2480b9792 0xc14003821e96b3 0x3a2e18d8e511793) (w 0x3a3630286070d3d 0x27ea747c6b50bf1 0x1a7a748c9b90836 0x12fc311470f8e1e))) (q (q (w 0x3a5621b85609d27 0x2d0a74bc6b50911 0xd2274cc217041e 0x3a143244e9b8052) (w 0x3a760b48d569d0b 0xd2a74fc2171c09 0x3a8e0948ea185fe 0x370c752ce591645)) (q (w 0x3aa602e87249d4f 0x3c755c1f903b1 0x3abe74f83489d5b 0x131c20a845d0fbd) (w 0x3ac602c8b7c8fbf 0x192a759c65f0bf1 0x2c7a325c61d18fa 0x4a75ac625082a)))) (q (q (q (w 0x189c5074eb797f2 0x32ac6ab4eb993f6 0x16bc4354ebb8252 0x27dc20d89b49d7b) (w 0x3b0605084c89d7f 0x18d2616c1c31859 0x105431046359022 0x3b0e2fc861a9023)) (q (w 0x3942762c6f11c95 0x70c69d4ec78466 0x3b2e05585269d93 0x76220cc41909fd) (w 0x3342766c519042a 0x1eb2767c129025e 0x2dfa3d6c0ad014e 0xbdc1a14ed1815a))) (q (q (w 0x1bac18f83449da7 0x27dc3138a0a9dab 0x3b660098cd09daf 0xb2c0fc8acd001e) (w 0x4c3ff4edb858a 0x27b64f68009001e 0x26025d3cba70c45 0x4a46554edd8de2)) (q (w 0x1423d87249957 0x3b3c6558b049dbf 0x32ae6eb80af1d9a 0x2c54e82231605) (w 0x3b8e76b86929dc3 0x1952772cb5b0b05 0x13344324ee788ca 0x1b1e36386ba9dd3)))))) (q (q (q (q (q (w 0xd0a775c5310abd 0x119465a4eed841e 0x116e22d803c996b 0x722777c57f18dd) (w 0x2840674ef189da 0xa9441b84c89de7 0xeb41d58af49deb 0x3be616c83c89def)) (q (w 0x2b2a5d2c2df1749 0x3bf64f48efb8026 0x19ec037c06f050d 0x3c00981de9dff) (w 0x192a780c6030012 0xbd44564f03842e 0x3c1e00981d89e0b 0x339a784c1f9001e))) (q (q (w 0x135c4da4ce7858a 0x1dac3d54f0b90ea 0xdd416583e28ed7 0x191c2298d0c8f57) (w 0x3c3601984c89a1b 0x5360a7814d0e5d 0x238a0a7c1110e5d 0xbd41cd4f0f85fa)) (q (w 0x71c1f343b38766 0xebc0b7839a9e23 0xebe018834882df 0xbc1088f050689) (w 0x3c5668087c49e27 0x1bb278bc5590271 0x3a6a78cc6c90a6a 0x11443774e9b8056)))) (q (q (q (w 0xbd43684f1b88a6 0x5cc1d946d185fa 0xe6c07683448767 0xae442c4f1d85f6) (w 0x3a167428b909e3f 0xd0a790c12d0689 0x84c7824f23842e 0x38b2792c3450692)) (q (w 0x3ca63228f279ad2 0x1bac795cd670ddd 0x3cbe0998dd29e5b 0x3cc61b583711e01) (w 0x240e2a181311205 0x3cce094812f1101 0x220277ac0af1de9 0x2444a800f0026))) (q (q (w 0x244114895912a 0x208e4f08013001e 0x2786009800903b5 0x4c007800911f9) (w 0xb7c1f149ad935a 0x3cde34b86ea9e6b 0x1fc2328b0d0bc5 0x1e447e84d5161b)) (q (w 0x241434d85650986 0x16a437586ed132a 0x3cdc38886f30dea 0x541fb8923002e) (w 0x23f600583f50022 0x2184263807f12a5 0xa4414a824f00ea 0x178c26a89b49e73))))) (q (q (q (q (w 0x184420a88750986 0x201c55189f700f2 0x3ce679c877f0f06 0x3ce44a3820513ed) (w 0x41c1944f3993fe 0x1f6c2b28f389e77 0x4c67c8ed29e73 0x14640e44f3d800e)) (q (w 0x3d060a888b29e7f 0x1d827a1c1ad14e6 0x18c4b18f43158e 0x7ec01781bf1c2a) (w 0xaa461b8e9b1e7e 0x6143e4807905c6 0x1bc41548f391e7a 0x18942d486f50de6))) (q (q (w 0x16ec5e286390d36 0x1b545c786eb0c86 0x3cd417182d911fa 0xf9438886ed0fb6) (w 0x2b1e58386f707c6 0x2c2c2c181330391 0x2f141838f3a978b 0x2b1c002800d001e)) (q (w 0x1bb432186390b76 0x1c4478c8b8f0dd6 0x23f436a86f70de2 0xf8c17182d907ca) (w 0xf8c79b8b071e6a 0x2b1e31c8cbe91fb 0x182436086cb1df5 0xf8c16c8f3511fa)))) (q (q (q (w 0x2b2e3788aca91fb 0x1b545c78bc58026 0x3c6647e83b9077a 0xe1c12781511171) (w 0x3d0c3ae8ab3070a 0x191438586ea9e6b 0x1baa47ecf1911fa 0x16bc5864f198d82)) (q (w 0x22a44ab886112a6 0x3d02586c07912be 0x543e44f3782c6 0x2f1279cc00b0022) (w 0xdcc5e2c6070cea 0x2b2a79dc8fd06ea 0x2b2e47e837306ea 0x2b2c00986f113d1))) (q (q (w 0x2b2e47e837506e6 0x72279ece8d15e9 0xa9406284f5015e 0x1c00a822118ea) (w 0x7a41108e489e7f 0x88472487c89e83 0x1c4c63888e29e8b 0x275444e89c50e6e)) (q (w 0x6142978c35117a 0x2c7018c750826 0x7d403c8f45000a 0x127c2d484cd193e) (w 0x127c1f38f3f0d46 0x1bdc38886f50fb6 0x1a8c37186390dce 0xdd41b7869f193e)))))))) (q (q (q (q (q (q (q (w 0xef437882d911fa 0x1ba61acf3b1596 0x1fc4da406f84ca 0x494089888e98e3) (w 0x9960088264911f 0x22744e287130e6d 0x238c03c88bd13aa 0x1704202852f1876)) (q (w 0x13342d481c709da 0x9941434713893e 0x20220ccc19918ea 0x251c4fb8265840a) (w 0x24cc12789429013 0x15742cf8dd49e7f 0x42c2af459f8996 0x167c20a8b231012))) (q (q (w 0x1bc002800d014a 0x14bc14484f50392 0x1c4a037c49f0b82 0x1b9c0cc806f038a) (w 0x1a8c1f386250c72 0x1bd4384869f193e 0xdbc1a686f70de6 0xef437882d911fa)) (q (w 0x30d41448f3b1596 0x1c44371869e80df 0x2b2c16c83bd00de 0x3bea037c8fd1e76) (w 0x1c4416c8609064a 0x6663788c090d3e 0x2ff2192c7190e6d 0x22142cfc7190af6)))) (q (q (q (w 0x167c44e45c180f2 0x1c4e505859f80f2 0x243fd85af1209 0x22f2404c00f0026) (w 0x2b2e4ea88fd8b5e 0x1340384c098e26 0x3bea61ac1a5033e 0xb8c6048c350646)) (q (w 0x3026303823b07be 0x37e46eac7191485 0x282a77dc0791416 0x2c7134f3b8af6) (w 0x98c1514e27800a 0x228a7a2c0050056 0x22a27a3c15902c6 0x4544aa4f4982a6))) (q (q (w 0x24ea7a5c8851196 0x223e4478883022a 0x302435284cd1df5 0x1bc0cc86750ce6) (w 0x1c3a0ccc6f10dea 0x299c539493b87b2 0x1c642f04c098526 0x2994551889d0af6)) (q (w 0x133403c8a0b0e32 0x6642d4870d0d3a 0x666378806f1276 0x1c3e0cc870f07c5) (w 0x12d249dc3b907c9 0x30f2555c2931556 0x1ec6044e8b9d16 0x4cc39289b49813))))) (q (q (q (q (w 0x119430e8349025e 0x166403a81fb08ba 0x2b143f68a770522 0x93c03c87a30f4a) (w 0x1c642a889c69e9b 0x1e0c3f08aa30bca 0x397c14884150efe 0x42c09981fb0c36)) (q (w 0xbb41a28343187a 0x93c03c8f4d0716 0x56445e48fd91fa 0x37743b748fd91fa) (w 0x22dc38c82051bbb 0x3d3603c88bf114e 0x2b1438a87191415 0x8144fc4f4f80f2))) (q (q (w 0x3d3c148859f1292 0x23f465f8f4d0b5e 0x17e403789ff049e 0xb7c15486f10de6) (w 0x30b438782d30fb6 0x135458641998332 0x258a47ec86112a6 0x275437b86f10332)) (q (w 0x30220ccc6f10dea 0x21d447189f9849e 0xb8c1548b0d93fe 0x1f6c0cc89d512c6) (w 0x1bd4378870f05a6 0x1a920ccc6f30dee 0x23451d4c0989da 0x176c48b4f4d9c16)))) (q (q (q (w 0x3d3e0928336922f 0x33927a8c34d07c1 0x7141f34ce582a2 0x3d5629b8a889ea7) (w 0xf4a7abc2b707a9 0xbc419c4f5986aa 0x3d760468b3a9eb7 0x3d7e30486050dd1)) (q (w 0x12d420d846513e5 0x21744bd4f61896e 0x8144f9485d976e 0x3d8e14a8a771286) (w 0xf9a631c35718c5 0x2d3c7664f6585a2 0x2746c24b37966e 0x3d9e16b83e6969f))) (q (q (w 0x682558cab10b31 0x1ec0d64f698b52 0xd947314f6b82c6 0x20d668088349edb) (w 0x832613c577184d 0x1dcc1488293003e 0x26c42447738e56 0x3dc603a8d049edf)) (q (w 0xa8a7b9c09d0375 0x3ad425b4f75814e 0x3dde0568b829d6b 0x3de605682150549) (w 0x35ca5f4c16b17d1 0x11dc61b4f7b88f2 0x3dfe23c84c69efb 0x1baa0afc15f0e45)))))) (q (q (q (q (q (w 0x9e45c84f818c72 0x35743b74f839532 0x173e2e78c829abb 0x28f2641c5651509) (w 0xf4c3d78f8580f2 0x3e2603a82a49f0f 0x3e2e36283730dd9 0x1c8a7c6c3731d91)) (q (w 0x9141504f8f8242 0xc6c18c8b068543 0x3e4e37889c89f23 0x3c527cac27d0335) (w 0x1fac6084f1589b2 0x3e5e0158da09823 0x27127ccc5af1ae1 0x36cc2634f939f26))) (q (q (w 0x373411a4db39436 0x16bc73942418482 0x16bc39b4e738f4a 0x3e761de89009f37) (w 0x1a8c5a884a50825 0x3e7e1718c08894b 0x1cac0adc15b02bd 0x3e3e08d8f8e82bf)) (q (w 0x93410181fd16e1 0x93c5604247848e 0x2b063648d1e849b 0x1cb27cec3b91f39) (w 0x1a8a7d0c0870102 0x223c46a4fa38cda 0x129629a84a49f4b 0x1dba7d3ca670525)))) (q (q (q (w 0x4446bb4fa980f2 0x1db43f3857c9f57 0x1a9433b8cc68afb 0x13bc27847e78d46) (w 0xe12663c7e709e3 0x380c6e04fad849e 0x85c6e983431c92 0x381418f8e069f5f)) (q (w 0x90616782409f63 0x33b26c7ce491b1d 0x33b65788f1908ae 0x1b2c32384570dd9) (w 0x1fc25a4fb399aa 0x3ede0fd83469f6b 0x1b6c36f85250d7d 0x16f62de866a8a4b))) (q (q (w 0x19ae0d2853f0d9d 0x1a4a35fc45d0989 0xd0a52ac62714aa 0x29ca7dcc31b0642) (w 0x11945cb4fbb811a 0x3ef61078e4a972f 0x1e1612787850c39 0x1a7a7b8cf710ca5)) (q (w 0x1ca43a0466f8cde 0x18e41698c3c8e83 0x28ec2f44fbf86de 0x3f0e1648a049f83) (w 0x299e0d78a67052d 0x154a7e2c72d1b01 0x1dea1f6c3ed07e2 0x96c72d477b856a))))) (q (q (q (q (w 0x3f1e15e83d684b7 0x308c4204fc986a6 0x1dac1d34c23824a 0x1dae2708a08874f) (w 0x3f2e141827b1531 0x105c2b484d11819 0x283c73d8d3e882f 0x219c26988729a7f)) (q (w 0x54c5fa4c8b9916 0x3f3629d86d097eb 0x160a7e7c07d1691 0x1bb4375853508ae) (w 0x191417086a49fa3 0x64c4414fd389da 0x2eec4434193970a 0x7ec4084b85970a))) (q (q (w 0x223c08c887c9023 0x2340d74bbb8a86 0xb3410782a49fab 0x3f6615b88469faf) (w 0x27860fc800f13c1 0x3f6e3f685450b2d 0x24da7eec6750d45 0xb844564937840a)) (q (w 0x3f6c63f42e185b6 0x2fd27edcbfd14ca 0x163c2a74bf58b5e 0x29945fe8c7f0fc6) (w 0x3f863128ce29fbf 0x382a7f1c1d90685 0x274a2e2c4d30b8a 0x16d27f2c8bb02a6)))) (q (q (q (w 0x16bc60849cb9396 0x274c4fe808d035a 0x3f9e45d88e11fca 0x30462d78c111b51) (w 0x16c62d985b10f89 0x16ce12281fb052d 0x31fa7edc1631fb5 0x84c7254fe982c6)) (q (w 0x18042fe86d89fd7 0xd8c1d081e48c03 0x2d7c42387c306be 0x35441e94fed89be) (w 0xd341a44fef8b62 0x3fc614a83d703f6 0x24f27f9c6390ddd 0x186a7fac9bb024a))) (q (q (w 0x16627fbc3fb07ea 0x212c39b8b0f090a 0x3c1461e44858b5a 0x1400381869ff3) (w 0x3ff60b189329ff7 0x27e27ffc6c90dd9 0x8e47255001856a 0x3f8e0ee8fe2a007)) (q (w 0x3f12497c92f1401 0x3f1615b89e3132e 0x318a3a6c74d024d 0x31fa802c71b056e) (w 0x21c7d08d7b023a 0x3f6638f8fd89af7 0x26da803c6d10dd9 0x1fea804c93906ae))))))) (q (q (q (q (q (q (w 0x402e00780090026 0x40362b484d11485 0x3c00480130fe1 0x395e3908e56a01f) (w 0x2e42808c5ab0f89 0xcda809c69f0506 0x59c39650158216 0x133c27f501782ca)) (q (w 0x406e36286eaa033 0x6a439784850f89 0x30fa80ec081010e 0xbb417e894d049e) (w 0x153c20c8550987f 0xc4e31683128833 0x1cbc2d588330f8a 0x106408e8bfd1af6))) (q (q (w 0x20e42b580870102 0x106642687e1147a 0x15ac20c85ad17f9 0x18b61278c588833) (w 0x1a7a62cc5af1155 0x11ac2cd4d7b8506 0x9d44f0446b82c2 0x407e0a881ac84eb)) (q (w 0x280c4fe806f1401 0x408e39c838aa043 0x21c2812c56b147d 0x409e4af88df1ed6) (w 0x237c45c808d203d 0x3d0a80fc95f1362 0x255c4d488d7011a 0x40ae16c8f00a053)))) (q (q (q (w 0x2ab62d78aad1b51 0x40b61de83b913d9 0xa540d68f1f11c1 0x40a278fcadb14b6) (w 0x1c74504502f9b52 0x258412789fca063 0x259c53988e6a067 0x7bc0f982e8a06b)) (q (w 0x2c365868962a06f 0x40e64a9808d1195 0x219a236c24f08d9 0x2ab281dc9b30572) (w 0x40bc454503d89a6 0x274281fcf43205f 0xb641f149d1a04e 0x22147dd887ca04f))) (q (q (w 0x3f7a820c88d1122 0x24127efc56d022a 0x410e009800f0012 0x22fa822c4e11485) (w 0x722823c9d717ea 0x41261f283e305c6 0x26da807c9e5201d 0x407a825c88d0af6)) (q (w 0x1ff452d902908ca 0x3f9c2698a7f0bd2 0x407e046903c9fcf 0x274a81ec08d1fcd) (w 0x410a826c9611f76 0x15ec4b249cd939a 0x412c8208fbb2087 0xdac6ad50419b6a))))) (q (q (q (q (w 0x414616b8f52a09f 0x1b240845053877a 0x415e3138976a0ab 0x4166450857b141d) (w 0x40be4659039205d 0x17a2821d0431109 0x3eec4dc505b9cf6 0x272282ec7fd14b6)) (q (w 0x416a82fc8a10ada 0x3bc4351505ba0b2 0xb740e38dfea0c3 0x41960e383e8a0c7) (w 0x32cc793506785ba 0xdb40f78233047a 0x412c2698a229967 0x2aa2834c5e50bce))) (q (q (w 0x3ee47254aa986da 0x41b6112820ca0d7 0x66c0d0853d0211 0x41be37d89b48a7b) (w 0x22b2788c3bb1e21 0xb5c1f05071971e 0x1f845355073838e 0x16e2535c84d1692)) (q (w 0x29d44dc45b9838e 0x13345355075822a 0xedc4e64a6b9486 0x322c7e050778776) (w 0xefc683507980c6 0x41ee29485869a0f 0x41f608a856d14d5 0x4542b68a6b20e9)))) (q (q (q (w 0x29d47ef89a8a0eb 0x41d483e81150dea 0x41f629b855ea0eb 0xd242b180331b9d) (w 0x42062698a42a0ff 0xf941f182dd0391 0x420e0f681ef079a 0x31bc37585810c8d)) (q (w 0x9f40d1508586de 0xf8a843c3bb07c6 0xa0616b80cf0502 0x416a843d0870391) (w 0x18c0d6875b0fe6 0x694844c14b038e 0x4174814508b8346 0x423e52d908da05e))) (q (q (w 0x68a421c45d1085 0x30a450750918b7e 0x30a66a0875b0fe6 0x40bc81481631839) (w 0x30766a08c292082 0x3e52814d03513b1 0x40ea7cac3bb07be 0x28ec82d502f896e)) (q (w 0xedc48f503580c6 0x3d7415483e10776 0x7ec81a81c71372 0x40ee1a283430216) (w 0x18c645902f0529 0x41ce1dd9072a05f 0x416c3fe8a5b2051 0x244c637509380c6)))))) (q (q (q (q (q (w 0x1aea489c6ab0d6e 0x186a84ac6eb0c2a 0x38b284bc55d0dc2 0x1aa484b85590c2e) (w 0x244c1a28e23212a 0xd042ac8622a133 0x427630b8562a137 0x31bc375909b0692)) (q (w 0x244c84c86b50d5a 0x26e4046903ea133 0x6ba81dd03b1852 0x192c2dc808d1852) (w 0x42c1a090351372 0xb646bd83e2a137 0xeec034908aa13f 0x30a48469068a117))) (q (q (w 0x427c84590a19a82 0x104429c8535115a 0x2bec21486170b12 0x426c1a485630abe) (w 0xbfc35a86b70fde 0x272484c903b05f2 0x188a81dd0750df6 0x2a2a84dc33f0ab6)) (q (w 0x162420985610c2e 0x428e0fa8c9905b2 0x40bc16b81c701a9 0x9456d87cd082a) (w 0x101c3fe87f3149a 0x16a42df849f20d2 0x76403490a32116 0x426c1a581fb0436)))) (q (q (q (w 0x307448f810903ea 0x13f428985070d66 0x41d437d89c907f2 0x35681d836f06d2) (w 0x2340d78f111851 0x40d44dc891f05ae 0x40be29b86ba9e23 0x157c21486190b12)) (q (w 0x272406a834b0ac6 0xdbc788810b20ea 0x35637d903b06d2 0x1a41f390890345) (w 0x42342f244298776 0xb642148d411852 0x159429c8535115a 0x157c2c4860515f6))) (q (q (w 0x192c63e861d0fde 0xbfc35a86b70676 0xdbc788810b01aa 0x1bec4e4903b06d2) (w 0x41744a840d5a0ea 0x7242f28cc71316 0xfa41f183bb1a82 0x421416c85650afe)) (q (w 0xbe4356907118de 0x1b541b78b4d187a 0x41d437d89c90512 0x42c83f442981aa) (w 0x30f417c86b71e22 0x41d437d89c90512 0x424a63ec42901aa 0xeec7ca83e7038e))))) (q (q (q (q (w 0x141c60e891f0212 0x1c7fd8bc309fa 0x2724144834b173e 0x3c4408580d520ea) (w 0x1bec2148c7d06d2 0x1ff40d1908e9787 0x2d0c2f482850506 0x219643282d9099a)) (q (w 0xb5c06981c72141 0x22b4432909309e6 0x104420685390a6a 0x10ac2b28ffb0b12) (w 0x157c6e7821d089e 0x42c5e186b70ac6 0x10a463e83691e22 0x1bec4e486f901aa))) (q (q (w 0x419c81a40d5a0ea 0xd2408590992106 0x1baa10ec36d0426 0xd2483f82390d62) (w 0xb7c72d4429868a 0x15742b290790857 0x1be44898e5d086e 0x418c214810b026a)) (q (w 0x10a610e836d2106 0x10de16e90652105 0x42c1a286b720fd 0x8742148437206a) (w 0x41d44e480d506da 0x8763b5887881ab 0x18b443844298bd2 0x1dae03d886b10c2)))) (q (q (q (w 0x1ff452d8739035e 0x58c4ec48658852 0xa0c830491392ce 0xb6465d83e90776) (w 0xbe445686ad210a 0xa245a69099187a 0x307682c88649787 0x31f68218c1510f5)) (q (w 0x39766a08c2917fa 0x1aa468f81030651 0xf8c34d8cef07f6 0x3c046774f11876e) (w 0x247a7cac2d90d36 0x3c447ca83e30776 0x21ac42188609e23 0x6bc03a807b0996))) (q (q (w 0x31b2421cd411852 0x38a45ad8cef145e 0x306c4ee88431e22 0x30f41a1860b085a) (w 0x41d437d89c90512 0x192484f4c6d81aa 0x247c55f8c1d1a6e 0xbb417c83410d6a)) (q (w 0x27245e186f918da 0x42c37d80d520ea 0x2af424d86a2983b 0x31b627682e31236) (w 0x71c1f283b71d59 0x93c4b34eada0e6 0x29342f68a030caa 0x1fcc22e84eb1026)))))))))) (q (q (q (q (q (q (w 0x1d42f284cb0992 0x350461481af18fa 0x10b44ee8c6d1d5a 0xa2461e83430c16) (w 0x13ae09681350216 0xbe448f90731cb9 0x1be45e18c1d09d6 0x41d437d80d51392)) (q (w 0x1ec43c44eb8216 0x307635b8c189787 0x307410f86b717a5 0x1582614c3450692) (w 0x13ac6144c7d9a9a 0x35483a82891392 0x304c0a581a289d7 0x14d426683bb00d2))) (q (q (w 0x162459088430a72 0x159470e842518da 0x1acc0ef8f0118ca 0xa242168abf0c42) (w 0x13ac19f836f06d2 0x42c4e4812d026a 0x41d437d80d50df2 0x247c0fa8d1e884b)) (q (w 0x317a614c3f90a0e 0x30a435d855d0a6e 0x41646094ead9642 0xb645a181830296) (w 0x12fc25d891f03d2 0x2a242068993099a 0xfd42ad86bb0c12 0x34dc3248f9f1d5a)))) (q (q (q (w 0x4b409a810b06d2 0xdbc19e86f90bea 0x388424b90909d5b 0x68c24f85be9e23) (w 0x1a478884cb00a6 0xeec35d83f903d2 0x2d6c48f8a890212 0x210e1448b211086)) (q (w 0x3c461dd80690345 0x2d6c48f81e91782 0x1aec544853f0a76 0x272442183f50ab6) (w 0x71c593453b8216 0x397429d891f1087 0x4b421285f51d5a 0x42c19e89c9026a))) (q (q (w 0xda437d90750512 0x35437c84eb06de 0x30a460d834a884b 0x306460e842d18da) (w 0x30a460d453b8df2 0xd2c5cf8bd3085e 0x1ce43b581ac964f 0x60c3fe814b14b6)) (q (w 0x12fc25d8b430bd2 0x22b44c982d9099a 0x2bec2c48411081a 0x158c2af8bd30aca) (w 0x2c9c17682ff0d6e 0x34dc29d8db91f3e 0x109406a86f90512 0x13ac1b4836f1392))))) (q (q (q (q (w 0x29320c1d0750df6 0x10b44ee86810d66 0x14ee37c860b1832 0x29043b5d0590851) (w 0x389c72c85889483 0x2e7c00286290136 0x35045fe4b278696 0x162420888ad1086)) (q (w 0x1a0435b855f0aca 0x11642b046818df2 0x2c9a11fc03d047e 0x60c29d8a410d02) (w 0xa2437c84251392 0xda406a86fb20ea 0x28ea0c1c4eb06de 0x396c5aa842900ea))) (q (q (w 0x8cc57485650ab2 0x1be41b681ed1896 0x1ab463744258216 0xbb421588650aca) (w 0x109608586f9084a 0x1ff452d8bc3035d 0x12ec2ae85650bd2 0x259a22cc85b099a)) (q (w 0x1d745598a031f5a 0x116402f8075035e 0x18f462582ed0d6e 0xe740cb81950472) (w 0x34dc1f483e31722 0x10dc84181f105be 0x7b437c826106da 0x58c43041958512)))) (q (q (q (w 0x6bc0d5807b10d6 0x1dac3fe8a5b08b3 0x4b42128ab7032a 0x41d408589c9026a) (w 0xdb421b80d50df6 0x1ab470240d58306 0x29020cac6f90856 0x8e411981951722)) (q (w 0x3541a283490426 0xdb40f686f9086e 0x4d40ef40d58306 0x1bf406a4183825a) (w 0x6561db8e8281ab 0x7cc64982e90392 0x10de3b28458884b 0x2832275c3bb0f7d))) (q (q (w 0x3b5479340d581aa 0x135443a468186de 0x93c6ee4765936a 0x11fa3b5c9551382) (w 0x169a23fc5f9157e 0x36e435287050976 0x22b416c847f1b9e 0x162429a8411081a)) (q (w 0x3dc2b1855f0896 0xd2c003800d01e6 0x13cc140447f9982 0x1624208840d115a) (w 0x158c2af844f151e 0xc1400680f7016e 0x134c4dc40b7868a 0x12ee0468a7e8503)))))) (q (q (q (q (w 0x169e21689dd18f9 0x280a3dfc4e110e9 0x26d2432c967049e 0x3dec55e4a3b89a6) (w 0x29347148c65195e 0x10b44ee8cef1a9a 0x38fa526c64b0c16 0x169a53fccc10436)) (q (w 0x3c3458545a78c16 0x2c2a547ccc106a2 0x2ba64858cc10066 0x3bf2593c1ef1fd5) (w 0x3be47fc4c1b8756 0x3f0260ec36f169a 0x270c4d3808d09a6 0x31b619f864a9853))) (q (q (w 0x1c042fc85a71391 0x102422b8cd298fb 0x30f417a8f270c8e 0x84c7284cd386de) (w 0xdb416f83e303de 0xdb40f78f289a9b 0x39661c783e29c53 0x10b463285311041)) (q (w 0x3ab621685609cbb 0x2e7a786c3bd204d 0x2752794c8ad0012 0xf8c68382a9161a) (w 0x3c1a586c6f52092 0x3c1e00781f90012 0x3c3458683b91ca2 0x2c360cc86051a9a)))) (q (w 0x2342328163122d 0x245e4da89ff13aa 0x258a5b3ca3d16cd 0x2afc7c94917922e) (w 0xcfc3118415122e 0x1bc437985f9161a 0x9178dea 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,13423141001),(27,16617053857904990317674203731435069449),(28,1135012671898730652),(48,16616688715103144019930474951534026758),(49,927828394320977935),(54,9334975834338937225364),(55,139104932995265),(57,918845935957803149),(60,95),(91,102033436494231103378043420971818291255332199271601567281911570566),(93,128107534688406),(106,5111645120289571098629827851444249),(115,66498742345067554189582476),(145,1012721393541574235948121702410),(166,123615100178952994481725446),(167,1012654900665982928595003260938),(173,117570471193471488694116358),(175,16616688732437931716369072554770653190),(182,986376289995956366),(183,7121285483450149871763),(192,981886983952629915),(193,1022435325195247754),(200,25942769225122153660684405521167855167062856146970),(201,136351656190009),(202,869295345544593565),(204,139104396050625),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(259,2089335797133173826439968242941962),(261,10846928735012546469894),(262,10847144912192706764806),(270,138554572406865),(271,1035923583082487942),(272,1035927981128999046),(273,824246153117778006),(282,1053944579802652841),(287,7932933209995214921862),(288,9335137971074227364009),(291,2028404386284037923464322595741730),(294,38689574254271261716135983),(301,623997044324275582642374926505),(303,837765199746654346),(304,1053944579064430763),(305,1053944578930204810),(306,31435871654542306642878486),(311,874050957662513207375844466702),(314,1026919682966642856),(320,138552290451537),(326,117659959222411),(336,792729752825872427),(342,1085473625619234989),(368,8892357563211104788625),(377,1378131176279400466),(384,837769598330101906),(385,1089973376620331187),(386,1089973376486105234),(387,1089973376620322962),(392,136351656386614),(393,931043344366741602292701233225),(402,66526762467408),(424,599232499111764944048062873743),(467,247606446115881701997610811420),(471,896317493198766215),(473,6899906541816393212043),(482,9334917296341418082460),(484,9187347846252058771629),(485,38884584378153020884084269259488247942),(502,1540282755446235158),(503,6752224487990373728342),(511,14794739153262386675778),(523,576508586361430038),(524,1427412406487388534725992931516859474868690959),(528,6775131975356348764950071230414920),(530,4868256205348905084384572444229776),(532,106394770366043600984981592),(533,9298280541963685470377),(538,963883583378350214),(539,539798077492276685773497163798),(540,69521130771167260737863874),(551,13356040329),(556,708167595791243879978815971350),(557,128104380047494),(563,2028466291749516073564784185065478),(565,104576031423285595711201291),(566,32340979549720044529565710),(567,12175328513094859710474),(574,981897982156300426),(575,23021416409799717678435259576482515318890441261206),(576,1053962173263995018),(578,576512435457466394),(579,12322848430735546228806),(580,127008760782983),(584,579421832554398342737652990090),(588,16913465473),(594,72846193342493847952310448),(595,477899565403894972799394144400),(601,100949253964441708053258310),(605,4169360520861243007007),(629,8412584596254762442891),(632,8892357580805304238225),(635,131955422773392),(636,959381633421082768),(639,2028466291749516060052333485178886),(641,30226318708694410943070226),(648,1072111691360620170398830813226),(650,1089990970954121427),(651,981902380739747986),(652,7158165463547197513866),(653,1089990970819895442),(658,113652751997893262065467444),(659,1085481323139809415),(669,614091710584567811828033904790),(670,56826155070416369027793036),(702,2434136767347830231678982132613144),(706,16644776150),(707,62476312249933238708410381659179384898),(713,133057013751825),(718,133055739748507),(719,16241336412),(721,8412683685342639022215),(723,74962256293718162583183510),(728,15052993575241854238749),(729,1360181106917629966),(730,247616118703174372530829410332),(731,9298244509316563935374),(732,1085473625417687185),(733,9335079443521531822237),(734,277331515718200797126260490274),(736,102262702309434),(737,138553297944732),(738,4722875446808317386800),(739,74962330022141614280065170),(741,12322888959833657434129),(743,576496490458316831),(757,1121528813870399654),(759,23757373539),(760,23757406307),(762,15705358563),(763,16242229475),(764,16242262243),(768,1693423836756484184),(788,968391031765778567),(790,94904624852840169098043423),(791,2454431560583041301546289728946210),(793,14462751814677760114728),(794,2434149150677748454006948261855266),(795,13282196226605859799080),(803,1080992019110232232),(804,1117020816129196200),(805,9150666051479267508390),(820,500915750973232424705161973518060919259202),(821,5030644245472993602326812893094028),(823,5111783787106126014170596113776812),(829,1135039063399416012),(830,1135039063399415980),(831,1080994218401956012),(832,76171514204269011489185942),(833,1135039063399170220),(842,9187577559523492823249),(844,1630427866859126826),(848,8892375592454766067885),(856,134704335896755),(863,936862535235256395),(867,8966135550450710519986),(871,1117027414004367540),(872,9298262511619103187123),(873,1040445877024710791),(903,1139543212446720176),(905,16644980828),(906,28455207006),(913,14351864145614343323654),(914,8486466158039661658246),(915,14499438098204019736582),(916,14647012050793696149510),(917,14315123789751604543522),(918,14942159955973048975366),(919,15089733908562725388294),(920,15089887040847405711394),(921,3449143),(922,38689795660247138023440432),(923,70375053164624),(924,3547451),(925,8523422700980246069390),(926,3252489),(927,3318025),(928,9924645567924050935814),(929,3186959),(932,3514641),(933,3252501),(934,118477903405421912725274630),(936,3449113),(937,3514649),(938,3547417),(939,3416349),(940,3514653),(941,3383583),(945,3514655),(946,133054732566609),(947,14499591230488700059682),(948,14647165183078376472610),(949,4746613741811078423910087089578022),(950,14499591248083033849922),(951,28992077918),(952,788217906391629963),(953,411078048925814595148352666896638757109794),(956,3350823),(957,38688024574639534816501774),(960,20335034462),(962,747785909949320968928634470447),(965,30225137972940911122120722),(968,16624574910307145563291670),(969,968376734960574611),(970,16913006721),(973,3547447),(974,3350841),(975,1053963823470960778),(979,1693419988129865753),(981,1121502422705234089),(982,7637740263321761865758),(984,36574175471422335386845231),(985,7084261359569871495198),(987,3547457),(988,3187043),(989,2028448957264014187361744988487686),(990,3187015),(991,133050571563089),(992,3318091),(993,14942313105852063088706),(994,15052993570294320398402),(995,1035908187906162790),(996,133050705985670),(997,623980117333645621125616820380),(998,3383631),(1000,3481935),(1001,3514703),(1005,1425454),(1006,2810177),(1007,4219253764885110406635521900691482),(1008,3449175),(1009,3514711),(1011,616566985757421333402327842989),(1012,3383643),(1013,2842911),(1014,3514715),(1015,1040449725516931207),(1016,1080944184179867760),(1020,4722762843622621134918),(1021,702641815480746012),(1023,1116972981198831736),(1025,27381252195),(1026,41875347299334766884662372359449338012),(1027,3449191),(1028,68916815309192502525001821),(1029,596756620066319953411897024646),(1032,127558851551271),(1033,3383659),(1034,3416427),(1036,3481963),(1040,8929206035155875692742),(1041,1053941280395296874),(1043,94018982895755),(1044,103915594293390),(1046,1035929630799093894),(1050,112736502093620529255030818),(1051,136355079839911),(1053,1697927434571808848),(1054,130307833077937),(1056,1288077325875011610),(1057,106114483200145),(1058,64685206127272410331078795),(1059,576512433712496688),(1060,1040445877024571527),(1061,27918336094),(1062,28186771550),(1063,4722762847470307696671),(1064,100949254004974105169363023),(1065,2842959),(1069,5111781311226121239412233716981960),(1070,8855301942176215605295),(1074,1135035761440448555),(1079,8486150848330982481935),(1085,136349911556124),(1088,80273610948632),(1095,117659958239255),(1098,98967590600728),(1100,128649974718551),(1106,824256598411174023),(1110,1026919683100868776),(1122,11806492703664504242205),(1123,747772005199160331514836926478),(1133,810742502202261534),(1140,1049465171377447046),(1142,819735405792378934),(1144,837749804301860922),(1146,864771402066083904),(1148,1085489020191482032),(1150,4746623651378161906593047882711087),(1152,963869287847886934),(1153,968361341193633816),(1154,981864992377716826),(1155,64080595611984007657504902),(1157,1035943925054292115),(1159,21542994014),(1161,1135026965347295259),(1163,344405803003077265136109186689560828305439),(1165,70730683825120790760251596),(1167,138550546104488),(1168,1504246261309063238),(1171,1035947225669755014),(1172,11806425149669825175577),(1175,9150639005139001606187),(1176,720663362090942603),(1179,38689426680315922522431502),(1181,1139516820946329760),(1197,837768498281513018),(1223,8634058125577939419334),(1225,9298244509318241714380),(1238,927840490828922958),(1246,14315123807345938333762),(1253,539769967974524117407022727196),(1254,981883686357368922),(1256,5801348568476083368658189708673071),(1262,125908511481958),(1264,1026919682631098536),(1270,1116991675178483832),(1276,32342123247851515010080785),(1288,1639370194860736556),(1289,12322934004626561294410),(1290,196819561537603),(1291,196819561537571),(1292,1026942225639678146),(1293,113813011112078),(1294,1085473625686253728),(1295,136354877718617),(1296,8486340029205837258813),(1297,136355548889177),(1298,1012661248707141040212998701062),(1299,1288079525166702614),(1300,1950155954020950072),(1301,316941062212147251711515475982),(1302,3449209),(1303,136354006204625),(1304,3383599),(1305,38690090862203211029807160),(1306,1585315452715278367),(1307,4464634545523806421080),(1308,2892063),(1309,133054732312657),(1310,27717009502),(1311,4722911482202540408888),(1312,9298276037808261955678),(1313,70375053131856),(1314,1080990364070625361),(1315,1080950781651853342),(1316,3481959),(1317,100617260548153),(1318,5030636817228700979763500968902807),(1319,972895730972352647),(1320,8412692696942356586638),(1321,68916778559838786648817806),(1322,38690090848697360352673840),(1323,8412670175645416308881),(1324,68916594069877852527411339),(1325,3547423),(1326,11142297321521979711530),(1327,269902968788123804504984715298),(1328,11806492730053185962031),(1329,1080983767806247005),(1330,28723642462),(1331,28411490944058791454490638),(1332,8855139778499468304443),(1333,62566633954926678759432214),(1334,101167351095319),(1335,1585329197550338065),(1336,100949106390486919353589774),(1337,1288079525166702606),(1338,4722789864668481708054),(1339,11142315338119512449038),(1340,16644751449),(1341,14362288217),(1342,124523824041331083014840368),(1343,599232801343219834510948515926),(1344,968374535870169230),(1345,11437526296992653131814),(1346,9187573055923462799573),(1347,1504264403250921486),(1348,1135043461982617785),(1349,132506722082992),(1350,118211527385238),(1351,4908912639373555927299068930474130),(1352,72846267160992591470190726),(1353,1288059732078305294),(1354,837771247731761298),(1355,1139543212648366288),(1356,1121528814205984944),(1357,932341340871843994),(1358,963850593868234838),(1359,869298642535817246),(1360,851267201528234014),(1361,3514721),(1362,2892097),(1363,316941063208379527430616252445),(1364,1085473625350676640),(1365,232756908816962640674497576974),(1366,38689094625425539622739982),(1367,2892123),(1368,232760536037143348928926007322),(1369,3416379),(1370,1292566082363932698),(1371,138548264124550),(1372,6862904954082770862138),(1373,18112759891526742782501747786997104674),(1374,1040449725382910154),(1375,1040455773166624934),(1376,626472924550663518751311913154),(1377,1089968428347293712),(1378,3481903),(1379,75264524642109965081100456),(1380,8486484158686758821927),(1381,133055537971293),(1382,8412584591307564245127),(1383,564559297937638673671957897362),(1384,579413066993516285054074077322),(1385,1292563883072208918),(1386,28413003779752412666126362),(1387,3383639),(1388,2547999),(1389,3547439),(1390,69823804979453883109982342),(1391,792729753295634571),(1392,1139516820342284448),(1393,1040432131183337622),(1394,1117010367546597430),(1395,2892119),(1396,599232500034174211926862971030),(1397,932333094467485835),(1398,69823878667341090608521391),(1399,932341891634380959),(1400,1139547611231617208),(1401,70729134154481968390389898),(1402,8412526042313250930856),(1403,3468402265405987979312),(1404,986391133402873998),(1405,7932924192900087103622),(1406,73146875099735434166681735),(1407,788217356300238987),(1408,842269348257251467),(1409,14430003350),(1410,932341340804694166),(1411,1085473625686343855),(1412,2580791),(1413,599232499111764944048062873734),(1415,3416411),(1416,1135044010932306022),(1417,1135013220848631854),(1418,1139547611231748312),(1419,2744607),(1420,136350046101534),(1421,136351656714294),(1422,1139543209829310624),(1423,1044962120432017583),(1424,62871780463815627174445190),(1425,1035945575462789254),(1426,1040432130981970062),(1427,8929264565456276480169),(1428,1134992872366907451),(1429,1089973374874558525),(1430,12886433856),(1431,15503745190),(1432,13208413754460270542886),(1433,7933036814230610911367),(1434,136354877939814),(1435,58639802162356030908260511),(1436,932347939015483531),(1437,28411527860064937010446350),(1438,596757225119620152176533700742),(1439,23287824478),(1440,972895731307430035),(1441,74962293209726508034556072),(1442,134702658117778),(1443,869295345141883022),(1444,576512431430483982),(1445,16644964481),(1446,16711983288),(1447,1085463728873529489),(1448,132505715417264),(1449,1080978823158759568),(1450,8855414550312466382990),(1451,3481969),(1452,851281496925184150),(1453,131955691233424),(1454,136351858475181),(1455,11806492703664302841873),(1456,132506721845357),(1457,76171219020309195453202601),(1458,9298010295746184970396),(1459,4722911475605470642232),(1460,113812742193233),(1461,1135037413930401964),(1462,16926990841658739207225358),(1463,1400645325454360590),(1464,16616688732438838669006218255830958086),(1465,2028404384168011861222355525255174),(1466,6862832853051513225232),(1467,87421510336535),(1468,12802463769505168965646),(1469,11142315338119445266446),(1470,7158129430352400441490),(1471,936862532081139847),(1472,1914056233065988134),(1473,8633913992245169733770),(1474,136352327213111),(1475,864790096045736000),(1476,5111763965556690314089785361506460),(1477,76171218835662161023672476),(1478,1135037413930442924),(1479,15369437304),(1480,9298244509318241452204),(1481,72844938756707060769087634),(1482,932333094467453063),(1483,109411771653779054783848495),(1484,1058466322848465038),(1485,8892127876880121692304),(1486,13577380161131920089105),(1487,8486326530506415587462),(1488,1117027414004408500),(1489,576949579437753854169768378502),(1490,1085473625686335657),(1491,8523413693231168536710),(1492,1058442130840871051),(1493,824250002012627091),(1494,1094503917571063974),(1495,132506722107441),(1496,111225898316026438285582384),(1497,995415378779332754),(1498,1080959577744744497),(1499,1080943079768596527),(1500,6862977020473640075402),(1501,819741999438946327),(1502,106115020226720),(1503,1040449725315760270),(1504,114363102093451),(1505,1134986274088935439),(1506,1139543212782157992),(1507,8412710711340798976150),(1508,599232499111751435999570624679),(1509,1085485721589465289),(1510,8855301946026721869968),(1511,74962293209726508034818248),(1512,1572928),(1513,968389382498336903),(1514,932356186828955783),(1515,1026942225236975816),(1516,5111783787408652626005325860470984),(1517,8080610766820489085070),(1518,136903694680169),(1519,75264635363109006095352008),(1520,1121515066820534441),(1521,1058442130840731787),(1522,1914089222441615402),(1523,1062978720112394410),(1524,720663362090967179),(1525,106115221528736),(1526,9335169526511208620205),(1527,977398780709625990),(1528,1094495120471548054),(1529,136905573990569),(1530,38689094625429937669251094),(1531,1288077324264357913),(1532,828762948898119827),(1533,132505111232617),(1534,70375053164632),(1535,136128068501605072126751667837006543773702),(1536,127007620407462),(1537,26296350451642499535708185),(1538,28411823044005510452027406),(1539,73752592532275843088703636),(1540,1085495067438088337),(1541,1121528813870252208),(1542,4722762847470978908182),(1543,931027632500442595834974445593),(1544,3948013102772724670478),(1545,4722762843619399516182),(1546,10551960980964509982742),(1547,36574175471425633317494801),(1548,1040449725517127830),(1549,8929093430319905079464),(1550,616566985831122729758635704488),(1551,262466865186225991416331452422),(1552,936862535235395729),(1553,3209985700644520189978),(1554,1085494518957400233),(1555,12987084355170590122057),(1556,39881180819272642924773527818973995030),(1557,1035925232752582790),(1558,1139516820946149533),(1559,4722789854223926706202),(1560,4722789853673566847002),(1561,4722789852024635015190),(1562,544755279439118145865691332752),(1563,114363102478471),(1564,106114684551225),(1565,69521204589670402503540930),(1566,8486331036855090659496),(1567,330786365831175203159243917802190783504415),(1568,1562819445750726736),(1569,119861331779735),(1570,35364769950886800243834932),(1571,13208413754460270772294),(1572,824256049930616982),(1573,869295345343209638),(1574,950360688727310483),(1575,1121523315976634537),(1576,70126220951341723301773506),(1577,1040455772629557383),(1578,1121530463808970968),(1579,936862535235461255),(1580,864776896603971648),(1581,1080992019110232231),(1582,12765561280205473407007),(1583,9150553451042149302470),(1584,7302553858654636807934968194465862),(1585,4722911470105966075952),(1586,1040450275608510671),(1587,1121528814205984976),(1588,1288072926217846801),(1589,8412683685340961161351),(1590,614090803558139171387154432151),(1591,1121530462130938039),(1592,1089984362675576847),(1593,981886983818403975),(1594,76473561164692741804105885),(1595,1094475876803010707),(1596,100615380738099),(1597,828762948696940713),(1598,5111781311528574059736828870836310),(1599,576512431430516758),(1600,106115489857593),(1601,9187573055923462774873),(1602,69521130771167260804972683),(1603,4746653365566915466453483746033858),(1604,1540278906819895321),(1605,131955220938833),(1606,2271889873848535090615370251567138),(1607,720663361621205127),(1608,87971601694743),(1609,72542670448848202592682128),(1610,1085473625619144864),(1611,118761685434451),(1612,1085494518957662409),(1613,1085473625686147217),(1614,9187573052624927908041),(1615,132506990485680),(1616,67963555842068352477073370509482319890),(1617,122407428963142850071593026),(1618,3357703773920434716701),(1619,1040450275608019079),(1620,1855553419583356976),(1621,7637780809464249835658),(1622,1085495067505197165),(1623,8929264583050610270409),(1624,9298244509318174679241),(1625,76171513983567890065268905),(1626,86744375583969815250460686),(1627,1441253594174595132),(1628,972895730502123655),(1629,1121502422705299632),(1630,87971601793039),(1631,8560329705972183711912),(1632,8929061901822569136274),(1633,8929264565456209174663),(1634,6774859662702258768415708425093199),(1635,616566985757421325704538464401),(1636,9187505488733838868674),(1637,1121523315976560841),(1638,1040450275608289415),(1639,38688873246482256598614041),(1640,7158124910807975280774),(1641,41875732786451682312077987517155360936),(1642,1139547610493149365),(1643,76171514204266814009647305),(1644,842273746773524627),(1645,1121529912375042229),(1646,1121523865061089449),(1647,9335174030111171870889),(1648,7969961822627082592394),(1649,132506721845329),(1650,86441664356074460052430873),(1651,869297544769167533),(1652,13097638680886774136866),(1653,932332544577454225),(1654,76473745663680668939780273),(1655,1044962122311327951),(1656,932333094467485841),(1657,9335174029561080512725),(1658,9039931532844889342146),(1659,932325396946477102),(1660,9187564044322335940742),(1661,9187568539678377894089),(1662,936862535503929483),(1663,8523364151436311453843),(1664,123616834470152191827386402),(1665,1288077325875011598),(1666,114363101986891),(1667,1139516820946133137),(1668,1121502422705299616),(1669,38689094629935189449990173),(1670,8855486620551492485288),(1671,1058460275534053515),(1672,972895731106373779),(1673,1094493471136735379),(1674,1085495067505434827),(1675,9187564043225576104141),(1676,9187582064221289627848),(1677,119311374639304),(1678,1058460275534569670),(1679,8892357580805304344770),(1680,5111783787106199801156788100366530),(1681,1094493471136465043),(1682,1094503366003351690),(1683,114907555807324),(1684,119305602318428),(1685,914318695957905547),(1686,932353985255563403),(1687,70730204196260227071967433),(1688,851282596369686674),(1689,1067459226371465376),(1690,9298244509318241714379),(1691,1135040712935071945),(1692,12618469214426132832278),(1693,869295895300276381),(1694,1661898637552844880),(1695,871585959134056316423593771095),(1696,138553096110173),(1697,1044962120432017543),(1698,1044962121035997319),(1699,1089990971155439762),(1700,1040450275608486035),(1701,1040449725315375251),(1702,8929309626192165789865),(1703,100067437764751),(1704,1012671525831125987456742391842),(1705,38690090848692412147572792),(1706,38689795660254836148273169),(1707,824246703410593939),(1708,824254950485901447),(1709,1139547609419415733),(1710,4722789854223926640666),(1711,1121528813870399686),(1712,1121523865061171369),(1713,623994928519799479781247369386),(1714,106115490054193),(1715,1135041812513890484),(1716,76171514204269013099806900),(1717,1121523863249158325),(1718,932333094467453073),(1719,111611974123661),(1720,104575551798932480008347677),(1721,116009685147786),(1722,972895730904776839),(1723,123615100291544634567647238),(1724,117269494144196338226946082),(1725,1085495066230128813),(1726,1639371844329545772),(1727,11806492703664504217625),(1728,122105197422654854925770786),(1729,4722776358819750715418),(1730,1085463728873414798),(1731,1085463729074946190),(1732,7933045820878834753671),(1733,136354006196424),(1734,8486322025257252274310),(1735,8633913992795529773222),(1736,1490998),(1737,1139539360129310858),(1738,1085463728604979342),(1739,1085496716772638891),(1740,936862535235526815),(1741,70730204160228680669446282),(1742,28723126303),(1743,932341891634348177),(1744,1049465169229701254),(1745,869295894964723857),(1746,1085497266528559277),(1747,11142342353119804006414),(1748,1288079523287638030),(1749,1117027414004359348),(1750,34154552728566677006131222),(1751,968388282986668167),(1752,9150670557827942441133),(1753,8855432564711244300430),(1754,136354072313945),(1755,941365585442832528),(1756,9150634525731381903510),(1757,623994928445985477490598428826),(1758,4908875494824631247585896018624655),(1759,73148055835488931839885447),(1760,873796744135131270),(1761,70730204160225930347012234),(1762,8633913992245169840270),(1763,7933045822529712865423),(1764,7933036814229268979851),(1765,837755298839748666),(1766,1139543212648366256),(1767,8486470663288824971398),(1768,16616688737389691836617105506075492358),(1769,1040432681274695830),(1770,66526762434640),(1771,113812541137055),(1772,1135009371148263485),(1773,69520060742900351029821599),(1774,4722789847626051567654),(1775,1523770),(1776,968361891486474387),(1777,73450730012249808406995078),(1778,73148055835466941607329927),(1779,968370137823658119),(1780,7932924197847889428614),(1781,968374537145409671),(1782,7932924197847889485967),(1783,544751652661609759083127242892),(1784,968382784086392978),(1785,968383331963191431),(1786,510083890325488161882828259462),(1787,4178656753193337445729113929236614),(1788,16241336409),(1789,995415378980602012),(1790,752189109372567687),(1791,1121502421899878560),(1792,1044962120163614886),(1793,96768768532615),(1794,9187577558973266985127),(1795,5111783787408652626005323712725159),(1796,932325396946477086),(1797,193521630543951),(1798,111225640025577860217970735),(1799,1139516821147680944),(1800,6174736449),(1801,1139547609419653289),(1802,16979836958),(1803,9335174027362191507637),(1804,104576031423286146071388186),(1805,4908912642396202648349303235002568),(1806,131957033476281),(1807,13355929156955920621615),(1808,8043694749126906568850),(1809,1121502422369714342),(1810,423374102792110105),(1811,118761685573767),(1812,76171514204273959291510953),(1813,74962293182682366792278184),(1814,1121523865061171383),(1815,16643727447),(1816,869295345208991904),(1817,869295345141883040),(1818,6752314571529672384654),(1819,70428415436174596618125454),(1820,117661569327182),(1821,1103483076057931942),(1822,9039854957905986379926),(1823,6752183951195412414550),(1824,70428415467721786926940354),(1825,16241074263),(1826,16242098265),(1827,1139516820946280621),(1828,96768768655499),(1829,8929061902373466046630),(1830,626471413208890030131974209708),(1831,15771877406),(1832,8929075413172348158118),(1833,128104850071694),(1834,64986662710816038026526806),(1835,423374103060545565),(1836,869297544769200304),(1837,9298280541963685331113),(1838,74055635715979087561023695),(1839,127557711626329),(1840,16711983318),(1841,175926223011896),(1842,1080994218401956011),(1843,1582191371073917348503010435743750),(1844,9187564045974489211056),(1845,1121523863517569184),(1846,87421509361679),(1847,9150454358654328373421),(1848,128106460790951),(1849,11622025278872475074589),(1850,1139516820946329776),(1851,1139516820879220912),(1852,626466575771387920914379538600),(1853,138552290705489),(1854,927827294809628700),(1855,1067481767030907018),(1856,8744810635517526139046),(1857,869298094457921712),(1858,5111781311226231937892171847663784),(1859,139101106552896),(1860,13208337187767973437478),(1861,599232499222458924788975255720),(1862,16175112368),(1863,15705333939),(1864,1135033563759697991),(1865,8523413690482456576143),(1866,69521204589668203077222534),(1867,1094501715057696903),(1868,614091105974070521880817033383),(1869,101167351849095),(1870,824246703410618515),(1871,75264635363083714307678375),(1872,1094475325906272403),(1873,1094475325906346131),(1874,4746653365566915461945481910894726),(1875,38884584370724171464149310769110007942),(1876,69521130766643865874161798),(1877,54408008319316225365721222),(1878,1040450275608486038),(1879,75264635363083714307678358),(1880,7158129430351393734795),(1881,16242204843),(1882,6774896791232620848010111700557838),(1883,68915560944106289157628051),(1884,1135043460975173737),(1885,828762947488833683),(1886,981863889845329936),(1887,1089997567485993031),(1888,936862535235526801),(1889,1089999768255258822),(1890,9334890271995076182182),(1891,73146985784707876111392937),(1892,869295895300268189),(1893,1085481323139948679),(1894,58639691477383589835980938),(1895,58639654547857848767987850),(1896,936862533691826311),(1897,828762948898177171),(1898,9187523484988258820246),(1899,1117025763930808425),(1900,4624869764775942602002249773301894),(1901,8412584591307564245134),(1902,16309026880),(1903,8671005660219421343883),(1904,7195054434899507363926),(1905,911198831244116019300633542704),(1906,8855414554161495736464),(1907,13355924648408021327914),(1908,5111781311226121239412233448521809),(1909,1103500670391722134),(1910,828762948696924329),(1911,9187577545228230860983),(1912,8892272009660383608988),(1913,62871780364736984255660168),(1914,74961997935707891241967775),(1915,68915893012529460567990440),(1916,9187564022332975931565),(1917,16644980816),(1918,133052987965608),(1919,343044507442768502263795587876567878074506),(1920,124806650757288),(1921,74962256293718160435437736),(1922,8412557571359201657000),(1923,1026919682631073959),(1924,8412526040113757872262),(1925,1089984369185923153),(1926,1139543209829400749),(1927,842273747646005278),(1928,66498041301226114029617291),(1929,68915671629080378624761991),(1930,18777373889420711876228171802628988962),(1931,8006783231187345358982),(1932,1139547611231748280),(1933,136903225057464),(1934,6936818046012461760659),(1935,8782877617357913236536398184661006),(1936,968375087236792467),(1937,1040432681274720431),(1938,69823878640316744065187990),(1939,623997044361371742119478616244),(1940,569521333595312034896233693334),(1941,76171514217785310546690228),(1942,9298280542513306992820),(1943,8523364137141049614495),(1944,1121521114201645228),(1945,824246153117777944),(1946,38884340828268089574263395282218901518),(1947,981870484633411611),(1948,1982659),(1949,136355682918425),(1950,8892141388229699272872),(1951,8633913996085943459883),(1952,4665434584587745759659155688407174),(1953,86446239585475346231975950),(1954,70729023428980979902242951),(1955,711654509138894875),(1956,6862891406993494630427),(1957,963872585442344983),(1958,34155622806373731162906646),(1959,11437373169657520111647),(1960,869298093987987513),(1961,869298093987979409),(1962,1135043461982658745),(1963,11806492730053185994799),(1964,11806492703664571342873),(1965,11437247068317056942099),(1966,28412671562706054902177814),(1967,16711983320),(1968,6774904233074746505169469876854798),(1969,747786514375139103323181146126),(1970,869298093920878737),(1971,869298093786661009),(1972,6936696433977169379421),(1973,86441664500191848225300497),(1974,1441218405574606873),(1975,1040445877024596103),(1976,109415461452963107158966287),(1977,788217906391629969),(1978,932341891634380939),(1979,70729798237268071574225031),(1980,932345739992227975),(1982,1058466322915647623),(1983,986402681496125579),(1984,1121530463808970936),(1985,623997044324487282614945054891),(1986,3383424),(1987,70373106745400),(1988,96768768655375),(1989,1121529912375124149),(1990,1121502422235340957),(1991,117570471175457090184601610),(1992,1085473625216540847),(1993,1753174),(1995,1049465169229701263),(1996,12765570287405265018909),(1997,576512435457490973),(1998,9335016377732847435862),(1999,1085495067438227601),(2000,122406174417886809864421391),(2001,1139543212648169648),(2002,963870386419318807),(2003,1292559484488859662),(2004,3539072),(2005,1012654901588333646378166329367),(2006,11585037196439035723823),(2007,8523269561548874842287),(2008,5111783787408652626005323712716967),(2009,626472924366146514227314466984),(2010,100948774286038799349047313),(2011,828762948696719399),(2012,103916131229862),(2013,10551947481162623344671),(2014,73146875104243433854066857),(2015,616566985941803192001534238888),(2017,1089968428348186736),(2018,4867939252799351648780355394158598),(2019,11806492703664302792721),(2020,11806492703664235683857),(2021,1121528813870096557),(2022,9298262516566905512115),(2023,4722789864667407892497),(2024,1121530462466654392),(2025,1121528812259319953),(2026,10551960991960700018710),(2027,824254950418817166),(2028,508958439301939247),(2029,38689094629935190322405407),(2030,1139543210835968173),(2031,4722789871268235829273),(2032,132502963167313),(2033,7158165463545855164550),(2034,8855419025868774957083),(2035,21925134043912227204832056378026709726652394758158),(2036,4722789871266356781078),(2038,1961690084333363154287339940806004593011875621536320995345),(2039,29231460159024047150078659159916532271297402781725),(2040,6491118844266153752437046743785486),(2041,1121528813870317752),(2042,8043744286519219970071),(2043,15571148995),(2045,981886983952621703),(2046,6863008500583537827867),(2047,1139547609419653304),(2048,32342123274879160088256529),(2049,73148609107194111763841193),(2050,4464621024277013389359),(2051,623997043402050974995499638963),(2052,9150512902143969075257),(2053,8412526040113757782044),(2054,576512435189047369),(2055,1080962878159519856),(2056,123314123368391715955736642),(2057,9298244509318241558704),(2058,1396198901371297830),(2059,122407096840672632358789126),(2060,16617195862012035748447702737404116998),(2061,1121529913448792245),(2062,11693128263868441511412161149334610869874262687759),(2063,316946805679859220505711337501),(2064,1053948423730757738),(2065,1950091077600231450),(2066,4722911482202540400696),(2068,10552672637127211859982),(2069,8892353066758370107560),(2070,9335169500120178032760),(2071,8966135552649935339698),(2072,16913399937),(2073,8855491099955487432747),(2075,1080963428250927248),(2076,7600896314764337471503),(2078,21925134043912227204832056378026709726652394758175),(2079,47524322924691855586526016935154671630),(2080,5801383230797921355177320272748575),(2081,136351924822074),(2082,576522881019346961),(2083,5030577370715572562875820032647190),(2084,8892199941622528721052),(2085,136353266999374),(2086,708174246064032542238789984287),(2087,1139547609419407541),(2088,869298093786652817),(2089,1139516820207952017),(2090,9335174032306503590034),(2091,8486367031562886520896),(2092,16913465433),(2093,106394770402106483938426974),(2095,16913186905),(2096,72846488427326089379168412),(2097,1121502421430018193),(2100,106394622792125096169029724),(2101,8929075414271926919334),(2102,10847144912193310744582),(2103,14698528846),(2104,6789212565475876470904),(2105,869295894763380881),(2106,4722789869066528219161),(2107,8043649714780571410522),(2108,39881018441158406897697708076871966742),(2109,511805949951485279149687848450537086844994),(2110,1103500120501665942),(2111,69521167673662056447795350),(2112,576522881019347023),(2114,616567892894588970784754426024),(2115,4462608013275502650943363647438992),(2122,616567893005273936077256016039),(2123,75264672216062556972400838),(2124,75264598429080213343633591),(2126,8597223188074167853206),(2127,1085495066498629805),(2129,337600155664740208675216795154087645864086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c38880110b75 0x3a0c18f8e3f2092 0x22b410d83b905ee 0x181478683450692) (w 0x26da586c1990c76 0x3dac7dd887709da 0x13342f487fd14b6 0x275c33a82d90d46)) (q (w 0x3dee037896513da 0x2c341a6836916ce 0x1bd40cc8625122e 0x116248bc6f11a9a) (w 0xee474182e30dea 0x2c3608580ef060a 0xd0c16f82390d49 0x3fa7cac289187a))) (q (q (w 0x1cf43a5803b03c2 0x62c06c84e30fb2 0x5240a384450a56 0x21c5868f95069a) (w 0x29d463f8b4900f6 0x1d4c24686850216 0x3fe2668a650ec6 0xc7c38886970331)) (q (w 0x1c3a0c5c3b91d06 0x1c10f82df0472 0xd141a4818b060a 0x14ae3128b66888b) (w 0xdb437a81991ef6 0x3fc222834d06d2 0x245c5fe8a430b52 0x41d406a86f10512)))) (q (q (q (w 0x282a07fc0d50dee 0x3fc2bd806f0de2 0x2fd445740ff81aa 0x111653184d31352) (w 0x26a2387c4650975 0x6ac046903902c6 0xef4404473d835e 0x41b4149474b877e)) (q (w 0x1cb456d8777052e 0x12ec2f484690ffa 0x444127808d09a6 0x25544e089a7021a) (w 0x23fc4c289c31852 0x1ff40a58f1e88d3 0x18c2f48f110977 0x22ba396cc8b0392))) (q (q (w 0x273a3bbc9a90b5e 0x22fa3ecc8b717ea 0x26dc50389d7203e 0x158c22585889013) (w 0x1b0470245898abe 0x245e3138b6691ff 0x17a24d3c6f101a9 0x28143ad87f31476)) (q (w 0x35437a8a3b8e7a 0x2c3608589a701fe 0x22c44fc8d0710d1 0x26ec65d8bf50552) (w 0x22c64aa89c11f3a 0x2fd628d8c431ffd 0x10941948d07020d 0xfdc52944258772))))) (q (q (q (q (w 0x3c462168bbf1853 0x1fcc65d874b0bc9 0x6bc59d875b0552 0x15fc2128f1100ea) (w 0xd045fa8c65212e 0x10b40968abf03f6 0x1bd40858b4d1162 0x2c9c37985f90512)) (q (w 0x10945268f92884b 0x109637985f9164e 0x10941b7836d18d9 0x41d458686f30bf2) (w 0x10964d380ff01aa 0x1fcc2f284450bd1 0x41e439e8d070eb6 0x1ac4777851a888b))) (q (q (w 0xb5c0e4474b81ee 0x3a465d8d0900da 0xc14456870b01e6 0x332430b8cd50dd6) (w 0x1bd43a5855f0ac6 0x2d341a48345164e 0x1bcc23488b19606 0x269c06a90750656)) (q (w 0x2c3621280ff0c16 0xee433f852f0e21 0xc142e3851b03e6 0x393233fc0f70d62) (w 0x324a5fac1f30772 0x22b405b80f3210e 0x14e429a8bf5060a 0x1624208840d0a6e)))) (q (q (q (w 0xd1459386f30abe 0x19fa05bc3490436 0xd1458680b70dea 0x11a421289a70512) (w 0x3fc30580d50de6 0x186a05bc32b20ea 0x26d22aac5551c3a 0x210c06780751fce)) (q (w 0x9fc1f3872d161b 0x3c1de8711050a 0x13cc20885330a5e 0x1bcc53f85c70a36) (w 0x403c38788228e5b 0x26d2387c9ad139a 0x3ac209806d207a 0x2c0c396850901ea))) (q (q (w 0x36ac379870f03ea 0x1bd41b48555195e 0x192c10d823f03f6 0xdb437985f906de) (w 0x17a425d81a28aab 0x2c3464581c900c6 0x1c44142827f07ce 0x103429c853509e6)) (q (w 0x158c2c4844b1742 0x1c3c1de85550abe 0x192c0fd821b047e 0xda437985f90dea) (w 0x11a405b836d06de 0x269c07f90750656 0x109406a86f30c16 0x1e8c1548b80816f)))))) (q (q (q (q (q (w 0x26ec3168cbb049e 0x22c44aa8f9d1382 0xbb459386f50de6 0x8fe1a481fb068a) (w 0x169c7ce8d650ed5 0x2c9c1a481fb047e 0x2d9a225c6f30bf2 0x271c3b58a430d16)) (q (w 0x192c2d381fb1386 0x112c1a6836f06da 0x17e483a8425016e 0x3fc06a86f3134e) (w 0xaa47ae8e38816f 0x7ec30b8cbb1042 0x8fc725870b0216 0x1bb436586c90dea))) (q (q (w 0x6b211fc5651c5a 0x1d8c3e281af1f56 0x29dc555878308c2 0x23426983e30552) (w 0x24644f5892f1402 0x410c825902d133e 0x1bcc593823f1446 0x15ec2bc85750512)) (q (w 0x36d465a9040847f 0x134c37a904b011a 0xdbc511904b1402 0x8fe2bd86f3047e) (w 0xaa416b89f910d1 0x27044dd89011976 0x1b2c72e870b12aa 0x2c9c37a86f30dda)))) (q (q (q (w 0x10945268a78884b 0x1bcc2fc8b270896 0x29342d344258aca 0x10941b7836d14f2) (w 0x1bcc2fc80b7047e 0x269c07f80d520ea 0x8fe18f8304816f 0x42c1a2874b20fd)) (q (w 0x41fa212c6f5088a 0x28ec08583450cfe 0x109621286f30dea 0x2d9c0468627135d) (w 0x210c404903f14c6 0x290c5fe87631916 0xdb477e86f514ca 0x10941a6836906de))) (q (q (w 0x1c1824425938a 0x392c11c821f187a 0x111671686ed0d96 0x15942bd8a0b06de) (w 0x35483a8289084a 0x109605b89a701fe 0x30f484286cb0609 0x8cc3858cba8897)) (q (w 0x11a67258e0508c3 0x112e096844b03de 0x275445e8e731f59 0xe741df89ff12c6) (w 0x87c37a82331976 0xbb470286b117a6 0x271422583450692 0x22a2225c2890de6))))) (q (q (q (q (w 0x14a43e28d77029a 0x189c51b8a17142a 0x298c3ec860109ba 0x2d246838087208e) (w 0x28f441c843718fe 0x2ff4246884d100e 0x372c4ab414d9486 0xefc03a8f350977)) (q (w 0x12041f184c7073a 0x87c206800d0466 0x19fc5e985891616 0x42c1a2834905da) (w 0x2ff426686f5029a 0xa2437989c51486 0x1114505414d8896 0xa240a685650af6))) (q (q (w 0x2e8477586ce829b 0x112e0e3819e888b 0x411c53189170fb1 0xefc22544f397fa) (w 0x10dc0a580fb09e6 0x29943a98c7f028e 0x12ea07dcbfd0b52 0x131c0d180751e86)) (q (w 0x2e7c24080f301d2 0x1c0068679050a 0x1c443038a8f1e52 0x3bf221bc5a90de6) (w 0x42c2228437077a 0x1d8c26686f501f6 0x27145328a4317fa 0xdb41b4834d0512)))) (q (q (q (w 0xdbc79d814d06de 0x269c05b8425029a 0x1bdc07f80d520ea 0x35647380b781aa) (w 0x2e4207dc36f2131 0x3fe0f682df0c7a 0x35437880b711c5 0x136426e907a816f)) (q (w 0x37545fe8a371072 0x307206ac627147a 0x764711414d9c52 0x15645f744258026) (w 0x1ab437544378062 0x13ce176824c8897 0x132a29ac27f05d1 0x18e471645559852))) (q (q (w 0x19fe35b855e8cf3 0x1b3e81b83271975 0x256c12785110edd 0x381c725470f9046) (w 0x189c5ce472d969a 0x1dae019821e8e97 0x1f6661e8bc91c95 0x2026430824d10e1)) (q (w 0x21c64ae824d13e5 0x9364b2824d1401 0x2272458c0b71141 0x2de45880b70de2) (w 0x3552103c2071bb9 0x289c45948b18572 0x135425b48b3982a 0x84c11e861c934f))))))) (q (q (q (q (q (q (w 0x1fcc69f89c8938f 0x22d480549f9947a 0x28ee2b589c8916b 0xe741dd82a90e1d) (w 0x70c76483e507d2 0x1c3e37c80ff016e 0x3e0407d8cb11a31 0x162207dc6f90cf2)) (q (w 0xbe435b88ad0822 0x2ff2526c133068a 0x2e066a08b0d94f2 0xd2484f86b72139) (w 0x2e760998a4d068a 0x2e7437d870f1701 0x3ec05b86f901fe 0x208c2798c3c81f7))) (q (q (w 0xe741dd82df12b6 0x70c76483e507d2 0x350469344f38512 0x32ec14186fb0d46) (w 0xbe436a907105b2 0xa2437c84f3100a 0xfba387c0b701f6 0x87c0028e9b030a)) (q (w 0x4cc83f83490a1e 0xfbe4fc8c770a86 0x19245c0909f1499 0x1c3c1f78d370df6) (w 0x1be407d84f30512 0x7b45c443ef816e 0x201417c83ef0e1f 0xa2437c80fb09e6)))) (q (q (q (w 0x15642c140fb816e 0x32c434083ef8a6e 0x19e431c8f811abe 0x11e47f144f38bf2) (w 0x3ec506468187ee 0x293673d8a4281f7 0x1ad44e34b89a0b2 0x324c10983e91896)) (q (w 0x2dc0e1828901f6 0x282403f8da68427 0x2b6c43c88651372 0x2e7664585e90ffa) (w 0x2e8644d856d1385 0x215e42b84e11175 0x199c114830b0f15 0x14041c583890522))) (q (q (w 0xae427086910d26 0x27245048f9902b2 0x21e443289d91182 0x2d5c50189ef12ce) (w 0x1fdc56d87390fd2 0xcac21487fd0fe6 0x10a644c89c08453 0x1bec84c905f0451)) (q (w 0x8a610980fb0df2 0x1bec5c081330a75 0x19fc1a24501816e 0x29342b28a790266) (w 0x3ec05b82290a02 0x322c52142138426 0x14060b58aea8453 0x1d2c4b090330a21))))) (q (q (q (q (w 0x93451e876f104a 0x1be422588711012 0x8f41198c4b05da 0xfa4649839d0552) (w 0x84c05b81c307ca 0x2552126c28901f6 0x1bb2225c8850ada 0x20145ce85650d5a)) (q (w 0x2822288c0b70512 0x417c29dc879208a 0x2f4c3e5821e8ccf 0x4cc1a48e050d62) (w 0xbe407d85110cce 0x84c144824d100a 0x14ea109c6f9016e 0xae46ee424d94f2))) (q (q (w 0x7ec43c88651412 0x84c12681330692 0x3ee37c80b701f6 0x2832109c82704bd) (w 0x1b3c37540fb81f6 0x22c4504425f9e4e 0x3a6c7f142b990f2 0x14460dc81bd02d6)) (q (w 0x14ee5048eb90571 0x31dc288812f1fc5 0x3b2416e81f88a23 0x41cc5f4851107d2) (w 0x18fc2c14511838a 0x336c37590950a5a 0x1bec5c0466785f2 0xd1409986670cff)))) (q (q (q (w 0xbe47dc8327100a 0xf941f482d7079a 0x3ec28881c50512 0x5f40dd4511816e) (w 0x86c28c46678126 0x24c69545199fc6 0x20260978c8e8f97 0x202474e8be90f91)) (q (w 0x144405b80fb038a 0x199c3e58d62904f 0x10142068fe30d06 0x4cc31f86150b06) (w 0x2d6440286ed0dd6 0x84c18d8fb9064e 0xfa416b82e3079a 0x71475d88091a12))) (q (q (w 0x1f243338b808427 0xb5c1e68b590266 0x3aec40483e507d2 0x14444138213038a) (w 0x3ee14480b701f6 0x84e6f681330379 0x2ada288c6fb0309 0x199e05b81c31d3a)) (q (w 0xeec0078e8d0451 0x12c53c853d07b2 0x6e40dd8133014a 0xdb41b7836902d6) (w 0x2e22114c1c31d3a 0x4bc0e18b9506de 0x2dc07d82290cce 0x30042a084128453)))))) (q (q (q (q (q (w 0x187454586a50d66 0x1b7c36e86250d7a 0x17943fa8a2d141e 0x1bec7468d410b86) (w 0x29e41ef8229069a 0x161607d836f0b0a 0x3ec1b782290cfd 0x199e1b7824c8b87)) (q (w 0x4cc2e1468381f6 0x186481747cb816e 0xd2c30cc5630b12 0x2bec17f85131a26) (w 0x8a41b786fb1702 0x2ada402c7cb01f6 0x201410f834b05fe 0x1f2c07d836d0512))) (q (q (w 0x27645cb89b8900b 0x204e3f988131406 0x13d430a840d2145 0x198c3518c9f0d3e) (w 0x29439d48279026 0x13d4206858890e3 0xd2c3518c9f0d6e 0xdbc40988270cc6)) (q (w 0x209e37d86f907be 0x1be400885e511fa 0x3c11486fb1a82 0x3a34438836906da) (w 0x20142e180fb07be 0x410a44cc0b70f96 0x21c444c905b104e 0xda405b8e8d001e)))) (q (q (q (w 0x3ec1ef836d06de 0x170c40280110f96 0x2a445178560904f 0x198c48f86a703ea) (w 0x373c82d88130a0e 0x93c81148999b72 0x52c2f38a030ffa 0x2943528a81099a)) (q (w 0x1be41ef83691132 0xbb41b68db9016e 0x35043e58289173e 0x20142e188270df6) (w 0x170e11480fb06de 0x35042e185c112c9 0x3ec114836f0df6 0x170e53c853a8b83))) (q (q (w 0x3ec1b785c11481 0x161435b87ee8b83 0x8a400381050016 0x86c1a580fb06d2) (w 0x41605b85c1025e 0x1fbc70e86b90c3d 0x4143418ccd0866 0x4bc07d821b0696)) (q (w 0x6fa082c0b70b82 0x1c00280ab0a22 0x28bc65688128a23 0x158c2b2850711fa) (w 0x61482d8df30ac2 0x14444fc86fb1b72 0x144600380050df2 0x158c01586b70695))))) (q (q (q (q (w 0x1bec0c28df3037e 0x4bc08285110b86 0xf7c2e08005000e 0x3ec1b6836f016e) (w 0x35ec1f341058452 0x1c05a451185b2 0x6f402981851a96 0x1bec5c081330372)) (q (w 0x8a41b780b70512 0x2bea2c2c10501f6 0x170602980b51a96 0x170e003821f1755) (w 0x6e40de80530309 0xdbc33f81330df6 0x4142c285c30452 0xa2405b80fb06da))) (q (q (w 0x27b42958b90820b 0x283a114c2e31086 0x1fd4516852b8dbe 0x189435184cd0bc2) (w 0x2d946a085110506 0x326c1a68a790452 0x20dc288422985c6 0x144c5d580130ac6)) (q (w 0x1bec11481330426 0xda417186f91d1a 0x71407d836d06de 0x192a114c0b7020a) (w 0x2fa40ef88431d56 0xdb41b783691d3a 0xf22c2c1c51012 0xf606680d108aa)))) (q (q (q (w 0x2dc08285850cfd 0x33607d836f0452 0x144c68986191755 0x334099821305fe) (w 0x4140e280fb06de 0x245c3f840cd816e 0x247a068c7c70ffe 0x6ec026803d05ae)) (q (w 0x29e411480d10126 0x202406685c30426 0x2dc1448105038a 0xdb41b78369069a) (w 0x2fec36f403d81f6 0x290c41c8a0f099a 0x2832026ca79147a 0xeec50e403d807a))) (q (q (w 0x170c1a881bc819b 0x2cbc0f440d18266 0x13ca07dc129067e 0x4161b7814d0e02) (w 0x26da0a6c1290f91 0x21d2114c87700fe 0x2940df445598e2 0xd2c1cc81be89e7)) (q (w 0x2c322c2c21b0912 0x350414486fd020a 0x2dc0e1803d0e06 0x104428d85888b87) (w 0xab41a28f2505f6 0x269c4da45e18e06 0x2bec6f88871082a 0x150c72a80750266)))))))) (q (q (q (q (q (q (q (w 0x33642d9839a8c33 0x4cc43a861905f6 0x2dc2a18e5500ea 0x1fcc56d87cd007a) (w 0x269a2d9c5e50ffa 0x412c3f988750f9a 0x158420a842d20b6 0xf7c74685b30aca)) (q (w 0x1d40da85e107b6 0x150c09985851caa 0x17e43818d410b86 0x1bf408281c30e02) (w 0x1616144803d016e 0x116a2d9cebf0aa1 0x1bc469b445b8486 0x186605787ac8bc3))) (q (q (w 0x2eea30fc28910b9 0x4477046838656 0x1f2e2a18e548f5b 0x12ca2ebc5d714e1) (w 0x17247cc44b38ba6 0x11ae2ea846a8fdf 0x3b523ffc1c117d1 0x7cc253480586d6)) (q (w 0x204e2ed8f5c894f 0x309a413c71f14c1 0x19147df485d8b9a 0x226638b8bb090e3) (w 0x1d2a47ec06f1c51 0x3a345a1474b8e2e 0x27e62058cd6934f 0x91a31ac5fd0c69)))) (q (q (q (w 0x176456a424783aa 0x26264c489ca8bb3 0x3ea2dec5ff0b79 0x3a3459e40fb825e) (w 0x287638c8a329397 0x3d82517c721154d 0x17347a645d18ba2 0x173e39085ce8b9b)) (q (w 0x1f9a519c1d516e1 0x7d466347e783ea 0x176e2ed8a749483 0x2ab2530c36f1e4d) (w 0x2d3470345c98b92 0x29d60f68f4094e3 0x19ba548cb4d1f61 0x18042c3466f9d1a))) (q (q (w 0x1eb600a87ac8b0f 0x2172253c1c3094d 0x174c70c485d8e32 0x114622889f88ba7) (w 0x17124fcc5d51ed5 0x1c6c63145c58e3a 0x129674684a48e37 0x30fa520c2db1481)) (q (w 0x7142c245d58baa 0xda477e4585816e 0x1bf464a8d4d154f 0x2ab460d83e4955b) (w 0x161464a86fd1a9a 0x135425a4585807a 0x13e620484f8955b 0xf8c74d82df043d))))) (q (q (q (q (w 0xd141cc838f037e 0x338c39b4ad58692 0x35041b683df1b72 0x170c099870315aa) (w 0x1bf408285850386 0x41614480b7007a 0xfa41d582df1df9 0x2a9a2c2cc9507ca)) (q (w 0x325437e858506da 0x6f2082c03d020a 0x16163c981b91b7a 0x170e097812903b5) (w 0x186c20a84b71371 0x9323c9c6930c4a 0x417c15c424d838a 0x189405b8105038a))) (q (q (w 0xf437e824d04be 0xa2405b81c5020a 0x41405b81c50cce 0x324c1d58ec6849b) (w 0xf414483e507d2 0x53215cc24d020a 0x20240dd81b90126 0x5ec0bb87c88127)) (q (w 0x199e4048093029b 0x24e1f283930125 0xae21c9c00f0a31 0x93401e80b70126) (w 0x6e2049c03d0dfa 0x192c19f821b029a 0x4142fc8a790a76 0x934049836f06da)))) (q (q (q (w 0x2dc33380b7007a 0xf4380824d007a 0x26ca049c03d0dfa 0x8cc25b821f0f26) (w 0x37c41f184150552 0x1fdc3e68b57071e 0x322c03a85f90fe6 0xbec74d81d9014a)) (q (w 0x1eb40998349068a 0x416c0e28a810a86 0x2a0474d81d9014a 0xd240e285430f5a) (w 0x536099834505f6 0x6d40bf8de50f95 0x1c040a6424d8266 0xd241a282fb049a))) (q (q (w 0x185c6f8414d8266 0xbec0a6825f14e2 0x4cc1a2834905ea 0xa1c77e414d838a) (w 0x37cc71f804b00aa 0x150c2e38df10cf6 0x2e7a02aca810266 0x3417d80b518fa)) (q (w 0x2d62a18289000e 0x2a0405a870300a9 0xdbc1b4836d0266 0xe5477f8efc80ab) (w 0x5dc12685c70696 0x4cc02a817f02f6 0xda41b681c50386 0x1c041ed836f07be)))))) (q (q (q (q (q (w 0xf405b8289029a 0xf42c28093020a 0x1bf405b80930266 0x9e44f0403d807a) (w 0x24e2708ebc80ab 0x2ff45218a6310ae 0x41637b803c816b 0x2ff20a6c1591b05)) (q (w 0x1bd453c81779596 0x5fe01e80b70386 0x3bf2126c6f50169 0x2dc61680b505ba) (w 0xf941de83b907d2 0x1bd453c803d02fe 0x19ac388425f807a 0xf9c174853504fa))) (q (q (w 0x16a437a80b5077e 0x3bf205ac28917fa 0xda453c80b520a6 0xf405b825f06da) (w 0x32f453b40b582fe 0x1dbc6ae8adb0296 0xb7c4ad8823049e 0xfa41ce83b90552)) (q (w 0x3bf212fc3e51e1a 0x97c1b68369163a 0x2dc0bf80b50de6 0x11a205ac105007a) (w 0x1bc1b781ef164e 0x7e475b839282ff 0x2b6c22a829484bf 0xa1e64585e90ffa)))) (q (q (q (w 0xae62648b530995 0x1bac37786c90b05 0x17a40498a6285d3 0xa543c18aa30bca) (w 0xba430b82b900ea 0x22f41438ccb0dea 0x1bc2fc81c5185a 0xf8c1548e4b03f6)) (q (w 0x5fc3ec825f077a 0x2dc5a68289020a 0x24e01e80b506de 0x28c441287bf0d25) (w 0x1894214824f0522 0x24c2258ba11cbe 0x97c1de83e30552 0x2d3472587d903f6))) (q (q (w 0x5fc03781c506de 0x2dc01e8105016a 0x40dc74140938512 0x1bcc049417f8772) (w 0x2dc14481c502fe 0x24e01e80b500de 0x392c119825f0fb1 0x34241f483b9077a)) (q (w 0x2d4049836f169a 0xf405b8289020a 0x2d616e8e308127 0x24a082c3691275) (w 0x932049c03d0de2 0x2dc01e81c50386 0x3dc60c8df6849b 0xa1e182800d01e6))))) (q (q (q (q (w 0x16bc3f78aaf20d1 0x2ba421686f51b6a 0x410c2b0855f09fa 0x4cc126856510f6) (w 0xf404986f70386 0xf43788289016e 0x7bc1b69002849b 0x1bdc0cc82b99b72)) (q (w 0x2dc099824d0de2 0x1582174c03d0126 0x62c41b85c71bf6 0x3c341a48eb704be) (w 0x1bd40e18133068a 0x66430286f11a9a 0x15846c585628317 0xda4143834b106e))) (q (q (w 0x66466180bb0316 0x93437b82e90de2 0x1eb4099803d0512 0x2dc0e280930a86) (w 0x381423087d88317 0x1bdc1828007050e 0xd241a285430f5a 0x1bc0bf813306de)) (q (w 0xa240c586f1038a 0x62e05b8093007a 0x3441a8836d1d75 0x4a068c133037a) (w 0x414c05a85890822 0x330c53f85c101ea 0x4142a186f701a2 0x4cc0dc81bd00a6)))) (q (q (q (w 0x3aec74d8afa816b 0x4cc0dc81bd00a6 0xdbc37880b481a3 0xf4049818b01a2) (w 0x175a049c289016e 0x3a6c42440b58fa2 0x62e76b8b6681a3 0x5ba126c1591181)) (q (w 0x1ec6d4416f85f6 0x21d44ea88bd04bf 0x3c212428791c6 0x32cc0fc90710012) (w 0xdbc5a686d50756 0x8f453042e984f6 0x21c4375439383de 0xe561b7831b064e))) (q (q (w 0x3d0a212c41b139d 0x1882230ca650ec6 0x15c45b386251a72 0x175a234c84d0fc2) (w 0xfb44c2453589ae 0x4c0ec8ba687db 0x14ee0fc8009001e 0x290a2b8c56b12a9)) (q (w 0x3eba2c2cc8b14f6 0xe6a2e0c217165e 0xa7c151833b036a 0x269c7468af504f2) (w 0x2e9458382d306d2 0xb4c1a6804c8b8f 0x199e74289a6809b 0x3c04576836907c9))))))) (q (q (q (q (q (q (w 0xb141658f030c06 0x19ee0538ede8cd7 0x3cf23c9c18b1409 0x2aa43ed82d3177a) (w 0x19fe33f8a0c8f7f 0x4542c2ca6b0b09 0xb2c480889511b6 0x1f2e53c82d1058a)) (q (w 0x25844e98a2711c1 0x161446e47f78c4e 0x1d8c36c87f7137e 0x28f453286bd1072) (w 0x4e437d81010652 0xd0c1a282150216 0x19fc0e187cb05f2 0x1bf43ed82d107be))) (q (q (w 0x40653c8093141a 0x404503904510ed 0x24c3ed82d114f2 0x85c35a83428203) (w 0xf7c16581011e06 0xf740498a0d0fb6 0x189c50a80d48203 0x20e4300884d100e)) (q (w 0x27ec5078a79147a 0x11a443e45859412 0x3ec5a488d511ca 0x3c0c35a834b0216) (w 0x3ebc131834d06da 0x2cbc14f8e4900ea 0x4042c28217054a 0x24c37e87db0df2)))) (q (q (q (w 0x392457940fb941a 0x406335821707ce 0x1f6c37c80fb0b0a 0x3ee50680930dfa) (w 0x2c1c5c58e2b0ccd 0x136026846985a6 0x2e4433382391b1d 0x29943b190288473)) (q (w 0x1d402680cd0386 0x8e46d882790546 0x1bf43ed86fb05a6 0x283407d86f90126) (w 0x170c7508b92809b 0x380c74b834a8b0b 0x170e1698217054a 0xd3453c883b0a55))) (q (q (w 0x1a8c7d78625099a 0x85c7408b2f0d3e 0x13437e87db05a6 0x283407d86f90126) (w 0x11a41dd8238809b 0x1bf43ed82d3160e 0x24c49640fb8df2 0xfd42028c5e8a57)) (q (w 0xa7c19f8e3e880b 0x283233fcb39015a 0x37e43c946d98dfa 0x1f2e27088788f27) (w 0x28544f7905901a9 0x27ec313884d100e 0x208e04987da8fef 0xe223fbc7f71411))))) (q (q (q (q (w 0x283a41dc2a3048a 0x7bc7de48578fee 0xeec16283e2912b 0x24ee37c8a0c9203) (w 0x2cbc1b689c71f5d 0x17e429582171e06 0x2c9a4c2c8570e02 0x2d2447149c786da)) (q (w 0xf7c7978dd30216 0x197c592829f00ea 0x14ac10b8f030bf2 0x215c4c289c7009a) (w 0x1ad4165864a930b 0x85c59783431f5e 0x1ad40c1834a8c97 0xdb41ef8f031c92))) (q (q (w 0x261441182170c96 0x2d924c2c857009a 0xf9c14f839104ee 0x208c10b866b07d2) (w 0x3eba1c8c857130a 0x3ad24c2c36d0596 0x26e43f985c50f9a 0x304a530d05b1916)) (q (w 0x274c535cc8b02c6 0x393c53089611446 0x14c02581a30b52 0x42c0c1831d014e) (w 0x70c6e983431c96 0x19ac1ef83dd05a2 0x2c9414f80750552 0x17e432f87010dfe)))) (q (q (q (w 0x2cbc4c28f030722 0x208c42b804d042e 0xf7c72481828723 0x1bf4325834b0202) (w 0x3c0c1c885f30d6a 0x208c10b8b2f130a 0x325a080c857009a 0x34bc32443918aca)) (q (w 0x1a9433387030cee 0x34ea1efcef120c2 0xdb438745f386d2 0x97c430464b83de) (w 0x83212fc9571152 0x1d9c3c587750002 0x17fc70f420d83aa 0xc2c112820d0bf6))) (q (q (w 0x18b41c4829704da 0x2054562824f14ee 0x58c3ae87611566 0x3bdc2e38c948ccf) (w 0x2cdc1b4836d15ea 0x171e1698e8d0f5a 0x19ae4ea81531179 0xb4c1ef80a1168d)) (q (w 0xf7e2a185c70e02 0x29943f685d31371 0x19ac0e483df1406 0x1c046a088e313aa) (w 0x150c41185c70e06 0x3bb21efc101009a 0x1ad61ed8ef7071e 0x19fc05981730735)))))) (q (q (q (q (q (w 0xa8c0b782150676 0xf7c02a81c7053e 0x2e945838e83134e 0x171c1698e8d0d6a) (w 0x1342a181011046 0x5bc64a87be82df 0x5be41182890202 0xa8c02c865b1cfd)) (q (w 0x2a3427a8b05015e 0x71415c86a51516 0x1a921efc2d30266 0xa8c0e482b9018a) (w 0x11a47408279067e 0x192c4d383df0472 0x2543e4446985a6 0xda410a8f210392))) (q (q (w 0x2bd414f82a31f22 0x3a3423486710cb6 0xb4c32589a707be 0x404026882302de) (w 0x13d42828dc687bf 0xae43528a8d0826 0x3a04151833f1606 0x36c448082790cee)) (q (w 0xb4c74687050472 0x11a61b688948573 0xae4338819515e9 0x269c74683df038e) (w 0xb4c026816f08d2 0x1efa0cac1011046 0x11a44d381951a66 0x208c169828902de)))) (q (q (q (w 0x41f435d416f8202 0x1a9454684130a0e 0xcfc19d8b031b72 0xdb46d886771d02) (w 0x1bf407d85f50472 0xa24026816f0df2 0x40441182d31d1a 0x2cc099847e81f7)) (q (w 0x5be7598abf0912 0x2cc0cac51319fd 0x5bc2e1858503b6 0x9dc35183e7018a) (w 0x2bd402a825104aa 0x39244c28faf06d2 0x85c14f8b2f054a 0x208c1698e8d01f6))) (q (q (w 0x1bdc026c04d0202 0x4061278c3081f7 0x441fb80b10995 0x237a0b7c00b07ea) (w 0x31ec61e4239918e 0x134378852a8573 0x281c2b589c28677 0x11fe2b8896487bf)) (q (w 0x38cc282c6f11df9 0x62a295cae1020a 0x62e77e8e47069a 0x22fc37a85af13ad) (w 0x2ff45378877038e 0x2b0a2b8ca651546 0xf3c5328aa314de 0x11a42b8818b1cee))))) (q (q (q (q (w 0x2814026833b01f6 0xcec295804d0de2 0x7ec598418b809a 0x37e40c5452b882a) (w 0x2abc2e9418b9416 0x15c60ac85af1c16 0x62e02686f10315 0x235a2c2c6f11409)) (q (w 0x232a2e1cf471e6e 0x11a457a425f84be 0x2fb47468e770de2 0x3ec0c5882305a6) (w 0xef47b340fb809a 0x17e42348f028317 0x1bcc19d86f10dee 0x16222e3c04d01f6))) (q (q (w 0x4b41a580f709f2 0x7a406284bf086a 0xa9458e8fdd005a 0x2bd459786231c92) (w 0xcec16982171cee 0x35342fc86050c76 0x1bcc2e386f10332 0x311a026c04d01f6)) (q (w 0xfe420240fb882a 0x83c724433b8802 0x101617f8f208803 0x72a21ac3650f61) (w 0x162606980cf00ce 0x65e0698197019d 0x1b7a2e3c3651139 0x1edc516882720ae)))) (q (q (q (w 0x18ee2f487fd0fea 0x1344be85c70f25 0x7046ab464b8dfa 0x28475284c88cff) (w 0x3aec4168baa8d6b 0xd2c07b8cc08e1f 0x1dd66eb8cd08ecf 0x1ec4458836510a9)) (q (w 0xd9431d47938c4e 0x18ee3c98897148a 0x1e4e4b9896901a9 0x222406a47bf92ee) (w 0x1ec63d883651126 0x25744e78ca5116d 0x1ffc37a82b70f62 0x4cc53c87bf0c76))) (q (q (w 0x192c3ed87f7009a 0x23347f48e868c77 0x273a3fac10b129a 0x208e4ae88dd1fd2) (w 0x410c6da8fe910f9 0x1bd441187b10af6 0x1fdc026863b0fea 0x18ee085864b0fb6)) (q (w 0x1ec64a98fe91351 0x1cbc3fac4dd2021 0x15ec08685e90bca 0x215e3788b0a905b) (w 0x343a458cd3d0d25 0x17fc55d4a61812e 0x285450b836306be 0x201c4138e0d09b2))))))))) (q (q (q (q (q (q (q (q (w 0x3f643d7882514fa 0x189c15b8a3d109a 0x1fdc31d885694f7 0x41a231dc00d0c96) (w 0x218c33f809f18b2 0x28f43f988250e96 0x3a1c09481bf009a 0x29fe02688f50fb6)) (q (w 0x15ac7ed87f50bd1 0x1cbc001874f024e 0x29cc0438081105a 0x299424287f30ec6) (w 0x49e0b18fe9147a 0xcac53f88cd1d0e 0x23cc4b989690fb6 0x13447a80d7129a))) (q (q (w 0x192c3fb804d12ee 0x15cc06a474f8c76 0x383450a8a7b0bfe 0x2954412880709ba) (w 0x189c15b8a3d109a 0x29f2416c7db0feb 0xadc33f8a45147a 0x23cc09388dc91e7)) (q (w 0x276c4c889090656 0x49e4e780d712ba 0x1bd40938a211fb1 0x192c3fb882d0f8e) (w 0x49e3ed874f0c76 0x1774346864f0cd1 0x15cc313859b0b2e 0x15ec443464f8aee)))) (q (q (q (w 0x3e4a334c9770f26 0x1a362b2856b0abe 0x13342698bc1135d 0x3cc0768b9e8e9f) (w 0x49c33487f50f8e 0x49e31d87db009a 0x3fb231dc0ed1101 0x16ac3ff8873176e)) (q (w 0x37545fe848d14c6 0x1ebc4f189971222 0x288c37a89d3147a 0x2584026897b0fb6) (w 0xe847e282068cd3 0x18b41c4830b01be 0x265c48889fd2066 0x58c3b7873913c6))) (q (q (w 0x288c51a420792c2 0x21cc1038a61099a 0x29cc4fc89b3010e 0x1f6c4e9904d1fd2) (w 0x1fcc01f896112f6 0x1bd45328763147a 0x1fdc026866911c2 0x19a609389f50c96)) (q (w 0x21cc44d836516bd 0x13f434647f58cfe 0x22ec53187ef17fa 0x25844bd81290fea) (w 0x29943f68a3d0f5e 0x1a3418947f593a6 0x166c2d584fd203a 0x20cc3268c1f18ba))))) (q (q (q (q (w 0x2047d08485040e 0x29cc0b1810b010e 0x1fd4470904d1fd2 0x265c488897b13a6) (w 0x20e406b896113c6 0x29943f68763147a 0x81e3f8804d0dea 0x1fd60bc816914c5)) (q (w 0x1f5c27183fd0625 0x2047d087231066 0x6b403d808d010e 0x1d8c24687f511c2) (w 0x29946ea8bfd1072 0x35c4cb8911147a 0x3b407a868d0296 0x1fdc33487f1040e))) (q (q (w 0x49c4fa864b0fb6 0x3546cc89ae824f 0x18041f68551082a 0x420441c87e3099a) (w 0x3e4c51e8a651baa 0x6fc540810b14f2 0x2ff2103c1270146 0x26f2189d0810eee)) (q (w 0x24426e85ab0e86 0x42046ea8bfd14de 0x3ea1f6ca3d0fe6 0x3e4c27e85610c9e) (w 0xfb42b2856b0d1a 0x58c085801d090a 0x25cc4b48fe914e6 0x1d8c51e8825129a)))) (q (q (q (w 0x21344038a650fda 0x15842958cc081f7 0x233407d8e8687fb 0x22da271c03f12ee) (w 0x7ec1548b311cae 0x17420a82a70546 0x12ec05384c70992 0x2ff442688070626)) (q (w 0x2262189cdd5099a 0x3404398884704e6 0xd8c1af85290f8a 0x285450b8917146e) (w 0x213440388250c4e 0x193e51e88390c02 0x29cc1f6801d1045 0x26444ae88dd139e))) (q (q (w 0x180426c84dd0c9e 0x28f441c8dd517fa 0x36d21f6ca650ec6 0x42c43e9043144e) (w 0x1dde41a85248cd3 0x1b6c1e983d7062e 0x7ec2fd8349069a 0x189c50b8b31188e)) (q (w 0x34041cf83868faf 0x17743918a7d01be 0x12142cb89bd0f8a 0x208c5398163003a) (w 0x276c4ae88dd139e 0x10543eb89091322 0x19a4346856109fa 0x15ec2b985771f26)))))) (q (q (q (q (q (w 0xfc1f685650ad6 0x1d8c51e88390f5e 0x1dbc39c8a650fda 0x1bd41c3c84d100e) (w 0x1bdc144804d09c6 0x81e09387f7040e 0xc4e02683130f7d 0x22ac4b88b3f0fdd)) (q (w 0x201c3eb44e3929a 0x28f442687af1072 0x10542718a1f0f7f 0x4cc346856109fa) (w 0xc4c2b2856b1f26 0x1340bd816b02fa 0x136426e864e8627 0x21f2271cdd517fa))) (q (q (w 0xff2327c10b18fe 0x15ac3468f930a1e 0x201c08587930aca 0x3ec4268c7f12e2) (w 0xfc0068977119a 0x158420a87be81f7 0x15ac2bd8f930c9e 0x173a1fec4e30aca)) (q (w 0x22dc51085b11aa2 0x29f40ba82bf0576 0x242451e8387064a 0xff446e89db1322) (w 0x15dc026814b01f6 0x3ec1fe874f1baa 0x1fdc02683130dee 0x81c0a581270512)))) (q (q (q (w 0xaec26e8fee81f7 0x211c6ea8bfd0f5e 0x14ac3b34175947a 0x4b4689868d0ac2) (w 0x15942b58f93040f 0x213440388f50f26 0x3e4c10388808627 0x138c2b2856b0af6)) (q (w 0x81e42688070626 0x237408ac115112d 0x10542a8810b160a 0x29144d780a10992) (w 0x375484087e3099a 0x166a189cf9314ca 0x273c0b385ab0a06 0x2ff44ae89db07da))) (q (q (w 0x137426c8a650fda 0x131c22e86f51baa 0x29144d780a1160a 0xa246ea9081099a) (w 0xc4c096854301ae 0x1f1c50f804d12ee 0x1fdc02686f7040e 0xdea189c0fb024e)) (q (w 0xe1e7f181e703d6 0x18ec71f43ed8676 0x1f1c271856b0af6 0x31644b843fd91ea) (w 0x1ad437c89f689c7 0x42042668a45135e 0x3d4076868d1baa 0x192c103831307fa))))) (q (q (q (q (w 0x49e026812701f6 0x288472b82bf02e9 0x1a340938171116e 0xc4c1fe80f501da) (w 0x25dc4ed89911212 0x13407d820712ba 0xd346a941278c96 0x81c4bb81271e42)) (q (w 0x3b407a864b0d1a 0x3ec02683fd01e6 0x1ce441d40fb8626 0x403426f8090824f) (w 0x1cbc39487c50e8e 0x18ba0b8c01d023a 0x3db46bf8b670742 0x5d651e87af06ca))) (q (q (w 0x3ee07d85850fed 0x283a103c3a10e61 0x28c54043138de2 0x14ae0948b0487fb) (w 0x1fb45fe83910b2d 0xc8c1bd439194ca 0x10141a580f9041e 0x165e09682ff0a26)) (q (w 0x16c663f810b0721 0x283c37880fb1415 0x42c63c40fb81f6 0x18ee63f85cf185e) (w 0x192e35d86f11ea9 0x2d7a29fc53f0345 0x14b474a46b5921e 0x3502394c51b0812)))) (q (q (q (w 0x1bdc50647478dee 0x1e4e02e8cfc8e9f 0x1d3a3dfc0951b09 0xaa44e547d78dfa) (w 0x1fd64be890f07ae 0x28f43d78c0f1139 0x28b44be8dd5099a 0x3e4c2b587f7909a)) (q (w 0x2332416c0fb009a 0x21f2419c94d1fd2 0x303c327888502c6 0x28b408581331066) (w 0x133451e87af109a 0x4cc41148359baa 0x20d442b483b8216 0x3407d804d141a))) (q (q (w 0x215e0998668906b 0x20b441a857b1616 0x1f5c0068a650ec6 0x107c21e84fe906b) (w 0x27dc2a8854f122a 0x1ca63948dce883f 0x258c48a817114e5 0x16b42d58a650ec6)) (q (w 0xfc47188b797fa 0x107c0858aff0512 0x28b42d6899b0c02 0x21345fe8dd50fc6) (w 0x3e4c2b5803f14ca 0x233c0ba887c91e7 0x2212467c8cb1186 0x20cc4678fe9181e))))))) (q (q (q (q (q (q (w 0x2134516810b1076 0x16b42d58a3d0f5e 0x20ce6ea84cd17fa 0xc1418e81a31179) (w 0xf5c1ce834d068a 0x144154897d108e 0x29c3c984c70546 0x16bc26688330e52)) (q (w 0x345fe8dd50b52 0x28f43d788f307fa 0xc942d6862e9077 0x1e4c4f084cd0612) (w 0xaa413682a304a6 0x238c36b85cf07ae 0x184c30881d707e6 0x28f43d7884d100e))) (q (q (w 0x3f1a1f9c0a70ae6 0x1d0c398809106c6 0x26f43e283a1073e 0x29cc242863b003a) (w 0x257446e882302c6 0xfcc484899113b6 0x12ac0fd820f0822 0x1ca4660851b082a)) (q (w 0x19a42af856112fa 0x15942bd85730aee 0x28f43b187af1076 0xa2401f800d14ca) (w 0x3ec3eb88f307fa 0x67a048c835009a 0x30c4477419f839a 0x40a21f9c1d303aa)))) (q (q (q (w 0x228220cc8e70832 0x24744d1817582ea 0x15ac4c089670cd3 0x2ff437885ad0b56) (w 0x27ea36bcf930ad6 0x1b5e36b87438de2 0x208e501862d11cd 0x259a41ac04d0dad)) (q (w 0x19a44c0483b8de2 0x20ec37885ad0b56 0x19a602687d717fa 0x215c34686b7173d) (w 0x1d8c04888350af6 0x1d0a41ac7d714ca 0x19a604888350cd2 0x40a47f480df2039))) (q (q (w 0x24744d1882311ce 0x1ce4532876313de 0x16b40ba47438ede 0x24744d18bfd0b56) (w 0x15ac411c9fb1302 0x1cc41b18524906b 0xe841cf88310c5e 0x121431d83ff0f8a)) (q (w 0x239c4268163145a 0x27bc4c0891d1346 0x208c2b9857713f6 0x20ec41a8f9307fa) (w 0x1f5c33486f1009a 0xb3c20040918122 0xffe7f488e287fb 0x10064718fbb1369))))) (q (q (q (q (w 0x1c9403a8a7311c5 0x1343fb80fa8c77 0x1fde31d84008cd3 0x215c2b08ae90d19) (w 0x15942b5857b1f26 0x1f5c53287630cd2 0x1343eb86d70cd3 0x242c3258d128daf)) (q (w 0x20c61f6840505fe 0x19a42fa80910dae 0x1bcc5064669809a 0x19a437c86690daf) (w 0x103c24d8bce8cd3 0x20d64c784c3080e 0x131c41b8d150901 0x21f453980751706))) (q (q (w 0x14ae379852b106a 0x36e4467cbaf07ad 0x1d9c790820f069a 0x303c2958dcf01ee) (w 0x1d8c266897d025a 0x299452187af1072 0xfb45068963147a 0x19a441680fb009a)) (q (w 0x1fd2295c7d70122 0x1d9c7908837069a 0x1a342b0850901ee 0xfb4096852b0aca) (w 0x2443eb804d105a 0x134411452b81f6 0x1f5c295883b0de2 0x165e2cb83ec8ecf)))) (q (q (q (w 0x165c7c9856b0ecd 0x13404886690a56 0xb3c107829e8123 0x165e04889d48a57) (w 0x165c334c6f113b1 0x6dc76740918122 0x3de07b8c4c8b2f 0x2443b3c6f51419)) (q (w 0x130a048c0910df6 0x13345e047f59a3e 0x2a72411ca43149a 0x5ac3e4482d87da) (w 0x22da41dc09102ee 0x1c9447189630802 0x3e4c4ea841f1336 0x61c029803f1c42))) (q (q (w 0x29943f187630122 0x18045fe8a43091a 0x1d3c41d8a3d1072 0x131c4198728883f) (w 0x61c0298e2101f6 0x20ec52184cd0122 0x107c4ea874f009a 0x20ce0e781bc883f)) (q (w 0x14c02c816b0f7e 0x3e4c099882d1616 0xf04388482d8ad6 0x2fb45be800f107a) (w 0x1646608b0b041e 0x146c5e084110a62 0x193c34687290b3a 0xcec2bd8a0d0296)))))) (q (q (q (q (q (w 0x61c0c0856b1f26 0x3ec048841f105a 0x5da19dc04d0e9e 0x3b407a868d02d2) (w 0x258a0bbc0910676 0x147c24085b50fee 0x152c203843b07e2 0x1d8c7c984151646)) (q (w 0xf062468a650fc6 0x29943b1840112c5 0x18043ed83c1106a 0x6245fe8a3d1072) (w 0x290c266800d0302 0xcec07680f50d1a 0x3ec3a781770122 0x120431d418193aa))) (q (q (w 0xf0641a8b23080e 0x26d4539808302e1 0x258c1ff83c111c6 0x1d8c1f985ab1336) (w 0x290c24684cd14ca 0x28f441c860117fa 0x52c0c0828913aa 0x5dc07a868d001a)) (q (w 0x3ec048833b01da 0x25f20b8c74f1f26 0xd2c1a68837119e 0x290c3d784cd1e42) (w 0x1a3407980fb147a 0x5c40768563009a 0x5c6048833b01ea 0x1ff20bbc1cd1869)))) (q (q (q (w 0x1bcc0b841819452 0x14c3924171941a 0x1bd40b8433b80b6 0xf0637e8171941a) (w 0x27ec4d1816b0831 0x22e21f8cab71a82 0xfc2080c4bb0202 0x296c0a583f30de2)) (q (w 0x18043348bfd0ede 0x15ac3ed884d145a 0x292c81243f19f26 0x3b407a86bb0d7a) (w 0x3e4c2fa83f101e6 0x1efc19d8a4c87e3 0x3ba21ffcab700b2 0x2a2450e8409081a))) (q (q (w 0xd1435e8609069a 0x3cc07680f50d76 0x15ac1f886f107fe 0x5c404880fb1f26) (w 0x5d21f8c3c10bea 0x259c4fd89a30b56 0xfcc2428bfd1302 0xbb408041758296)) (q (w 0x4cc4188b9f02d6 0x1f6c2fa814b009a 0x19a437881748203 0x5c402680910782) (w 0x1bc43a1896682eb 0x215c1c885af0202 0x2440a5876f14b6 0x1f6c0b8866907e2))))) (q (q (q (q (w 0x15dc2b9857b0782 0x4164411410182ea 0x2441f680590f7e 0x5c408086f107e2) (w 0x3c82080c04d01f6 0x3d468981758c96 0x2441f8810101e6 0x5c437d85f502e2)) (q (w 0x282c048c1710df2 0x282a080c0910626 0xd347db41718626 0x33040148b828627) (w 0x1437d87030dfe 0x1bfc2fc4391800e 0xe4610a83908783 0x188a1f6c2151eed))) (q (q (w 0x1c6df43f18bf2 0x188470e834687e7 0x1dd21a3cabf0d72 0x15c26443ff815e) (w 0x3b6c56f800e8803 0x106617c86c68823 0x130a20fc1090345 0x157221dc3f507ee)) (q (w 0x34d22cec3f907ea 0x1a722dac85b0c0a 0x343a31dc6050c0e 0x77c55f464b814a) (w 0x193e2168d4919c2 0x2a0a334c6831f49 0x4c46474683840a 0x251434189f48d1b)))) (q (q (q (w 0x1ae60958d228d07 0xda341c6831255 0xde0a3814901fa 0x18e430e82331cb5) (w 0x120426540fd958e 0xf9c5ae8b648c3b 0x266420946c787d2 0x2ac0df472993ca)) (q (w 0x1dbe5c289348e87 0x280c4dc85d313b1 0x93612689d88eeb 0x15823dfce810d45) (w 0x21aa016c02d0052 0x1e47f48b4900fa 0x21e23d8c0790f62 0x58c2d847f780fa))) (q (q (w 0x208e03c8a648b63 0x34a22d8c0790b61 0x1e45fe482d80f2 0x20d616f8dfe9063) (w 0x26e473d8fb510f1 0x1fac2e9483b80f2 0x8143c082968ba7 0x127c47c478180f2)) (q (w 0x20f63228cdc893f 0x37fa42bcf5f17bd 0x317242dc37517c2 0x274a45bc0791882) (w 0x32fa45cc9a909a6 0x233e30181f10c0a 0x23ce4d487ef115d 0x23e603c8ad30355)))))))) (q (q (q (q (q (q (w 0x26da484c1351971 0x1c644f6490f8e32 0x24ae38c892e922f 0x1a624b4c1c71ec9) (w 0x29a44bd4973849e 0x272e16e8dfe9323 0x276e71686451839 0x174e03c85d30359)) (q (w 0x86621982190c45 0x27b64fa82051289 0x1734705810b04dd 0x33b2137c07909a6) (w 0x2de42ca49f98476 0xd1250ac07908ca 0x1e40d54a179886 0x6be03c81ae8357))) (q (q (w 0x17a22a5c0790a95 0x1e42f245e980f2 0x6b603c81ac8bcb 0x29ba0d8c0790361) (w 0x1e42cc4a1d80f2 0x165603c85948b33 0x178a2f3c0790bcd 0x1e42a845e380f2)) (q (w 0x154e03c85528aa3 0x166a2a7c0790a9d 0x1e42a6459b80f2 0x288603c8a7c8a9b) (w 0x12da25ac0790969 0x1e425c44b780f2 0x288e03c8b488973 0x28aa514c0791675)))) (q (q (q (w 0x1e457b4a2b80f2 0x28de03c8c32946b 0x213251ec079147d 0x1e4425484d80f2) (w 0x1c5603c87149097 0x3282210c0790841 0x1e46184a3f80f2 0x292e03c8c7e948b)) (q (w 0x3312243c079090d 0x1e45214a4d80f2 0x295603c8d0a9487 0x305a530c0791ae1) (w 0x1e47124a6580f2 0x28be03c8a2e94d3 0x2aaa39bc0790e6d 0x1e47a14a6f80f2))) (q (q (w 0x29f603c8c2e94f7 0x339253fc0791561 0x1e438d4a8380f2 0x2a2603c8dd48e37) (w 0x3cd2192c0790649 0x1e44234a9d80f2 0x2a9e03c8f9a908f 0x3f6a555c0791bb9)) (q (w 0x1e449b4aaf80f2 0x121603c8484926f 0x3f3a558c0791ab9 0x1e472b4abb80f2) (w 0x2b2e03c8fde958f 0x3012569c0792009 0x1e47ec4ad580f2 0x35603c80d495bf))))) (q (q (q (q (w 0x24a4e8c07913a1 0x1e401e409380f2 0x2de03c80b6807b 0x1182533c07914cd) (w 0x1e4556446180f2 0x22ce03c88b2955b 0x416a22cc07908b1 0x1e45b34ae980f2)) (q (w 0x1cf603c873c95d7 0x22c2026c0790099 0x1e404848b180f2 0x1ad603c86b48123) (w 0x3ea2d9c0790b65 0x1e484040fb80f2 0x2bce03c8d5295db 0x3f5257bc0791fd1))) (q (q (w 0x1e40804afb80f2 0x18e433a8f2a80f3 0x3562080ca991f02 0x1bc5064b038052) (w 0x251a586c71d140a 0x19146b04b27868a 0x19141ba8d69166f 0x154259cc06f03de)) (q (w 0x19a44644b3b8fc6 0xbe48384669911e 0x285e50b86ba911f 0x13241d7c033075d) (w 0x2cfe15287da967b 0xf2c21c80050f3d 0x1e7e20d85528797 0x8825a1cc1d1d15)))) (q (q (q (w 0xdcc57a402b8056 0x3e5c1514b4986ea 0x17444e04b53853e 0x289c7a445d188ca) (w 0x38f46374b598356 0x1f40d74b5d86de 0x28e651c85e696cb 0x2d9e2ba85790f89)) (q (w 0x27525b8c6f712c5 0x93c5374b798dea 0x3ebc3ed4a6f88ca 0x3d5c1e9834d0552) (w 0x38ec3764b7d87aa 0x4b45a04b8186d6 0x2e1638481a29683 0x72e067806b0395))) (q (q (w 0x20942f384930d21 0x35d2249c4d90fe6 0x1bcc4ff4b89826a 0x33d25ceca0d172b) (w 0x2e9637786ed0c86 0x2eae26785ad0bcd 0x191a5d7ceb30c45 0x43439740bb8176)) (q (w 0x2eee11d88949763 0x6ba5e4caa30bd1 0x3e025efc07b1f4e 0x4e25f0c36b1c76) (w 0xa425f4c005001a 0x89c6e84bef844e 0xa4c06e80490046 0x2b6c0d781ad052a)))))) (q (q (q (q (q (w 0x3bf2113c30f14b6 0x19d46d24bf58cea 0x72e0e580d297f7 0x31525fec6430d49) (w 0x9fc6054c058d92 0xb6c77e4c1598ce 0x8c61188634982f 0x1da231acbef0ee5)) (q (w 0x1e34179476986c2 0xf5c11383d48f1b 0x3640d542278f6e 0x3fc206cc10d028e) (w 0x26d260dc7b715b6 0x10542a84c1f8986 0x30a652d8fa8984f 0x361a616ce2d0099))) (q (q (w 0x347584c2f8146 0x30ce70187c89863 0x19e033816b0339 0x282a61ac24f1489) (w 0x2e7a586c719161a 0x29c0ee48a5914a 0x3106587859a987f 0x132a429c8530969)) (q (w 0x85c3114c479b36 0x313606584fa9897 0x3166098812b11e9 0x166a631c32d0a9d) (w 0xa543ed47eb8fd6 0x1f5452d81ac98db 0x3c0048ed898e3 0x31ee6e487da98f3)))) (q (q (q (w 0x31f623a87090951 0x25f263fc47500bd 0x364a647c6f10e42 0x323c3ca4c938f26) (w 0x140538ea88f2b 0x321a647c26104c6 0x302c35286730c86 0x321e21d8fa30d46)) (q (w 0x1b8c38886f30795 0x10ec32186390d2e 0x1b8454543cb990e 0x18e47fb4c958e22) (w 0x9cc1358388992f 0x1dbe0c9876e84d7 0x262a4c3c59d130d 0x386c28a4ca18dea))) (q (q (w 0x1bcc4ca45158d92 0x12d458b8c68994b 0x31a663884b4962f 0x17e2638cff718a1) (w 0x191458a8c4f19be 0x58c3f58a72989f 0x32be34a8710995b 0x26c2659c0f3037d)) (q (w 0x1bcc4a985f90f0a 0x2d7c3d78a310dee 0x219c15482c9124a 0x26b433a8a411532) (w 0x3fdc602879512da 0x1b043658c4f0c72 0x1e167f9834d18aa 0x243398ccb120d))))) (q (q (q (w 0x319c7808013001e 0x1b2c3c28d1f182a 0x18e47fb8c4f0c12 0x32a23c2cc55180a) (w 0x1c1c37448679f0a 0x19145e247078d3a 0x191428249078e0e 0xd3443345058e0e)) (q (w 0x31f420949258f2a 0xaa449286ed0d92 0x241c28286a304fa 0x249631d87070c86) (w 0x7a25e2c07b0359 0x1bc44be8505124a 0x242c68883ca924b 0x1bc437b86f51c96))) (w 0x485c6a31856 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,13423141001),(21,1035927981128999055),(22,118761685377159),(27,25577393810344079191474197003519500690074068238353),(28,1135012671898730652),(30,1135013221251416111),(38,136352395354240),(42,1067478468093370536),(48,16616688715103144019930474951534026758),(49,927828394320977935),(51,66496823753066854013345931),(54,9334975834338937225364),(55,139104932995265),(57,918845935957803149),(60,1117019163707097216),(72,9150620989088540393593),(73,106115154051119),(90,15680196381248863199246),(91,869295344000696367),(93,8855486620552029077654),(102,1085473624679514269),(104,8523332624588108914823),(106,38690090848697360755392578),(108,86448526675474818955157523),(115,66498742345067554189582476),(123,116010826260627),(125,9150666050926625734784),(126,623997044324487282064853745838),(127,9298244509318174482601),(128,616567288468577138173910843565),(130,1139516820879220896),(138,1035883995226955799),(145,1012721393541574235948121702410),(147,130872714015405558066536474),(166,4722776358819750961181),(167,1012654900665982928595003260938),(173,117570471193471488694116358),(175,16616688732437931716369072554770653190),(182,986376289995956366),(183,932352336927637648),(184,2031736),(186,5030639288877022623496438497558675),(187,4462635250374772020400477166534800),(191,76473413397076021429518480),(192,1589867983831310392),(193,1022435325195247754),(197,1139516820207960209),(200,25942769225122153660684405521167855167062856146970),(201,136351656190009),(202,8966158069548157690003),(203,62871116281940435107168392),(204,139104396050625),(207,544751652661596249933915259024),(213,157232243359766),(214,157232243359758),(215,157232243326990),(216,1288046537603203086),(229,515041091276092820110869381256),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(259,1012665177679282912195445588002),(261,10846928735012546469894),(262,252569993152190516990543462439),(265,7932924198398517723281),(268,1040455773166362759),(270,138554572406865),(271,1035923583082487942),(272,1035927981128999046),(273,824246153117778006),(275,71947061667895796566125446952206458894),(276,9150512881256066572303),(280,297137347494716231541116469282),(282,1053944579802652841),(284,747786512751789650465547075598),(287,1103514962096447634),(288,9335137971074227364009),(291,247607957310063223079140941863),(294,1135026963334258715),(301,623997044324275582642374926505),(303,708167595791306964464969400367),(304,1053944579064430763),(305,1053944578930204810),(306,31435871654542306642878486),(309,1414190210337841178),(311,534855080903467100332502540302),(314,1026919682966642856),(320,138552290451537),(323,86447125308449252069998639),(326,117659959222411),(336,792729752825872427),(342,1085473625619234989),(348,8486331036855090684078),(368,8892357563211104788625),(372,76171513983568989845381297),(377,1378131176279400466),(384,837769598330101906),(385,1089973376620331187),(386,1089973376486105234),(387,1089973376620322962),(392,136351656386614),(393,824256598410469415),(402,8120926288),(413,8486466158036507517062),(419,330794342172799683370721218246018749218966),(424,599232499111764944048062873743),(451,74960559017599351705911430),(456,120408805597319),(457,76171514204247570341306537),(458,75264524470952838343073969),(467,247606446115881701997610811420),(471,109413756493959),(473,6899906541816393212043),(480,16242204891),(482,9334917296341418082460),(484,9187347846252058771629),(485,42041886283446800654808606618464780473),(495,1117024663345430617),(502,70729798237272470224715911),(503,1103501219140788375),(504,1089999768187879590),(505,8929206034605582499975),(510,1085468127255666827),(511,7637740263871517638790),(512,936862535571259531),(514,1094492919300546707),(520,68915892971990466314748043),(523,576508586361430038),(524,8966135550450710536373),(527,544757697290793402271590924428),(528,827042477460455760500823244872),(530,8486484108109022879815),(532,128657222615129),(533,9298280541963685470377),(538,36574175471422335386771481),(539,119310837670039),(540,69521130771167260737863874),(541,13960339651),(546,9150688575523980214422),(549,117660227149882),(551,13356040329),(552,1135044011537080521),(554,1089984369185382415),(556,86446239720610822038478870),(557,15637487750),(560,8043483048051938156558),(563,2028466291749516073564784185065478),(564,8929093428670369226921),(565,12765628834200420605963),(566,32340979549720044529565710),(567,12175328513094859710474),(574,981897982156300426),(575,1117010367815032890),(576,1053962173263995018),(578,70374851715098),(579,1504253408134668358),(580,127008760782983),(584,579421832554398342737652990090),(585,1855553422804754480),(588,16913465473),(591,132505983885488),(594,8892326058356624605360),(595,7121258451406152687760),(601,12322906976431257542726),(602,1504246261309063182),(603,1504246261309030414),(604,1504245711217672206),(605,981886983817895994),(625,981890282352779328),(629,8412584596254762442891),(632,8892357580805304238225),(633,932332544376094859),(635,131955422773392),(636,117112015798416),(639,2028466291749516060052333485178886),(640,932333094467510411),(641,30226318708694410943070226),(642,76473745654660274069078188),(648,1085495066498539680),(650,42041886293353041494925658299154677960),(651,981902380739747986),(652,69822624248208381566926986),(653,1089990970819895442),(658,113652751997893262065467444),(659,1085481323139809415),(661,1085468127255675049),(666,100949475365900790123339790),(669,571997215260455925765106925736),(670,56826155070416369027793036),(671,74054823978158554413744268),(677,1540279456911474758),(678,12617969311018801217558),(679,1540279456911474710),(680,1540279456911376406),(681,1540278906820018198),(682,8412692695292820635790),(696,4169446095851568455709),(702,2434136767347830231678982132613144),(706,16980508784),(707,7626502960196928499227356578775106),(708,515041091276025258969431892104),(713,133057013751825),(714,1558296054712647754),(715,58639654547858948816560266),(716,1558296054712582170),(717,1558295504352788506),(718,14497276099),(719,16241336412),(721,8412683685342639022215),(723,74962256293718162583183510),(728,7932676463031052886047),(729,103372086837123639759527958),(730,623996742093032377856596467912),(731,9298244509316563935374),(732,1085473625417687185),(733,9335079443521531822237),(734,33853944681719847509622818),(736,1040432681274704047),(737,981871590654828571),(738,508963938672173104),(739,133049027665977),(740,4722776354418281652238),(741,12322888959833657434129),(742,4169378535257940418582),(743,35738154893343),(744,6774904233079173723743311811403790),(745,32342160285471891861487630),(746,40379195047750879291899890658758221855),(747,12322888959833724805134),(748,3247018808627060531226),(749,576504186167091222),(752,133606837706953),(753,193520221225040),(754,193522637176920),(755,193522637176912),(756,193522637144144),(757,1121528813870399654),(759,23757373539),(760,23757406307),(761,869295345544462493),(762,15705358563),(763,16242229475),(764,16242262243),(768,1693423836756484184),(780,932341339932188702),(782,70730204160229230425260170),(783,1080969473349263407),(788,968391031765778567),(790,94904624852840169098043423),(791,2454431560583041301546289728946210),(793,14462751814677760114728),(794,411078048925822023393198867443441444667426),(795,13282196226605859799080),(797,16175112400),(803,1080992019110232232),(804,1117020816129196200),(805,1058460275534192779),(807,69823436044572409723961478),(819,5821316506247402456388216608251918),(820,117659959279639),(821,1089990967060324379),(823,623997044324478254521815269548),(828,9187564043225643098295),(829,8671005660219421614219),(830,1135039063399415980),(831,6752224489640446550161),(832,66196326490279354777616518),(833,6288141257870824840332470433357874),(838,968361891486376071),(842,9187577559523492823249),(844,1630427866859126826),(848,8892375592454766067885),(856,134704335896755),(858,576496490189807633),(860,1094493471136538771),(863,936862535235256395),(867,623996740321928747607938826396),(871,616568195125877223662843969680),(872,9298262511619103187123),(873,1040445877024710791),(875,1982699),(876,2064571),(899,9335174030110970544336),(903,69519986919886462005698694),(905,16644980828),(906,3473536),(909,66524816007216),(913,14351864145614343323654),(914,8486466158039661658246),(915,14499438098204019736582),(916,1080980472493310064),(917,14315123789751604543522),(918,5111783787408652625982233968566452),(919,15089733908562725388294),(920,15089887040847405711394),(921,3449143),(922,38689795660247138023440432),(923,8590688336),(924,3547451),(925,8523422700980246069390),(926,708167596529302829295919685654),(927,3318025),(928,9924645567924050935814),(929,932332544376094855),(931,119859318063197),(932,3514641),(933,13577348635934461386769),(934,118477903405421912725274630),(935,1982651),(936,3449113),(937,3514649),(938,3547417),(939,3416349),(940,3514653),(941,3383583),(945,3514655),(946,133054732566609),(947,1982683),(948,982954616736415767350529507353),(949,1035937327380496551),(950,14499591248083033849922),(951,136352328237113),(952,788217906391629963),(953,411078048925814595148352666896638757109794),(954,104581381609640746623402010),(955,511805949951475375629373439289954530631714),(956,3350823),(957,38688024574639534816501774),(960,4722830383870988599310),(962,76473745654668520943255630),(965,30225137972940911122120722),(966,1801469541252227090),(968,16624574910307145563291670),(969,114363102224523),(970,1572993),(973,3547447),(974,3350841),(975,12618036865013211848726),(979,1693419988129865753),(981,1121502422705234089),(982,107214665932886),(984,539804123670973337397513936918),(985,7084261359569871495198),(987,3547457),(988,3187043),(989,2028448957264014187361744988487686),(990,3187015),(991,72846414644858892733243558),(992,3318091),(993,14942313105852063088706),(994,15052993570294320398402),(995,1035908187906162790),(996,133050705985670),(997,138548129701969),(998,3383631),(1000,3481935),(1001,3514703),(1003,187),(1004,599232499111769452597506064552),(1005,1425454),(1006,2810177),(1007,4219253764885110406635521900691482),(1008,3449175),(1009,3514711),(1011,75264524556531677361733805),(1012,3383643),(1013,1292583126337929242),(1014,3514715),(1015,1558295504352665629),(1016,1080944184179867760),(1018,72846193301955953345216706),(1019,1134986276236419087),(1020,4722762843622621134918),(1021,702641815480746012),(1023,87421711687819),(1025,27381252195),(1026,1121523862846480534),(1027,3449191),(1028,824246703410520199),(1029,596756620066319953411897024646),(1032,127558851551271),(1033,2914801762269296582678),(1034,3416427),(1036,3481963),(1040,8929206035155875692742),(1041,3506304),(1043,1441214007528063023),(1044,103915594293390),(1046,14563672156),(1048,8590688344),(1049,7084265882417194205326),(1050,1121528811319795872),(1051,136355079839911),(1053,12323560061603439788079),(1054,1121528812863414441),(1056,1288077325875011610),(1057,106114483200145),(1058,64685206127272410331078795),(1059,70373106745392),(1060,1040445877024571527),(1061,3408000),(1062,3440768),(1063,4722762847470307696671),(1064,100949254004974105169363023),(1065,1562793056464879630),(1067,9187577558973267247304),(1069,1121515067424448672),(1070,193522167308361),(1074,1135035761440448555),(1075,70373106712624),(1079,8486150848330982481935),(1080,75264524651099022461124785),(1085,136349911556124),(1088,80273610948632),(1095,73449032767664997121982584),(1098,8929061902373466005673),(1100,13577348635934797389872),(1106,8486326530506415587471),(1110,1026919683100868776),(1112,4722875446808048959536),(1113,10552519480646496935958),(1114,810742502202245148),(1115,38689020838449247670460447),(1116,1080983771161509969),(1122,11806492703664504242205),(1123,747772005199160331514836926478),(1127,127008962429102),(1133,810742502202261534),(1140,1049465171377447046),(1142,819735405792378934),(1144,837749804301860922),(1145,104580127104908851625443387),(1146,864771402066083904),(1148,2066283055127776673814),(1150,9187568552321285021865),(1151,76473745663680668939780263),(1152,869295894897729693),(1153,968361341193633816),(1154,981864992377716826),(1155,76473745654671819478270132),(1156,972895730502393991),(1157,1551071833293519784221420618530754528019572810232496283782),(1159,136353267327054),(1161,1135026965347295259),(1163,1116991675178483841),(1165,70730683825120790760251596),(1167,138550546104488),(1168,1504246261309063238),(1170,344407132433954097980283535976870383337606),(1171,1035947225669755014),(1172,11806425149669825175577),(1173,9150639005139001679915),(1175,9150639005139001606187),(1176,720663362090942603),(1179,4722830383871055749134),(1181,2064619),(1197,837768498281513018),(1204,869298093920854161),(1209,13356465085309967097903),(1218,8523269566496677159081),(1219,14497112150),(1220,65889888668765151050661916),(1223,8634058125577939419334),(1224,8855301932278463569979),(1225,9298244509318241714380),(1235,9150670557827942449320),(1238,927840490828922958),(1246,14315123807345938333762),(1251,8929264569304701395113),(1253,1121502421430042769),(1254,981883686357368922),(1256,708172432675303145588157923375),(1261,616566985831226315848868618414),(1262,125908511481958),(1264,1026919682631098536),(1270,8855473083357954695207),(1276,76473745663680668939722921),(1288,1639370194860736556),(1289,12322934004626561294410),(1290,32342160285473544417697806),(1291,604188189753717388217981264050),(1292,1026942225639678146),(1293,113813011112078),(1294,193521630511121),(1295,136354877718617),(1296,15200662114419358572592),(1297,70370824732686),(1298,1012661248707141040212998701062),(1299,1288079525166702614),(1300,1771099121151404851214),(1301,38688024556625685324677134),(1302,3449209),(1303,3394561233270834855965),(1304,3383599),(1305,2028404386284037923462673126735878),(1306,414379548592275504),(1307,576491542320398358),(1308,157788509274192),(1309,138552827387993),(1310,576527280542253112),(1311,8296332496021207130562548075782162),(1312,9187564032778806075537),(1313,8590655568),(1314,576493191252230170),(1315,1080950781651853342),(1316,3481959),(1317,70370824765462),(1318,827009236169709322316370542671),(1319,972895730972352647),(1320,8412692696942356586638),(1321,68916778559838786648817806),(1322,4722780864068108902429),(1323,8412670175645416308881),(1324,68916594069877852527411339),(1325,3547423),(1326,11142297321521979711530),(1327,269902968788123804504984715298),(1328,12765561280206010277917),(1329,1080983767806247005),(1330,4464621029224211488785),(1331,1734183115005848895502),(1332,35737819283481),(1333,4868288379698638760906067244474390),(1334,101167351095319),(1335,264946674421302480245042307086),(1336,623997044361407791257462669479),(1337,1288079525166702606),(1338,569511057688933808552142848134),(1339,11142315338119512449038),(1340,16644751449),(1341,10552519480646496935950),(1342,576493741612089370),(1343,27808651491857247890653210),(1344,968374535870169230),(1345,10551803352778528759833),(1346,9187573055923462799573),(1347,1504264403250921486),(1348,8120893520),(1349,132506722082992),(1350,118211527385238),(1351,4908912639373555927299068930474130),(1352,623997044361407791257462661287),(1353,1288059732078305294),(1354,837771247731761298),(1355,1139543212648366288),(1356,1121528814205984944),(1357,932341340871843994),(1358,4746623636261940145002764738748430),(1359,869298642535817246),(1360,851267201528234014),(1361,3514721),(1362,2892097),(1363,70374851739677),(1364,1085473625350676640),(1365,576487143736950822),(1366,1504245711217238030),(1367,4722780864068981317663),(1368,576493741612023834),(1369,3416379),(1370,1292566082363932698),(1371,138548264124550),(1372,6862904954082770862138),(1373,576504185093275665),(1374,1040449725382910154),(1375,1040455773166624934),(1376,626472924550663518751311913154),(1377,1089968428347293712),(1378,3481903),(1379,35738087718941),(1380,8486484158686758821927),(1381,576510785921212441),(1382,8412584591307564245127),(1383,564559297937638673671957897362),(1384,579413066993516285054074077322),(1385,544997681681326127),(1386,2066283061724846432270),(1387,3383639),(1388,2547999),(1389,3547439),(1390,69823804979453883109982342),(1391,62126769537071),(1392,1139516820342284448),(1393,1040432131183337622),(1394,1117010367546597430),(1395,2892119),(1396,12987642871350889152640),(1397,576527279736946744),(1398,70376328200271),(1399,932341891634380959),(1400,1139547611231617208),(1401,4722911480552870125624),(1402,8412526042313250930856),(1403,576510784042164246),(1404,986391133402873998),(1405,1288072927291629590),(1406,73146875099735434166681735),(1407,788217356300238987),(1408,842269348257251467),(1409,824254950485975175),(1410,932341340804694166),(1411,1085473625686343855),(1412,2580791),(1413,599232499111764944048062873734),(1414,16241926273),(1415,3416411),(1416,1135044010932306022),(1417,1135013220848631854),(1418,1139547611231748312),(1419,24181431311139646203895822),(1420,136350046101534),(1421,136351656714294),(1422,1139543209829310624),(1423,1044962120432017583),(1424,62871780463815627174445190),(1425,1035945575462789254),(1426,1040432130981970062),(1427,1089972276840022070),(1428,1134992872366907451),(1429,1089973374874558525),(1430,12886433856),(1431,15503745190),(1432,13208413754460270542886),(1433,7933036814230610911367),(1434,136354877939814),(1435,1121528812863496361),(1436,1121529364297031849),(1437,1932092624492609558),(1438,7674777880953391005831),(1439,96768164479022),(1440,972895731307700371),(1441,41377130308686209539849217613772472488),(1442,134702658117778),(1443,869295345141883022),(1444,75264044855604722401665196),(1445,16644964481),(1446,16711983288),(1447,1085463728873529489),(1448,132505715417264),(1449,8597218666330316988586),(1450,8855414550312466382990),(1451,3481969),(1452,10552375365460568563734),(1453,131955691233424),(1454,75263602214816145382760598),(1455,11806492703664302841873),(1456,132506721845357),(1457,76171219020309195453202601),(1458,1288072926217814033),(1459,15052993573043099418649),(1460,113812742193233),(1461,1135037413930401964),(1462,16926990841658739207225358),(1463,1400645325454360590),(1464,16980525114),(1465,2028404384168011861222355525255174),(1466,6862832853051513225232),(1467,87421510336535),(1468,16980525146),(1469,11142315338119445266446),(1470,792351447766887050477721624636),(1471,936862532081139847),(1472,1121515066753458342),(1473,8633913992245169733770),(1474,76473597841984464924868748),(1475,864790096045736000),(1476,972895730905047175),(1477,76171218835662161023672476),(1478,1135037413930442924),(1479,15369437304),(1480,9298244509318241452204),(1481,72844938756707060769087634),(1482,16980525162),(1483,109411771653779054783848495),(1484,1058466322848465038),(1485,8892127876880121692304),(1486,1982570),(1487,8486326530506415587462),(1488,131955757547609),(1489,576949579437753854169768378502),(1490,616566985757439349450776002744),(1491,8523413693231168536710),(1492,1058442130840871051),(1493,1585337443686146125),(1494,1094503917571063974),(1495,1089998116705624230),(1496,1012654900665982928595003195398),(1497,995415378779332754),(1498,1080959577744744497),(1499,1080943079768596527),(1500,6862977020473640075402),(1501,8929061901823307538601),(1502,106115020226720),(1503,1040449725315760270),(1504,114363102093451),(1505,1134986274088935439),(1506,1288055334031802385),(1507,8412710711340798976150),(1508,235853834813520),(1509,1085485721589465289),(1510,8855301946026721869968),(1511,74962293209726508034818248),(1512,1572928),(1513,968389382498336903),(1514,932356186828955783),(1515,1026942225236975816),(1516,5111783787408652626005325860470984),(1517,8080610766820489085070),(1518,136903694680169),(1519,1771099123350428106769),(1520,9187564043223428407462),(1521,1058442130840731787),(1522,1914089222441615402),(1523,1062978720112394410),(1524,117658348609675),(1525,106115221528736),(1526,9335169526511208620205),(1527,11142090152090762821673),(1528,1094495120471548054),(1529,136905573990569),(1530,9335142504913914200232),(1531,1288077324264357913),(1532,828762948898119827),(1533,1139543210836074669),(1534,1121528812326690992),(1535,136128068501605072126751667837006543773702),(1536,127007620407462),(1537,26296350451642499535708185),(1539,73752592532275843088703636),(1540,1085495067438088337),(1541,1121528813870252208),(1542,4722762847470978908182),(1543,931027632500442595834974445593),(1544,3948013102772724670478),(1545,4722762843619399516182),(1546,1121528813870252205),(1547,8929309598153545416849),(1548,1040449725517127830),(1549,1072111387911986405949902807054),(1550,616566985831122729758635704488),(1551,1089985472590561358),(1552,936862535235395729),(1553,3209985700644520189978),(1554,1085494518957400233),(1555,1540340479873966102),(1556,2351232),(1558,1044953873759264896),(1559,8892118868581959327883),(1560,873795096478441611),(1561,8929016861427242254474),(1562,4722848400468722704410),(1563,114363102478471),(1564,106114684551225),(1565,69521204589670402503540930),(1566,8486331036855090659496),(1567,62569069307998209462886534),(1568,1878051077896093722),(1569,119861331779735),(1570,35364769950886800243834932),(1571,8634058125027579117706),(1572,824256049930616982),(1573,1040455772025577647),(1574,8855378519866314465441),(1576,70126220951341723301773506),(1577,1040455772629557383),(1578,1121530463808970968),(1579,936862535235461255),(1580,7932964730244871307328),(1581,1080992019110232231),(1582,12765561280205473407007),(1583,9150553451042149302470),(1584,7302553858654636807934968194465862),(1585,103366404595866018702090291),(1586,1040450275608510671),(1587,1121528814205984976),(1588,2951834876848101343246),(1589,8412683685340961161351),(1590,1360182748199043086),(1591,1121530462130938039),(1592,8560329705974331457736),(1593,981886983818403975),(1594,76473561164692741804105885),(1595,1094475876803010707),(1596,68915929865478614002499726),(1597,7933036814229268684846),(1599,62569475095823889286135947),(1600,106115489857593),(1601,9187573055923462774873),(1602,69521130771167260804972683),(1603,626472924402985975673557475504),(1604,1540278906819895321),(1605,131955220938833),(1606,2271889873848535090615370251567138),(1607,70730646913613845308473515),(1608,87971601694743),(1609,9335106457972940046507),(1610,5132066196709925222530981815615664),(1611,136905372786883),(1612,1085494518957662409),(1613,1085473625686147217),(1614,9187573052624927908041),(1615,132506990485680),(1616,16980140122),(1617,122407428963142850071593026),(1618,16980140138),(1619,1040450275608019079),(1621,7637780809464249835658),(1622,3357676757270472679438),(1623,626472924513770026206316077244),(1624,9298244509318174679241),(1625,806231754541260942),(1627,1441253594174595132),(1629,1121502422705299632),(1632,8929061901822569136274),(1636,9187505488733838868674),(1639,38688873246482256598614041),(1640,7158124910807975280774),(1641,41875732786451682312077987517155360936),(1642,1139547610493149365),(1645,1121529912375042229),(1646,1121523865061089449),(1648,7969961822627082592394),(1651,869297544769167533),(1652,13097638680886774136866),(1653,932332544577454225),(1654,76473745663680668939780273),(1655,1044962122311327951),(1656,932333094467485841),(1657,9335174029561080512725),(1659,932325396946477102),(1660,9187564044322335940742),(1661,9187568539678377894089),(1664,123616834470152191827386402),(1665,1288077325875011598),(1666,114363101986891),(1668,1121502422705299616),(1670,8855486620551492485288),(1673,1094493471136735379),(1675,9187564043225576104141),(1677,119311374639304),(1678,1058460275534569670),(1679,8892357580805304344770),(1680,5111783787106199801156788100366530),(1682,1094503366003351690),(1686,932353985255563403),(1688,851282596369686674),(1690,9298244509318241714379),(1696,138553096110173),(1697,1044962120432017543),(1698,1044962121035997319),(1699,1089990971155439762),(1703,100067437764751),(1709,1139547609419415733),(1711,1121528813870399686),(1715,1135041812513890484),(1717,1121523863249158325),(1718,932333094467453073),(1719,111611974123661),(1721,116009685147786),(1723,123615100291544634567647238),(1724,117269494144196338226946082),(1726,1639371844329545772),(1727,11806492703664504217625),(1728,122105197422654854925770786),(1731,1085463729074946190),(1732,7933045820878834753671),(1734,8486322025257252274310),(1735,8633913992795529773222),(1736,1490998),(1738,1085463728604979342),(1739,1085496716772638891),(1740,936862535235526815),(1741,70730204160228680669446282),(1742,28723126303),(1743,932341891634348177),(1744,1049465169229701254),(1745,869295894964723857),(1750,34154552728566677006131222),(1751,968388282986668167),(1753,8855432564711244300430),(1754,136354072313945),(1755,941365585442832528),(1757,623994928445985477490598428826),(1760,873796744135131270),(1761,70730204160225930347012234),(1762,8633913992245169840270),(1764,7933036814229268979851),(1765,837755298839748666),(1766,1139543212648366256),(1767,8486470663288824971398),(1769,1040432681274695830),(1771,113812541137055),(1772,1135009371148263485),(1773,69520060742900351029821599),(1775,1523770),(1776,968361891486474387),(1777,73450730012249808406995078),(1779,968370137823658119),(1780,7932924197847889428614),(1781,968374537145409671),(1783,544751652661609759083127242892),(1786,510083890325488161882828259462),(1787,4178656753193337445729113929236614),(1788,16241336409),(1790,752189109372567687),(1792,1044962120163614886),(1793,96768768532615),(1794,9187577558973266985127),(1796,932325396946477086),(1797,193521630543951),(1799,1139516821147680944),(1800,6174736449),(1801,1139547609419653289),(1802,16979836958),(1803,9335174027362191507637),(1807,13355929156955920621615),(1808,8043694749126906568850),(1809,1121502422369714342),(1811,118761685573767),(1814,1121523865061171383),(1815,16643727447),(1818,6752314571529672384654),(1819,70428415436174596618125454),(1823,6752183951195412414550),(1824,70428415467721786926940354),(1825,16241074263),(1826,16242098265),(1827,1139516820946280621),(1828,96768768655499),(1829,8929061902373466046630),(1831,15771877406),(1832,8929075413172348158118),(1833,128104850071694),(1836,869297544769200304),(1837,9298280541963685331113),(1840,16711983318),(1841,175926223011896),(1842,1080994218401956011),(1843,1582191371073917348503010435743750),(1844,9187564045974489211056),(1845,1121523863517569184),(1846,87421509361679),(1847,9150454358654328373421),(1848,128106460790951),(1850,1139516820946329776),(1851,1139516820879220912),(1852,626466575771387920914379538600),(1853,138552290705489),(1854,927827294809628700),(1856,8744810635517526139046),(1857,869298094457921712),(1860,13208337187767973437478),(1862,16175112368),(1863,15705333939),(1864,1135033563759697991),(1865,8523413690482456576143),(1868,614091105974070521880817033383),(1869,101167351849095),(1871,75264635363083714307678375),(1873,1094475325906346131),(1874,4746653365566915461945481910894726),(1875,38884584370724171464149310769110007942),(1878,1040450275608486038),(1879,75264635363083714307678358),(1881,16242204843),(1883,68915560944106289157628051),(1888,936862535235526801),(1889,1089999768255258822),(1890,9334890271995076182182),(1892,869295895300268189),(1893,1085481323139948679),(1894,58639691477383589835980938),(1895,58639654547857848767987850),(1896,936862533691826311),(1897,828762948898177171),(1899,1117025763930808425),(1901,8412584591307564245134),(1902,16309026880),(1905,911198831244116019300633542704),(1906,8855414554161495736464),(1907,13355924648408021327914),(1912,8892272009660383608988),(1913,62871780364736984255660168),(1914,74961997935707891241967775),(1915,68915893012529460567990440),(1916,9187564022332975931565),(1917,16644980816),(1918,133052987965608),(1920,124806650757288),(1922,8412557571359201657000),(1923,1026919682631073959),(1924,8412526040113757872262),(1925,1089984369185923153),(1927,842273747646005278),(1928,69823878775441777262977166),(1929,68915671629080378624761991),(1930,18777373889420711876228171802628988962),(1931,8006783231187345358982),(1932,1139547611231748280),(1933,136903225057464),(1934,6936818046012461760659),(1936,968375087236792467),(1937,1040432681274720431),(1938,69823878640316744065187990),(1942,9298280542513306992820),(1944,1121521114201645228),(1945,824246153117777944),(1947,981870484633411611),(1948,1982659),(1951,8633913996085943459883),(1954,70729023428980979902242951),(1955,711654509138894875),(1957,963872585442344983),(1959,11437373169657520111647),(1960,869298093987987513),(1961,869298093987979409),(1963,11806492730053185994799),(1964,11806492703664571342873),(1965,11437247068317056942099),(1967,16711983320),(1969,747786514375139103323181146126),(1970,869298093920878737),(1972,6936696433977169379421),(1975,1040445877024596103),(1976,109415461452963107158966287),(1977,788217906391629969),(1978,932341891634380939),(1980,932345739992227975),(1982,1058466322915647623),(1983,986402681496125579),(1984,1121530463808970936),(1985,623997044324487282614945054891),(1986,3383424),(1987,70373106745400),(1988,96768768655375),(1989,1121529912375124149),(1990,1121502422235340957),(1991,117570471175457090184601610),(1992,1085473625216540847),(1993,1753174),(1999,1085495067438227601),(2000,122406174417886809864421391),(2001,1139543212648169648),(2004,3539072),(2006,11585037196439035723823),(2007,8523269561548874842287),(2009,626472924366146514227314466984),(2012,103916131229862),(2013,10551947481162623344671),(2017,1089968428348186736),(2020,11806492703664235683857),(2021,1121528813870096557),(2022,9298262516566905512115),(2024,1121530462466654392),(2025,1121528812259319953),(2027,824254950418817166),(2030,1139543210835968173),(2032,132502963167313),(2033,7158165463545855164550),(2034,8855419025868774957083),(2041,1121528813870317752),(2042,8043744286519219970071),(2043,15571148995),(2045,981886983952621703),(2046,6863008500583537827867),(2047,1139547609419653304),(2048,32342123274879160088256529),(2051,623997043402050974995499638963),(2052,9150512902143969075257),(2055,1080962878159519856),(2057,9298244509318241558704),(2058,1396198901371297830),(2059,122407096840672632358789126),(2060,16617195862012035748447702737404116998),(2061,1121529913448792245),(2064,1053948423730757738),(2068,10552672637127211859982),(2069,8892353066758370107560),(2070,9335169500120178032760),(2072,16913399937),(2073,8855491099955487432747),(2075,1080963428250927248),(2081,136351924822074),(2085,136353266999374),(2087,1139547609419407541),(2088,869298093786652817),(2090,9335174032306503590034),(2092,16913465433),(2095,16913186905),(2096,72846488427326089379168412),(2097,1121502421430018193),(2101,8929075414271926919334),(2103,14698528846),(2104,6789212565475876470904),(2107,8043649714780571410522),(2127,1085495066498629805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1a602c64506ed 0x3d407581bf00da 0x3d6410855f0982 0x3d8c4ae89371265) (w 0x228c56388cc850f 0x394036825f08b2 0x3d4085812b01da 0x104c25484c911d2)) (q (w 0x301437686c90e12 0x190c13e863b0dea 0xa1c03a88230ec6 0x242c3ed8715158a) (w 0x1c1c16d82c9124a 0x14145fd86f10de6 0x1e5448386a30552 0x8144a340e58dee))) (q (q (w 0x21bc46e40f58c22 0x29a444b42db81ea 0x3d4384c9771282 0xa1c03a84c9082a) (w 0x213438a8807158a 0x18943ca87db0dee 0x1bcc16482a90e0e 0x241c28286f10d46)) (q (w 0x1bd41e582b8850f 0x1a8c52782c917f6 0x21bc37b830490df 0x1bc40728007050e) (w 0x39638389070a0a 0x5dc12fc46104bd 0xa1e3ca8075012e 0x16240bb82db04bd)))) (q (q (q (w 0x1d8c2798e15050e 0x21344118bc1100e 0x1054603850903d6 0x321c4c785410fb6) (w 0x1e5437a870d0f7e 0xc8419181f30c4a 0x190c33984130d2e 0x88437b866d0c76)) (q (w 0x1b2c376836b0c8a 0x5de38380e508b6 0x219c4a685b112e1 0x2e0a12fce150f2a) (w 0x3d2143cdc9015e 0x21343848415100e 0xb943ed809f0992 0xaa42d4825f050e))) (q (q (w 0x5dc35187110de6 0x1e541e58a4f0442 0xd340f986450c4a 0x1bb419086f506d6) (w 0x1bdc38380e50d96 0x2947bf40e58de2 0x10ec3c280e481eb 0x1f14235812281cb)) (q (w 0x15142b48b0f0ec6 0x208c51185ab0b5a 0x328439b8a431096 0x32944c384cb00ea) (w 0xfdc1f583f5099a 0x1e54468898d11ee 0x1ed455185e68247 0x97e1e9897c82ef))))) (q (q (q (q (w 0x13343ca86f102ee 0x3bf2143c39d01ca 0x3ffc68f42db8786 0x48c16d83c503ea) (w 0x394143834d15e2 0x97c595897c850f 0x1bdc3768177069a 0x7d468f86f10d92)) (q (w 0x5de09184cd0f2a 0x3bf41d18cb715e1 0x1ff43db86f712b6 0x5dc5c388b50bce) (w 0x32ba0bbc4cd0f2a 0x13a468f85bb0d92 0xa1c0bb8f5f04bf 0x347a0bbc0e50246))) (q (q (w 0x48c0bb81f11c26 0x2d644ab417781ca 0x1b2c19086ec850f 0xa1e459828685b7) (w 0x179c3fe8a5b0dee 0x2f1c33442e5899a 0x14bc1b582e50216 0x97c37a8caf0dda)) (q (w 0x1b2c70a8d1f05b6 0x48c3ca817703ee 0x1824560417781ca 0xe742e784e284bf) (w 0xf0c7c38b8685b7 0x2fcc1ce879505b6 0x1bd470a8321069a 0x48c12f8caf0dda)))) (q (q (q (w 0x48e07281770b52 0x3bf20bbc0070e49 0xc841bb42db83d2 0xc8e2d4873685cb) (w 0x1bb45f982e5195e 0x13343ca8f3904be 0x1462342e58de2 0xcfc63a88328787)) (q (w 0xcfe05782a515ea 0x33e401980050c39 0x1c0978cc0878b 0x1c945a08de88797) (w 0xcec0dd43eb8902 0x2c2c63a8133039e 0xf2c1f5800d001e 0xdac374883d078a))) (q (q (w 0x4a416d43eb8dda 0x1c3c63a81ce85b7 0xb6c4528351115a 0xcfc1f580a50156) (w 0x139427484ed1a3e 0x1bc437a86f30dee 0x1a6c34a883d1ebe 0xb94376836b0dd2)) (q (w 0xcfe2b68a4285b7 0x1e5416d89871116 0xd3435a42db899a 0x375c49180170fb2) (w 0x2c008801512d6 0x20f416d86cb04be 0x48c37b86f105ca 0x1e143ca80e509da)))))) (q (q (q (q (q (w 0x39437889b481cb 0x3144224861a85b7 0xd465ab871485cb 0x154a1f5d00912d9) (w 0x152425c44618fc6 0x12d20d8c7d30362 0x392405944b98ba2 0x1952271cb47041e)) (q (w 0x2552274c1d303ae 0x11944e0870114e6 0x135e03e84d7096a 0x1c52282c4ed0d45) (w 0x18f4352450997ca 0x262c2b887fa8a5f 0x26644c1899512a2 0xc846b54541802a))) (q (q (w 0x154e1b9901a8a93 0xa7a2b8c8190e29 0x179a015c2a30056 0x134c2f445b189c2) (w 0x17462d785988b9f 0x208a2f3c22f1919 0x359c7f946098fa6 0x353c264461b9f02)) (q (w 0x142623285088c3b 0x166a31ecd1f0fcd 0x11c3dd469588ca 0x298462e80e10a3a) (w 0x6b400e87ed090a 0x54452588230ec6 0x1c1e39b88310882 0x11400e824b16e5)))) (q (q (q (w 0x1d8c52581ad0712 0x1164258ab31046 0x1c262b385690f89 0x2142387c07d162d) (w 0x20e460747858c12 0x5642e847bb8f5e 0x20ce59d88228ba3 0xc545b9486f8836)) (q (w 0x51c116801b04da 0x6bc0a483d701b2 0x3665f587948037 0x1c3a0a4d03707c5) (w 0x27f44d98c8b08ca 0x1bf4502422d90e6 0x6e00d83d2862b 0x1952387c7951095))) (q (q (w 0xd5c4a645718ae2 0x79c173465592ca 0x58c4b042e783d2 0x19d44d3488b93a6) (w 0xadc14848a383da 0x21541ad8876914b 0x342417483e89167 0x83c77b42e986de)) (q (w 0x2f0402c8e36916b 0x96464748d1815e 0x2344540867b1746 0x2bc1b58cab000a) (w 0x191a468c1f303de 0x1bac0f788f788ae 0x1cec4e249078e5a 0x248e1aa889c9217))))) (q (q (q (q (w 0xcda492c11315ed 0x2a1c4dc493786aa 0x129650c84a492ab 0x17d450686fb142d) (w 0x244c76788e69317 0xe244c586ff04ba 0x9144d287fd0e72 0x39ea4c6c37d068a)) (q (w 0x365c0cb82630f26 0xe744c685e9099a 0x3a7c1be856504ee 0xc8419386ed0636) (w 0x27c413b820f13c2 0x116c1be80390f2a 0x9dc10789e10a92 0x1b644b3403993e2))) (q (q (w 0x300c4e440398072 0x3f8c767812d11ce 0x9744c54197934a 0x259c46088a1032e) (w 0x1bb401c8ef7076e 0xc8418d8327068a 0x27c41ce820f13c2 0xe61528277048a)) (q (w 0x38b419e823d1cb1 0x40c401e87da832f 0xab422dc6f7007b 0xbd40cb88ad19ce) (w 0x334a0cbc33d169a 0x1bdc380855907e2 0x22b467382ad0272 0xd0417a82fb05fa)))) (q (q (q (w 0x65c19e8b4d0052 0xab61c98e58832f 0xbf40cb833d0dee 0x3cb411e8e48832f) (w 0xd0419e82f505fa 0x2d5c64586928727 0x189447381af0ec2 0x186c15483151c02)) (q (w 0x4403a810b1f5e 0x2540518795014e 0x102422b90068db3 0xbd417e8f2d0c8e) (w 0x22b24c5c33d0ec3 0x262c14f82c9169a 0xbd417e83930db2 0x65c12c8341067a))) (q (q (w 0xb2445643938146 0xbd4295829f0db3 0xbec17e87c88a57 0xe5e1cb82a69317) (w 0x238a4c6c8fd1839 0x3f422edc7950bb6 0x15b442a49959f9a 0x176c62389b49383)) (q (w 0xc474d810b0e02 0x262c09782fd0e06 0xe5c3ed49f1867a 0xcf474d834113e2) (w 0xe341f143979316 0x24a1c6cacf053a 0xbf43ed89f1961a 0x3a6c1cb8b4d071a))))))) (q (q (q (q (q (q (w 0xcf41a0898b0016 0x1ca1cbc2fb05ea 0x9642954073893a 0x262e66481388a57) (w 0x42c3ca866b1495 0x1bdc30d898d1e1e 0x2d3429582fd05ea 0x1c0c1a08397067a)) (q (w 0x1d463f80628cd7 0x262c2068a411446 0x44002810b0dda 0x1b42031c795169a) (w 0x18c29fcfcd0a7e 0xe64728866b00d2 0x263445682570fb6 0x1bdc796861b0c8a))) (q (q (w 0xbd417d82fd1e1e 0xe5c19e8b4d0a56 0x14e40d140638682 0xed40348583132a) (w 0xe5c031817b0266 0x3cb432288ad0c86 0xbd419e8b4d05fa 0x1c0c6a0883084af)) (q (w 0x14ac4c683998f2a 0x186c5a683970682 0x159417e833d05ea 0x21bc4fb425784ae) (w 0x263472283988cd7 0x186c5a683410a56 0x4cc17a833d05fa 0x14fa1ccc39700c6)))) (q (q (q (w 0x1bb41cc83b500d2 0x3cb432288ad04ae 0xcf45a682f505fa 0x1bdc1cb806302f6) (w 0x1ffc3a3883080c7 0x15940528b550f2a 0x249c17e806313e2 0x95e0998397000a)) (q (w 0xe660528259054d 0xed637b90310125 0x290a295c8e90ddd 0x1e5429584c9099a) (w 0x294002833d076a 0x4cc496825700c6 0xbf41a083970732 0xed63ca882284af))) (q (q (w 0x2812295c6f720bd 0x4cc295461b8d26 0x2cec1da425784ae 0x390c4e446d19392) (w 0x105437b845b0da2 0x42c1cc82570c46 0xe5c09980630682 0x1d8212bc2fd0bf2)) (q (w 0xd0419e86f7174e 0xe5c0998063000a 0xe6419e82ac8733 0xab637b82fd0bf2) (w 0x26d43358aed1385 0x17e45d3852b0f2a 0xab409980050216 0xd041cb806304ae))))) (q (q (q (q (w 0x95e381870105fa 0xab61cb82591c69 0xe5c15686f70725 0xe66298851a855b) (w 0x1d82156c2ad0fb5 0xe4c592829d047a 0xcf417a82fd1e5a 0xe5c12c80630682)) (q (w 0x27f42e989d28727 0x20b4376445b91c2 0xcf42d48fcd2062 0x42228dc6f700c6) (w 0x14fc0d186ed0a72 0x26d2295c2f505f6 0x42c11e83e30bb6 0xcf479682ad04ae))) (q (q (w 0x14fe17e86f705ea 0x116a137c26f1fc9 0x26e4046826f0b9a 0x10dc3818d4111ce) (w 0x17e45d386230216 0x1a4295426f800a 0x22b43b0826f02e6 0xbd417e851b0a7e)) (q (w 0x95c03183970682 0x1bdc156833d169a 0xe6437641738e02 0xe3c0b9426f9a8e) (w 0x1844147861a82e7 0x288c412880713f6 0xab620a8f85109a 0x17e2174c6f705d1)))) (q (q (q (w 0xe6655f8bbf08f6 0x18c81880b70fb5 0x2d3412b8197071a 0xcf41a083970022) (w 0x2de37b82fb05ea 0x13120cbc5591645 0x65c02f838d8946 0x144c5840708ea)) (q (w 0x288c473405f8022 0x42c23dc07508b7 0x1bdc12b80b70f2a 0x262c2738588898b) (w 0xab2273c011000a 0x15744718589099a 0x18945a6810b09ce 0x4e413787951e5a))) (q (q (w 0x2f0c473426f800a 0x90c381826f08b6 0x42c17d8761047a 0xcf47968795072e) (w 0x95c05b87db05ea 0x1bdc1c9817305fa 0x4e2031c4c500c6 0xbec26280630732)) (q (w 0x5cc1cb80050682 0x3cb2031c25705fa 0x2a4205bc3710c8a 0xdc405b83491e4a) (w 0x18c17a82fd115a 0x322c51c81ae816f 0x5ce5f180a700ea 0x392a121cc2914e5)))))) (q (q (q (q (q (w 0x26e212bc23313f2 0x6b2137c90f00de 0x3e02156c1630cce 0x7cc52086c306ee) (w 0x1b147c042f583da 0x285c66d42fb86d6 0xbf61b582f90d8a 0x2e9c00284891771)) (q (w 0xb441f44377842e 0xe6664b8998872f 0x3fcc29b8b510b05 0x4642a8445b9f02) (w 0x3b40de44c58ada 0x2c92273c0af1536 0x4cc767867b04ba 0x294a12ec0af1bae))) (q (q (w 0x146e37589270a6e 0x30b2295c0050675 0x2bc6eb88d10a36 0xdbc6558005169a) (w 0x2c9419d451b809a 0x32c5e0433b80b2 0x3c5c5aa453f9862 0x2f6467d8ba28b13)) (q (w 0xa6c1688589185a 0x1736026802f042e 0xd14673820f1e09 0x1ab454845db8692) (w 0x83c18f90711c8e 0xd241a28eaf1ba6 0x186e026836f0daa 0x1341b78e471371)))) (q (q (q (w 0x26b436589b88ccf 0x1341b7820f1d3e 0x29ac469466b8cce 0x1bfc59289a9036e) (w 0x191c31185f91d66 0x159421b86eb08ae 0x3ee45c0831f1a12 0xb441658acf111e)) (q (w 0x42c1b78b4d0daa 0x13471180ef1306 0x41ac37889b88cf7 0x199c335867b07c6) (w 0x186c026836f12a6 0x2bd41078d8e8ccf 0x20a4577847a8cd7 0x17d417e866b04ee))) (q (q (w 0x2d3437c86f10df6 0xdbc1f185c10216 0xc9c396447b809a 0x11ec8358e9f0e16) (w 0x1341b785c107c6 0x146e099851a88f7 0xfdc616892714a5 0xdbc5a687251746)) (q (w 0x1a04686467b809a 0x3c842c48c2d0b9a 0x1cb4366851b0cf6 0x85c74f82990536) (w 0xdbc5a6802f0682 0x146e16582d1009a 0x10b40ed8ee50f25 0x16261538b550062))))) (q (q (q (q (w 0x2cbc2c48029187d 0xc7c375890708ae 0x388c72580ef1702 0xb44026836f0a36) (w 0xc405781388a37 0x2cbc3118abf0b12 0x2e0466a84570c8e 0xdbc7118e4b01de)) (q (w 0x162637985f9009a 0x3a7c14d86cb1db5 0xdbc5a6851b0b12 0x146e16582d1009a) (w 0x3a7c14d86c51db5 0xb1428d888f1c46 0x186c333847b0596 0x1341b78b4d0daa))) (q (q (w 0xfd41fb84ca88f7 0x132c24b84c887ef 0x21e45ef88e6892f 0x7146b6451b90ca) (w 0x186e04987da8b13 0x25c02f447b88f6 0xef416b8cba80bf 0xdb43788894877b)) (q (w 0x11ec2c290308c8f 0x120223dc47b0e3a 0x115c62d4585880e 0xbe47c585531c46) (w 0x388c17c8a0c88af 0x27641268a7e8ccf 0x1c9422e896710ca 0x41840db812f0266)))) (q (q (q (w 0xe741dd82831a82 0x36437c86fb07c6 0x199c8388e4b05b2 0xd240778b451f02) (w 0x11ec36a836f1c46 0xda47dc83e48ccf 0x199e33384988cf7 0x19ec1f482d920e1)) (q (w 0x199e33380928cf7 0x20147c0869b151d 0xd0417b82f9063e 0x1564590468186de) (w 0x16dc2c145598272 0x15640db81330c96 0xdbc5a68d1f1fc6 0x131c32c8d348ab3))) (q (q (w 0x156400681290162 0x3e043668d1f18ce 0x21c401783990cf2 0xb8c34083450572) (w 0x15661b78b4d0d0a 0xc6c1938f811879 0x15661b785591976 0x30f40178fcb1e11)) (q (w 0x13941e2464b868a 0x1a8c74d86f90df6 0x3f2c1418cf91686 0x32ec3259071213e) (w 0xf161b78b4d0daa 0x2d341e282d91e0d 0xe541f443c586de 0xdbc1e285591a12)))))))) (q (q (q (q (q (q (q (w 0xf1624c804c872b 0x11ec3ed8667072a 0x87c3b58c56872b 0x2c3c2cc89d88ab3) (w 0x192e79b8a7b0eba 0xf1459c86f91cb5 0xe5623d839505be 0x2aa458e8105122d)) (q (w 0x1bc4586465980de 0x11ec1ca806f009a 0xe541378092872b 0x26d21cac47b0fb6) (w 0x13342e446678df2 0x20a445786a300ea 0xbf457a89010506 0x1bc74689a90e0a))) (q (q (w 0x170433385f51976 0xb4c137804d06de 0x29f22e4c47b072a 0x1722340ca4b14da) (w 0x9dc61745c9a0de 0xbf463b8af51d9a 0x172446989b50df6 0x260c74686670bea)) (q (w 0xb4c1b785c11976 0x11ec137804d072a 0x7b4322866e8b93 0x1341b7806f0b92) (w 0x11ec1ca82d304de 0x3a4c15245c99306 0x1bcc7ee82170bf2 0x2bd424c86f11146)))) (q (q (q (w 0xda41b7836d009a 0x39e21b6c2d31d1a 0x3b040e446679c8e 0x234463781971de2) (w 0xedc10a83450c86 0x3ee47c88549064e 0xdb42e083e9160e 0x41820cbc3c505a6)) (q (w 0x240413b828315de 0x3a34333819715ea 0xb4c1b683e9160e 0x19ac37c8e50832f) (w 0x65c0f781ed041e 0xb4c1b68b071d1a 0x65e23d83950b92 0xedc2f981c70291))) (q (q (w 0x1bdc0cb414986d2 0x26d201ec03d06d3 0x3c741cd81b30b9a 0x115c36682990e06) (w 0x85c78483ab1d06 0xd0c1078e9f042a 0xf467385db016e 0x40c41b78b4d05d2)) (q (w 0xf60cb8369078a 0xd220d9c61718b5 0xdbc711806380c6 0xdb637e819686d3) (w 0x3e046af8cb107dd 0x2c1c15c85f90cf2 0x3c241d58e830e02 0x3c4c1a2836d11fa))))) (q (q (q (q (w 0x1bc1b48ef9016e 0xf40cb836f169a 0x65c37b83c4807b 0x15ac2f2403d807a) (w 0x18e0318342832f 0x24221b6c6450d49 0x3921cac4131992 0x152072c4ab1992)) (q (w 0x8442ac40558c0e 0x11ee586879487df 0x1e522e4c06f05b5 0x5a433f426f84de) (w 0x176e38f8f568b9b 0x30ba2f9c0111861 0x704033460784a6 0x16c638e85b080cf))) (q (q (w 0x173a30bc6590f29 0x167467045cf8e3a 0x24638c80908cb3 0x1292249c71d0925) (w 0x18ec5e744a59d1a 0x19fe2ce8c3a8ccf 0x10e6642843b0871 0x1cf22cec59d1c81)) (q (w 0x1c7445846cd834e 0x1c0e33c89da8da3 0xb92382c721116d 0x7e463c42e59fee) (w 0x1c2e1fc8ba483f3 0xbd22f3c5fd0bcd 0x14c19d42f5992e 0x14fe008853e8677)))) (q (q (q (w 0x1cd239ec0af1d4d 0x19cc64a47358e3e 0x1c7e38f8b7c8e8f 0x3062390c72115e5) (w 0x1b8428a4347868e 0x1d8647e8b428a2b 0x198202fc00d00bd 0x15c5f3869f0c2a)) (q (w 0x95414f86711b0e 0x1e541ea46158592 0x1b5404843d5879e 0x4060f981008123) (w 0x3eca19dc0050675 0x1c74576476b86d6 0xd1e2168346905b 0x1752271c2cb09c5))) (q (q (w 0x1b0428a45d58f2a 0x1b061b787608a2b 0x2e323b0c6390cdd 0xbd654c8c0b05ea) (w 0x2322437c49b0901 0xaa47c447b38f66 0x22b652b8dae9147 0x2ca357c6af0ab9)) (q (w 0x111410c80c50b2e 0xddc38882a51c92 0x3f745f68675042e 0xa9406284f48167) (w 0x3a6424f8c9f0d46 0x185c01e84ab05a6 0x1345a581990c0a 0x22fa10cc3c50e1a)))))) (q (q (q (q (q (w 0x3eec2e888e50386 0x1f543e78a5b161e 0x23947a385d286ef 0x21dc2ef81c5038e) (w 0x119438c8aad096a 0x8a40e288e4888b 0x12ac1bb8445011a 0x2bd2114c4650e32)) (q (w 0x8648168e770166 0x8a43ed846905a6 0x275c81089651342 0x185c2fc86050e32) (w 0x1c745a586f30332 0xf1437886f70dea 0x13601e84ab009a 0x2ce1548a771625))) (q (q (w 0x12e425b84251375 0xb1441483e68433 0xdde42985988453 0x23521e2c04b0a79) (w 0x26ec43489c309ae 0x16540a58f68884b 0x7ec03144458b36 0x135e37b87d88973)) (q (w 0x7bc026836f04ad 0x16561b78ec484af 0xdbc3208f19138d 0x3c1c1a14597809a) (w 0xdbc36a8b8f20e2 0x165c12b45d3809a 0xfa408285d304af 0x6ce22681b2820b)))) (q (q (q (w 0x174a2cbc7f711cd 0xb4473b86178c8e 0x1341b781048c83 0x1bc45d78b24820b) (w 0x1dac74f8eaf086e 0x191c80786cb1ab6 0x12ac03f87db1c8e 0x1d4026836f007a)) (q (w 0x19043ed46478dee 0x7141de88e1011a 0xf437b864710e6 0x391c30b43bd809a) (w 0x322a30bc04d06de 0x11944708377038a 0x274c5318c1102b2 0x12ac37986f52042))) (q (q (w 0x62402686d5007a 0x1bdc38e8961077a 0xaa41628c6c8313 0x6260c4903086ef) (w 0xba406c81052061 0x1341b7818901b3 0x1341b780d8820b 0x1b2c74f817e81b3)) (q (w 0x1920bfc04d06de 0x12d424580410e82 0x4343a487d30182 0x1f6c3c188130222) (w 0x174c133890106ee 0xefc1f182a90466 0x40c426a807d02fe 0x71c44d88e110e6))))) (q (q (q (q (w 0x22ec4cb89110386 0xf40fd80d90e3a 0x106082804d06de 0x19602683690b29) (w 0x5242b2882d1175 0xdbc01e80651ab6 0x1340209031020a 0xbe421b83f080cb)) (q (w 0x12ac0f78d5b0ed6 0xdbc1a48e23007a 0x1bcc30b80c1809a 0x1041b4903100ca) (w 0x197c5c14041809a 0x174a032cb030c46 0x1341e48cbb0756 0x41637e8a7081b3))) (q (q (w 0x1dac2e98e470fb1 0x1341b78ced04ae 0x174c37980c08223 0x186a060ce47042e) (w 0x383c30b81498082 0x5fe026836f1cee 0x95c026836f0181 0x10430d817f0222)) (q (w 0xc403240c18dee 0xda45978dc11d36 0xdbc10b8f231ba6 0x241c5c04065809a) (w 0x1be47018edb168a 0x19406086d5171e 0xd2407783690292 0x1341b78e9b1c46)))) (q (q (q (w 0x2e0447b86ea8223 0xdbc3968469063e 0x388c0a480650182 0x32ea0bfc04d06d2) (w 0x3a6c0888acd15a2 0xda41b786d5171e 0x524032817f08ae 0xd240778ab7009a)) (q (w 0x304026836f1c46 0x1fcc3e682188223 0x28240968e0b09a6 0x35041a285411fc6) (w 0x29c448086ad0df6 0x32ec06c83270cd6 0x1b545c780750536 0x83c01e84ab0182))) (q (q (w 0xdbc0888e05042a 0x5fe026814900ca 0x174c16288291975 0x444107804d08ae) (w 0x5fe0bf814900ca 0x2fe443c8abb11cd 0xf8c08582d1156e 0x29c45488327068a)) (q (w 0xf4060804102fe 0x134032836f1c0a 0x5fe0a48111042a 0x42c4b187b111cd) (w 0x10437f8a91068a 0x1cb419383e305a2 0x5fc37c80c10e02 0xdbc03281111c0a))))))) (q (q (q (q (q (q (w 0xf42558149009a 0x88c19f8f328313 0xf8c1688c8b0312 0x1cb45488327068a) (w 0x38140bf87010df2 0x12ac0a480650222 0x104026836f007a 0x1ac470240658182)) (q (w 0x4cc1a283491b9e 0x1341b7803d0956 0x290a088c065000a 0x104645817fa0be) (w 0x44401e84ab0182 0x62630485348223 0x288c08580bb1009 0x1341b7872d03de))) (q (q (w 0x1bec05dc0c10082 0x95e01e807d0447 0x26fc02081151445 0x4540c489c8822b) (w 0x1f4060804104ae 0x175c2124189807a 0x208c3e88763022a 0x44402080bb0e2a)) (q (w 0x2ee01e84ab1916 0x373a08ac6090431 0x173c085856516ba 0x1f3452d87f316ca) (w 0x13401e84ab0faa 0x280c23289d88433 0x45410c8a8704af 0x140c480bb0df2)))) (q (q (q (w 0x1042558c8b00ca 0x45601e807d0182 0x274c44586f90459 0xf403e84ab0176) (w 0x2d438a40bb822a 0x2ec11189f51386 0x12ac645807d022a 0x30443c8041007a)) (q (w 0x1f608880c111ce 0x83c2e983b30391 0x1940a4825919ce 0xdbc03e806305d2) (w 0xf7406c40b5809a 0x9641c9820f0736 0xdbc03180c11602 0x1940bd804d05d2))) (q (q (w 0x2ec36781048177 0x1f40318e05016a 0x1f6060804d06de 0x52410782d101b1) (w 0x1f4026836f00c6 0x83c1938410816b 0x25436a8b8f1c0a 0xdbc1688cbb00ca)) (q (w 0xf3205dc07d009a 0x2ec7dc829d04a6 0x25465d83e9038e 0x304026836f05a2) (w 0x186c05a807d00ca 0x5cc470407d8082 0x12c25485a90b8a 0x19745d48be31316))))) (q (q (q (q (w 0x189431185f90cae 0x13dc5c086eb086e 0xb445678b45111e 0x17044c282a9058a) (w 0xda41a4810b0292 0x2e3c01e84ab1c46 0x104026836f0daa 0x1940068011000a)) (q (w 0x85c30d406580fa 0x106020807d00ca 0x32c45b582b90d4d 0x1bc1b784071e36) (w 0x2e42032c04d0082 0x2c1a03ec8130552 0x1b545c782d3116a 0x1341b780630082))) (q (q (w 0x1f6c03e88e6816b 0x19429b85830266 0x2d43818cf90dd6 0x7ec05b83450216) (w 0x18c77c8f130e02 0xdbc36a8b8f007a 0x18e020804d00de 0x1fc47381c510f1)) (q (w 0x4cc22d4065811a 0xdbc0208345187a 0x1be4360407d809a 0x11b41e690211f96) (w 0x2e2c03e82ed0636 0xa2434286d50386 0x18c4b38cbb073a 0x1bc1b783e900ca)))) (q (q (q (w 0x1f601e804d0082 0x1b0405acfcb0ec1 0x104037836f0df2 0x299a05bc04d1976) (w 0x280c432846d14da 0x19403e88e7016e 0x10403789a512ce 0xe7401e828900c6)) (q (w 0x1341b783e91976 0x10dc761407d83f6 0xae4438867905f6 0xdbc01e84ab068a) (w 0xb6416f85d3009a 0x223c23d40b78082 0xa241b786d5016e 0x13402082d905be))) (q (q (w 0x1be423d40b78126 0x1f404980b70177 0x24e05d809280fb 0x4cc3e985cb1391) (w 0x27ec28d88790f06 0x19415482e30166 0x392c33d83e317c2 0x1a1436a8b3920d6)) (q (w 0xd240858e23007a 0x1bc501896706de 0x223a059c04d0082 0xdbc36a82d905be) (w 0x12da05bc041009a 0x39ec22d89c91d22 0x2bec47381c50266 0x1e8c3d287d10ec6)))))) (q (q (q (q (q (w 0xfa41ce80651f5a 0x280c05980b71976 0x1bc25589670126 0xbb401e80630082) (w 0x1f41a4810b1c46 0x36da032c04d06de 0x1a8c330847d09de 0x190c33882550c2a)) (q (w 0xf42558f2d0ba6 0x17dc59c86ff00de 0x10416985c10df2 0x1341b780650fb6) (w 0x3dc17f8dba80fb 0x3140e4409383b2 0x240441482830d46 0x1f6c16983e9160e))) (q (q (w 0x104026836f00ca 0x2adc79089c88167 0xdbc74d804100de 0x24ec5b540b7809a) (w 0x2dc2a18583081a 0x72404a80c50d46 0x1524193864318de 0x2c1c03783cd1f22)) (q (w 0x1943ed82d307d2 0x104026836f00c6 0x138c2e940958166 0x3a6c04a85b9076e) (w 0x1f6c583803d0956 0x1341b7804100ca 0x85401c40958166 0x1bc04a82a50546)))) (q (q (q (w 0x1f6c16985c1160e 0x1341b7804100ca 0x365c5b586a28073 0x4cc2c1840d09f2) (w 0xc9c1a2864318de 0x20a44f08f910a92 0x2e3c01e84ab0546 0x2e2c0e28b070daa)) (q (w 0xb4c1f480390386 0x1bc03180650fb6 0x256020804d06de 0x13d4201849f0125) (w 0xa0c3518c9f1b6e 0xd247c885d300fa 0x6dc0da80a3068a 0x70c5c580951d36))) (q (q (w 0x2c1c1f48039038a 0x18c03287db05a6 0x1bc1b7803d0956 0x2d201cc04d0082) (w 0x417c2f4403d992e 0x44c49e40418a86 0x1e9c4a5404d9122 0x1dd2031ca0f1142)) (q (w 0x2592032c8e71226 0x254a03ec88506ca 0x24e46989a902c6 0x337204ac1630d29) (w 0x8cc62440b39992 0x2de0298186816b 0x2ee818825704dd 0x26e4504825712a9))))) (q (q (q (q (w 0x31626a87368183 0x25c206cc51d0a05 0x1d8c466894d144e 0x239207bc823108e) (w 0x195449941058f66 0x25ec1ab8a068223 0x16bc3834115928a 0x5ce3b181ac8293)) (q (w 0x211a0bdc4cd1829 0x412c21a41878582 0x26bc4d9888d136e 0x12c05b81a28313) (w 0x2de31785e68097 0x152a0dac2cf0db1 0x70440441c98836 0x34041b083d6841f))) (q (q (w 0x15f43e187c503ca 0x88e26686d28433 0x8b616883731ce9 0x153c4a08119112d) (w 0xb3c1b641c98392 0x21f41b288e48467 0x646220819084b3 0x108c68f84011795)) (q (w 0xb1c16688da84df 0x3be07783068537 0xbfc20286e50d75 0x93c3bd429d9a26) (w 0x186470487db10b2 0x5d215cc8cd00ea 0x144c0ca85f5053a 0xae20bacd1305fe)))) (q (q (q (w 0x232c6ec83cf0f2a 0xe437e8175119a 0x119425a429d91be 0x54c7a388a88573) (w 0x26c20a9cf3712ae 0x1d8c0d842e9849e 0xda61278ab08363 0x24f21b6c2df0a5d)) (q (w 0x6c4620436f9ffa 0x234232870f076a 0x132402b864e8363 0x2ac21bbca4f157a) (w 0x378a1c9c1590746 0x71473e43b3800e 0x10fc3e243bd8386 0x47e08f8f5a8793))) (q (q (w 0xfc654c84a11815 0x10062098d1f17f9 0x290a201c0ff2055 0xcc1e144058ad6) (w 0xf0e05782a71b1a 0x13ca212c24f14b9 0x91c55844359782 0x1e5419f443794fa)) (q (w 0x110601c897c867f 0xd2c0a582ed1869 0x22aa22bc12f0e86 0x221a234c8cd041e) (w 0xcfe01c84cd067e 0x349423ec6f90881 0x110419f8c37081a 0x122e01c88f512de))))))))) (q (q (q (q (q (q (q (q (w 0x1fb42ea85d108d1 0x2e0c4b888230fb6 0x104c239847112f2 0xcc018834b0916) (w 0x30dc264845d084e 0x110437e894d067e 0x25bc4b589750f2a 0x109e01c88f50136)) (q (w 0x115a234c3ed0fb5 0x288a22bc0390f2a 0x11ce01c87950216 0x1ec2398edd1981) (w 0x25e44a68457119a 0xcfc2ac44578072 0xa2422b821b0422 0x23d4234803910c6))) (q (q (w 0x4bc3a142118072 0x84623e8210867f 0x8421a8c3510d25 0xe44b78427165a) (w 0x109e03d82268423 0x109a22bc0811449 0x2fdc44e4427856a 0x219a234c8e3138a)) (q (w 0x19dc24044738552 0x11f60028c370d46 0x2152245cf790fb5 0x21a443588591596) (w 0x12a65da8866893f 0x1f5c5dc8e610011 0x12de0568215000a 0x138e6a08dd91469)))) (q (q (q (w 0x376427181871741 0x1c20c3c79510f2 0x61c29e8d6f071a 0x7345cc83c71ff6) (w 0x3f5c76683af1e32 0x8f411d82cf1776 0x8440058039096e 0x1f5c5c18bb9000e)) (q (w 0x85415282a9000a 0x31c0cd4071815a 0xe41758ed10196 0x3ee40f780ad054a) (w 0xdac1a1831d0692 0x3f440cf40c7842a 0x2ee401c80c71b2a 0xd0c18e831f1f72))) (q (q (w 0x2e0c1d78b991ff6 0xdac76680ad042a 0x14003800b00e2 0x417c27140c78fae) (w 0xa941548211018e 0xdac1d78b99000e 0x8543eb8b8300e2 0x2e0c37980ad000a)) (q (w 0x1410a87d7015a 0x239c0b18a4480e3 0x3ea2063c86513b2 0x253c4778861084e) (w 0xb8406389591196 0x31e17687950d46 0x23840adc15b17ed 0x26446bf820f1af2))))) (q (q (q (q (w 0x265c4f1891112c2 0x1d8c3db82b71136 0x3ea42548f8710ce 0x6401c8795076a) (w 0x26c59e41878fb6 0x290c50e84cd10c2 0x2a8c3ca89610896 0x66e3eb8039076a)) (q (w 0x290c82f86f30851 0x13241768c35099a 0xcfc1d783450296 0x1c43ed80ab025e) (w 0x89a0cfc0390f2a 0x21f43e28a4b08ae 0x124c449887f1112 0x159c2b48ba10ada))) (q (q (w 0x2cf2113cf851f52 0xe43ca8a43099a 0x21f46bb870885c3 0x124c449887f1112) (w 0x3e145d0856d044e 0x89c74d82e0844f 0x6401c879507a2 0x3e4c00280070422)) (q (w 0x89e0cf80710fb6 0x57e6bf815f17ed 0x244447082b10556 0x211c44d899713c6) (w 0x89c7d487b715be 0x640cd8187033e 0x3e4c00280070422 0x1c43ed83b50ec6)))) (q (q (q (w 0x66e3eb80390f2a 0x8440cd834d030d 0x1c47c98005000e 0x57c47041878fae) (w 0x265c4f1891112c2 0x18e46a2415f9136 0x268c0ad8d788337 0x27bc48e88e71142)) (q (w 0x20400d415b873e 0x112c7a588cb1446 0x2564442894f11de 0x1c4200dcfa90f6e) (w 0x48c33a86e5094a 0x3984004801b02b6 0xaa415882ab02be 0x3e1c4338827073a))) (q (q (w 0x2c1a6836b06e2 0x1400382110032 0xed43b187531f26 0x3ea43db80710fb6) (w 0x1f5c25580390f2a 0x12042768c36833f 0x1d1c37986f5093e 0xe43ca8123094a)) (q (w 0x48e255800b000a 0x232c6ce87530035 0xe740af812302b6 0x2d7c15482b10556) (w 0x1e5441383d707a6 0x1c10880190072 0x1f6c3eb8f93000a 0x1334424401980e2)))))) (q (q (q (q (q (w 0x6bc03a82e08037 0x1f5c2258f4b1196 0x226a00cc019069a 0xf02091c8e1199e) (w 0xfca0adcc530df6 0x140c18ca7068e 0x132a0afcc530436 0x12044c784fb0136)) (q (w 0x10c40028583081a 0x56c0af8d450c7e 0x10c410d8bad0336 0x20ac55180408307) (w 0x18943ca82b70d26 0x1400382111a8a 0xe403887db1f26 0x89e0cd815b02be))) (q (q (w 0x23845d0888b0245 0x146457882270247 0x1e540058007000a 0x60c3eb8f930072) (w 0x60e0cd815b02be 0xe43ca8ba11485 0x89e0cd815b02be 0x18940c1834d0e69)) (q (w 0x1c10882b71a8a 0x57c03887db000a 0x6c0c1c19b02b6 0x27441278f4a8037) (w 0x26c1498239035e 0x1d6c518801b00ea 0x3441a688270f5e 0xadc0c184cd0da6)))) (q (q (q (w 0x1400382110fae 0x1f6c218821b175a 0x66c0ad815f00e2 0x133436988e08037) (w 0x226c4e982271596 0x3e4c01c87950036 0x6e0cd815b02be 0xd42068c1231f25)) (q (w 0x244a068c0d1056e 0x1da2091c4690de6 0x207c091887d1186 0x279c1d0848f1422) (w 0x1edc41280190d1e 0x3e14433830f0ec6 0xadc56f83b51f52 0x34462985f90c9a))) (q (q (w 0x6c1e580710fb6 0x1400382110436 0x18940ad815f0fae 0xe43ca819b1a8a) (w 0x660cd801b140a 0x2fda00dc00715f9 0x34645088e71226 0xd24091c02916fd)) (q (w 0x1bd469a86450ab2 0x1c400c8c3708ee 0x169419f415b833e 0x11f20adcc3702b6) (w 0xdc437c800908e6 0xebc1e5834d06d6 0x1e5405584c90066 0x1c108863b0072))))) (q (q (q (q (w 0x260ad87d7000a 0x1bc437c886f018d 0xdc42ac8cc10696 0x18ec00c803906d6) (w 0x1f5c00280070422 0x240ad80710fb6 0xd22004c123186e 0x64091800907de)) (q (w 0x192c14e400980e2 0x4240ce8d4112ce 0x1bc437e82fd1ff6 0x347424e8d470bea) (w 0x2ac0e6845d08e2 0x33242c08bd700ea 0x18a46358daf186e 0x2e2409a842f17a6))) (q (q (w 0x2c003863b0012 0x602004c0190072 0x2d3474685e9069a 0x2e242b28cc912ea) (w 0x133401c87950016 0x417a063c00909ca 0x12ac2b2815b85b6 0x13340638a430072)) (q (w 0x2601c87950012 0x10bc00480ab16a9 0x2f0c14a40c79712 0xd2456d81fb11fe) (w 0x1e540638a471f52 0x61c09a8bb50072 0x6600c80090512 0x104c39484e110d9)))) (q (q (q (w 0x30dc00c83f308e2 0x4d4314800b099a 0x240c38b890b02 0x159401c87951486) (w 0x6600481871712 0x1e5400c834d0951 0x6600482890072 0xadc2668bdb0e51)) (q (w 0x15942c088671486 0x4d4217862907e6 0x2401c87951712 0x240c380190136) (w 0x57e0048186818f 0x2ccc3da84cd1791 0x103c4f28481104e 0x143c37c88ad000a))) (q (q (w 0x4d45e986290aca 0xd34063815f1712 0x2401c87950016 0x4d463540c78032) (w 0x2d320afc1870136 0x2400c815f018e 0xd406484c88033 0x2e2409a842f16aa)) (q (w 0x2b410a82a500e2 0x643ed40358012 0x13845214019806a 0x18a42b288ad10c6) (w 0x8444bd8b89026a 0x1c002801912ea 0x2401c87950016 0x218c50e897a8013))))))) (q (q (q (q (q (q (w 0x6600283ec8017 0x2f4a01ac2b70da1 0x1c648104071826a 0x11d43fa40c78f2a) (w 0x2d342ae870b0a62 0x368472440c98022 0x9dc131866f000a 0x2c1c1698e5b0056)) (q (w 0x60615b886682bf 0x1fea0c1c1ef1799 0x173a0c3c129025e 0x32620cdc827154a) (w 0x264c20984490d5e 0x315458a8413193a 0x3a341f88cc9150a 0x17aa0cec639192e))) (q (q (w 0x18720cfcf071e02 0x10b46778abf0d36 0x86e24b841283df 0x10242bf85070cfd) (w 0x77c0958c18844f 0x3cc35d429d8d66 0x6f402981850a26 0x29414e40538372)) (q (w 0x6163018f110156 0x86a14ec2c110f1 0x24c210dc42d13ba 0xc6413a42e18386) (w 0xa64766834b016a 0x6fc0e18c72816b 0x243214cc131037a 0x75e0e981d71dce)))) (q (q (q (w 0x12c0d1804f0545 0x51a025c00d0be6 0x1f2201bc0370a42 0xbae34687ff1bc2) (w 0xcfe05480a30f91 0x10dc51b839d1901 0x2b6c1498295048e 0x10dc19b42479f52)) (q (w 0xf9c1f4839d069a 0x1e6c12382a9052b 0x1e6c14a42479f52 0x174445e42959f52) (w 0x251c492889c868f 0x258c471847b0072 0x91a1c6c9d50e9e 0x22f426481c300ea))) (q (q (w 0x16bc26684150b1e 0x65c54488330a9e 0x266c0378a0b0ad6 0x1f8c01c894713ce) (w 0x28721e0c8231546 0x46444e43cb9c86 0xf0601c89470782 0x814544822313ed)) (q (w 0xcdc5058e430276 0xee41f2834d06e6 0x3b414a82dd1dfa 0x6f40dd810b0296) (w 0x21d40e2809f0316 0x1e6c1e08a050796 0x266c4118fa91546 0xe44a3892d13ce))))) (q (q (q (q (w 0x11ec4ea874f12c6 0x62e2a189b5071a 0xd6c2628811066d 0x62c50642238232) (w 0xa5617885028317 0x137c61a88310a3a 0x16bc55387ef09b6 0x71445e887502b2)) (q (w 0xe44a389e70386 0x30d21adc8230fda 0x5643f78485052a 0xa5641187ed13ce) (w 0x16a40d2905518e9 0x16c413e827f141a 0x3341dd8a0507ce 0x37847c688751dfa))) (q (q (w 0x216c14a88bd05d6 0x15e42ba8a0b19f6 0x251c4ce85650af6 0x2a8c44e89c50072) (w 0x6964ea835b1046 0x281452e81ef13ed 0x21d41f38a1d0552 0x16bc45e82eb077e)) (q (w 0xd6c0d28831141a 0x2e74326824f0bf2 0x208c7d48aa315b6 0x27144da8039128e) (w 0x2ac14c41a593aa 0xe340c581a483df 0x11ec3a78963125a 0x20c426880d88317)))) (q (q (q (w 0x279c2d78aa70fde 0x208c5518bab0fda 0x115415c8b9c81b3 0x12ac0e182eb0eca) (w 0x91a0d2c8230fa6 0x12bc3b280e1038a 0x295455387ef01b2 0x69445e81590b5e)) (q (w 0xe44a389e71336 0x271441187ed0956 0x1d3c7dd896281b3 0x62c411876313aa) (w 0x40620d2c47b125a 0x1f4c12384b502ce 0x12c41de84671046 0x290c20b841d0b5e))) (q (q (w 0x4642628c891062 0x266c48a889d1c86 0x12ac01c894713ce 0x238c06c88230fc6) (w 0x275423d818b034a 0x1d9c3a78963125a 0x62e682865281b3 0x1c5451188191ee1)) (q (w 0x110c26780b6834b 0x290c18b826d0a52 0x167c4338a3d15d6 0x1e544cd89151f0e) (w 0x22742bd897d06ca 0x3f4c5fa8504816f 0x2d9c2688a42848f 0xe7c6c087310f86)))))) (q (q (q (q (q (w 0x29a47c382ab0562 0x27c0c5429586aa 0x249438a88e31032 0x3e8c33189ff049e) (w 0x60450284ed0a0a 0x1e544be892d06aa 0xaa4534418b81b2 0x258c14a89b50316)) (q (w 0x16ac2d68a0d0e9e 0x24b44f3899b122a 0x62e06c879512fa 0x1cc4102830b0665) (w 0xac460587c513ee 0x133426782a90556 0x282c2ba85790e66 0x213439b8a691f0e))) (q (q (w 0x266c48a80b71062 0xd540c08a0513ce 0x1e544be889d125a 0x1724506429581b2) (w 0x167c4188a0b0aca 0x24b41aa8181140a 0xa5406c879512fa 0x1d9c44e89d50316)) (q (w 0x305466a8efc8317 0x28346078a0b0c72 0x30943db884d145a 0x1e5436b85f91f52) (w 0x91a14ac0d912fa 0x17a123cfd3182e 0x2f0403386f304c2 0x30f41a487c9063a)))) (q (q (q (w 0x7cc1b586f71da6 0x2416d821f048e 0x22f46078a0b1fa6 0x16bc51687af141a) (w 0x20c44268f850b52 0x1e544f484ed052a 0x12ac4ea80d912fa 0x258c25c88a480bf)) (q (w 0x1cc4033c3a104d2 0x2b1426e8a0b0f8a 0xd941ae85ab0b5a 0x1c54521834d06c2) (w 0x28140c08adf1062 0x279c4cd891500be 0x3644be8795125a 0x19c10c405f93aa))) (q (q (w 0xd7456287af0926 0x2b7c38a8f85069a 0x266c48a82b70302 0x25f43ca892d13ce) (w 0x282c2bc857501b2 0xb6c50640678af6 0x15ec5058067140a 0x12ac02f85651c86)) (q (w 0x251c3b380d9113a 0x1594657405f8316 0x1cdc52186c90b52 0x28347ee84cd09e2) (w 0x398c77e82a9073a 0xd341b5837107ae 0x1ebc4be899d13d2 0x87e06c87951f0a))))) (q (q (q (q (w 0x87c77e810109ad 0x36434280b71416 0x62c4a3805f136a 0x18dc1458e888203) (w 0x2cc4068509138a 0x1a9c3a3876d0cc6 0x16a42d584d113ee 0x20c45218c2509e2)) (q (w 0x15942fc89ff0d92 0x191441e8dcd0dd6 0x26744f489e71336 0x2a8c5d5884d100e) (w 0x282c34287951046 0x25f449682b10552 0x2e5c1d340b381b2 0x1bcc41889ff0b5e))) (q (q (w 0xc2482785bd0aca 0x24541ce80b30202 0x87c38a881913ce 0x2eac34280b71416) (w 0x26d43ca88231546 0x27540c5894700be 0xaac1548a0d0ece 0x3644be892d0562)) (q (w 0x290c2d58ca28167 0x36043988b671062 0xac405983d306ba 0x279c4cd89150556) (w 0x2a8c5d58f850f5e 0x25f444e892d1046 0x17c4da876713aa 0xa42059c0d90f2a)))) (q (q (q (w 0xe8413489630972 0x40606c897d125a 0x290c2d584d10f89 0x2a8c5d58b671062) (w 0x40442342479046 0x2b144be892d0556 0x40606c87950e2a 0x1cc41ae80b307ad)) (q (w 0x91c7c287af122a 0x87c080899b13ce 0x2dc50589d50f2a 0x251c02f89b50d0a) (w 0x25f444e87670316 0xd8443340b381b2 0x390c03340b78562 0x2dc0598a05105a))) (q (q (w 0x62c4a3805f136a 0x25f444e8795125a 0x1254061405f81b2 0x1cdc521814316ce) (w 0x2752033c8230e92 0x1f0c41885ab0ece 0x19c26d84df16ce 0x282c080873103ca)) (q (w 0xd341b2835d128e 0x266c48a86b514d2 0x21d415a879513ce 0x227449680d912fa) (w 0x1ad443a40b380be 0x227402f80b306c2 0x3643ca897d125a 0x292c070859a80bf)))))))) (q (q (q (q (q (w 0x2ce41187ed02ba 0x279c48a83d10eed 0x3662478a5e816f 0x44c52583810669) (w 0x2a9a070cfa90f36 0x70c43a88bd09c2 0x1bd4570905113aa 0x17c3d583731dfa)) (q (w 0x5a46194101873a 0x1ffc0e081bd0376 0xaa41608875013a 0x4044be8b2b10ce) (w 0x50e506837d00be 0x390c0188dc30b65 0x5a44e2810b0f92 0x3dcc17581bd02da))) (q (q (w 0x17c04e87ff0382 0x32ac78580668317 0x21d402f89e71336 0x1a40848b8480cf) (w 0x1b24033800d02d6 0x1dac77e8e4b1c0a 0xd844a38731112a 0x279c48a889d06aa)) (q (w 0xb041eb868500be 0x19e7c287af10ea 0x1a61528d951735 0x1d405781ad11c5) (w 0x11ec558421f80be 0x248c791894684c3 0x282a14ac34d00be 0xbae66a82db8b8e)))) (q (q (q (w 0x3bf44918697128e 0xb4c4be82cf0592 0x16ec388431780be 0xd9450586cb0c86) (w 0xbac4ce89e9113a 0x219c4918947062e 0xb3c4be8efd1656 0xdf415482d30592)) (q (w 0x2c9a175c39d00be 0xd34176810b065a 0x1b8412385c8862f 0xd941b08a0b0e62) (w 0x279c4cd8915113a 0x167442889c4865b 0x1b8428a85c913ee 0x1b6c505863904be))) (q (q (w 0x1bd435e89d5065a 0x16ec26689ff0e22 0x327c35186250de6 0x1f4c4ce89e90d3e) (w 0x97e4268a2d1046 0xaf43988b671139 0x133427688750bd2 0x118c4da821f098e)) (q (w 0x245437a89d50a12 0x27fc33189e71336 0x2a8c3b1845d0cda 0x19b44ff86531046) (w 0xdf4595825f0cc6 0xe7418582eb0742 0x20645068a451562 0xd9450542bd8e2a))))) (q (q (q (q (w 0x26d4405889d01ca 0x27540d5850911c6 0x219c14a86f5062e 0x3d14329845d057a) (w 0x19d43398e8113fe 0x2cac12f86630cda 0x26744f483cf0742 0x208c3b1805f06fa)) (q (w 0xbb438a8819073a 0x2ac452282eb0616 0x182c2f740e5941a 0x3a043288f450442) (w 0x27fc02f86630cea 0x1c44266832284bf 0x20bc3dc825f0d46 0x189436d85250d7a))) (q (q (w 0x213451686f30332 0x282c01c87151032 0x2c1c120834d00de 0x3944be805f141a) (w 0x29141ce830b05d6 0x11ec506837d1562 0x219c18b8a4a81cb 0x6664be8795148a)) (q (w 0x251c791876b05b5 0x219c176834d1246 0x283402f8efd148a 0x25f43ca82a901ca) (w 0x15945ee8a0a8483 0x138450e8a210d26 0x219c1a688250fe6 0x28147c2879512fa)))) (q (w 0x21d43ca82a901ca 0x906120805f058e 0x219c44a8923128d 0x1e544be82410476) (w 0x906154837d00be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,136903090692231),(5,12987588797364873920576),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,8634008573885799587975),(13,8929061901823173116039),(18,13423141001),(21,8486322025807343861928),(22,118761685377159),(26,4169432583403486060591),(27,25577393810343913037974723889035387714191533195281),(28,1581239),(30,76171514199764861837574320),(32,1585405615890161744),(34,1427393350175690777636576004053539818154704914),(37,36558191914900458884964309029692276875),(38,981884780364947479),(41,40546383056588413626577725262438563990),(42,130304208887976),(47,1982638),(48,16616688715103144019930474951534026758),(49,1693492015000895604),(50,856730678146176996345218580572),(51,1551071833384796673060869010144879208301395047902913921068),(52,8892118864733064626318),(54,9334975834338937225364),(55,139104932995265),(56,968389382498607239),(57,111611974221965),(60,1117019163707097216),(62,1116994966531817529),(72,126456119214201),(73,8043708259925788049435),(74,104576031409769848825667615),(89,576510785048797203),(90,37886933120472766604918503694664876170),(91,62478624461964353963254790732525240369),(93,9298212975323011620939),(96,100954604177827253762768910),(98,70374918840337),(99,128651518410858),(100,5050926654774266365506549070626955),(102,1085473624679514269),(104,10552672637127211860055),(106,38690090848697360755392578),(108,269902968788146322503121567778),(112,38687876996188294187573273),(114,1090003604934574106),(115,66498742345067554189582476),(119,1089973376620322967),(122,986402681496264843),(123,539799892430667736590252900374),(125,9150666050926625734784),(126,623997044324487282064853745838),(127,9298244509318174482601),(128,5132066197010570099786422124683325),(130,9150449851754554531870),(136,9150449853955188408377),(138,9150666030035837517881),(143,11437373171306787553299),(145,114363102060679),(147,130872714015405558066536474),(161,5050919210206965857930834518433848),(164,316942876560152407531963277341),(166,4722776358819750961181),(167,1012654900665982928595003260938),(169,8043618172539943247899),(173,75264524574549374271168590),(175,343046002966314916616456699264685797982383),(182,986376289995956366),(183,932352336927637648),(184,2031736),(185,235847324745742),(186,8966171580347039801491),(187,8486466158039661699214),(189,1121528813869965393),(191,138552827445328),(192,576522879072927791),(193,1080969475833340048),(194,601708682934576767230818246815),(195,6752224489090489335836),(196,74962256289203558644457519),(197,103372086855151237173846161),(200,3166841946426044148030950735741819418986127386),(201,136351656190009),(202,8966158069548157690003),(203,1585337445699518551),(204,73147095902148138650296346),(205,4169360520860639100975),(206,9187573055923462791344),(207,75264524642111064458494120),(210,515045622976736181873918861334),(213,157232243359766),(214,157232243359758),(215,157232243326990),(216,475401317208959994908270387226),(217,131957033328807),(218,8892357563211104788655),(228,103371643899028217363316815),(229,515041091276092820110869381256),(235,1630431714076123171),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(247,65894390201300223350005895),(252,8412526041763293757582),(259,1012665177679282912195445588002),(261,10846928735012546469894),(262,252569993152190516990543462439),(263,824246153520488583),(264,7896138809285666750528),(265,7932924198398517723281),(268,1961690084242164264965556632500441050137188797215815335970),(269,571993285735001815661434486886),(270,138554572406865),(271,1288162548227629082),(272,1035927981128999046),(273,846844687182549890033487634457),(275,9187573049875075080398),(276,869290946961080462),(278,9335174003719268589713),(280,297137347494716231541116469282),(281,1121528812326477993),(282,1053944579802652841),(284,747786512751789650465547075598),(287,1103514962096447634),(288,8929088920114616942618),(289,576510784042164238),(291,123315156417585041283498009),(294,1135026963334258715),(299,1135035763588194379),(300,1116979573369020446),(301,623997044324275582642374926505),(302,8670902060383414247575),(304,1089904099132260378),(305,1053944578930204810),(306,31435871654542306642878486),(309,1414190210337841178),(311,596756015640326154993389813899),(314,1026919682966642856),(320,138552290451537),(323,10552519497145680912406),(326,117659959222411),(332,65894390138245978464043143),(333,6641625099887354978334),(334,1134986278518399025),(336,792729752825872427),(342,264949999373044715355489165326),(348,12322906976431257542670),(365,136355682721849),(368,869282149794168971),(370,8560329705974331482318),(371,594269858843580798572375916678),(372,8634004010904221769771),(377,1378131176279400466),(378,41875732788927864769848743848475754641),(381,9187573055923462529205),(382,9187573047676252905653),(384,837769598330101906),(385,1089973376620331187),(386,1089973376486105234),(387,1089973376620322962),(392,136351656386614),(393,824256598410469415),(394,16107659376),(395,133044732583959),(402,8120926288),(413,7896138809287613046923),(415,1089967327762595983),(419,12766236855884847857723),(424,576522881690370096),(436,4722848401019082498074),(438,1085494517749522601),(439,8043618185727237677083),(443,69823436044572960352682178),(451,74960559017599351705911430),(456,120408805597319),(457,4722776346173823598621),(458,616563056268892237742038507655),(459,869295894897623185),(460,136904701403248),(467,247606446115881701997610811420),(471,109413756493959),(473,8966153565948462940307),(474,3506368),(481,579425459663898571157869510815),(482,465519862336850895075680575627),(484,123314123350373469155549250),(490,175926223011888),(495,1117024663345430617),(501,9150512907648506642489),(504,1121528813870227632),(507,13893132430),(510,1085468127255666827),(511,7637740263871517638790),(512,616566985757421332853243265200),(513,623994626214580122774450634929),(514,70376865062992),(520,68915892971990466314748043),(524,8966135550450710536373),(527,544757697290793402271590924428),(528,827042477460455760500823244872),(530,91277847448039477437923375),(533,9298280541963685470377),(538,936862532618076299),(540,8486466158589753491595),(541,13960339651),(544,16241844288),(546,856711332602670283501880361034),(549,117660227149882),(551,13356040329),(552,1135044011537080521),(556,86446239720610822038478870),(557,9187564043225508806832),(560,1932092074401251350),(564,1288162548697514010),(565,12765628834200420605963),(566,32340979549720044529565710),(567,12175328513094859710474),(573,1982593),(575,1117010367815032890),(576,1053962173263995018),(578,70374851715098),(579,1504253408134668358),(580,127008760782983),(581,932345739991900206),(584,579421832554398342737652990090),(585,226506979254320),(587,113813212414094),(588,16913465473),(595,7121258451406152687760),(596,8855220860889174908984),(601,12322906976431257542726),(602,1504246261309063182),(605,981886983817895994),(627,932341340871843987),(628,199018785882147),(629,8412584596254762442891),(639,2028466291749516060052333485178886),(640,932333094467510411),(641,30226318708694410943070226),(642,1085497266461343889),(644,4722852930459380867114),(648,1085495066498539680),(651,981902380739747986),(659,1085481323139809415),(661,1035945575932190859),(669,571997215260455925765106925736),(671,7637740264971633303691),(676,136904768463029),(678,12617969311018801217558),(679,1540279456911474710),(680,1540279456911376406),(681,1121529913448865973),(682,8412692695292820635790),(696,576519582752784426),(706,1053962173196869770),(707,7626502960196928499227356578775106),(708,932351236409311377),(713,133057013751825),(715,1134993977180282895),(716,1558296054712582170),(717,1558295504352788506),(721,8412683685342639022215),(723,74962256293718162583183510),(730,623996742093032377856596467912),(731,9298244509316563935374),(732,1085473625417687185),(734,33853944681719847509622818),(736,1040432681274704047),(737,981871590654828571),(739,133049027665977),(740,1139547611097399374),(741,12322888959833657434129),(742,824246153520504977),(743,193521630511183),(744,1558295503815794717),(747,12322888959833724805134),(748,3247018808627060531226),(749,1441214007528095791),(752,133606837706953),(753,193520221225040),(754,193522637176920),(755,277330306866150144393750085666),(756,193522637144144),(757,1121528813870399654),(759,23757373539),(760,23757406307),(761,96768768565387),(762,15705358563),(764,16242262243),(768,1693423836756484184),(771,1085463729074856075),(772,2744448),(783,1080969473349263407),(790,94904624852840169098043423),(791,2454431560583041301546289728946210),(793,14462751814677760114728),(794,411078048925822023393198867443441444667426),(798,616566985757421332852572029101),(804,1117020816129196200),(807,69823436044572409723961478),(812,972895730300936330),(819,9150670557827942711496),(820,117659959279639),(821,579424854020289055635369484460),(823,623997044324478254521815269548),(830,1135039063399415980),(831,8486475169637500305608),(832,55617339787097661344309274),(833,6288141257870824840332470433357874),(838,968361891486376071),(844,1630427866859126826),(848,8892375592454766067885),(858,576496490189807633),(860,1094493471136538771),(863,936862535235256395),(867,623996740321928747607938826396),(870,86446239810705904330072086),(873,1040445877024710791),(875,1982699),(898,27808651518886542639063071),(900,15052993573043837698114),(901,75264524628593670587252920),(903,3408064),(905,16644980828),(906,3473536),(909,66524816007216),(911,96722588838731328396992572),(912,544997683224911928),(913,14351864145614343323654),(914,8486466158039661658246),(915,14499438098204019736582),(917,14315123789751604543522),(919,15089733908562725388294),(920,15089887040847405711394),(921,3449143),(923,8590688336),(924,3547451),(925,8523422700980246069390),(926,4746653365566915461932288912212102),(927,3318025),(929,932332544376094855),(932,3514641),(933,13577348635934461386769),(934,118477903405421912725274630),(935,1982651),(936,3449113),(938,3547417),(939,3416349),(940,3514653),(941,3383583),(945,3514655),(946,133054732566609),(949,76473745650164369345388712),(950,14499591248083033849922),(951,136352328237113),(952,788217906391629963),(953,411078048925814595148352666896638757109794),(954,104581381609640746623402010),(956,3350823),(960,4722830383870988599310),(962,38689574294820702671994959),(965,30225137972940911122120722),(966,1801469541252227090),(968,16624574910307145563291670),(969,114363102224523),(970,1572993),(973,3547447),(974,3350841),(975,12618036865013211848726),(981,1121502422705234089),(982,107214665932886),(984,539804123670973337397513936918),(987,3547457),(988,3187043),(989,124528251687765581851271193),(990,3187015),(991,72846414644858892733243558),(992,3318091),(993,14942313105852063088706),(994,15052993570294320398402),(995,1035908187906162790),(997,138548129701969),(998,3383631),(1000,3481935),(1001,3514703),(1003,187),(1005,1425454),(1006,2810177),(1007,4219253764885110406635521900691482),(1008,3449175),(1009,3514711),(1011,75264524556531677361733805),(1012,3383643),(1013,1292583126337929242),(1014,3514715),(1016,1080944184179867760),(1018,72846193301955953345216706),(1020,4722762843622621134918),(1023,87421711687819),(1025,27381252195),(1026,1121523862846480534),(1027,3449191),(1034,3416427),(1036,3481963),(1040,8929206035155875692742),(1041,3506304),(1043,1441214007528063023),(1044,103915594293390),(1046,7584022607),(1048,8590688344),(1050,1121528811319795872),(1051,136355079839911),(1053,12323560061603439788079),(1056,1288077325875011610),(1057,106114483200145),(1058,64685206127272410331078795),(1059,70373106745392),(1061,3408000),(1062,3440768),(1063,4722762847470307696671),(1067,9187577558973267247304),(1069,1121515067424448672),(1070,193522167308361),(1074,1135035761440448555),(1075,70373106712624),(1085,136349911556124),(1088,80273610948632),(1093,8855419042361449373723),(1098,8929061902373466005673),(1100,13577348635934797389872),(1105,96218407903247),(1106,11142342363015744405542),(1113,1116971876250738704),(1116,1080983771161509969),(1122,11806492703664504242205),(1123,747772005199160331514836926478),(1127,127008962429102),(1140,1049465171377447046),(1142,819735405792378934),(1144,837749804301860922),(1145,104580127104908851625443387),(1146,864771402066083904),(1148,2066283055127776673814),(1153,968361341193633816),(1154,981864992377716826),(1157,73148535509381643444011094),(1161,1135026965347295259),(1163,1116991675178483841),(1165,70730683825120790760251596),(1167,138550546104488),(1168,1504246261309063238),(1172,11806425149669825175577),(1173,9150639005139001679915),(1175,9150639005139001606187),(1179,11437274089914821189654),(1197,837768498281513018),(1204,869298093920854161),(1209,13356465085309967097903),(1219,14497112150),(1220,65889888668765151050661916),(1223,8634058125577939419334),(1224,8855301932278463569979),(1235,9150670557827942449320),(1246,14315123807345938333762),(1248,79170810601488),(1253,1121502421430042769),(1254,981883686357368922),(1264,1026919682631098536),(1270,8855473083357954695207),(1289,12322934004626561294410),(1290,32342160285473544417697806),(1293,113813011112078),(1294,193521630511121),(1295,136354877718617),(1297,70370824732686),(1299,1288079525166702614),(1300,1771099121151404851214),(1301,38688024556625685324677134),(1302,3449209),(1303,3394561233270834855965),(1304,3383599),(1305,2028404386284037923462673126735878),(1306,414379548592275504),(1307,576491542320398358),(1309,138552827387993),(1311,8296332496021207130562548075782162),(1313,8590655568),(1314,576493191252230170),(1315,1080950781651853342),(1316,3481959),(1317,70370824765462),(1318,827009236169709322316370542671),(1320,8412692696942356586638),(1323,8412670175645416308881),(1324,68916594069877852527411339),(1325,3547423),(1326,11142297321521979711530),(1329,1080983767806247005),(1330,4464621029224211488785),(1331,1734183115005848895502),(1332,35737819283481),(1335,264946674421302480245042307086),(1337,1288079525166702606),(1338,569511057688933808552142848134),(1339,11142315338119512449038),(1340,16644751449),(1344,968374535870169230),(1345,10551803352778528759833),(1346,9187573055923462799573),(1348,8120893520),(1349,132506722082992),(1350,118211527385238),(1353,1288059732078305294),(1354,837771247731761298),(1355,1139543212648366288),(1356,1121528814205984944),(1357,932341340871843994),(1358,4746623636261940145002764738748430),(1359,869298642535817246),(1360,851267201528234014),(1361,3514721),(1363,70374851739677),(1365,576487143736950822),(1367,4722780864068981317663),(1368,576493741612023834),(1369,3416379),(1370,1292566082363932698),(1371,138548264124550),(1372,6862904954082770862138),(1374,1040449725382910154),(1375,1040455773166624934),(1377,1089968428347293712),(1378,3481903),(1379,35738087718941),(1380,8486484158686758821927),(1385,544997681681326127),(1386,2066283061724846432270),(1387,3383639),(1388,2547999),(1389,3547439),(1390,69823804979453883109982342),(1391,62126769537071),(1393,1040432131183337622),(1394,1117010367546597430),(1395,2892119),(1396,12987642871350889152640),(1397,576527279736946744),(1399,932341891634380959),(1402,8412526042313250930856),(1403,576510784042164246),(1404,986391133402873998),(1405,1288072927291629590),(1407,788217356300238987),(1410,932341340804694166),(1411,1085473625686343855),(1412,2580791),(1415,3416411),(1416,1135044010932306022),(1420,136350046101534),(1421,136351656714294),(1423,1044962120432017583),(1425,1035945575462789254),(1426,1040432130981970062),(1428,1134992872366907451),(1429,1089973374874558525),(1431,15503745190),(1432,13208413754460270542886),(1434,136354877939814),(1435,1121528812863496361),(1439,96768164479022),(1444,75264044855604722401665196),(1446,16711983288),(1447,1085463728873529489),(1448,132505715417264),(1449,8597218666330316988586),(1450,8855414550312466382990),(1453,131955691233424),(1455,11806492703664302841873),(1456,132506721845357),(1457,76171219020309195453202601),(1459,15052993573043099418649),(1460,113812742193233),(1461,1135037413930401964),(1462,16926990841658739207225358),(1463,1400645325454360590),(1464,16980525114),(1465,2028404384168011861222355525255174),(1466,6862832853051513225232),(1467,87421510336535),(1468,16980525146),(1469,11142315338119445266446),(1473,8633913992245169733770),(1476,972895730905047175),(1477,76171218835662161023672476),(1480,9298244509318241452204),(1481,72844938756707060769087634),(1482,16980525162),(1483,109411771653779054783848495),(1487,8486326530506415587462),(1488,131955757547609),(1493,1585337443686146125),(1494,1094503917571063974),(1496,1012654900665982928595003195398),(1497,995415378779332754),(1499,1080943079768596527),(1500,6862977020473640075402),(1502,106115020226720),(1503,1040449725315760270),(1504,114363102093451),(1506,1288055334031802385),(1512,1572928),(1514,932356186828955783),(1518,136903694680169),(1519,1771099123350428106769),(1520,9187564043223428407462),(1524,117658348609675),(1527,11142090152090762821673),(1528,1094495120471548054),(1535,136128068501605072126751667837006543773702),(1536,127007620407462),(1540,1085495067438088337),(1541,1121528813870252208),(1542,4722762847470978908182),(1545,4722762843619399516182),(1546,1121528813870252205),(1548,1040449725517127830),(1549,1072111387911986405949902807054),(1551,1089985472590561358),(1552,936862535235395729),(1553,3209985700644520189978),(1555,1540340479873966102),(1562,4722848400468722704410),(1563,114363102478471),(1564,106114684551225),(1569,119861331779735),(1570,35364769950886800243834932),(1571,8634058125027579117706),(1573,1040455772025577647),(1574,8855378519866314465441),(1578,1121530463808970968),(1580,7932964730244871307328),(1583,9150553451042149302470),(1584,7302553858654636807934968194465862),(1585,103366404595866018702090291),(1586,1040450275608510671),(1588,2951834876848101343246),(1589,8412683685340961161351),(1592,8560329705974331457736),(1593,981886983818403975),(1595,1094475876803010707),(1597,7933036814229268684846),(1601,9187573055923462774873),(1604,1540278906819895321),(1605,131955220938833),(1607,70730646913613845308473515),(1608,87971601694743),(1609,9335106457972940046507),(1611,136905372786883),(1613,1085473625686147217),(1622,3357676757270472679438),(1624,9298244509318174679241),(1625,806231754541260942),(1636,9187505488733838868674),(1640,7158124910807975280774),(1642,1139547610493149365),(1652,13097638680886774136866),(1653,932332544577454225),(1655,1044962122311327951),(1656,932333094467485841),(1657,9335174029561080512725),(1659,932325396946477102),(1664,123616834470152191827386402),(1665,1288077325875011598),(1675,9187564043225576104141),(1677,119311374639304),(1679,8892357580805304344770),(1680,5111783787106199801156788100366530),(1686,932353985255563403),(1688,851282596369686674),(1690,9298244509318241714379),(1696,138553096110173),(1697,1044962120432017543),(1709,1139547609419415733),(1721,116009685147786),(1724,117269494144196338226946082),(1726,1639371844329545772),(1727,11806492703664504217625),(1728,122105197422654854925770786),(1732,7933045820878834753671),(1734,8486322025257252274310),(1736,1490998),(1738,1085463728604979342),(1740,936862535235526815),(1741,70730204160228680669446282),(1743,932341891634348177),(1744,1049465169229701254),(1745,869295894964723857),(1750,34154552728566677006131222),(1753,8855432564711244300430),(1754,136354072313945),(1760,873796744135131270),(1762,8633913992245169840270),(1765,837755298839748666),(1769,1040432681274695830),(1771,113812541137055),(1772,1135009371148263485),(1773,69520060742900351029821599),(1775,1523770),(1776,968361891486474387),(1779,968370137823658119),(1780,7932924197847889428614),(1781,968374537145409671),(1783,544751652661609759083127242892),(1786,510083890325488161882828259462),(1787,4178656753193337445729113929236614),(1788,16241336409),(1790,752189109372567687),(1793,96768768532615),(1797,193521630543951),(1800,6174736449),(1803,9335174027362191507637),(1807,13355929156955920621615),(1808,8043694749126906568850),(1811,118761685573767),(1815,16643727447),(1823,6752183951195412414550),(1825,16241074263),(1826,16242098265),(1828,96768768655499),(1829,8929061902373466046630),(1831,15771877406),(1833,128104850071694),(1837,9298280541963685331113),(1841,175926223011896),(1842,1080994218401956011),(1843,1582191371073917348503010435743750),(1844,9187564045974489211056),(1845,1121523863517569184),(1846,87421509361679),(1847,9150454358654328373421),(1848,128106460790951),(1853,138552290705489),(1862,16175112368),(1863,15705333939),(1873,1094475325906346131),(1874,4746653365566915461945481910894726),(1878,1040450275608486038),(1883,68915560944106289157628051),(1888,936862535235526801),(1892,869295895300268189),(1893,1085481323139948679),(1899,1117025763930808425),(1902,16309026880),(1905,911198831244116019300633542704),(1913,62871780364736984255660168),(1914,74961997935707891241967775),(1917,16644980816),(1918,133052987965608),(1923,1026919682631073959),(1930,18777373889420711876228171802628988962),(1933,136903225057464),(1937,1040432681274720431),(1944,1121521114201645228),(1945,824246153117777944),(1951,8633913996085943459883),(1959,11437373169657520111647),(1960,869298093987987513),(1961,869298093987979409),(1964,11806492703664571342873),(1970,869298093920878737),(1975,1040445877024596103),(1977,788217906391629969),(1978,932341891634380939),(1982,1058466322915647623),(1984,1121530463808970936),(1985,623997044324487282614945054891),(1986,3383424),(1987,70373106745400),(1989,1121529912375124149),(1990,1121502422235340957),(1991,117570471175457090184601610),(1993,1753174),(1999,1085495067438227601),(2000,122406174417886809864421391),(2001,1139543212648169648),(2004,3539072),(2006,11585037196439035723823),(2012,103916131229862),(2017,1089968428348186736),(2020,11806492703664235683857),(2021,1121528813870096557),(2025,1121528812259319953),(2032,132502963167313),(2033,7158165463545855164550),(2041,1121528813870317752),(2042,8043744286519219970071),(2048,32342123274879160088256529),(2055,1080962878159519856),(2057,9298244509318241558704),(2058,1396198901371297830),(2059,122407096840672632358789126),(2068,10552672637127211859982),(2072,16913399937),(2073,8855491099955487432747),(2081,136351924822074),(2087,1139547609419407541),(2088,869298093786652817),(2092,16913465433),(2095,16913186905),(2097,1121502421430018193),(2107,8043649714780571410522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c505863103c9 0x111c331826b1c2e 0x148c34986910c4a 0x209424987390b52) (w 0x3e147d48a430e6e 0x266c48a847b09c2 0x3945028a0d13ce 0xc241e78ac30552)) (q (w 0x90416582c51dfa 0x2994505424180be 0x238c7a9814310ea 0xe741f1834d01c2) (w 0xe44a3889d1562 0x39450289f70482 0x266c2bd80d48287 0x940e5425f93ce))) (q (q (w 0x1e4c234842304c6 0x21d4266818b0992 0x21343f08a1d1486 0xa8c1528f850fe6) (w 0x17c4118763043e 0x8642428b78804b 0x9472185750af2 0x279c4cd89150de6)) (q (w 0x3e143d7897d1656 0x27dc506825f140a 0xe841cf889d140a 0x394120837d1562) (w 0x9623d814312fa 0x2274070810111c5 0xe7423d83e3069a 0x3945028241141a)))) (q (q (q (w 0x5b412389d48203 0x340443a81c1013a 0x38443388e30582 0x279c4cd891506aa) (w 0x22741be8b2b00be 0x281423d810112fa 0x40601289b501ca 0x66408682bf0f15)) (q (w 0x39450289e71496 0x251c01c897d0f2a 0x1e2c15f88668287 0x1e544f380df062e) (w 0x5b64a3803912fa 0x5144e2856f0075 0x406d8213028e 0x1e2c0e0873f01ae))) (q (q (w 0xb0415f887503ca 0xc2c4f3891507a2 0x64a3803912fa 0x4cc071879f1389) (w 0xd341b083450f16 0x238c0b6800110ce 0x1d443f0889d0286 0x25f442683a11656)) (q (w 0x4044a380390f2a 0x26d450289e70616 0x27dc01282ed06fa 0x2912000c26101ca) (w 0x2912000c00108f6 0x28140008a0b0e2e 0x134c771403b81ca 0xc2c5168825016e))))) (q (q (q (q (w 0x3b5c558884d1f0a 0xec50289b51416 0x1e5407280250002 0xa9401c821712fa) (w 0x6b44208075128e 0x164a000c24100be 0x17c4be8ac305a6 0x305431c82e48077)) (q (w 0x35e18c8ae2816f 0x20c04480b30e5d 0x1c543e884650572 0x1c543e884b30792) (w 0x132c02e8c4681b7 0x27140958a4c81c7 0xcfc4da8e4302d2 0x1d412188e315de))) (q (q (w 0x159423d805f0546 0x94085890a8203 0x2bdc12280750002 0x27a4080824302c6) (w 0x208c3b187150fa2 0x1cdc2d788bd1486 0x36c4da8b7108f6 0x148c4f3899b122a)) (q (w 0x1cdc50685ad1486 0x636b89ff08f6 0x10543058cf31041 0x162c23284b30842) (w 0x52c540822081b7 0x10b43778025046a 0x2bc07182a50366 0x91406d89b50b46)))) (q (q (q (w 0x1ef437b89630202 0x15e44e28a0b137a 0x238c44e8e430af6 0x22f436b89ff0002) (w 0x162c2d685af141a 0x17c4f489e71336 0x148c2b287150fa2 0x1a1423d8a430e6e)) (q (w 0x965d88b668003 0x6506800116f1 0x3940b281670e5d 0x8408087c5048a) (w 0x12cc4b188bd087e 0x1bdc2d685af0572 0x266c48a86f513aa 0x3bec2e4852313ce))) (q (q (w 0x290c2b287150fa2 0x4502847b0e6e 0x3e0a000c6d713fe 0x196472240db8c72) (w 0x201c0fd8611082a 0x3962b2847b109a 0x2f72000c0011419 0x281477e869306e6)) (q (w 0x17c16982c50596 0x290c2b28f85104a 0x3bec00082a908f6 0x1a4c7e18efc8203) (w 0x356c3778625047a 0xd3450682a900be 0x3bec080897d10ce 0x290c2b280010552)))))) (q (q (q (q (q (w 0x623d8f85104a 0x4064a38a691139 0x11742c8821f098d 0x20642848653136a) (w 0x50e41187630e2a 0x1b2450e84011409 0x1ac38888750eca 0x1b40d1827d050a)) (q (w 0x7cc18280f301d2 0x12a035c99d13d2 0x1a5c7f185f315fe 0x1dac18e82f70e22) (w 0x3bf437a86cb19aa 0x374c00d834500d6 0x6e02f8895133a 0x1a5c1518eb7067d))) (q (q (w 0x2bdc502824511c6 0x198c4ea868f0286 0x335438886f50c4a 0x20944f48efd0d96) (w 0x1bcc4ff85a91f0a 0x181c502404b80be 0x62c09480671fc6 0x392c10a86f3133a)) (q (w 0x2de2033c05f03e6 0x19e03388e315ee 0x42c025806b1e46 0x1f8402f88950036) (w 0x13347c287f3109a 0xd34187839d0002 0x2cac41885a910ce 0x211c3a789630742)))) (q (q (q (w 0xb6c0808a0d08f6 0x19a00dc47b10ce 0x22547258efd042e 0x42c6fc8a0b209e) (w 0xe7442687e100be 0x2834433834d061e 0xe84595801b0aca 0x12e23d884712c6)) (q (w 0x189411f800d01c9 0x1bbc3768e4b068a 0x374c4fb8565209e 0xd34025871300be) (w 0x6c2ee8a0d10ce 0x1d3c080847b0002 0x12e22185e68037 0x1894033c6a51409))) (q (q (w 0x28b46fc86df0e42 0x4266847b109a 0x282c2e3801b0552 0x10542568c1e80d7) (w 0x21d2036c45d099a 0x134c27089b51b3e 0x133402f87bf140a 0x26d4760887481cb)) (q (w 0x133402f84d309c2 0x332420d89c481d3 0x19ac4c7904f136a 0x1bd435186750ce6) (w 0x184420a80e9140a 0x3940fd821713ee 0x26744f486f70de6 0x11ec426880700be))))) (q (q (q (q (w 0x1efa072c001099a 0x1b430881fb0dee 0x27dc01582450ca6 0x3e8c605866313fe) (w 0x201c02f82330d46 0x11ec38a8819109a 0xaa40728001099a 0x11743298b9480db)) (q (w 0x28415184c7048a 0x138434489b510ea 0x17c0368a0509a6 0x133423d87151032) (w 0x19a036c2a90002 0x1ac03686250d16 0x6c1548001099a 0x85410b80908037))) (q (q (w 0x6e00d8a0c80cf 0x8dc83180731de5 0xd1c4ea406b83da 0x117477e86f51086) (w 0x8b415284c700d6 0x13844da88750142 0x1bdc502896309a6 0x2c3c02f8a0d00de)) (q (w 0xec266847b1096 0x1ae00d897d0002 0xd3444e857b15d5 0x19d477e83b907c6) (w 0x1a8c0358a0b08f6 0x25f401d86a50c4a 0x283400084cd0036 0x44da84d3140a)))) (q (q (q (w 0x396549889c80db 0x394c03a809d11c6 0x134c50286a500da 0x1d8c02f89b50eca) (w 0xec266847b1046 0x6c4be8039128e 0x88c44e406d8002 0x2cc44fb842d138a)) (q (w 0x105441b86a5140a 0x28415284c903f6 0x201c3f0873300be 0xec266847b109a) (w 0x6c4be8039128e 0x1b4000806b1416 0xa9473884c8813b 0x3a403a80e481d3))) (q (q (w 0x28143528ef511c6 0x1b404e887509c2 0xec01c894700d6 0x4266801b12fa) (w 0x11ec02f88230ec6 0x6e07486a48003 0x292c7c38381146d 0x201dc3cf0f2a)) (q (w 0xe476e405f8df2 0xbe40da406b8882 0x6ea036cf230b82 0x1bec000409d878a) (w 0x3a6378800081cb 0x2e42080c6630ccd 0xe416990131cde 0x516204826e8287))))))) (q (q (q (q (q (q (w 0x12ca0b6c42d06ed 0x1ae4000418b8c12 0x6ce28380008333 0x76a0dacbad0001) (w 0x26f20e5c16b02d2 0x12020f9c5ab0b5a 0x226a10cc4cb00be 0x1c6438e889f00de)) (q (w 0xdcc194421f9142 0x106c26a8c0c8447 0x8de38c85e8845b 0x24ac037871d2065) (w 0x1bc439423d8fb6 0x2f7c38c871d10ee 0x31a11fc7db047a 0x8f443240c78e3a))) (q (q (w 0x8f63eb82890f2a 0x9063ca806f1345 0x1e541d683ab123d 0x87e10f879484bf) (w 0x252a130ce6d0671 0x9f63ca826f8072 0x9f4142c119043d 0x3e4c35b8562852b)) (q (w 0x18943088415052a 0xce408580010aa6 0x8143bf8733100e 0x3e044fd827d14ba) (w 0x126448f8373063e 0xb6416f82a905da 0x44c10f42958f2a 0xe40378b1b1632)))) (q (q (q (w 0x52c0c742b98f2a 0x30c03a85df16ee 0x4fc1ac8061017e 0x22fc08781170282) (w 0x22cc4cf89eb1232 0xae47648719043e 0x1d5c39987490666 0xa443be877f0f06)) (q (w 0x1bc58d82e30552 0x1863ca83090072 0x340798df70571 0x188c21986f7060e) (w 0x2cbc37885f9157e 0x1840fd8205166a 0x2c6c17182ed0512 0xe411e829500de))) (q (q (w 0xa1458d40618f2a 0x1847c987950072 0xa5403789170632 0x1e5416f82d9047a) (w 0xc1c0778cb280c3 0x1e5401c80750de2 0x55c0aa8b72817f 0x2acc7d6838b074a)) (q (w 0x80c05f82930efa 0x27ac4cf82ed03fa 0x1e5403789651232 0x8fc58c8ec9117e) (w 0xc6418480c70512 0xe40378b1b0f22 0x1c6411e82ed0f2a 0x245c17182a90dee))))) (q (q (q (q (w 0xb6411e829500de 0x186030879505be 0x40c205fc6f10605 0xc0a030c0e900c2) (w 0xc643ca80390dee 0x1843ca83e30de2 0x194c20a86be8187 0x189433189fb04ca)) (q (w 0x3e7c28288191816 0x26e443c879709da 0x1d4046807b066a 0x40c43ca8ad50226) (w 0x2a52077c27d0932 0x132c37e8481001a 0x105400086fb092e 0x1e5401c86250c22))) (q (q (w 0x81419987971492 0x2a52087c34d05da 0x1ba437e8cc902ee 0x194c22e80010d86) (w 0x1a8434f84010cc6 0xccc3cb8819021e 0x9f401c89fb040a 0xc641ba891f03ea)) (q (w 0x1fc4dc903107ee 0x3bc47381c510f2 0xd340638499043e 0x1e5403083e707c6) (w 0x1d4061823d05da 0x43e74780fc81df 0x40c4144803901de 0x3be06187950932)))) (q (q (q (w 0x2db4102810f13f5 0x40c424c827d01de 0x1e5401c83e3069a 0x184176823d0512) (w 0xec405f40618186 0xc6c3ca8039017f 0x247a077c0610187 0xb8c7e985050506)) (q (w 0x23403d89b910f2 0x43e3ca849911ce 0x3be030831b01de 0x2a7208bc71912c9) (w 0xbb4030839d0df6 0x1bc1818b19022e 0x1e5401c83b1077e 0x45e07780610636))) (q (q (w 0xf341028fcb13f5 0x12641ce837d08da 0x3fc48f413f84fa 0x4fc10283bb13f6) (w 0x9f43eb896708da 0xbb43ca80ef022e 0x31c030831b073a 0xe405f903081df)) (q (w 0x11b205fc31b0f2a 0x3f2c48f411784c2 0x4fe24c879501fe 0x3cc1c28b09022d) (w 0x1e5401c8d3112ce 0xe3c13e839d05da 0x9f409f89fb040a 0x31c05f80ef0186)))))) (q (q (q (q (q (w 0x18611e80610636 0x2fe3ca842b0931 0x1fc73d8a1513b1 0x346c37640c39372) (w 0xfdc31e40ef8d56 0x126403a807f1372 0x2acc126838881e7 0x247c07982970efa)) (q (w 0x3bc35d86c50d86 0x8141ce8061047a 0x259c30585f504fa 0x190c37d8b4d04be) (w 0x19fa08bc4992026 0x1b8448f89870c7a 0x190c36286c30d56 0x20ea0a0c5430932))) (q (q (w 0x347c3c180bb0fa6 0x8f407987e7052e 0x31a05dc8790932 0x30e6a088790186) (w 0x7bc68f843503d5 0x144c05d891f0186 0x155c29683f909fa 0x45c0a086ed0d76)) (q (w 0x1845a686fb2026 0x17d413e82050932 0xf7405f825f0c16 0x71443c81c307b6) (w 0x3242061c0010f2a 0x1ccc14b833700ea 0x45e3d187a1158a 0x42c03a8b6f066d)))) (q (q (q (w 0xe240a581b90376 0x8141f4834d022e 0x2fc12f89670186 0x8f413e8795073a) (w 0x3bc6218052822f 0x3e2c35d86430df6 0x247c19383b70a92 0x408b83d904f6)) (q (w 0x1e5424c80610186 0x2fc12f860b0bea 0x18e42a4813e80a7 0x14e24c805313f6) (w 0x18e407e85530bf1 0x154c00040c38072 0x14b4075810681df 0x1b147c582230d76))) (q (q (w 0x3b2406185f50002 0x1264030828906e6 0x3222075c0530f2a 0x46419b87990fc6) (w 0x13f405d85071f26 0x18435d86fb07f2 0x1863ca82d904fa 0xd34371821f0002)) (q (w 0x81416c905107c6 0x19142fa89fb123e 0x9f424c86050c72 0x2ee07580530f2a) (w 0x41e0638b610ca1 0x4647c986ab0abd 0xa5a08bc27d0216 0xcdc3cb8ac501e6))))) (q (q (q (q (w 0x18436186e5022e 0xf8c43c834d043e 0x247c0fa82d920a2 0x182c10280bf0bea) (w 0x1e5413e8499047a 0x18600080eb00a6 0x10542098c830aa1 0x2fe0fd86211802)) (q (w 0x4643cd87e1066e 0xd3410f881b102e 0xfc41f18f93020e 0x67474686a50bda) (w 0x27ec07e8c970806 0xa2401c800100c2 0x1e5413e8499047a 0x14e05d80eb00a6))) (q (q (w 0x54443c81c71181 0x44c53388f900f6 0xf9c1f1834d043e 0x8f44b3827d0f2a) (w 0x9f4102805311ce 0x28a2030c0010dfa 0x205dc21f0226 0x1ec05d40eb8d8a)) (q (w 0x18415482e310f2 0x239c13e8795040a 0x2fc7a7406180a6 0x205c1a6879b0fc2) (w 0x3e4c334845b1036 0xfc4331819d0ca2 0x1a7c35285ed0bf2 0x325c0618403119e)))) (q (q (q (w 0x1e5401c863901fa 0x8140878a668177 0x126405d89fb00c2 0x44c144823d018e) (w 0x14c473827d043e 0x54455a8a82817f 0xeac1db89671182 0x2fc1ce827d0f2a)) (q (w 0x2ec4fd8061043e 0x126413e805311ce 0x3a4144823d018e 0x40c2029c0e92062) (w 0x17c029406181d2 0x2ee3808b8a80a7 0x247a05fc6c30001 0x3ce3ca837506e6))) (q (q (w 0x40c2083c0e90931 0x1e5402987db05a6 0x3f2c015410f81d2 0xfa41f388351692) (w 0x3a3408387950072 0x14c3ed8061021e 0x3cc35480b6822f 0x2d4478d8a8d0dd2)) (q (w 0xfc460584f508a2 0x2de08380e90c72 0xac6ed80bb1cb5 0x7140db8aef016e) (w 0xa8c08b88e70386 0x1f6c01c810f00c2 0x41c074879500a6 0x7b41ba866e816f)))))))) (q (q (q (q (q (q (q (w 0x3a401c8b530056 0x14c3ed82d3020e 0xf41f140bb8f2a 0x1d7c3998337069a) (w 0x2ec10f8113035e 0xa7c0fd80b7020e 0x1f6c16982a300ea 0x269413e879500a6)) (q (w 0xf6074903101d2 0x28ca05bcf8b0001 0x2d2205dc2010412 0x41c1f483e704ee) (w 0x1e541698e8d007a 0x11aa08bc0530fb6 0x1bec35d89d909fa 0x41c582ed0176))) (q (q (w 0x23e43ae8ab3161e 0x27bc12082450356 0x31c128896704ce 0x27ec34f86e3069a) (w 0xb4c13c8a990bea 0x2c1c10f811304aa 0x14c3ed803d04ee 0x41c030827d0f2a)) (q (w 0x3944ec40bb81d2 0x259c05d8163027f 0x3a402987db04a2 0xc9c48f40bb807a) (w 0x3cc1f186ed166e 0x184169810701d2 0x5063ca80530fb6 0x5020a8c25b04bd)))) (q (q (q (w 0x3a40a840bb8176 0x1f6c3ca82d3007a 0x5020a8c10700a6 0x29d20a0c03d04ee) (w 0x269435c8b931c4e 0xe400080bb11ce 0x15454c80e901e6 0x5043d58b0706e6)) (q (w 0x14c3ed82d3007a 0x55608380610f2a 0x32242e88463006d 0x1fcc3aa8ad70fd2) (w 0x417c08c85e30ffa 0x350448e81551f26 0x133400086fb13b2 0x9543518967018e))) (q (q (w 0x3cc02a826704a2 0x2c1c3d5834d06e6 0x87c46088790282 0x2ec47381c3038a) (w 0x45c12089ef04fa 0x1f6c3ca806105a6 0xf408380e900a6 0x9e47348b06806f)) (q (w 0x14c3ed879504ee 0xde01b803d020e 0x116c0a886f902bd 0x269401b80f307c6) (w 0x1e5402987db0072 0x3a4818810701d2 0x3cc0af403d821e 0xb4c01b819d0dfa))))) (q (q (q (q (w 0xf481889a50df2 0x1e5402987db0072 0xde000810701d2 0x201ec1731045) (w 0x23401e40538766 0x1564dc803d806e 0x3c8c2e082f90535 0x23601b835080c3)) (q (w 0x205dc0e91371 0xbe400040c78a1e 0x41e35d800081e7 0xf5a087c6b30001) (w 0xdc2f44117806e 0x54601b85e48283 0x1b7a0aac0370db9 0x142c0004157806e))) (q (q (w 0x5ce286800082bf 0x20bbc5130001 0xdc348418f8d6e 0x71e01b868e8373) (w 0x1a4a100c2ff0001 0xdc5114209806e 0x88e01b8a2a843f 0x1fe211ec0371061)) (q (w 0xdc51b423f806e 0x94601b8c128483 0x212ac037109d 0xdc7c2425b950a) (w 0x98601b8fa884bf 0x212a132c0371099 0xdc4114267806e 0xa0e01b871484fb)))) (q (q (q (w 0x2912142cc770001 0xdc5254295806e 0xae601b8d7e8537 0x290a15ec5e10001) (w 0xdc2c342c5806e 0xb6e01b87368597 0x211a16fc0371eb1 0xdc55342e5806e)) (q (w 0xbde01b8aaa85d7 0x180217cc037155d 0xdc5af42ff806e 0xc1601b84848607) (w 0x3f22183c0371561 0xdc06a4309806e 0x53601b814c81ab 0x2baa18bc03715d1))) (q (q (w 0xdc35a4319806e 0x3ee01b80fa8637 0x1e218ec03715ed 0x10640004079806e) (w 0xc8e01b8780863f 0x2eaa193c0370f61 0xdc4334329806e 0xce601b8c1a865b)) (q (w 0x2312022c0370089 0xdc2b8433f806e 0xd1e01b8508868b 0x1e120a4c0370291) (w 0xdc0cb4351806e 0x10601b8040832f 0x217dc2fb0001 0xdc34042f585ea)))))) (q (q (q (q (q (w 0x5fe01b817e86b3 0x217ec2fd0001 0xdc1c94195832a 0xd7601b8f8686b7) (w 0x90a1b0c0371869 0xdc07b4243806e 0x5d60ba800081ef 0x21b4c03706d1)) (q (w 0xdc0c04185830a 0xdce01b84a88303 0x91a062c0370189 0x2fc40004247806e) (w 0x6760ce800086eb 0x2113c2270001 0xdc0d243779d46 0x38601b80e0834b))) (q (q (w 0x2059c0370165 0xdc202406d80da 0x62e01b818a8703 0x201bc0370459) (w 0x26444b0400180c2 0x8b610b837680c3 0x2d8a1c4c7d10505 0xd541ae41ed83da)) (q (w 0xe3e6f488ec871b 0xb1e16682c7001d 0x1ff2166c16b15fd 0x28d40a882a9024e) (w 0xffc02e8aee824f 0x2e421c9c0af177e 0xe41698e491b42 0x40c0d143a5800a)))) (q (q (q (w 0x280c1a389b88207 0x196c07482450cc6 0xd1e07280e913b2 0xbf21d5c0e913b1) (w 0x98a17dc2fb0bea 0x2dac27287930fae 0x3a41a382790cb6 0x19f42508c92875b)) (q (w 0x9e41a383ad1cca 0x1d45b442798cb6 0xeb626e8f14868f 0x5021d8c4bb0479) (w 0x9ec1e343b38fe6 0xede03f8a6e84f7 0xc0a1ddc39d07a9 0x94c7ba43bd869a))) (q (q (w 0x24f412188c884a7 0x181463843c19266 0x53445d43c58816 0x180c1e2414d92c2) (w 0xf1e03f8338878b 0x14ea1e4c7dd0605 0xf141b8836b1e62 0xf161ab8e6286d7)) (q (w 0xf2e4a589371141 0x2421e6cdd91301 0x15ac39043d38032 0xeb416d43d786ae) (w 0x7c4074891e87b3 0x1fd20f8c1f703ea 0x5160f8814514b2 0x87a0fac0e911cd))))) (q (q (q (q (w 0x7de0fa810b00ea 0xa7c1a682a90445 0x7dc265429f9fc6 0x11640b187ea83ef) (w 0x11e43eb886b10c2 0x87a1edc45d002e 0x7d427e83db00f6 0x155c5c4810b01e2)) (q (w 0x2c3c387407b83ee 0x73422243db8072 0xf6c27e859b02a6 0xe741cd83ab0072) (w 0x1f5c01c80f682a7 0xa9c1a0805102a6 0x17402d82a30552 0x2e241fc8cd108f2))) (q (q (w 0x1ec3ed80f10aae 0x42c0fa81f708ba 0x23d414f80b080f7 0x1d402b8d7303b6) (w 0x3c41fc810b00f6 0x155c5c481f50072 0x126c200407b83ee 0xadc3f886a30366)) (q (w 0x12f467b82230552 0x2c60f883f900ea 0xfe426481b314ad 0xdec05881f101ef) (w 0x42c0f388f503d6 0x7d401c80f107f2 0x1ec0fb85571712 0x25c07b40b1869a)))) (q (q (q (w 0x7c4058807b80f6 0x3f8c0f8807a8163 0xfe42ab8b890162 0x29e42a7407b81e2) (w 0x247c982650fc2 0x3c427e810b0272 0x118413e407b80f6 0x42c7c984fd082a)) (q (w 0x1ee03d80b18ab6 0xa401885a10995 0x3de03d80f1027a 0x86209cca3b141d) (w 0x4f40148031000a 0x3dc28b840d00f6 0x3a455b402981e2 0x4f6063802881ef))) (q (q (w 0x3c403d8005026d 0x87c03a8c4680f7 0x7c468f812282a7 0x156c085815283b7) (w 0x1ec0fa805f027a 0x4140c040298052 0x3e4a03dc8e1119a 0x323a082c0290266)) (q (w 0x2bbc1528253042e 0x39428b413d815e 0x1034626884482a7 0x6ec09e81530812) (w 0x334412e87d70676 0x4bc07883f9015e 0x1020f5c0290266 0x274a0fbc7b51546))))))) (q (q (q (q (q (q (w 0x26042ed8ba1029a 0x57c07483cd03ee 0x13343ed810509fa 0xfe452b81330fae) (w 0x7ac01480390ffe 0x2b5c1d9414d83e2 0x5345ad815282bf 0x536014813301e2)) (q (w 0xa4799856d0589 0x13340a681f7820a 0x504573854c829b 0x187c1dd800a8433) (w 0x5446a08ceb0346 0x1f9456b87b70fe6 0x14cc074905f0a9a 0x105428b8bb300a2))) (q (q (w 0x132407a8bc1098e 0x41401c84fd0216 0x3c409980a50fb6 0x2e0f58029029a) (w 0x33c06981c100e5 0x27c26484c7089e 0xb9c0fb84e1002e 0x2c0f481e70fe2)) (q (w 0x3c41fc81eb029a 0x2e014812f0072 0x61a039c34d0685 0x5c0c680d30382) (w 0x398c18181470552 0x1d543f98151022e 0x15343f28ad70f6e 0x42c20a844f0982)))) (q (q (q (w 0xffc3ed81e709fa 0x370403981050ada 0x3ccc099821107f2 0x3c4014812f1ae6) (w 0x51e18d8016819f 0xffc3ed80cf1842 0x8441fc8dc100e6 0xa40978d730266)) (q (w 0xf242a640cf81e2 0x130c04f8415002e 0x13f408580cf098e 0x4142b683ff0fb6) (w 0x8441fc8dc100e6 0x4bc6b98f330266 0xc0a067c0f10052 0x50400b87fd0f6e))) (q (q (w 0x1cc06784cd09da 0x8446e087db0ada 0xfe41ff8d731e66 0xa4099812f01e2) (w 0x29e200bc00b020a 0x347c0a0852d02b6 0xe41fc84ab099a 0x417c2a6407383e2)) (q (w 0x1cc264841501d2 0x1ebc3da8ad71546 0x37ba067c0a509fa 0x2ecc0dd80510a66) (w 0x3d45e084c70a2e 0x38bc2a7414d814a 0x7c41a684fd0e16 0x1cc29687f315ae))))) (q (q (q (q (w 0xe740a68d1f09ca 0xad4067811707aa 0x7c401c83f90172 0x1fcc56b854e80e7) (w 0x133427689c10282 0x33ac43c40cf89fa 0x2b5c3f981511a82 0x10e462a8e2f0a9a)) (q (w 0x105407484090a62 0x2f042648c430a2e 0x13f408580cf01ea 0x2c082813301e2) (w 0x33e0148017014a 0x11e42fa82fd00f1 0x29e207ac4cb163e 0x1054591821918aa))) (q (q (w 0x2114266869b01ea 0x54c204852d0a62 0xff4303813d03f2 0x42c03987db04ba) (w 0x2c082812f09fa 0x4cc00b87d7014a 0x7c406780f10052 0x6cc0a2400b80d6)) (q (w 0x1ce266815e802f 0x4ec53c81230a9e 0x3c427e810b1f26 0x15c0a340cf8016) (w 0x36642648c210fb6 0x3d40d98d1e81eb 0x3c41fc81310ab6 0x120207ac1f10052)))) (q (q (q (w 0xc424b81058b42 0x3d409d828d0156 0x3d6005802901e2 0x76c24b852d0e15) (w 0xfe409d80ab0062 0x7c4005802901e2 0x23b41aa8880827b 0x155c2ad86ed0192)) (q (w 0xd343b7813d0262 0x2c01480f101ea 0x156c00b8c588193 0x5e064802907f2) (w 0x15b464480730245 0x24d400b8f930276 0x3c427e80c9110e 0x36b200bc05f0016))) (q (q (w 0x23b43e387db040a 0x3164327890307fe 0x3c41fc810b0fe2 0x155c01481310016) (w 0x3a41e5898080e7 0x24a44bb40c98216 0x32410289ed112e 0x1ebc13287331b22)) (q (w 0x36343ed40c984be 0x294098800b0192 0x1dc2064c02900e6 0x2b742298393189a) (w 0x3240b6810f19de 0x4c400580f107f2 0x17401480730aae 0x5c039805b08ea)))))) (q (q (q (q (q (w 0x7c4296855480b7 0x16c146810480e7 0x11c428b40c98016 0x215c06740f5881a) (w 0x145c0da84090a62 0x3d4064847700e6 0x4ec01780ab0062 0xa4078801700b6)) (q (w 0x17c08240178016 0x2c078828d01ea 0xbe26682da8017 0x156c01481b70992) (w 0x4c40788ab68063 0x3504018405b8052 0x3a402d8d2d0386 0x5c00580c70ab6))) (q (q (w 0x3a4501400b8052 0xc607880f6802f 0x2c05880a50995 0x2f54018405b8052) (w 0x2c4005802900b6 0xa605282e08017 0xc602f85f5020d 0x104a02dc1f109d5)) (q (w 0x7c4009407383e2 0x3e0f8800e8027 0x3322058c1f11a41 0x7c42d140c983e2) (w 0x3c60f88c6a819f 0x294207ac1f10e75 0x7c468f410583e2 0x43e0f88af4820f)))) (q (q (q (w 0x104209dc1f113c1 0x7c40fc413d83e2 0x51e0f88274828b 0x3c1a0a6c1f10cd5) (w 0x7c41ca415383e2 0x57e0f8819e82b7 0x1b205ac1f10169 0x7c4163406d83e2)) (q (w 0xe740a5836882db 0xfa411a810e830f 0x43e0e180cd177a 0x1bc72d80db0441) (w 0x8a413140db8072 0x2c756418d8546 0x6d6064819f98ca 0x2b407841b79a2e))) (q (q (w 0x79e07489a283b7 0x6ba0f4c05f02e9 0x1edc52d81171146 0x20c0b081ac835f) (w 0x79c086814e82c3 0x53e0e081bc821b 0x25820f5c2c10659 0x2640df41f1862a)) (q (w 0x12d43e683b28133 0x4c40958ab683ef 0x7e605580f08263 0x84e0e08de10425) (w 0x50209dc2770275 0x86612f87f3043a 0x1045d084e11381 0x87612f87f30432))))) (q (q (q (q (w 0xe9c2d781e707b1 0x3112110c2bb057e 0x88e0f385ad0b56 0x105421682551f25) (w 0x1c2e68df48453 0x9560948169001a 0x83c12ec7ff156d 0x4541ae42758b9a)) (q (w 0x9de12f87af0bb6 0xa364d983eb0301 0x79c04580850e45 0x22e1bf81f0810b) (w 0x2be44e98a630b31 0x11c021814f00c2 0x22c191801d0e46 0x2c3c1b989f5013e))) (q (q (w 0xcdc08580df04ce 0xc2c6bc89ed022a 0x9dc13287330d06 0xa2438d89e3079e) (w 0x79c4888a07128a 0xa5c02481ac80c3 0x18403d8f8f1f42 0x37c1858d791b02)) (q (w 0x2b143b18683066e 0x9f413b871b0e66 0xa244f682650506 0x281c4a2891113c6) (w 0x1260f383cf022a 0x25c04d81770fe1 0x42c7c98c1901ea 0x1d8c4a2821f1a06)))) (q (q (q (w 0xc2c395406184fa 0x20419b83331f1e 0x2edc1588061051e 0x9dc38d87330556) (w 0x251448889e304ca 0x1241e78115140e 0x3a4504404983ce 0x8c5ff820a80c3)) (q (w 0x184c630862b03a2 0x200440785f10c1a 0x106c3e287c30ef2 0x8e0f3845f08ca) (w 0x50203dc56b046d 0x3e3c0f9408b8ada 0x8f43b184d102c2 0x25e0f3827d058a))) (q (q (w 0x17740f9843f0315 0x2b640d5414f83ce 0x366c5df418b866a 0x82e1ce838483e3) (w 0x88a11bc1c11ee5 0x1fcc0aa8151061a 0x1d7c3ad843d145a 0x21042ec82511846)) (q (w 0x278c08a828f824a 0x88a14bca07128a 0x55c0a8830d0886 0x1d6c51687f302aa) (w 0x6ac128818b0ebe 0xe0f380028317 0x26f20d5c1e70e5d 0x79c3e2429f83ce))))))))) (q (q (q (q (q (q (q (q (w 0xb1e0f3876c8563 0x1c9a170c1e70e45 0x79c51f42e783ce 0xb2e0f382ca861b) (w 0x3e8218ac1e70c5d 0x79c7c7433383ce 0xcee0f38a32866b 0x3521a1c1e7202d)) (q (w 0x79c5b340d583ce 0x1160f3804486e7 0x5221bdc1e70e11 0x79c733414983ce) (w 0xe160f383ac86ff 0x91a0c8c1e70321 0x79c0f9424783ce 0x960f3802483e7))) (q (q (w 0x29c47080490fb5 0x5dc0d987f1030a 0x79e2d380f51832 0x30a038c0711b11) (w 0xe41c3406f80de 0xe1e01c86c68187 0x272193c37d064d 0xe0c149409d801a)) (q (w 0x1edc56d81ad07aa 0xdf61da82610ec6 0x233442c82b50471 0x7b45c542398fb6) (w 0xe0e27e8cac83db 0x27ec58884331a85 0x95c03f81f68727 0x9d402f88791cf6)))) (q (q (q (w 0x2e0c3ed41f79372 0x1594266823e872b 0x247c13f855f0d3a 0xdc412b8a8b031e) (w 0xebc07288050696 0x89c0ad89b9026a 0x2434283930c16 0x56e0198415134a)) (q (w 0xd2c373818f0abd 0x4d4019815b075e 0x35040fb88e682b7 0x1fb44ec8e11012a) (w 0x9f42b284fd018e 0x280c0ad85610ac6 0x26e409a80391302 0x31e3eb89670012))) (q (q (w 0x8545c1818f00e1 0x17c06387db1bd6 0x342038c0050fae 0x2e0c13080a914b6) (w 0x85400287d70722 0x239c48981b0818f 0x1fc149415b93b2 0x9d4460418f856a)) (q (w 0x259c4ec815b06b6 0x98456d818f10f2 0x219407280391302 0x1c44e489b90fae) (w 0x31c3ed80091406 0x2f82038c0711392 0x417c01b40c7842e 0x228408c80379392))))) (q (q (q (q (w 0xe242eb41199392 0x272426a80b90b2e 0xa9c05a82a482b7 0x5e40be8ab7042a) (w 0x8a05ac9a5037e 0xb1452485690ace 0x2d44ec82830702 0x175c49087db00ea)) (q (w 0x27bc08583890b96 0x252c4e4841b09aa 0x8e01b815b0232 0xde10b80a11b29) (w 0x2d609481e900a5 0xa941a4823b0289 0x3c609a80f08233 0xffa0a2c0f51f25))) (q (q (w 0x111c118415b9bfa 0xf5408b85cf061e 0x374a0bec7af0fe6 0xcd40f940d781ae) (w 0x1d8c551816110ba 0x6aa0c7c91d13de 0x87c14d808902ba 0x23ac49f8247021a)) (q (w 0x43613e876302c2 0x8240dc827302f9 0x6e658f87da8363 0x8421f82e103e5) (w 0x5742c88921096a 0xb9c3a6402182c2 0x5845398a270112 0x25c2b9829e82bb)))) (q (q (q (w 0x9f43b18161066a 0x7ce1718386837f 0x21e43ff868d156d 0xe5c3ed41f79bc2) (w 0x7de07481f6844f 0x51a118c0e51a81 0x51e15282a70476 0x1f6a11dc565033d)) (q (w 0x2fc018423f969e 0xac213ac1b3048f 0x2e40fb427f8e62 0x378455b41f78382) (w 0x158408285628507 0x3dbc2188490820b 0xca40df4293800a 0xd2e12f87f3063a))) (q (q (w 0x16b401081bf0535 0x15dc19287630fa6 0x26c441684d304fa 0xc964fe89df121a) (w 0xc621c3c1250639 0x2721c4c2c51fc2 0x16e0e1805b02d6 0xc3204ec22b17dd)) (q (w 0x1f6a0b5c11d0a8e 0xe8431a422b8592 0xc361d083d48593 0x1d7c0c58a2d05fd) (w 0x302a0c5ca2702c6 0x1f6a1c8c4cd0552 0xaa41c442338466 0xe4e26e82c48713)))))) (q (q (q (q (q (w 0xa3a1cbc1471ba5 0x3544a4428f86ae 0x1dd206ac941127e 0x5ac1bd424d849a) (w 0xbfc4f5416b8fa6 0x85c06b839685ff 0x229c0a4893c81af 0xe5e49f88eb1266)) (q (w 0xe6e16d84af0b31 0x6b4085807501ad 0xe9e13e87630536 0x2594499885d037d) (w 0x9f4551832912b2 0x25c19a814e837f 0x27ac4a48a01029f 0xca613e876302c2))) (q (q (w 0xe6c507818f1295 0x9f43b181ad0536 0x119405982e0831f 0x58449f8943053e) (w 0x63a170c27d0ec6 0x1c3c5878913074e 0x244c01e439b81d2 0xeac074839b0fb6)) (q (w 0x8ee11d8f928737 0x1e3a1d6c7df0991 0xc2c179c2f30666 0xece0ec8abe875f) (w 0x5be21d84ed02dd 0xe6e074839b1371 0x38e05380e31649 0x2b8c724820103b9)))) (q (q (q (w 0x6bc08b810b0552 0x77a0eec2170f6e 0x38e00c8c4b01c6 0x117403a838318bd) (w 0x2af42648407081a 0x9421c1c42d1236 0x41c0d98c190216 0x15940b18383099a)) (q (w 0x377c1cd805f033e 0xb1c0f0863284a3 0x16ac2d684df0446 0x5540ab815100f6) (w 0x5564f78a0f0272 0x77443c87fd107e 0x64036806b069a 0x3e4c342860b006e))) (q (q (w 0x2cc1d78368806f 0x11740b1891d06c2 0x400443c84ed098e 0x182c19582ad00ea) (w 0xdc3ed8a031302 0xe6c02f8ddf04a2 0x312c0b7403781d2 0x69c01b83fb07ea)) (q (w 0xa3c4a540378736 0x58c50789ef0272 0xdc7c980e91302 0x3a44d282511bbe) (w 0x7ec03a8b7a806f 0x38a0abc6230992 0xeaa071c42d032a 0xe9c3ed4037806e))))) (q (q (q (q (w 0x93c23780b282df 0x5be01e816e832b 0x25e1a58577012d 0x7762b2819f08fd) (w 0x15942b5819f1f25 0x1c82111c72103c3 0x9460ee89650222 0x5bc4a280970639)) (q (w 0x278c48889611366 0xdc4458a0713a6 0x134c0be8208812f 0x35e06b87da82fb) (w 0x2594147c16302dd 0x1f4c01042ad936e 0x9f441682db14b6 0x23bc269816f04c2))) (q (q (w 0xcca010c28f12b2 0x7943b987c1032a 0x2041af83630742 0x2b6c0c08adf056e) (w 0xe9c13083050fb6 0x23ec4a980930486 0x69c15680211356 0x20b2010c32b0c16)) (q (w 0x8601089a91b6a 0x9042b9830b0441 0x20b40df871b06ba 0x24cc4b288ef12b2) (w 0x17c19441118222 0x254192416f9232 0x157c0eb84fd05c2 0x21741c08f9300be)))) (q (q (q (w 0x382c2b2852302de 0x58c269882d060a 0xc7408582430112 0x9f43f6825f0fe6) (w 0x84088870f102a 0xdfa04ac037012e 0x140c3f689b108d6 0x7ac00e805f0236)) (q (w 0x90c18e830504fa 0x15cc4a988fb1356 0xfac1eb87210aee 0x24c4db8939051a) (w 0x25c01081a7012a 0x10542434095806e 0x42c1d185611312 0x15942bb85731f26))) (q (q (w 0xb6c01d835d0fa6 0x255c13e882d07ae 0x275c49e88b906ae 0xdc01080951352) (w 0x74c1c54021812e 0xbfc1d6878b09fe 0x1ec2b584cd09ba 0x1fcc1308739060a)) (q (w 0x194203dc25f1072 0x1cc434385ef04d2 0xac4165871f0f72 0x1edc41c8815053e) (w 0xd8c26c84dd0b56 0x98412f870f06be 0x257c39082c5047a 0x2564477896503ba))))))) (q (q (q (q (q (q (w 0x83204ac60b12a2 0xbdc04e83a1073e 0x1c7c413862d056e 0x2b6c39c87db125e) (w 0x280413083a70f6e 0xcac30589eb1342 0x47403d409782c6 0x1d408580f51f26)) (q (w 0xc741af83630742 0xadc1be80870102 0xe9c3ed818115be 0x17c04a8163012e) (w 0x84195803700c2 0x17f42ff81c680f7 0x1ee03d83aa810f 0x3d40f8800d026d))) (q (q (w 0x1c8204ac0a10526 0x9444b0409795ca 0x27603d8021006e 0x2d5408580ad03cd) (w 0x10b42b280950316 0x251450381a7033e 0xa5a024c0490fb6 0x4540248f9307be)) (q (w 0x17c03d8021006e 0x512024c09d02c6 0xc7403a810b024a 0x2b64a480958486) (w 0x67c2b281930e41 0xac410380448223 0xc142d584dd023a 0x250c17c8381063a)))) (q (q (q (w 0xd7c1b1893f11d6 0x25a022c16306ae 0x4447c98045070e 0x1ec0108049015a) (w 0x3d2022c09d00be 0x42c7fa886b0142 0x2b4c01d81eb0fb6 0x275c4e9893d06ae)) (q (w 0x8403d804512ae 0xde0358021806e 0xe6c01b80951269 0x860108971129a) (w 0x252a01bc2a90541 0x20940be403b8e36 0x2e0a022c7af061a 0x82024cb2500ba))) (q (q (w 0x2294488402181ca 0xd5c507407b83a2 0x25e0788090812b 0xfc22e80b306fd) (w 0x12ac1448c470996 0x58c0c7409d80ea 0x21e2056c27d0fda 0xf4c3ed40238046)) (q (w 0x92c13886508223 0x82413980d8822b 0xd7c1b183d11132 0x36656f81810c4e) (w 0xd2208dc0e91225 0x39408d411d80ce 0xd240798146826f 0x3ce09a82151bd6))))) (q (q (q (q (w 0x19b454b844d0ccd 0xcb401b8294826b 0x19c6f5834d05da 0xd6201bc091023a) (w 0xfc2c24067869a 0x2741bf87251646 0x1d425582890032 0x1f6c04b8054807f)) (q (w 0xde14d810b006e 0x69c01b80d11f25 0x1d8c4ec824300ea 0x4dc6ef817104fa) (w 0x2282010c0e90042 0x844a580378226 0x39409b80e90536 0x6600c87da8043))) (q (q (w 0x2f42033c06706b9 0xafc08b40218042 0x1e3414a409d86a6 0x2cc1cf82450006) (w 0xb5412b80670546 0x20c2cb87db00be 0x90c02a801d00ea 0x69c4dc891d063a)) (q (w 0x377c0b180e90656 0x14e09680528007 0x20b2001c0030755 0x134c13e831d02d6) (w 0x16b450489ef123a 0x940ae405585f2 0xc7441680b30ec6 0x16b4041808904fa)))) (q (q (q (w 0x2474269870518d2 0x58c12b8a0913de 0x377c19580e90a86 0x1544dc40678176) (w 0x377c0338f9301d2 0xe1d5800300be 0x53a02ac2790d45 0x27bc48e806502c2)) (q (w 0x1fb4501894b1372 0x3a413e831d0ec6 0x17c1d58ddf034e 0xb92001c0e50006) (w 0x19612f88250362 0x21ac4b4906320ed 0x2e43ed8a27050e 0x9f43b183270d9a))) (q (q (w 0x19e0748ddf006e 0x2762041c11b0535 0x2ec01c80e9015a 0x6fc4a9408980ce) (w 0x20c04488ef12ae 0x220a033c0670072 0x19c49e8939021a 0xeca033c0e50072)) (q (w 0xd1c162408383be 0x86a044c229043e 0xfdc305819f0afe 0x34601c8d90815b) (w 0x1f6a086c0e506dd 0x24140ed848912e6 0x5dc22e80570486 0x306400b8abd00ea)))))) (q (q (q (q (q (w 0x42c02f84cd01ea 0x99c04482c5102a 0x67c2b280e501a2 0xd140d5880280af) (w 0x99c40a824f09d2 0x22440b1844a81eb 0x49414d80890ada 0x39406880671f26)) (q (w 0x15e6ef806700ae 0xf82033cc97036d 0x226154828b0416 0xcea08ac5ef0229) (w 0xcda08dc2b3055e 0x109410282a91ea2 0x17f42fd860e823b 0x99440389fb0236))) (q (q (w 0x204504824f05ee 0xd840d681210662 0x9f43b189130536 0x5c02b80d101d2) (w 0x220a08dc0e50fb6 0x217c50e8077004a 0x7413783bf12d2 0xf0418e83050fe6)) (q (w 0x46c0d3825f072e 0x24f44a288eb127e 0x9601c80e506de 0xa6a03bc0e51225) (w 0x9401bc077006e 0xe4a012c05f01d2 0x39402640778aee 0x3a41d2404d8072)))) (q (q (q (w 0xd34583882904c6 0xa8c15281fb066e 0x994399821f00ea 0x58c026805705a6) (w 0x1b9c4d3404d804a 0x36847298b071c4e 0x9e4183869f073a 0x1d415182a5048a)) (q (w 0x1d8c09281ad1f26 0xb4c01c827d0536 0x136012804d00ae 0x342086c0390219) (w 0xc8c4e7404d809a 0x116208dc1a901ca 0x93c0b1811b01ca 0x1f6c02b827d0ec6))) (q (q (w 0xa6c08988548243 0x9f43b18121178a 0x39404941138fb6 0x9f43b18afb034e) (w 0x15c12781630236 0x141433181a48127 0x58c08d809309da 0x24e1718057049e)) (q (w 0x41208dc1490751 0x273c4d48611082a 0xb0c0f1822f0236 0x3943c387a904da) (w 0x1d4040833505ee 0xbbc198810b1f26 0xa6c42081ad03aa 0x24c1b0803d06d2))))) (q (q (q (q (w 0x1d8c40381130172 0x1a141e7827d04ca 0xf63ed824f00ae 0xbcc0d64057821a) (w 0xa6c3b180df0616 0x20613e836106d2 0x1f6c01e88eb00ae 0x9401c8017009a)) (q (w 0x3d92012cddf00be 0xb9c3a2403d953e 0x15e00e804d811e 0x944658b750375) (w 0x52c6788e4e811f 0xb440c64093804a 0x37402b40df8142 0x30e419b40438086))) (q (q (w 0x109419182a90086 0xf43ed824f040a 0x2b6c46e80e50b86 0x2e404782610f36) (w 0x24c46f88c30956 0x15e0a58cf1004a 0x1ce4120834d0111 0x1a2416d408984c2)) (q (w 0x3d42f785911c3e 0x20043c4826d0586 0x80c19883431f5a 0x10c4638b7b044a) (w 0x1ce456d84ab079e 0x230c133881504c2 0x594305802511be 0x452021c7db02ce)))) (q (q (q (w 0x2241a1833b1002 0x231c5bd82250406 0x99c40a826115b6 0x59c01288c311b2) (w 0x2a841f040898fb6 0xa4419b82a9069a 0x10c044804d0406 0x59c01e87db049e)) (q (w 0x39446b85c302ca 0x24c46f80570c16 0x9843cd8adb079e 0x230c25580b9011e) (w 0xf6012814b19e2 0x3d9411a83210279 0x1f6c11380a101be 0x15e01281f48087))) (q (q (w 0xb5c4ad83b912cd 0x2266d183e505ba 0x2ae45e08dcb005d 0x8144ae829311e2) (w 0x255c044834d066e 0x27c02182610f36 0x162467880ed0216 0x17bc1358ce88113)) (q (w 0x11c1a286530bf6 0xbdc00f804d03fa 0x3d4c08e82a914ee 0x75417782f1073a) (w 0x224127836106d2 0x10c02b85890216 0x2b6c255802501ca 0x205413087390f36)))))))) (q (q (q (q (q (q (w 0x5c01e80b904ce 0x65c11d401f80be 0xf613e8aa3047a 0x2bc273815b1b89) (w 0x2f419140439536 0x27ea023c24f084a 0x4e410c404d840a 0xf0c02c80428113)) (q (w 0xd3480a40599536 0xaa403a83e9037a 0x8144b3842516f6 0xe402c87db13f6) (w 0x5c130879b15b6 0x2f046a0802e80b3 0xa654d80430052 0x34b42b1812b0105))) (q (q (w 0x7bc56e81850a5a 0xbe01c819f085a 0x1b4c4e684a71209 0x35042668501019a) (w 0x10e4eb803d0702 0x154443c832f02a9 0x7ec311841514f2 0x20e413e8aa30fc6)) (q (w 0x10c342860b04be 0x20e7c9808901fe 0xaa40dd818707cd 0x2b6c5bd82f700ea) (w 0xd82047c24f04c2 0x16442c6815518c6 0xd1453c823d10f2 0x10c04780830bda)))) (q (q (q (w 0x3e4c044868501fe 0xa43ed824f005e 0x20e413e8aa30fc6 0x259c305801704be) (w 0x39402b805f00b2 0x3e4a021c0e9003e 0x14440af4083843a 0x20c03788350c72)) (q (w 0x1640218029005e 0x39402b805f01d2 0x20b200fc0d1003e 0xa0c6a040298ad6) (w 0x15ac4168a08805f 0x57a021c9b9141e 0x20d431c85111cd6 0xb4c6ed83e880b3))) (q (q (w 0x4ec1f3406f8072 0x1be169806f177a 0x3504044c1f7062d 0x282413e8aa31c16) (w 0x239c0218f931372 0x944734043804a 0xbc0168298804b 0xb6c2b2885b00b6)) (q (w 0x3e340fb8c8b058a 0x35047058a08805b 0x403a017c27d1546 0x322c26989cb1086) (w 0x3e340168f930082 0x9f455189b9005e 0x7c0728043004a 0x410c1d8402d81d2))))) (q (q (q (q (w 0x2240f983168087 0x16e012827d1546 0xda40e4858f1591 0xde43ed836d011e) (w 0x8f41ce8321021e 0x326c17185b9099a 0x26e418b804114f2 0x9f43f18aa312ce)) (q (w 0x2267c980170072 0x2246a081390479 0x16e074802500b6 0x1f6c4b3804d011d) (w 0x16c41a805900de 0xb4074802501ca 0x364400f805f002e 0x3a44d2401f8072))) (q (q (w 0x287a00fc01f005b 0x4fa026c565033e 0x282446087cb05d6 0x3a401281c50386) (w 0x2bc0344025803e 0x2bba02dc7db00b3 0x2bc00d406985a6 0x21da00dc03905a6)) (q (w 0x11c52e88b30712 0x98456d82c5049e 0x7b42db864880df 0x22616980af0286) (w 0xcc0bf857f0ac1 0x36c26681071c06 0x375c02c80690036 0x1ba00dc1c305a6)))) (q (q (q (w 0x1f6c4fd896720b2 0x71401280170112 0x3a400f80570386 0xc0413a403380be) (w 0x256c0cc82d90fce 0x2cdc05b80390896 0x11c4fd40598aca 0x133421d805910f2)) (q (w 0x35043ed823d05b6 0x2b6c01980e50036 0x714012801704c2 0x3a400f80570386) (w 0x3144dc401780be 0x6e0728d4110f2 0x15c0e281c301d2 0x29e200bc01f002e))) (q (q (w 0x8c411e4033809a 0x5c074860b0066 0xce00f80570386 0x35040af817b05b5) (w 0xcc31c80e501de 0x5c01280e901fe 0x7c02b81c300be 0x70c0e280e90036)) (q (w 0x1f6a00bc01f00ae 0x2a43ed401b842a 0x9616787da803f 0x1f6a019c2a70fb5) (w 0x28c3ed4047842e 0x15e05387da809b 0x2e7a02cc0af0fb5 0x33c3ed40698512)))))) (q (q (q (q (w 0x22666887da80df 0x1f6a047cdd70fb5 0x2e4c3ed40939772 0x28e58287da8143) (w 0x1f6a053cb250fb5 0x1dc43ed40a98e7a 0x2de1fe87da815f 0x1f6a05cc28901f9)) (q (w 0x2b8c3ed40bd9536 0xae01587da818b 0x1f6a066c53f0fb5 0x3c8c3ed40cf829a) (w 0x36e6f387da81a3 0x1f6a036c06d0fb5 0x49c3ed40018002 0x37e0b687da81bb))) (q (q (w 0x1f6a076c2530fb5 0xb343ed40ef87fe 0x3f66e287da81eb 0x95207fc1af0fb5) (w 0x8b43ed41058512 0x43e11b87da821b 0x1f6a089c2890471 0x4643ed40c7818e)) (q (w 0x4660a387da822b 0x1f6a01fc03f0fb5 0x38c3ed40498092 0x3ce07987da81c7) (w 0x9e069802711d1 0x5e01c80171b21 0x2ca46a0856501b9 0x52c0b481790332)))) (w 0x4c403780a301de 0x3980b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69822255308809562912833566),(1,113262180442143),(4,136903090692231),(5,14161666199),(7,98967590600843),(9,98967590600851),(11,1581242),(12,8634008573885799260206),(13,100616522227758),(15,87420772081710),(16,136352328269855),(17,1135024763506057295),(18,132503030800430),(19,4726370954754116574936580775616654),(20,66528037494863),(21,8486322025807008301102),(22,195),(23,1135039062123708495),(24,134155855347890),(25,93469629595694),(26,4169432583403486060591),(27,138550947799071),(28,623986767200304139594470219822),(29,1135007169776197680),(30,127007485534300),(31,1434587952598630328705563593885263733996323065240441970694),(32,193530958635088),(33,1117012566838837306),(34,8356649896469834601656662903619618),(35,127005875298350),(36,579425761341856577560853463086),(37,277330306866190676790396420130),(38,87420772114478),(41,1035946125621125267),(42,132505111232683),(43,113809051181102),(44,113810124955694),(45,72845418331513983031541806),(47,235),(48,1966192),(49,1693492015000895604),(50,297139765346391501691985199138),(51,1121528813870309583),(52,8486326530504804843567),(53,1499200),(54,1085494516138827822),(56,9298280541963685388423),(57,116561924391106),(59,8121098313),(60,136354878382214),(61,11142914320168420458531),(62,1116994966531817529),(64,32340942633712248833695770),(65,138554572980368),(66,14351922699557398528015),(67,202317723639856),(68,7157994304219489812526),(69,193519885615129),(70,62129386946608),(71,113812541005870),(72,126456119214201),(73,6862968009424483991598),(74,1135043449901752375),(75,8486470661638013960313),(76,716157013214765191),(78,1441214007528054825),(80,72844938747696012753780782),(81,932332544376094766),(83,1040432130646196270),(84,4746653365566915461923491409870894),(86,9187518998432672448654),(87,720663361889591342),(88,623997044324487271618218393794),(89,50032745373715),(90,1035946124077424787),(91,1085468126852767790),(92,623997044324487282064853745711),(93,1687630),(94,932333094467485742),(95,16712114389),(96,100954604177827253762768910),(97,9150458859502760444038),(98,1040432131183132718),(99,9187564043223428407342),(100,1121515618656944322),(102,7637677211277644095534),(103,70729023460508926341382190),(104,1040432681274720302),(106,9150620988537374965814),(107,1040432129304018990),(108,7464226349789387355821756234719266),(109,968361341394935854),(111,810745249437671470),(112,2250768520160596975641),(113,579425761895389517356815802414),(114,219),(115,66498742345067554189582476),(116,253),(117,16712114357),(118,932341891499909166),(119,7637668199130117226542),(120,968387731620216967),(121,968374534729162798),(122,716158662482157614),(123,9799024774),(125,1117024664419754118),(126,8633913987296629211182),(127,130872344585080844925001750),(128,9150670554527931367533),(129,66498779238556251163148428),(130,7600882804521855770671),(131,1085484072456282306),(134,1040432129908039726),(135,716158662750642222),(136,70730646882077102843043886),(137,6125867114276492267946252133711886),(138,55314997849946225621712942),(139,175926222979120),(140,833264898251276334),(143,11437373171306787553299),(145,114363102060679),(154,76473708761182573487063239),(160,23623041104),(168,23623073880),(169,98967590600871),(171,6125859696912937899834266526113839),(184,2031736),(185,14295916691),(186,1053960524197716115),(192,62126769504303),(193,1080969475833340048),(196,74962256289203558644457519),(200,386577386038335467288713041540026365878298),(205,4169360520860639100975),(206,1121528813870309552),(217,14430150867),(218,9187518998432672481474),(220,1044962120432017454),(227,1657386792527921200),(229,7158106903557298151558),(236,873790146729820294),(239,124804368777350),(240,127007485534297),(244,118211393020051),(250,1294366),(251,118208171581585),(252,968387730009669767),(256,12282388627),(263,824246153520488583),(264,7896138809285666750528),(265,968374535870193809),(270,1135039061855174743),(273,8523328073704715853880),(277,132503030833198),(281,1121528812326428718),(286,753752),(287,1085460979356147758),(289,50031738740750),(291,1121522765348356274),(294,856730678146176996343204773947),(299,1135035763588194379),(300,1116979573369020446),(301,1121528813870317781),(302,9297875171811827785862),(303,413),(304,432),(307,416),(314,1121522765482598578),(315,74962256118053577792389167),(317,9298023808194401697969),(318,428),(319,247613398103517349159771635746),(320,138552290451537),(322,101167351980179),(333,2080587798),(334,1134986278518399025),(344,1837523629186318408),(348,1441187618846318617),(350,16174932169),(354,720976),(356,27586980878749665626088987342541916282733447168034),(365,753744),(367,1441187618913443865),(370,4362567728),(372,8634004010904221769771),(373,6107562013),(378,5111783787106199814656590188249233),(379,26391433527334),(381,9187564044875044675765),(382,1121520566660423861),(385,1441187618644942865),(388,1441187618577784849),(392,136351656386614),(393,824256598410469415),(394,299613227610234533879222730786),(395,1585405623944200336),(396,66527433523256),(397,35737886384145),(399,1017930627868450997),(401,463901001343385614),(406,4362534960),(412,130872972157190267312922638),(415,1441187618846343197),(424,3948067152569081397327),(429,409863304178384925),(430,4362567736),(432,481917599077490714),(437,75264155630656302309892268),(441,1837523629521862681),(442,120411020517526),(443,100616455315603),(445,1837523629521952844),(448,8120885328),(450,279804675123404139547209375778),(454,35738154885145),(455,7932816104309470052406),(456,1121528813869211697),(458,8633913987295756763182),(460,136904701403248),(474,3506368),(475,264946674421302480245042307089),(478,1441253589946589201),(482,1441218405574606903),(483,1072111387911765729568161652753),(486,1135012671697158205),(490,175926223011888),(491,544997683157803063),(504,1121528813870227632),(507,13893132430),(527,544757697290793402271590924428),(530,91277847448039477437923375),(538,936862532618076299),(540,8486466158589753491595),(541,13960339651),(581,932345739991900206),(585,226506979254320),(628,199018785882147),(659,1085481323139809415),(661,1035945575932190859),(717,1558295504352788506),(730,623996742093032377856596467912),(734,33853944681719847509622818),(742,824246153520504977),(743,193521630511183),(749,1441214007528095791),(757,1121528813870399654),(762,15705358563),(794,411078048925822023393198867443441444667426),(844,1630427866859126826),(873,1040445877024710791),(898,27808651518886542639063071),(903,3408064),(912,544997683224911928),(914,8486466158039661658246),(920,15089887040847405711394),(929,932332544376094855),(933,13577348635934461386769),(940,3514653),(969,114363102224523),(973,3547447),(974,3350841),(982,107214665932886),(987,3547457),(989,124528251687765581851271193),(1001,3514703),(1003,187),(1009,3514711),(1011,75264524556531677361733805),(1012,3383643),(1014,3514715),(1023,87421711687819),(1034,3416427),(1043,1441214007528063023),(1046,7584022607),(1074,1135035761440448555),(1085,136349911556124),(1106,11142342363015744405542),(1145,104580127104908851625443387),(1161,1135026965347295259),(1167,138550546104488),(1289,12322934004626561294410),(1293,113813011112078),(1294,193521630511121),(1303,3394561233270834855965),(1304,3383599),(1306,414379548592275504),(1315,1080950781651853342),(1325,3547423),(1326,11142297321521979711530),(1332,35737819283481),(1340,16644751449),(1344,968374535870169230),(1348,8120893520),(1361,3514721),(1371,138548264124550),(1374,1040449725382910154),(1379,35738087718941),(1389,3547439),(1391,62126769537071),(1431,15503745190),(1439,96768164479022),(1453,131955691233424),(1483,109411771653779054783848495),(1512,1572928),(1524,117658348609675),(1540,1085495067438088337),(1546,1121528813870252205),(1552,936862535235395729),(1555,1540340479873966102),(1563,114363102478471),(1571,8634058125027579117706),(1593,981886983818403975),(1597,7933036814229268684846),(1604,1540278906819895321),(1611,136905372786883),(1624,9298244509318174679241),(1690,9298244509318241714379),(1696,138553096110173),(1726,1639371844329545772),(1753,8855432564711244300430),(1754,136354072313945),(1775,1523770),(1780,7932924197847889428614),(1797,193521630543951),(1800,6174736449),(1807,13355929156955920621615),(1808,8043694749126906568850),(1815,16643727447),(1823,6752183951195412414550),(1831,15771877406),(1841,175926223011896),(1853,138552290705489),(1874,4746653365566915461945481910894726),(1893,1085481323139948679),(1944,1121521114201645228),(1951,8633913996085943459883),(1982,1058466322915647623),(1984,1121530463808970936),(1993,1753174),(2012,103916131229862),(2041,1121528813870317752),(2068,10552672637127211859982),(2092,16913465433),(2095,16913186905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1be0918c730e85 0x2282069c0171301 0x38416f40dd94d2 0x1ebc47388a106aa) (w 0xf341c640e184be 0x25ec014896c8237 0xadc0e3402992fe 0x1ee0e9807a823b)) (q (w 0x48624685290629 0x7dc42a857b0e41 0x48c1eb8f928247 0xd7416083cd11ce) (w 0x260404a8a0f065a 0x5c01080e900c2 0x48e00b8bd0812b 0x9fa01bc0e9006d))) (q (q (w 0x16b415d82b90af2 0xb1406e88a10a46 0x31ec4ec84cd05b6 0x377c195803901ca) (w 0x282404e89ef123a 0x239c12f87af0246 0xe1201cc0e9006e 0xae4644808b0a3e)) (q (w 0x374450905f1c22 0x48c6ef80391f26 0x1f8c12f87f30f5e 0x28244f7891d04fa) (w 0xa7406e403981d2 0x48c072802f03ee 0x26e401b88e71412 0x95a017c0e90072)))) (q (q (q (w 0xbc7c98a1301ca 0x27ec50480391372 0x17c074827d0fa6 0x22840fb811a805f) (w 0xb0443c905f002e 0xe44dc882d008a 0x282412f803711ce 0x1b540748ddf123a)) (q (w 0xbc3058123012a 0xadc07480dc805f 0x3a4504802f0246 0x13b40138c20805f) (w 0x2972013c09f1812 0xcb201bc2490556 0x1f9a01cc2c50722 0x15401540458456))) (q (q (w 0x84473402b8466 0x38202ac0e9002e 0x2566ef812301d2 0xc6454481210479) (w 0xe841cf905900c6 0x27ec5078357078a 0x20e43d7832b123a 0x48c6ef80e904be)) (q (w 0x1cc4184887880c7 0x16b482f837303ee 0x228426682db058a 0xf341cf82a90056) (w 0x5c731832d0742 0x377c12f87af0656 0x27644f7891d0246 0xbc04a806301ca))))) (q (q (q (q (w 0xd54450402b81d2 0xae09180e90056 0xd44042881d1af9 0x3e4c4dc811f172e) (w 0x23040e081f7004e 0x21e407289d906b6 0xdc19182a9056a 0x21944fd8425040a)) (q (w 0x2b6c3428a03123a 0x99c40a82610f36 0xac6ef805f01d2 0x9e0178123012a) (w 0x4164544804b0631 0xf1401d83a1073e 0xcac48e8a0f06ae 0x1ebc013860b0d0a))) (q (q (w 0x48c074802f04be 0x67482f402b9bbe 0xbc19682a90072 0x3a4091802b004e) (w 0x8ac012891e806f 0x2fc075807307e2 0xd347f98f811962 0xe64074805f006e)) (q (w 0x9c01786850056 0xaa417a8878804b 0x97c3d7832d0606 0xe842de8e1e806f) (w 0xaa41728a03123a 0x2fc039848307e2 0xd4c7f98f811962 0x377c01b834d069e)))) (q (q (q (w 0xe6400b8267102a 0x2e42f681230d0a 0x9c074802f004a 0x9602f802b0656) (w 0x17aa013c4cd0081 0x252a015c1df03b2 0x60c08a402f804a 0x3bc00d848b0126)) (q (w 0x6f400b81c102d2 0x239201bc0a300b2 0x8401288c90222 0x3d401b4039802e) (w 0xbe074802e806f 0x17c017801901f5 0x291c1a680008077 0x38c7c983810446))) (q (q (w 0x238447288cd01ca 0x8401d805f1192 0x502000c025002e 0xe741ea87b51546) (w 0x60c5ad81090346 0x133406581cf1b66 0x1e4c05e82a914f2 0x12459f8133009e)) (q (w 0x35c053839501fa 0xbc023806b021a 0xec02f800100b2 0x90c4ec4001802e) (w 0x3b4067403b80ea 0x350451788c08097 0x16a40e681a080c7 0x117471080510e0a)))))) (q (q (q (q (q (w 0x7340734085802e 0x36cc5ad84fb0946 0x18c0428a1b098e 0x26044ec887909c2) (w 0x259c50488e7002e 0x12c154827b01be 0x3a400b81750112 0x2407282fd07ee)) (q (w 0xbc000805f0bea 0x151450e803e80c7 0xa6c2cd80b3003a 0x3e4c48989d92052) (w 0x98452d825f0fe6 0x2054274827d0fda 0x239c5018a0904ce 0x394031872508ba))) (q (q (w 0xbc074800900be 0x15c55b401d8002 0x239c01d8966807f 0x76074801d01ca) (w 0xdc01dc0cd039d 0x4cc54080ef037a 0x2402c801703d2 0x2fc2df841e806f)) (q (w 0x2c1a08031039e 0x28c13d80df0066 0x12c02e805108ea 0x2a4006852b015e) (w 0x17d417e80370e4a 0x2407480e500be 0x5c00e8059005e 0x101c056400d8002)))) (q (q (q (w 0x2fa41ca401d836a 0x17c07280e301ae 0xc6006802f008e 0xd3408580ff04c1) (w 0xfc10080d1018a 0x1ac004803111ce 0xbc000804701d2 0x9ec0d14001801a)) (q (w 0x60c6d981cf0212 0x1e4c02780cb16b6 0x2cfc1ca8049017a 0x16408680fd0066) (w 0x11c074805f0002 0x600b800d005e 0xe2006cea5188d 0x8ac025403180be))) (q (q (w 0x3e00080b7001e 0xfdc00681750111 0xde0b98246801b 0x41c02282330025) (w 0xbec00a8201006e 0x3c07b805f01ca 0x2402f80e505f6 0x4e01780010062)) (q (w 0x2a040de80f50075 0x1ca00ac0590266 0x11d415e800b063e 0x5429587250146) (w 0x17d4072800d001e 0x400b805f0032 0xbc009808f00b2 0x16a455181508017))))) (q (q (q (q (w 0x16c08b81030f6a 0xaa40838fb914f2 0x4641ca804f017a 0x3f459f8049098e) (w 0x38c02a80590066 0x2cbc035805f01ca 0x2c036834d008e 0x3052006c02f0002)) (q (w 0x3cc40dc8119097e 0x3431c80c70bd6 0xbc005804700da 0x83c63940018002) (w 0x218c005c12f0132 0x25dc4bf874b01f6 0x1a2006c01712f6 0x352007c1290402))) (q (q (w 0x199403b82b10ae6 0xe84412811d0e62 0x97c31381ff073e 0x250c13b82b705ee) (w 0x251479f89491282 0x24d449988eb127e 0x17c0008017004a 0x233412c81808027)) (q (w 0x400b802111c2 0x27f406c89f2802b 0x1ec12f882513be 0x229200cc26115b6) (w 0xd82018c1810626 0x2a04034814b05da 0x39400640338266 0x54000825f104a)))) (q (q (q (w 0x64500400d8026 0xde07d80128033 0xe64b0807d0301 0xd84176803100c1) (w 0x98456d8039049e 0x1d0c0a5812f0032 0x540068037025e 0x36009805f0002)) (q (w 0x4e00b80211c9d 0x30dc22e81010ca5 0x149c7c98381099a 0x2443878815012e) (w 0x9446488e5001a 0x400988df049e 0x5600b80211196 0x5403a809b0225))) (q (q (w 0x98456d80910026 0x401288c911ca 0x542009c0170042 0x16bc0ac82eb0322) (w 0x1d641d18ac7067e 0x97c3d7827d1546 0x13343dd8882802b 0x97c4a483111512)) (q (w 0x9400b8935001a 0x7e2010c0790033 0x22c44f4031825e 0x9f455184cd0702) (w 0x22841b2831a806f 0x1bc1078a0f10f2 0x42648f7d026a 0x1401882110156))))))) (q (q (q (q (q (q (w 0x340098021000e 0xc47c980370032 0x1600980210032 0x30dc76580e90b69) (w 0x3c40028f93006e 0x6400680130156 0xe7c16440058042 0x98456f818115b6)) (q (w 0x117434c4007856e 0x93c2168abd02ae 0x13240858c26801b 0x21e2009c0a5086a) (w 0xa142e6834d0636 0x347c980130186 0x3504266843b0da6 0xb143f18adb102a))) (q (q (w 0x9841338967007a 0x3a44c08a0304fa 0x17c000801703c2 0x39402a802f000a) (w 0x244c040400582e2 0x6cc19e855e801b 0x32405f86ed04ea 0x247400640138162)) (q (w 0x3945018001004a 0x366ef80e900be 0x7d200ccd35098d 0xcc041400d801a) (w 0x2adc50180a50ffe 0xf34004800d1bbe 0x140698a0915be 0x17c01780e90002)))) (q (q (q (w 0x6041a68285002e 0x400680d31412 0x872010c02f01d2 0x3e4c56f83cd0ffe) (w 0x4400680a5003a 0x34c0108009156e 0x3a400b8001000a 0x460748a09005e)) (q (w 0x1ebc51888651149 0xddc1a681fb104e 0x18400080d3050a 0x17c017801101d2) (w 0x139421a4011801a 0x7a43d6838f0026 0x4e00485430266 0x3e4c55b80270871))) (q (q (w 0x3415e80250026 0x44017800901d2 0x17c002827d1546 0x240068001001e) (w 0xaa007c005005e 0x1edc1de4013992e 0x21e405f87fd1f02 0x325c2768107004e)) (q (w 0x48c00980a50032 0x3a402f80090002 0x3e4c31c802f001a 0x14008800f00ce) (w 0xf3473189808003 0x1ff407c87b702d2 0x9c0b9825b0a72 0xdc40a98c15020e))))) (q (q (q (q (w 0xa141bb8201069a 0x19c7c980010252 0x39417d800f192e 0x34008801701d2) (w 0x602f8005005e 0x3a4000800301a5 0x1fcc020400383ea 0x4140400584be)) (q (w 0x417489528013 0x13f44798952801b 0x1fa4551855f1c16 0x28d43d787b50aca) (w 0x5c6a083cd0bb6 0xd9a007c2b70002 0x1941bd862b0f3a 0x134c416808d0116))) (q (q (w 0x60456f830f0926 0xadc12f8825010e 0x4e00f80f28023 0xdd400485650589) (w 0xc017813301d2 0x3d40098de88033 0x3a400482db1a82 0xbc05a81330032)) (q (w 0x13471f40138006 0x4c08680d7003e 0xc2a1802f0266 0x3e4c00480048027) (w 0x26e2002c01301d2 0x84c43c8261078e 0x40748133001e 0xadc001802f01ca)))) (q (q (q (w 0xa2004c0050246 0xb12009c001002e 0x4c0c484d314f2 0x247c98001000a) (w 0x6600080ba8027 0x2a8c56d807b0021 0x9400b83b504c2 0x1b5409180190023)) (q (w 0x140048f930026 0xce43ea80c08013 0x3c109887900fe 0x39402f801901d2) (w 0x48c15b802f0266 0x3e00080050006 0x254c012800d000d 0x17c00089ab11f6))) (q (q (w 0xe0450040078c16 0xe8431a824f00be 0x2b6c2ed807b061e 0x1f43fe85fd0f6e) (w 0x38bc0cd85cf006a 0x182c012800709a6 0xadc0078f930012 0x42003c0050246)) (q (w 0x48c00380190daa 0x184002800f1f26 0x1e06d8de8800b 0x262e687ff0185) (w 0xc5a006c1cb021d 0x52007c0010fe6 0x36d443d887f1126 0x97c00740118af6)))))) (q (q (q (w 0xc0058008801f 0x4e15a83b68013 0x39400480e9001d 0x440214009805e) (w 0x246a08a0f047a 0x2609180e501d2 0x280c43c8e7b0025 0x8c4fd400f93b2)) (q (w 0x7c00d80fc8023 0x17c012838f000e 0x14a003c02f0006 0x4cc07a8007021a) (w 0x1e001802f0002 0x1c4008800d047d 0x44dc80e900be 0xbc00280e90012))) (q (q (w 0xdaa006c0070006 0x1b408680470142 0x140008007001a 0x16001802f0012) (w 0x17c007800b04b9 0x408280e50246 0x3a44dc802f0006 0xe00080051bbe)) (q (w 0x413e87ed0499 0x3940018d4100be 0x1f5c01680e912ce 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h48 h55 h57 h59 h62 h76 h112 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z4160,Z926,Z926⟩,(R u98 Z1730 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z314,(R Z3921 u76 76),Z314,Z314⟩,(R u82 Z1119 82),Z1903,Z2804⟩,⟨⟨Z491,Z3996,Z491,Z491⟩,Z1282,Z2077,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z667,(R Z4078 u62 62),Z667,Z667⟩,Z1453,Z2257,Z3540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,Z1770,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z336,(R (R Z3939 u62 62) u76 76),Z336,Z336⟩,(R Z1178 u119 119),(R u98 Z1943 98),(R Z2908 u119 119)⟩,⟨⟨Z529,Z4019,Z529,Z529⟩,(R u82 Z1325 82),(R u34 Z2126 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z721,Z4100,Z721,Z721⟩,Z1502,(R u125 Z2319 125),Z3593⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1011 82),(R u34 Z1810 34),Z2682⟩,⟨⟨(R Z377 u16 16),(R Z3960 u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1202,Z1997,Z2992⟩,⟨⟨Z573,Z4044,Z573,Z573⟩,Z1381,Z2166,Z3375⟩,⟨⟨Z805,Z4119,Z805,Z805⟩,Z1545,(R Z2377 u112 112),Z3637⟩⟩,⟨⟨⟨Z249,Z3902,Z249,Z249⟩,Z1071,Z1855,(R Z2749 u119 119)⟩,⟨⟨(R u1 Z421 1),Z3977,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,(R u48 Z2031 48),Z3111⟩,⟨⟨Z633,Z4061,Z633,Z633⟩,Z1411,(R (R Z2221 u111 111) u123 123),Z3464⟩,⟨⟨(R u18 Z891 18),Z4144,(R u18 Z891 18),(R u18 Z891 18)⟩,(R Z1653 u95 95),(R u48 Z2456 48),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R Z4164 u62 62),Z937,Z937⟩,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z318,(R Z3926 u76 76),Z318,Z318⟩,Z1129,(R u34 Z1911 34),Z2875⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4005,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1288,Z2094,(R u125 Z3209 125)⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2275 u76 76) u112 112),Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z1780,Z2653⟩,⟨⟨Z343,Z3945,Z343,Z343⟩,Z1182,Z1955,(R u125 Z2943 125)⟩,⟨⟨Z550,Z4028,Z550,Z550⟩,Z1337,(R u34 Z2134 34),Z3321⟩,⟨⟨Z735,Z4104,Z735,Z735⟩,(R Z1526 u62 62),Z2329,Z3598⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1027,(R u98 Z1826 98),Z2697⟩,⟨⟨Z398,Z3964,Z398,Z398⟩,Z1212,(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨(R Z590 u16 16),Z4048,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1392 u95 95) u123 123),Z2185,Z3397⟩,⟨⟨(R (R Z825 u76 76) u112 112),(R Z4123 u62 62),(R (R Z825 u76 76) u112 112),(R (R Z825 u76 76) u112 112)⟩,Z1549,(R u63 (R u48 Z2385 48) 63),Z3668⟩⟩,⟨⟨⟨Z281,Z3907,Z281,Z281⟩,(R u18 Z1081 18),Z1868,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z440 65),Z3982,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1231,Z2043,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z645,Z4065,Z645,Z645⟩,Z1421,(R u48 Z2228 48),Z3489⟩,⟨⟨(R u82 Z902 82),(R Z4148 u57 57),(R u82 Z902 82),(R u82 Z902 82)⟩,(R (R Z1657 u95 95) u128 128),(R u48 (R Z2460 u16 16) 48),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z323,(R Z3930 u76 76),Z323,Z323⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z1918 34),(R Z2883 u55 55)⟩,⟨⟨Z517,Z4009,Z517,Z517⟩,(R u18 Z1302 18),Z2103,(R Z3229 u128 128)⟩,⟨⟨(R Z694 u16 16),Z4091,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u125 Z1482 125),Z2285,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),Z1791,Z2665⟩,⟨⟨Z347,Z3950,Z347,Z347⟩,Z1187,Z1965,Z2948⟩,⟨⟨Z556,(R Z4033 u62 62),Z556,Z556⟩,Z1355,(R u98 Z2151 98),Z3328⟩,⟨⟨(R Z750 u31 31),Z4109,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1530,(R u48 Z2342 48),Z3616⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z403,Z3968,Z403,Z403⟩,Z1216,(R u48 Z2016 48),Z3016⟩,⟨⟨Z621,Z4052,Z621,Z621⟩,Z1397,(R Z2195 u59 59),Z3434⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4128,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1617,(R u63 Z2394 63),Z3684⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3913,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),Z1880,Z2783⟩,⟨⟨(R u65 Z447 65),Z3986,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2056,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z651,Z4069,Z651,Z651⟩,Z1429,Z2233,Z3496⟩,⟨⟨(R u82 Z909 82),(R Z4152 u62 62),(R u82 Z909 82),(R u82 Z909 82)⟩,(R u34 (R u1 Z1668 1) 34),(R Z2513 u57 57),Z3756⟩⟩⟩,⟨⟨⟨⟨Z88,Z3806,Z88,Z88⟩,Z962,Z1754,Z2636⟩,⟨⟨Z331,(R Z3935 u76 76),Z331,Z331⟩,Z1156,(R u98 Z1936 98),Z2901⟩,⟨⟨Z522,Z4013,Z522,Z522⟩,(R u82 Z1316 82),Z2114,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z712,Z4096,Z712,Z712⟩,(R u125 Z1492 125),(R Z2300 u61 61),Z3578⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,(R u82 Z1000 82),Z1796,Z2678⟩,⟨⟨Z353,Z3956,Z353,Z353⟩,Z1192,(R Z1984 u55 55),Z2958⟩,⟨⟨(R Z560 u76 76),Z4038,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2158 98),Z3339⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R Z4113 u62 62),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1539,Z2364,Z3620⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3897,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,(R u98 Z1840 98),(R u125 Z2734 125)⟩,⟨⟨(R u1 Z411 1),Z3973,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,(R u48 Z2025 48),(R Z3092 u59 59)⟩,⟨⟨Z628,Z4057,Z628,Z628⟩,Z1402,Z2205,Z3456⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4132 u62 62),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1643,(R u63 Z2401 63),Z3691⟩⟩,⟨⟨⟨Z306,(R Z3917 u62 62),Z306,Z306⟩,(R u82 Z1109 82),Z1893,Z2799⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,Z1265,(R Z2062 u112 112),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z657,Z4074,Z657,Z657⟩,(R Z1444 u76 76),(R u48 Z2241 48),Z3506⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4156,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u98 (R u65 Z1694 65) 98),Z2539,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3774,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z934,(R Z4161 u62 62),Z934,Z934⟩,(R u98 Z1731 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z315,(R Z3923 u76 76),Z315,Z315⟩,(R u82 Z1120 82),Z1905,Z2805⟩,⟨⟨Z504,Z3997,Z504,Z504⟩,Z1283,(R Z2088 u57 57),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z668,Z4080,Z668,Z668⟩,Z1455,(R (R Z2271 u76 76) u112 112),Z3542⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z1777,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z340,Z3940,Z340,Z340⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z530,Z4021,Z530,Z530⟩,(R u82 Z1328 82),(R u34 Z2128 34),Z3317⟩,⟨⟨Z722,(R Z4101 u62 62),Z722,Z722⟩,Z1503,Z2320,Z3594⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3868,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),(R u34 Z1811 34),Z2690⟩,⟨⟨(R Z379 u16 16),Z3961,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1208,(R (R Z2005 u111 111) u119 119),Z2994⟩,⟨⟨Z585,Z4045,Z585,Z585⟩,(R (R Z1389 u95 95) u123 123),Z2170,Z3382⟩,⟨⟨Z806,Z4120,Z806,Z806⟩,Z1546,(R Z2378 u112 112),Z3639⟩⟩,⟨⟨⟨Z261,Z3903,Z261,Z261⟩,Z1074,Z1860,Z2753⟩,⟨⟨(R u1 Z426 1),(R Z3978 u57 57),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,Z2034,Z3112⟩,⟨⟨Z634,(R Z4062 u57 57),Z634,Z634⟩,Z1412,(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨⟨(R u18 Z893 18),Z4145,(R u18 Z893 18),(R u18 Z893 18)⟩,(R (R Z1654 u95 95) u128 128),(R u48 (R Z2457 u16 16) 48),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z4165 u57 57),Z938,Z938⟩,(R u98 Z1737 98),Z2594⟩,⟨⟨Z319,(R Z3927 u76 76),Z319,Z319⟩,Z1130,(R u34 Z1912 34),Z2878⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,(R u18 Z1293 18),Z2096,(R u125 Z3210 125)⟩,⟨⟨Z678,Z4084,Z678,Z678⟩,(R (R Z1473 u31 31) u61 61),Z2276,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z1781,Z2654⟩,⟨⟨Z344,Z3946,Z344,Z344⟩,Z1184,Z1958,(R u125 Z2944 125)⟩,⟨⟨Z551,Z4030,Z551,Z551⟩,Z1341,(R u34 Z2135 34),Z3323⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4106,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z1527,(R u48 Z2330 48),Z3602⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,(R u98 Z1827 98),Z2699⟩,⟨⟨Z399,Z3965,Z399,Z399⟩,Z1213,(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z618,(R Z4049 u62 62),Z618,Z618⟩,(R (R Z1393 u95 95) u123 123),(R Z2191 u59 59),Z3415⟩,⟨⟨(R (R Z826 u76 76) u112 112),Z4125,(R (R Z826 u76 76) u112 112),(R (R Z826 u76 76) u112 112)⟩,Z1550,(R u63 (R u48 Z2388 48) 63),Z3670⟩⟩,⟨⟨⟨Z287,Z3908,Z287,Z287⟩,(R u18 Z1083 18),Z1872,(R Z2779 u62 62)⟩,⟨⟨(R u65 Z441 65),Z3983,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,Z2044,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z646,Z4066,Z646,Z646⟩,Z1424,(R u48 Z2229 48),Z3491⟩,⟨⟨(R u82 Z903 82),Z4149,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1659,(R u48 (R Z2461 u16 16) 48),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u98 (R Z1745 u66 66) 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z328,(R Z3932 u76 76),Z328,Z328⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z1922 34),(R Z2884 u55 55)⟩,⟨⟨Z518,Z4010,Z518,Z518⟩,(R u18 Z1303 18),Z2106,(R u63 Z3235 63)⟩,⟨⟨(R Z695 u16 16),Z4092,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u125 Z1483 125),Z2291,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z1792,Z2670⟩,⟨⟨Z348,Z3951,Z348,Z348⟩,Z1189,(R Z1979 u55 55),(R u125 Z2955 125)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2152 98),Z3333⟩,⟨⟨Z751,Z4110,Z751,Z751⟩,Z1532,(R u48 Z2344 48),Z3617⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z404,Z3969,Z404,Z404⟩,Z1217,(R u48 Z2019 48),Z3017⟩,⟨⟨Z622,Z4053,Z622,Z622⟩,Z1399,(R Z2196 u59 59),Z3437⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4129,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R Z1629 u16 16) u31 31),(R u63 Z2396 63),Z3686⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3914,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),Z1881,Z2793⟩,⟨⟨(R u65 Z449 65),Z3987,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1259 u57 57),(R Z2058 u112 112),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z652,Z4071,Z652,Z652⟩,Z1433,(R u48 Z2235 48),Z3498⟩,⟨⟨(R u82 Z910 82),Z4153,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 (R u1 Z1669 1) 34),Z2525,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3809,(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,Z1763,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z333,(R Z3936 u76 76),Z333,Z333⟩,Z1161,(R u98 Z1937 98),Z2904⟩,⟨⟨Z524,Z4014,Z524,Z524⟩,(R u82 Z1319 82),Z2115,(R u63 Z3271 63)⟩,⟨⟨Z718,(R Z4097 u57 57),Z718,Z718⟩,(R Z1494 u95 95),(R Z2302 u61 61),Z3579⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3860,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1007 82),Z1799,Z2679⟩,⟨⟨Z359,Z3957,Z359,Z359⟩,Z1197,Z1985,(R Z2962 u123 123)⟩,⟨⟨(R Z562 u76 76),Z4039,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1369,(R u98 Z2160 98),Z3341⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4114,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1540,Z2374,Z3632⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3899,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1064,(R u98 Z1841 98),(R u125 Z2735 125)⟩,⟨⟨(R u1 Z414 1),Z3974,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1224,(R u48 Z2026 48),(R Z3093 u59 59)⟩,⟨⟨Z630,Z4058,Z630,Z630⟩,Z1404,Z2211,Z3460⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4141,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1644,(R u63 Z2402 63),Z3697⟩⟩,⟨⟨⟨Z308,(R Z3918 u76 76),Z308,Z308⟩,(R u82 Z1113 82),Z1894,Z2800⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,Z1273,(R Z2063 u112 112),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z658,Z4075,Z658,Z658⟩,(R Z1446 u76 76),(R u48 Z2242 48),Z3536⟩,⟨⟨Z917,(R Z4157 u62 62),Z917,Z917⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z4162 u57 57),Z935,Z935⟩,(R u98 Z1732 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z316,(R Z3924 u76 76),Z316,Z316⟩,(R u82 Z1121 82),(R u34 Z1906 34),Z2859⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z3998,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1286,Z2091,(R u125 Z3175 125)⟩,⟨⟨Z669,Z4081,Z669,Z669⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2272 u76 76) u112 112),Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),Z1778,Z2647⟩,⟨⟨Z341,Z3942,Z341,Z341⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z531,Z4022,Z531,Z531⟩,(R u82 Z1329 82),(R u34 Z2131 34),Z3318⟩,⟨⟨Z723,(R Z4102 u62 62),Z723,Z723⟩,Z1508,(R u125 Z2322 125),Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,(R u34 Z1812 34),Z2691⟩,⟨⟨Z388,Z3962,Z388,Z388⟩,Z1210,(R Z2006 u111 111),Z2995⟩,⟨⟨(R Z586 u16 16),Z4046,(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1390 u95 95) u123 123),Z2174,Z3384⟩,⟨⟨Z811,(R Z4121 u57 57),Z811,Z811⟩,Z1547,(R Z2379 u112 112),Z3641⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3905,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1075,Z1866,Z2756⟩,⟨⟨(R u65 Z434 65),Z3979,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,Z2040,Z3113⟩,⟨⟨Z637,Z4063,Z637,Z637⟩,Z1413,Z2223,Z3467⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4146,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R Z1655 u95 95) u128 128),(R u48 (R Z2458 u16 16) 48),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z4166 u57 57) u62 62),Z941,Z941⟩,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z320,(R Z3928 u76 76),Z320,Z320⟩,Z1132,(R u34 Z1916 34),(R Z2880 u55 55)⟩,⟨⟨Z513,Z4007,Z513,Z513⟩,(R u18 Z1297 18),Z2100,(R u125 Z3211 125)⟩,⟨⟨Z690,Z4089,Z690,Z690⟩,Z1478,Z2281,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),Z1789,Z2655⟩,⟨⟨Z345,Z3948,Z345,Z345⟩,Z1185,Z1959,(R u125 Z2945 125)⟩,⟨⟨Z554,(R Z4031 u57 57),Z554,Z554⟩,Z1344,(R u98 Z2145 98),Z3325⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4107,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z1528,(R u48 Z2331 48),Z3613⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,(R u98 Z1828 98),Z2700⟩,⟨⟨Z400,Z3966,Z400,Z400⟩,Z1214,Z2011,Z3007⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,Z1394,Z2192,Z3424⟩,⟨⟨(R (R Z828 u76 76) u112 112),Z4126,(R (R Z828 u76 76) u112 112),(R (R Z828 u76 76) u112 112)⟩,Z1551,(R u63 (R u48 Z2390 48) 63),Z3680⟩⟩,⟨⟨⟨Z293,Z3911,Z293,Z293⟩,(R u18 Z1087 18),Z1874,Z2781⟩,⟨⟨(R u65 Z443 65),Z3984,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z648,Z4067,Z648,Z648⟩,Z1425,(R u48 Z2230 48),Z3493⟩,⟨⟨(R u82 Z906 82),Z4150,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u34 (R u1 Z1663 1) 34),Z2488,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,Z960,Z1746,Z2624⟩,⟨⟨Z329,(R Z3933 u76 76),Z329,Z329⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z1923 34),Z2897⟩,⟨⟨Z519,(R Z4011 u57 57),Z519,Z519⟩,(R u18 Z1305 18),Z2111,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z700,Z4094,Z700,Z700⟩,Z1490,(R Z2297 u61 61),Z3575⟩⟩,⟨⟨⟨Z139,Z3849,Z139,Z139⟩,(R u82 Z998 82),Z1794,Z2671⟩,⟨⟨Z349,Z3954,Z349,Z349⟩,Z1190,(R Z1982 u55 55),(R u125 Z2956 125)⟩,⟨⟨Z558,Z4035,Z558,Z558⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2154 98),Z3335⟩,⟨⟨Z752,(R Z4111 u57 57),Z752,Z752⟩,Z1534,(R Z2354 u62 62),Z3618⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3895 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1053,(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z405,Z3970,Z405,Z405⟩,Z1218,(R u48 Z2020 48),Z3071⟩,⟨⟨Z624,Z4054,Z624,Z624⟩,Z1400,Z2198,Z3439⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4130 u57 57),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R (R Z1630 u16 16) u31 31),(R u63 Z2398 63),Z3688⟩⟩,⟨⟨⟨Z300,(R Z3915 u57 57),Z300,Z300⟩,(R u82 Z1103 82),Z1882,Z2794⟩,⟨⟨(R u65 Z450 65),Z3988,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R Z2059 u112 112),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z653,Z4072,Z653,Z653⟩,Z1438,(R u48 Z2236 48),Z3500⟩,⟨⟨(R u82 Z912 82),Z4154,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u98 (R u65 Z1689 65) 98),Z2537,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,Z1764,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z334,(R (R Z3937 u57 57) u76 76),Z334,Z334⟩,(R Z1176 u95 95),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z525,(R Z4015 u62 62),Z525,Z525⟩,(R u82 Z1322 82),(R u34 Z2119 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z719,(R Z4098 u57 57),Z719,Z719⟩,Z1500,Z2309,Z3587⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3861,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1009 82),(R u34 Z1800 34),Z2680⟩,⟨⟨Z363,(R Z3958 u57 57),Z363,Z363⟩,Z1199,Z1988,Z2965⟩,⟨⟨Z564,Z4040,Z564,Z564⟩,Z1370,(R u98 Z2161 98),Z3353⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4117,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1541,Z2375,Z3633⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3900,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1065,Z1852,(R u125 Z2743 125)⟩,⟨⟨(R u1 Z417 1),Z3975,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,(R u48 Z2028 48),(R Z3094 u59 59)⟩,⟨⟨Z631,Z4059,Z631,Z631⟩,Z1406,(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4142,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1646,(R u48 Z2446 48),Z3716⟩⟩,⟨⟨⟨Z309,(R Z3919 u76 76),Z309,Z309⟩,(R u82 Z1114 82),Z1900,Z2801⟩,⟨⟨Z471,Z3994,Z471,Z471⟩,Z1274,Z2064,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z659,(R Z4076 u57 57),Z659,Z659⟩,Z1447,Z2247,Z3538⟩,⟨⟨Z922,Z4158,Z922,Z922⟩,(R u34 Z1720 34),(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4163,Z936,Z936⟩,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z317,(R Z3925 u76 76),Z317,Z317⟩,Z1126,(R u34 Z1910 34),Z2871⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4004,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1287,Z2093,(R u125 Z3208 125)⟩,⟨⟨Z670,Z4082,Z670,Z670⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2274 u76 76) u112 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),Z1779,Z2652⟩,⟨⟨Z342,Z3944,Z342,Z342⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨Z536,Z4024,Z536,Z536⟩,(R u82 Z1332 82),(R u34 Z2132 34),Z3319⟩,⟨⟨Z724,Z4103,Z724,Z724⟩,(R Z1525 u62 62),(R Z2324 u111 111),Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1025,(R u34 Z1813 34),Z2696⟩,⟨⟨Z395,Z3963,Z395,Z395⟩,Z1211,(R (R Z2008 u111 111) u119 119),Z3001⟩,⟨⟨(R Z588 u16 16),(R Z4047 u57 57),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1391 u123 123),Z2179,Z3385⟩,⟨⟨Z817,Z4122,Z817,Z817⟩,Z1548,(R Z2381 u112 112),Z3642⟩⟩,⟨⟨⟨Z275,Z3906,Z275,Z275⟩,Z1076,Z1867,Z2757⟩,⟨⟨(R u65 Z437 65),(R Z3980 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,Z2041,Z3117⟩,⟨⟨Z638,(R Z4064 u62 62),Z638,Z638⟩,Z1418,(R u48 Z2224 48),Z3488⟩,⟨⟨(R u82 Z901 82),(R Z4147 u57 57),(R u82 Z901 82),(R u82 Z901 82)⟩,(R (R Z1656 u95 95) u128 128),(R u48 (R Z2459 u16 16) 48),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,(R Z4167 u62 62),Z948,Z948⟩,(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z322,(R Z3929 u76 76),Z322,Z322⟩,Z1135,(R u34 Z1917 34),(R Z2881 u55 55)⟩,⟨⟨Z515,Z4008,Z515,Z515⟩,(R u18 Z1299 18),Z2102,(R u125 Z3212 125)⟩,⟨⟨(R Z693 u16 16),Z4090,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u125 Z1480 125),Z2283,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),Z1790,Z2656⟩,⟨⟨Z346,Z3949,Z346,Z346⟩,Z1186,Z1962,Z2946⟩,⟨⟨Z555,Z4032,Z555,Z555⟩,Z1349,(R u98 Z2148 98),Z3327⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4108,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,Z1529,(R u48 Z2333 48),Z3614⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,(R u98 Z1829 98),Z2706⟩,⟨⟨Z402,Z3967,Z402,Z402⟩,Z1215,(R u48 Z2013 48),Z3015⟩,⟨⟨Z620,Z4051,Z620,Z620⟩,Z1395,(R Z2193 u59 59),Z3427⟩,⟨⟨(R (R Z829 u76 76) u112 112),Z4127,(R (R Z829 u76 76) u112 112),(R (R Z829 u76 76) u112 112)⟩,Z1606,(R u63 (R u48 Z2392 48) 63),Z3682⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3912,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1088 18),Z1875,Z2782⟩,⟨⟨(R u65 Z446 65),Z3985,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1236,Z2053,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z650,Z4068,Z650,Z650⟩,Z1427,Z2232,Z3495⟩,⟨⟨(R u82 Z907 82),(R Z4151 u62 62),(R u82 Z907 82),(R u82 Z907 82)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2512 u57 57),Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3805,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z961,Z1751,Z2630⟩,⟨⟨Z330,(R Z3934 u76 76),Z330,Z330⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1932 98),Z2898⟩,⟨⟨Z520,(R Z4012 u57 57),Z520,Z520⟩,(R u18 Z1306 18),Z2112,(R u63 Z3269 63)⟩,⟨⟨Z711,Z4095,Z711,Z711⟩,(R u125 Z1491 125),(R Z2299 u61 61),Z3577⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,(R u82 Z999 82),Z1795,Z2673⟩,⟨⟨Z352,Z3955,Z352,Z352⟩,Z1191,(R Z1983 u55 55),(R u125 Z2957 125)⟩,⟨⟨(R Z559 u76 76),Z4037,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2157 98),Z3337⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,Z1538,Z2362,Z3619⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3896,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,(R u98 Z1839 98),(R u125 Z2731 125)⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,Z1222,Z2021,Z3091⟩,⟨⟨Z626,Z4055,Z626,Z626⟩,Z1401,Z2200,Z3452⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4131,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R (R Z1631 u16 16) u31 31),(R u63 Z2399 63),Z3689⟩⟩,⟨⟨⟨Z302,Z3916,Z302,Z302⟩,(R u82 Z1107 82),Z1892,Z2795⟩,⟨⟨(R u65 Z452 65),Z3990,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,(R Z2061 u112 112),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z656,Z4073,Z656,Z656⟩,(R Z1441 u76 76),(R u48 Z2240 48),Z3505⟩,⟨⟨(R u82 Z914 82),(R Z4155 u57 57),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 (R u65 Z1692 65) 98),Z2538,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,Z1766,(R Z2644 u123 123)⟩,⟨⟨Z335,(R Z3938 u76 76),Z335,Z335⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z528,(R Z4016 u62 62),Z528,Z528⟩,(R u82 Z1323 82),(R u34 Z2122 34),(R u63 Z3273 63)⟩,⟨⟨Z720,Z4099,Z720,Z720⟩,Z1501,Z2311,Z3591⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,(R u82 Z1010 82),(R u34 Z1801 34),Z2681⟩,⟨⟨(R Z374 u16 16),Z3959,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1200,Z1991,(R (R Z2990 u57 57) u62 62)⟩,⟨⟨Z568,Z4042,Z568,Z568⟩,Z1375,(R u98 Z2163 98),Z3357⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4118,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1542,(R Z2376 u112 112),Z3635⟩⟩,⟨⟨⟨Z244,Z3901,Z244,Z244⟩,Z1070,Z1854,(R u125 Z2744 125)⟩,⟨⟨(R u1 Z420 1),Z3976,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,(R u48 Z2029 48),(R Z3096 u59 59)⟩,⟨⟨Z632,Z4060,Z632,Z632⟩,Z1407,(R (R Z2219 u111 111) u123 123),Z3463⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4143,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1649,(R u48 Z2449 48),Z3718⟩⟩,⟨⟨⟨Z310,(R Z3920 u76 76),Z310,Z310⟩,(R u82 Z1115 82),Z1901,Z2802⟩,⟨⟨(R Z484 u2 2),Z3995,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1277,Z2065,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z660,Z4077,Z660,Z660⟩,Z1452,Z2252,Z3539⟩,⟨⟨Z924,(R Z4159 u57 57),Z924,Z924⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
