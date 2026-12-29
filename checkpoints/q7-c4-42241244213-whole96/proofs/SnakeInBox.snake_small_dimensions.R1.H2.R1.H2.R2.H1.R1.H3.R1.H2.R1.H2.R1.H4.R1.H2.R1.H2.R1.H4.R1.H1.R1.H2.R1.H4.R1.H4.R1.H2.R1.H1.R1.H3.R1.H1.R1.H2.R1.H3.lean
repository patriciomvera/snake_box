import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 15637881001) (lf 6241787981) (lf 3391773)) (node (lf 936836693155217544) (lf 97318457409704) (lf 14564368595) (lf 3490135)) (node (lf 84122774184073) (lf 3825639449) (lf 14832803997) (lf 102264245534736)) (node (lf 10671571094) (lf 1745101) (lf 202317119488048) (lf 10671571094))) (node (node (lf 13356032135) (lf 102815948431499) (lf 5302214727) (lf 3244331)) (node (lf 14161207443) (lf 133603213615283) (lf 52232641470487) (lf 3309923)) (node (lf 32437673615379) (lf 11584834534455804051482) (lf 16242229475) (lf 126454038577176)) (node (lf 88521290514584) (lf 127008023109831) (lf 7852679253) (lf 88521290514584))) (node (node (lf 11476885643) (lf 11879686315) (lf 114912858284177) (lf 3359035)) (node (lf 30238650327059) (lf 12416622771) (lf 118211594469526) (lf 3375473)) (node (lf 120407194820755) (lf 4094074909) (lf 7047274537) (lf 128653464518686)) (node (lf 56628540137479) (lf 15638143177) (lf 2007261) (lf 56628540137479))) (node (node (lf 3154370571) (lf 11812593834) (lf 133604958691475) (lf 3293509)) (node (lf 118209782161559) (lf 101717107957911) (lf 12765570287405265141786) (lf 3473785)) (node (lf 6936696433977169445004) (lf 4228309023) (lf 129207851638955) (lf 119859250413626)) (node (lf 1035927981128999046) (lf 129207314784459) (lf 3326211) (lf 1035927981128999046)))) (node (node (node (lf 1204363) (lf 32438747504683) (lf 14832738507) (lf 3490079)) (node (lf 7674638256168252833928) (lf 1466419) (lf 14832836821) (lf 3391835)) (node (lf 119307280490633) (lf 466969) (lf 6376087631) (lf 1179664)) (node (lf 2214846493) (lf 56630151028807) (lf 1666395641519816754) (lf 2214846493))) (node (node (lf 92919001325703) (lf 129204361715851) (lf 114912858300615) (lf 3440943)) (node (lf 7748434236364146507923) (lf 133602945163411) (lf 12617996333166656897046) (lf 3424615)) (node (lf 50031738740763) (lf 103916399648923) (lf 1612345848116297798) (lf 119857237147676)) (node (lf 160532187676712) (lf 963883583378350214) (lf 16443662517) (lf 160532187676712))) (node (node (lf 86321394720907) (lf 12685025453) (lf 50033618231379) (lf 3522875)) (node (lf 47830836371463) (lf 12685090997) (lf 5973401625) (lf 3539313)) (node (lf 120409073868947) (lf 12685107381) (lf 15638249672) (lf 117659421818926)) (node (lf 100617059377319) (lf 1663051) (lf 1810621) (lf 100617059377319))) (node (node (lf 5301854215) (lf 3288719405) (lf 133605361344659) (lf 3342663)) (node (lf 100615985488007) (lf 101167352135846) (lf 120960977617098) (lf 3416479)) (node (lf 8117414155484147122316) (lf 4094042145) (lf 129207784521898) (lf 117661569302606)) (node (lf 3825606697) (lf 120410416439435) (lf 3482023) (lf 3825606697)))) (node (node (node (lf 319495) (lf 58827026554891) (lf 15906513101) (lf 3178789)) (node (lf 3422740499) (lf 63225610002451) (lf 16443416725) (lf 3178845)) (node (lf 7969714099905612644488) (lf 101717040857256) (lf 6375989279) (lf 86871619387416)) (node (lf 2214830105) (lf 56630687883271) (lf 134706483716275) (lf 2214830105))) (node (node (lf 900812294652502150) (lf 1053944578930204810) (lf 13960339654) (lf 3277107)) (node (lf 99516339658901) (lf 1089973376486105234) (lf 119311441748167) (lf 3391851)) (node (lf 102815008792731) (lf 103366643826858) (lf 127008828350631) (lf 95668115193886)) (node (lf 12081004712) (lf 5973352521) (lf 7852466233) (lf 12081004712))) (node (node (lf 112710479126669) (lf 1433647) (lf 50033618214931) (lf 3440961)) (node (lf 87421443301523) (lf 1499191) (lf 119311374647496) (lf 3228021)) (node (lf 8043618172539944263826) (lf 12685058205) (lf 59930565173323) (lf 102266795671606)) (node (lf 127005875314855) (lf 50033081278475) (lf 25636356158) (lf 127005875314855))) (node (node (lf 1187857) (lf 401455) (lf 1089990970954113170) (lf 3490127)) (node (lf 6715326495144419672198) (lf 1515577) (lf 120410617757850) (lf 3441023)) (node (lf 2214846487) (lf 1441185969646010400) (lf 1639370194860736556) (lf 1753174)) (node (lf 11879653543) (lf 981897982156300426) (lf 3211529) (lf 11879653543)))) (node (node (node (lf 10134560903) (lf 10994736881380184383498) (lf 8707854109071898132620) (lf 3309861)) (node (lf 10403094675) (lf 102816619602099) (lf 48934106587159) (lf 3318163)) (node (lf 1269787) (lf 33539064487963) (lf 194621209362531) (lf 113259898847256)) (node (lf 88521357631641) (lf 127007486189767) (lf 134156727894194) (lf 88521357631641))) (node (node (lf 614411) (lf 7315234859) (lf 5436465225) (lf 3424567)) (node (lf 1237015) (lf 4094107701) (lf 118761685926086) (lf 3178861)) (node (lf 102814874558603) (lf 1548349) (lf 127008761233574) (lf 117658348077086)) (node (lf 56628540153895) (lf 15638012103) (lf 206715971371064) (lf 56628540153895))) (node (node (lf 2080514055) (lf 11142112670088899674150) (lf 120410953392339) (lf 3178821)) (node (lf 100615985504407) (lf 11437260579666835947542) (lf 50033349713947) (lf 3252619)) (node (lf 1286173) (lf 516143) (lf 1630362445917274154) (lf 1490998)) (node (lf 127005338427527) (lf 12175328513094859710474) (lf 3227907) (lf 127005338427527))) (node (node (lf 114910844559501) (lf 401449) (lf 6241853525) (lf 3342675)) (node (lf 1253401) (lf 3825655833) (lf 121510733455517) (lf 83572547584016)) (node (lf 87971601793174) (lf 630857) (lf 7315726417) (lf 1917034)) (node (lf 12416589993) (lf 5436448843) (lf 3277077) (lf 12416589993))))) (node (node (node (node (lf 141838208024582) (lf 15637749897) (lf 7315529805) (lf 3359007)) (node (lf 936845489248239752) (lf 97318457409680) (lf 14832804051) (lf 3539287)) (node (lf 119307280507029) (lf 466997) (lf 14832738461) (lf 113259361976336)) (node (lf 1318945) (lf 14228750536) (lf 1990771) (lf 1318945))) (node (node (lf 891803995751907463) (lf 129205167038635) (lf 6375989323) (lf 3309867)) (node (lf 12013756563) (lf 133602810945683) (lf 52232641372183) (lf 3342691)) (node (lf 50029859659795) (lf 11584834534455803985946) (lf 16242262243) (lf 86871887822876)) (node (lf 88521290514576) (lf 118211393151111) (lf 7852679221) (lf 88521290514576))) (node (node (lf 13624369291) (lf 12684992683) (lf 114912791199944) (lf 3391803)) (node (lf 47830836371475) (lf 12685058227) (lf 1777753) (lf 3441009)) (node (lf 102815008776331) (lf 4094009373) (lf 860233) (lf 133051511095326)) (node (lf 10846928735012546469894) (lf 14564270217) (lf 2007229) (lf 10846928735012546469894))) (node (node (lf 5301854219) (lf 11812593830) (lf 133605361377491) (lf 3342661)) (node (lf 100615985488019) (lf 101717107859607) (lf 121510733439179) (lf 3539321)) (node (lf 8117288054694580748428) (lf 4228243487) (lf 129758144512202) (lf 1523770)) (node (lf 1035927981531652230) (lf 120410282221707) (lf 3350935) (lf 1035927981531652230)))) (node (node (node (lf 9799024774) (lf 58827026571307) (lf 15906480331) (lf 3522847)) (node (lf 1204243) (lf 32439284441139) (lf 16443449557) (lf 3440987)) (node (lf 119309428007061) (lf 101717107974297) (lf 6376087583) (lf 126453501706256)) (node (lf 18144022437905) (lf 56630687899719) (lf 1666395641519685682) (lf 18144022437905))) (node (node (lf 92919001391241) (lf 129205167022219) (lf 114363102478534) (lf 3457327)) (node (lf 10182981059645553156114) (lf 133603213598867) (lf 12617969311018801217558) (lf 3457383)) (node (lf 85232590831888008332066826) (lf 103916399583387) (lf 1612345848116297766) (lf 1277980)) (node (lf 1417385) (lf 1035941177416278150) (lf 134706416484532) (lf 1417385))) (node (node (lf 112709673787531) (lf 11879686285) (lf 63227757764691) (lf 3277117)) (node (lf 47832447049751) (lf 12416622741) (lf 12691760790363645214744) (lf 3391859)) (node (lf 120409073868939) (lf 103916399599773) (lf 15638249640) (lf 1425454)) (node (lf 96218610196615) (lf 50033081294923) (lf 16443482301) (lf 96218610196615))) (node (node (lf 5301985311) (lf 3288719405) (lf 981902380739747986) (lf 3244363)) (node (lf 118208171532423) (lf 101167352135830) (lf 990912328639266970) (lf 3359103)) (node (lf 8117414157133615890572) (lf 3825606689) (lf 1941613) (lf 1687630)) (node (lf 7046832169) (lf 129206509461643) (lf 3514795) (lf 7046832169)))) (node (node (node (lf 581639) (lf 58827831861259) (lf 14027432077) (lf 3195173)) (node (lf 5570224147) (lf 63225878437907) (lf 9003002018649834406036) (lf 3244381)) (node (lf 7969822186296669536392) (lf 101716906541208) (lf 1859683) (lf 95667712540696)) (node (lf 2214830097) (lf 12027664488512367419398) (lf 134706483585203) (lf 2214830097))) (node (node (lf 1138699) (lf 1417261) (lf 13893189830) (lf 3309875)) (node (lf 117108525703317) (lf 3825639475) (lf 119311441748119) (lf 3441003)) (node (lf 120407194837147) (lf 103366643826842) (lf 127558852821190) (lf 100066161770526)) (node (lf 1368103) (lf 7047028745) (lf 7047159865) (lf 1368103))) (node (node (lf 918828892453707914) (lf 3288719403) (lf 63227757748243) (lf 3473729)) (node (lf 100615582834835) (lf 31339772796951) (lf 119311240331416) (lf 3277173)) (node (lf 8043618172539944263818) (lf 12684992669) (lf 58830516477995) (lf 113261912113206)) (node (lf 127004935774343) (lf 58829174300683) (lf 3162371) (lf 127004935774343))) (node (node (lf 5436088337) (lf 3288702993) (lf 1744981) (lf 3244369)) (node (lf 7895918115861830975622) (lf 3825655861) (lf 1810525) (lf 3473791)) (node (lf 2080595991) (lf 1441185969645944864) (lf 15906726093) (lf 1785946)) (node (lf 12416524455) (lf 1053955576194228362) (lf 3211535) (lf 12416524455)))) (node (node (node (lf 11208302727) (lf 102816082665643) (lf 1695823) (lf 3326245)) (node (lf 12013707411) (lf 100617462112403) (lf 52232775721031) (lf 3514795)) (node (lf 32437673631771) (lf 33539064422427) (lf 194621209395299) (lf 117657945423896)) (node (lf 88521357631633) (lf 113812943986823) (lf 134156727763122) (lf 88521357631633))) (node (node (lf 10403029131) (lf 4094042157) (lf 5436465169) (lf 3473719)) (node (lf 30238650343447) (lf 3825639445) (lf 972895731106496662) (lf 3244397)) (node (lf 120407060603019) (lf 4094124085) (lf 1908841) (lf 119857371365406)) (node (lf 30239724199943) (lf 13490512009) (lf 206715166064696) (lf 30239724199943))) (node (node (lf 3154255879) (lf 97318524510375) (lf 133605092925651) (lf 3195205)) (node (lf 118208171548823) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 516127) (lf 1630361895557480490) (lf 126456051843126)) (node (lf 127005875298439) (lf 120410416455883) (lf 3260675) (lf 127005875298439))) (node (node (lf 114910844559497) (lf 401425) (lf 7852466261) (lf 3359063)) (node (lf 48932092911641) (lf 466999) (lf 14832853197) (lf 86871082516496)) (node (lf 87971601793174) (lf 178126521466952) (lf 202317388120144) (lf 1982578)) (node (lf 11879653513) (lf 6241755211) (lf 3211543) (lf 11879653513))))) (node (node (node (node (lf 1138823) (lf 8560118009301034123400) (lf 7315628109) (lf 3408159)) (node (lf 936845490254913676) (lf 97318457376912) (lf 16443416787) (lf 3211609)) (node (lf 101715631349911) (lf 3825541145) (lf 995415378645057692) (lf 117657408552976)) (node (lf 18144022470681) (lf 1630279) (lf 64329148555347) (lf 18144022470681))) (node (node (lf 9740205152083120300038) (lf 102816082649227) (lf 6375989319) (lf 3359023)) (node (lf 14161240211) (lf 102816619585683) (lf 12617996333166656897094) (lf 3359079)) (node (lf 32437673615371) (lf 11584834533905444192282) (lf 1892455) (lf 100066027552796)) (node (lf 88521290481808) (lf 127007486173319) (lf 1675403390463148084) (lf 88521290481808))) (node (node (lf 13624500363) (lf 11611234445) (lf 114912656949392) (lf 3440955)) (node (lf 47832446984211) (lf 12148170901) (lf 5973401685) (lf 3457393)) (node (lf 120407194820747) (lf 11658617006051033448476) (lf 860201) (lf 100067235512366)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 1941725) (lf 10847144907794660253702))) (node (node (lf 5301985291) (lf 11745444006) (lf 120410953375891) (lf 3162439)) (node (lf 118208171532435) (lf 100617327796375) (lf 121510733439131) (lf 3187075)) (node (lf 8117414157133615939732) (lf 4094107697) (lf 129758144512170) (lf 126456320278586)) (node (lf 3288670247) (lf 129206375243915) (lf 3416479) (lf 3288670247)))) (node (node (node (lf 1105927) (lf 32438747488267) (lf 13758980237) (lf 3178785)) (node (lf 3422724115) (lf 32439284424723) (lf 14564368533) (lf 3490139)) (node (lf 119309428072601) (lf 101717107875993) (lf 6376054863) (lf 128652524994576)) (node (lf 2214846489) (lf 56630687948871) (lf 1666395090623021106) (lf 2214846489))) (node (node (lf 110511187435657) (lf 837765199746654346) (lf 114363102478534) (lf 3522863)) (node (lf 86321931657363) (lf 837769598330101906) (lf 12617996333166656798742) (lf 3539303)) (node (lf 87421711769747) (lf 102816351084699) (lf 1612345848116068390) (lf 126454307012636)) (node (lf 1482921) (lf 1035945575462789254) (lf 7852597337) (lf 1482921))) (node (node (lf 112710479093899) (lf 15906250925) (lf 63228026200147) (lf 3350935)) (node (lf 47832446984199) (lf 16443187381) (lf 119311441764505) (lf 3424627)) (node (lf 6862900449933387776138) (lf 12685107373) (lf 15638003880) (lf 126455514972206)) (node (lf 127005338443943) (lf 58829979623499) (lf 134156258083004) (lf 127005338443943))) (node (node (lf 9961593097067841011718) (lf 3288719401) (lf 1089988771796639890) (lf 3342667)) (node (lf 118209782210711) (lf 101167352037526) (lf 120960977617050) (lf 3383707)) (node (lf 1302559) (lf 11806195463340117327904) (lf 7315742797) (lf 126457662455886)) (node (lf 3825541129) (lf 129207314768011) (lf 3547567) (lf 3825541129)))) (node (node (node (lf 2617434119) (lf 10994520702001000833034) (lf 15906611405) (lf 3227941)) (node (lf 3422773267) (lf 11289920813158069854226) (lf 1761367) (lf 3277149)) (node (lf 7969822190145161576584) (lf 1531963) (lf 63229100089443) (lf 100065759117336)) (node (lf 2214797329) (lf 12027736546106405347334) (lf 133605898215603) (lf 2214797329))) (node (node (lf 221195) (lf 3288703019) (lf 1712209) (lf 3359031)) (node (lf 954862087250813074) (lf 4094074931) (lf 119311441649815) (lf 3457387)) (node (lf 102814874558611) (lf 103366643761306) (lf 127558852821158) (lf 102265185058846)) (node (lf 30239724216359) (lf 14027399367) (lf 206715971502168) (lf 30239724216359))) (node (node (lf 918828892453732493) (lf 3288719399) (lf 12470512451469814947858) (lf 3522881)) (node (lf 118207768879251) (lf 30239992635415) (lf 1794139) (lf 3309941)) (node (lf 8043618171440365453450) (lf 516155) (lf 1630362445917470794) (lf 117659958689846)) (node (lf 100617059360903) (lf 58829979607051) (lf 3187075) (lf 100617059360903))) (node (node (lf 5436219409) (lf 401453) (lf 5973385299) (lf 3162451)) (node (lf 7896026202252887867526) (lf 3825655861) (lf 1567303803253391388) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 1441185969377509408) (lf 15906726061) (lf 128657491050586)) (node (lf 11342766217) (lf 1053962173263995018) (lf 3244303) (lf 11342766217)))) (node (node (node (lf 11208417415) (lf 96218878664843) (lf 5436465227) (lf 3162407)) (node (lf 10403111059) (lf 133602945179827) (lf 52232775720983) (lf 3162467)) (node (lf 50029859676187) (lf 94902964506261946789871642) (lf 133606435250403) (lf 119856968712216)) (node (lf 88521357598865) (lf 127008023060679) (lf 133605831098546) (lf 88521357598865))) (node (node (lf 11476770955) (lf 7315267629) (lf 12396576851988690042896) (lf 3506487)) (node (lf 47830836387863) (lf 7852204085) (lf 118761685926038) (lf 3342701)) (node (lf 120409073885339) (lf 4094124077) (lf 860263) (lf 1294366)) (node (lf 56628540203047) (lf 14564335817) (lf 1693417238545760312) (lf 56628540203047))) (node (node (lf 3154370577) (lf 96768768688294) (lf 118211795902611) (lf 3227973)) (node (lf 100615582834823) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3424633)) (node (lf 121506840682651) (lf 4228341791) (lf 130307900334283) (lf 128655075131446)) (node (lf 819750800968704134) (lf 129206509478091) (lf 3285391) (lf 819750800968704134))) (node (node (lf 114910844690577) (lf 97318524526737) (lf 7852499029) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 3825655849) (lf 121510733389981) (lf 95667175669776)) (node (lf 10738720922) (lf 1679561) (lf 202317388120112) (lf 128658296356966)) (node (lf 15637815465) (lf 7315497035) (lf 3522841) (lf 15637815465))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 14027432139) (lf 3440927)) (node (lf 936845490254913672) (lf 97318323159184) (lf 14295916693) (lf 3342681)) (node (lf 119307280507017) (lf 466985) (lf 6376087639) (lf 119856431841296)) (node (lf 18144022470673) (lf 47834058006599) (lf 1666395641519816786) (lf 18144022470673))) (node (node (lf 84122371432583) (lf 129205167055019) (lf 12322848423588720623686) (lf 3408175)) (node (lf 14161436819) (lf 133603213631667) (lf 103366625961301253300994070) (lf 3408231)) (node (lf 50029859659787) (lf 103916399648939) (lf 57731273252903) (lf 102265050841116)) (node (lf 88521156264080) (lf 127008023044231) (lf 16443662549) (lf 88521156264080))) (node (node (lf 909820593553113227) (lf 15906218155) (lf 1728595) (lf 3473723)) (node (lf 30238650327047) (lf 16443154611) (lf 5973401673) (lf 3482023)) (node (lf 120409073901723) (lf 103916399665309) (lf 128108608430249) (lf 102266258800686)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 1941693) (lf 10847144912192706764806))) (node (node (lf 3154370567) (lf 1450033) (lf 133605092909203) (lf 3211591)) (node (lf 118209782145171) (lf 828762948696850582) (lf 120410684874907) (lf 3219847)) (node (lf 8117414157133615939724) (lf 4094107681) (lf 129758144315562) (lf 128655343566906)) (node (lf 3825541159) (lf 129207314800843) (lf 3449251) (lf 3825541159)))) (node (node (node (lf 188423) (lf 58827831894059) (lf 14832771277) (lf 3244321)) (node (lf 5570207763) (lf 63225878470707) (lf 16443482325) (lf 3539291)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 6376054815) (lf 133050571571216)) (node (lf 2214846481) (lf 47834057990151) (lf 134706483716307) (lf 2214846481))) (node (node (lf 900812294115631238) (lf 1053937981860438154) (lf 13960339658) (lf 3162419)) (node (lf 117108257235091) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 3359083)) (node (lf 87421711769739) (lf 846779546229620890) (lf 1612345298024710182) (lf 128653330300956)) (node (lf 1482925) (lf 5973286983) (lf 7852597305) (lf 1482925))) (node (node (lf 95118293082253) (lf 12684992653) (lf 63228026216531) (lf 3375425)) (node (lf 84023517546404981246148614) (lf 16443220149) (lf 119311441666201) (lf 3539315)) (node (lf 8043492070650799079562) (lf 12685107357) (lf 1925227) (lf 128654538260526)) (node (lf 100616656707719) (lf 58829979639883) (lf 778303) (lf 100616656707719))) (node (node (lf 9961593105863934033926) (lf 3288719401) (lf 1089990970819895442) (lf 3408207)) (node (lf 118209782145159) (lf 100617260679318) (lf 120960977551514) (lf 3408255)) (node (lf 2214846491) (lf 1441185969646010416) (lf 7315742765) (lf 119861129461846)) (node (lf 7046897705) (lf 1053962173398221003) (lf 3383707) (lf 7046897705)))) (node (node (node (lf 4765048839) (lf 10994736874783114616842) (lf 14832738445) (lf 3260709)) (node (lf 10134659219) (lf 11289920815357093109778) (lf 48934106587207) (lf 3342685)) (node (lf 7969822190145161560200) (lf 33539064487979) (lf 194620672491619) (lf 102264782405656)) (node (lf 10625473221738958618640) (lf 118211393167559) (lf 134156727894226) (lf 10625473221738958618640))) (node (node (lf 352267) (lf 4094009387) (lf 5436465229) (lf 3408183)) (node (lf 954862087519248530) (lf 7852171315) (lf 118211661586583) (lf 3539307)) (node (lf 120407060603027) (lf 102816283967642) (lf 127558852591782) (lf 113260301500446)) (node (lf 56628003282983) (lf 14564270279) (lf 206715971502136) (lf 56628003282983))) (node (node (lf 2080514059) (lf 3154468903) (lf 12470512453668838203410) (lf 3547567)) (node (lf 87421443301511) (lf 11437260579666835947558) (lf 51133398278219) (lf 3342709)) (node (lf 8043618172539877081226) (lf 516151) (lf 1630362445917470762) (lf 119858981978166)) (node (lf 127005875364007) (lf 12175256455500821782538) (lf 3195139) (lf 127005875364007))) (node (node (lf 82209907429036952849055752) (lf 3288670225) (lf 6241820755) (lf 3293523)) (node (lf 7896026205551422750854) (lf 3825655849) (lf 14832853205) (lf 3539327)) (node (lf 88521357615255) (lf 1441184869865881632) (lf 130307833036972) (lf 1884262)) (node (lf 15637749927) (lf 1053962173398212746) (lf 3490065) (lf 15637749927)))) (node (node (node (lf 13355901063) (lf 129204361732267) (lf 5436465223) (lf 3211559)) (node (lf 12013723795) (lf 102816485367955) (lf 48934106488855) (lf 3260771)) (node (lf 50031738724379) (lf 11584834534455804051498) (lf 15705358563) (lf 1245208)) (node (lf 88521223381137) (lf 118210990497927) (lf 2007157) (lf 88521223381137))) (node (node (lf 13624254603) (lf 7315365933) (lf 114912858316945) (lf 3522871)) (node (lf 47832447000599) (lf 7852236853) (lf 118761685827734) (lf 3285391)) (node (lf 102815008776339) (lf 4094124061) (lf 7047274569) (lf 126454441230366)) (node (lf 56628003266567) (lf 15638077641) (lf 2007277) (lf 56628003266567))) (node (node (lf 5301985297) (lf 96768768688294) (lf 133605361361107) (lf 3260741)) (node (lf 118207768879239) (lf 101717107957927) (lf 12765570287955624935450) (lf 3449251)) (node (lf 121506572230797) (lf 4228309039) (lf 130307900137643) (lf 113262180548666)) (node (lf 1035923583082487942) (lf 113813212455051) (lf 3293443) (lf 1035923583082487942))) (node (node (lf 792721505079361672) (lf 97318524493969) (lf 7852433429) (lf 3473751)) (node (lf 84628054252200188107210760) (lf 3825655833) (lf 14832853149) (lf 100065222246416)) (node (lf 10738720918) (lf 1745097) (lf 202317387923504) (lf 10738720918)) (node (lf 12416524425) (lf 5167996941) (lf 3277083) (lf 12416524425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf23bfc4630971 0xe0a3c0c27b04e2 0x10c41ee8783877a 0x10d421747858866) (w 0x10cc1da842e8f0f 0x1e2e06f800a8f13 0xe5c25c84bf08ce 0x1e361f583dd0706)) (q (w 0x1d343c7c05d0e15 0x17bc35285290e7e 0x1e463c085810d82 0x180a3c9c6ed0d49) (w 0x1b7c31447958dda 0x14f43bb47978d52 0x10d421f87910f33 0x2c1148791885e))) (q (q (w 0xe841c280d501b6 0x12f428985670746 0xe0c1ee85630b1e 0x130c2df85a7072e) (w 0x5a421f81a68f37 0x3c405a842f02fa 0x1e760048041007a 0x5d23cfc6ed0c9d)) (q (w 0x2a3d0c35b0252 0x1e7607680e50f3a 0x1e423d1c43f085d 0x159c3ce85630a26) (w 0x17a4370479187ba 0x14a417d86ab0b6e 0x1952370c7770eb2 0x1e6437046558bda)))) (q (q (q (w 0x8a400580e70dc3 0x163c25e879b0f22 0xf742b385630a26 0xe841cb83a30706) (w 0x17042df859f070a 0x130c2d485a70b86 0x1e6e36f86dc8f23 0x1b7c361479d8ca2)) (q (w 0x16dc3d2c5810dba 0x1c243cc82fb04f6 0x10c421a84410eb2 0xe0c00e80ef0a72) (w 0x158c1f583dd0016 0x12e425f84670b1e 0x16fc2cf84c30f22 0x9ec1ba47918b4e))) (q (q (w 0x11040c687090f4f 0x1ea607584310e7a 0x5d43d5c1290ec5 0x1cf4199850b031a) (w 0x1ea400580e5013a 0xf9c1ee87730706 0x134a3d6c0b907d6 0x10ac2c784b9077a)) (q (w 0x1ebe2d385bf0ac6 0x182c2dc85ed0dc5 0x1ea4005809f0f5a 0xe0c1f583090b3e) (w 0x147429947a987ba 0x1ece29d87990f63 0x1d8a3dac3bf0861 0xd641aa874b044e))))) (q (q (q (q (w 0x1ea43c284be8f6f 0x170c2df85650f6e 0x16f436e85e70ca2 0x1c7c184859f0f66) (w 0x1ea63d785a70f22 0xcc43dbc3550ec5 0x16442b084c10f5a 0x180c32887a90b1e)) (q (w 0x1b6c36e85ef0bce 0x1c7c18487af0b7a 0x1e442d385c30b3e 0x1e1425c45bd8f66) (w 0x1e1626783828c07 0x163c2b183dd0f1a 0x180e2d385bf0c06 0x1d12312c6ed0c49))) (q (q (w 0x1b6a3c6c35906ae 0x14f42da47a98f2a 0x16f630185bc8f5b 0x17bc301c6eb0ba1) (w 0x1ee637686da8f5f 0x14a43ddc7930db5 0x19023dec53d0f5a 0x1a6430c46418dda)) (q (w 0x1efe1bd81a90cc2 0x16e43e0c7af0db5 0x1f162f486aa8f87 0x87c0ef47c78a5e) (w 0xbbc17581f30362 0x144c3de87768f93 0xe5c1c183dd0ac6 0x1e442de83850742)))) (q (q (q (w 0x16f62d385bf0b3e 0x1e461cc87b50a65 0x18d23dac7c10f59 0xf9c27447b98f72) (w 0x16dc3d481748f7b 0x16f62de87708f53 0x10ca3e0c3850865 0x7dc2a647cb896e)) (q (w 0x1f3e1d184328f9b 0x10c23e8c46309d1 0x1f4e1cb84b9077a 0x10c43eac4070f05) (w 0x1f6620384308faf 0x1bac3edc6ed0d81 0x1f7629e85d10b02 0xe0a2dec5bd0ef1))) (q (q (w 0x1f8621f87df8882 0x180a3f1c0a30b39 0xeb2301c5ef06aa 0x14743f2c4330f12) (w 0x1f9e00283eb0ac6 0x144c2c882ef0dc1 0x7c1c183dd0ac6 0xe141d2839b0042)) (q (w 0x1f9c00585a70b3e 0x182a370c5bf092a 0xf743ef460b8bda 0x1aea3efc4330862) (w 0x15c430a86bb8db2 0x1aec32e47e98352 0x17da35dc37b0ae2 0x89c13245f78d36)))))) (q (q (q (q (q (w 0x9623f6c1d50fd7 0x1e943d647ef837a 0x13a42c785628f4b 0x1fc62e085bf07ce) (w 0x1b0c2c084350861 0x1b0e13d86dd0bce 0x160412c86250d81 0x15941ac8435040e)) (q (w 0x7542c8874b0862 0x37417682eb0366 0xbc417d871f0eb2 0x1b0c3d685b70992) (w 0x167c3d9877704f6 0x16fc24a87e70016 0xa9c19846c38dc2 0x1f7c36187088dbb))) (q (q (w 0x169c3bc85bd0dc2 0x7dc3c8854c8d87 0x1b0c28e85330a72 0x1b0e2de87790dc2) (w 0xe0a370c27106e9 0x14742b183dd0f22 0x1f223c8c5bf0b4e 0x1e443bb47b38552)) (q (w 0x1f9e06987c88fbf 0x17ac3f9c6f50ba1 0x5f23fbc6090feb 0xcca3fcc17f013a) (w 0x1eca3fdc2ab027e 0xbec38f875901a2 0x1b6c3d685b70992 0x167c2e886eb0bde)))) (q (q (q (w 0x141c3cc80070b52 0x1c7c3f387588f67 0xc9426482fb0512 0x1b6c32187ad0b6e) (w 0x1bac37785ef0bca 0x1c2cf81290ba2 0x1ea22f2c507040e 0x6243ac82fb0196)) (q (w 0x4d404e872b0f92 0x1d8c15583330232 0x141c3d9873d0bca 0x170c2cf87990ee6) (w 0x1e4400387f10b52 0x89c39a45e58fbe 0x38c3e447a98e62 0x1ea43fd87510552))) (q (q (w 0xd641ad835506ae 0x16a42e187910bca 0xba43ac45e5800e 0x14ac17882fb0366) (w 0x179c36d86a90b6e 0x174437586f10bde 0x1ddc3cc87730a0e 0x144c2cf876306aa)) (q (w 0x170c19885bf0aca 0x17942b2851d0b22 0x1fc42df85bd0d86 0x35c0bf45918ef2) (w 0x16fe3f0842a8b7b 0x1d422f2c0df097d 0x1dca2f7c35506ae 0x10ca361c7710a0e))))) (q (q (q (q (w 0xfa421947918fae 0x14dc10082e88f53 0x142c39e47b383a2 0x63c38447c98ee6) (w 0xd641aa87468faf 0x1f7e2d985808e8f 0x2a3f3c1d90a6d 0x1b9431747f18556)) (q (w 0xa560d482950c22 0xb5a317c0ed0301 0x15142be47fb85f6 0x6c01847fd84de) (w 0xed41de84be8063 0x1a963ed86a48fff 0xb0415648018af6 0x2016320864e9007))) (q (q (w 0x14d2403c6d90cb9 0xd3c199480983ae 0x203606d817e9017 0xdca407c30d021d) (w 0x1a6c338481186aa 0x18e62f386388ce3 0x1d8a409c6e90c85 0x4bc0054815869e)) (q (w 0xe842154817825a 0x1bc637885d09033 0x206e27d83db09dd 0x18aa3c2c4cd0f09) (w 0x14343b8462b8bd2 0x2c1f480468a1b 0x240a8481d8ed6 0x1bb431a415182a6)))) (q (q (q (w 0x18d63ce85b882a7 0x193a40fc6551021 0x208e16d882182a6 0x182416d85eb0c79) (w 0x19f636f867c904b 0x20a625688278c0e 0x1b6c33dc6ed0cf5 0x20b631c86069057)) (q (w 0x982316c5ed0c59 0x75c177421d843a 0x20c627d8382905f 0x1d622f5c5eb0c11) (w 0x1774318460985f6 0xdea2eec617052e 0x178c30d48338cb2 0x89413245e38352))) (q (q (w 0xcc416f82648c37 0xd5c39942df8436 0x20de287873c906b 0x20e619980410661) (w 0x1d2c41dc2250015 0x50c09f800a907b 0x2106113825e907f 0x159a421c1430301)) (q (w 0xd5c3ac4845844e 0x2126076817e908f 0x1592425c8130c6d 0x5040bd484d8a3a) (w 0x21460eb8262909f 0x10c2429c6e90d11 0x1aa42964855872e 0x1f1433f45e78bce))))))) (q (q (q (q (q (q (w 0xdb233fc4ad0a5a 0x13a21b6c7591046 0x75c132485787d2 0x10bc1d6804510b3) (w 0x1e7c375485b8862 0x1cc2375c5d106e6 0x14b2398c35b06b2 0x20dc3b8479f8a7a)) (q (w 0x217628a8740906f 0x1dec42fc5150ef1 0x218e112826090c3 0x2196266845d0979) (w 0x1b1237ac69b0de9 0xe0422246c58bd2 0x1bb4357486786fe 0x21a61d284308ddb))) (q (q (w 0x1b32435c26704c5 0xf403f46cd8dbe 0x1abe3ed86ae90db 0xc423edc3a30861) (w 0xcca437c1ab035e 0x17b43674871854a 0x21d6096817a90e7 0x16ea1e3c201078d)) (q (w 0xb2419948778db6 0x86c13048798582 0x21f6402832090f7 0x7e40d8487f86e2) (w 0x1dac28487729103 0x221637285d29107 0x221e0d480030c22 0x1b2a105c20b0422)))) (q (q (q (w 0x1ba435348898dd2 0x128c2c6852f0d96 0x123405b44a18942 0x128e14482e6816f) (w 0x174e2ea85d30005 0x10c22eac8130d4d 0x212c16e46cb803e 0x22360a0800a9117)) (q (w 0x223e16d87b90b75 0xc8a448c2410461 0x11419b4893900a 0x173c1478324912b) (w 0x17b62f68648912f 0x18ea324c0e50301 0xfac21945e98bd2 0x10402185689133))) (q (q (w 0x22761f384329137 0x143436183e70ed5 0x228617d8374913f 0x1cf2451c53d0b75) (w 0xf9c288c76b0a22 0x81c13248a58f92 0x173c19f887e914f 0x22a6113826090ff)) (q (w 0x21fa425c84b05ad 0x13dc41848ab851e 0x1daa456c4e91063 0x208416c48af8a1a) (w 0x1b1c35a48b186e2 0x225c2ad86470d6b 0x191e3bd8763041e 0x90c363c24904c1))))) (q (q (q (q (w 0x22d60f882609167 0xb5c2f4c5e90d55 0x225a355c5cf0a5e 0xc822eac52f0baa) (w 0x1ba435848b7851e 0x22e6242846c8d63 0x19d245dc13f0ec5 0xf9c27846758dca)) (q (w 0x22fe29d85ba917b 0x6023d3c5cf0f4d 0x1b7c35448c1803a 0x1b7e1d084328d53) (w 0x230e00e80210981 0x12f4462c4890705 0x16323ffc40f0ffe 0xb7428a863f10e6))) (q (q (w 0x231e020826090e7 0x602464c021097d 0x6bc14348cb8282 0x233e1d184c0919b) (w 0xa0a468c1ab0625 0x1b02141c2850356 0x10c217428582a6 0x14b42f482da91a7)) (q (w 0x1604352852c8bd3 0x23562cf85b68d4b 0x156246bc22904c9 0x7cc0ef48d98d6a) (w 0xbbc46ec2eb11b7 0xc442865891bf 0xa34443465986f6 0x5140be48858516)))) (q (q (q (w 0x238e289859891c3 0xcda472c2a705dd 0x10c21948e7854e 0x23ae23184bc91d3) (w 0x165a2f2c7850bc9 0x21f440848ed891e 0xf9c215487d867e 0x13041db84bc91df)) (q (w 0xb64410837491e3 0x1d1402e86fe9043 0x17762ee81a88e8b 0x23ce278840909d9) (w 0x23d628780bd02e9 0xbaa47bc2a70b39 0x1ba430248f98536 0x23f642986ee91f7))) (q (q (w 0x196247fc5d109b6 0x14da480c3cb07a2 0xfca481c3bf076a 0x241627684e90086) (w 0x241e16385930b55 0xcca31ac63506e1 0x23ec3444909828e 0xdec40386728d13)) (q (w 0x112432c443d887a 0x47426f467388a2 0x46c0ba4807879e 0x66c3fc435d86ba) (w 0x242e1d084c091f7 0x992486c5910b35 0x1bbc2e848b5916a 0x1fd63fa868c8ddf)))))) (q (q (q (q (q (w 0xf642f0864d0cd9 0xc242dd43d98006 0x24462b98562921f 0x1662489c19d02fd) (w 0x4c40be4915854e 0x246606d8912922f 0x246e2cf82890b35 0x5d248ec82d05b1)) (q (w 0x8ac47348299052 0x174437a8680923f 0x1fde3fb87a08deb 0x24860e7830d05d9) (w 0x1742331c66306f5 0x200429446f38de6 0x60c0bd48018a7a 0x1a0634d86809247))) (q (q (w 0x174419285ed0ded 0x249e0c1817c924b 0x1bdc31fc6570c7d 0xbfc494c5d105b2) (w 0x7c25e492b817e 0x18fc16e492d8972 0x24b41d584b8925f 0x8400f82ec9263)) (q (w 0xbac00e81de9267 0x32c0ba493585d2 0x24e629e8528926f 0xbaa49dc1f905d9) (w 0x7c177493d8142 0x25060e88534927f 0x14e232ec65d06f5 0x1f3429c4943874a)))) (q (q (q (w 0x1ba437747cd8a66 0x251619186438c86 0x10ba4a3c2cf0665 0x4a4192494987d6) (w 0x253628985289297 0xdea4a7c12909bd 0x8f435d46618cc2 0x1a3634d868c847b)) (q (w 0xb6234dc14b09e1 0x2cc24946bb8196 0x158c02283f08927 0x3640bf49518aca) (w 0x190e321832092a7 0x23f62e888fd09b9 0xdd24aac3a10971 0x7d4018495785f2))) (q (q (w 0x219606a88648063 0x24823d0c50b0f41 0xd5c3fd492181ba 0x24de1b0893692b3) (w 0xa1b6c84706d9 0x178400145df8bbe 0x175e2eb80028bc3 0xa2ecc5d90005)) (q (w 0x18440d440038bb6 0x184630981a88bb7 0x6a2309c6150351 0x18640d446158c2e) (w 0x185e32d837a8353 0x17421bdc65f06f5 0x1ba430045d18dee 0x17f632b85fc8c03))))) (q (q (q (q (w 0x199230cc6e50d39 0x1b9430e46578dca 0x175e37385d68c3b 0x185a308c6e70c21) (w 0x1b6436846178dce 0x176636c85d88cb7 0x1972309c6d90c25 0x1afc34f465d8db2)) (q (w 0xe35f80028cbf 0xdea30ac6bf0c29 0x1a6433b437b8d7e 0x177e34c85de8ccb) (w 0x1782330c6990cc1 0x121448345e18c9a 0x19de28789368c9b 0x198234cc00510b5))) (q (q (w 0xdc234ec4c7098a 0x104117469f867e 0x1c05088de8d7f 0xccc121822e8da3) (w 0x1ebc32746d9866e 0x18ce2ef86328dcb 0x1b9e2dc882b0951 0x23b2374c11902f9)) (q (w 0x12142ce46f78906 0x7c0bf482b8b32 0xe3c1c3865890b7 0x23b6097817c870f) (w 0x241e07480e30015 0x11aa372c6e506e9 0x17843514937814e 0x2576075817e92b7)))) (q (q (q (w 0x1e761ba879d0b75 0x238a4afc3070529 0xe9c26048e38512 0x1fcc2f5817492c3) (w 0x259632a837092c7 0x1b9e17f80bf0dcd 0x13ba4b3c0e902fd 0x5144464969828e)) (q (w 0x25ae22384bc911b 0x23fa368c0a70da1 0x140c1c148ff879e 0x116c249496d8a02) (w 0x284237496f8b4e 0x12fa4b8c4bf0972 0x1994350497381b6 0xbaa22ac51908aa))) (q (q (w 0x14742b146658616 0x25de1ce84be92eb 0xaf62dd82bd0b49 0x25e62d3845b0b2d) (w 0x12fa15ec2bd0b69 0x16a42cc45b581c2 0x109a4bec29d12f7 0xfca4bfc40107f6)) (q (w 0xfb427749818816 0x103404049838276 0x25860778960930b 0x15ec2c084050479) (w 0xe1425f423d8a7a 0x10141fd8554930f 0x26261ce84b8880b 0x14d24c5c2c70b55)))))))) (q (q (q (q (q (q (q (w 0xcca1dcc5390772 0xcca4c6c59b0b96 0x10244a8498f827a 0x12fa4c8c51d12ea) (w 0xb0c1574993874e 0xb624cac337066a 0xa842cc49978512 0x4e419a49998b52)) (q (w 0x2a24cec22b1337 0x294236499f815a 0x28c17549a189de 0x26961c684a49347) (w 0x269e1bf839d12e1 0x13ba4d4c2a71071 0xa9c17449ab8792 0x26be1a681b0935b))) (q (q (w 0xe0a4d8c5e30dad 0x85a4d9c4fd09f2 0x5f210bc6130c42 0x840ee46218336) (w 0xac24dac5350a66 0x26de17782ed0582 0x1f524dcc0e903b6 0x30c25747d58902)) (q (w 0x103c3c149bb88a6 0x268427447838912 0x26f609b84ec9343 0xaba488c3e11221) (w 0x26fe19883350146 0x161e37886cd0b0d 0x5fa4e0c2a505dd 0xac08a49c38306)))) (q (q (q (w 0x1bd422789a4938b 0xa9c11183308deb 0x271e234859c934b 0xcca4e4c40f0705) (w 0x13c03f49cb854e 0x165c49b8598939b 0x273e1f3842e926f 0x1ef24e8c3a10a65)) (q (w 0xf6c4d049d38902 0x275e1ee838293ab 0x10ca4ecc2470459 0xe044ea49db8792) (w 0x274e24489d293ab 0x2a24eec64d0b99 0x185c33349df815e 0x27861bf85048ccf))) (q (q (w 0x278e13a82790bc5 0x15062a081b90a55 0x244a3c3c3e70f0d 0xf743d149e581b2) (w 0x279e23384bc8f47 0x27a61be838109a1 0x27ae219804302f9 0x244a4f6c0cb0f41)) (q (w 0xaac19b491381ae 0x27c6144858c93df 0x10ca330c6610da9 0x84c2ad46d5874a) (w 0x27ce0ed89428427 0x14da4dec4691379 0x11ba4fac1db074a 0xe8444c49f78902))))) (q (q (q (q (w 0x12fc050895493f3 0x27448549fb8742 0xf043e649fd814a 0x10441c149ff8a66) (w 0x280e22784a89403 0x25ce1d0878512e5 0x5ea502c7f10665 0x14f43d24a0781c6)) (q (w 0xf040fe854c8f4b 0x282e08f84dc9413 0x16da506c51d0f99 0x2840054a0f8c12) (w 0x147a509c01d1423 0x2856113826303b2 0x1b5250bc0eb0301 0xe8c25f4a1987ce))) (q (q (w 0x5f403e81a69437 0x204250ec0d7028e 0x14742b44a1f867e 0x10cc21f83f49443) (w 0x289610382609447 0xe8c25f84810f21 0x8ac19b4a27919e 0x28ae03587529453)) (q (w 0x28b619d830106e1 0x9a6134826d0351 0xcd4517c2c3066d 0x28ce09e83349463) (w 0x28d624584810b2d 0x28d251bc2270669 0x3440c04a398a3a 0x7841324a3b8282)))) (q (q (q (w 0x28fe1148a3d916a 0x16e2520c03907b1 0x22441324a438612 0x294274489184c6) (w 0x73429a4a4589de 0x292633d8876948f 0xfc2525c40707e9 0x29362b485650816)) (q (w 0x1e72527c2ab0665 0x14b23cec2710a7a 0xc2429e85bb0f76 0x59c04c816a8a5b) (w 0x1eee0e6825e8133 0x294619a80a30661 0x159a529c3990705 0x22941c18207082a))) (q (q (w 0x147c24583230f7a 0x193c2ce859b0c82 0x173c45583710ef6 0x12f44fe80a30232) (w 0x119404e84c1072e 0x1cf40c488370a22 0x1d8c09b872b067e 0x1d6430487c90292)) (q (w 0x295e217851094ab 0xdca52cc1b304c9 0x2740054a5b8672 0x10b2275c4eb14bb) (w 0x20c42764a5f8746 0x39c077800a94c3 0x14aa532c83714c7 0x1f3c2754a678d52)))))) (q (q (q (q (q (w 0x1e0c3e48511106e 0x1f3e258879089d7 0x10aa534c4330a21 0x10444a44a6b8792) (w 0xe8c1cb800b0706 0x22942888563106e 0x23bc3c184b894db 0xe5c4564a6f8f7a)) (q (w 0x29b42194a7194de 0x119423184590a42 0x144441b88a514e2 0x184c3354a718f92) (w 0x156c35785808cd7 0x12e450984be8d5f 0x14ec0d9888e94e7 0x22fa447c5330a72))) (q (q (w 0x230c0a985370db6 0xa2404f800b05b2 0xbfc44785230b36 0x173c266848b0e3e) (w 0x1d6426180b914de 0xe844aa87a914ca 0x144441b890b0f92 0x20dc1d089550f22)) (q (w 0x13ac215488f8a22 0x20dc25c87a90982 0x1732215c5110f92 0x99410d832b0aee) (w 0xa3c3a5876309da 0x173c16d82d9037a 0x2e4537888f0eee 0x1ea4532875905fe)))) (q (q (q (w 0xf6c3c2871f0982 0x12243e485110856 0x13ae41b84b90916 0x54c451c6db1145) (w 0x6cc27548bf8986 0x2e42e788bf05b6 0x1ea4532875905fe 0xf6c3c2871f0982)) (q (w 0x1f243bd84b90856 0x223c3bb88370a22 0x20dc25c85110f22 0x10ac51a87908857) (w 0x20dc53784b90a3e 0x10ae44787c90a22 0x10ac1cb83db1159 0x13ae3e488370a22))) (q (q (w 0x2a45fc88f14e1 0x1bdc25e809f10ae 0x22fc28f8a351056 0x223c3e484eb0706) (w 0x144421583970746 0x122427644eb906e 0x1bde04f80a3097a 0x46c3238a3d0e95)) (q (w 0x1ddc43087790ec6 0x191e19b87590e7a 0x98c199826714b5 0x46c44b48578b9e) (w 0x6f43a588570ec6 0x17b4354852f0366 0x156c35b86b30caa 0x1d641e48647040e))))) (q (q (q (q (w 0x274532818509e2 0x122427c84bd0e56 0x1de439e877b070a 0x223c3bb84eb10c2) (w 0x2c37b88650e3e 0x1f24288842b0746 0x1e4c4514185906e 0xbbc17881b30a5e)) (q (w 0x12f427cc4c305d6 0x614276809d14aa 0x21841c287c90dee 0x2c447877709d6) (w 0x144441b842b0746 0x6141f488ac830b 0x144421583970f92 0x10452e4185906e))) (q (q (w 0x274c2b484f1097a 0xe8c3e48185114a 0x148428888370856 0x10ba0c2c88f09d6) (w 0xe0c1ed84e9081e 0x14442158397030a 0x14420c2c8370f92 0x12c43e484590f22)) (q (w 0x1ab2215c185106e 0x14a419f827b103e 0x1d8c39581870f32 0x2184277814b0276) (w 0x1ddc290800b14da 0x29a41c283a10746 0x1194288843f0e12 0x61422c838308c6)))) (q (q (q (w 0x10bc39e87c9106e 0xe5c21944eb8a22 0x20dc28884eb0c8f 0x18fc17f82d889d7) (w 0x111c2e7858d0d9e 0x2c2f2871f0ef6 0x29943ac80b908ca 0x240c3bb8861097e)) (q (w 0xf6c1c1839714e6 0x10ac28883e908b2 0x20dc3e4818508c6 0x215a367c4eb114a) (w 0x156c11786b70caa 0xcdc19982070486 0x1b3c144828f0ec6 0x1c243bb818b10c2))) (q (q (w 0x118c3bd84411206 0x22943bc84e70792 0x2c2f2871f14e6 0x12fc532875908ca) (w 0x11641ed8383072e 0x10ac41b873d030a 0x14443e484eb07d2 0x13ac1f4800b0fb6)) (q (w 0x1f240c284650a22 0x138c52b442b906e 0x13ae3e481850856 0x13ac20786470705) (w 0x61422c842b09c6 0x61641b85110f92 0x230a215c0e51195 0x6040a3889109ce))))))) (q (q (q (q (q (q (w 0xf8c1f0800b01d6 0x61444188af0856 0x1446456888289d7 0xcfc323c8931021) (w 0x98c1328267040e 0x21f2367c1830b9e 0x1bde0c185cf04ce 0x225c32286390ff5)) (q (w 0xa3c37b8261040e 0x19160d981d50eb2 0x1444231877b0d9e 0x1cac00580eb02fe) (w 0x51c09981450ec6 0x22bc21585cf0232 0x220a288c1851106 0x1f2644184ef1062))) (q (q (w 0x1f6e2e782f91161 0x13ae27585110f91 0xe0c288c45914c1 0x1f26457888309d6) (w 0x3ac46186cf02fd 0x5143b1872b0016 0x1f2408c81470266 0x10ac275838308b2)) (q (w 0x13ae0c28883115e 0xf0c3bd86450045 0x5fc26084bf08c6 0x1cac00580eb073e) (w 0x51c09981450ec6 0x22bc21585cf0232 0xf0e27581851106 0xa3c37b8a25112d)))) (q (q (q (w 0x1cac19f87da89d7 0x1d640be81830172 0x60406d871f01da 0x19160c288af0786) (w 0x1bde0a9864f0f4d 0x66c38482f905b2 0x60c05c85cf0c8a 0x1c7c076875902fa)) (q (w 0x22bc1e1818101b6 0x17042764645830a 0x118c3e4c59b0f4f 0x1914144828f0ef6) (w 0x60444180ed0eb2 0x19160c288af0786 0xce43fdc2890fb5 0x20f440fc335066e))) (q (q (w 0x1d6438f86450ec6 0x3b407580db0306 0xf0c0c0817d0172 0x94444188af0856) (w 0x104c22243c3830a 0xfa440e842f0f12 0x34406b800b107a 0x51c20d8251033a)) (q (w 0x20762e484ec8c8b 0x7c21888151439 0x98c40e80a1107a 0xccc0a982db0366) (w 0xdc4144864f066e 0x9442e782f90fb6 0x191438f80b90306 0xf0c3b181470302))))) (q (q (q (q (w 0xb9419b47db830a 0x20f440ec265102b 0x1f6c3ac80e301d2 0x1d8c12881470302) (w 0x1fec19b47db830a 0x3943ac883d0e3e 0x5dc07680eb01b6 0x60c0c282510172)) (q (w 0x22ec0a1800a8ff7 0x1fec41bca270302 0x1d8c1e187db0d86 0x20dc0c247db830a) (w 0x20f419a47fb8ec6 0x1fec0bb80eb01ca 0x6143b183c304a2 0x208617c88208ff7))) (q (q (w 0x3a4131875904ce 0x27c38f800b1182 0x2e432282250512 0x51c0c083350666) (w 0x1f6c19c87fb0d86 0x1d8c1e181850b9e 0x208c1ba46458306 0x1fee4fb84be8fb7)) (q (w 0x50c36180eb0015 0x5fc0be81471176 0x2a41bc763030a 0x191441b4857813e) (w 0x13bc24189c88c8b 0x10bc1da886189e2 0xfa40a2887d8866 0xf0c0c2800b111f)))) (q (q (q (w 0x10cc44f88909127 0x14075801f003a 0xdfc53048a3830a 0x228c449809d0142) (w 0x22961e18645062a 0x28f40f081ab0461 0x1f2429141e19122 0x22941c183bf0a66)) (q (w 0x274050809f0862 0x39444f81e107b6 0x228c449800901c6 0x6141e18645062a) (w 0x1f241cc8a608f93 0x394004889f03c2 0x224c04e80e30142 0xf0c32283151146))) (q (q (w 0x27405084f1030a 0xc541e188a31126 0x128444547c98c8a 0x173c147851509d6) (w 0x165c16382ac8943 0x222e3bd84eb8b3a 0x147c46187710942 0x10cc1f384e70ef2)) (q (w 0x75401087770eb2 0x2c36781b303b2 0x4cc0a281410e56 0x1f240c0817f0232) (w 0x191418a83c3030a 0x28f402081e08943 0x1a963cc86a483c3 0x10cc130838504ce)))))) (q (q (q (q (q (w 0x234c0218041086a 0x1ddc1e181850302 0x2c23387e28f93 0x6140c0851f0f92) (w 0x12843618a270366 0x10c0aa47e38786 0x13e2449c6df13fa 0x29426084bd070a)) (q (w 0x1f240aa44f98146 0x1f8c3bd851509f2 0xc54449877703c2 0x1de40c281810c8a) (w 0x12843618a270366 0xf0c51388170786 0x6140c084a10d86 0x13e6525843083c3))) (q (q (w 0x10444847e38866 0xc540f0889384ca 0x7860c281810c8a 0x10cc0d983a10f91) (w 0x1b0c1e1804311ae 0x7840c281810942 0x14b6296871e8f93 0x12f41c284c3021a)) (q (w 0x1ddc51e82eb0982 0x2c4fe80a3014a 0x60425086c30786 0x6140d987c902fe) (w 0x1f563ea84be914b 0x219429648b18862 0x14b626183850366 0x1e8c384827b0d49)))) (q (q (q (w 0x78421a852d0706 0x12f44fe87770366 0x2942608397070a 0x6043e48a270016) (w 0x128436183c3030a 0xc404181a68a5b 0x10bc1ee878500a6 0x130425e83970a5a)) (q (w 0x4b4052825b043e 0x5fc0c0800b114a 0x1b0c51387c903c2 0xc60c283c30942) (w 0x2c09686cf0e55 0x4643e48a270062 0xf0c0c2818102fe 0xc625086c30c8a))) (q (q (w 0xa3c0f0c59d0ef5 0x193c0a982d90512 0x12dc28f82f906ea 0x5f421981830742) (w 0x235c1338041008a 0x2e42e7826304ca 0x3b43ac80db0e3e 0x1b0c0c280e50016)) (q (w 0xc5401888a30942 0xb6a296c3c30c8a 0x60c38482f90dee 0x173c097817d0c42) (w 0x1d6406d871f0172 0x614072800b01da 0xc445184a10d86 0x6cc1e18645062a))))) (q (q (q (q (w 0x208c1b846218a5a 0x173c19f82f90d4b 0x1c7c05c81830d9f 0xc4076875901b6) (w 0x14b40d986c3030a 0x191425086210e56 0x10cc1d08a3c8a5b 0x14b40be80430082)) (q (w 0x228c07680e50016 0xc5425086c30062 0xc60c283c30c8a 0x5f407581450015) (w 0x220c0c2842b02fe 0x39442743c3915e 0x12f41db83aa8857 0x14b623284a18982))) (q (q (w 0x18863bd84630b39 0x1672322c289051e 0xb1e2318597058e 0x118c16382ad0b39) (w 0x1bde1128994858f 0x6123e4c5cf1041 0x982410c883111a 0x213e1ba882384ce)) (q (w 0xbb2451c1d51121 0xfa443e48a583ae 0x173c17d86a4917f 0x1f6e17c87da8d4b) (w 0x272607580e50015 0x6144f58a1d82fe 0x289636188830742 0x14cc29c81f703b9)))) (q (q (q (w 0x256e4ad851a8a67 0x8340078091051e 0xb6c16b852f041e 0x18940a9879304b2) (w 0x6f42e783750c9e 0x5e60978178946b 0x1cac367c1910d9d 0x1c7c3ac812f037a)) (q (w 0x3ac06d80ed0016 0x5fc0be88370172 0xc43a586c3030a 0x5fa512ca250eee) (w 0x1b0c0c28a2501ca 0x233c24084be944b 0xf243574a4b8746 0x144c29d84350866))) (q (q (w 0x2a357c5390a6e 0x21840a281410daa 0x5f20a0c18507ce 0x28940c283a5111a) (w 0x240c0a087790d5e 0x6cc51281bd0eee 0x1abe018874b04e2 0x2232430c17d0309)) (q (w 0x28940c2886112ce 0x1de4107883694ab 0x289435789030282 0x1d640de87770366) (w 0x506018874b14aa 0x50443088691119 0x28940c281bd0eee 0x29543ac80310e96))))))))) (q (q (q (q (q (q (q (q (w 0x35c367871e8283 0x1cac0bf81850172 0x51c099888d0ec6 0x29543ac8a25030a) (w 0x177a0a0c8610282 0xdbc1918269041a 0xa3414586550bda 0x173c29786ab0d5a)) (q (w 0x212c1904269837a 0x6f413485130c8a 0xe141d386090eee 0xc43a585cf0982) (w 0x9a60068759115e 0x158a0a0c1410785 0x14e21e1c56913b2 0xe8429946458742))) (q (q (w 0x83c28a85d48d57 0xac417545d5837a 0x26dc0ef81ad03e6 0xa24178887e8d5b) (w 0x287a357c2ef05da 0xc94320864f04e2 0x60c2e788df0512 0x1494097872b0232)) (q (w 0x50c3b1874b041e 0xc40a081770016 0x9c43a546cf830a 0x16da425c031106f) (w 0x16642cf82fb0f32 0xc9414488970ef6 0x189c31488130f36 0x1b3c3ac81bd04b2)))) (q (q (q (w 0x173c2a7820f0a3e 0x50c3b1874b0232 0x212c0c280310016 0x15ac40043258a4a) (w 0xe142b485670a26 0x1de44698433086a 0x2c0218041064a 0x6fc0db8886864b)) (q (w 0x1b7c1928776837f 0x782192c00b0086 0x1ddc2a785d50a3e 0x1dea2eac0310e96) (w 0x175448686091156 0x4640c1872b0eb2 0x13041c2803111be 0x2940a0818502ee))) (q (q (w 0x27f445d812d0146 0x5dc5138185064a 0x162a192c141030a 0x199c1c9458b851e) (w 0x189e0ac81a68bab 0x1112314c2710fb5 0x18bc3ac4667881e 0x962367c185064a)) (q (w 0x173c31447db8c5a 0x6f40a080b90306 0xc438f874b0d9e 0xb5a314c18501b6) (w 0x18a40c046cf851e 0x2a314c325030a 0x60c40f480187d2 0x19541388956903f))))) (q (q (q (q (w 0x1d8c107855b0d6e 0xf240c185cf103e 0x10c420389730e3e 0x144c02281410172) (w 0x39400583eb0ef2 0xc9431780eb0a66 0x1b7c01883a1030a 0x1d2a430c6290eee)) (q (w 0x1f54485487f8062 0x10c43ac887f10c2 0x18a43bb83a10dbe 0xc960c283250c5e) (w 0xe8436f88b11215 0x1f3e24087ce8c53 0xa3c3bd846304d1 0xdcc32786410642))) (q (q (w 0x5040c185cf067e 0x51c3b188210232 0x61444181330e56 0xa2c443426985a2) (w 0x218602f87088fab 0xc940c0884b04d1 0x1ac43534269830a 0x1094211852f0ab6)) (q (w 0x230c231877b0a2a 0x1aba211c8830366 0xf0a212c1410306 0x230c23185210062) (w 0x220c3b1842503b6 0x1de410784228a5f 0x230c3bb84e70a5e 0x9a43ac842503b6)))) (q (q (q (w 0x1d2c3b1876b0e56 0x51c41081190062 0x6140c081450266 0x1dfa134c3251106) (w 0x16e41c184c3073a 0xa242cd859f091e 0x2e42e782fb05b2 0x23cc27680ed0eb2)) (q (w 0x9a40bb83251106 0x18fc3cd8141030a 0x147c2ad86b70d66 0xf2407682c70a26) (w 0xc43a5820f062a 0x5dc27883ed0ef2 0x394075800b0282 0xc94441818504d2))) (q (q (w 0x109653088828847 0x1ddc212839d0a65 0x18ec35a855b0a2a 0x148c14782fb05b2) (w 0x173c10784230ef6 0x1d6405c80310e96 0xfb43bc83c901da 0x2c0a0817709e2)) (q (w 0x61413480e501d6 0x1d8a211c3251106 0x13c40228423103e 0x5040bb80b91106) (w 0x3ac00580ed0eb2 0x9a406d871f01ca 0x21ca211c325030a 0x1dda212c5cf037a)))))) (q (q (q (q (q (w 0x1de429184250a66 0xb0c19a822b084b 0xc43a58289055e 0x1d640a081770172) (w 0x394075800b01da 0x9a425b8447030a 0x220c21184630ef6 0x1724277452f864a)) (q (w 0x14bc19b8333008a 0x3ac005814102ee 0x220c134818501ca 0xfb4212452f864a) (w 0x2e4018874b09de 0x3ac005814102ee 0xa3c25b844701ca 0x118c3bd852f0ec6))) (q (q (w 0x3b43ac88830846 0x1096192818504d2 0x158c2dcc85f0eed 0x163428985c50a66) (w 0xbec16c86371112 0x3ac05c80310b9e 0x1d8c14784b7088e 0x1d64231877b0a5e)) (q (w 0x138c0c2826901da 0xc944418423084a 0xc96261898684d3 0x4cc211c4ff09dd) (w 0x109600f85388267 0x138e2b584350afd 0x14be457889f10f9 0x1a6c236848309dd)))) (q (q (q (w 0x1400480f48c6f 0x159c271842e8d4f 0x14bc36144e3913e 0x241c0c0452f84d2) (w 0x4ac03886268d5f 0x3642f985ff00da 0xdd2001c5d70006 0x5040c185cf0612)) (q (w 0x1324521406d9096 0x15642b585cd0b3e 0x193c32886ed0f36 0xf9c3bc820f00da) (w 0x13fc099871f0792 0x61419f872b0332 0x21fc36188af0282 0x1b619c82690ee2))) (q (q (w 0xe142cd84470955 0x167c29d877b0a6e 0x6cc144828f0eee 0x1f243ce86350b76) (w 0x173c05f84c90d4a 0x19ec134877110fe 0x2044328879b0c9e 0xbec03681831096)) (q (w 0x26ac2ad412b8282 0x1de4418888d041e 0x144c28e8399074a 0x21fc0c285350a6e) (w 0x4ce13486c3115e 0x83402d80c50fa9 0x96416d82d70412 0x22fc005405b8b9e))))) (q (q (q (q (w 0x14dc1d2888d1476 0x14ec2a2805b0366 0x173c3ce85bb0eee 0x1dc443f86c3115e) (w 0x193c0a9862504d2 0x212c40886510f36 0x1c2417d806d0306 0x614095871f033a)) (q (w 0x100c330405b8282 0x283c2be85810b4a 0xa2c3bd81330a76 0xb643bb81b3051e) (w 0x126c24e8a3506da 0xbec02d84c5098e 0x9a43b8887f0b9e 0x1e6c32786ed02a6))) (q (q (w 0x204432986c50ca2 0x5040c1884b0eb2 0xc0c0405b80da 0xd40088119012a) (w 0x173c18f82590646 0x1b0c26a850d02da 0x61402d887f04d2 0x204432786410c4a)) (q (w 0x1b40a081831096 0x83c27187788007 0x194c3628003040e 0x22bc0a081831022) (w 0x1b4425887f04d2 0xba407488568007 0x29c175405b85da 0x16c4608a130016)))) (q (q (q (w 0x22bc27784ed07d2 0xc3b18185028e 0x602036c2690d86 0x81c19b812b85ca) (w 0x11b2099c1b304b2 0xfa434d820d8906 0xba402d80e3054e 0x60c1b9436d85da)) (q (w 0x4cc312864f0282 0x51c457806d06da 0x9a400187630d86 0x173c0c2887f1096) (w 0xce409583328267 0x22bc036836d0266 0xc3b18185028e 0x602036c2690d86))) (q (q (w 0x6140a3812b85c2 0x8ba099c2690d86 0x90c297836d917e 0x1b40998333066e) (w 0x6140a388af0062 0x9a436180030ec6 0xcdc121836c80db 0x93c02a4133828e)) (q (w 0x13bc0cc819d082e 0x1561f486a7008e 0x215c06b881f0e3d 0xc4099832700aa) (w 0x1b43ac88af0282 0x51c0c080b90a5e 0x1b0c0c280030ec6 0x1f2438f403184d2))))))) (q (q (q (q (q (q (w 0x21f41f4885701ae 0x2e401883330512 0x51c03687590302 0x61442580030ec6) (w 0x1b0c45781410306 0x6f43bb400384d2 0x156050859a8063 0x1b617580a30301)) (q (w 0x994099c32d05dd 0x159420585688283 0x17c03586fa830b 0x1cdc02e870284d3) (w 0x10ec2c0426984d2 0x102e035873c86db 0x12a2018c0310eb1 0x177c31144178196))) (q (q (w 0xcda10ac2150877 0x21ec0d8449b828e 0x12ae1ad8834893b 0xc34185849d0e61) (w 0x127625583550e6a 0x138e272848308dd 0x1cd2272c1d504c9 0x1cc4255835505be)) (q (w 0xc2c24e81b10492 0xbba16fc4ab061a 0xb7a24ec1d501ba 0x28c17742df86b6) (w 0x14be086817e8a1b 0x13c22acc8b30669 0xe9401145f3814e 0x188e1dc83a88bff)))) (q (q (q (w 0x14d2313c51d0a71 0x60416f46358a3a 0x198616483308ca7 0x19ee0fc81f304bd) (w 0x11aa352c34d137d 0x87c44846b38906 0x15d42b246b784ca 0x1562376c21f0d87)) (q (w 0x4140be45598436 0x1982082c2df0ca6 0x139442346538582 0x198641f876289cb) (w 0xb7c082835509ca 0x1c0e1ac874a89cb 0x13961ac84e50e95 0x13940d8821b0e05))) (q (q (w 0x1cc6423830b061a 0x1d1c3e4c1d504c5 0xc340d882410e62 0x198427288470616) (w 0x4161aa810505be 0x18bc16fc3550cc1 0x75416082ee89cb 0x3b408287470626)) (q (w 0x98c3a344e589ca 0x139627281f903e6 0x1282398c3cf084d 0x13942f7474788ce) (w 0x5f4075883e89cb 0x1f5627285ef82fe 0xc3c16082c9065d 0x5dc00582250cf6))))) (q (q (q (q (w 0x139408280eb01da 0x843fd41778faa 0x7540a0430f9186 0x50c42387d58016) (w 0x5de27281770302 0xfce27888f307e5 0x13940bb813f0c91 0x13960ea82ee82ef)) (q (w 0xcd20bbc1770e05 0x14543ad47fb828e 0x45405b810e9023 0x207e1a48330816f) (w 0x992410c1cb04c5 0x89c526483583b2 0x217e00e87ea9097 0x98a439c1d904c5))) (q (q (w 0x1b1c198487f803a 0x159402285628d8f 0x225e29e857c9107 0xb4088489f84e2) (w 0x22be1a78a329157 0x137a458c0430299 0x4f427648b3879e 0x8041e0854c9177)) (q (w 0x243610785569183 0x255e1e083b70f61 0x26d24b9c1b312b1 0x261e0d5821f0a9a) (w 0x6c2373c4c90dcd 0x10c0ab49bf8aea 0x14543e386f293b3 0x287e1df854c8f8f)))) (q (q (q (w 0x281a512c4c90e3d 0x1dc2519c0e30a1a 0x39c0054a35944a 0xba404f82b09477) (w 0x81c12e4a4385da 0x29561148260949b 0x295e0fe81f704c5 0x1e2252dc83f0c5d)) (q (w 0x60252ec37d07ea 0x89442b4a61907e 0x1cf2532c333066a 0xfc02947d78fae) (w 0x29b6058811694d3 0x253a271c0a509c5 0x143c20b450b8a16 0x141e2838a02882f))) (q (q (w 0x201a272c0ef09c9 0x13344b748078a12 0x143e28789ba929f 0x26e24b7c3551459) (w 0x142437a49b9800e 0x1e761ac879c8deb 0x1bda4a7c501129d 0x142447f46f78012)) (q (w 0x26ee19f86ea91ff 0x1ba123c2470aed 0x26da037c5d90bea 0x1c0a645d983aa) (w 0x1454295414d800a 0x280e1f3887c8beb 0x281a516c3ab097d 0xaa41774a6f825a)))))) (q (q (q (q (q (w 0x29741d64a7181c6 0x1143f24a758fc6 0x19fe2e7867e94ef 0x29e629a83b90a99) (w 0xe3429e8a490959 0x268c50345cf8b9e 0x3640bd4a7b81c6 0x158c022822c94fb)) (q (w 0x754005422d8aca 0x215c1744a7f80b6 0x2a0e1f387889503 0xb9a542c53d0ef9) (w 0x14e2543c1d501d2 0x38c4d146238c46 0x141f587e49347 0x29fc483806c9513))) (q (q (w 0x1dcc283877080db 0x156a546c77b1517 0x12040894a8f879e 0x53a057c0af0152) (w 0x2741994a91813a 0x2a5607082ea9527 0x192a54bc2990361 0x10c0a7464b8c2a)) (q (w 0xcca54cca51066a 0x165a2f9c1490be6 0x118c4964a9b88c6 0x2a7e09e84ee953b) (w 0xbaa550c09d066d 0x2a8e15389ad003a 0x740e78a9705d5 0x13041db88c4954b)))) (q (q (q (w 0x139451d48c5897a 0x26be1a489ae9477 0x2a553c1fd14f1 0x724131487190e2) (w 0x2aae1e484f09553 0x10ba556c1d705d1 0x7443114aaf808a 0x2ace14782d89563)) (q (w 0x2ad6329867b0361 0x245255bc3490665 0x21541c14947928e 0x294610d8a5090ab) (w 0xba23cbc7970a55 0x46c3944ab98536 0x1dac1e787729577 0x2aee0948aba957b))) (q (q (w 0x2ee06580bb0e35 0x1d722f4c1bd0bd1 0x1b3a38dc751041e 0x4a439146cf86aa) (w 0x4743934723823e 0x1c5405e8754957f 0x62c38440bb8176 0x1c3402e87408317)) (q (w 0x2b063ed85d08eab 0x1c3e387805d0e85 0x118c47988c509d9 0xed41de877e9587) (w 0x2b1606582da8eff 0x22d2321c3550c85 0x167c4714ac7844e 0x1aa42db89590a56))))) (q (q (q (q (w 0x1b0a471c79b0c72 0x1ac3b546c38446 0x2186430876a9593 0xdca565c40b0ed5) (w 0x35c0c04acd84e2 0x2b460748180959f 0xbaa552caa505d9 0x152569c2a900aa)) (q (w 0x3543c5405590ae 0x2a363408a8c90af 0x1cf22c5c44f0b15 0x7e4140435b86b6) (w 0x2040fd828095ab 0x63439f41fb810a 0xbec3724ad78e42 0x2b66153859a8dcb))) (q (q (w 0x2b6e053809f0979 0x59a468c1af11a1 0x17439c4add89e6 0xc3d747058e0a) (w 0x2a92570c64f15bf 0x278c36b4ae381ba 0x2b9e1f6856895cb 0x290a4acc1b512b1)) (q (w 0x7644a14ae98b06 0x20240eb8aa69287 0x440e3480990a2 0x2b841ba4aa784b2) (w 0x5600a81c495d7 0x295e29a8a5714f1 0xbd617e82f50bc5 0x142a363c2250d8d)))) (q (q (q (w 0xee41c14aed8792 0x176c30e8aa695df 0x2bc61f48788954f 0x22564698895085d) (w 0x75c45288d71501 0x2bce200857a9503 0x284a522c3e71489 0x7545304af587d2)) (q (w 0x49609285d295ef 0x1457cc0210fc5 0xdb257dc265147a 0x20ac235436d84f6) (w 0x31c2e94afd8b3a 0x2c0630e85da95ff 0x10ba45bc355116d 0x492333c7890cce))) (q (q (w 0x2c0e2ed81258242 0xdba57fc0c115fd 0x15bc4864b058c9e 0x19c03085de960f) (w 0x14742d38aee9613 0x1ce605d873895df 0x21f2585c51d0c45 0x1632586c5690082)) (q (w 0x34c0054b0f8a2a 0x250610089409623 0x2bba4bec51d12f9 0x6640bf4aef8ae6) (w 0x16ec23d85a49627 0x1ac42ad45a58b6e 0xba258ac5150dde 0x271a161c2c30592)))))))) (q (q (q (q (q (q (q (w 0x18cc14b49c78552 0x266e112899a8c67 0x1d2a43dc27d10f5 0x6cc12a8b1784c6) (w 0x254319425584ce 0x18ce13b8374812b 0x2476065891d0ced 0x9821a2c64b0689)) (q (w 0xbcc2ed464b84fa 0x28ae51587329633 0x1c5617d83090e29 0x125405d80bf0e21) (w 0x1c4e1ac87129637 0x1baa554c27f1551 0x275c2b14b1d84e2 0xf661fd83d893af))) (q (q (w 0x260258fc2fb0dfd 0x290a2afc0450abe 0x32c3ab498183a2 0x144040476f8ede) (w 0x2c8611083349487 0x9c06e81db0bfd 0x2c8e02781668bff 0x53e0028007029d)) (q (w 0x2ada3edc2710fb5 0x202592c1b1152e 0xd4c5914b27805a 0x106404c89d89647) (w 0x2766058810e8133 0x2ca6058835102c9 0x2712595c34d1349 0x17ec06749c5861a)))) (q (q (q (w 0x17ee133807e819f 0x2a596c2710dc9 0x2cc609c8b2f826a 0x202599c30d0361) (w 0x2640b34b358092 0x2cde14786428133 0x2ce614480b91251 0x2cee28f81db0015)) (q (w 0x275a59ec3110229 0x19624ebc3830ae6 0x83c4a54b3f8896 0x2d0612081b09297) (w 0x16325a1c1bd0be9 0x61c39544d989b2 0x130401084a0830f 0x10240234b4585da))) (q (q (w 0x2d2650f8430968f 0x1c025a5c9ff097d 0x5d402e87070252 0x2d2e1d08b4a969b) (w 0x25544d38af51031 0x27444ff87cd143e 0x26023e6ca790742 0x27e45314981835a)) (q (w 0x2d3e1d084be95eb 0x21da5a8c22b0ad1 0xedc26948778f5e 0x21da5a9c4bd0982) (w 0x34c47c4b558a7a 0x77e01081de91f3 0x1ca25abc3e70785 0x16a1aec35d0f42))))) (q (q (q (q (w 0x1f9202dc00b03b6 0xb4458d4b598086 0xc861aa83209637 0xc72191c3550645) (w 0xd5418f431d86aa 0x1cc62848730863f 0x2a4a5adc19b11d9 0xa644a34a93813e)) (q (w 0x1560038054928f 0x2cb248ec3611239 0xd544924b2d86be 0x17a61af85e8924b) (w 0x2512372c3570dc9 0xd544dd494586aa 0x2d7628e85969377 0x2aca562c3611589))) (q (q (w 0xd643704ab386aa 0x1aee1b086ba8dc3 0x252a284c5091165 0xc3c52d48b386aa) (w 0xb9a187c0ed028e 0x17439f494b8366 0x2d865ad800a96bf 0x2a420c1c91081)) (q (w 0x75c53c4b63854a 0x1c240c3873c96cb 0xe4e3348392830f 0x19145a581f70f99) (w 0x26241c141f793a2 0x187c00081c68f9b 0x14220e3c611052a 0x86c0d84295823e)))) (q (q (q (w 0x1e76184879c9313 0x23925a5c27104b1 0x281a46ec2a711ba 0x236c5194a078336) (w 0x29c4db4a3394f6 0xd345924a7b85de 0x19ec4d64b67866a 0xd241a681b10392)) (q (w 0x10b21a4c2250dba 0x884592442d8882 0x206c1c1467b96ce 0x67453e4b25872e) (w 0x2b40cf810e94fb 0x2da61a881b096cf 0xb44b68b2302ca 0x20725b5c0ad0056))) (q (q (w 0x2b942d2481d844a 0x2d4e07c8b5295cb 0xcda573c22915cd 0x2dbe1138b6d854a) (w 0x21c25b8c4ff09d9 0x12045164871869e 0x2c3a516c46f06fe 0x2dbc0054b0f889e)) (q (w 0x28b651684a096df 0x24f2319c3070c65 0xcfc191493d814e 0x28c052859c96e7) (w 0x21260cd884896eb 0x252a5bbc515151d 0x114c59f494b85e2 0xc8e4028322967f)))))) (q (q (q (q (q (w 0x22741e183a50a41 0x1eca5bcc00507ce 0x7e44c44b7b854e 0x233a5bec26304ca) (w 0x2dfe0038a4b08de 0x16725c0c225066d 0x18da5c1c2a908ce 0x11a31bc0090296)) (q (w 0x22340c04b858272 0x39c2964b8781da 0x27ee4fd800a8a5b 0x148a5c4c2710af9) (w 0x25044c049f993f2 0x29361338a4c9303 0x1ce231bc3e90c6d 0x3944f347399636))) (q (q (w 0x2c6e1128a3c93cf 0x1c9a5c5c3f50865 0x137238bc7170322 0x1cf226ec0030252) (w 0x1c220c5c71f0316 0xb6a5c6c71f032a 0x282a0dcc2fd0372 0x2d6c50e42fd8fea)) (q (w 0x12f407684ea8feb 0xe7c2f249e793ce 0x13cc47f8778943b 0x1caa5c8c773171f) (w 0x214c3bc8295852a 0x1dac00183550dde 0x47c3954b938ee6 0x2e4e2798b92972b)))) (q (q (q (w 0x14043e68447171d 0x1dcc1aa876b0a06 0x2e443b547cd9726 0x147c4f3844706aa) (w 0x1cf23e6c3150f9a 0x214c3bc872b100e 0x62439e48078dde 0x142c39e49e78e56)) (q (w 0x1672285c779157a 0x13ae25e84eb013e 0xd5437788530a15 0x1f34279850b8006) (w 0x20940ba47cd8ee6 0x35408848258006 0x17144c84b8f815a 0x23c17d895e9723))) (q (q (w 0x56c50583710576 0x18044298655046a 0x174432189450dd6 0x1cac08f833f0dde) (w 0xc1aa858309e6 0xcec3cc8ae4811f 0x56e1aa837106ea 0xc240768b130e3d)) (q (w 0x195436d815b0c12 0x160c5c885d10f5e 0x56e00187cd06aa 0x214c05c896b09b9) (w 0x1cf409486ef12c6 0xd54279808f02b6 0x25e4282408f8006 0x56e4c8851d082a))))) (q (q (q (q (w 0x2782047c08f0ee5 0xc0c2ed42bb86fa 0xd5417e872a8c03 0x24c422382fd8006) (w 0x1f345c882bb09e6 0xe144a684ea92d7 0x1c7c25e84b901c2 0x1cf426e818d088e)) (q (w 0x1e641b687090fea 0x1bc4360868d0d52 0x2e443bb87af0fe6 0xd54279896b0ed6) (w 0x23c0c187cd062a 0xdba047c7730006 0x200c536436f84e2 0xa543b544dd855a))) (q (q (w 0x13cc37788530ef2 0x190a14ac00306aa 0xcfc22387b51236 0x1cac17e8777023e) (w 0xa540ad800306aa 0x1dcc04784c309e6 0xa244948758852b 0x23142cd80b901da)) (q (w 0x23fc3e184470b3e 0x1dac1aa84f30a16 0x1c7c18480030ef2 0x255c5aa877685fb) (w 0x1e1438f830905fa 0x23c261835512da 0x1dcc00182950a06 0xa5638a8374811f)))) (q (q (q (w 0xbf647288c911b9 0x1bfa275c3591599 0x2622285c70b037a 0x21fc4c946ff8542) (w 0x1f364cd8a048f5f 0x1bfe19a86ff0665 0x200e024804f045d 0x23260ed80ef11c9)) (q (w 0x1b744e58041165d 0x25361d387e69237 0x25ae1d381d90a71 0x1f364cd8b2f0f99) (w 0xcda4c4c131142d 0x208c37249e19076 0x10244224a058006 0x12244984409882a))) (q (q (w 0xbec47144158906 0x1e5e289879691c7 0x123e241848f15b1 0x265a498c08f0ec5) (w 0x23142ce863f0172 0x13cc47f84470ba2 0xc59649978006 0x28141038a8e9417)) (q (w 0x1bcc2cb86b50a26 0x1de400188ff088e 0x13cc505874b0b82 0x263459c817a940b) (w 0x1bbc42985090232 0xc27988ff088e 0x28140c18779131b 0x24c43b5877305f6))))))) (q (q (q (q (q (q (w 0x1dcc0018806940b 0x1d642798a050ed6 0x6f44714807908e 0x1b843bb87990ca2) (w 0x5ea328c75905f6 0x1c2406d89130cc2 0x1cac0c881930e3e 0x23c32889e70306)) (q (w 0x105428284090e96 0x24c4403815b0576 0x1dcc4cb8778811f 0x102a0bdc51f05f6) (w 0xbec3b98779131a 0x1d2c3b581831262 0x57c0408286882b 0x1bfc132824102ba))) (q (q (w 0xf042a383c50f5e 0x1f340ec894d1206 0xf04505874a8783 0x24c43ac834f12da) (w 0x5ec3b54547811e 0x23c281854702f7 0x1d5c47f875c8f5f 0x165c223876b0f5e)) (q (w 0x151c2e084f30a3e 0x2114328874a8f5f 0x151c3d7899d07e2 0x23c498834f0a06) (w 0xf0420a45478b8a 0x1d642e2899112da 0x23c2a38931069e 0x2114205874a8783)))) (q (q (q (w 0xf040bd899d07e2 0x60c48b876b0eb2 0xd3c28185c50a8e 0x21120bdc08f1262) (w 0x140c4cd85c507e2 0x26243e643c1869e 0xd3c0bd878d0956 0x23f2047c931011e)) (q (w 0x2324005417b8006 0x245456c851f08ce 0xa9c2e485c11072 0x134a1f8c08f1262) (w 0x3b417e82eb0a5e 0x2b2c3a542fd854e 0x141420482fd082b 0xfc424782bb02b6))) (q (q (w 0x9a20adc08f1262 0x239456a801b00fe 0x57c0778aa30e96 0x272c48d813102ba) (w 0x2cac0ad834f0782 0x6e04783f11262 0x5d2047ca3b05dd 0xc252415b8006)) (q (w 0x57e00184de82bb 0x12b20bac00309b5 0xc25742698006 0xbf600184a88577) (w 0x129a1e0c00309c1 0xc21343f18006 0x109e00189288813 0x1f0a247c0031255))))) (q (q (q (q (w 0xc2e844a58006 0x12a600186f0894f 0x1fca255c0030ddd 0xc37944ad8006) (w 0x134e00186e6895f 0x258a26dc0031249 0xc4bf44df8006 0x140e001860289c3)) (q (w 0x161a282c0030f8d 0xc4dd452f8006 0x161e00187b48a8f 0x1b922e0c0030c85) (w 0xc37545c58006 0x17460018b148b93 0x2512301c0031581 0xc58e46438006))) (q (q (w 0x1b960018b368ca3 0xd72373c00316a9 0xc5a6435d8006 0x1bbe00188768dd7) (w 0x20a2378c0030fb9 0xc3fb46f38006 0x1e3634684ac8007 0x9a23d7c2610e95)) (q (w 0x1ce439947b58d02 0x1ac3a547398176 0x1f1e41382ba8f87 0x1f760ad87a1157d) (w 0x58a3f9c05d0e95 0x21443a547f78092 0x201e1b984eb04ce 0x97c311821f0a45)))) (q (q (q (w 0x286a311c27d10e6 0x8a442c482781de 0x1400480f29053 0x21160f3825881e7) (w 0x1b4600386d10941 0x2a9a428c20f0ae1 0x1e0c08b4845908a 0x1e0c044487782c6)) (q (w 0x1e40b548c98222 0x238e0a18a2880f3 0x20247ec4110acd 0x2c12084c16b0212) (w 0x262c2e648ff95be 0x19461ac8650924b 0x23ba494c20f09b5 0x2a821dbc3bd076e))) (q (q (w 0x7545b142a5854a 0x28f2477c2ed05d6 0x15640d8492b844e 0x1112498c225116a) (w 0xc3c176494580fa 0xc3e075813f1546 0x24724b1c44f02f5 0x113c1e0497f8236)) (q (w 0x1a2634483c09313 0x8c6118800514ed 0x19ea023caaf008d 0x113c15d498b8286) (w 0x1d8c34f872a931b 0xd743ee87609323 0x158c203895086bb 0x265e113884e8fbb)))))) (q (q (q (q (q (w 0xbf24cdc6c5095d 0x1f7a4cec4c9017a 0x1f7e2578aeb0d8a 0x23d210fc21f0c95) (w 0x108415d464b831a 0x259425348f58782 0x236646c84ae92cb 0xa601480dd101d)) (q (w 0x12ba407c0ad02c5 0xf6c52949bb8d6a 0x28163f0842f0862 0xb6c15a80910bb9) (w 0x195431f837105ae 0x2bac253827904ea 0x286e33884ac8bbb 0x2362514c0270045))) (q (q (w 0x1afc19848d9879e 0xf3c1e046bf8666 0x1d74536c44f1477 0x1d0a53bc7570ea6) (w 0x1cdc39d874114da 0x2acc2d8858a8e77 0x1a3c31f80cb082e 0x113c34586cd0cfa)) (q (w 0x162e1fc83d6882f 0x16c621c84370cc5 0xe34331c7b50959 0x9cc13b86008d17) (w 0x572139c37306e2 0x22c427642778ce6 0x147c47b460189d2 0x89c4d681d71426)))) (q (q (q (w 0xd6c255468f844a 0x1ed634084ac8e87 0x2baa458c9bb0ab5 0x24bc25349bb86b6) (w 0x264419f8322925f 0x29b614784da8647 0x9a415d847508ad 0x11d619d81a888af)) (q (w 0x2bfc190833b0bb5 0x49458c4aa182e6 0x221455084df084e 0x15a2092c4a70bda) (w 0x492550c3eb0452 0xcf417b806300d2 0x2b7c327837306ea 0xb5c18b8370957f))) (q (q (w 0x2c320f2c1e503d2 0x101c4c241e987ce 0x2b0627f8a9e930b 0x1732455c19f1155) (w 0x13fc45d8925090a 0x13243ce4485869e 0x2b3606e8b10924b 0x602572c13502c1)) (q (w 0x1f403c4b059526 0xc2c14c82ea80f3 0x99c1388b16961b 0x299e53384a89623) (w 0x2c4e38f818d0e79 0x29a24c6c38d1319 0x101c47e4a69881a 0x2c561ac84ac91fb))))) (q (q (q (q (w 0x279c3eb81390fed 0x1fc3eb4b198306 0x27e43224b1d8306 0x1596113856493f3) (w 0x2e2a596c6550dc1 0x21e40d84b2f8702 0x2fc1344b3783e6 0x241c4148a88817f)) (q (w 0x50c40e482981da 0x1c0c39e8847120e 0x2d6240ec3550ec6 0xcb45434b39800a) (w 0x69c0ea8265020a 0x210c09f81310016 0x20740c0817f0f6e 0x2076381873d108e))) (q (q (w 0x2a1e020885916b1 0x75c557807d04c5 0x1e6433f4b4d90b2 0xe1451a87710eee) (w 0x99403e81b30862 0x2d343f2804504c2 0x3644838a8702fa 0x19fe05c80e901da)) (q (w 0x2d36463807d11a5 0x2d561aa81d50cc1 0x552286c50d0015 0x994099823107ce) (w 0x6045aa850d000e 0x6045aa850d0746 0x20bc051800a82ab 0x10bc218815510d2)))) (q (q (q (w 0x2d340cd827d00fa 0x55633f818102fe 0x6040aa8b5504c5 0x1c0c39e881d0cfe) (w 0x4fc3ea4155908e 0x1c0c42383550ebe 0x1cf40c081550e7a 0x5543af873d1086)) (q (w 0x186c3af450d86aa 0x3a4071800b06aa 0x1cf438188470a1a 0x50c112881502aa) (w 0x143407480e30016 0x1c0c42381550ebe 0xd6a0aac3550e7a 0x10ca0aac15502da))) (q (q (w 0x4640b1450d8fb2 0x1d7e28683828cff 0x10c23eac37d07e9 0x2cdc17741df83be) (w 0x90c153805515a6 0x2b6405289cb11ce 0x8400f88e48fb3 0x14dc481854c902b)) (q (w 0x170c4e5481d8f66 0x147c47b859909ce 0x211e00282a707ea 0x1b7419b834f1521) (w 0x211c44e8afd0ac2 0x10c42868433103a 0xa9c00e80ef01d2 0x207640a8007000a)))))))))) (q (q (q (w 0x194c548cb2b0361 0xbbc0e78aa30ac2 0x16442cc4ad3854e 0x10cc423854f15a6) (w 0x207417781db0a1a 0x1afa40ec815054e 0x16a42e188d116fa 0x1bba423c2a70b32)) (q (w 0x147c29b853b0992 0x1da41788155108e 0x24943b648d18e32 0x21e412181b10f66) (w 0x192c08c88e71396 0x1d2c370864f0f2a 0x1cdc0c688d10fd6 0x3bc07487190ed2))) (w 0xa9c0aa88e501ba 0x63655182f1102a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3357586677029776121878),(10,10847144907794660253719),(13,1094496220117393614),(20,6752269527285920596103),(24,126456051392551),(35,7674777890847049482379),(42,1099011909875818634),(45,8523224525001234464906),(54,828762948495466634),(55,2877899250978227568646),(60,66498631664601462463430801),(71,7932924208295196278922),(74,34456525915544701768908806),(76,321263112565330333312722423503567937839244),(87,527418073891008798754985894024),(91,455616342022563348727372857480),(93,963870386016215063),(95,12617969311017995788313),(103,118477903405421912725274630),(121,963857191877664907),(130,12416393279),(132,4462667441651496664702395689869452),(146,1257655488975392754498384630464518),(149,833266548391272602),(153,6899906536318566621334),(160,6899906538517589876886),(166,837756402579759239),(167,981871590655615111),(168,981886983952629915),(169,3383607),(170,639039),(173,10551816850933027127318),(174,1540279456911474758),(175,1558296054712582170),(186,1558296054712647754),(187,118209916428351),(188,720663362091008139),(189,414381199000584218),(194,129207784546474),(195,86871888756769),(197,86871620321313),(198,73449844442420837472067662),(212,222104838832168),(220,11437445230550092947478),(223,31131758528153741401669642),(227,282281158557949450902709796903),(239,8486439136440018600103),(240,124258908258418),(242,6491138614733418638985928229855264),(244,1058470171944542347),(251,1089998118585032911),(253,7674629255567074533516),(261,32340684347767820887670790),(262,1089992620221554834),(265,13355924648406880313355),(266,17531121683048928624328710),(267,32038452888361113923944458),(270,96768768712843),(271,129204361732241),(278,8707921672960638042284),(280,70730646913613845308473515),(286,111225086578211405045563464),(291,130307833036971),(298,401447),(308,1540279456911376406),(313,14316114587168257867793),(315,6936809416135599331503817682403334),(321,11879694480),(322,3023159),(330,11806735945873339318304),(338,842273747041968275),(349,1540278906820018198),(350,13873626945170107465812),(353,103916131229862),(355,73450582456316567458594962),(367,87421577379903),(378,224853953536044),(382,1540279456911474710),(391,64986662715332832934453383),(398,11584825526706189451290),(399,1414163272303001642),(400,1414163272303001626),(401,3772914442311994909552078225645594),(402,118207567044679),(418,2250764014361208225820),(420,1094477526070583435),(429,1294399),(430,708167595791297905581151739926),(438,202317119479825),(439,1441185969646010415),(445,220457719136328),(451,26297235985448724523532298),(457,15052930516600733884422),(475,1058466323519627465),(476,127008761258150),(480,1558295504352788506),(481,8670987639222433071242),(483,65289669010057027776749704),(492,32039965665507386935296006),(504,12617969311018801217558),(505,8634062630277010899082),(514,1630361895557636173),(516,1504246261309063238),(517,10603847727),(522,13825851550),(523,104878558012581432909029407),(529,120410080518298),(530,1040455769877831815),(531,279253966913945622),(533,986406526632845459),(534,932356187030601873),(541,164378196393990),(542,3099417838839076028432),(554,34458149440711615975153682),(555,846853145309220564801958363154),(570,1819487788522111016),(578,8929287101596556484765),(583,391847256133091353),(585,73752592536779443454320793),(589,986391134678106271),(590,824256600088977543),(592,8486470663288824971398),(593,828762947891413043),(594,63777580499000),(595,3539006),(596,3440702),(597,3407934),(598,3506238),(599,3473470),(617,522465391034163225),(620,111829881506892948152139803),(621,32438948806682),(622,4381461043096104420541146531512456),(623,279240771163602966),(624,1504253408134668358),(625,133055739748507),(626,968374537145409671),(629,175925887361056),(636,8634058125027915120778),(641,3383355),(642,4243233078742872473638),(643,12618090910408166268950),(644,12765628834750780792858),(645,8486322008206566809616),(646,13893214406),(647,12618090908207934595091),(648,986406530189951130),(662,69521315270132644193656966),(663,522480785270915134),(665,8523413684433464967302),(672,1612345298024587305),(675,32438814507037),(684,102816082665626),(687,130305953980587),(690,1062978719843836079),(707,63778587344958),(709,12175256457150223441930),(712,134706483552362),(722,13873626945170107203636),(728,224306009874511),(730,972895730301067417),(732,128658296430691),(734,87971601784967),(735,954876934013632657),(736,32989308665882),(738,3691380768),(740,34088887386144),(743,31133086873890276648615958),(744,4243233078743140909098),(745,213856219643910),(746,25995004526041467670028294),(747,216055242899462),(748,73146875099735434166681735),(749,213308745809960),(750,34456673516521639867891744),(751,222652312666118),(752,224851335921670),(753,224853617901608),(754,968386083359498375),(755,1896072624640409638),(756,31435871654542306642878486),(757,3514655),(758,3547451),(759,118210050654367),(761,986399381686542483),(762,13208386729564038815782),(763,3514641),(765,720655664368648241),(766,3547417),(767,8523328107792261324935),(768,66499000698567076326113426),(769,279249568330498086),(772,1491001),(773,3547423),(776,216057524879400),(777,218256548134952),(778,220455571390504),(779,216059672625224),(780,3187043),(781,102816082608267),(782,3186983),(784,1017933926738837618),(785,599232802376341099175820443793),(786,3383599),(787,1094503917571063974),(788,127008023109782),(789,3481903),(790,3547439),(791,118209782210714),(793,1441185968370745361),(794,1094503917638443174),(795,8929210537655454359691),(796,3449143),(799,3547447),(800,3383611),(801,32989308600346),(802,1040455773166624934),(803,18740564079054366466899994),(804,118208171557011),(806,16443400371),(808,4026916896),(809,102816753819818),(810,3547457),(811,3187015),(812,3099395317538511470598),(813,3252597),(814,218258695880776),(815,3285347),(816,87421577379898),(817,396364600662540310),(818,824258249557745814),(819,121509928059024),(821,181972664418344),(824,3514703),(825,27506272503542194532073478),(826,3187027),(827,10551929453568162258970),(829,842273746907775115),(830,3449175),(831,8117288054694178029595),(832,3514711),(836,1292583126337929242),(837,3800425643785434152982),(838,3514715),(839,73449143452635238231269527),(844,64685206127272410331078795),(845,986403780672577675),(846,222657078026316),(847,11806195462790361382941),(850,8929066404873380405418),(851,963870386017198219),(852,3449191),(853,69823804979453883109982342),(854,599232499111764944048062873734),(855,100615985512586),(856,3416427),(857,995415378779332754),(858,3481963),(859,837765749569536138),(861,11437373169657520209951),(863,8633923006042299809964),(865,129207784399021),(866,3481969),(867,842270998598623371),(869,114363102060679),(870,3449203),(871,11437499272096421175334),(872,69521167655635012883234963),(874,127007486197895),(876,8633918497494601515146),(878,1094478076094898346),(879,127008023109834),(880,175925618925600),(882,517946946456313882),(883,56630754918456),(884,10738720795),(885,5801308944721869720671272428625942),(886,129207784300717),(887,57180510732344),(888,56630218047536),(889,217903743633626957657296551958),(890,34760417753075723381891134),(891,8929066404873044705419),(895,8965964399368870363290),(897,1425471),(898,963857191340261423),(903,1089957980906864687),(905,95667712679960),(906,12215058489),(907,837755302798901281),(909,8633913996085943459883),(913,711654509138894875),(920,12322906976431257542726),(924,963870386419859479),(925,7018312956572696246439134701535258),(929,3408030),(930,819750799357165599),(931,73450730012249808406995078),(938,1053929183887835183),(943,116562125717702),(951,8043744286519219970071),(959,1094495120404390089),(960,11678122033),(961,14832836817),(962,119311441690777),(963,129207314800721),(964,13893189833),(965,968358042658816138),(966,2842686),(967,1035907085977903135),(968,119311240388806),(969,3383655),(970,3383583),(971,1364715488643178534),(972,1884265),(973,3449209),(974,463919143285162009),(975,196819494158374),(976,10551947470165694996502),(977,129206509478033),(978,522474187530043440),(979,134704872964250),(980,120410416398475),(981,102260688543771),(982,206715971493976),(983,11812552750),(984,1094503917638443206),(985,1040440377856114857),(986,2809918),(987,1523775),(988,3088695),(989,1040428282691272873),(990,1058466873409683663),(991,3099395317540793450536),(992,13893189703),(993,11677589535),(994,3481959),(995,1292580927314640918),(996,100617126535303),(997,968389932254576791),(998,8965964399368870273158),(999,119311441748175),(1000,1094495670428688586),(1001,118211594543305),(1002,1053962173196869770),(1003,10604380193),(1004,9003105585496331542666),(1005,1950092726666346534),(1006,8707921672962785812686),(1007,400864351462228000),(1008,116562259992721),(1009,1053962173465280650),(1010,1035945575932575878),(1011,1044962120431952007),(1012,4021867631414115401768),(1013,129205167055014),(1014,1058448729051619463),(1015,91277699689437103546294314),(1016,1094477525801844870),(1017,11677196305),(1018,968361891486474385),(1019,66496823744058005491163275),(1020,10738720915),(1021,986391685037899935),(1022,202317387653161),(1023,995413729243439254),(1024,986402131471908998),(1025,8633859946850014077069),(1026,2629947),(1027,11806956639297510801440),(1028,127008761110703),(1029,102816283861146),(1030,118208238706841),(1031,66496823744058005826723980),(1032,8486321992267675230262),(1033,3416379),(1034,1094484123408851079),(1035,87421711769734),(1036,1040449725382910154),(1037,120410416455834),(1038,1094488521455362183),(1039,102816485359786),(1040,96768768680071),(1041,11745443889),(1042,153521491862174761384094679062),(1043,972895730905047175),(1044,8670902060383414247575),(1045,133605831123122),(1046,2547999),(1047,1040432131183337622),(1048,14832853192),(1049,213310893555784),(1050,127005338452103),(1051,1425457),(1052,103366643826827),(1053,842269349062525062),(1054,842267148361449518),(1055,102815008776326),(1056,8670811988390934077609),(1057,102815008735371),(1058,50180425800181940729301195231133532202),(1059,601709589591912865571838148760),(1060,968374535870193809),(1061,71032730812578761746538634),(1062,1094504467595583658),(1063,11806704430571552440352),(1064,110016271317445334008168491),(1065,3416411),(1066,968390482077540556),(1067,118207768879242),(1068,127005875364010),(1069,109412145684615),(1070,8633787858466026315806),(1071,1058448728514551943),(1072,13825605679),(1073,102816149790859),(1074,118211795427475),(1075,14295900304),(1076,127007553347719),(1077,11745411121),(1078,6494024117452704669832),(1079,12416630957),(1080,6899906528621179781254),(1081,127005405601927),(1082,720663362091008147),(1083,4239479217460481894408915371786376),(1084,102816753819802),(1085,102816082665617),(1086,120410416431258),(1087,96768768532615),(1088,101716906614956),(1089,129758144512139),(1090,17833685210871661313736710),(1091,1918659564040838266886),(1092,3416435),(1093,8338874179505261527154),(1094,120407194820742),(1095,120410416078987),(1096,1053944579131490442),(1097,1053944579131490459),(1098,936862534497353867),(1099,202317388111920),(1100,129206509420683),(1101,129207784136843),(1102,129207314800838),(1103,202317388111919),(1104,1441185969310400544),(1105,8633913996643820191879),(1106,1040432681274695830),(1107,11745411115),(1108,129205167063215),(1109,65289410557456870878118033),(1110,120410617757896),(1111,120409073991837),(1112,481939041164967978),(1113,94904624852840169098043423),(1114,11745444009),(1115,11585073225236054728730),(1116,1103514963975757970),(1117,990912328639144093),(1118,1058466323049865370),(1119,120410416038027),(1120,15638143161),(1121,118211594215559),(1122,995413729243398294),(1123,96768768565387),(1124,4482848325663525781442146834940040),(1125,120407194779795),(1126,99517681959056),(1127,968389382498336903),(1129,114363102093451),(1130,206724628545592),(1131,129204361674891),(1132,3984978655114472964138),(1133,1035929630799093894),(1134,73450729886136376067539078),(1135,8486326530506415587462),(1136,120407261962379),(1137,1058448728715944075),(1138,1094477526070509718),(1139,1094477526070542490),(1140,113812742299787),(1141,1094495120471548054),(1142,87971601817739),(1143,6899911046515867697290),(1144,118211594494102),(1145,120410617782426),(1146,856757873700759480692629520406),(1147,1094498968359362743),(1148,828762948898070675),(1149,87421711704209),(1150,129206643695786),(1151,34088887451696),(1152,27506161805062804009533446),(1153,127007620407462),(1154,8634067138824709456076),(1155,100615985488010),(1156,986391685037965471),(1157,1040449725517127830),(1158,13355929156955920621615),(1159,206715166064665),(1160,129207784661197),(1161,87421443252359),(1162,1099011914909311159),(1163,102815075917981),(1164,118208171548817),(1165,8965964399369407144070),(1166,26296202859679909463449626),(1167,8966176068551893532811),(1168,100616656593031),(1169,87421510402081),(1171,10671570977),(1172,481917599077490714),(1173,8671005645374336917638),(1174,118761685926023),(1175,279253416822489110),(1176,842272098110095499),(1177,109413756493959),(1178,8486331036855090659496),(1179,9003105606939157643476),(1180,196819494387782),(1181,824256049930616982),(1182,116010826260627),(1183,896316943107408007),(1184,1040455771153162409),(1185,1040455772629491847),(1186,941364485729689761),(1187,8966135536155247419546),(1188,129206576603275),(1189,824256598410469415),(1190,1044962121572802695),(1191,1094492921246490777),(1192,8707921672962785788108),(1193,100616052662425),(1194,1040450275608510671),(1195,1094503917571219657),(1196,1396146124410445865),(1197,4206335084793312657414),(1198,118208238706823),(1199,34456489031064304971251730),(1200,1040449725516931207),(1201,4243165518152533000218),(1202,34088887451680),(1203,100616052662407),(1204,990912328102273183),(1205,1040455773166362759),(1206,14832697501),(1207,1441184319908610073),(1208,8929206035155875692742),(1209,170435509936178),(1210,1094504467595583690),(1211,1040450275608436886),(1212,133605831139541),(1213,133605830860978),(1214,1094503917570941109),(1215,215419400557778545337688121373),(1216,8929264587446643253417),(1217,1058466873409249419),(1218,923349534779777160),(1219,71032915316044996990574763),(1220,12765664862997775466522),(1221,842273746907816075),(1222,103367400792108542871592982),(1223,986391685037965469),(1224,11806753962470872121376),(1225,1040450275608019079),(1226,8929066404872709161106),(1227,96722736381154319212675104),(1228,133605830910133),(1229,3022910),(1230,1540278906819698713),(1231,63475173277808086433841299),(1232,8929215044004330766538),(1233,828762947421692051),(1234,8966176069101918019757),(1235,8929264583050610270409),(1236,1094478076094898315),(1237,120960977158219),(1238,1094477526137757862),(1239,12685107368),(1240,205062408601640),(1241,121510733349021),(1242,8560329705972183711912),(1243,8929061901822569136274),(1244,8929264565456209174663),(1245,86865177083936),(1246,1094495670428213395),(1247,130307899949224),(1248,842273746773524627),(1249,10671538209),(1250,65288746528717261354746001),(1251,1094498968963309715),(1252,118208171532426),(1253,1094478076094898330),(1254,6494033124652764766344),(1255,129207314809039),(1256,1044962122311327951),(1257,1058466323519676623),(1258,8929215044004330725581),(1259,1058470171474780360),(1260,55617266144289887205113992),(1261,13893156939),(1262,1062970472500002995),(1263,64383048328715367900954771),(1264,6899884020518647644294),(1265,27447951409),(1266,100615985504401),(1267,10604478497),(1268,14564376781),(1269,932353985255563403),(1270,86441553801713007995387935),(1271,1094477525197996179),(1272,1666430276136091730),(1273,1040455772629557383),(1274,1044962121035997319),(1275,1089990971155439762),(1276,8929264581400738447499),(1277,8523368657784717525126),(1278,1040449725315375251),(1279,127008761389254),(1280,130306356682952),(1281,129207314800794),(1282,1040451924674601105),(1283,6752224489640446550161),(1284,15638143153),(1285,3691372576),(1286,1094503917571080390),(1287,206720400785512),(1288,116008611299462),(1289,116009685147786),(1290,8375664079363223412871),(1291,118208171556999),(1292,1058472920723611783),(1293,2744382),(1294,968386083560824967),(1295,15638077608),(1296,1094503917571096746),(1297,70730204169238078947467402),(1298,10201276503),(1299,118211392749703),(1300,7305658334849832984711),(1301,927841589400092719),(1302,599232500292500697545736077446),(1303,851283146058317978),(1304,102816485294234),(1305,69519986919886462005698694),(1306,14362542169),(1307,1058449279075868826),(1308,1094503917571219669),(1309,12765628834200420999194),(1310,1035927981598785670),(1311,8671005642625087791238),(1312,3911061066183835009030),(1313,7674768860558251925640),(1314,1058466873409659027),(1315,1044962122311000233),(1316,188573224206392),(1317,968391031765778567),(1318,96218407903275),(1319,1094478076094660755),(1320,846779546028318867),(1321,1040448076048335047),(1322,129204428857483),(1323,127008761045158),(1324,11745443879),(1325,968376736504078470),(1326,1053962173465305226),(1327,968388282987135111),(1328,102815008735366),(1329,118209782145162),(1330,6936818041062713122950),(1331,468430992672538662),(1332,111611974221965),(1333,114363102445643),(1334,517946396431958042),(1335,824246703410618515),(1336,1094475325906346131),(1337,972895730300936330),(1338,70730646931632093517660294),(1339,7018293144695921571928420030791706),(1340,127008760987814),(1341,8929174493463661822102),(1342,824246153319227537),(1343,6789226074074862731402),(1344,8671010147324763955334),(1345,129207314800841),(1346,128658296356969),(1347,64685169125684126080393350),(1348,1058472370632253579),(1349,12618554848791562485782),(1350,15828396406213748391958),(1351,13355924648408021327914),(1352,8966176068551893745832),(1353,103366643605651),(1354,968375087236792473),(1355,842273747646120104),(1356,65893947393870761792094364),(1357,1099011914909573335),(1358,1094495120471548039),(1359,990912328102273181),(1360,1058470171138973835),(1361,1094477526137757831),(1362,6899911046515666370695),(1363,50180425800181033961131493015947657256),(1364,100617059377297),(1365,120410617364555),(1366,1040432681274720431),(1367,114363102224523),(1368,69823804974949733793865862),(1369,11437499272096421175318),(1370,842274846889312426),(1371,102816485359770),(1372,828762948898177171),(1373,981870484633411611),(1374,119860592730187),(1375,23878572599396683990958111),(1376,120410080764061),(1377,1094495120403939478),(1378,11437373169657520111647),(1379,129205167055017),(1380,13824811039),(1381,13825720367),(1382,100615582834826),(1383,87421510426759),(1384,100615985512583),(1386,101716705263788),(1387,1035914785915191329),(1388,1099011913835569335),(1389,118761685672083),(1390,6936696433977169379421),(1391,3383358),(1392,2629694),(1393,6899911046515666395271),(1394,56826413324833400558870668),(1395,1058470171944280203),(1396,6863017558368784269427),(1397,34088618950688),(1398,12766061180315008196639),(1399,9039999101135031689382),(1400,120410416423051),(1401,1657384043480326221),(1402,8671010164368804864151),(1403,6899906538517657018518),(1404,8634058125025498710151),(1405,70730646931628243549544618),(1406,8966135553199758000274),(1407,1751930493697449994),(1408,162181455118376),(1409,17833574498879822037737478),(1410,846779544954421395),(1411,13355924648405873582125),(1412,222654258995218),(1413,73450914551752541345202310),(1414,842273747780182166),(1415,111829881547431942942285874),(1416,1359921),(1417,10604445729),(1418,3506223),(1419,11812519982),(1420,8117409652433872838689),(1421,8486344547104015343750),(1422,792720405232156705),(1423,100065222270992),(1424,846779545893945483),(1425,8117346603139205382289),(1426,8080642294766793973914),(1427,7674750846159474008204),(1428,8117382631936224346265),(1429,1094503914618151085),(1430,238048025894944),(1431,8634058128326718439562),(1432,102814874558598),(1433,833266548458487961),(1434,7674566196924947456136),(1435,842274846687944858),(1436,1035945575932190859),(1437,8634098644228005576842),(1438,534845109737661303627906728072),(1439,34759827421229969580310534),(1440,98967926169768),(1441,108203104088588605979025455),(1442,69521167673662056447795350),(1443,8154384211972057038987),(1444,128106997792936),(1445,1360121175480811558),(1446,7637740264971633303691),(1447,1040450275608486038),(1448,1058470170803527819),(1449,968390482211291161),(1451,71032730817082911062605962),(1453,87421711687819),(1454,1099011915513651410),(1455,1035914782559297553),(1456,716158662213771398),(1457,842273747645841542),(1458,1040455771018879144),(1459,55616380669045303061651592),(1460,103915392925853),(1461,48362825755862776908226697),(1462,842273747041992851),(1463,71031291808897980798419078),(1464,120410617389210),(1465,1414162721406165018),(1466,133605830647955),(1467,109412029908202684592807978),(1468,73148683042801838890270855),(1469,8966158060200966676649),(1470,842274847224881318),(1471,8929206034605582499975),(1472,842270998598467723),(1473,1094498968694874259),(1474,7453326872378002735243),(1475,986406528176349318),(1476,202317388120111),(1478,10201727009),(1479,65289927079803932852248712),(1482,85768014356507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c48a87971695 0x14f45488653059a 0x6cc551876d02aa 0x76c0ea874b039e) (w 0x1b8a325c81d031a 0x14f42db82070fb6 0x16642cf85c30dba 0x1d2c3b6864b0a3e)) (q (w 0x6340d981d503b6 0x55455182f1103a 0x90c549418d854e 0x208c3a5464b854a) (w 0x1cde549800a8dc7 0xfc43418655100d 0x28942e18ad9088e 0x147c36f87710672))) (q (q (w 0x26b44d480b9108e 0xbc419c896487e3 0x3ca3b4c9ad1352 0x147c36f8769124e) (w 0x8ac0228b33108e 0xb0c4d6832b0486 0x2ccc1f847699352 0x15fc2b58567069a)) (q (w 0xe1402182c304e2 0x1d2c4d48b2d0d92 0xbc4153833704ca 0x10c21989e7135a) (w 0x1da419b81390286 0xfc61538895086a 0xdcc13388c7106d 0x56c39e46c98c9e)))) (q (q (q (w 0xce44f386c90f2a 0x50c09c81191352 0x12dc47b46c98172 0x1da621987e50a3e) (w 0x74429889470361 0x90c02284330ed2 0xfc436488e7123e 0x90c59b43f19352)) (q (w 0x170c2cc424391ce 0x1b1c46d46c9854e 0x10cc36485310362 0x7cc16482430086) (w 0x26a41f882ef05d6 0x170c3ec43f1854e 0x1f8a363c3f10016 0x26940a488dd0a62))) (q (q (w 0x6c436389cb14a2 0xfc400587d9059a 0xa9c17782eb03e6 0x272c5ba800a8d8f) (w 0x1b1e1f886c70d92 0x8bc3b4c5610fc9 0x298c4d6868f03a2 0xb3c32581b1054a)) (q (w 0x1cdc364800b0fb2 0x1da2347c3f10d8e 0xb8c5be822f0a3a 0xa9432582cf0d1e) (w 0x1b24531800b0fb2 0x1dac1f886c70e6e 0x272a0c6c155031a 0xa9c17582ef0486))))) (q (q (q (q (w 0xa9627d89d48487 0x10c20d7c1af0d49 0x6bc2bb42cf8fc2 0x51c56841af848e) (w 0x13ee1bf851087e3 0x21404180270341 0x14464d487368343 0x15de2d3845f0b35)) (q (w 0x1d2a325cb7113cd 0x73c0ef468f8dc2 0x1a961a7898e83bf 0x23e202ac00900a9) (w 0x4b450346c78616 0x14b6003852c8d93 0x296a39bc35f0fdd 0xdf450e4769800a))) (q (q (w 0x1a7e1aa869e8f2b 0x5523cbc3591695 0xd8c37545cf8b9e 0x1bae0038a3286c7) (w 0x2092001c3550005 0x50c498436186c2 0x1f6e11c88508fb3 0x1b423f7c005150d)) (q (w 0x25c07b46d181ce 0x20761cd8382812f 0x1b8a00cc0190409 0x2e02102c3750dc2) (w 0x7f45a446e38296 0x1f9e1d287e710e6 0xe52411c2fb0e65 0x4404a45278a4e)))) (q (q (q (w 0x2b1435d8341006a 0x182c31f83710cee 0x95456243418caa 0x1e24500842e904b) (w 0x5d408c8adc906f 0x101c1f748478782 0x1dec2dc8a6687df 0xec0b544078eee)) (q (w 0x1f3201dc15702a2 0x7f43dd4151869e 0x4a451d4157948e 0x119c155859c8f77) (w 0x21460f8893a8b3b 0xb7416d82b30129 0xace1ad85c8812b 0x22560c1816713cd))) (q (q (w 0x283a3efc27b0fbd 0x9ec37d48d18f32 0x236e06a8b668df7 0x26b246ec785171d) (w 0x7260e4884103f2 0x2a205bc1a3016d 0xec0b240a981aa 0x68e1c6815c8077)) (q (w 0x836277820d09e1 0x14842c68289105d 0x2a420c5830a26 0x239e3f5813f0042) (w 0x64e39581930e11 0x2a5407683090e21 0x6c247cc2f105d6 0x2b9213ec27d04fe)))))) (q (q (q (q (q (w 0x2e42134925815a 0xe3406585e89263 0x2286450875c9277 0x24e23c6c78d0a11) (w 0x4424a3c38d0a2a 0x1c9a165c1150596 0x2aec3b0811d0e46 0x1c8e1078642823b)) (q (w 0xac4051809b02c5 0xea640a83a88563 0x15fa1c7c38f08ad 0x204141457f84e2) (w 0xcfc321424b8496 0x1c3a3411f823e 0xfe420185548e4f 0x7bc0f3852a87f3))) (q (q (w 0xaa404e882e83df 0x263e28e8b748e8f 0xee24a0c94114f1 0x14741ce895714e6) (w 0x1c7c0c8872a873b 0x2046408875c93ab 0x274e4e983b70705 0xbd4377849f05b5)) (q (w 0x1f14295851b0d46 0xbd6253863f095e 0x127e51c89570705 0x255e0c189671625) (w 0x24a20efc1d503bd 0x1ef2500c1190512 0x280c22f814d1366 0x4a41e0414d86fe)))) (q (q (q (w 0x266c2c04a03889e 0x1f063e082ba9337 0x21e409e818715d5 0x98c13382f116fa) (w 0xcb400f82e6940f 0x106c0c6820d0866 0x2baa507c1d504ca 0x17443908ad70612)) (q (w 0x1b2c21a8581150a 0x2b7c3608aa501ba 0x99410d820702aa 0x148c4f9826304ce) (w 0x75420d818d0fda 0x281c50783c90ef6 0x6340ea83f102aa 0x19ac1eb47218836))) (q (q (w 0x1cb21fec3fd047e 0x155c28a88450686 0x180c01c81e707fa 0x12bc35a84a70c5a) (w 0x1da0f3c2b902aa 0x162c1eb870b07fe 0x82c33681ef03da 0xa242c684530bc2)) (q (w 0x81c2a982110662 0x222425787c503ce 0xce457582b90956 0x61c38781550b92) (w 0xcc422989f080ef 0x17440f782070416 0x222425787c50a2a 0xae45af81e78956))))) (q (q (q (q (w 0x7b62e4833915d6 0x1c3c0f681e70e15 0xce457582b90e0a 0x1c140c380770b92) (w 0x55426a813d028e 0x21140f3870e80ef 0x81c11782330e0a 0x172415c8339066a)) (q (w 0x18b43a582d115d6 0x2b441e487d7094e 0x341688077041a 0x148c4f98b150bee) (w 0x6340aa87210e96 0x1c843a582710836 0x1c843a583f10eaa 0x2444541844480ef))) (q (q (w 0xf9c2178a190a42 0x1de20d818d00ee 0x8400f81330ad1 0x286444e820d0a42) (w 0x4ce20d818d07ce 0xa641788b7d0d1d 0x7c4f382ef05da 0xfc42198a9f0042)) (q (w 0x106c0aa84a70caa 0xa6418941e79062 0xbbc176802703fe 0xc2437341ed8046) (w 0x55451287770e3e 0x15ac2bf41ef8836 0x7541a6874b0b9a 0x248458681ed0362)))) (q (q (q (w 0x10d43b881ef01ba 0x106c0aa8adf0d82 0x1b6c3d6877683df 0x754347421195be) (w 0x9c089802305e2 0x279c1088a3501ba 0x22e424584911176 0x19541f881ef0b3e)) (q (w 0x63429189f3094e 0x20c43f0841b02aa 0x79a089c4410266 0x44e22081130852) (w 0x24ca0f3c4810221 0x1dc089843105e2 0x1a3a0f7c005000e 0x684029824504ca))) (q (q (w 0xfc44f38aeb04ce 0xa94002811303de 0x1c0aa84a70caa 0x1212029c41b031a) (w 0x14c35288af048e 0x63415280070266 0x27cc08981df0836 0x63400381330a46)) (q (w 0x1c00280770836 0x10d4138899a80a7 0x1fb43a588690a76 0x5544fa89f30a46) (w 0x152a03bc41b031a 0x1522089c0770402 0x44c4998431077e 0x1b0c54b411380ee))))))) (q (q (q (q (q (q (w 0x63403b8521126a 0x14341fa87ed0836 0x14499843300a6 0x73c00c8aa480ef) (w 0x44c14180770356 0x14c28683f50fda 0x6600289330866 0x2df43f18299127d)) (q (w 0x1de00281d50fda 0x44e0c189670fad 0x106c0aa827115d6 0x6417880770e96) (w 0x2a34256401980a6 0x4ce3ce871e80ef 0x1d2c3bb8a3512ae 0x27a4246881c8343))) (q (q (w 0x7c401489c50046 0x374043824b0502 0xbc457141df804e 0x129c32a826706ea) (w 0x77c0c1841b02aa 0x2a620f7c1a10032 0xce421781ef0482 0x55402982670b92)) (q (w 0x67c0c189130836 0x7be0d0801903be 0xcd2108ca69085d 0x20c108824f048a) (w 0x77c0cf814f03de 0x64013891300a6 0x9c4378414f8342 0x8fc2bf41a18eee)))) (q (q (q (w 0x53c21a81a083bf 0x53e20d81550e96 0x287c51a8b7b00ed 0x27d420d815500a6) (w 0x76c0f680b90bfe 0x21a400c814f074a 0x2a5c1744053829e 0x21ec4ab8aeb05e2)) (q (w 0x754554826304ce 0x106c0aa801900a6 0x2a5c18582e680ef 0x21ec03b80dd1682) (w 0x7541328aa904c6 0xf0a00cc01900a6 0x1c2ec405387ba 0x1f844c28a5e80ef))) (q (q (w 0x60c01383a30bca 0x27620a7c0dd1496 0x122403c41ed8616 0x2043f080b30222) (w 0x1e64e6804f0492 0x8c059839b09a1 0x6c40e78029138a 0x259c4f381ed00f2)) (q (w 0x60c0898027029e 0x121c0f3402981ba 0x44e00288a280f3 0x255a0a7c0ef119d) (w 0x28412140298052 0xa9c47b8afd014a 0x2c0a48b6c83cf 0x28404e88bc83db))))) (q (q (q (q (w 0x8460028b1a83df 0x234c1ef804b008d 0x12e1388aea808f 0x1ed415d422f8e96) (w 0x99c13887ae8483 0x92e0d688cc848b 0x28842e380430669 0x1e9c2cb424f909a)) (q (w 0x1092140cb7508d2 0x76452b4283803a 0x76c4a082ec8533 0x14d41008a78854b) (w 0xf14101854c869b 0x18fc41283748407 0x5040c0439b8caa 0x60c575414183aa))) (q (q (w 0x37606e80768747 0x29943ec8225145d 0x4be09781808787 0x255422d83a10ebd) (w 0x21441608b40878b 0xf7612d8a7f05de 0xffe3bc878d0ed5 0x8f2212c34f0db9)) (q (w 0x25bc58144298d82 0xc2426485ce888b 0x1206074814088a7 0x2baa242c1e916ad) (w 0xf02136c26d060a 0x1a3409184df0126 0x100c3f44093895a 0x2fe26480be8913)))) (q (q (q (w 0x114622880c311e9 0x1f8a246c2c1105d 0x14da248c433008a 0x2ad2268c1fd03e2) (w 0xc6421345358492 0xcc218cc4df12ca 0x75c12f8aad0a6a 0x14d650d873084bf)) (q (w 0x15262db836b0b01 0x1dea2a5caed085d 0xda430145538c4e 0x60c4ae45578c86) (w 0x162e3f088548ad3 0x8322e7c8670861 0x1dea106c1470be6 0x1c9c3bd45d993de))) (q (q (w 0x16642e18a4e8bcb 0x26ea2f9c2ab16ea 0x45a2fbc8230df6 0x806101854d0402) (w 0x10e42c0836b0ddd 0x17fe56f86c10a86 0xf02000c001071d 0x1142093c12707a2)) (q (w 0x95c49741238246 0xd7e1af8a6d051e 0x1dea1c7c84d0ef5 0xa743bd43d188c6) (w 0xa86150877a853b 0x1dea151c2a30ef5 0x16643bd44518b52 0x165e2cb877a88c7)))))) (q (q (q (q (q (w 0x1dea2ccc59b0ef5 0x160c2d5451d8a3a 0x16a63f8877a8b37 0x1dea291c5830a45) (w 0x163c3bd45958b2a 0xabe2c182ae8b1f 0x1dea237c58308dd 0x16443bd45a78b4e)) (q (w 0x116e22d877a8b23 0x1dea22fc45f0ef5 0x160c236446188c2 0x11c62c1847088db) (w 0x1dea234c4690ef5 0x164c3bd446788ce 0xa9e153877a8b27 0x1dea155c2ab0ef5))) (q (q (w 0x160c29042a98552 0x16ae47b877a8a43 0x1dea313c91f0ef5 0x160c4b8466b91ca) (w 0x1bee4bc877a8d1f 0x1dea382c7b10ef5 0x20ac3bd470f929e 0x1c9e4ba877a8e43)) (q (w 0x26e2396c583134d 0x160c4d047558b06 0x1e3649b877a8ebf 0x1dea3ceca0d0ef5) (w 0xb1c3bd47a7937a 0x1ab62c186ac858f 0x1bda3d8c583136d 0x160c27146f78b06)))) (q (q (q (w 0x1fa6527877a89c7 0x1dea3f6ca9d0ef5 0x2a8c3bd47f19536 0x209648a877a903b) (w 0x1dea36ec6dd0ef5 0x25ec3bd482b935a 0x21564d2877a909b 0x1dea451c8eb0ef5)) (q (w 0x2b0c3bd477f8efe 0x22ee4cc877a9173 0x1dea02ac0550ef5 0x2bf43bd48cd92fa) (w 0x2396577877a919f 0x1dea0fbc58303ed 0x2e0c3bd48eb96ba 0x23de4e3877a91eb))) (q (q (w 0x2dfa48ac58314f5 0x160c516491f8b06 0x24ce2c18b789243 0x26021a4c3490ef5) (w 0x160c31b49358b06 0x24de5ba877a8c6f 0x1dea00dc01b0ef5 0x1f443bd47cd8f9a)) (q (w 0x24fe4d4877a8fa3 0x1dea48dc91b0ef5 0x2cac3bd46ff8dfe 0x188e2c186229283) (w 0x1dea31ac6350ef5 0x160c39d494f9396 0x6be2c181ae8e77 0x1dea0c6c18d0ef5))))) (q (q (q (q (w 0x14443bd42438486 0x255e2c189948a23 0x101a4aec58313ed 0x15dc3bd44078b06) (w 0x25be2c189f88aef 0x1dea40ac8150ef5 0x5443bd497196f6 0xac62c182b082a3)) (q (w 0x1dea2cec59d0ef5 0x7243bd43a98752 0x93e127877a8393 0x1dea212c4250ef5) (w 0x263c3bd439d873a 0x127e24f877a92eb 0x37203bc58300ed 0xf143bd40dd8b06))) (q (q (w 0x1d1e3a3877a878b 0x1dea0f3c1e70ef5 0xa043bd414d829a 0x25e6538877a8503) (w 0x8324bdcb0b0ef5 0x17cc3bd420d8b06 0xc7411a83728b07 0xbcc16985db067a)) (q (w 0xb4e2f6865505ee 0xdb2179c44f0ee5 0x29843b1431d8f32 0xd56071800706aa) (w 0xd5407183a302fd 0x38c0c089a305e2 0xbc4191872a86db 0x268c330812d040e)))) (q (q (q (w 0x9840c18119027e 0xdb4133817f0302 0xc8e1aa80e3000e 0x1dca1aac0eb0281) (w 0x22ec0d8436d82f6 0x22a4130851f0436 0x17ce4d783308747 0x464223835706d9)) (q (w 0x51c46183550eb2 0x9342e6436d942e 0xca4150864d0362 0x13cc1d1825b0be6) (w 0x29cc461895d06da 0x140ec80210396 0x72e50b8147000e 0x72c13182670b89))) (q (q (w 0x3ac0bf81830eb2 0x20ec19a41cb86aa 0x72c005425b8fd2 0xd5609f81430653) (w 0xca21b6c3d107e5 0xf0a194c3550c92 0xd5419488430396 0xca60028a3e8397)) (q (w 0x109a1aac71515d5 0x14143b243a3851e 0x14f42fa45f38ece 0x1d945a187508beb) (w 0xa3c49446498ece 0x141e3da85068cc3 0x165a3bdc2890b31 0x18244c847e9888e)))))))) (q (q (q (q (q (q (q (w 0x22a65ca87729077 0x5616c801505ad 0x230e4f383511129 0x6cc0de83b90e7d) (w 0x21d643a800a92bb 0x2c0d68a5503b9 0x24dc04f88b883bb 0x1dea04fc2c70c42)) (q (w 0x11f429742c78b3e 0x296416b444b8896 0x22dc5368367040e 0x12ac40984a90c72) (w 0x26c157477b851e 0x26e1998165058a 0x148a157c1430ded 0x75c40482c58fd6))) (q (q (w 0x1d2c1628a56926f 0x4fc4d78b04858b 0xb140e681d90016 0xabe3a58937055e) (w 0x2a162c2fb06e1 0x3bc03b493792ce 0x247e077891e92fb 0x106c0c6863708e1)) (q (w 0x1ed63da82fc9303 0x1a224c7ca4905f9 0x1c041b186898252 0xc041ba49958e0e) (w 0x19c327820b04a6 0x2b7c13680931162 0x2654386818d0a2a 0x1c2c1f483eb0e0e)))) (q (q (q (w 0x106c0aa86f90016 0x82e223805d0792 0x94e4b789030789 0xb9402e83371329) (w 0xfa4022804304a6 0xf24223820b13f6 0x38421984310316 0x28439e84b3104e)) (q (w 0x5542e4420b8172 0xc0634487a084db 0x9b419c832f0e02 0x214c3a1426d8e0e) (w 0x4740d288468d13 0x69634484470782 0x56c18280590889 0x129c32a860b06ea))) (q (q (w 0x69438e8761067a 0x106c0aa8339065e 0x62c15940598316 0xb94136803f00b2) (w 0x10c130826704ca 0x209c00583e9008a 0x82c3a580a10966 0x10cc1e480e10316)) (q (w 0x106c05c84470e7a 0x12cc413800a80b3 0x2c4c025418b8142 0x106c0aa82650e96) (w 0x11417182f101c2 0x16320c5c4330316 0xa2425486cd0b72 0x106c0aa825305d2))))) (q (q (q (q (w 0x69622d84b3088e 0x6cc3bb853d080d 0x106c0aa81a503ee 0x10c43f0845b0a46) (w 0x10cc1f580590316 0x28425988270016 0x19f451a82fc80b3 0x106c0aa87710952)) (q (w 0x2b3402c84470172 0x240c22f83828317 0x2274365850d0a46 0x10c0b141a58a72) (w 0x9b6219820b807e 0x11ac243818313ce 0x233a159c7a90d66 0xc043b142e985ca))) (q (q (w 0x147c17443058ee6 0x164238885904ca 0x62c02283eb0142 0x1ca41078b7285d3) (w 0x214c1e087750ec2 0xd7408e86051026 0x67c02e8994865f 0xba43a5832f0416)) (q (w 0x106c0aa83c907d6 0x3cc15984470172 0x11ac24386b30e7a 0x28402c818b1302) (w 0x1660c587a90866 0x9020c5c19f0fed 0x1dc40cfc41b02aa 0xaec3b842b3888e)))) (q (q (q (w 0xe1405c82b285d3 0x1c2202cc059096e 0x1a0417e82b38fbe 0x5543eb8771095a) (w 0x10d422380b90836 0x16405080f70d96 0xa3c4ab8762865f 0x174428a82070b1a)) (q (w 0x1b343ac87790eee 0xcbc3f0845f0952 0x2274223841b02aa 0x10cc27383c90d96) (w 0x16405080f7003e 0x3dc00f801d034a 0x5d2197c0590142 0x12b43468adf0852))) (q (q (w 0x1ddc3cc898f098e 0x11cc05c87730c12 0xfd400e85530a9e 0xf24002846b0702) (w 0x1b2c21a801f0866 0x3dc3b8832f08e2 0x55422380590142 0xfac005432f8836)) (q (w 0xcbc050878a8853 0x217c17f822e888b 0x1d6439e83050e3e 0x111407884330792) (w 0x111c05c841b02aa 0xcbc25b80a100b2 0x8bc3c58b12845f 0x12dc44c80a1065e)))))) (q (q (q (q (q (w 0xcbc25b889d065e 0xbfe3e5832e845f 0x1aa402e85f50e19 0x1e3c3a281bd0952) (w 0x229c2ad43058e96 0x16e425586b10ef2 0x106c0aa85230c8a 0xf2420d8155060a)) (q (w 0xbfc1f48a130c8a 0xf4402c822f0a46 0x116425b82cf065e 0x255c39a4305865e) (w 0x16342ad828f040e 0x12ac42e86cd0d62 0x1ccc3a0873f0952 0xfa45098645060a))) (q (q (w 0x148c17f83c909ce 0x111c20d815507a2 0x8bc19780590142 0xc1625b87e285ff) (w 0x1d2c222c49104c9 0x1d5c18087508c0b 0x12462488a3c8603 0x78a305c11d09bd)) (q (w 0x78e00e86f70d56 0x62c0f189e70c15 0x10c443384330086 0x554539801d01e2) (w 0x1cf402c80b90836 0x121c11785230142 0x12cc25b868f0906 0x279a00ec2ff065e)))) (q (q (q (w 0xd720f1c1830416 0x1d8a105c3630316 0x1d64136811d06be 0x106c0aa820b0306) (w 0x1d2c25685eb11d2 0x55400280f1088a 0x28439e80b90836 0x12dc3478483090e)) (q (w 0xcbc00e82ff0966 0x1a3a00ec059045e 0xcbc25984b7165e 0xbfc00e822f023b) (w 0x8bc17f811c803b 0x4640228956823b 0x10cc20d815509be 0x120c00e811d1632))) (q (q (w 0x28405c868f090e 0xbfc25b84b300b2 0x25200ec73d065e 0x1d1402e80670a16) (w 0x106c0aa82110e96 0x137c31f83150066 0x17620d8155094e 0xefc4e88595066d)) (q (w 0x10c421983c5008a 0x2e4167805d11d2 0x7422d873d0966 0x17602c832f096e) (w 0x1d2a04ac1011669 0x12b42f583630922 0x476002841b02aa 0x129c31f82fb05b5))))) (q (q (q (q (w 0x94c1e481b30602 0x111c20d81550866 0x10c422d87e1023a 0xbfc25980b900ba) (w 0x12dc00e873d045e 0x1f5a02cc059065e 0xcbc00e845b0fc2 0x2c9c1c1401d80b2)) (q (w 0xfe2df83df007e 0xcbc25b801d0861 0xfe3f0803e803b 0x7417f822f0609) (w 0xe14120401d865e 0x3ac0a3847080b3 0x27aa02ec0a102fa 0x3b43b8411d896e))) (q (q (w 0x75c118420b803a 0x8761308263043a 0x1a62117c8bf08d5 0x8bc1bf8381128a) (w 0x26043f7817d043a 0x3a4050800b1052 0x151a10ec01d01da 0x1d2c395876304e2)) (q (w 0x275405080ed1302 0x87400e80d916b6 0x11ac0a2822e843b 0x3b4050821d10ce) (w 0x241c00e421d803a 0x164218421d843a 0x55410584470172 0x17202cc21d0836)))) (q (q (q (w 0x1c44c88297034e 0x2ac0128159067e 0x18442fc86310be2 0xecc23f808d0c2a) (w 0xb640f5823b057e 0xa5416280ff01fa 0x1a0c32a85fd0c7e 0x289417e84d3131e)) (q (w 0x1c7c17c84470172 0x125407a800d0eb2 0x7420d81550142 0x2b84102400d80b2) (w 0x2724022841b02aa 0x1c7c17c800d0ee2 0x3602c801d0eb2 0x961c083db08d5))) (q (q (w 0x3406b80a10851 0xe142e7405d803a 0x111c20d81550482 0x1dc405c817d033a) (w 0x941fa804308d6 0x28400e800d01b6 0x28406b880100ba 0xba2006c01d001a)) (q (w 0x111c05c8385096e 0x360068432804b 0xe1425b82410ee1 0x2e420d8155001a) (w 0x1a04012400d888e 0x11c428e83f4804b 0x284c05081a50a72 0x7c286843301d6))))))) (q (q (q (q (q (q (w 0x1c7202ec01d1422 0xbf41e082db01f6 0x12a4340868d0c72 0x4643bb81bd095a) (w 0x60c20d815502fa 0x158444e82650e96 0x10cc1e484470a3e 0xa2407d8930811b)) (q (w 0x106c0aa87210e3e 0x35c02c800d0eb2 0x106c0aa87b5003a 0x11c43b884470172) (w 0x28400e80eb08d6 0x284273817c8143 0x10cc3b8805d011a 0x284400f80eb01ae))) (q (q (w 0x60c00e80b91426 0x17602c800d0eb2 0x60c02c811d0d4d 0x16600e805d001a) (w 0x67a046c18313d5 0x111c05c808d070a 0x16406d877100ba 0x2382006c00d003a)) (q (w 0x13343c8401d8306 0x11bc00d4059896a 0x1345a3816680bb 0xe0427e805c809b) (w 0x2860588160811b 0x165a055c7f90015 0x182435d40eb8b3e 0x25540068b4e81eb)))) (q (q (q (w 0x3f629d88d481f7 0x121207fc1d30aa5 0x55c0d8411d8a3a 0x147411388bb0d86) (w 0x25d423488bc82af 0x69628e8808833f 0x7ae07d87831031 0x8162ad8a4d0b01)) (q (w 0x2b9c5b781490015 0x14042e6420b83aa 0x63c575421d8916 0x28c40d8422f84f6) (w 0x8c61138ac70ab2 0x20a129c45d13bd 0x64434f4261881a 0x3f607e84628323))) (q (q (w 0x9b61c1849f12ed 0x141d3839d0f39 0x8b40e681b0852f 0xdf44c342cf930e) (w 0xba452b822c85d3 0x23d40f082a3059e 0xf9400584670b3a 0xdf40c285730e4e)) (q (w 0xa5c28e86fb04da 0x27fc2ca84c0830b 0x1d62136c993074e 0x2e431442979416) (w 0x1c0c42188ee8547 0xd6a167c35b0f6e 0x2e04174c2cf120e 0xb3c17287030f6e))))) (q (q (q (q (w 0xb3c07487b7107e 0x50c48342cf86b6 0xb3c30d82e885cb 0x1eda167c7030f6e) (w 0xd6a172c35b05ca 0x5041ad42df85be 0x1c0c17282df0f6e 0x504568835a8283)) (q (w 0xd6c0a0818085bf 0x38c17089e085cb 0xb7c0a087b705ca 0xb3c0bb83590e92) (w 0x21e43db42df86b6 0x1edc5be8141059e 0x1e041bb42e1859e 0x20c32a86fd032a))) (q (q (w 0xea413489030d06 0x7e40ff8971070a 0x21e405c83390362 0x106c1578243129e) (w 0xd6c0bb82f102aa 0x41438982df0282 0x1edc01e8221059e 0x251a041c2e106b2)) (q (w 0x16ec12186db0f26 0x554229853d0172 0x50416782f10f6e 0x20c3a682df0992) (w 0x41438982df0992 0x1edc115874f059e 0xd6c35782e106b2 0x4ac19b40838282)))) (q (q (q (w 0x1edc04182cf06b6 0x2bdc1ad40838282 0x1edc167808305c6 0x20e1ab87590e06) (w 0x118a082c45111d5 0xdd2095c2890b3e 0x195429a807300ea 0x1962039c083094e)) (q (w 0x5d41e0803509c2 0x113c26384c51202 0x50655c8ae880eb 0x20c16c882d02b5) (w 0x6c454b881e82ab 0x5de3f0894882eb 0x27fa0cac4f90dbd 0x94446f41ff8742))) (q (q (w 0x1ef420789ce84d3 0x228c2f2851f13a6 0x294051809d0c42 0x15602a8180859f) (w 0x20c28282d50575 0xb8606a88c485bf 0x612171c1d712f1 0x213418940e581ca)) (q (w 0xba604184a485cb 0x24003813510e1 0x2a623380a885fb 0xdd212cc08304b1) (w 0x20c1b942ff8106 0x56e041815a8603 0xb6a16cc08305b1 0x20c1b842db8106)))))) (q (q (q (q (q (w 0xb5e04182d6860b 0x109a16ec08305b9 0x20c24743138106 0xd5e0418ade865f) (w 0x12a21acc083094d 0x20c255435b8106 0xd8e04184ac86bb 0x137a1b8c083095d)) (q (w 0x20c37a43738106 0xdde041850486eb 0x161a1cec0830a5d 0x20c2e443a98106) (w 0xefe04185d08767 0x1b9a1e2c0830c05 0x20c55343db8106 0xfd604186ee87bf))) (q (q (w 0x1bca206c0830de1 0x20c14a44278106 0x10a6041884e852b 0x6e20bdc08302f5) (w 0x20c4b141b98106 0x11460418844888b 0x2baa229c083100d 0x20c2ee445d8106)) (q (w 0x496041812488cf 0x9ca238c0830c65 0x20c34542738106 0x122e0418abe88ff) (w 0x22c20f2c08303c9 0x20c46c448f8106 0x129604189968923 0xd02253c0830cc5)))) (q (q (q (w 0x20c20343418106 0x12a60418964880f 0x682255c0831141 0x20c1ff41a18106) (w 0x12e041804a87ff 0xe6a256c0831335 0x20c049439b8106 0xbd604182f48127)) (q (w 0x191a257c0830aad 0x20c16944b38106 0xc66041831885a7 0xdba25ac0830a69) (w 0x20c2ff436f8106 0xd5604183548993 0xb12159c0830565 0x20c12042c58106))) (q (q (w 0xe8e04183a28483 0x17ca269c0830ef5 0x20c49744df8106 0x13e604188fe89cf) (w 0x112a00ac0830029 0x20c117444b8106 0x13f6041883a845f 0xf0a041c0830a0d)) (q (w 0x21ac3a543c38286 0xba416383128a0b 0x17602e86b2858f 0x8c2127c22b049d) (w 0x141e1450791ce 0x1de03b874a8787 0x10d4159c2b302b9 0x10cc2178a05070a))))) (q (q (q (q (w 0x19f43b8844707d2 0x117c09d89e706b6 0xf4459c83d1111e 0xeee1dd808088bf) (w 0x22fc22f8af11159 0x111c120445f87d2 0xfa400287e48a17 0x14be00686ac8a1b)) (q (w 0x16fc38487f30e79 0x344288b2510c6 0x52c34d867b09f6 0x223c22f83e90c6e) (w 0x138c3e9883089f7 0x138c29784e889c7 0xfa400480050dbe 0x138e45f84fb08be))) (q (q (w 0x12c25685b302b9 0x279c1b182450d02 0x1043a5888f086a 0xe1422387710276) (w 0xfa427184e90866 0x138e45f88d3117e 0xfa427187891061 0x137c2a3872a89c7)) (q (w 0x99c29081b303d2 0x231c4f3885904ca 0x21f41c280410276 0x223c27d84e30866) (w 0x28f222fc3e908be 0xfa436f80050082 0x9ec58f44df88be 0x21f2271c3b3060a)))) (q (q (q (w 0x109a26fc3e909be 0x17dc05b80bb144a 0x61c017824b0622 0x10bc1c287890fc2) (w 0x3dc09d81190ee2 0x22d422f8009028a 0x137c2198041118e 0x129a017c3e9000a)) (q (w 0x22b403c8739144a 0x219c5a6807b0ee2 0x10bc1c28789005e 0x117c004814501ee) (w 0x1426f8433118e 0x1f1c33b402f87d2 0xbc43e407b8196 0x18b41ac402f87d2))) (q (q (w 0x20dc27b87d0816f 0x7a42b38a890a42 0x2ee45f804107d2 0x2ec28f809f1671) (w 0x3de22f88bf0296 0x123c336856d07ad 0x1c6c3a885e1121a 0x32c06188110eba)) (q (w 0x1d420c3c35d0d62 0x46438d872516e6 0x52c1ac85ed0276 0x1d2c05d845f117e) (w 0xe4c1bb41e9805e 0x19240de85e10a7e 0x1b921bbc6610eca 0xddc3b3872f067e))))))))) (q (q (q (q (q (q (q (q (w 0x3c0c381e90182 0x3dc1ad83730d52 0x46401984d50836 0x2ec017874b0276) (w 0x61e22f88bf0296 0x19d41c8800f08ad 0x9bc3b885db110a 0xad4146823b0d02)) (q (w 0x1c8c1b183c5013e 0x83c0de866109b6 0x1ccc3a0873f0e6a 0xb720f4c51f09aa) (w 0x19c0de83770522 0x18fc1af87650ece 0x5c41ad86a906b2 0x1d6407b850d092a))) (q (q (w 0x106c05d81e9030e 0xbc3a5845f0066 0x22fc0a2814b0232 0x51409d89e6805f) (w 0x51439e40bb917e 0x1ec3ac40f7917e 0x1e2408c88ad088e 0x3dc05d8433070a)) (q (w 0xfa401786df0ee2 0xdca017c8bf08be 0x2914005407b8196 0xf4427640bb805e) (w 0x516052816281ef 0x1e7a0a5c24509f1 0x8520c3c3db064a 0xf3c54785550472)))) (q (q (q (w 0x856448874a83d3 0xbaa11cc3390951 0x8ee153881d0a22 0x128a137c7c90e95) (w 0xa46182832105e2 0xb76131888105d9 0x1fa2190c0ef144d 0xc963d681a30b3e)) (q (w 0x85a109c3d30425 0x16f4055435f806e 0x1474445437791da 0x13c1a9816a8723) (w 0xf4e24688a48727 0xf5e45b88050589 0x33a213c21f0e95 0x9c16540cf8bae))) (q (q (w 0x2cc1c1445781be 0xb34160859888bf 0xb363f3874a8583 0x6c2246cb090351) (w 0x3ea251c0ad0726 0x1fa02cc62900b2 0x1e12043c0870826 0x9c4f381831486)) (q (w 0x129e2b48b130fae 0xe0c0d8839f078d 0x2cc0408051009e 0x129c22b8111022a) (w 0x279c3eb80df004e 0xe7e2b481831626 0x2c4a1e3c5690fad 0xf1e2b483c7004e))))) (q (q (q (q (w 0x98c13281f91681 0x164c1778310894f 0x2b5412485cd0b36 0x104404384a703f2) (w 0x12fc1c1808d0042 0x2cc3f08795125a 0x60c22b81150222 0x279c1e3839f000e)) (q (w 0x15a458980df0fae 0x2360d0874a8043 0x7e40f988210a6e 0xe4c0b582c90362) (w 0x10d40c1810b1182 0x1e14209878313ce 0x2c4c010839f0fae 0x60c043410b8ad2))) (q (q (w 0x7c401141118fae 0x2c41a981b10222 0x2c4c4f38183021e 0x27fc1d487768223) (w 0x17342cf859b0b1e 0x42c08780b10222 0x279c1e381830962 0x10443c184c301be)) (q (w 0x841cf84cd0f0a 0x1e92085c5691626 0x130c21a85cd0b3e 0x21c13387830822) (w 0x1ddc0c18785078e 0x37c08584c1074e 0x15a43eb8b130042 0x9fc0464111873e)))) (q (q (q (w 0x60c08780b10362 0x2363eb89e71626 0xd4c04682c91101 0x130404383a70222) (w 0xf1c21a81830216 0x1e143eb80df13ce 0xe7c2b48b130042 0x119409b864a8043)) (q (w 0x4ec211408d93ce 0x279c010808d0016 0xa3c4ae84e681bf 0x2e4070875900d6) (w 0x9f40fc874b022a 0xe0c0d8802d00fe 0x1dac59185230f0a 0xf8c07b80b10166))) (q (q (w 0x78c017813b07da 0x23400584ff0092 0x279c58980210306 0x23606f87630fae) (w 0x60c21580210015 0x76046801d011a 0x2752046c7e1085d 0x1fd206fc183101a)) (q (w 0xe0a085c0df0306 0x8443a411191e2 0x60c5c680db02f2 0xe8a06fc0df0216) (w 0x11ba085c6e506ce 0xe042078413101e 0x11bc1c0844282f3 0x2e3c0528b6a83c7)))))) (q (q (q (q (q (w 0x78e0f1818483e3 0x211c124c35316d1 0x1cc41e7866f10a6 0x2c02481e30ef2) (w 0x111c25889c503e2 0x1f5c4f384350306 0xe143b5801d0ee6 0x3841da80210756)) (q (w 0x12d20f1c0df1626 0x1dac00e8773086a 0xa6c15842c9870a 0x1f7429882ef0f62) (w 0x10441648779030a 0x12f43ff87850826 0x2c4c0c180e103c6 0xeac06f801d13ce))) (q (q (w 0x62a0f1c3b50042 0x294237429b8166 0x5e425e42b182f2 0xe8c53680b90232) (w 0x147422188fd040e 0x1de43b181830fba 0x10d41c28759096a 0x841d587730ed6)) (q (w 0x37c58989e7076a 0x10442214179803a 0xb2417d81788593 0x5e61da81e30eb2) (w 0x19c436684d90811 0x81c1b1835b14da 0xa3c0bc878511fa 0xb243ee85130a3a)))) (q (q (q (w 0x78c3ac84b50ef2 0x841c283b50756 0x1dcc3b18b13086a 0x5e606f876b003a) (w 0x92427c802b0bf5 0xba42cf85cd0672 0x279c589818305f6 0x9242e641e38fae)) (q (w 0x27fc2ca858f0f66 0x1e641b584ac8593 0xb24261877707b6 0x130415881e30eb2) (w 0x130c4f384350306 0x104420984cd0f06 0x2c720f1cb130f0a 0xbec19c84f904ce))) (q (q (w 0x35408187590076 0x60c0f1810701c2 0x1e0c0bc89e7003a 0x37c58987850826) (w 0x41e22d84b88207 0x2e4241867f0215 0x41c0c184bf0972 0x10446141078166)) (q (w 0x1d2c131826504fa 0xbec16d81b31596 0x1f5c4f380490eb2 0x16d41ac863f0172) (w 0x12fc010800b1626 0x37c08184b900ba 0x176a02ec01d02f2 0x41c02e41e384f2))))) (q (q (q (q (w 0x279c010800b0092 0x16d43ac87630fae 0x37c58981790206 0x17406a84be80bb) (w 0x37c58981790206 0x132c1d7879e80bb 0x278c12e86870366 0x190c1fa82b7040e)) (q (w 0x99c1b4836b0b82 0x1e643a585810a92 0x1b0436d86a90342 0x1cf4094835706b6) (w 0x1e1423980fb0eee 0x1dcc07c843f0fc2 0x125458987d70ec6 0x17421a80df003a))) (q (q (w 0xd8c346854a80bb 0xbc454a86088207 0x190c14482070296 0x11e421e41078b82) (w 0x15f41ed84030762 0x41c1b483670b02 0x1b04038841b0f32 0x1f5c094810306ae)) (q (w 0x1d8c02e873d0eee 0x2c4c06f801d0ee6 0x37c589410381be 0x168c2d087be820f) (w 0x1d6414785410b12 0x24e41c283890b6a 0x1aa428a856d0ade 0x7c425d414b86b6)))) (q (q (q (w 0xdf400588570756 0x60c2b1895107ca 0x5e63eb89e70042 0x14541e7814b0aa9) (w 0x132c30b86848297 0x10e41ed85b708f6 0x225c2bd836b086e 0x52c3bc81790ad6)) (q (w 0x148407c84950a7a 0xd5c36d86c10ee6 0x1ddc3a188890d62 0x40c08387630ed6) (w 0x21207cc01d01be 0x1d2c04c835104fa 0x2ddc2aa820f0ad6 0x60c3bc8515079e))) (q (q (w 0x1443b587730ec6 0x12820a5c9e70fae 0x2c42b80ad028a 0x1440a585731106) (w 0x3e4267878512da 0x1f5c3bb87430d62 0x840c1852113ce 0x40c02e80df003a)) (q (w 0x3542f240f9820e 0xf942b98418828b 0x1de43dd873c8297 0xd8c34687850296) (w 0xeaa0a5c7d70092 0x111c0a584bf0776 0x6c02e81830942 0x1dac00e87730ec6))))))) (q (q (q (q (q (q (w 0x41c0a2800b0092 0x3e44f380210206 0x2020a5c0df0fae 0xac12441018202) (w 0x2540b581798102 0x1f5c00580490296 0x279c02e80210306 0x51400e801b01be)) (q (w 0x256081810701f2 0x115207cc4cf1155 0x57c1e0855508ee 0xd8c3a1868d0d62) (w 0xfdc1e784190ad6 0x2429289750ef2 0x1dac3b981190116 0x20bc37287588117))) (q (q (w 0x1d8c0458acb0e96 0x46405189fd0672 0x25b4028816302d6 0x60c24a80f90706) (w 0x35402e80df003a 0x1f5c056809510ca 0x22e06f89e701be 0x3ec00d872d12d9)) (q (w 0x37c4f38095003a 0x60c0bc803a812b 0x2c024801d00ba 0x1f5c4f380210116) (w 0x40201dc09501be 0x2c024805d0306 0xec3eb80210116 0x45207cc0df13ce)))) (q (q (q (w 0x924015808903f2 0x12402e818301f2 0x1f5c010808b0016 0x262044c0df13ce) (w 0xb40d88383049a 0x22404080850056 0x25401d80b10166 0x279c3eb800b0092)) (q (w 0x37c00e80210306 0x42200ec08b00ba 0xee3eb89e70306 0xec4f384cf12d9) (w 0x22c005804900ba 0x743eb89e70042 0x2c024817901be 0x60c04589e70fae))) (q (q (w 0x2c4c02e80df0042 0x1dfc59a401d81be 0xb844d9800b005a 0x4f41e880f711e6) (w 0x279c58980210306 0x59a016c01d0fae 0x4e40bb80490036 0x2a201dc01d0306)) (q (w 0x2c2d48135015a 0x279c589801d0042 0xb41a7803a80bb 0x744f3805d0fae) (w 0xee4f38b130e1e 0x1740248b850039 0x582042c7d713ce 0x2252044c0b1068e))))) (q (q (q (q (w 0x1f8400d808b869e 0x2040fc88770166 0x8840d8802b10da 0x1f5c0248089005a) (w 0x2c4c4f3805d0272 0x21da04ac183003a 0xfbc0fc87e10166 0x1fe015808100fe)) (q (w 0x2cc01f83970705 0x59c0b0804d0036 0x21403f81b10696 0x12401d8089012a) (w 0x60c016805d0272 0x1f5c4f38b13003a 0x2c09c8b208037 0x60c027834b124a))) (q (q (w 0x279c589801d0042 0xcd400e402d8fae 0x279c1a7801c8077 0x13607089c4807f) (w 0x279c09c803f0075 0x2b04396403b803a 0x1d641e281bd0eee 0x740c183bd009a)) (q (w 0x6c3eb89e71626 0xe0c207808a8037 0x7e443b80b30036 0x21b43a5808104ce) (w 0xec1038225008a 0x4e404481b10056 0x279c589801d0306 0x232200dc02d0fae)))) (q (q (q (w 0x6c401588db03f2 0x354056808902c6 0x60c00d800b026a 0x279c589801d0042) (w 0x94a00dc02d0fae 0xac1c181b1053e 0x4d406a80ad1156 0x144005878511ba)) (q (w 0x1f5c016801b0092 0x840c18b1313ce 0x60c2f7401b803a 0x21a00dc01d0036) (w 0xd40df401d83fa 0x1f3c2604021878a 0x64089402d897e 0xbd42f3835a8077))) (q (q (w 0x21a41d28a22807f 0x195c1ca404d800a 0x2b1c3a5404f9066 0x17610d874a80a3) (w 0x1d2a03fc2f10951 0xcf422840818ab2 0x21e14c874a810b 0x1d2a044c4ff0e55)) (q (w 0x8c43a5408b8852 0x2660ab874a812b 0x129a054c4a50e95 0x2ce0eb88a507a6) (w 0x2d9206ac7ab0ee5 0x35433b40df926a 0x1dc41b185eb0eb2 0x3de33b8a7681c3)))))) (q (q (q (q (q (w 0x267a07cc2670601 0x11a415480d3026e 0x5658080148203 0x642081c0b90165) (w 0x40c1b941078612 0x32c0c287708207 0xf644c441098172 0x18a43b884450186)) (q (w 0x1a3405c806100ce 0x51609483630006 0x11d20a5c2a30005 0x177c1398471067a) (w 0x40c3a541578ba6 0x4a43b5816180d6 0x4920b1c7630ee6 0x31c2e2806304f2))) (q (q (w 0xa3c1eb8155067a 0x4a43b587590c12 0x31e3b981630ec6 0x18a20aac56110b1) (w 0x83c228416795ea 0x514181833d02d7 0x1d2c37084eb04e2 0xd6408186550c5a)) (q (w 0x4a4168841b0a4a 0x5163b98763018e 0x31c070814b0ec5 0x902063c773028a) (w 0x210422580b9070e 0x6c3b880df0a26 0x42a070c16d082a 0xf2c07087590196)))) (q (q (q (w 0x222409183c1024e 0x1d0c22286810d1a 0x1dcc06a844f06c6 0x1dc40b6876b0ec6) (w 0x174a070c0c70036 0x90434880130072 0x163405c84f50526 0x37c28988410896)) (q (w 0xd8c34683c107f6 0x42e0948445089e 0xebc00984c5009d 0xfec03582410106) (w 0x113c1b1868d0782 0x42c3a58171088a 0x14940b687431112 0x1d8c00d87710312))) (q (q (w 0xf2434087c0809f 0x105c55983c10c7a 0x13c3ac86090196 0x1d8c3b980d5089e) (w 0x384063801b0ee2 0x31e059874a809f 0x1ac070c1a50e95 0xcf419d81e28217)) (q (w 0x1d64254845d15fe 0x1d8c00180630c12 0x49e3b9876b02c6 0x221a0a2c1ff01f5) (w 0x2e431487710186 0xc1818307067a 0x12c328806700c2 0x1d8c09481030e96))))) (q (q (q (q (w 0x9c40b54067824e 0x1dca0a5c74b0096 0x24078406780ce 0x1343148059032a) (w 0x18d43cd80fc8013 0x24740d986070512 0x1d64084836113da 0x18243b881290a3a)) (q (w 0x13c28e8763028a 0x1c52026c067024e 0x8bc384405980b2 0x5b41d080590012) (w 0x1d6406580028013 0x19c09380090ee2 0x1dba004c763009a 0xbec18c80b90c52))) (q (q (w 0x19c00487610eae 0x1f0c3b54009824e 0x2c40c5404d834a 0x224442c827d0082) (w 0x13cc3a581d704c6 0x2c4c3eb83ff00d6 0x166094816d0ed6 0x12407982c30141)) (q (w 0x2164059827d0082 0x1060eb82631122 0x279c3b1804d00b1 0x1dcc004804f02da) (w 0x6cc003897a809b 0x18fc1448ac5119e 0x147430483590626 0x1dc43ac80cb009e)))) (q (q (q (w 0x101202cc0090036 0x1a8434b84f50a32 0x18c2ef85e108ee 0xffc09180690f76) (w 0x1dac3b180d50ef2 0x1a043b889e702b2 0x1d0c35883630d1a 0x13c292801b02da)) (q (w 0x1dcc004804d00b2 0xee422f8200809b 0x16624f851d0c6a 0x6c41038575071d) (w 0x23340d981d10f2e 0x10fc023805280cf 0x14c033805880a7 0x1f5c3a583590c5a))) (q (q (w 0x60c28e81a51626 0x24027816d13ce 0x131421e4053809a 0xfd4256856d098e) (w 0xcec0e385450ffa 0x1c8c2578367067a 0x1d2c138820f1252 0x1de41ab86c10082)) (q (w 0x14943b187d701aa 0x279c00d87710306 0x240c7804f02da 0x14c02682d10836) (w 0x2b140d9805880a7 0x18241ac863f0f46 0x279c0c18b130fae 0x1d64026804f02da)))))))) (q (q (q (q (q (q (w 0x2400d877100a6 0x1bc0198890809f 0xcf444240a184a2 0x1d2c1b78061036a) (w 0x2b140d980110142 0xc4c32a863f051a 0x63c3b1860906b2 0x6c3b887590196)) (q (w 0x13420d8053009e 0x55406f40098012 0x13fc277806b0e96 0x13e06f874a809b) (w 0xcfc08c804d0e55 0x140c327845302c2 0xcec13c8014809b 0xb142458015867a))) (q (q (w 0x1d64304828f1416 0xd64327863f009a 0x14943b1876b0a06 0x1a4092404d8012) (w 0x122c13a827900c6 0x28630484a880a7 0x42c029c0530eb1 0x1363b5804d0ec6)) (q (w 0x24543d880a31179 0x2a051c1d7105e 0xbc05187e703de 0x1cac09b800a8147) (w 0x194419f887d1266 0xf9c051874b0ec6 0x28e004804d005e 0x7ac3b8897f0111)))) (q (q (q (w 0x182414786d50176 0xf9c05187630eb2 0x2a051c009009a 0x14742428943033e) (w 0x24026802f0146 0x28e178845c809b 0x279a059c2fb0631 0x1b1c59940f189fe)) (q (w 0x37400586230282 0x3c44c1841503ae 0x1f5c4f38b130012 0x376026816d0036) (w 0x1d6430480cb0745 0x1d8c3b880dd01e7 0x10b206ec04d0036 0x9c03c40fd8732))) (q (q (w 0x1ef405d875f001a 0x3741f380fd1366 0x2c4c00d81830012 0x5b402687d713ce) (w 0x76c488805880f3 0x213459e40bb8a3a 0x16426e8a1303a6 0xe4428e8911093e)) (q (w 0x1e9c00580270176 0x60c00480f11306 0x5b43eb89e71626 0x2242026c079009a) (w 0x105203cc859008a 0x134291816d01be 0xa3c00a82c48177 0x1d643048a0b0b8a))))) (q (q (q (q (w 0xd6c32786390ec6 0x5629280bb06ae 0x6c3b180f30ee1 0x2ec06f87c28177) (w 0x13429180150ed6 0xcf40b58778802b 0x9c432882b90ec6 0xb4406f874b0096)) (q (w 0x148c1ac862d0a4a 0xa3c35d40dd809a 0x3743b187590c12 0x7dc3b8835b0c72) (w 0x37600a804d0a46 0x59419c816f0e45 0x2c3a580ad026e 0x2ec07880290082))) (q (q (w 0x1d8c4f387d70ef2 0x3740c1801b1626 0x54017804d02da 0x26ac24740158012) (w 0x114c395831b09fe 0x40c32781190236 0x1de4404851306ae 0x1d8c564874b01bb)) (q (w 0x105206fc04d0012 0x6c4f387d70082 0x1340b680df0306 0x2ce06580b281bf) (w 0x37c3b180530ed5 0x1b5c2a285a480a7 0x1a403185e1110a 0xa341ab86db067a)))) (q (q (q (w 0x712079c3130516 0x19e430e800106de 0x9d413c89e30bb6 0x1a041ab864f09f2) (w 0xa2c56280f306c6 0x18241ad83130c72 0x1d8c3b587590196 0x37c029801b0ee2)) (q (w 0x5400484d50a4a 0xcec06e814a8003 0x193c3168453067a 0x1de43b1835706b2) (w 0x24168804d0a4a 0xa4080800a80a7 0x5b40298b1313ce 0x24000802f002a))) (q (q (w 0x242c05c82c680a7 0x1d641e884c305f6 0x2cc3b840dd81f6 0x43b1875901ba) (w 0x2ce004801500a6 0x2c43485770fc1 0x3c418987a70512 0x1f5c3ac80cb0c12)) (q (w 0x2cc00d877113ce 0x54000802f00a6 0x1d2a000c16d0012 0xffc3b9400994ae) (w 0x1dcc55e8988802b 0x61a059c77900a7 0x245449e81b305e2 0x3764be84a11242)))))) (q (q (q (q (q (w 0x113c0d1838d00e9 0x79410b40df8186 0x29b42e285a3046a 0x1dc406e875911a2) (w 0x1d2c03480b901be 0x1dac205800300c6 0x5b43b980d50eee 0x19c41ab86db0c9e)) (q (w 0x18e41b1868d0d02 0x376000835b0d52 0x6cc12a80a305d9 0x1aa401683850f3e) (w 0xfec52040df86b6 0x3c2228a030186 0x9d413c835e81e3 0x17145368a0b0b46))) (q (q (w 0x1dc406f875911a2 0x1ddc00180b901e2 0x37420d877301aa 0xd5c1b186db0d1a) (w 0xe3b1854f0002 0x2a06ec7870af5 0x902078c52d12fa 0x1cac5b8844702e6)) (q (w 0x3ce1c681190236 0xcf435c84370ae1 0xa442e984ad112e 0x2e4064806304aa) (w 0x1e7c0d980f306e6 0x3c43b8838d0a1e 0x14f42a7852115ce 0x140c360864f0eee)))) (q (q (q (w 0x1aa41b186810ec6 0x1dac1ac85ed06b6 0x15ac2d8857a81e3 0x168419c85cd13c6) (w 0xb1427f859f0b46 0x1d6427e88d10b8a 0x1dac564874b01e2 0x193c00187770a7a)) (q (w 0x1d8c28186db0d82 0x15ac06e40f18002 0x1b0407883e70ac6 0x1d8c3bb85030a7a) (w 0xe00180010a42 0xcc1e4809300dd 0x106c12887e30866 0x174c226883281bb))) (q (q (w 0x1eec1c484050126 0x1dac00a8abd0426 0x1de43b983630d1a 0xcec14981be802b) (w 0x194445980610ade 0x6cc00a8605113e 0x24e42fa8385002e 0x3543bc87630eee)) (q (w 0xd5c36085b90ee6 0xd642f6835b0d52 0xc0b687430d62 0x1841fe40158002) (w 0x5e0db848f0676 0x107c21082050e95 0xd5c360876b1592 0x83c00b865080c3))))) (q (q (q (q (w 0x8541ab86c1113e 0x6cc030841b005e 0x1ddc49c85f50f32 0x13542dc87790ec6) (w 0x1d0c35486b1002a 0x40b6800306b6 0x160411f84888007 0xc0c1838365112e)) (q (w 0x15b42bd40158a7a 0x9543cf401787f2 0x194400a804a81e3 0x8207ec74b01f7) (w 0x1caa010c33b067a 0x32c18c410196e2 0x82081c6090eb2 0x1d2c3288271041e))) (q (q (w 0xbc3bc800b0076 0x1ddc079876b07ce 0x46c04484ef0242 0x1dc423480010232) (w 0x46c080800307a2 0xf443b881030232 0x4643b1811b0202 0x129a010c00301aa)) (q (w 0xee27282ed053a 0x3ce2f186d70b49 0xee07781d50075 0x18c13c82750249) (w 0x2bfc16940ef8916 0xdcc1ac822f00ae 0x15e02b81568213 0x12b2085c5eb06c5)))) (q (w 0x8a41e08245083a 0x1dcc3b58799088e 0x179401d84a10016 0x1b8400a876c8237) (w 0x1b04327806b09d6 0x12186ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15503671327),(1,102262299164703),(4,127008760971310),(6,14161666199),(10,1657382943901327417),(11,13578434000146190319693),(12,963884132261617799),(13,1761313),(14,8597106069191733158024),(16,102256729120795),(18,235859405758615),(20,113811735502881),(22,118211393142934),(23,14698537099),(24,126456051392551),(29,968374536943755378),(31,282282369328673176275783090214),(32,38884604643221791435355675125716590737),(35,936862535705043083),(37,3758481440),(38,129208119935007),(39,8523413677836461826094),(40,129205167005742),(41,104580127104886313314869274),(42,1098965730588778610),(43,96716242429103263417769990),(44,581901641457230741620535795826),(45,8523224525001234464906),(46,102815948431406),(48,896330854247126447242344980511),(51,91282570391051276624216111),(54,828762948495466634),(55,2877899250978227568646),(57,3948013102775342137361),(58,57495885427258946542957251502866055174),(59,6863013036624194723886),(60,70730683757550851753107622),(61,391843406298734618),(63,12415631392),(64,102815948292142),(65,517963990832963606),(66,50180425797706665224329715836525076522),(67,127008760717358),(68,14832853020),(69,1441245343005392928),(70,116562125734033),(71,7932924208295196278922),(73,409868250168680467),(74,129205166882862),(75,7896026205551422775430),(76,1058472918575366190),(77,544750443698991235197847158899),(79,8338914727845095194738),(80,12214304800),(81,12415533088),(84,11806974655894640771104),(85,87971601662086),(87,527418073891008798754985894024),(89,104580717454789895864901658),(91,303),(93,837769593966829599),(95,1540278906014588953),(99,127005875159086),(103,25993897478173524536410118),(106,119859249930267),(110,38884340954569409895577405925066145798),(111,7933032297433354002464),(112,1058472918306930734),(114,8671010164365583343730),(117,124258907758706),(119,2914851306262841516038),(120,196819494158385),(121,113643233369829099262279720),(122,11437801028664550637599),(123,470998320466051795553780915749505871372314),(124,175933739204640),(125,1657382943901212704),(126,1657420327498342432),(127,8671010155020405497970),(128,120410617364508),(129,819702964896923679),(130,1058472920119418994),(131,175925820104729),(132,2176963516271499100177),(133,287),(136,968390482211733654),(137,1053944579668435079),(141,470989846556449031021453316425322372939802),(142,71032915284523648158122098),(143,50031738830877),(144,8486430073706902716447),(145,104584701379487241093767187),(149,124252666609715),(151,87421711728779),(153,684603774115110944),(162,127008761372879),(166,581898015011997952938223919218),(167,968389382498607239),(168,842269348122902642),(169,3383607),(173,1288047087694594070),(174,1540279456911474758),(175,1558296054712582170),(179,1058472920455176375),(186,842273747176341672),(189,50583642456090),(194,1058472920454709362),(198,102816619053134),(201,10470162465),(208,15435694127),(209,12618036865563303231567),(212,222104838832168),(215,8744810645413869043827),(220,1396172513025007638),(228,8670811988390866919538),(229,118210050777247),(238,71031107332450595076456582),(239,1657368647431479341),(240,124258908258418),(243,8338910223695779127410),(244,60149737269758787654810196241998233606),(246,8080516178031825469574),(247,1058466322848080019),(251,1040455773166624883),(253,7674629255567074533516),(257,1908873),(261,71032730817071915745009831),(262,66196584740194986375766131),(264,1035930730847658123),(266,1053944578527281198),(270,1062968823366779037),(271,129204361732241),(278,8707921672960638042284),(284,12684034080),(285,846779546632380530),(286,111225086578211405045563464),(288,47834259308566),(289,842273745968218226),(290,1392689),(291,130307833036971),(293,12148154512),(295,1058472918575571058),(300,1360113478899417126),(301,6936818041062712983666),(303,8523238035801391882410),(304,7674768884199026991240),(308,8486326530504804843567),(310,8523364134390055624818),(311,100617126207534),(315,6936809416135599331503817682403334),(320,124259511984242),(321,127008760848519),(322,3023159),(330,1441251946517626912),(331,12214198304),(333,66498779098929819039178891),(334,100617462112370),(336,102816485367922),(338,1040455771018674311),(339,102816619585650),(341,102816350888050),(343,1040434328931033134),(345,103368470631202275715498016),(349,1540278906820018198),(350,13873626945170107465812),(352,115461137539186),(354,175925887426592),(357,7969808679346279465096),(358,127007485648942),(359,8486488680432690946162),(363,1396146674501828646),(364,1396146674501828630),(365,1396146674501730326),(366,6752319075129434095766),(367,6936868843000473018281953585455155),(369,8523220017003560591474),(370,8338761585115591278706),(372,7785349176),(377,119854485659731),(382,102816619405459),(383,175925618933792),(384,175925887369248),(386,175925887434784),(391,64986662715332832934453383),(393,30790016974870),(398,202325575196689),(399,1414163272303001642),(400,118211393020039),(401,100617059295379),(402,931034281038624805823571484751),(404,1058472368484507787),(407,47832447205401),(416,8782565635006407011434389515264029),(418,2250764014361208225820),(420,842273747377414258),(422,127008761127078),(426,100065759068192),(427,413),(428,432),(429,420),(430,416),(433,428),(438,70730241089747271422132338),(439,175925887434799),(440,424),(441,17594266632214),(442,4243215057748501389391),(443,87971601817753),(445,220457719136328),(456,71032915243979706371031154),(461,15975272211790069760031),(462,63779392733266),(473,4026925088),(475,1058466323519627465),(476,127008761258150),(479,517972787932512298),(480,1558295504352788506),(481,842269348257259659),(488,120410953375858),(493,6912933944),(494,453139555803097756709925568650),(495,6125540256393235927987932551790632),(504,986391135013560455),(505,8634062630277010899082),(506,6980042808),(510,269898132273184108093777444874),(515,1053968764360261670),(516,1504246261309063238),(517,10603847727),(518,6912868400),(530,842273747042017394),(531,129204227285038),(541,164378196393990),(542,3099417838839076028432),(552,6125540257300004097690147737665578),(553,1441278886632980512),(558,3758489632),(560,117112149532786),(561,134155586650226),(563,4206118888374182133792),(566,963886882650996851),(575,463919145969901590),(576,842273747377578119),(582,1918673077040220200978),(583,58830449360938),(584,486447589735653418),(585,73752592536779443454320793),(589,986391134678106271),(590,824256600088977543),(591,1058472920589369458),(592,8486470663288824971398),(593,544748025146276650297196699793),(595,101716906598566),(596,4026990624),(597,11806970149549589790752),(598,6979977264),(601,2213875027614258954266),(612,48383813820449),(616,127006882013353),(617,6456878372194774949914),(621,32438948806682),(624,1504253408134668358),(625,1441251945980854304),(626,968374537145409671),(636,4026990640),(642,11140472878),(643,8670866033785418539146),(644,12765628834750780792858),(645,116004315774998),(654,129208120270962),(656,15436898419),(657,15705333875),(659,98531328466168114862940166),(665,8523413684433464967302),(676,13873608931871109546017),(687,130305953980587),(690,1062978719843836079),(703,202317387923503),(705,124257364500594),(709,968390482010407057),(712,134704066871402),(713,134704335839346),(722,13873626945170107203636),(723,16443416690),(724,842271545871089778),(725,1017928977057505394),(728,224306009874511),(730,972895730301067417),(732,128658296430691),(734,87971601784967),(738,3691380768),(746,25995004526041467670028294),(747,216055242899462),(748,842266599142613106),(751,222652312666118),(752,224851335921670),(753,224853617901608),(754,8486470661086043594866),(756,31435871654542306642878486),(757,3514655),(762,1612351895698726950),(763,819742003263963166),(768,66499000698567076326113426),(770,8634058125027579314222),(772,1491001),(777,218256548134952),(780,3187043),(784,1017933926738837618),(786,3383599),(787,8670811988389457387634),(789,3481903),(790,3547439),(791,118209782210714),(794,1058473471284396146),(796,3449143),(799,3547447),(800,3383611),(801,32989308600346),(805,986403777719517217),(806,16443400371),(808,4026916896),(809,102816753819818),(810,3547457),(813,3252597),(814,218258695880776),(815,3285347),(818,824258249557745814),(819,121509928059024),(821,842273746773524594),(824,3514703),(825,27506272503542194532073478),(827,10551929453568162258970),(829,842273746907775115),(830,3449175),(832,3514711),(838,3514715),(846,222657078026316),(847,1441184320109936669),(850,120409074057373),(851,963870386017198219),(852,3449191),(856,3416427),(858,3481963),(859,837765749569536138),(863,8633923006042299809964),(865,129207784399021),(866,3481969),(868,824246153520504977),(870,3449203),(871,11437499272096421175334),(872,8486470661088258408595),(876,8633918497494601515146),(878,846779546565165170),(880,175925618925600),(881,986391134678147211),(884,10738720795),(885,8486326528306452881555),(886,129207784300717),(891,6899902034917157068915),(893,124259244089458),(895,6936818041063652671602),(898,1058473471284658290),(906,12215058489),(907,837755302798901281),(912,124259109585010),(913,481918149437284378),(920,12322906976431257542726),(923,11142297321521979711530),(925,7018293144695921463842028973703194),(931,8523220017003292156018),(938,8523233532200489115763),(948,968376736504078475),(966,9003029041347177382002),(971,166029410254886),(972,1884265),(975,196819494158374),(979,990912325082046578),(982,206715971493976),(983,11812552750),(984,6863013045421294633075),(988,3088695),(989,104576031409769848825667615),(991,3099395317540793450536),(994,3481959),(998,6936818041062914310258),(1002,1053962173196869770),(1003,10604380193),(1004,842272098110136459),(1005,13429720619805338624043),(1008,116562259992721),(1009,1053962173465280650),(1010,1035945575932575878),(1013,129205167055014),(1014,986407080079450226),(1016,1099002568590942322),(1020,10738720915),(1021,986391685037899935),(1025,8633859946850014077069),(1028,127008761110703),(1029,102816283861146),(1034,896319142465953906),(1035,87421711769734),(1037,120410416455834),(1040,96768768680071),(1041,100066161795102),(1042,1099002566443196530),(1043,972895730905047175),(1044,8670902060383414247575),(1045,842274297670320242),(1048,14832853192),(1050,127005338452103),(1052,103366643826827),(1054,842267148361449518),(1055,102815008776326),(1056,111834013960417611940257874),(1060,968374535870193809),(1061,71032730812578761746538634),(1062,124256962101362),(1066,8670816494190054449266),(1067,118207768879242),(1068,127005875364010),(1069,109412145684615),(1071,1058448728514551943),(1072,13825605679),(1075,14295900304),(1079,12416630957),(1081,127005405601927),(1084,102816753819802),(1085,102816082665617),(1087,96768768532615),(1089,129758144512139),(1090,17833685210871661313736710),(1091,1918659564040838266886),(1094,120407194820742),(1097,1053944579131490459),(1098,8117414156033902870561),(1101,129207784136843),(1102,129207314800838),(1103,202317388111919),(1105,986407080079573106),(1108,119857236893723),(1110,120410617757896),(1111,120409073991837),(1114,11745444009),(1116,986406526230118514),(1117,124257364779122),(1125,120407194779795),(1126,1058472918307479666),(1127,8338910223695174844530),(1128,206723622551668),(1129,114363102093451),(1131,129204361674891),(1137,1058448728715944075),(1138,9039972078437486870642),(1141,1099007517198532722),(1142,87971601817739),(1144,118211594494102),(1147,1017933924591100018),(1148,968374537144442910),(1149,87421711704209),(1154,8634067138824709456076),(1155,100615985488010),(1156,986391685037965471),(1158,13355929156955920621615),(1159,206715166064665),(1161,87421443252359),(1162,7785363769252576936051),(1163,102815075917981),(1164,118208171548817),(1165,6936818045460960821362),(1167,8043748803868984664179),(1168,569518312461471699435135221875),(1169,87421510402081),(1171,10671570977),(1172,481917599077490714),(1173,8671005645374336917638),(1179,824246703410528394),(1180,196819494387782),(1181,257522661221303457866307723295),(1183,846779546564911218),(1184,1058448729051603058),(1185,1040455772629491847),(1187,13208386729563971575887),(1188,129206576603275),(1189,824256598410469415),(1190,1044962121572802695),(1193,100616052662425),(1196,1396146124410445865),(1197,4206335084793312657414),(1199,34456489031064304971251730),(1200,1040449725516931207),(1203,100616052662407),(1204,990912328102273183),(1205,1040455773166362759),(1206,14832697501),(1208,8523287577596651708530),(1209,170435509936178),(1213,71032915262005098922950770),(1214,7932937721842857205875),(1218,923349534779777160),(1220,12765664862997775466522),(1221,842273746907816075),(1222,103367400792108542871592982),(1230,1540278906819698713),(1239,12685107368),(1240,205062408601640),(1242,8560329705972183711912),(1247,130307899949224),(1248,842273746773524627),(1249,10671538209),(1255,129207314809039),(1258,10470228001),(1259,1058470171474780360),(1261,13893156939),(1262,1062970472500002995),(1266,100615985504401),(1267,10604478497),(1268,14564376781),(1273,1040455772629557383),(1278,1040449725315375251),(1280,806229552631603247),(1284,15638143153),(1285,3691372576),(1290,8375664079363223412871),(1298,10201276503),(1299,118211392749703),(1300,7305658334849832984711),(1301,927841589400092719),(1304,102816485294234),(1306,14362542169),(1307,1058449279075868826),(1321,1040448076048335047),(1322,129204428857483),(1326,1053962173465305226),(1333,114363102445643),(1334,517946396431958042),(1335,824246703410618515),(1338,70730646931632093517660294),(1340,127008760987814),(1342,824246153319227537),(1344,8671010147324763955334),(1345,129207314800841),(1348,1058472370632253579),(1349,12618554848791562485782),(1351,13355924648408021327914),(1353,103366643605651),(1360,1058470171138973835),(1364,100617059377297),(1365,120410617364555),(1366,1040432681274720431),(1367,114363102224523),(1368,69823804974949733793865862),(1371,102816485359770),(1374,119860592730187),(1376,120410080764061),(1378,11437373169657520111647),(1380,13824811039),(1381,13825720367),(1382,100615582834826),(1383,87421510426759),(1384,100615985512583),(1389,118761685672083),(1401,1657384043480326221),(1404,8634058125025498710151),(1405,70730646931628243549544618),(1411,13355924648405873582125),(1415,111829881547431942942285874),(1416,1359921),(1417,10604445729),(1419,11812519982),(1428,8117382631936224346265),(1432,102814874558598),(1435,842274846687944858),(1436,1035945575932190859),(1437,8634098644228005576842),(1439,34759827421229969580310534),(1441,108203104088588605979025455),(1442,69521167673662056447795350),(1448,1058470170803527819),(1449,968390482211291161),(1453,87421711687819),(1456,716158662213771398),(1457,842273747645841542),(1461,48362825755862776908226697),(1464,120410617389210),(1467,109412029908202684592807978),(1475,986406528176349318),(1476,202317388120111),(1478,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a34090811b0e95 0x42c0ad80b906c6 0x2d4c067410b8a9e 0x1eec0318093088e) (w 0x1de43b58773079e 0xd8c346849505a2 0x147c37d800f0172 0x42c000800306e6)) (q (w 0xc01087630002 0x18c4ad8938819f 0x153c3bb876b071a 0x30c064835b0d52) (w 0x1264192410b86e6 0x1ddc3b587730f76 0x1a34085851f0ef2 0xd8c1b986db0d02))) (q (q (w 0x4067877106ae 0x33e01087630006 0x1dac1b9800f01dd 0x843b180cf0eb2) (w 0x2e406f8776819f 0x3be14e866481bf 0x46e10f8aa90361 0x15c38480ef01fa)) (q (w 0x1b0432787770e3e 0x3c05c854f06ae 0x37c3b880c3017a 0xcc3ea40bd86e6) (w 0x37403787e5075a 0xce20d82510226 0x24a419d833d12bd 0xcc3a586510096)))) (q (q (q (w 0xb443bc877300ae 0x30c00783570c9e 0x1232019c3730ee2 0x12c19d833d060e) (w 0x2f401940578ca2 0xc000837301be 0xce06780210ec6 0xb54037803709b5)) (q (w 0x1e7c3ac80c10212 0x106c128802d070a 0x1aa41b9800f0172 0xa5c3a5402d86b6) (w 0x1dc2016c777005a 0x33c019802d0206 0xb63b180210002 0x2a019c2070489))) (q (q (w 0x4843a540bd829e 0xf44250854f0076 0xba201dc3730172 0x1fc42cf8b4505e2) (w 0x228c261803b0a3e 0x2f41b980b907a2 0x23c416788ad0086 0xdcc05c83d11172)) (q (w 0x16c413c84ac8077 0x1e7c262861f0386 0xe3419285e10bae 0x2b2c3bb879900c6) (w 0x147c168816d0ed6 0x1a041ab86db0216 0xd8c007835b0d52 0xdcc01d87710186))))) (q (q (q (q (w 0x111c3f082b28087 0x10d44568385029a 0x273c541889d0fca 0xd8c340816d07ce) (w 0x44c3a540bd8ee2 0x33e017800a8183 0x33c08980570e95 0x10c05e851f11ee)) (q (w 0xdcc01d87710186 0x8400180010ec6 0x130c1ed403b805a 0x157410e81108087) (w 0x22b419c860107c2 0xb3c162851f1062 0x27c45c88a311e2 0x1d6202bc3d10eb2))) (q (q (w 0x5b402b87710cee 0xd5c3278003005a 0xdcc1b185eb0172 0xe01080010076) (w 0x1d2010ca550e95 0xe34091898d0192 0x1a34340867106ea 0x6c3f2402d86c6)) (q (w 0xf24016876b0052 0x2ec1b1868d1312 0x6c3b880010eee 0xee3b980d50006) (w 0x18c23f84c70ce5 0x1dc41e0817100d2 0x1a7415e40578036 0x5ec0af84490796)))) (q (q (q (w 0xd8c34683570db6 0x1d632f86d30d42 0x15c34e84d70345 0x19c4350807509c2) (w 0xe341b1868d0d02 0x15a03ac01b0ee2 0xe3428483cf09c2 0x146a02bc01b0ee2)) (q (w 0x14f449c805700ea 0x6c3b8876b071a 0xd8c34686710ee6 0x8f202bc35b0d52) (w 0xaf203ac3790802 0x1a4c32d865d098e 0x11dc03a809f89ea 0x1d629e83c102be))) (q (q (w 0x169c1b580430925 0x11043f0858112da 0x14f4223842f086a 0x8f426383da8087) (w 0x1f842c0847306d6 0x10c0bd842f086a 0x1dc42a780750792 0x1b6c36081890036)) (q (w 0x14f41b1868d06ae 0x13d41bd86948087 0x27c2b68af280eb 0x1b041e0815f08ee) (w 0xd8c34683570db6 0x19cc008879e813f 0x1eb2008c4c7092e 0x46223801101d6)))))) (q (q (q (q (q (w 0x2f626384c500e9 0x57423e838b00e9 0x440bd80bd0f5a 0x1de404f83cd07aa) (w 0x6243b880430a3e 0x1b6c3eb8b1313ce 0x1aa41b1868106ae 0x1ddc29e801b06b6)) (q (w 0x15c0b680030002 0x43bb87730076 0x1322008c00301aa 0xee00d8771098e) (w 0x2cfc2c284370a91 0x1dc403482bb00c6 0xd5c36d86c10036 0x5c401d83630d02))) (q (q (w 0xd6c35489390a7a 0x6c3b88777071a 0x1a842a7851a8077 0x10dc4c2869d120a) (w 0xf240058409004e 0x111c32584e90276 0x19c40c1847f0576 0x1f5c58983630d02)) (q (w 0xe341ad86a91272 0x279c3d3801b0ee2 0x1dac01d817102da 0x62404480010eee) (w 0x128a01dc0110006 0x34c594810f061a 0x2c09b80ad16d6 0x279c58981830052)))) (q (q (q (w 0x26c2021c02f0fae 0x14f432185a5067a 0xa2c146806f006e 0x2b1416c80310382) (w 0x1d6430480cb0372 0xec20d80430176 0x6240c787710112 0xd6c31c83570db6)) (q (w 0x5bc0b687770036 0x400180110ec6 0xbdc13c82fe8003 0x4607385e48007) (w 0x6c201dc2810015 0x27a424f404383a6 0x704009879e80af 0x2a009c35b0d52))) (q (q (w 0x5f2037c7f90652 0x2aac24740759136 0xd6c366858d088e 0x2ee1d787be8113) (w 0x1d2a05ec2ad08c5 0x7543a540c3844e 0x33e0ec874a8193 0x1d2a069c2650e95)) (q (w 0x75c3a540d5844a 0x37e0e6874a81bb 0x1d2a073c27f0e95 0x22d43a540eb91ae) (w 0x40e12889b481fb 0x1d2a084ca150e95 0x94436c410b8dee 0x44e12885328223))))) (q (q (q (q (w 0x1d2a090c6b70e95 0x12743a541239096 0x49e3f5874a824b 0x1d2a094c4e50e95) (w 0x21fc3a5406d80da 0x4ee42c874a826f 0x7ea0a0c8210e95 0x20243a5414b84a2)) (q (w 0x556128822c829b 0x1baa0abc87b0e95 0x1f343a5415b84a2 0x57e37f874a82bb) (w 0x1d2a0b0c96b0e95 0x944401416390e6 0x5c64a6874a82d7 0x1b42047c08f0e95))) (q (q (w 0x28dc3a5417384a2 0x5e6376874a82ef 0x1afa0bdc7d90e95 0x15943a5418784a2) (w 0x63e550874a8317 0x1d2a0c8c8350e95 0x2ab43a541958dc6 0x696414874a833f)) (q (w 0x1d2a0dbca810e95 0x141c3a541b99082 0x7060e4874a837f 0x1d2a0e1cafb0e95) (w 0x8443a541c587ba 0x7261e1874a838f 0x1d2a0e6c7470e95 0x217c3a541d58902)))) (q (q (q (w 0x76612f874a83af 0x1d2a0f1c3490e95 0x134c3a5415182a2 0x7ae4a1874a83cb) (w 0x1d2a0f8c25b0e95 0xc8c3a541f98652 0x72e0e5874a83f7 0x1d2a0fec8930e95)) (q (w 0x24ac3a541ff8416 0x816171874a8403 0x1d2a105c2dd0e95 0x94408e4211894e) (w 0x46e08d874a823b 0x1d2a03cc0790e95 0x25f43a5406f80de 0x106020874a8427))) (q (q (w 0x1cf210bc01b0ee1 0x6cc282421b8002 0x18fc367821d88ba 0x6641bb421f86b2) (w 0x89617d821e8443 0xbec1688297043d 0xbec18980b91386 0x87e10d8763051e)) (q (w 0x18b4104826b04b1 0x6f429e8359007e 0x9d419d80f2807f 0x171425486db04f2) (w 0x87c3cc82fb06ae 0xf6c3bb40f38ec6 0x1bc2de8a350413 0xb4407981830036))))))) (q (q (q (q (q (q (w 0x282c037c2fb0436 0x85c01f8776844f 0x87c2a7806f044e 0xcfc395403f8ec6) (w 0x89e0d980d280df 0x10ea095c12b05ad 0x3c11b82190122 0x1b3c16b82db006e)) (q (w 0x9c41b781bd0e6e 0x60c37481e4801f 0x2461128762806f 0x6f601f804d0e79) (w 0x33c0b88a09162d 0x6f401b876283cb 0xd453640378122 0x25640d482570bbe))) (q (q (w 0x31419e833b0d9e 0x85c27c863f019a 0x9c414783590626 0xb4441187350096) (w 0x2465058036806b 0x248c08c825714d9 0xc4c31f80b90d9e 0xd43b1828f06b2)) (q (w 0x24401f804d006e 0xa142be403585f6 0x99c2b5853b05b6 0x8444187050366) (w 0x2c38a84b701d6 0x39405c80db0722 0x147404382d1030a 0xfc02680350e7a)))) (q (q (q (w 0x6040ce86a68043 0x77444d8075050e 0x41442680a70016 0x5e400480df0362) (w 0x1cf4010851d010e 0xd4168803f009a 0x4aa01bca0b0043 0x1d61ac82e90c7e)) (q (w 0xfd40d9853b0c69 0x40a03ac51d00ea 0x1474101863503ea 0x29e0f981b08123) (w 0x31608a82cb10de 0xe4408980250c79 0x2e406880d705b6 0x13439e81b3018a))) (q (q (w 0x147404880370306 0xb4401f80350042 0x34447280bc804b 0x6b40d5811502aa) (w 0x1cf40128a79069a 0x24401b8183009a 0xfc01a80210a3a 0x28d403a402185a2)) (q (w 0x6c02b82fb0042 0x8601a803f006e 0x59424380ad08d9 0x2342012c4ff16e2) (w 0xc4c14484630b3e 0x1b6c28f821f05f6 0x5fc05c802106ae 0xb44000873d0306))))) (q (q (q (q (w 0x23ec005403581e6 0x1cac384816316b6 0x171434f826704f6 0x1d8c1ab864f05f6) (w 0xde505821b006a 0x7f40d9860905b5 0x1cf40bf817d0172 0xd6431f818305a2)) (q (w 0xfe0008021006e 0x18643098519160d 0xff2026c60d0c1e 0x15b401c869d04ee) (w 0x24342ad85430a4e 0x19a436b85190b4a 0x1b6c2f181a90d46 0xd7435883630d02))) (q (q (w 0x83c3cb81bb036a 0xcf419d83590c5a 0xd5c32782fb06de 0x221419781968073) (w 0xe402f8065009a 0x6ec19f833b067a 0xbec3cb836f036a 0xd5c32782170a4a)) (q (w 0xd7435883590c5a 0x1d8c01f8779041e 0xdc10f80350002 0x1bc25440218042) (w 0x2c1788763025a 0x6940c0807700da 0x840c7821b0eb2 0x92c10540358a42)))) (q (q (q (w 0x2c064826f0242 0x6040bf819b025a 0xe60108758806f 0x85421983e90c09) (w 0x17d429481b3070a 0x1ddc2dc87790f32 0xd601a835b0d52 0x32413781c501a5)) (q (w 0xda002c005000e 0xcc1d94037825e 0xce395833f023e 0x1d8c4468773006e) (w 0x1d640d28181000a 0xea002c0210436 0x28d41fa403b805e 0xdc38f80ed0612))) (q (q (w 0xcc3b940378442 0x1d8c3cc80370076 0x147c10d80390182 0x1d62019c035000a) (w 0x840028523009e 0x3843ac40058066 0x190418f8762806b 0xa2419c83010c9e)) (q (w 0x84405a819f02d2 0x69c333824b10ce 0x2abc0be826700fa 0x2c5c06c8207007a) (w 0x4ec10a81fd00f2 0xe406e8205018e 0xcc00280350436 0x232c00540058042)))))) (q (q (q (q (q (w 0x1cf2019c02f120e 0xa40c180010156 0xd600280210eb2 0x5f201bc1a502fd) (w 0x60c01a821b1672 0x6da01ac0050036 0x1f5c589811b0616 0xde0c180370052)) (q (w 0x60c3eb804113cd 0x843ac80370036 0xec0fe817c8077 0x1d6401a80dd006e) (w 0x1601080050306 0x5201ac523009d 0x194402583570d82 0x1b0407d8776802b))) (q (q (w 0x142a7803786ae 0x2a240ad89368077 0xec0c1801b0436 0x1df201dc0050072) (w 0xf61ab86c101f6 0xfe025894b0f2d 0x18bc020ca0104d1 0x1040c0404d81da)) (q (w 0x1ddc51a81328083 0x10406c804d00cb 0x1401d803d0ec6 0xfa020c0390436) (w 0x1d8c10789290512 0x3a401e83590c5a 0x10407481810232 0xe401d80050436)))) (q (q (q (w 0x10640b8716807b 0x2e340058b5b0e55 0x4640208723067e 0x5fc4a9817d01c6) (w 0x439e87790306 0xec01c803d000a 0xf40c1873d12ce 0x1f6a000c0010072)) (q (w 0x16bc5c484ad0806 0x1a8c35e85170b12 0x1b341ef85e3062e 0xcf418386c10c5a) (w 0xd5c1ac835b0676 0xee13886510096 0x12c316833b0109 0xf613883590ca2))) (q (q (w 0x149400280210075 0xee3b1854f0002 0x1184005889b0301 0x1644475878d001a) (w 0x147408e89f3028a 0x86c000854f000a 0x254a01cc0390076 0x83c01e403b8332)) (q (w 0xf63b180210ef2 0xe40008525000a 0x1619f84b28003 0x60c01cc95313a9) (w 0x29bc476800a8083 0x1d640c189670082 0x6010821b0002 0x1f84218804714a5))))) (q (q (q (q (w 0x3745c389208083 0x410980ed0f62 0x11e010875903f6 0x2794512890f0e3d) (w 0x13618e87990e12 0x24540dc810105e5 0x1cac0058907025a 0x114c01a833f01d6)) (q (w 0x13402780dd0eaa 0x1dac3b180210eb2 0xd5c36d86c10c9e 0x11c3b8835b0d9a) (w 0x1c7a01ac0010436 0x12c3ac83090076 0x1d8c328833f0e56 0xd610d8021006a))) (q (q (w 0xf4445c89611119 0x19c4bd403b81da 0x11e000851d054a 0x23344418ab1137d) (w 0x41c38f404f8a3a 0x1dc442489190e56 0x1b6c18e804d0e12 0xd641ab86c50caa)) (q (w 0x1d8c010875906e2 0x19e10d80010ed6 0x99c38f830908b9 0x37406380d9162e) (w 0x19c01087590436 0x1cac454800480db 0x1de410788611092 0x9c4076803b030a)))) (q (q (q (w 0x19c292803c800b 0x2dc023403b80da 0x2a01ec0210eb2 0xf407480e3009e) (w 0x19c03680050076 0xd401087590ec6 0x2e32000c0010436 0x43ac818312a6)) (q (w 0x10d42bf40058042 0x1b245b040358ad6 0x86c0c189670072 0x601080010eb2) (w 0x600080050435 0x8040004005862a 0x193c30480a88043 0x279c01cc00106ae))) (q (q (w 0xee00080c3115e 0xec29081ff024d 0x7044d7403d8002 0x30c01d803d0dba) (w 0x254000403b8002 0x19340d785cc807b 0x1a9427f8b711036 0x11e000813d069e)) (q (w 0x1752027c26706a9 0x5c49c85a1075e 0x234400983db0736 0x1de430487990b72) (w 0x106c3ac873d0eee 0x1f141ab86db0d82 0xec1ac83710d6a 0x2dc42af89dc80cf)))))))) (q (q (q (q (q (q (q (w 0xd3c56086a509fe 0x2ea036c001027a 0x14a42d185a10686 0xc16283db002e) (w 0x18243cc85b911a2 0x1b439587590eee 0x1b0432780670ef2 0x1ad43e283570db6)) (q (w 0x1b200bc03b06e2 0xec00b89e7008e 0x1d7411385f4802f 0x193c04582fb0eb6) (w 0x279c1b887c506ae 0x279c304808a808f 0xd5c3278017115e 0xa7c00040178002))) (q (q (w 0x1be150800080cf 0x203ac2230001 0x30c00040778456 0x2162d4800080f3) (w 0x204ac1490001 0x51c00040a9827a 0x2b60a180008157 0x205ac32d0001)) (q (w 0x4c400040b78272 0x2f609f80008177 0x2060c1350001 0xcd400040c38662) (w 0x3261998000818f 0x2066c34f0001 0xa9c00040d1866e 0x17602e800081af)))) (q (q (q (w 0x206ac0d50001 0xc9c00040db8556 0x38e195800081c3 0x2072c83f0001) (w 0x20e400040e98b56 0x3ce313800081d7 0x207dc66b0001 0x176400041018212)) (q (w 0x41608580008207 0x2083c1110001 0x48c00041098ff6 0x44609380008217) (w 0x2040c0810001 0x27040004115915e 0x47643c80008237 0x208fc6530001))) (q (q (w 0x209400041219526 0x49e36e80008247 0x2095c82b0001 0x2154000412d956e) (w 0x4c645d8000825f 0x2099c0050689 0x55c0004135935e 0x4ee59880008273)) (q (w 0x209ec67b0001 0x24fc000413f82ba 0x51648d80008287 0x20a3c15f0001) (w 0x2d440004149922e 0x55e0bb800082ab 0x20adc8e30001 0x25a4000415d82f6))))) (q (q (q (q (w 0x596187800082bf 0x20b4c98b0001 0x142334177830e 0x5ee0c5800082f3) (w 0x2028c0510001 0x6540004185831a 0x62e3528000830f 0x20c6c6c30001)) (q (w 0x141a0419587e2 0x66659b8000832f 0x20cdc2430001 0x2054000419d9212) (w 0x6964b88000833f 0x20d3c1bf0001 0x93c00041a98382 0x6be0e38000835b))) (q (q (w 0x20dbc1c90001 0x75400041b983da 0x6f60f380008377 0x200cc0190001) (w 0x1da400041bf83ae 0x7162c180008383 0x20e3c1d90001 0x83400041c99462)) (q (w 0x75e4a0800083ab 0x20ecc1e30001 0x54400041dd8936 0x78e41e800082a3) (w 0x204dc09b0001 0x72c00041e783e2 0x7b615780008397 0x204cc0990001)))) (q (q (q (w 0x109400041f196c6 0x5d60ba800083eb 0x7a20fdc2fd0001 0x8ec0004005800a) (w 0x6405800083d3 0x72404080fd0361 0x91c2c985cc8103 0x62c27f881b16e2)) (q (w 0x1dc20e4c0a9019a 0x1cac2cf81970fe2 0x7f63ac860911a2 0x1b6c1ac81c90a3e) (w 0xec00b873d06ae 0x188405a836c83ff 0x1cf436d81fc8403 0x5020fec35706b2))) (q (q (w 0x1b40fe40e781ce 0xec28f801703fe 0x147c08a81fc80db 0x1b603680170076) (w 0x5c4f381c90229 0x142a00bc03b00da 0x1cf41c683f30196 0x279c3bb876b0152)) (q (w 0xec3ac821701aa 0xc4a00bc01700da 0x344065828905f6 0x5c4f380a90e7a) (w 0x5e0368759042e 0xb9a036c3210031 0x12a427882f1001a 0x123c0d983390792)))))) (q (q (q (q (q (w 0x1e642dc84070192 0x78c0f880950ef2 0x81c20d818500da 0x2d4044414181aa) (w 0x6cc3b8808f0512 0x81c2dc8407128e 0x1f143bc877701aa 0x267438f41c986e2)) (q (w 0x80409284470ee2 0x35c47b80e90016 0x1e641b186810392 0x147c0a0873d0ed6) (w 0x50606a80170076 0x726017806d0371 0x17d449c81b300c1 0x1ddc3bc87990b72))) (q (q (w 0xdc43e286b50e7a 0x68c0928a2480c3 0x1a043bb800b0ee2 0x61c310844706c6) (w 0x61406b88f701d2 0x147c0a081c900c2 0x279a030c03b002e 0x81c0e440e98316)) (q (w 0x14544a380890ed6 0x1de4074828901ae 0xdc43e289e70152 0x5c0308777042e) (w 0x1f8413040178076 0xac057808d0b16 0x138c178871510ae 0x4b419c81b1060a)))) (q (q (q (w 0xd6432a81050192 0x1824104402b80ba 0x78c0158adb0986 0x5c01e810514ea) (w 0xee57c8b168057 0xec015801b14e9 0xae00b803d020a 0xd6432a860905fd)) (q (w 0xae015806184ce 0x279c066896d0135 0x41452e802b0306 0x11a015c017007a) (w 0xf401580c7019a 0x11e19c80a08057 0x1dac3bb8b770ee5 0xdc435a82070ef2))) (q (q (w 0x414290802b0216 0x279c023402b802e 0xae01580c7019a 0x54406680e7028d) (w 0x5e2023c9e70fae 0x11c3ac8609043a 0xafc443402b8056 0x4c03180930006)) (q (w 0x19543bb87590142 0x289c010400386b2 0x11e44d810a8027 0x1172044c5c50e65) (w 0x1f8c304838501e2 0x2e406587710026 0x5c1b883730f8a 0x1ddc39e87590232))))) (q (q (q (q (w 0x43a009c02b035e 0x23603c81bf023e 0xf6c00f84c30595 0x6c4058808d0fc6) (w 0x4ec09c802701ce 0x2c4c4f387d70c12 0xac0d780130306 0xa009c0170eee)) (q (w 0x1b6c17f88d104ea 0xd641ab86090caa 0x1dac3b98779157a 0x14ac0d981108007) (w 0x11c28983710f8a 0xe3cc87770006 0x30c290806f0361 0x1e4023842700a2))) (q (q (w 0x2af4016809e804f 0x62406680270ef2 0x1cf408c89e70fae 0x85c3b587730eee) (w 0x1cf43cc80130006 0x42a001c0170056 0x12009c047020a 0x1603180690126)) (q (w 0x25ca009c5210025 0x193c14480d302a6 0x9e17d808b0186 0x7c406180510269) (w 0x1e4001806d031e 0x11c01e402b8a42 0xae00b85210056 0xac0d48135024d)))) (q (q (q (w 0x1812015c00300f2 0x24e42fa83850366 0x16e43bc83710f8a 0x11e00b802b0eee) (w 0x1dac01682170009 0x1dcc3bc85b9157a 0xdc435a873d0eee 0x1600b802b008e)) (q (w 0x4a400881d90015 0x61406b81bd0836 0x5c015851f000a 0x171c0ab40038006) (w 0xefa002c0ab02f6 0x75408483c9040e 0x1ddc3bc80a10672 0xc29081cb000a))) (q (q (w 0x1600180ab124e 0x6fc143807d02fd 0x69c01080510862 0x5ec00987af049a) (w 0x46290807903f2 0x6bc53a80610075 0xc0e580050022 0x2c3c22782de8027)) (q (w 0x1de400bc76b071a 0x1b343ac87770ee6 0x1dc4009835b0cfa 0xc0e580050022) (w 0x1f8c42d8a748027 0x1dca010c1cb035e 0x19f43668777002e 0x60c3ac802106b6))))))) (q (q (q (q (q (q (w 0x1400880130ef2 0x1600181cb0ee2 0x21409b8acf009d 0xbc0c0800d03c2) (w 0x14055803d0a3e 0x2b3c38f400d8006 0x19f419c80bf03ce 0x72c3b8835b0142)) (q (w 0x463ac8003000a 0x343bb876b071a 0xc05581cb0ee2 0x3600180ab124e) (w 0x1d6407e8135004d 0x147c05a88ce8027 0x29d400f8181000e 0x6bc0e187e30396))) (q (q (w 0xc002800d0072 0x2fc489871e800b 0x1cc34080e50e12 0x18241c683630022) (w 0x1ddc3b987790ed6 0xc0e587710eb2 0x1601c8005001a 0x1e0be85bd01c9)) (q (w 0x60c006c14913aa 0x1600180050023 0x1dc436086db0099 0xcc3b583570396) (w 0x5e0028003032a 0x2e406c8a350105 0x1dcc3b880e50302 0x72c20d806d030a)))) (q (q (q (w 0x14a42d6839c8043 0x14543e2844f06ea 0x147c3bc8371037a 0x1dc43bb838d0ee6) (w 0xf40dd80e4804f 0x5c010876b004e 0xe00280030396 0x279a002c06f0259)) (q (w 0x39c0d840178152 0x2c5a010c05d03c6 0x6c2013c0df01f2 0xd6432a8027025a) (w 0x32419c800300ba 0x113c0658240804f 0xae3b887730eb2 0x260d880df0011))) (q (q (w 0xc016c08703c5 0x44f340338a46 0xe613381628003 0x60688001004d) (w 0x1d62013c0790065 0x19c004403381ea 0x148c02e8003004e 0x4da004c00100f2)) (q (w 0x9e13683a709a2 0xd643ac86090735 0x9c3eb87710bee 0x1bc06d81470042) (w 0x3540708009010a 0x604080010006 0x263b8807b0eb1 0x46439e852303ee))))) (q (q (q (q (w 0x86001800100f2 0x222004c0090e79 0x25401640278072 0x1e400085230006) (w 0x1cc42bc8490805b 0x18243b587730b76 0x1b6c1b186710ef2 0x12f41c284c306ae)) (q (w 0x78c04e80a50982 0x81c00181610073 0x1e401085230002 0x3dc39d403b805a) (w 0x1a34016803b0ee2 0x46401083630bd6 0x279a010c0790002 0xc0f581e30182))) (q (q (w 0x2ca016c0790a46 0x1a3410b8119002e 0x4010802d06c6 0x27f4004402180f2) (w 0x408c82cd03c6 0x7943f6402d8006 0x1cf417d81968077 0xec3b8875906b2)) (q (w 0x2a404a872b03c6 0xee01080030002 0x9c1b980b90045 0x33c0b883a70406) (w 0x410381190072 0xec001802d00f2 0x2600081190012 0xc166813f13cd)))) (q (q (q (w 0x2a3c28988ce8047 0x1de43b9876b0182 0xdc435a801b13ce 0x2d407182070046) (w 0x840048001002e 0x644005400980f2 0x4e00480128043 0xc0c8813b13cd)) (q (w 0x600980090002 0x53406e81110a45 0x842004c0030002 0x4e06e812b023a) (w 0xdfc235801708b9 0x69429b82c10a9a 0x2c0cf82111622 0x3540478013039a))) (q (q (w 0x35c09581c705e2 0xc00080dd0012 0x40400f84d08003 0x152004c0870302) (w 0x240f181e70b86 0xc02e81ed0362 0x7b400040098002 0x57400540138006)) (q (w 0x240c880130206 0x12004c0010006 0x4001800903da 0xc02e8020800b) (w 0x2600080bd015a 0x60c2558abd091d 0x6c4268801f02fe 0x99c28982070156)))))) (q (q (q (q (q (w 0xd5c32780870202 0x2f40058191059a 0x240f68099015a 0x260008003000a) (w 0x193c13380110529 0x404125891306ae 0x2c0048191010e 0x1405680bd0006)) (q (w 0x6dc00540058002 0x4c10280fb0376 0xc000800501ba 0xbec00a875a8003) (w 0xe000854f0096 0x43bb8609001d 0x193c31586390eb2 0x161ab837106b6))) (q (q (w 0x43bb87991685 0x1d641b887c5000a 0x260668024800b 0x123a007ca0b0001) (w 0x95c1c2843514d6 0x1f142fa8939081a 0x2008c27106e2 0x1d62009c00f1456)) (q (w 0x1ac000400f801e 0x5e5648000802b 0xbaa00fcacb0001 0x8600581f10242) (w 0x1dc4a480350acd 0xbc419c802107d6 0x1b04000804b0ca2 0x3c0b3801906ae)))) (q (q (q (w 0x7c40834023803e 0x2a012c001005e 0x9e0178025012a 0x2abc228843503bd) (w 0xb615c8271040e 0x10d43bc85510afd 0x31c08c88d31312 0x3ac144858d005a)) (q (w 0xce43b98021089e 0x1dc4025865105e2 0x1b041b1868d05a2 0x1b341ac862d06ae) (w 0x27cc000802706b6 0x8c292852303ee 0x552010c00f003e 0x48401f402387d6))) (q (q (w 0xce406182070016 0x18b40f880010ca2 0x9e290802306b2 0x247c22c83b713ad) (w 0x9c00c814f104e 0x16e400840278a42 0x9c00087770ef2 0x46007801f0042)) (q (w 0x7bc08d819905d5 0x6e403a800b012a 0x2200fc02f03e2 0x60c4f38b130152) (w 0xf02004c0110036 0x5bc1b1868d13b6 0x113c00d802b070a 0xa6a010c2170ee6))))) (q (q (q (q (w 0x2c02080b70a02 0x2c4c4f387d703f6 0x2400880210052 0x160028009802e) (w 0x12409e81ab0295 0x684005813b086a 0x4002802903f6 0x1f5c00480170306)) (q (w 0x1639e801113ce 0x1c22004c01f0049 0xc2402f871f14fa 0x14000804b0ed6) (w 0x28d45454011801e 0x18bc0c080b901b2 0x4400483630d02 0x145688005001e))) (q (q (w 0x28c0b24009801e 0x1dc402980368023 0x117434682f100b6 0x4138801106c6) (w 0x2b405e800b0232 0x1400480ab001e 0x4448f80188023 0x2b405580bd0016)) (q (w 0x26002800f0012 0x240c1800d0009 0x2c14182a4800b 0x1428e81ad038a) (w 0x1420581848013 0x540c2400d8002 0xbe43a94011800a 0x12c00040178e32)))) (q (q (q (w 0x5400b804a8033 0x12a00acb130002 0x54388873305f2 0x5600680011626) (w 0x5e0c1814913a9 0x1405589070335 0x1c5400b804a803f 0x4aa010c0150002)) (q (w 0x140b481d100fe 0x57c2e581230a3e 0x249c07980450672 0x2ac00f81dd033a) (w 0x1401080d7002a 0x18941038796803f 0x6cc0e7864f02ea 0x5cc00580fb0dc2))) (q (q (w 0x5b400080ed11f2 0x140eb80d702b6 0x400480650012 0xb92004c021002a) (w 0xbac05e8b3b03e6 0x704076810701f6 0x8406b80150002 0x74409a4025800a)) (q (w 0x12c178812b03d2 0x2401281bd0a3e 0x7c00280210002 0x44a004c015002e) (w 0x275c1cc83b90086 0x14744268721031a 0x1420d81850002 0x6c41d280fe802b))))))))) (q (q (q (q (w 0x4c4011818d010a 0x56002851d002a 0x106c0c287150031 0x2c4c004c0050012) (w 0x6400b80088033 0x5e11c812e8013 0x3400180150025 0x16ec3dc82da8007)) (q (w 0x18d400e8058801b 0x45a009c0050012 0x74c0f980c5012e 0x63409881b10026) (w 0x428e80570122 0x1f5c00d81830012 0x4e002800313ce 0x227c2c084030879))) (q (q (w 0xe2c31d84c50d8a 0x17a416d800d1276 0x4c3bb80310f32 0x1c406582fb04e2) (w 0xc10b87590fae 0x22006c73d0002 0x3bc0534013959a 0x1d400980fb05d6)) (q (w 0x1406b81f500ee 0xc4f3800d0012 0x1cf4008800e8007 0x22540b58114801b) (w 0xc00080cd09fe 0x344f380a90fae 0x4cc11981768023 0x193c000836f056a)))) (q (q (q (w 0x2b140da828906ae 0x56406682fb0066 0x41ad863913ce 0x3410b87590006) (w 0x67c51440018e7a 0x5144678b3b0026 0x3340fd80110286 0x1f5c00d80030012)) (q (w 0x344f3800101ae 0x60c0034001800a 0xe0048001001e 0x16d40de80170a3d) (w 0x76c4a98193021a 0x2c0d8819f1226 0x2ec05e82f1061a 0xbac07780ad0156))) (q (w 0x35c06c80fb0336 0x2400280010006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h7 h32 h48 h55 h59 h61 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1011 82),(R u34 Z1916 34),Z3452⟩,⟨(R Z401 u71 71),(R (R Z1230 u96 96) u120 120),(R u98 Z2145 98),Z3722⟩,⟨Z593,(R u32 Z1406 32),(R u126 Z2374 126),Z3902⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1739 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R (R Z776 u71 71) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z130 65),Z1057,(R u7 Z1971 7),Z3521⟩,⟨(R u65 Z447 65),Z1268,Z2183,Z3773⟩,⟨Z630,(R Z1470 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3934⟩,⟨(R (R Z826 u96 96) u112 112),Z1789,(R u60 Z2968 60),(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1103 82),Z2044,Z3589⟩,⟨Z524,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3826⟩,⟨Z657,(R u32 Z1512 32),(R u60 Z2656 60),Z3976⟩,⟨Z937,(R u98 Z1839 98),(R u128 (R u126 Z3215 126) 128),Z937⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2100,Z3639⟩,⟨Z548,Z1370,(R Z2302 u61 61),Z3862⟩,⟨Z718,(R u63 Z1572 63),Z2745,Z4055⟩,⟨(R Z967 u81 81),Z1886,Z3327,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1025,(R u98 Z1936 98),Z3465⟩,⟨Z405,Z1235,(R u98 Z2154 98),Z3735⟩,⟨Z606,(R u60 (R u32 Z1413 32) 60),(R u63 Z2396 63),(R (R Z3909 u48 48) u112 112)⟩,⟨(R u32 Z780 32),Z1752,(R (R Z2934 u59 59) u61 61),(R u32 Z780 32)⟩⟩,⟨⟨Z175,Z1065,Z1985,Z3539⟩,⟨Z455,Z1277,(R Z2193 u59 59),Z3787⟩,⟨Z634,Z1479,(R (R Z2615 u55 55) u59 59),Z3951⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),(R u126 Z2998 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z275,(R u82 Z1113 82),Z2065,Z3596⟩,⟨Z530,(R u82 Z1325 82),(R u60 Z2233 60),Z3832⟩,⟨Z663,(R u126 Z1533 126),(R (R (R Z2694 u114 114) u120 120) u124 124),Z4023⟩,⟨Z948,Z1852,(R u128 (R u126 Z3219 126) 128),Z948⟩⟩,⟨⟨(R u7 Z318 7),(R u32 Z1184 32),Z2109,Z3651⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3875⟩,⟨Z722,(R u32 Z1620 32),(R (R Z2752 u119 119) u125 125),Z4103⟩,⟨(R u18 Z981 18),Z1893,Z3335,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1039,(R u98 Z1943 98),Z3488⟩,⟨(R u1 Z420 1),Z1251,(R u98 Z2163 98),Z3742⟩,⟨Z613,(R (R Z1442 u96 96) u124 124),(R u63 Z2402 63),Z3919⟩,⟨(R u32 Z789 32),Z1766,Z2947,(R u32 Z789 32)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1074 u81 81),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3559⟩,⟨Z497,(R Z1286 u81 81),Z2198,Z3803⟩,⟨Z647,(R (R Z1495 u95 95) u125 125),Z2636,Z3963⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R u60 Z3087 60),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z288,Z1129,Z2077,Z3616⟩,⟨Z539,Z1341,(R (R Z2270 u112 112) u124 124),Z3845⟩,⟨Z667,(R u126 Z1545 126),Z2706,Z4034⟩,⟨Z952,Z1867,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z952⟩⟩,⟨⟨Z353,(R u56 (R u32 Z1191 32) 56),(R Z2116 u97 97),Z3686⟩,⟨Z559,Z1394,(R (R Z2328 u111 111) u125 125),Z3883⟩,⟨(R u7 Z729 7),(R (R u32 Z1629 32) u64 64),(R (R Z2778 u50 50) u62 62),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u82 Z997 82),(R Z1900 u97 97),Z3352,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1048 u17 17),Z1955,Z3495⟩,⟨(R u65 Z437 65),Z1262,Z2174,Z3756⟩,⟨Z618,Z1453,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3928⟩,⟨Z804,Z1778,(R (R Z2960 u123 123) u125 125),Z804⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1083 18),(R u56 Z2017 56),Z3575⟩,⟨Z512,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3810⟩,⟨Z652,Z1500,(R (R Z2646 u119 119) u123 123),Z3970⟩,⟨Z926,(R u98 Z1828 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z926⟩⟩,⟨⟨(R u7 Z305 7),(R Z1151 u55 55),Z2091,Z3632⟩,⟨Z544,(R Z1364 u59 59),Z2294,Z3854⟩,⟨Z671,(R u63 (R u32 Z1562 32) 63),(R (R Z2724 u55 55) u61 61),(R (R Z4041 u48 48) u112 112)⟩,⟨Z962,(R Z1875 u33 33),Z3321,Z962⟩⟩,⟨⟨Z395,(R u56 (R u32 Z1200 32) 56),(R u34 Z2128 34),Z3706⟩,⟨Z565,(R u32 Z1400 32),Z2362,Z3895⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1719 34),(R u56 Z2871 56),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z3417,(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1012 82),(R u34 Z1917 34),Z3460⟩,⟨(R Z402 u71 71),(R (R Z1232 u96 96) u120 120),(R u98 Z2148 98),Z3724⟩,⟨Z595,(R u60 (R u32 Z1407 32) 60),(R u126 Z2375 126),Z3906⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2912,Z777⟩⟩,⟨⟨(R Z139 u71 71),Z1058,(R u7 Z1973 7),Z3524⟩,⟨(R u65 Z449 65),Z1271,Z2188,Z3774⟩,⟨Z631,(R Z1471 u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3940⟩,⟨(R (R Z827 u96 96) u112 112),Z1790,(R u60 Z2969 60),(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1107 82),(R (R Z2058 u112 112) u120 120),Z3591⟩,⟨Z525,(R u82 Z1319 82),Z2223,Z3828⟩,⟨Z658,(R u32 Z1514 32),(R u60 (R u56 Z2664 56) 60),Z3978⟩,⟨(R Z938 u17 17),(R u98 Z1840 98),(R u128 (R u126 Z3216 126) 128),(R Z938 u17 17)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2102,Z3641⟩,⟨Z550,Z1375,Z2307,Z3864⟩,⟨Z719,(R u63 Z1573 63),(R (R Z2747 u119 119) u125 125),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z969 u81 81),Z1887,Z3328,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1027,(R u98 Z1937 98),Z3467⟩,⟨Z406,Z1236,(R u98 Z2157 98),Z3737⟩,⟨Z607,Z1423,(R u63 Z2398 63),Z3912⟩,⟨Z782,Z1754,(R (R Z2935 u59 59) u61 61),Z782⟩⟩,⟨⟨Z184,Z1069,(R (R Z2005 u111 111) u119 119),Z3540⟩,⟨(R Z484 u2 2),Z1280,(R Z2194 u59 59),Z3789⟩,⟨Z640,Z1481,(R (R Z2616 u55 55) u59 59),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),(R (R Z3015 u114 114) u124 124),(R u82 Z906 82)⟩⟩,⟨⟨Z277,(R u82 Z1114 82),Z2067,Z3602⟩,⟨Z531,(R u82 Z1328 82),(R Z2245 u48 48),Z3835⟩,⟨Z664,Z1534,(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z4025 u48 48) u112 112)⟩,⟨Z949,Z1854,(R u126 Z3222 126),Z949⟩⟩,⟨⟨(R u7 Z320 7),(R u56 Z1186 56),(R Z2112 u97 97),Z3665⟩,⟨Z556,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3880⟩,⟨Z723,(R u32 Z1623 32),Z2753,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u18 Z983 18),Z1894,Z3337,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1043,(R u98 Z1944 98),Z3489⟩,⟨(R u1 Z421 1),Z1254,Z2166,Z3745⟩,⟨Z615,(R (R Z1446 u96 96) u124 124),Z2488,Z3922⟩,⟨(R u32 Z791 32),(R Z1768 u33 33),Z2948,(R u32 Z791 32)⟩⟩,⟨⟨Z194,Z1076,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3560⟩,⟨Z498,(R u18 Z1290 18),Z2200,Z3805⟩,⟨Z648,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3964⟩,⟨Z917,(R u34 Z1815 34),(R u60 Z3091 60),Z917⟩⟩,⟨⟨(R Z298 u66 66),(R u7 Z1132 7),Z2080,Z3617⟩,⟨Z541,Z1344,(R (R Z2275 u112 112) u124 124),Z3847⟩,⟨Z668,(R u126 Z1546 126),Z2719,Z4038⟩,⟨Z953,Z1868,Z3317,Z953⟩⟩,⟨⟨(R u7 Z362 7),(R u32 Z1196 32),Z2117,Z3691⟩,⟨Z560,(R u32 Z1395 32),Z2329,Z3884⟩,⟨(R u7 Z735 7),(R (R u32 Z1630 32) u64 64),(R u126 Z2787 126),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z998 82),(R Z1901 u97 97),Z3384,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1051,Z1958,Z3496⟩,⟨(R u65 Z440 65),Z1264,Z2175,Z3763⟩,⟨Z621,Z1455,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3929⟩,⟨Z805,Z1779,(R (R Z2961 u123 123) u125 125),Z805⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1087 18),(R u56 Z2021 56),Z3577⟩,⟨Z518,(R u18 Z1302 18),(R Z2218 u111 111),Z3813⟩,⟨Z653,(R u32 Z1501 32),Z2647,Z3971⟩,⟨Z934,(R u98 Z1829 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z934⟩⟩,⟨⟨(R u7 Z306 7),Z1156,Z2093,Z3633⟩,⟨Z545,(R Z1366 u59 59),(R Z2297 u61 61),Z3858⟩,⟨Z694,(R u63 (R u32 Z1563 32) 63),(R (R Z2726 u55 55) u61 61),Z4044⟩,⟨Z963,Z1880,Z3323,Z963⟩⟩,⟨⟨Z398,(R u56 (R u32 Z1202 32) 56),(R u34 Z2131 34),Z3716⟩,⟨Z584,(R u60 (R u32 Z1401 32) 60),(R u126 Z2363 126),Z3897⟩,⟨(R (R Z773 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),Z3424,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1021,(R u34 Z1922 34),Z3462⟩,⟨(R Z403 u71 71),(R (R Z1233 u96 96) u120 120),(R u98 Z2151 98),Z3726⟩,⟨Z597,(R u32 Z1411 32),(R Z2377 u112 112),Z3907⟩,⟨Z778,Z1746,Z2920,Z778⟩⟩,⟨⟨(R Z164 u2 2),Z1063,(R u7 Z1976 7),Z3536⟩,⟨(R u65 Z450 65),Z1273,(R Z2191 u59 59),Z3784⟩,⟨Z632,(R Z1473 u61 61),Z2594,Z3944⟩,⟨(R (R Z828 u96 96) u112 112),Z1791,(R (R Z2990 u50 50) u62 62),(R (R Z828 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1108 82),(R (R Z2063 u112 112) u120 120),Z3593⟩,⟨Z528,(R u82 Z1322 82),(R u60 Z2226 60),Z3829⟩,⟨Z659,(R Z1525 u62 62),(R u60 (R u56 Z2665 56) 60),Z4017⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),(R u128 (R u126 Z3217 126) 128),(R Z940 u17 17)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2103,Z3642⟩,⟨Z551,Z1381,Z2309,Z3866⟩,⟨Z720,(R u32 Z1617 32),(R (R Z2748 u119 119) u125 125),Z4059⟩,⟨(R u18 Z971 18),Z1888,Z3331,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨Z88,Z1037,(R u98 Z1938 98),Z3469⟩,⟨(R u1 Z414 1),Z1247,(R u98 Z2158 98),Z3739⟩,⟨Z610,Z1428,(R u63 Z2399 63),Z3913⟩,⟨(R u32 Z783 32),Z1763,(R (R Z2938 u59 59) u61 61),(R u32 Z783 32)⟩⟩,⟨⟨Z185,(R Z1070 u81 81),(R (R Z2006 u71 71) u111 111),Z3543⟩,⟨Z486,(R Z1282 u81 81),(R Z2195 u59 59),Z3792⟩,⟨Z645,Z1490,(R (R Z2619 u55 55) u59 59),Z3955⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),(R u60 Z3085 60),(R u82 Z907 82)⟩⟩,⟨⟨Z282,(R u82 Z1115 82),Z2070,Z3613⟩,⟨Z532,(R u82 Z1329 82),Z2253,Z3837⟩,⟨Z665,(R u126 Z1535 126),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4028⟩,⟨Z950,Z1860,(R u126 (R Z3228 u125 125) 126),Z950⟩⟩,⟨⟨(R u7 Z322 7),(R u32 Z1187 32),(R Z2114 u97 97),Z3670⟩,⟨Z557,(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3881⟩,⟨Z724,(R u32 Z1627 32),(R u56 Z2756 56),Z4108⟩,⟨(R u18 Z984 18),Z1898,Z3339,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1044 u17 17),(R u98 Z1948 98),Z3491⟩,⟨(R u1 Z423 1),(R Z1259 u17 17),Z2170,Z3746⟩,⟨Z616,Z1447,Z2499,Z3923⟩,⟨(R u32 Z794 32),(R Z1769 u33 33),Z2958,(R u32 Z794 32)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1077 18),Z2011,Z3572⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),Z2205,Z3806⟩,⟨Z650,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3965⟩,⟨Z922,(R u98 Z1826 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z922⟩⟩,⟨⟨(R Z299 u66 66),(R u7 Z1135 7),(R Z2088 u33 33),Z3619⟩,⟨Z542,Z1355,Z2276,Z3848⟩,⟨Z669,(R u63 (R u32 Z1557 32) 63),(R (R Z2721 u55 55) u61 61),Z4039⟩,⟨Z960,Z1872,Z3318,Z960⟩⟩,⟨⟨(R u7 Z363 7),(R u56 (R u32 Z1197 32) 56),(R u34 Z2119 34),Z3697⟩,⟨Z562,(R u60 Z1398 60),(R (R Z2355 u48 48) u62 62),Z3885⟩,⟨Z747,(R (R u32 Z1631 32) u64 64),(R u126 Z2788 126),Z4128⟩,⟨(R u82 Z999 82),(R Z1903 u97 97),Z3385,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1052,(R u7 Z1962 7),Z3498⟩,⟨(R u65 Z443 65),Z1265,Z2177,Z3765⟩,⟨Z622,Z1468,Z2525,Z3930⟩,⟨Z808,Z1780,(R (R Z2964 u123 123) u125 125),Z808⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1089 18),(R Z2033 u48 48),Z3578⟩,⟨Z519,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3817⟩,⟨Z654,(R u32 Z1502 32),(R u60 (R u56 Z2652 56) 60),(R (R Z3972 u48 48) u112 112)⟩,⟨Z935,(R u98 Z1836 98),(R (R u60 Z3097 60) u64 64),Z935⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1176 u71 71) u95 95),Z2094,Z3635⟩,⟨Z546,(R Z1367 u59 59),(R Z2299 u61 61),Z3860⟩,⟨Z701,(R u63 Z1569 63),Z2732,Z4045⟩,⟨(R Z964 u81 81),Z1881,Z3324,(R Z964 u81 81)⟩⟩,⟨⟨Z399,Z1211,(R u34 Z2134 34),Z3719⟩,⟨Z588,(R u60 Z1403 60),Z2364,Z3900⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1735 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4153⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z3439,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,(R u98 Z1932 98),Z3463⟩,⟨(R Z404 u71 71),(R (R Z1234 u96 96) u120 120),(R u98 Z2152 98),Z3732⟩,⟨Z600,(R u60 (R u32 Z1412 32) 60),(R u63 Z2394 63),Z3908⟩,⟨Z779,Z1751,(R (R Z2933 u59 59) u61 61),Z779⟩⟩,⟨⟨Z172,Z1064,(R Z1979 u55 55),Z3538⟩,⟨(R u65 Z452 65),Z1274,Z2192,Z3786⟩,⟨Z633,Z1478,Z2604,Z3945⟩,⟨(R (R Z829 u96 96) u112 112),Z1792,(R u126 Z2997 126),(R (R Z829 u96 96) u112 112)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1109 82),Z2064,Z3594⟩,⟨Z529,(R u82 Z1323 82),(R u60 Z2231 60),Z3830⟩,⟨Z660,Z1532,Z2683,Z4018⟩,⟨(R Z941 u17 17),Z1850,(R u128 (R u126 Z3218 126) 128),(R Z941 u17 17)⟩⟩,⟨⟨(R u7 Z317 7),Z1182,Z2106,Z3644⟩,⟨Z554,(R Z1388 u95 95),Z2320,Z3868⟩,⟨Z721,(R u32 Z1618 32),(R (R Z2750 u119 119) u125 125),Z4060⟩,⟨(R u18 Z972 18),Z1892,Z3333,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1038,(R u98 Z1942 98),Z3471⟩,⟨(R u1 Z415 1),Z1248,(R u98 Z2160 98),Z3741⟩,⟨Z612,(R Z1441 u96 96),(R u63 Z2401 63),Z3915⟩,⟨(R u32 Z785 32),Z1764,Z2946,(R u32 Z785 32)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1072 u81 81),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3553⟩,⟨Z489,(R Z1285 u81 81),(R Z2196 u59 59),Z3801⟩,⟨Z646,(R Z1494 u95 95),(R (R Z2620 u55 55) u59 59),Z3956⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R u60 Z3086 60),(R u82 Z910 82)⟩⟩,⟨⟨Z287,(R u82 Z1119 82),Z2076,Z3614⟩,⟨Z536,(R u82 Z1332 82),Z2258,Z3841⟩,⟨Z666,(R u126 Z1536 126),Z2700,Z4029⟩,⟨Z951,Z1866,(R u63 Z3246 63),Z951⟩⟩,⟨⟨(R u7 Z323 7),(R u56 Z1189 56),(R Z2115 u97 97),Z3682⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3882⟩,⟨(R u7 Z726 7),(R (R u32 Z1628 32) u64 64),(R u56 Z2757 56),Z4114⟩,⟨(R u18 Z985 18),(R Z1899 u97 97),Z3341,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1046 u17 17),(R u98 Z1949 98),Z3493⟩,⟨(R u65 Z434 65),(R Z1260 u17 17),Z2172,Z3749⟩,⟨Z617,Z1452,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3924⟩,⟨(R Z799 u48 48),Z1777,(R (R Z2959 u123 123) u125 125),(R Z799 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1081 18),(R u56 Z2014 56),Z3574⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),Z2211,Z3809⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3969⟩,⟨Z924,(R u98 Z1827 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z924⟩⟩,⟨⟨(R u7 Z302 7),(R u7 Z1141 7),(R Z2089 u33 33),Z3620⟩,⟨Z543,(R Z1363 u59 59),Z2281,Z3849⟩,⟨Z670,(R u63 (R u32 Z1560 32) 63),(R (R Z2722 u55 55) u61 61),Z4040⟩,⟨Z961,(R Z1874 u33 33),Z3319,Z961⟩⟩,⟨⟨Z379,(R u32 Z1199 32),(R u34 Z2122 34),Z3704⟩,⟨Z564,(R u32 Z1399 32),(R u126 Z2361 126),Z3886⟩,⟨Z751,(R (R u32 Z1632 32) u64 64),(R (R Z2802 u114 114) u120 120),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z1000 82),(R Z1904 u97 97),Z3397,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1053,(R u7 Z1965 7),Z3500⟩,⟨(R u65 Z446 65),Z1267,Z2179,Z3771⟩,⟨Z628,(R Z1469 u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨Z814,Z1781,Z2965,Z814⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1094 18),Z2041,Z3579⟩,⟨Z522,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3823⟩,⟨Z656,(R u32 Z1503 32),(R u56 Z2653 56),Z3975⟩,⟨Z936,(R u98 Z1837 98),(R u128 (R u126 Z3214 126) 128),Z936⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1177 u95 95) u119 119),Z2096,Z3637⟩,⟨Z547,Z1369,(R Z2300 u61 61),Z3861⟩,⟨Z706,(R u63 Z1571 63),Z2736,Z4053⟩,⟨(R Z966 u81 81),Z1882,Z3325,(R Z966 u81 81)⟩⟩,⟨⟨(R Z400 u71 71),Z1214,(R u34 Z2137 34),Z3721⟩,⟨Z590,(R u60 Z1404 60),(R u126 Z2365 126),Z3901⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1736 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1010 82),(R u34 Z1912 34),Z3446,(R u82 Z1010 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
