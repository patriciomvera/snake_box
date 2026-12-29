import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12886147096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 5167996941) (lf 13577380161132188794928)) (node (node (lf 936836693155217544) (lf 16912449571) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225878470707) (lf 133605361377491) (lf 14020102025498287898684)) (node (node (lf 32437539397651) (lf 128656685744206) (lf 32437539397651) (lf 32437539397651)) (lf 32439015923739) (lf 120960977617050) (lf 3424567)) (node (lf 12953329809) (lf 1745101) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 90673421238059478307651596) (lf 5302214727) (lf 1666395641519816754)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 2007253) (lf 1729453183732744304)) (node (node (lf 120407194820747) (lf 131956025983066) (lf 120407194820747) (lf 120407194820747)) (lf 33539064504349) (lf 139103053766861) (lf 3178821)) (node (lf 1368103) (lf 127008023109831) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 11476770955) (lf 100066161770526) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 132505178595533) (lf 68727329415221)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796951) (lf 118211594469526) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 138554169589866) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 6375989279) (lf 3408215)) (node (lf 6715398561535624495238) (lf 1712329) (lf 129758144512170) (lf 3408255))) (node (node (node (lf 5301854225) (lf 12214255651) (lf 5301854225) (lf 5301854225)) (lf 132503030849681) (lf 1728595) (lf 1135043461982617780)) (node (node (lf 118209782145159) (lf 16241918066) (lf 118209782145159) (lf 118209782145159)) (lf 66524279119897) (lf 16711753881) (lf 3326247)) (node (lf 1318945) (lf 864793395251757214) (lf 860261) (lf 3342691)) (node (lf 11879653513) (lf 113813212455051) (lf 139104127639725) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 14832738507) (lf 132507057660081)) (node (node (lf 7674638256168252833928) (lf 12886327342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031319405306755432466) (lf 981902380739747986) (lf 139104664395965)) (node (node (lf 32437673615379) (lf 138552290541646) (lf 32437673615379) (lf 32437673615379)) (lf 1414162721943142426) (lf 1810525) (lf 3211577)) (node (lf 417827) (lf 56630151028807) (lf 66528037642343) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 114363102478534) (lf 134706483716275)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 7852236853) (lf 1761367) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 15435874405) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860061) (lf 14832803997) (lf 3342661)) (node (lf 30239724199943) (lf 1035945575865450695) (lf 1080992019110232232) (lf 3424633))) (node (node (node (lf 13624500363) (lf 113260301500446) (lf 13624500363) (lf 13624500363)) (lf 11745452199) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 84022336846697872777953286) (lf 131953878499386) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396146124410372118) (lf 1761481) (lf 3473695)) (node (node (lf 1302559) (lf 136355683172466) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 1712289) (lf 3539287)) (node (lf 1384489) (lf 15638012041) (lf 1941613) (lf 3539327))) (node (node (node (lf 5301985291) (lf 1573027) (lf 5301985291) (lf 5301985291)) (lf 106114751733905) (lf 63227623530515) (lf 1693423836756607032)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297269) (lf 51133398212635) (lf 3457325)) (node (lf 18143888220177) (lf 12953526433) (lf 57731273482279) (lf 3506535)) (node (lf 15637749897) (lf 129207314800843) (lf 132507057627309) (lf 126453501706256)))) (node (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 8633913990596238000266) (lf 15906513101) (lf 132506990543024)) (node (node (lf 5570224147) (lf 119858445107246) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 6241820755) (lf 139104597278908)) (node (node (lf 50031738707987) (lf 128657222615126) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 68725718556701) (lf 3440955)) (node (lf 1466531) (lf 56630687883271) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 900812294652502150) (lf 128653330300956) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 13893189830) (lf 134156727894194)) (node (node (lf 47830433718291) (lf 128655075131446) (lf 47830433718291) (lf 47830433718291)) (lf 12148170901) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 51129505521691) (lf 128658296356966) (lf 51129505521691) (lf 51129505521691)) (lf 106115557187741) (lf 139103053717661) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 126454441230366) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 16174948557) (lf 139104664576181)) (node (node (lf 118208171548823) (lf 1572931) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 14430052505) (lf 3195173)) (node (lf 2080595991) (lf 1581231) (lf 106993846205060452603936802) (lf 3473755)) (node (lf 3825606697) (lf 58829979639883) (lf 68726792478765) (lf 86871082516496))) (node (node (node (lf 5301985311) (lf 14362632278) (lf 5301985311) (lf 5301985311)) (lf 7084346957107568115856) (lf 63228026183699) (lf 16712016057)) (node (node (lf 12416393365) (lf 16107044931) (lf 12416393365) (lf 12416393365)) (lf 136902151184553) (lf 12765570287955624935450) (lf 3457327)) (node (lf 10805829777) (lf 869298094524989600) (lf 1612345848116297766) (lf 3342697)) (node (lf 58827026571307) (lf 981897982156300426) (lf 1135039063399170220) (lf 136349106503696)))) (node (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 15906480269) (lf 64329148555315)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 8929061901273753084066) (lf 14832804051) (lf 25636634718)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 12550758555) (lf 16980353243) (lf 3277117)) (node (lf 1417385) (lf 113812943986823) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 614411) (lf 138548935098396) (lf 614411) (lf 614411)) (lf 26941189349415) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 16443154581) (lf 14430134471) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 138553901154406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021021) (lf 6376087631) (lf 3490127)) (node (lf 127004935774343) (lf 14027399367) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849709) (lf 14027399313) (lf 139104664330421)) (node (node (lf 118209782145171) (lf 1572965) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 16711852185) (lf 3326245)) (node (lf 88521357615255) (lf 1532063) (lf 128658297348258) (lf 3514795)) (node (lf 12416524455) (lf 99739700883462732043010058) (lf 139104396091627) (lf 100065222246416))) (node (node (node (lf 5436219409) (lf 16107044899) (lf 5436219409) (lf 5436219409)) (lf 63225610018867) (lf 133605092925651) (lf 68727329235005)) (node (node (lf 17044376608787) (lf 117661569302606) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 121510733373595) (lf 3309875)) (node (lf 10805813393) (lf 811075) (lf 128108608643239) (lf 3457387)) (node (lf 58827026554891) (lf 1679437) (lf 70926084186193) (lf 10200834072))))) (node (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 7315529805) (lf 13577380161131920359472)) (node (node (lf 936845489248239752) (lf 16912769148) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225610002451) (lf 120410953375891) (lf 14020088509751603462204)) (node (node (lf 32437539397643) (lf 131955220676686) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001642) (lf 120960977551514) (lf 3473719)) (node (lf 7084274890716363292816) (lf 14228750536) (lf 127558852591782) (lf 3342701))) (node (node (node (lf 13356032135) (lf 12886179868) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 12322848423588720623686) (lf 1666395641519685682)) (node (node (lf 14161240211) (lf 12886392886) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 1745045) (lf 3162371)) (node (node (lf 120409073901723) (lf 133055537627226) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 121510733389981) (lf 3227973)) (node (lf 30239724216359) (lf 118211393151111) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 13624254603) (lf 102265185058846) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 114912858316945) (lf 68727597867093)) (node (node (lf 30238650327047) (lf 119859250413626) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828646) (lf 1761493) (lf 3522845)) (node (node (lf 8117414157133615939732) (lf 133057014022256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 1810641) (lf 3424599)) (node (lf 8486322024707362447522) (lf 15638077641) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 5301985297) (lf 12215148598) (lf 5301985297) (lf 5301985297)) (lf 106114751766673) (lf 50033618231379) (lf 2039929)) (node (node (lf 7896026205551489900690) (lf 16644571256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524279021593) (lf 1117010369560772760) (lf 3162411)) (node (lf 18144022470681) (lf 12953559217) (lf 893029) (lf 3359079)) (node (lf 15637815465) (lf 129207314784459) (lf 130307900154029) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 10201374744) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 15906480331) (lf 132506789224625)) (node (node (lf 1204243) (lf 11677491246) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 1089988771796639890) (lf 139104127525053)) (node (node (lf 50029859659795) (lf 119861129461846) (lf 50029859659795) (lf 50029859659795)) (lf 12685107379) (lf 68725718605909) (lf 3309881)) (node (lf 811043) (lf 56630687899719) (lf 62129454243913) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 114363102478534) (lf 134706483585203)) (node (node (lf 954862087250813074) (lf 119858981978166) (lf 954862087250813074) (lf 954862087250813074)) (lf 93091568025198314593337364) (lf 52232641470535) (lf 3293443)) (node (node (lf 8043618172539944263826) (lf 16107044965) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570810909) (lf 16980353229) (lf 3211591)) (node (lf 56628540203047) (lf 963883583378350214) (lf 1117020816129196200) (lf 3449251))) (node (node (node (lf 15944059559947) (lf 117658348077086) (lf 15944059559947) (lf 15944059559947)) (lf 96768768688294) (lf 16174948559) (lf 136905641320661)) (node (node (lf 87421443301523) (lf 133053390143546) (lf 87421443301523) (lf 87421443301523)) (lf 12416639155) (lf 2040023) (lf 3490079)) (node (node (lf 18144022454295) (lf 138554706460786) (lf 18144022454295) (lf 18144022454295)) (lf 9298010295745849426076) (lf 14765654176) (lf 3359067)) (node (lf 3288670247) (lf 1663051) (lf 68727060930667) (lf 3244417))) (node (node (node (lf 3154370567) (lf 13825064995) (lf 3154370567) (lf 3154370567)) (lf 132504104607913) (lf 63228026216531) (lf 1693423836756508728)) (node (node (lf 1253401) (lf 14630469699) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 50033349713947) (lf 3359023)) (node (lf 88521357631633) (lf 12953460897) (lf 57731273252903) (lf 3539303)) (node (lf 8560118009301034123400) (lf 120410416439435) (lf 139104127393965) (lf 128652524994576)))) (node (node (node (node (lf 319495) (lf 133051108442136) (lf 319495) (lf 319495)) (lf 1417261) (lf 14027432077) (lf 132506722107568)) (node (node (lf 3422773267) (lf 11677769774) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 7852433491) (lf 139104060407996)) (node (node (lf 50031738707979) (lf 131955757547606) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648923) (lf 68725718491165) (lf 3473723)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3391859))) (node (node (node (lf 900812294652559497) (lf 131951865233436) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906349229) (lf 1712209) (lf 134156727763122)) (node (node (lf 17044108140551) (lf 131953610063926) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 1540282755446358038) (lf 3449251)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472891) (lf 139103053652125) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 128653464518686) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 14027432081) (lf 134706483601589)) (node (node (lf 118207768879239) (lf 13825998926) (lf 118207768879239) (lf 118207768879239)) (lf 12282290327) (lf 16711868569) (lf 3227941)) (node (lf 6375596059) (lf 1581215) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 7046832169) (lf 50033081278475) (lf 68727060930637) (lf 9663963152))) (node (node (node (lf 5435957261) (lf 15436374118) (lf 5435957261) (lf 5435957261)) (lf 8855234388183685070992) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 10805780617) (lf 16241279043) (lf 10805780617) (lf 10805780617)) (lf 136902151184537) (lf 12765570287405265141786) (lf 3522863)) (node (lf 12953329823) (lf 581699) (lf 1612345848116068390) (lf 3359083)) (node (lf 58827831877675) (lf 1053955576194228362) (lf 1974385) (lf 138548129792016)))) (node (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 8707854109071898132620) (lf 64329148424243)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 8929043885775664726162) (lf 16443416787) (lf 8658067577)) (node (node (lf 120407060603019) (lf 14630559834) (lf 120407060603019) (lf 120407060603019)) (lf 102816351084699) (lf 14832853149) (lf 3309885)) (node (lf 1482921) (lf 127008023060679) (lf 132506789404873) (lf 3539315))) (node (node (node (lf 5033385995) (lf 10603487262) (lf 5033385995) (lf 5033385995)) (lf 3288719403) (lf 62127843418129) (lf 66528306159701)) (node (node (lf 47832447000599) (lf 12886425658) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 14430134423) (lf 3383707)) (node (node (lf 88521223397517) (lf 131957099724906) (lf 88521223397517) (lf 88521223397517)) (lf 106115557138589) (lf 6376087583) (lf 3293523)) (node (lf 127005875364007) (lf 1646791) (lf 130307900334283) (lf 3441021))) (node (node (node (lf 5301739531) (lf 138549069316126) (lf 5301739531) (lf 5301739531)) (lf 132503030849705) (lf 132505178546321) (lf 1135043461982863572)) (node (node (lf 100615985488007) (lf 15436611686) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136309) (lf 2040009) (lf 3162407)) (node (lf 10805829787) (lf 1499311) (lf 133056343859362) (lf 3162467)) (node (lf 11342766217) (lf 99740291179273090748661770) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 114908697043081) (lf 16107462768) (lf 114908697043081) (lf 114908697043081)) (lf 63225878454323) (lf 133605361361107) (lf 14020102025498824900700)) (node (node (lf 17044376608779) (lf 119860592590926) (lf 17044376608779) (lf 17044376608779)) (lf 33539064487979) (lf 120410684874907) (lf 3391797)) (node (lf 12953329821) (lf 11953940565911115726914) (lf 128108608413863) (lf 3506539)) (node (lf 58827831861259) (lf 5436448843) (lf 62129722499121) (lf 95667712540696))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 7315628109) (lf 132507057856721)) (node (node (lf 936845490254913676) (lf 100067235512366) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225878437907) (lf 133605092909203) (lf 139104664527069)) (node (node (lf 50029725442059) (lf 133054732320846) (lf 50029725442059) (lf 50029725442059)) (lf 1414163272303001626) (lf 990912328639266970) (lf 3506487)) (node (lf 319523) (lf 1630279) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 891803995751907463) (lf 10469531676) (lf 891803995751907463) (lf 891803995751907463)) (lf 12684992683) (lf 114912858300615) (lf 1666395090623021106)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 16443482325) (lf 3187075)) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (lf 33539064438813) (lf 139103053766813) (lf 3260741)) (node (lf 56628003282983) (lf 127007486173319) (lf 136905372803241) (lf 3375481))) (node (node (node (lf 11476885643) (lf 12886196254) (lf 11476885643) (lf 11476885643)) (lf 11879702699) (lf 14027448521) (lf 68727597867061)) (node (node (lf 47832447049751) (lf 126456320278586) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 16711868629) (lf 3408159)) (node (node (lf 8117414155484147122316) (lf 136355548954736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 1810593) (lf 3473751)) (node (lf 8486322021408760414342) (lf 1908937) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 3154370571) (lf 12483584058) (lf 3154370571) (lf 3154370571)) (lf 132504104607917) (lf 63227757764691) (lf 1693423836756607080)) (node (node (lf 7896026202252887867526) (lf 16913006716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11511025036863824265240) (lf 1794139) (lf 3309867)) (node (lf 18144022470673) (lf 12953559201) (lf 958565) (lf 3424615)) (node (lf 12416524425) (lf 120410282221707) (lf 139104396091597) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 13758980237) (lf 132506990739664)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 1089990970819895442) (lf 139104597410012)) (node (node (lf 32437673615371) (lf 14362124374) (lf 32437673615371) (lf 32437673615371)) (lf 12685107371) (lf 68725718605901) (lf 3359035)) (node (lf 1368227) (lf 56630687948871) (lf 62129454243881) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 10469810204) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 13960339658) (lf 133605898215603)) (node (node (lf 1237015) (lf 12214640694) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 52232641470487) (lf 3326211)) (node (node (lf 8043618172539944263818) (lf 16241279077) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723570745373) (lf 14832738461) (lf 3342663)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 1117024664621220008) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 119857371365406) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 14027448465) (lf 136905641320629)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 12282388647) (lf 1761433) (lf 3522847)) (node (node (lf 2214846491) (lf 138555109113976) (lf 2214846491) (lf 2214846491)) (lf 1581243) (lf 1859683) (lf 3391835)) (node (lf 3825541159) (lf 50033081294923) (lf 62129722712141) (lf 83572547584016))) (node (node (node (lf 5301854215) (lf 13825761358) (lf 5301854215) (lf 5301854215)) (lf 132503030800529) (lf 50033618214931) (lf 16712114409)) (node (node (lf 10330428900450345598996) (lf 15435874371) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184565) (lf 12765570287955625001034) (lf 3408175)) (node (lf 10805829789) (lf 106115557171377) (lf 56631493189671) (lf 3178857)) (node (lf 1400875) (lf 129206509461643) (lf 1080994218401956012) (lf 131951059927056)))) (node (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 3288703019) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 5570256915) (lf 126455514972206) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 87421711769739) (lf 133055269191766) (lf 87421711769739) (lf 87421711769739)) (lf 12550824107) (lf 14832853205) (lf 3506491)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 66528037642281) (lf 3424627))) (node (node (node (lf 221195) (lf 133051376877596) (lf 221195) (lf 221195)) (lf 15906218125) (lf 62127843434573) (lf 133605831098546)) (node (node (lf 30238650343447) (lf 133053121708086) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 1540282755446259734) (lf 3482023)) (node (node (lf 51131384569877) (lf 133056342933606) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3440975)) (node (lf 127005338443943) (lf 7047028807) (lf 1630362445917470762) (lf 3375485))) (node (node (node (lf 774704907479523466) (lf 131951999451166) (lf 774704907479523466) (lf 774704907479523466)) (lf 62125695672337) (lf 132505178579089) (lf 139104933028053)) (node (node (lf 100615985488019) (lf 14362869846) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 2040021) (lf 3260709)) (node (lf 6375596055) (lf 1532087) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 7046897705) (lf 58829174300683) (lf 68727060930605) (lf 10939924496))) (node (node (node (lf 3288604689) (lf 15704342563) (lf 3288604689) (lf 3288604689)) (lf 1466419) (lf 102158438002440724053245970) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 16643981379) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7084382990303170461848) (lf 121510733439179) (lf 3244337)) (node (lf 106113677893785) (lf 614467) (lf 1612345298024710182) (lf 3391851)) (node (lf 32438747488267) (lf 1053962173263995018) (lf 70926084186217) (lf 85772107743256)))) (node (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1695823) (lf 63228563054643)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 14295916693) (lf 8658067569)) (node (node (lf 120409073885339) (lf 126458467762266) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 139103053766869) (lf 3350935)) (node (lf 1482925) (lf 118210990497927) (lf 132506789404841) (lf 3178869))) (node (node (node (lf 5033517067) (lf 10940039198) (lf 5033517067) (lf 5033517067)) (lf 3288719399) (lf 62127843385361) (lf 66528306159669)) (node (node (lf 30238650327059) (lf 12482797626) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 14430036119) (lf 3277079)) (node (node (lf 103914654638235) (lf 133056611369066) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472885) (lf 6376054863) (lf 3342675)) (node (lf 127005338427527) (lf 15638012103) (lf 130307900137643) (lf 3359103))) (node (node (node (lf 3154255879) (lf 11677319203) (lf 3154255879) (lf 3154255879)) (lf 106114751783057) (lf 16174948497) (lf 1135043461982863540)) (node (node (lf 118208171532423) (lf 15705047146) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136297) (lf 1646745) (lf 3211559)) (node (lf 10671579287) (lf 1499295) (lf 133056612294818) (lf 3228003)) (node (lf 15637749927) (lf 120410416455883) (lf 132507057873069) (lf 12886081552))) (node (node (node (lf 97317584773261) (lf 16241680498) (lf 97317584773261) (lf 97317584773261)) (lf 63225475784723) (lf 120410819158163) (lf 14020102025498824900668)) (node (node (lf 32437673631771) (lf 13825253454) (lf 32437673631771) (lf 32437673631771)) (lf 33539064487963) (lf 120960977617098) (lf 3359031)) (node (lf 10805780625) (lf 1679561) (lf 127558852821190) (lf 3539307)) (node (lf 90067113590792198824411146) (lf 6241755211) (lf 13577380161132188991568) (lf 100065759117336))))) (node (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 14027432139) (lf 132507057856689)) (node (node (lf 936845490254913672) (lf 102266258800686) (lf 936845490254913672) (lf 936845490254913672)) (lf 92487031301390908245950482) (lf 133605361344659) (lf 139104664527037)) (node (node (lf 50031738724379) (lf 136353267253326) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272302936090) (lf 120410617757850) (lf 3522871)) (node (lf 352291) (lf 47834058006599) (lf 1908841) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 113260167282716) (lf 22541666230281) (lf 22541666230281)) (lf 11611234445) (lf 114363102478534) (lf 134706483716307)) (node (node (lf 15944596496403) (lf 113261912113206) (lf 15944596496403) (lf 15944596496403)) (lf 7852204085) (lf 16443416725) (lf 3195139)) (node (node (lf 120409073868939) (lf 138553095848026) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860077) (lf 16980353237) (lf 3293509)) (node (lf 56628540153895) (lf 127008023044231) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 13624369291) (lf 10603749406) (lf 13624369291) (lf 13624369291)) (lf 11879702695) (lf 132505178595529) (lf 112434676557187076642734132)) (node (node (lf 47832446984199) (lf 128655343566906) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 14430150809) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 14832771233) (lf 3490135)) (node (lf 8486322024707295297670) (lf 1646729) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 5301854219) (lf 1572899) (lf 5301854219) (lf 5301854219)) (lf 132503030833297) (lf 63228026200147) (lf 13872528070710125199416)) (node (node (lf 7896026205551489900678) (lf 13825065027) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11511308765289616048152) (lf 51133398278171) (lf 3326251)) (node (lf 18144022437905) (lf 12953526449) (lf 1892455) (lf 3457383)) (node (lf 15637881001) (lf 129206375243915) (lf 139104396091565) (lf 9664503824)))) (node (node (node (node (lf 89070240874630) (lf 128653061865496) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 14832771277) (lf 132506990739632)) (node (node (lf 3422740499) (lf 117659421818926) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 1744981) (lf 139104597409980)) (node (node (lf 50031738740763) (lf 126458199326806) (lf 50031738740763) (lf 50031738740763)) (lf 12685107355) (lf 68725718605853) (lf 3391803)) (node (lf 1400995) (lf 56630151012359) (lf 66527500755017) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 126454307012636) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 13960339654) (lf 134156727894226)) (node (node (lf 17044108140563) (lf 126456051843126) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 47834326425623) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 16643981413) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 11658900734476825231388) (lf 16980353181) (lf 3162443)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 1925227) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 10604027934) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688749) (lf 132505178595473) (lf 139104664576213)) (node (node (lf 87421443301511) (lf 138550948364346) (lf 87421443301511) (lf 87421443301511)) (lf 12282388631) (lf 16711868617) (lf 3178789)) (node (lf 2214846487) (lf 1581239) (lf 63229100089443) (lf 3440987)) (node (lf 7046766631) (lf 58829174317131) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 5301985287) (lf 14362001443) (lf 5301985287) (lf 5301985287)) (lf 132504104607889) (lf 63227757748243) (lf 136905641238713)) (node (node (lf 10330428900450345598984) (lf 15704342595) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115288604825) (lf 12765570287955625000986) (lf 3440943)) (node (lf 10805829785) (lf 106115557105825) (lf 1612345848116297798) (lf 3309929)) (node (lf 32438747504683) (lf 129207314768011) (lf 1135037413930401964) (lf 133050571571216)))) (node (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 14832738445) (lf 1990771)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 1745107) (lf 1056863)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 12550824091) (lf 14832853197) (lf 3522875)) (node (lf 1417379) (lf 127007486189767) (lf 108807751488355205353373736) (lf 3473779))) (node (node (node (lf 352267) (lf 136349911810076) (lf 352267) (lf 352267)) (lf 1433647) (lf 62127843434569) (lf 2007157)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021037) (lf 6376087639) (lf 3457359)) (node (lf 127005875314855) (lf 7047094345) (lf 1630362445917274154) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 133051511095326) (lf 918828891648401546) (lf 918828891648401546)) (lf 11215841098488869093392) (lf 16174948553) (lf 139104933028021)) (node (node (lf 118208171532435) (lf 14631305306) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 1745049) (lf 3309861)) (node (lf 10551960966121102983190) (lf 1532079) (lf 133606435250403) (lf 3318163)) (node (lf 11879653543) (lf 58829979607051) (lf 110016824881924623227781164) (lf 95667175669776))) (node (node (node (lf 5436088337) (lf 15704809578) (lf 5436088337) (lf 5436088337)) (lf 32439284441139) (lf 120410953392339) (lf 68727329366077)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 9150418326558640242840) (lf 121510733439131) (lf 3162419)) (node (lf 10805813401) (lf 680003) (lf 128108608643271) (lf 3441003)) (node (lf 58827831894059) (lf 1053962173398212746) (lf 62129722695729) (lf 86871619387416)))) (node (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 5436465223) (lf 1666395641519816786)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 1810645) (lf 8658034801)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 121510733455517) (lf 3547567)) (node (lf 98967590600866) (lf 127007083520135) (lf 136904835915977) (lf 3228021))) (node (node (node (lf 10403029131) (lf 95668115193886) (lf 10403029131) (lf 10403029131)) (lf 3154468903) (lf 14027448525) (lf 68727329415253)) (node (node (lf 47830836371475) (lf 113262180548666) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796967) (lf 118211661586583) (lf 3490073)) (node (node (lf 121508719730829) (lf 136355146301546) (lf 121508719730829) (lf 121508719730829)) (lf 106115557073053) (lf 6376054815) (lf 3359063)) (node (lf 127005875298439) (lf 13490512009) (lf 129758144512202) (lf 3383707))) (node (node (node (lf 3154370577) (lf 11678277678) (lf 3154370577) (lf 3154370577)) (lf 132504104607919) (lf 8855378520966094717072) (lf 1117027414004367540)) (node (node (lf 118209782210711) (lf 16107700336) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136281) (lf 2039961) (lf 3309863)) (node (lf 87971601793174) (lf 1433759) (lf 827491) (lf 3309923)) (node (lf 12416589993) (lf 129206509478091) (lf 139104127639757) (lf 9664225296))) (node (node (node (lf 792721505079361672) (lf 16644333688) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284424723) (lf 133604958691475) (lf 14020102025498824769596)) (node (node (lf 50029859676187) (lf 126457662455886) (lf 50029859676187) (lf 50029859676187)) (lf 33539064422427) (lf 990912328639266970) (lf 3408183)) (node (lf 12953329817) (lf 1745097) (lf 127558852821158) (lf 3178861)) (node (lf 90068884478223274941366282) (lf 7315497035) (lf 13577380161132188991536) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253e3ee82531111 0x10b24a8c3c10705 0xee421649538866 0x253c30149558862) (w 0x256602f87e892af 0x1bba4adc7bf0ec5 0x257e3b2895d8f56 0x10b24b0c10f02ad)) (q (w 0x1eac3d449638886 0x1ea43d5878892cb 0x259e2ab857c8f53 0x1baa268c4d10705) (w 0x162433249698f7e 0x247408788c492d7 0x1aec3de869892db 0x25c63df87a492df))) (q (q (w 0x1e924b9c7bf0f79 0x25ac2b7897592b6 0x1efc38649778b12 0x1c9c3ab86d692f3) (w 0x1d9a4bdc37b032a 0x25fe2ba897d8d6a 0x1e924acc95910a1 0x260634c897392e6)) (q (w 0x25c437e498392d6 0x26161f484fc92e3 0x25424c3c1dd0b59 0x26262178951880e) (w 0x1e1a4c5c407085d 0x11241c1498d8f7e 0x1ae4366498f8886 0x264e0f685c09323)))) (q (q (q (w 0x10ba4cac1ab0481 0x1f1c34c49978866 0x1a6435c87c89333 0xe1421746cd8d9a) (w 0x20fc10488429337 0x3c24383f4933b 0x26264c48430933f 0x3a4abc58912ad)) (q (w 0x10ba14ac191052a 0x1ec437b49a1889a 0x1bde0ca82870d9e 0x19f24d1c2b50cc1) (w 0x269634d86450646 0x269e12885950bfd 0x162433587a90bfd 0xe0a3d4c69b0b96))) (q (q (w 0x26a61dc83ad0882 0x1a3a4d5c2ad052d 0x23924d6c2250452 0x18324d7c8d70a32) (w 0x125c4a849b18bb2 0x26ce28185010a96 0x233a4dac6490c65 0x22ea4dbc8e50662)) (q (w 0x26de4db83430672 0x26e61a98351107d 0x1ed24ddc871001d 0x1e3439b49bd8d76) (w 0x1ce63ac87388e6f 0x2132359c6b30e01 0x46c00749bf8a6e 0x1efc3a549c18232))))) (q (q (q (q (w 0x270e35b87148e97 0x1b144e2c7b90e1d 0x270e4e18752938f 0x3a3a5c74b0f69) (w 0x219400749c990d2 0x272e357872890cb 0x109a4e6c4450705 0x145c4e649cf8742)) (q (w 0x27463e18698939b 0xe0c295843f0a95 0xe0a4e9c4dd09ae 0x140a4eac52b0a4e) (w 0x13424ebc52107ba 0x14644d944d1898e 0x1bc635a86f093b3 0x4ae09680090255))) (q (q (w 0x234c096c43f0705 0x216c29f891893b7 0x212429f88f893bb 0x211429f88d493bf) (w 0x150429e884a93c3 0x48400749df93be 0x1efc37e49e3823e 0x279e13a830493cb)) (q (w 0xb1c4f4c6b70e09 0x254427e49eb8d96 0x1d0a4f6c5190a96 0x27be36387438f56) (w 0x1efc39f49f1896a 0x1b1a4fac7a513e7 0x104434649f78d66 0x218e431800e93f3)))) (q (q (q (w 0x1cd2379c6b90de5 0x14841c147358e86 0x27f63dc87b693f7 0x1b4235bc6b70d95) (w 0x1b2e0ca87090f66 0x27fe45389d31171 0xdea438c871033d 0x220c0cf4a018e42)) (q (w 0x65435786d89107 0x1b6610485c28d5f 0xc14501c9c50dfd 0x19243184a058592) (w 0x28262ab85c0940f 0x1d32505c45713a9 0x283e3a08a0d8f72 0x238a508c69b10b5))) (q (q (w 0xe842174a138d36 0x285e1ca842e942b 0x2866484844b128d 0x152a50dc69f11c5) (w 0x237c1c189d508a2 0x25f43a24a1d91ca 0x1c064ae8700943f 0x257621684090a95)) (q (w 0x288641f853f111d 0x152c21384090705 0x20fa512c43f1447 0x212a513c88d0a82) (w 0x14ec48549bf937e 0x10b24dfc9bf0a7e 0xfac27e4a29887e 0x216429d89249457)))))) (q (q (q (q (q (w 0x28be2c48572945b 0x28c642c8541120d 0x28ce42c853f122d 0x3a51ac85f001d) (w 0x153c429486d90da 0x184a51cc857146f 0x77430949a99352 0xf0c2d54a3b83ae)) (q (w 0x1f1a51ec6110c1e 0xf1430947c78eb2 0x1ad43c54a3f8782 0x89411985c29483) (w 0x291620885f09487 0x1e94523c7bf0ee5 0x292e1d2842e9493 0x293619481f7060d))) (q (q (w 0x1c44527c7ab0f29 0x26364c6877294a3 0x92529c7bf0f21 0x6ac48e4a558746) (w 0x291c3da4a579156 0x1ee437f4a598b66 0x1e4252ec79314b7 0x26342db49bd937a)) (q (w 0x35c007498d8c02 0x1c041614a5f81ba 0x298e3d886a294c3 0x29960ca80010d9e) (w 0x199a533c1f103f2 0x18e442c4a698b0e 0x29b63dc879294d7 0xb12537ca530f49)))) (q (q (q (w 0x19a252ec62114ba 0x1a5c3c886bb0f4a 0xb144b886688f23 0x1a5c3c88623095a) (w 0x1e46535885a895b 0x2535c3cb0b65 0xeba351c6a50d46 0x35400746a58772)) (q (w 0x8421740d581b6 0x29c631c862281b7 0x29ce16389710cd5 0x1a9621886a50859) (w 0x70a53ac7b90dd9 0x7dc44e41c3831a 0x48c2804a77919a 0x29ee223838294f3))) (q (q (w 0x1c5a53ec2810611 0x6ac2ba46b98d72 0x156e0c9855a94ff 0x171a540c9790f69) (w 0x10c2541c045008e 0x18e42564a8587d2 0x2a262c4866a950f 0x1882545c5d90b81)) (q (w 0x18dc3464a8d8c6e 0x18dc18f8690951f 0x2a4e50182c29523 0x189254ac5d90d19) (w 0x14744fd4a978502 0x197a54cc4fd13f7 0x29d43c94a9b8942 0x187c2e48a8e8f27))))) (q (q (q (q (w 0x2a7631b869094eb 0xc0a54fc1250a01 0x1e343bc4aa19406 0x1a32552c7131547) (w 0xc12553c693056e 0x7dc2db4aa98502 0x16dc55283069557 0x2abe3dc8774955b)) (q (w 0x111c2174ab18dfe 0x33c065800e9567 0x33e2e486928197 0x1eac3bb4ab5863e) (w 0x1ae418147958f2a 0x2ae62cd860c956f 0x1a4a55dc1ab0585 0x6ac5304abd894a))) (q (q (w 0x2afe31b866894c3 0x2732397c7b10e5d 0xfa428349cd8a2a 0x2b0e19986909583) (w 0xb1a562c6971511 0x172c3404ac78342 0x28c09089c89593 0xe0a565c4fd0a06)) (q (w 0x2b3628a851712aa 0xfa44f080231596 0x14dc46b853d11a6 0x234c1f4843111aa) (w 0x235429b88d70a7a 0x2b4621888d2959f 0x140a569c8d50a7a 0x8c4f18acd959a)))) (q (q (q (w 0x234c29b88d713c2 0x21a456988d50a7a 0x2b5e16f88e295ab 0xca42e4869311c9) (w 0x2b6618385b7063e 0x236c32a895711c5 0x1534472857d0d1a 0x16e42e485cb0b0e)) (q (w 0x1e1c3ba86010c06 0x1bac37686bb0d62 0x237c28a894f0482 0x113422581f70706) (w 0x22ec4448433088a 0x8c1ac835f085e 0x23744f081a10d2e 0x2b541ee83cb159e))) (q (q (w 0x14f4469853711ae 0xe5c2be46eb91aa 0x267c23e855d0706 0x1dd61f5800f07ba) (w 0x11144abc397085d 0x140428a8383133f 0x7040e381dd0eea 0x278c1ee835d06be)) (q (w 0x2b3c4f088690dd6 0x235c29e88d315aa 0xe0a375c8d50a6e 0x13041ca87758986) (w 0xf740078483159f 0x211429d88d707d6 0x14ec1f588d695ab 0x37c06c88451392))))))) (q (q (q (q (q (q (w 0x2b6c1ae8ad495b7 0x211256ac6eb10d2 0x234c56dc54106ba 0xe0a56acad515bb) (w 0x13245678adf892e 0x2b6c21788d295c3 0x8c260849712a2 0x2b563758ad5003e)) (q (w 0x1f72571c0230862 0x2b8c56e4ae580c6 0x2b8e240850695bb 0x1d92573c5cb0c01) (w 0x11144ed4ae98f56 0x145c2814aeb91a6 0x2bbe575842c95db 0xe0a578c8d308ee))) (q (q (w 0x28ac28b8429072a 0x2bd628b838295e7 0x13f257bc51509f9 0x3645678af98a2e) (w 0x2bce57b8af3001e 0x2bc45798af715d5 0xd74422853b11ae 0x2b5456e8adb11a6)) (q (w 0x208a56ac6eb10d2 0xd7c0e34adb8652 0x2bc62618aea95bb 0x1302579c41d0dd6) (w 0xe0a57dc01f0046 0x103c1e08afd893e 0x2bec4f1850695ff 0x10b2580c8d7108a)))) (q (q (q (w 0x14e45804af395e6 0x21a457988d30a82 0x130c3754af38dd6 0x2c0457788d29603) (w 0x2c1626483829607 0x18e418f869111c9 0x1c3c33483050c6e 0x1bfc35d86b10f4a)) (q (w 0x22ec14082c30dfa 0x145c28180f70246 0x2004471838305be 0x1a5c26684cb0992) (w 0x2c0456a88a30342 0x12044708541108a 0x2bcc581853911ae 0xf743ba46b18dd6))) (q (q (w 0x211429d88d70dfb 0xe841ca81c706be 0x1ac456a86eb10d2 0x1514280470f8046) (w 0x27241f2838295e7 0xe6c579848308ee 0x278c0af835f038e 0x14020e3c8690046)) (q (w 0xe6c579c3830a2a 0x12fc52f83e515ba 0x211446b89e3038e 0x1c3c46985410a72) (w 0x1ac456a86eb10d2 0x1bf446941c78046 0x130406b88450a82 0x71c35886eb0906))))) (q (q (q (q (w 0x1c3e578842e8dfb 0x1bf446b853911a6 0x21a400781c70dd6 0x1baa37ec6eb0992) (w 0x18c4444ad58992 0x1bac20e870e95bb 0xf943ba41c7838e 0x2b54375853911ae)) (q (w 0x234a37ec6b10dfa 0x1f7237ec6fd038e 0x57c0b8835f15ba 0x1bac57d84fb0e1f) (w 0x211437e801f0d62 0x234c29c88d70a82 0x18c46941c7838e 0x23942e5898c8d63))) (q (q (w 0x253c2f683490d26 0xcc46f81990336 0x9421984450896 0x7dc0e38697085e) (w 0x1bae45d88dd1112 0x1bf6386877315b1 0x183430881e30b55 0x17242e588df0e1b)) (q (w 0x1c4c35a87790b6e 0x27823b9c329060e 0x1dd6567854b02b6 0x1dd24c6c4a10705) (w 0xf1c1c14ad5884a 0x278c0128ad98942 0x1a4456a84c113c2 0x1ad43898307063e)))) (q (q (q (w 0xfd43bc84fb09f2 0x172420585b707e6 0x3dc1e581c710d2 0x2782580c8dd008e) (w 0x2b64570802513c6 0x71c43483f307ea 0x130446a4ad9808e 0x235c09785370146)) (q (w 0x13e456c868c9607 0x235429e88d307ba 0x11c58184fb0982 0x13ec27c8ad495b3) (w 0x2b5602383f307ea 0x4ac581c15b0a95 0x101c2048b0787ba 0x8ac30a88de9613))) (q (q (w 0xd2446d896b0b0e 0xe9c47187a50cca 0x132c35d8637056e 0x1bf4346869313c6) (w 0x150429e884511aa 0x101c58488d307ee 0x2c0456c8ad50812 0xf2c434869711ba)) (q (w 0x208c45d804701ee 0x234c29c88d695ab 0x2c1256cc3df07c6 0x14f446a8b018986) (w 0x2b8446a4b0591a6 0x2c141f488d70a6e 0x2b844f04ad995b2 0x2b6402383f306be)))))) (q (q (q (q (q (w 0xf741af812a960b 0x2c261af88448257 0x2c1409588d30a82 0x237456a81f71112) (w 0x2112095c8bb15b2 0x102446985411606 0x10242038b07080e 0x237c225877495ab)) (q (w 0x1ad43bc85b70b96 0x22240fb83070e26 0xfd458284fb09f2 0x23941948ad507e6) (w 0x3dc1e588230256 0x22ec56c88dd008e 0x13e61d184c08257 0x13ec08b89c113c2))) (q (q (w 0x5b42a546b590d2 0x101c3bcc8450eeb 0x235c1fa853b0812 0x21142a088d295ab) (w 0x11c56a81170d6a 0x48c42246b595b2 0x11c46983f70a82 0x278427c89c887ef)) (q (w 0x11c27d8123024a 0x14ec1ac884495ab 0x4ac1fb8ad511ae 0x2112095cad90d6a) (w 0xfde09585410e1e 0xe0c4e483c714a9 0xf741f584770906 0x13041dd8af28d6b)))) (q (q (q (w 0xf7409581c70d6a 0x9020e3c3f711a6 0x112c30846b58e02 0x1c3e26d83828e03) (w 0x2bac375847d001d 0xfac1e58869084a 0x5bc1f485450a02 0xd641af816d02e2)) (q (w 0xfdc46983dd02be 0x1bae09581c713c2 0x125c52ac3bb0705 0x151428086eb085e) (w 0xf740e389e102be 0x71e1fb88d30256 0x1aec34687a5157d 0x1dcc37e82df11ca))) (q (q (w 0x132c1d081f711c6 0xf7c083842f11ba 0x200420484070816 0x22ec44488a31046) (w 0xd740b6816f15c2 0x13240af835906be 0x14dc29d88d5108a 0xfdc46981c711ae)) (q (w 0x4ae1e586970256 0x2b720e3ca5b0e99 0x15043ee884506be 0x188a1fbcaeb08a6) (w 0x1aee31c866914de 0x2114095815b0a05 0x10a42a588d30a82 0x22ea1fbc12b07ee))))) (q (q (q (q (w 0xfdc58046eb83ee 0x4ac56984c108ee 0x234c095843087ef 0xfde1fb88d70a72) (w 0xf0437ec4990705 0x10a41fb840f0982 0x2c023b9c12b11a6 0x14e446b8a5b8a2e)) (q (w 0x10a23b9c3f70ee6 0x234c46b851515d6 0x1dcc46a853d0a6e 0x10b21fbc12b07ee) (w 0x4ac27e47738256 0x2b4e1fb88d70972 0x1dcc469853d11aa 0x2b6628a8af495ab))) (q (q (w 0x23544f1839d15aa 0x234c2a0853d108a 0x235c1fb88690ee6 0xe0c1dd83f693c7) (w 0x234a1fbc5150a2e 0xfdc46b4ad5885a 0x4ac46b89e30a06 0x14e43b988d287ef)) (q (w 0x1dce57883f787ee 0x235c4f1c49709f9 0x2bac3b988d50a6e 0x2b4a095c3f70256) (w 0x4ac29e88d50a72 0x2372095c3f715fe 0xb121fbc8db0a9e 0xf7421447739406)))) (q (q (q (w 0x130c58089db15a7 0x26c4e480210992 0x21142a0850111a6 0x296c095886914be) (w 0x2b7652d850093b7 0x276c56e804709f9 0x29d42d949db94b6 0x276c25d812a94eb)) (q (w 0x2bd6023842c93b7 0x10a2581c2ad05e9 0x234c25e8b0107c2 0x211429c886914be) (w 0x4ac4ed88d70a76 0x12f61af888887c3 0x235c29c8af107c1 0x5744f043e193b6))) (q (q (w 0x1a020aec12b07c2 0x16da4edc69714b2 0xeec2174a599546 0x14541c18aeb14bf) (w 0x140429e88d307ba 0x235429b88d702ba 0x125c575415d87c2 0x27c0728021085e)) (q (w 0xfac06a80cb02ba 0x14dc46b853d11a6 0xf844f0886911aa 0x8456840cb8256) (w 0x14dc06588d71596 0xf844f088d50a7a 0x145457740d58256 0x234c29b88d701aa)))))))) (q (q (q (q (q (q (q (w 0x32c1f088d50a7a 0x356222812c8197 0x1dca095c44b084d 0x1c820aeca7d0502) (w 0xf861bd800114c6 0x1dce13b827f14c9 0x2022434c4570705 0x138a4f0c8050a72)) (q (w 0x19ca531c37d0702 0xf042a54a7d8b0e 0x2b4618f86929597 0x223a577c4a10d19) (w 0xc12578c88d0a7a 0x1ad41644b058d72 0x223c29b88908d6b 0x201c29b8808960f))) (q (q (w 0xb601683829617 0x18ba586c3bb0755 0x11ec2808b0f894a 0x2c4e1f484269623) (w 0x1a4258ac51b0a01 0xeec2604b178a32 0x2c6e02f87d89633 0x10242804b1d910a)) (q (w 0xc4c0944b1f8a0e 0x2dc0ab4b218142 0x1ee43624b238a7e 0x604229854a964b) (w 0x1a644b98668964f 0x1f02595c6391653 0x71c1624b2d941a 0x71e235828109de)))) (q (q (q (w 0xf361e683d307c1 0x2cbe1e183b90b05 0xfca598c5570c5d 0x2cce28084fd008e) (w 0x189259ac4150bdd 0x183a59bc5b90602 0x172c2d94b3984d6 0x741df80309677)) (q (w 0x2cfe2cc8612967b 0x25843a6cb250e99 0xf82592c10f09e2 0x1a621f0c46d08c6) (w 0x2d063c687c58f8a 0x135c1c14b438ece 0x13543874b4589ba 0x21a62288868968f))) (q (q (w 0x2d261e880ff09e1 0x184c306822f1669 0x2d3607e81569697 0x2d3e3e681650fe9) (w 0x10b25a8c3a10981 0x1c743994b538796 0x2d5600083db0d5a 0xf7c5abc5df0b7d)) (q (w 0x2d6e148863096b3 0x27a616289e90e8d 0x227a4fbc9f70589 0x1a7c34d88990bb2) (w 0x27c64f8815696bb 0x16742bf4b5f818a 0x20725b1c1b716c3 0x19f4287831f028a))))) (q (q (q (q (w 0x1f1c3a34b658cf6 0x2d9e25a87c78d32 0x1a625b4c6cd12c1 0x1ee43e04b6b8f82) (w 0x2db634c87c18f6e 0x1ca41bd4b6f8cf6 0x2dc63da867c8e53 0x67c2f881b916c1)) (q (w 0x2d86011857e8373 0x15ba366c6cd02ad 0x22642c48b439686 0x1e1c4a985fc96e7) (w 0x274a3b1c7630f7e 0x112c216495382fe 0x2dde1c08b0096eb 0x2de65bb83af0861))) (q (q (w 0x2d9a5bdc7590e8d 0x26e44444b7d818a 0x1a643e0868096ff 0x83610682948f83) (w 0x14e44428b7d16fd 0x2e0644a888d071a 0x22525c1c34f1111 0x2e0c5c04b7396e6)) (q (w 0x22445bc84c3111e 0xa5c004820e96f3 0x2e1e030883e970b 0x5f40b78b898fae) (w 0x2e3635c87c89717 0x1a025c7c6990612 0x221c19483051502 0x9d4050800f024e)))) (q (q (q (w 0x217c4e0881d01ee 0x1474252889f0c66 0x2de428384fd0a12 0x260c44c41278b92) (w 0x2de61ac883e9383 0x16ec5c8c4a10c5d 0x1c1a093c1271727 0xb143e487078e3e)) (q (w 0x2ec16f8b958d32 0x2e66194881c972f 0x17f25cdc44b085d 0xca43e04b9d8866) (w 0x2e861a68888973f 0x112c2f8819d052e 0x2e8e002885f085a 0x2e025d2c4d51139))) (q (q (w 0x2e0c25086331746 0x2ddc44786750702 0x2c125c0c1271122 0x1a6441f87c9021e) (w 0xabc443829706ba 0x2754348831f0616 0x14582c27510be 0x2c1c093864f0c66)) (q (w 0x22445c0889f16ee 0xca418241279726 0x2e4c57b812696ef 0xc6e18d820e824f) (w 0xb2257bc1610a95 0x155c5c84b818e0e 0x2d745d24127824e 0x5cc4444127824e)))))) (q (q (q (q (q (w 0x2df45d1c83f1727 0x223c1c68b83110a 0x226434e84cb0a96 0x1f5a5d2c539112a) (w 0x17f421c8889164e 0x1a643de87bf0f0e 0x2e9444e8589174f 0x227c44a88990d3a)) (q (w 0x1044216888d0a72 0x102c2ef85db082a 0x2e962e481270706 0x2d9a5d4c10f171d) (w 0x2d9e26f87fb016e 0x224218dc0450635 0x10542058ba509fa 0x2e125d2c1270706))) (q (q (w 0x15fc01181b7041a 0x67c33085a10afa 0x18bc31a85c70566 0x177c2f18ba50aae) (w 0x217c09383830816 0x1e2e5a0878a824f 0x10bc4464b418bfa 0x2e960628156970b)) (q (w 0xe345d5c7c70961 0x10b44468af1175b 0x177c208889f0d3a 0x118444c8b470816) (w 0x225409384cb111e 0x2ec62ed8b46975f 0x14e45d34baf975e 0x1204448842d111a)))) (q (q (q (w 0x2e9e44a88990b12 0xdec3ad87b10e41 0x15bc21b86430aaa 0x1e943b485fd12d6) (w 0x1d1c3df87590f0e 0xe342c484b10e7e 0x223c216888d15e2 0x1054208889f174e)) (q (w 0x222c1fc840b0bbe 0x16bc30b889310ba 0x2d7409384610b92 0x22545d7889d1132) (w 0x2b7a390c12715be 0x49c390873f8bb6 0x1d1e2c4856e8e43 0x67a5d3c7430965))) (q (q (w 0x126c32683830bc6 0x16840db857e975f 0x193414586309767 0x2ede2ef8ade976b) (w 0x178c2e3831b0a05 0x11ec1c1840b082a 0x10b41d5431b8aae 0x102c20880050afa)) (q (w 0x2ebc1c184890b42 0x1c842ab885f0936 0x2ebe09384cb09ca 0x2945dcc4970911) (w 0x155c2728baf0c62 0x2ebe09384cb0e42 0x140c0228319041d 0x102c20a85e30b8e))))) (q (q (q (q (w 0x2ebc448847b0706 0x1c842ab812710be 0x1c8e391837a975f 0x8c00783ed0755) (w 0x16b42e3857d0afe 0xeaa5ddc1990452 0x15f45dec57f0046 0x16125e0c587177f)) (q (w 0x261c2c24bc3874a 0x18dc5b249878afa 0x29404c889f0c62 0x177c20a84190146) (w 0x49c2e483830912 0x2d9627287210aae 0x12c25e2c4b9024d 0x1ede3db87b90e82))) (q (q (w 0xe14093846116ca 0x2f142728b07111e 0x2ebc3908557130e 0x18c458285f096cb) (w 0xe0423f849b1776 0x2c1c093885f16ca 0x155c4c38bc509ca 0x2d82582cbaf0e42)) (q (w 0x1140cd800f0b5a 0x18c42e385030cc2 0xc6c20585df082a 0x224423d84870706) (w 0x217c5d78987160a 0xc6e3908557024e 0xc6a390c3ed0859 0x226218dc1270e7e)))) (q (q (q (w 0x2edc44f869d1762 0x49c18d8b5d113a 0xb7c0bf87fa824f 0x2dfa18dc8851112) (w 0x1a3239fc309021e 0xf2c2e14b058c92 0xf7c2164b5d83da 0xc225b2c0d516c3)) (q (w 0x27545824baf821e 0xe0a5d8c69d113e 0x2d9c5bf4b6596ca 0x22645d88895071a) (w 0x2d944468af1024e 0x2be25b3c4cb111e 0x2ede4488af987c6 0x2e225ddc1dd0b51))) (q (q (w 0xa2c3194bc582da 0xe142154bc78c9a 0x12d405b87fa8857 0x43c2784bc989be) (w 0x1c9e393837a9797 0x28a25e6c53b0d31 0x25cc3354bcf87be 0x18ba4b9c2df179a)) (q (w 0x25ac2b786370a9a 0x1efc3d587a50eca 0x162434f87bd0f86 0x18d4159866097a3) (w 0x2f4434c4bd38c5e 0x225444c889d0d3e 0xdec4e586e097a3 0x15c432182e30362))))))) (q (q (q (q (q (q (w 0x1e943b2896b0cd6 0x1ef43e187bf0f56 0x222c41f8973179a 0x162434f889310ba) (w 0x19d45e9854d113a 0x1eae4c0866a8ecb 0x37c44287bd85be 0xe241c784c10eca)) (q (w 0x1a7c29c8bd1070a 0x225444c889d0b12 0x223426687fb176e 0x2d9c1c183f9179e) (w 0x22341c68b4281bf 0x162434f853716ca 0x153444a8899113a 0x223c5b3867517a6))) (q (q (w 0x37e1c18bb701be 0x223429c89810cc9 0x27543468637179e 0x162434f8383024e) (w 0x225444c8b67113a 0x2a621c7c0df113e 0xe3c448476587c6 0xe0c06f889f0eca)) (q (w 0xf7c220842c81bf 0x15d40e78596871f 0x88c10747658ade 0x16fc2e0831507ce) (w 0x2f244dc47bf8c6a 0x1d9c3c687451112 0xe343df854d0ade 0x18442c384cb111e)))) (q (q (q (w 0x223429c84510c1a 0x2254093885f071e 0x1c323b3c0df0706 0x49c3b387bf88a2) (w 0x18423b3c0df0706 0x114207820f0446 0x217c58f84fd0632 0x1d9c44883e30b86)) (q (w 0x37e093838301be 0x1d9e44383551109 0x221a3e1c26f0fad 0x9d40f683150e7e) (w 0x1d4e3ac87528e7f 0x272e06f8381168d 0x1a625a1cb79110d 0x3141624b67971a))) (q (q (w 0x27064e08894971b 0x37a5dbc4a101bd 0x2e0c4424bc98986 0x135c3fd8b83972e) (w 0x2f24447863304ea 0x37c4e5889d176e 0x3fc0838b429793 0x2d9e5b383049687)) (q (w 0x83c1ae819d052d 0xc5402280a10252 0xfa428f85c30a0e 0x14743464bcd930a) (w 0x2f562618af097a3 0x2f545e684c3160d 0x217c5db86331792 0xfc25dbc0df024e))))) (q (q (q (q (w 0x2f262e085bf0092 0x1a325e6c5151309 0x2f5e3278bd58a4e 0x22125ecc69b113e) (w 0xf2c2df4bdb818a 0x22745ec8bb697bb 0x37e09380df1396 0x272e34c8b2d09dd)) (q (w 0x1a32596c49f0a95 0xe342114bb793aa 0x2e2e5c584e297b3 0x2f7e1888225041d) (w 0x2f86265866d177d 0x10241ef869317a6 0x2f7c3178b910706 0x155c31a85bf0092))) (q (q (w 0x217c09380df1412 0x217e2cc860c81bf 0x22725c3c123170d 0x1cfa5c8cbb10d3e) (w 0x1a643e4871f0e2e 0x15660c985588e2f 0x15720e0c18d0381 0x64414d455d8326)) (q (w 0x83e0c7820e8537 0x712108c18f0421 0x64414c41c5831a 0xa5e0c882968533) (w 0x2f7a39fc1911355 0x61c0ff49ab8322 0x25ae34f896a83ff 0xf621edc37507b5)))) (q (q (q (w 0x61c10043d986ea 0x165e2b085968403 0xa22323c5650c8d 0x62414342898312) (w 0x6c60c281b0850f 0x11ca2ebc5630bad 0xddc23a447386ee 0x7f60c381fc88eb)) (q (w 0xe4a0d9c1850365 0x62c2a9439386e6 0x15460c585508aa7 0x25822aac18b0aa9) (w 0x1a7c4d349618a76 0x25de34f8976934f 0x2d5237bc1890ded 0x61c5334b5586ea))) (q (q (w 0xf361ba83cc94cf 0x28921f0c37707c1 0x1c0dc4bb186fa 0x2f7e0b389608373) (w 0x2355c6ab0001 0x1a9c00046ad8d5a 0x635480008d4f 0x652354c6cf0329)) (q (w 0x1b4c0ca46cf8da2 0x1b4e36a81948da3 0x8820cac6d70329 0x1bec15542218dd2) (w 0xdee392837a8557 0x1a8234cc7c90d31 0x1ee415546a18f96 0x8863c682208557)))))) (q (q (q (q (q (w 0x1b0235fc7590d7d 0x1c7c36146c18eb2 0x1b563d8875a8d87 0x1b8a36bc7b10db5) (w 0x1ecc35346db8f62 0x1b3e3d986ce8d4f 0x1e7a371c7a30eb9 0x1e8c00046e98f46)) (q (w 0x1b463d186d08003 0x1b4a37dc7a30e45 0x1e141bd46d38f0a 0x1c7e3ab873a86f7) (w 0x1c9a355c7570d55 0x1c7437047238eae 0x1b9e38e86e68dc3 0x3a356c71d0d59))) (q (q (w 0x64c007418d831a 0x63e0c7800e8327 0x3a0c8c191001d 0x20f40074197832e) (w 0x1c96439800e8e3b 0x3a393c87d001d 0x21fc007473b90f6 0x1d6643b800e8eaf)) (q (w 0x67a007c7d5001d 0x2c0cf4007800e 0x36006819e8017 0x15420cfc3790aa5) (w 0xde42aa455186f2 0x67e2af819e8aa7 0x154a2a8c55f0aa1 0x14fc5d245538abe)))) (q (q (q (w 0x1d6e29d8b248aab 0x71a3aec53f16f9 0x287c2b741c78a6e 0x1e3656f80de8f0b) (w 0x1e7e06f84611755 0xd9c13282bb0019 0x2e4444c888906c6 0x183430881e30cda)) (q (w 0x2e4444c84510e1a 0x294446838d0f3e 0x223c2448b650132 0x225406f8127160e) (w 0x17023cfc78d0702 0x37c093862d0e2e 0x1c5e5a189ca8c5b 0x1e8e284852d103a))) (q (q (w 0xb5c16f82d51109 0x1ec62b8866b0342 0x1ec42c487bf1131 0x1fec4e88ae912ca) (w 0x132c26684bb113a 0x49c318854d112a 0x18b631680df0f1a 0x132c38689c11139)) (q (w 0x18dc31385bf080e 0x18b406f878d024e 0x14e45e7888c8c4f 0x2222313c78d0c4e) (w 0x132c386462d86d6 0x189c5c8889908a2 0x22443c681270f3e 0x1e7e0308b7e8c4f))))) (q (q (q (q (w 0x106c22987b18fae 0x11418c820f044e 0xf8c2e185170a06 0x49c3138b65111a) (w 0xa5a18cc78d0702 0x16140ce8627837e 0xc5424483a7041e 0x22323c6c0a50322)) (q (w 0x18b430847b39716 0x2f843d984b9130e 0x1242a5878d0c62 0x10241ef84070702) (w 0x37c5048adf07c6 0xc6409385570b7e 0x6441d384888633 0xf445ec478d814a))) (q (q (w 0x172c5db889e8f67 0x225c2c485fd0b92 0x1ecc44647b98632 0x6642d586128f93) (w 0x1c343e5c5ef045e 0x20f60838b768fab 0x21ce18c85590c5d 0x1a4243bc3830942)) (q (w 0x227c444887b86ca 0x125c43b487d8d36 0x1c0c848778706 0x43c591487f8016) (w 0x5dc0b687fb107e 0x1ee444c4a1f82c2 0x14b42a5843308a2 0x29044e2883d103a)))) (q (q (q (w 0x2de23dcc7c516d6 0x2b7e16f8b95016a 0xe0429c8a251119 0x2b7c4424a259122) (w 0x152a56fc2750522 0x14ac5db8b258822 0x2b7c44387b9113e 0x12e426687fb144a)) (q (w 0x29424482751122 0x102421647b98702 0x2e5405a8ba295bf 0x22325bbc8850636) (w 0x13cc1e583d10852 0x221c5d18b79821e 0x26643a98b770522 0x14e45c24b7784ea))) (q (q (w 0x13342a487fb16ee 0x29424487b90972 0xc6444b85590c62 0x225444888770702) (w 0x20fa3dcc87308c2 0x12c40b7838516f2 0x22725bbc88f09c6 0x10fc3e447b98f72)) (q (w 0x14b450f854b0866 0x1adc4e2883d103a 0x1f144cc8b6b0e6e 0x122405286308f93) (w 0x21cc5bec4cb143f 0x21dc1c085590f72 0x105430847b98632 0x2dfe2f28bb690e7))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c34f889f1132 0x2e2e030888c970b 0x2df444e4ba58fae 0x15643dc862f170a) (w 0x1ee618c88770702 0x1eec5bec9650cc9 0xca42c4867f0f77 0x103c5a5881d1132)) (q (w 0x2e1644f85090a5a 0x10fc4e085391119 0x14ec5d14bcf88a2 0x1c325ecc8911382) (w 0x152c5ec8be18bca 0x15645e9852b179e 0x18dc18c88770702 0x2f6644887b9113a))) (q (q (w 0x163e2c7859112f5 0x6541eb85d10b65 0x15b41c5872307c2 0x118c0e682d9035e) (w 0x12cc5ca82c9096a 0x1c1c14888850176 0x1a644438aaf16f6 0x1fec3e48b6b1332)) (q (w 0x132c26f888f160e 0x222c449863504ea 0xfe444a855910ba 0xc6444b889110ee) (w 0x1ee45ec8649113e 0x15b65cc867e8717 0x221a3e4c5090a5a 0x66c2d58ba1170a)))) (q (q (q (w 0xc641c089d50cc2 0x2e1644a889d0c6e 0x18025ccc0611371 0xbfc2db478b8f16) (w 0x19a429d898097b3 0xd541ac831b107e 0x22745e78b850a96 0x21dc44887b90c6e)) (q (w 0x2c1c25c8a249303 0x227c3e487b512de 0x20fa3e4c54513aa 0x12e45bc8a2586ba) (w 0x2dec3348b770636 0x2dac4cc87a5141a 0x2dde44e846112de 0x2c1c44684b9085d))) (q (q (w 0x1f242a58b770a72 0x22745e78981110e 0x225c44888770702 0x1ee41c586370632) (w 0x20fc1ae88848f93 0x2dde05b80bb1303 0x1fec4cc8b7b0966 0x137c4478b0716f3)) (q (w 0xe2c23087c90996 0x22642f287be8717 0x227434d869f113e 0x5cc5c447c990ee) (w 0x13c42d88682970b 0x271450689fd060e 0x11443368b4a8d07 0x2f8e44f869d1132))))) (q (q (q (q (w 0x143c19486830d89 0x1fec40e810f1646 0x5cc0bf817b107e 0x132c2a5888f02c2) (w 0x11441a6888717c6 0x227c34e88991112 0xc6444b87c90c92 0x1a0e34b863710ee)) (q (w 0x1be25c4c1811711 0x1a0c1c54be38d56 0x4a21c5c8910f72 0x1a4c189813d1726) (w 0x1a0e31a80a117a6 0x266435b8b231745 0x223c57887fb0f73 0x58434184cb09be))) (q (q (w 0xf7420584070a96 0x2c7c27e80f707ca 0x1a0e28b83810ab2 0x12ca5d1c3e50a05) (w 0xc124fac66913ea 0xf742164be581fa 0x10fc5d6888c97cf 0xe34569888c975b)) (q (w 0x1f1c569c4b1070a 0x10fc5f34bad975a 0x223c5d68af117d3 0x225434184610902) (w 0x1a0e43b838b0632 0x2e4444c47c98f92 0x1a5d6c41108a2 0x222430a826504d6)))) (q (q (q (w 0x102c0c88b911132 0x284326866d07ca 0x2c7c317863509fa 0x140c1ee888c97d7) (w 0x20fc59180f700c2 0x222459381730fae 0x2eb42a581610a2e 0x2b4c3a489910a2e)) (q (w 0x223c3fd8beb08c2 0x1f245d684cb09be 0x156444a86830d2e 0x21dc1c585170632) (w 0x1a0e07f85548717 0x18d23e4c499161d 0x227243bc6310936 0x193c325889f0d36))) (q (q (w 0x1d4c5a184f095a7 0x2212587c3d11332 0x15dc2174b43869e 0x1fec5c1889c97d7) (w 0x130c26b8b47111e 0xe0c250863304ea 0x184c11785ee9707 0xd944444bed8c1a)) (q (w 0x8cc2f64bef8a96 0x2f545f9c69117e3 0xe0c24b8b8297ab 0x2fd61a988889707) (w 0x2e0c5fbc4c31442 0x1d2c2784b838706 0xca428781070d02 0xe142a6898697f3)))))) (q (q (q (q (q (w 0x2f062a68bc097f7 0x2ff60cf86ad0ec1 0x114c5ffc1790a95 0x2e844434c018a5a) (w 0x30161e88c0397f2 0x301440e8c010f61 0x225c44c85cb1706 0x5ec44447b18632)) (q (w 0x152c601881d180b 0x10fc51483cb0812 0x172c5c187b1111a 0x1ec618c88971132) (w 0x9bc3eb81650d99 0x10542968611103a 0x221c2a580c5021e 0xd3c1a6817f110a))) (q (q (w 0x223c41f888908a2 0x2e0c1c084e317ea 0x2d2c316854a97eb 0xc645fa85990c26) (w 0x2e0c228838b0cea 0x2f7c3e1861297eb 0x26644b986b70b0e 0xdac30847c3816a)) (q (w 0x22143e1888692e7 0x11444dc834f069a 0x133444e87fb1112 0x2e0c3d88bf50996) (w 0x340038a348f63 0x118431947c38016 0x19c1c383e097bf 0x2b40af4bf580da)))) (q (q (q (w 0xf8427984b301ee 0x5402d8387107e 0x1ce45bd842300c2 0x2dac4cc83d1141a) (w 0x10fc2a487d7111a 0x2174449843308a6 0x222202dc89707f2 0x16c2a58c0382fe)) (q (w 0x14ac18c838109c6 0x1ec444f888f1706 0x1a442088bee80b7 0x14ac02d8649160a) (w 0x16e5c187b1113e 0x28925f7c2df1651 0x1fec5f7888500c2 0x2edc4468637099a))) (q (q (w 0x114c208843f0fae 0x1ec444f805b113a 0xd943494a259706 0x1f5c5c589cf0816) (w 0x152c0b98b27107e 0xe2c51288890a56 0x16c5c187b1113e 0x2c8a02dc05b0996)) (q (w 0x1fec40e87b181fe 0x28960b0817f02f6 0x225c44c85cb0f81 0x301e2cc8b4a8f83) (w 0x1a4a5d3cba70d8d 0x165437b4c098666 0x1994160808f053e 0x25bc3d284b31652))))) (q (q (q (q (w 0x2f6a160c99916f6 0x12cc37bc9b9069e 0xc125edc99916f6 0x1a4c31b831f0582) (w 0x172c2e7889f176e 0x25bc4e287870c02 0x253c5c3888716d6 0x225c30b889317b6)) (q (w 0x16c44885170632 0xb0607b87d71706 0x223a3c5c5cb0f15 0x223423084810582) (w 0x10fc27e85031132 0x114c203841108a2 0x16c44885170866 0x2e2a160c89d1706))) (q (q (w 0x138c24084fd07ba 0x5cc0bf87d7107e 0x145c2a58381164e 0x16741158270970f) (w 0x179430686110d26 0x2e2e5f38b8a9817 0x16c4488b871111 0x2f6a160c2c11706)) (q (w 0x145c20384fd08c2 0x5cc5c5883e970f 0x2c9c3eb8b870a96 0x11842804b878a2e) (w 0x22225edc0f71717 0x101c27e4b87970e 0x132c5c3888e981b 0x2e0c02d88910582)))) (q (q (q (w 0x223421f8a1480b7 0xb064488b070a72 0x10fc27e848115e1 0x2bc2583c517080e) (w 0xe9c2604af197ce 0x47c51a80dd170f 0x13f41f283dd144e 0x2c1c5788481163e)) (q (w 0x2e0c02d82c10a2e 0x11745d2405b8716 0x222444c89b90896 0x21f42a542c18d3e) (w 0x2b4c26a889d0582 0xb0602d8383093e 0x226434d8c071139 0x10544ea8b91113e))) (q (q (w 0xb045d6838b0632 0x17944b9431980b6 0x1a7c44f88891132 0x192443d487d8d36) (w 0x227434e889f1112 0x2eb418c854b10fa 0x184a4b9c05b0582 0x25cc44c85990c5a)) (q (w 0xe2c2a5887d113a 0xc6402d82c1175a 0xb06235871680b7 0x117418ccb990fad) (w 0x11c623883cc8c5b 0x13ba38bcb6d0cfd 0x2ec4fa474b8e96 0x2c8c3a684ee90fb))))))) (q (q (q (q (q (q (w 0x5fc41f87fb01fe 0x19fa4b9c16102e6 0x1d2e19481070e96 0x10ba4fac4390fad) (w 0x2b4e0018a35875e 0x2c1e2168af187ea 0x19fc41e861b09dd 0x1ed44e28a0d1707)) (q (w 0x41c194896f16d6 0x2e6630d867e9723 0x171c5d2c2290be1 0x20fa603c5bf175b) (w 0x2e9a607c173144a 0x20fc2358a25016e 0x28960bf87fb02e6 0xb7c5d3c28113d1))) (q (q (w 0x1bdc44288870966 0x1fec444834f069a 0x130c447846b09ae 0x227402d889b0706) (w 0x21f616f887c9823 0x19921c3c3870799 0x2e225e0c61f1782 0x2dc2594b8982e6)) (q (w 0x16cc55187449827 0xf441c6854f0962 0x292459d4c1588d6 0x292631c854f12d6) (w 0x2a12091c1230a05 0x13ec2164a85870a 0xb1430d8668982f 0x2d0a18dc8850636)))) (q (q (q (w 0x306631c8b4397de 0x85401b801514c9 0x108c2ca828504f6 0x17f43008305060e) (w 0x26643c386b90e72 0x1724443896f0d32 0x2c5c346831f0666 0x222c4498c19113e)) (q (w 0x152a142c89910ba 0x223444482850866 0x140407b84fd0796 0x30760b38b229837) (w 0x1f5c60e8353107d 0x22244c8854b089a 0x140407b8c1b0d32 0x6044fa82849837))) (q (q (w 0x13f41e5888d1112 0x306c44c850101ee 0x306c0b087b8850b 0x152a3dcc50101ee) (w 0x222431689f59712 0xc6c259462d911a 0x1acc3a18965069e 0x20fc05b8b230d8e)) (q (w 0x152c444816102e6 0x3dc3dc862d0896 0x128444785010ff6 0x2244261849709ae) (w 0x227457e83831822 0xe0c5fb805b1136 0x2f160bc8bc48637 0x1d2a5c4cb891111))))) (q (q (q (q (w 0x174c4bd474b8a1e 0x11ac4474bf78baa 0x207428789729823 0x2fcc346497382f6) (w 0x140260dc65517e7 0x13541c14c1f81ee 0xf2c27e4c218636 0x30961f48c069847)) (q (w 0x2e0e28781071705 0x309e07f850f09dd 0x197a614c2b70d25 0x161c3064c2b856e) (w 0x2e445f78766985b 0x223c26687fb0c72 0x14b440e87a308d6 0x11ac5e047678a12))) (q (q (w 0x25945278bcf111e 0x16c44d8c2113a2 0x1fec5a188888f47 0x18e42a587a3099a) (w 0x16c44d8c210ece 0x30ac3494767913a 0x14ac59247a38d1a 0x16c1c087a31842)) (q (w 0x1e8a592cc210a56 0x2c9444f4b438822 0xe0a3b3c8910ece 0x57a299c5310a66) (w 0x11842764b2581ee 0x1e0e35787829723 0x1e8c5e0c49f15dd 0x2fbe2e5867a979f)))) (q (q (q (w 0xe6c615c59b0af9 0x30c62a68620985f 0x30ce1de83b90c19 0x30d630883c30c1d) (w 0x2f4a61bc26f0c25 0x3440af4c398aae 0x30ee2ab85be81a3 0x30f632784790c5d)) (q (w 0xa2c61fc6510c61 0x310e1c2857c9883 0x46c622c3ef0a05 0x187c2a6857c988f) (w 0x312e3af85509893 0x31362ed83e30b7d 0x37a627c6850c19 0x160a06fcc3906fe))) (q (q (w 0xe6c2cd8b1905a6 0x2fbe31c8bee98a3 0x49c114837d0be1 0x49e2ab8c3b0b8e) (w 0x314e2c283bd0afd 0x155c61d84091791 0xc4e189869298ab 0x315e1e083c51361)) (q (w 0x316628180a30915 0xe0428b83e315f2 0xa145a287fa98b7 0x107444e888f0c5a) (w 0x20741948716850b 0x227431c85090a36 0x28c5c489b28c5b 0x18b414287178916)))))) (q (q (q (q (q (w 0x316c18d837f0cb6 0x1d9a142c89f1136 0x152a316c41d180a 0x2b2c316476790d2) (w 0x18e43a5881d178a 0x223c448846b113e 0xbf433f462d913a 0x28344fe862309de)) (q (w 0x14244e88b6b149e 0xa14448846b0c5a 0x227c44d8639111e 0x2e243b34285913a) (w 0xdfc38b462d8702 0x1074316831b1666 0xe0424584fc8637 0x26cc61084070232))) (q (q (w 0x22240bd8acb0a96 0x172c33e8329103a 0x226c31c831b1132 0x225c5b589fd113a) (w 0x142428d856c8637 0x227444d86390636 0x260218dcb6b13fa 0x188c2798281021e)) (q (w 0xc6c448846b07a2 0x27445b58a4f141a 0x18e44478285112e 0xa1644e889f1136) (w 0x221a18dc3c517d9 0x3dc4f34285850a 0x2b2a2b6c5010c66 0x1832316c05b1712)))) (q (q (q (w 0x27f434085c9078a 0xdfc434832916d6 0x146c40e850900b6 0x221c44f82850c5a) (w 0xc1c03381fe8e2f 0x2dca3a5c9b901fa 0x22224c0c895071a 0x190c39486e70e96)) (q (w 0x1a0433f85d50ba6 0x1a645b586b913fa 0x1c5c44c87c10b5e 0x142428d881d0652) (w 0x227444588930c5a 0x16c1d88887113e 0xeec4b345d3850a 0x1c5e02d859b0c5b))) (q (q (w 0x137425a8b770ff5 0x22541c689d10e86 0xa1402d888f0e2e 0x21a41be831a8e2f) (w 0x1c5c142805b06fe 0x37c1e58b908e2f 0x72c35740df824e 0x17c44d285ff0426)) (q (w 0x15cc3b08bc90b92 0xe342c4854d0aa6 0x16bc06f88951302 0x227420e885d1126) (w 0x185c443888f113e 0x2244142805b06fa 0x28344e88ae90ba6 0x1f145208b6b13fa))))) (q (q (q (q (w 0x13c206fc7171132 0x1f041e885cb17b2 0x221c44f80df112e 0x2abc50685d31122) (w 0x37e38b889916d6 0x49e1f880090911 0x2e2406f85091595 0x138a06fc28500b6)) (q (w 0x2e8406f41cb9806 0xa161c684b081bf 0x22222e9c3c51695 0x227c26e87fb1832) (w 0x312423087b88e2f 0xeec1e289c10ff6 0x18e44e88a4f09ba 0x1ee660c87fa8e97))) (q (q (w 0x16a3e0c4c30ecd 0x166c5f6485d8992 0x1184311489386fa 0x13343dc49e78a02) (w 0x226c44e888901be 0x154430f47b9913e 0x37c42e87b896ef 0x10441c087a281bf)) (q (w 0x2b2c2a58c210f73 0xb04264888e90bb 0x14bc28c881d1122 0x37c42e850913aa) (w 0x17943d142c19136 0xb065c482c090bb 0x2405183f30a05 0x156a5c8cb330916)))) (q (q (q (w 0x17644d88bc90b36 0x2c3e58788969743 0x14bc40e850918ae 0x16c56585191122) (w 0x6c25e2c0df0582 0xb8c16f80b90dc2 0x19ac2b984b50ec2 0x26042c4838d0aa6)) (q (w 0x22742d78967112a 0x2ba43a182c10c2e 0x2c3c44c89d112ca 0xeec1e2888f0ff6) (w 0x207428484c909ba 0x2b2c28c88910a5e 0x2f1406f82c100b6 0x147c1c140df9712))) (q (q (w 0x10545d241b18a46 0x19ca160c5bf0b8e 0x8c0e0451f8c6e 0x11841e58a748a47) (w 0x15f2370c5010a06 0x13f2291c57f0a46 0x176c2df498188c2 0x2c3e2d1838294eb)) (q (w 0x131626784c50705 0x171c2f18045041d 0x167c2be44cf8b7e 0x15f41dd8bbe974b) (w 0x138426c8382978b 0x13862ed860c89b3 0x1a4a5eccc5909f9 0xe0a521c5e11486)))))))) (q (q (q (q (q (q (q (w 0x30663498c038bbe 0x2d5a624c1190a01 0xcd43484b5787c6 0x1b6c0fe4c598cae) (w 0x293c30f4c5d8d52 0x2e4c2a54c5f93a2 0x3dc2308b1e9727 0x20fc05b81570966)) (q (w 0x25442a581611726 0x1fec28b84d517b2 0x26645bd86b709be 0x132c4478891168e) (w 0x161c2b94c6181be 0xdfc1c08c2098c7 0x319e43489b098cb 0xa12238c46708e1))) (q (q (w 0x137c5bc428588d6 0x2de6265888f08d6 0x3186630889b01be 0xa12270c86909c1) (w 0x121c31a47c78f8e 0x31ae4fd8b0498d3 0x1a42636c3c11125 0x2d40ab4c6f8466)) (q (w 0x105420584fc98e3 0x15346118b3a98e7 0x193414686329847 0x31de4be856e98eb) (w 0x2c1263cc5e70d1d 0x18ba63dc3830bca 0x136c02d4a1f943e 0x10aa06fc0df18c2)))) (q (q (q (w 0xca45c14c618796 0x31f61d089889707 0x2f6263fc3e90859 0xe0a640c985092e) (w 0x176c1c14c8397ce 0x321e1d0857c990b 0x2622644c4971309 0xf745ec4c8b8972)) (q (w 0x323e1ef8382991b 0x15ba648c229041d 0xf2c2184c938a9e 0x280439783da992b) (w 0x129424d89848e5f 0x306e60d8382992f 0x15ba64cc3811919 0x1e8a64dc5871336))) (q (q (w 0x322264ec3830bbe 0xe5c2134c89893e 0x29d61ef8a74993f 0x1f0a650c6390cfd) (w 0x15c2651c341067a 0x199a652c591034e 0xd0c3484ca7857e 0x32ae23f83829953)) (q (w 0x2eaa656c40915f9 0x161c2c14caf870a 0x32ce05085009963 0x32d64cc875309e1) (w 0x11e465bc64b0c5d 0x258e1ef89629973 0x109a65dc40b0c19 0x2b1c2c14cbd8972))))) (q (q (q (q (w 0x33061c282d7197f 0x109a661c40b0859 0x331e2208cc587be 0x287a53dc44114f5) (w 0x2f041c14cc98ab2 0x33362ec8c571997 0x2582667c3bb1311 0x102c3e54cd1818a)) (q (w 0x334e15782968f97 0x2fb2641c47b1905 0x1f2c3864cbb9976 0x33562ce8b388f97) (w 0x335e21783bd17d9 0x1bf266cc44f085d 0x11045f346fd8812 0x33762c38bec99b7))) (q (q (w 0x10b41c283dd0ade 0xe144cb4cdf885e 0x33861d28430932f 0x2f0a671c1fb0b71) (w 0x121c6244ce5837e 0x339e24b848c9893 0x33a6051809b16a1 0x33ae2be83c5130d)) (q (w 0x2172676cb7b0f31 0xe5c5d2485d8702 0x33be2088382974b 0x1a44346841117e1) (w 0x1684175867297e3 0x33ce1c085ec99e3 0xf744eb8c1709f9 0x33d61cc842e982f)))) (q (q (q (w 0x13ca67bc46b0965 0x10bc1e583a11822 0x11ac6574c11885a 0x12c2657c88f085e) (w 0x16243014cf988d6 0x270631c89c099f7 0x152a67eca5f1841 0x223463280d5180a)) (q (w 0x31946674cff81be 0x3084680c0df111a 0x16a67fccff0a5a 0x1c344e04d039a02) (w 0x35426583a1113a 0x270606f888d18ca 0x10bc4e085c916dd 0x132c264889d0c72))) (q (q (w 0x37c4468c6501aa 0x207444f88910a1e 0x319406a8caf19fe 0x270644880df111a) (w 0x2c02657c9c3060d 0x223463280d517ce 0x1c5c44e4cff81be 0x270428b8c21168e)) (q (w 0x34165f38b468e2f 0x37c4468c6501aa 0x31941be81ca9a0f 0x72c3a58c208397) (w 0x152c683889d0cb6 0x223463280d50e2e 0x33fc447861701be 0x2fb20e5c89f1382)))))) (q (q (q (q (q (w 0x30841e283bb1626 0x72c5f38c6501aa 0x37c4468c6501aa 0x35463f41cb9382) (w 0x72c681889a8cb7 0x1c5e06a842c8397 0x2d1c265851717b1 0x27064ea8c9c8e97)) (q (w 0x2de40e58c651a02 0x153c5b94c9d9136 0x10bc6088385112a 0x37c4468c6501aa) (w 0x72c4ea8b9296e7 0x37c4468c6501aa 0x20fc07f8b729727 0x152c602881d1726))) (q (q (w 0x223463280d513aa 0x26643a981cb01be 0x225c52f8b79113a 0x223463280d5193a) (w 0x2dce44d889101be 0x19b434a8ca31111 0x1794308860d03c6 0x35426d8b4713aa)) (q (w 0x37c44681cb18ca 0x2e4e6328c7c96f3 0x674115865f0d29 0x138c512817d04e2) (w 0x1c340f18b93111e 0x17942a586110c1a 0x319406a8c2113aa 0x2de406f888d0396)))) (q (q (q (w 0x3545b98a5f1136 0x224406f888d18ca 0x1d6c4434b739a06 0x221e65e84fc8eb7) (w 0x2dcc28c8c1719f9 0x223463280d50396 0x9bc18c40df81be 0x37c34e88991112)) (q (w 0x223c60a88968397 0x22645a384cb0bb6 0x172434d889d0d3a 0xe2c44d81cb0c22) (w 0x22342cc85a3112a 0x1a6c44e869d1132 0xdac2a541cb81be 0x1a6c44e8b47082a))) (q (q (w 0x72c30686131112 0x227c34e88991122 0x135443441cb81be 0x72c34d889d0717) (w 0x37c44f869d1132 0x225626d89d48397 0x22345c48b738a96 0x37c34f889d0396)) (q (w 0x2e4e336868c96f3 0x2d1c57f8b270631 0x1a7c44e8889111a 0x22645bc80df1132) (w 0xf144ea89f48633 0x194434849f59112 0x152c512889b16f3 0x1bdc3ad4c059112))))) (q (q (q (q (w 0x20740b4834d1372 0x1fec60285090a5e 0x2d1465187c3111e 0x9ac3eb83d11602) (w 0x30dc44b85e50bce 0x27d44d8860d0c26 0x1944347475b9112 0x22343ad8890903b)) (q (w 0x22320e5c3190396 0x72c22e87d70f3e 0x1ae418341cb8632 0x1d6e38382c68633) (w 0x1e7e1c184150c19 0x22220e3c0bb038d 0x132c447846b12e6 0x227426d805b1136))) (q (q (w 0x2d1c4ae80df0d36 0x112c34d889d1122 0x72c06f869d1132 0x1d0c60947d7913e) (w 0x303c0b986c7107e 0x17945c9860c912f 0x11ac44b888892e7 0x223c3fd889b0a96)) (q (w 0x137c02d89d5087e 0x224426d8b470996 0x1c3244bc7d70396 0x223c58085e5142a) (w 0x224402d889b144a 0x2264225854b0fae 0x227444481cb0d3e 0x297c4ea80df112e)))) (q (q (q (w 0x227434f88990896 0x1f5c0e580df112e 0xe0c24b8b328397 0x1d9a3ebc5e50bb2) (w 0x135428b8b27170a 0x226444e8889168e 0x152a448c69d0d36 0x224444f85191712)) (q (w 0x225e06f81cb111a 0x146402d87d7179d 0x13542038bd88faf 0x22624d8cb470996) (w 0x26c444e87d70d3e 0x146444b83c100b6 0x37c4468891113e 0x34140e547d78396))) (q (q (w 0x10fc5a3488d8fae 0x22363eb888d1123 0x184c002859d1469 0x328c1b783330252) (w 0x125c58b8a2b0a02 0x5ec0b983830942 0x112c60b8b010a96 0x22642258a5f0a32)) (q (w 0x1a6c34f889f1112 0x37c3eb888d113a 0x8bc34740df8396 0x1f5e08384ee8397) (w 0x3382446c557130d 0x155c2e3489787d2 0x10c422183f49133 0x227619486808887))))))) (q (q (q (q (q (q (w 0xe8c44fc4971311 0x16545fb43a389f2 0x1c445345958b26 0x27d603888849363) (w 0x2896084810d0d59 0x28d629685290705 0x218a5c2c0610fb1 0x1a4a5c4c00d0016)) (q (w 0x26244534b938a4e 0x2e260038b8897ef 0x301625084970c5d 0x2102607c061114d) (w 0x3046442806106be 0x228a609c5571809 0x30864208c1786a6 0x13f2632c3e91901))) (q (q (w 0x210264ec5030146 0x13845a34ca386a6 0x101c1fa4cfd89aa 0x13cc50784b099ff) (w 0x340e226854a9a03 0x2e22683cc011689 0x712684c33f0676 0x155c5d641c583ba)) (q (w 0xf141c14bad9876 0x155c6098bc51a17 0xa3432686309a1b 0x344611586109a1f) (w 0x5040a1823100ad 0x34561cb83829a27 0x206268bc1ab1371 0x27ec2804d198652)))) (q (q (q (w 0x34760d085849a37 0x297268fc31b0f95 0xa043104a5d8502 0x66412c8a3c9a43) (w 0x349604e81909a47 0x18d431782b3052d 0x10c467f842e9a4f 0x34a62e8867c99ff)) (q (w 0xeb626083bb0759 0x18d2695c4810c69 0x34b6240862f0566 0x18d2697c21714c9) (w 0x34b62408d2d052e 0x702579cb1f15e5 0x34c62be858503ba 0x57a44fc89f16a1))) (q (q (w 0x2a4c1824115822a 0x171c64885be9527 0x34ce1e285829923 0x161258ccb1915e5) (w 0xe846984d358742 0x6b40d28a649a6f 0x6b62a7861e834b 0x170a69cc2810c45)) (q (w 0x34f61e58d3b8b92 0x15c236dc6db0d51 0x25d45624d3f8b0e 0x188e536862292eb) (w 0xb0a6a0c6f30481 0xe8444f4d438502 0x322e24b8c8a913f 0x35161bc855f14c9))))) (q (q (q (q (w 0x2bca6a3c3291065 0x34ea579c4c10736 0x12642814d3b83da 0x240724d498916) (w 0xa045434d4b8006 0x335e2238cd6950f 0xc0a6a6c5990afd 0x152a6a7c2770646)) (q (w 0x2d1406a8d518a5a 0x2b7c5a24d5389ae 0x235a6aac44d0a96 0x355e29b89bf06a6) (w 0x152a6acc353137d 0x22445b94d5b995a 0x25764ae8b469abb 0x152a642ca3f1909))) (q (q (w 0xfb43524d5f9122 0xeec1d74d618006 0x358e226842c875f 0x29926b2c43f1689) (w 0x1882025c04b009a 0x131450f4d678a9e 0xc2c2e3869109ea 0x19243178631062a)) (q (w 0x342e68586729ad3 0x2946b48d6b8e7e 0x35a632486310c5e 0xabc2e28311052d) (w 0x177c346868f0812 0xc446028d688623 0x1924318862f014a 0x77c30985f08623)))) (q (q (q (w 0xf1433982f50332 0x171c26c838312a2 0xc54687834d0b82 0x18bc05283111ad6) (w 0x171a17acc050c62 0x21522e2c5c10816 0x35a648187ed00c2 0x22fc3ed80611085)) (q (w 0x239434e8b8e9ad7 0x20c07b8d691ad6 0x1e3459e89df0a06 0x6f41af8585074e) (w 0x9d40c7820f085a 0xa5c0ce819b03da 0xeaa6b4c0a5062a 0x82c3908d310972))) (q (q (w 0x5dc07a4d6b8006 0x84158873f1ad2 0x140c0948245003a 0x63c0de85850f1a) (w 0xa5c0ce820f06be 0x83c1a880a5062a 0x10642ed85a91ad6 0xdf420a84110816)) (q (w 0xc5414b819d0336 0x16a2010c0a50b8a 0x91412486110b0a 0x101c50f820f0972) (w 0x842df83e307ce 0x1cfc0cd819d0ce6 0xdf42e28315052e 0x18bc052831105ea)))))) (q (q (q (q (q (w 0x1f42010cc050c62 0x1f8207ac06300e2 0xbd607a884900be 0x289c06f45a98106) (w 0x35b621c86029ad3 0x2bb26b7c0c50965 0x2aec06f4aed87c6 0x212407e88269577)) (q (w 0x3f44194d71917e 0x17026b9c8c910aa 0x1a742fe4d758bba 0x35e617a8d689aef) (w 0x140c2f88381143d 0x12402282c10b7e 0x2ade55b86989af7 0x234c6bec0711089))) (q (q (w 0x7f435586e49aff 0x2c003872683fb 0x2c00388648e4f 0x12642464d81801a) (w 0x2c38e448d89ee 0x272227bc00d000e 0x360e003800b001a 0x268e31888771345)) (q (w 0x183c30984110bdd 0x36162ab85848bdf 0x361e46d838d11a9 0x12226c4c5570afd) (w 0x2af432f4d8b8932 0x31be637868c957b 0x363610185e10b81 0x16aa32ecabd0cb9)))) (q (q (q (w 0x21a430945ab878a 0x1abc3b0819e957b 0x36461e884229b1f 0x14b42a58413028d) (w 0xeb624283ac9b27 0x36562838b1f07e5 0x1f326cbc40b1601 0x19243474d9980c6)) (q (w 0x36761c688a69b37 0x17b26cfc54f115d 0x18dc5ef4da1882a 0xdf41bf853497bf) (w 0x214a6d2cacb1b47 0x36843484da78b96 0x11641c14da18d1e 0x8a427b4da988a6))) (q (q (w 0x19cc1e28bba9b57 0x36b617a883e9777 0x28ea6d7c5890bfd 0x169c2bf857d0772) (w 0x99c13684f69b63 0x12c439a84229b67 0x7640eb83708e6b 0x17646148a9483b3)) (q (w 0x36d64ea86929853 0x34426dbc5990c1d 0x9646d64d118bce 0x179c61a845b088e) (w 0x35d42bc824a888f 0x21a26d6c60f044a 0x179c22389d515de 0x2bbe0238128888f))))) (q (w 0x36e632b83350d1d 0x1a3a6ddc34d1089 0x2dfc5a34dbd8bb2 0x2d1a5bfc5a30cda) (w 0x2bfc3068dbf8bca 0x25cc5a34dc196fe 0x18245e088689b87 0x6099b86)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(16,9187577560622870315190),(22,954875282531164297),(37,16616688715103144019930474951534026758),(45,133604085973038),(101,1572959),(103,139102986403949),(104,968361891486449817),(106,14228791503),(109,114363102060679),(111,11677712430),(122,86871082917935),(138,720663362091008139),(145,990912328102273183),(147,65894353330339971014951115),(149,132505044336838),(150,116562259992776),(174,34758794281953105021190166),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,95117554827398),(207,194621209362531),(210,17115838850114959986196219847254360074),(214,13651113095330943262802),(216,121510733349021),(217,10847144907794660253702),(220,623993417178057513059625566343),(224,819750800968704134),(225,1035927981531660455),(226,1049465169229701254),(227,2332704912893443004169322554933273),(229,1139544858761240749),(236,869298093518282912),(254,1338782648789837784812605715595270),(255,10994736874783114616842),(256,10994736881380184383498),(262,8966176068551625236614),(263,837765199746654346),(264,1053944578930204810),(272,128452353101016640017219596),(322,103367400792110192407535695),(323,11289920813158069854226),(324,11289920815357093109778),(330,1094477525801844870),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(341,126034796609696959604080660),(352,9298240006267967611082),(378,113260302041135),(392,9335174031210683580598),(393,9335115471767922434203),(396,1950091627960025114),(397,9298244509316631068873),(445,14794739153262386675778),(451,16617195862012337906097615151594356742),(453,16712081617),(455,132506923425997),(457,12027664488512367419398),(465,118211392749703),(470,73450730012249808406995078),(471,126458200121478),(486,2028466290842674116885172300431366),(492,12175256455500821782538),(493,12175328513094859710474),(496,2028466291749516060052333485178886),(507,1053968769527734371),(533,114363102478407),(545,70730204169238078947467402),(547,9335137983717805637662),(568,2332724719933924086383570313297926),(569,12470404365078758055954),(570,12470512451469814947858),(582,1089992620019769490),(598,299616552599009877521965965362),(606,12886204462),(610,16711868620),(615,71032730754029767500349595),(616,14430077081),(620,16711778457),(624,1085496718383546573),(635,810742502202261534),(636,968389382498336903),(655,136904768422005),(657,8560329705972183711912),(665,139103053611165),(680,194620672491619),(681,194621209395299),(682,10551929453568162258970),(684,15705358563),(685,16242229475),(686,16242262243),(694,777500098112323837167787278395),(711,20106703344301110340738612848971055138),(714,20771641885508748347590385332159676450),(715,13282196226605859799080),(724,62871743471239490652143663),(725,136355080093864),(738,129207784546474),(745,9298244509317503516873),(747,13429788193594314162220),(759,9298244509318241452204),(772,1139547611097432241),(785,1878064824006098994),(787,69822329082286605218234503),(790,1094503917638443209),(803,13724936103172250435636),(813,129207314841807),(814,9150688575525389566132),(833,86441553801710807428620317),(844,28992077918),(848,1783496379261190256),(849,14351864145614343323654),(850,1035945575932575878),(851,14499438098204019736582),(852,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,113262582947857),(857,3449143),(858,16624574910307145563291670),(859,3514655),(860,3547451),(861,38690238458685343312314418),(863,3514649),(864,3514653),(865,3547421),(869,11548112178695171801122),(870,4722789838828884672534),(871,14499591230488700059682),(872,14647165183078376472610),(873,14794739135668052885538),(874,3187043),(875,3186983),(876,1062978718233223343),(877,11031603344631304355874),(880,7505387898412236316570225952514146),(881,3252579),(883,3350827),(884,3252597),(885,864793390217551915),(888,3481903),(889,3547439),(891,869290391432970263),(893,14647165200672710262850),(894,121510196502728),(896,132506990534832),(899,3547447),(902,9150670557827942711496),(903,16711844044),(907,14228775114),(910,711649014735487006),(911,3318099),(912,129206576603275),(913,14942313105852063088706),(914,1035908187906162790),(915,8929034874177625145458),(916,15052993570294320398402),(919,2150183031385254387290908018622474),(922,28412966863751766279274566),(923,3481935),(924,3514703),(925,1080944184179867760),(927,837771247731761298),(929,3449175),(931,13208413754460270772294),(933,1121529362820792522),(934,2842911),(937,3514715),(939,1116972981198831736),(940,1053922586415644778),(941,1950089428668301334),(942,576508585757302815),(945,108508730172256985241452648),(946,7302553858654636807934968194465862),(947,132505916833952),(953,16616688732438838669006218255830958086),(954,120960239001757),(956,990906280116985886),(961,13466573562360965169186),(962,1544791853705740358),(965,38690238422652149052342320),(966,69823509818040105039192202),(968,9298275992726473170974),(969,3039535),(970,3039595),(975,8892375600151817486536),(977,9335169527061367455956),(980,37783396483988588098682928),(981,576527279736995896),(984,86441553801698162977775641),(985,826976288808761382545797021775),(987,1715923140913807430),(988,9335169527060293624013),(989,1715941834893459560),(990,4722911475605470371865),(991,9150670557827942686920),(992,132505916858528),(993,810743601982406702),(994,28455207006),(995,38689869442727531560755279),(996,133605831188693),(997,623996742093032377856596467912),(1002,623996742093032377856596476104),(1003,104575551798932480008347677),(1038,1139544312226742453),(1054,11585118278274758623261),(1070,9335169527061703000269),(1071,1121528814205984976),(1073,819735405792378934),(1074,837749804301860922),(1076,16174973137),(1078,927821796849270862),(1080,963869287847886934),(1081,1085489020191482032),(1083,133605831123122),(1085,1139544860908855457),(1086,316949224343168704206558650393),(1087,810746350761476242),(1089,1135006073687965820),(1091,8117553798962057175242),(1094,74962367014719950362837190),(1096,16711819471),(1097,9298244509318174605513),(1098,16980582621),(1099,1058472920723611783),(1100,1094503917571096746),(1102,114852675792881974466011165),(1103,127008023109782),(1191,864786795631353905),(1192,14228791499),(1193,139102114029721),(1194,13893189833),(1195,127007553347785),(1196,1035914785378320431),(1197,3383655),(1198,136903157997728),(1199,2941231),(1200,10551947470165694996502),(1201,129206509478033),(1202,3449209),(1203,1094503917638443206),(1204,3383599),(1205,1693419988130340967),(1206,8486484160886587252763),(1207,27717009502),(1208,3088695),(1209,9335174030110165172429),(1210,13245307242607689850936),(1211,4464634545523806453830),(1212,3383611),(1213,2028448957264014187371642338213922),(1214,3481959),(1215,1914086473058533414),(1216,120960977551443),(1217,4722911482203815600222),(1218,1058466873409683663),(1219,9150666051479267770566),(1220,14228775110),(1221,113813212455110),(1222,16443343048),(1223,116562259992721),(1224,3547423),(1225,129758144512043),(1226,11142297321521979711530),(1227,13892198471),(1228,28723642462),(1229,13960339527),(1230,8670739917045080899614),(1231,15503843529),(1232,13893157009),(1233,9298276039463032791218),(1234,14020088512500382261301),(1235,13577348635934796931113),(1236,72846340956976084891861126),(1237,851278747542053002),(1238,139104596893867),(1239,121508920787034),(1240,927841582420713503),(1241,120960977207450),(1242,1139547611231568050),(1243,103914385932346),(1244,12952387614),(1245,963850593868234838),(1246,3121523),(1247,119861130018911),(1248,9335169527061300281544),(1249,2842939),(1250,3416379),(1251,2580767),(1252,105562915291270),(1253,4722789871818260496410),(1254,121510733422799),(1255,1040449725382910154),(1256,28186771550),(1257,139102113759385),(1258,16980353224),(1259,1139531116141191322),(1260,139102919065754),(1261,309517654766519300482801418300),(1262,1135024764445753439),(1263,117661569892447),(1264,981897978665754648),(1265,120960977641674),(1266,3383607),(1267,111833755868118619438080050),(1268,1544765462205054998),(1269,1292563883072208918),(1270,1139531116476776608),(1271,2810143),(1272,28412966809682179250143254),(1273,3383639),(1274,819750794995089439),(1275,1292563883072307222),(1276,1139544860908986573),(1277,139103053766856),(1278,3416445),(1279,6715335502891617730614),(1280,14315123807345938333762),(1281,2580791),(1282,18136064257745605194104854),(1283,1139547611231699122),(1284,1094504467595583658),(1285,139104395960529),(1286,3416411),(1287,2842967),(1288,1134993976173994014),(1289,136352327803005),(1290,127008023118031),(1291,118211460325577),(1292,1135022013384884302),(1293,136352327802993),(1294,7822320312742178685040),(1295,9003105606939157643476),(1296,963865988372881454),(1297,7822356349788219818144),(1298,123615100291544634567647238),(1299,927837191353917486),(1300,13893214410),(1301,990912328639307915),(1302,1117012564959494239),(1303,13208413754460270542886),(1304,1117005967889727583),(1305,1117010365936238687),(1306,14832697501),(1307,8633787858466026315806),(1308,8929278060856559296542),(1309,132505111175335),(1310,9150670557827942449320),(1311,16174882992),(1312,3481969),(1313,1139539913106604205),(1314,1135039063399211180),(1315,3383659),(1316,37783396492999086157127754),(1317,127007553347719),(1318,94905289007684416478355482),(1319,3449203),(1320,3039547),(1321,3383667),(1322,14228750535),(1323,8486484158686758821927),(1324,1914089222441615402),(1325,14832853207),(1326,35063091961346402097225750),(1327,13960339657),(1328,11179190810219624415279),(1329,136353804820632),(1330,2028404384168011861222355525255174),(1331,2170465435547780508135207559380998),(1332,13873000952519625441336),(1333,1630414672786972770),(1334,3416435),(1335,3088755),(1336,13651153631026661179442),(1337,38690090808139122565496854),(1338,1085496717980852429),(1339,9150422825756194070571),(1340,990912328639144095),(1341,132505379938511),(1342,136905573728361),(1343,13208332681418425950255),(1344,3121467),(1345,129207784136843),(1346,129207314800711),(1347,309521584070567438007828676663),(1348,13872528070709923864632),(1349,1139543212648317098),(1350,1666466560019808306),(1351,139104060407925),(1352,139102985822269),(1353,18136064262251954405949466),(1354,1139544862318485724),(1355,13651108582383788974135),(1356,1139531116342493384),(1357,136355885498548),(1358,139102986403957),(1359,990912328639144083),(1360,1400652473420890154),(1361,3481963),(1362,2974011),(1363,139104060407989),(1364,11585073225236054728730),(1365,13355929156954310008879),(1366,32644945066126123295129626),(1367,3416427),(1368,2974007),(1369,132505044328646),(1370,139102985756733),(1371,4722789854223926706218),(1372,1085497268072218825),(1373,93698170950993854387904562),(1374,132506722140336),(1375,1693488158656634936),(1376,1058466323049865370),(1377,1139544860908855483),(1378,13872496541113814605880),(1379,1396207697464320022),(1380,114852675792884724251983932),(1381,14765596832),(1382,120410416431258),(1383,968389382498779286),(1384,139104060407869),(1385,8486466158589753491595),(1386,114362766852174),(1387,1116998264529805337),(1388,14832853192),(1389,864776898751209531),(1390,120410953367706),(1391,121509995208909),(1392,118211393192086),(1393,1094495120404332698),(1394,105562780590127),(1395,111225898334040836727767088),(1396,3449191),(1397,116562259869774),(1398,129207314784410),(1399,7490215850328657715346),(1400,4746653365566915466453483746058440),(1401,8523382168583801094294),(1402,114363102093451),(1403,14765654049),(1404,129207314825421),(1405,118211594215559),(1406,14832730312),(1407,1810641),(1408,1761484),(1409,7084382990303103352984),(1410,1139547611231781084),(1411,579425459663930110651060027592),(1412,12886335518),(1413,981902376712265752),(1414,117661570228358),(1415,1121528814004502732),(1416,1094498968963555482),(1417,1058466322915647686),(1418,120410617389210),(1419,139104597270716),(1420,986406529988247702),(1421,819734300642893855),(1422,819750799357165599),(1423,120410617782426),(1424,6973675491067398676618),(1425,10551929440923711389721),(1426,87971601760283),(1427,120960037953681),(1428,576527280542302264),(1429,4722929499351238295608),(1430,14295892128),(1431,127007620407462),(1432,1099011915513651410),(1433,8634067138824709456076),(1434,1135037413930541228),(1435,7505387856700126030729720984199195),(1436,1085497268139204777),(1437,13356005721448725102666),(1438,109412682498185),(1439,1121528813870252208),(1440,4722875449008146071632),(1441,76473708765677925569274061),(1442,1671321),(1443,2040012),(1444,856686849419560108616812060701),(1445,9298244509318241820880),(1446,86441664356061815668711446),(1447,5756068777307792465944),(1448,1040449725517127830),(1449,13960339531),(1450,262466865186225991416331452422),(1451,1139539913509396685),(1452,1139539913509298381),(1453,1099011914909311159),(1454,129758143275051),(1455,28412966809694823701012506),(1456,129206576603341),(1457,1085494518957400233),(1458,129206845038792),(1459,4722789854223926706202),(1460,38689094625413994817773590),(1461,27918336094),(1462,25569525854),(1463,4722929496601989464156),(1464,15200693646216236204092),(1465,139104932724896),(1466,16174932170),(1467,111838699131638170830815314),(1468,1139544311153000629),(1469,3514711),(1470,1896085819988279400),(1471,139104932995305),(1472,1950088878576943126),(1473,63145348290971402350547985950191345693),(1474,819734302320672799),(1475,1040449725516660871),(1476,819754099772031030),(1477,120960977158227),(1478,11437373169657520209951),(1479,4722789853673566847002),(1480,599233709292125307270466224332),(1481,139104060350652),(1482,4722789852024635015190),(1483,38690090763120168722120729),(1484,940873120095320660024565923891),(1485,16174932166),(1486,13577744960948678787176),(1487,38690238400127003955519517),(1488,5132048865549338324706838818947273),(1489,990912328303329419),(1490,1121523315976560841),(1491,12654984380961251581974),(1492,38689094625413996025823263),(1493,576512435189071942),(1494,76171292834334579537576138),(1495,11584965138294637936671),(1496,954876934214959264),(1497,1121523315976364201),(1498,1121529913046130869),(1499,139104597409992),(1500,119861130453138),(1501,9187577558973266985127),(1502,70126220951341723301773511),(1503,8560329705974331457736),(1504,16980476117),(1505,1040455772629418119),(1506,1044962122311319758),(1507,1121529911972389045),(1508,8707921672962785788108),(1509,104575551798932479471476767),(1510,1058466323251216591),(1511,1139547061408858332),(1512,1139544861982810325),(1513,9298276039463033012434),(1514,76473561182725833756418252),(1515,139104530301141),(1516,8929215044004330766538),(1517,120960976576539),(1518,129758144512075),(1519,133602609111123),(1520,76473708761179823231574216),(1521,11326598117525976858630),(1522,11584825526706189361181),(1523,120410483581133),(1524,14698537165),(1525,1049465722005749967),(1526,9298244509318241714380),(1527,940873120095347694268727517276),(1528,9335151511563212128465),(1529,9335151511563212128460),(1530,2028466291749516073565333873770527),(1531,954871984868147254),(1532,316950432973840415854866948125),(1533,9150666051477522112583),(1534,282281160218219458583758716934),(1535,120960238985361),(1536,13758603409),(1537,1139541013624946888),(1538,16309305557),(1539,9298240006267967471818),(1540,1139540462862344379),(1541,5132046386646391757549858316468368),(1542,990912328639324365),(1543,927841582420582417),(1544,819698566514982929),(1545,133606435250389),(1546,284758853980834212433132970063),(1547,12215115830),(1548,9335110968169972957372),(1549,76473745650166570851860680),(1550,10551929440373620023313),(1551,120960977616923),(1552,12214255646),(1553,896337203100432245440337813611),(1554,76171182131347190535807180),(1555,104576695506072249255059485),(1556,1139543212648267957),(1557,1085494518957547718),(1558,132506990542953),(1559,1085494518957662409),(1560,1666456664482406450),(1561,132506990485703),(1562,132506990485680),(1563,1085495067505336465),(1564,76171477315286115515269330),(1565,1094504467595583690),(1566,1139544311555875029),(1567,1139544311555596466),(1568,1139544311555612853),(1569,127558852821063),(1570,1058466873409224843),(1571,1058466873409249419),(1572,1094495670428213395),(1573,222108463186019),(1574,1085496717980950733),(1575,9335156015712461103312),(1576,8892371093253520957623),(1577,127008761258150),(1578,73450951463264434129682638),(1579,139104396075209),(1580,1139547609687875765),(1581,1090000317138518221),(1582,2028384577127457100133599765872650),(1583,4722888963654916227154),(1584,114363101438023),(1585,1612416766616059942),(1586,8929282598548832698575),(1587,1139543212648366292),(1588,1094498968963268755),(1589,9335174031210750632136),(1590,1135039612953878729),(1591,139104597278893),(1592,86441664338047417159204889),(1593,130306826453197),(1594,1121529911972421813),(1595,1914087023150121030),(1596,1139544862318100653),(1597,76473745663681218024734920),(1598,127008023150799),(1599,129207314809039),(1600,73148683047312037466726602),(1601,8966104024153673294024),(1602,1085497818096500912),(1603,1044962122311327951),(1604,129207314849999),(1605,14430134479),(1606,73148129640483477639520461),(1607,1058462474557808840),(1608,8670987639222433071242),(1609,13208386729564038815814),(1610,13893156939),(1611,1103511116020621519),(1612,8929215044004330725581),(1613,13208918209852317950050),(1614,120960977551507),(1615,1040445877025063113),(1616,114852675792889122835365948),(1617,106115086336030),(1618,13208413748962376736809),(1619,930969599633468175430514532391),(1620,1139544860908855453),(1621,1094490721619607699),(1622,14832722120),(1623,1562782060006162458),(1624,127006881923177),(1625,990912328639078547),(1626,4722789871818260430874),(1627,1121529913046376658),(1628,1121529913046393045),(1629,9298244509318241714379),(1630,968389932321726666),(1631,93700311349824331603959830),(1632,93700311349817185785012246),(1633,130306088231117),(1634,1058460275534569670),(1635,1085496716705767622),(1636,73753441168080973772538068),(1637,139104060276936),(1638,139104396075212),(1639,14228775113),(1640,86441553801713007995387935),(1641,851282596369686674),(1642,1085497268072095913),(1643,9298244509316563960009),(1644,132505044304017),(1645,132505849684173),(1646,9298244509316631068777),(1647,7261726632733512537842250461012066),(1648,127007486197895),(1649,13355924648406880313355),(1650,1040455772629557383),(1651,133055538421906),(1652,1040449725315375251),(1653,1117024664487215302),(1654,3039575),(1655,130306356682952),(1656,1121530463137489065),(1657,1080994218402029740),(1658,114363102470279),(1659,12618090912057635037206),(1660,12618090912057635037254),(1661,111225898316026437949849648),(1662,136905372819688),(1663,1053962173465280650),(1664,28413114460223453268590618),(1665,120960171901073),(1666,136903896203471),(1667,10537345169),(1668,7121294492848293650486),(1669,1121530461862592696),(1670,8966176092743230144716),(1671,1121529913046163637),(1672,1139543210836074669),(1673,544755278406032920444406988938),(1674,1040448076048335047),(1675,869251356622643230),(1676,5829873757557658968094),(1677,1139531116342476954),(1678,127008761233447),(1679,623996742093032377856596476107),(1680,13651113095330338922551),(1681,9150670557827942441133),(1682,98416425255046),(1683,8966135548799832473746),(1684,114852675792886373519163437),(1685,1094498968963571890),(1686,73450582456316567458594962),(1687,16616688737389691836617105506075492358),(1688,8523413684433464967302),(1689,127007083511974),(1690,1040455773166624934),(1691,69823804979453883109982342),(1692,13651113095329265180727),(1693,129206173147179),(1694,129204025663563),(1695,1612416766616289318),(1696,1950085030084952102),(1697,11437499272096421175334),(1698,245127845437653925773738852358),(1699,8855139785649448001595),(1700,73148092724475682144600210),(1701,963870386017198219),(1702,1121528813870399654),(1703,11585118260682304167978),(1704,114362967916701),(1705,113810192179353),(1706,113810192146577),(1707,119861129502807),(1708,119861130305631),(1709,114362834026656),(1710,139104932716704),(1711,136903963304096),(1712,1058472370632253579),(1713,13893189777),(1714,14027448473),(1715,13651113095330943262770),(1716,113261375897646),(1717,4766938253468386666398947120341131),(1718,111225898279992691517685777),(1719,12617996332616565317663),(1720,7600896314770914394139),(1721,8855274911783164182555),(1722,1085496717980573866),(1723,13577366650333306880080),(1724,113261375897744),(1725,41875631376879544316912702698164674699),(1726,105563720114223),(1727,113262583857199),(1728,837768498281513018),(1729,105565197271208),(1730,1094503917571063974),(1731,1035945574924935239),(1732,1094503917638443174),(1733,995415378779332754),(1734,1139539913509036205),(1735,282281160255261575416230772770),(1736,100949253964441708053258310),(1737,923341288442667156),(1738,8634062630277010899082),(1739,15906562251),(1740,684626313499500568),(1741,1139547611231781052),(1742,7600878270131204579382),(1743,8486321992267675230262),(1744,9335151511563211866284),(1745,1135028616763613340),(1746,1135026966354985116),(1747,8633787863964255625246),(1748,14228791441),(1749,8744567432890773913630),(1750,596758434229920705695758803117),(1751,111225898316026438285582384),(1752,1085494518957547689),(1753,8892141388778314014750),(1754,139104060244156),(1755,1121528814205984944),(1756,1139547610761617589),(1757,12550651934),(1758,1139544862318485692),(1759,139104932995309),(1760,139104932995293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a178c2f10ce5 0x37045bf86091b7e 0x2dfe1e8884c8c13 0xe0a6e0c3d109e1) (w 0x172c5a0445b88b6 0x13145dc4b418d3a 0x16ec2058631014a 0x37160fb85b49b87)) (q (w 0x1fda316c3c50c59 0x2ca416f8dc7899a 0x14e438e82931082 0x2d5c61d884d07ce) (w 0x21645e9869f0bbe 0x18d431786371826 0x246484dc98aae 0x372e0db81b5052e))) (q (q (w 0x18d4326820d09ee 0x1c726e6c5570c5e 0x18ae052862b1af6 0x2eaa6b5cd6b0e39) (w 0x6dc6b584871aae 0x18ac318864d09ee 0x155c2e28dcd08c2 0x1a742f184111096)) (q (w 0xf7c61d85df10b6 0x6de42a8c130706 0x18ae317862b0c61 0x18ac33681b70afd) (w 0x29d41ef8c3b0bbe 0xe142ab8c130706 0x6de1cb83a50742 0x30ec38e83df1955)))) (q (q (q (w 0xe940db8229040e 0x11fc38e41b7872e 0x171c2e283ed0706 0xe5c1d28557036e) (w 0x18ae2d0857e836f 0x30ec2f18dcd09ee 0x19341c185c507be 0x155c0db862f0c96)) (q (w 0x12c20dbc397074a 0x1edc33d45e393e6 0x26fc0a288190a1e 0x212c24380a3109a) (w 0x1c8438e47b788c2 0x198415b87b693e7 0x121c04c8a1f0c6e 0x177c42d8bd313e6))) (q (q (w 0x172420a84190822 0xf7c42a8c3b0d3e 0x21642ab838114ea 0x206418f81448f6f) (w 0x16746e5857e93e7 0x2eb4114820d09ee 0x2eae2ab8c3b0b8e 0x8d411981451031)) (q (w 0x216c2e485f117f2 0x1edc60283829957 0xe841d28397036e 0xfc20dbc3850aae) (w 0x6dc42484e51b92 0x1edc579884c8f6f 0x314c2ce83ab10aa 0x13dc10781b50afe))))) (q (q (q (q (w 0x1ede02481b70aae 0xfc4349838117a5 0xef41d58af318aa 0x66411282030a46) (w 0xa4c050809d0f6e 0x155c00280a5051e 0x1ede02485bd036e 0x1a4c308822b09ed)) (q (w 0xd6c1074d6b8b3a 0x35ac2d68d7b8332 0x2f4c50f8651052e 0xfc41c084070f1a) (w 0xe9c5df85bd18aa 0x1243db871d073e 0x34623c6c557036e 0x271407b8303028a))) (q (q (w 0x89c1128b6b171e 0x216c34d8d7b09ee 0x194c253864f052e 0xe0c3e4847b0c5e) (w 0xe7c4ef878d07c6 0x210c3db871d074e 0x7b442c81b70aae 0xc5618a82750092)) (q (w 0x1e361d580050911 0x1ede1d384850e39 0x34661c183e30f19 0xe7c5e484870e39) (w 0x21dc3db8d1906fa 0x16f402483150c6a 0x1c7218ac1b70aae 0x49c6b5c48707de)))) (q (q (q (w 0x35ee04180f4824f 0x32cc38e4dc98086 0x6d441f8dc907e2 0x178434284f703ae) (w 0x18bc31a8bd30566 0xe7c1df8c53024e 0x21241bf83b90736 0xc542e285c1036e)) (q (w 0x2bcc1d543b98aae 0xefe00280a1013a 0x2efc0cc8d750b59 0xefc38e83a70372) (w 0x11ec31786530c9e 0x21dc2e081b707de 0xc542e283b90706 0x143c4f943bf8aae))) (q (q (w 0x25bc3da867b0cfa 0x216c31b84a70d36 0xeac23c8c3d0c5e 0x14e40018043008e) (w 0x1f241df884d07e2 0x17142e483b90706 0x21242ab83150b82 0x2eaa18ac859036e)) (q (w 0x11e461e862f0ca6 0xee62ab838110ee 0xe0c2ef84b917a5 0x6dc00183ab0772) (w 0xefe2ab83151876 0x1edc1dc8c0317a5 0xc5461d8557074e 0x1e342ef8bd28773)))))) (q (q (q (q (q (w 0xee460985570706 0xc5461d81b7077e 0x194c32781b8877f 0x6e61c0847b0c5e) (w 0x10e42fe85e30f0d 0x78c23080830fa2 0x21542d68bd30d3e 0x313420c84110bbe)) (q (w 0x161c00e81b90706 0x212c4ef8bbf0756 0x21640db8849070a 0x171c61d82290b92) (w 0x6e61df8557062a 0x6e457180450771 0x155c18a85c7077e 0x16846d541b98776))) (q (q (w 0x34645df85c51876 0x155c3db83bb0706 0x6e4326864b036e 0x6d4106820e862b) (w 0x13dc2d0857f0046 0x1c721dcc1b90aae 0x15fc29180230526 0xee40cc82030cda)) (q (w 0x193432583830b8a 0xeec2ab86350372 0xa2c0104315862a 0xefe2ab83b98c62) (w 0xd6c6488c131a31 0x18bc31880a5052e 0xa4401044a78aae 0x1c741cf83bf094e)))) (q (q (q (w 0x18bc31887b7014a 0x6e40db8557062a 0x17844d68a08862b 0x18c41458bb309ee) (w 0xe7e2ab86490622 0x171c1f78dc30c5d 0x6e418a82070b82 0x192c52a43bf8aae)) (q (w 0x13dc10385c5077e 0x6e418a828b1766 0x171452a43bf8aae 0x192c3268297041a) (w 0xc5400480030aae 0xefc01083bf0372 0x35ea106c1b90aae 0x291441f81d703b6))) (q (q (w 0x8a4105804109ee 0xe6c09341db9092 0x6dc2e385c50706 0x21dc31a83150006) (w 0x76a093c557041a 0x15fc0248c3b036e 0x49c10384f70b42 0x18c4326839f062a)) (q (w 0x6de2ab81b9041a 0x6da0edca3f0705 0x16842bf81d7190a 0x1241038c3b09ee) (w 0x18c443b864d024e 0x155c0dc8315041a 0x176c2cd8382824f 0x16b41be8bac836f))))) (q (q (q (q (w 0x19340dcc651036e 0x13dc145863110ee 0x82c1038c3b1a62 0x16140ee80030092) (w 0x81e09389670aae 0x83c05281bd0e39 0x1934687862f0c62 0x1c740de820e841b)) (q (w 0x18bc31880a5051a 0xc5432981b8862b 0x8a42de84f7041a 0x259c2ab858503ba) (w 0x83a0dcc207024e 0x83a1dfc1bb06aa 0x129e103819d1b76 0x142440c81770285))) (q (q (w 0x178e27984ed020e 0x1fdc2f18b7d0e9d 0x213442589bf10fa 0x1c746b584850146) (w 0x129c11b81bd133a 0x118434d83bf1082 0xae43288bd310b6 0x216431b8653056e)) (q (w 0x16140ce820d062a 0x49c4b385870aae 0x6e461d83cb040e 0xade313871c841b) (w 0x19b43304315814a 0x81c18a863110ee 0x83427b8675040a 0x259c2ab858503ba)))) (q (q (q (w 0xa4c6984315824e 0xade2c282b7000a 0x1d4c27685090d25 0xf2c42a869f1332) (w 0x118411281b91876 0x192424289bf10b2 0x2134318831510b6 0x80c15b8635090e)) (q (w 0x83427b8205040e 0x259c2ab858503ba 0x111c30844a7824e 0x1fdc4a98844888f) (w 0x199c6b682df1092 0x1bbc4b489650f0e 0x21043e882530482 0xf2438e81bf0106))) (q (q (w 0x16b4253869f0786 0x192442c844710aa 0x18d431b831510b6 0x81441f82b70c62) (w 0x13dc11182270406 0x7b410381b9041a 0x16140ee81a10b0e 0x6e609389670aae)) (q (w 0x49c1cf85d919d5 0x80e2ab81b90b82 0x6740dd8357052d 0xadc1f685a8840f) (w 0x155c0dc85c7024e 0xb7436d420d907e 0xb0c01b820105b6 0x1e3c37987070482))))))) (q (q (q (q (q (q (w 0x20c3e882530bfe 0x83417c82911082 0x18c413a8207107e 0xdfc1e183c90cc2) (w 0x213c41d88590b5a 0x7740d085870b5e 0x172409389670b0a 0x67442d88550d3a)) (q (w 0x17c411a822f0426 0x6e42e082030b8a 0x192c010420d8aae 0x49c4b3859f0706) (w 0xc562ab81b90b8a 0x210c15b80471955 0x355c42683150522 0x81c425847b093a))) (q (q (w 0x1f2443b8cb90c5e 0x8342cf83830c96 0x21542f8869d033a 0x1704093858512ce) (w 0x6e42e383cb0b8a 0x80e101885b0aae 0x80c103cc13036d 0x6e42e0812712ce)) (q (w 0xa3c43b42038aae 0x7746ba81b709ee 0x170409389670b0a 0x83610185570372) (w 0xade1bf864b1119 0xadc5e9859f0705 0xa3c31784f70bc2 0x259c2c281dd014a)))) (q (q (q (w 0x6e42e285c1024e 0x80e10682030aae 0xade27b85e10cc1 0xadc0ce86510be1) (w 0x18c443b83830b3e 0x17042e2820d0406 0x259c2c281dd0372 0x25ea093c557024e)) (q (w 0x1f12013c029004e 0x32d2014c54f12fe 0xf0c2d641b9820e 0xdfc1c0845e8407) (w 0xade4de867c841b 0xc5628b83e509fd 0xe0429385ed0d29 0x12761be8b44873f))) (q (q (w 0x112c253c45d05e9 0x178e09388568b53 0x11ac67b8ced0c49 0x192e1be8cd68c4f) (w 0x31c2329c5a50bdd 0x1b9c39946db82c6 0xd541ae88428dcf 0x1d3e656842c8e67)) (q (w 0x1e3e13582651711 0x2fda3dbc5df0d25 0x21041a8888500e2 0x20fe1c183bb06a6) (w 0x2e2243ec04300b1 0x26ca4bdc26304d2 0x2c74420497f8a36 0x26b61a88353133b))))) (q (q (q (q (w 0x152c4dec4c301a9 0x127c56f883e93e7 0x21041a888851362 0x36a4139483f86a6) (w 0x2bfc41f488590d2 0x291660787d8907f 0x20fe1b5883f0a95 0x27d252ac6590705)) (q (w 0x27d61a9884106a2 0x27d4453844d1639 0xd441a98841107e 0x1a44208898c907f) (w 0x27d61e08aff1b6a 0x123256fc1710a95 0xd3c41f448d8146 0x1bde1a886f6907f))) (q (q (w 0x2f2a579c64f17a1 0x1a745734b7d8a76 0x21fe006887e95cf 0x2b225d5c69b1941) (w 0x14fc6b74ac98d3a 0x2efe29b8cf69767 0x1eca5a4c5391691 0x14ec61347b38a72)) (q (w 0xa1629c82849797 0x297a3d8c1630f61 0x62c6a24bd18782 0x2ec61c08bb09807) (w 0x1f1a397c3750e5d 0x61c0fe47c78a72 0x194e0cc865283fb 0x2caa4c1c69f1305)))) (q (q (q (w 0x14dc6804b2b8d36 0x16562b08594981f 0x163a0d2c1850349 0xefc16a458f8ac2) (w 0x1cd629e8734877f 0x39a3a5c4d50e95 0x33e2071c0e3000a 0x1a7c5f740e78a6e)) (q (w 0x2e861be8ba097df 0x18c260ac53d1829 0x4a2330c8770cc2 0x2af2613c003000a) (w 0x155c5de4c7184c2 0x153c2b84bbd92ce 0x32861f48acc990b 0x716011857b0389))) (q (q (w 0x154a655c38d0ae5 0x101c1f84cb38ec2 0x15fc62985ac996b 0x335e0c087d09973) (w 0x1c241724ced8872 0x16244a642e58d9e 0x12410746cf9272 0x83a384c5c10b7e)) (q (w 0x282461d80490446 0x33e61948baa99ef 0x17c2680c3e912a9 0x2522687c5c10b8a) (w 0x1d5a68cc9350b12 0x1d5e003800b001a 0x24626a2c3d109e5 0x16e26abc9150c72)))))) (q (q (q (q (q (w 0x179c2234d6b87a2 0xf261e48030888f 0x184202cc41900b1 0x197463c44198b52) (w 0x14b45804c798bce 0x35be19681949adb 0x1c005800d0325 0x36ae006818c9af7)) (q (w 0x2d1a62ec21718b9 0x18e445b4dc387ba 0x372e2a4842c9b93 0x12a6e6c5890ccd) (w 0x4e409b80a70152 0x29e240862e8097 0x2b9a09bc65d0d1d 0x33cc32f465d8872))) (q (q (w 0x1f4232fcda1026e 0x2db45d54cf384a6 0x2f7c33f4b6d8d36 0x25bc3a987b509de) (w 0x9ac3804bdf9332 0x373e1c688488e03 0x374642b812710a5 0x29ca6e9c5950cc9)) (q (w 0xb12539c2df0176 0xadc3104dd58502 0xbc41768d7a856f 0xbac6bd42f18ce6) (w 0x12457142e985d2 0x13243a742eb808a 0x2c2e2a189e11616 0x201c29e842f1009)))) (q (q (q (w 0x145c28a83830776 0x145c28a8383142e 0xd4c4004b0b9616 0x2734404853b0fee) (w 0x296c4034b0b9616 0x2c2c4f088050a7a 0x2c00387588a7b 0x1c0c74759801a)) (q (w 0x1c43649e1801a 0x2122585c00d0016 0x6ac4534dd780be 0x1a1c3074dd991fe) (w 0x27d43094ddb8ce6 0x377e13585a51bbb 0xe0c6f0c5e51b69 0x179457e4de38caa))) (q (q (w 0x168c6f1868f0d22 0x181c3394afd9bba 0x3f44154ddd8d1e 0x37766ee8afc9bc7) (w 0x153c6e287950c41 0x166429147958502 0x18843c982409bcb 0x3794392854f0356)) (q (w 0x93441f82bd0502 0x9943e181f71af6 0x2a2c3ac834d10ca 0x2c0038727031e) (w 0x192432b8d7b001a 0x377c1a88ddd0c6e 0x147a3c9cafd04ca 0x293c2b886210b0e))))) (q (q (q (q (w 0x1c442a781ab12fa 0x379418187250e26 0xa0415e823703ee 0x147c1a887c28a3f) (w 0x360418f8a8b0eb2 0x281c393818f0666 0x2c0038d7b10fe 0x1e4c19e8341001a)) (q (w 0x147c1a78b888a3f 0x147e3c9833d0682 0x19ca393ca4f0d8d 0x7dc55647c38c92) (w 0x2ab60878de290cb 0x147c13585a51bb5 0x19c4307451f8f26 0x1a3a3c9c51f06da))) (q (q (w 0xd9c307466f8cde 0x36fc28f87930cde 0x371455882c28a3f 0x19be140854f0356) (w 0x1e4e3f780631209 0x2ac606280b5100d 0x2bf61628a030611 0x36fe45081f71161)) (q (w 0x51c0a1803f00ad 0x41c087881880af 0x14e429d88488287 0x377607f88209bb7) (w 0x2ac43fe80b71151 0x378e5068b489bbf 0x1c926f3c00b001d 0x1c96005800d000e)))) (q (q (q (w 0x1f6c6f4c05f1085 0x37b602f884c9bd7 0x1f926a0cd410d31 0x113c3094ded9bda) (w 0x37c62408b189bdf 0x140457183c51959 0x1a743e24df38902 0x37de06282c69beb)) (q (w 0x34be12080371a5d 0x1b6a6fcc2d706e1 0x9fc1644dfb81fa 0x652046c08d1bfb) (w 0x37fe2b281cd054e 0x34e25e5c74d1795 0x15a46a14d3988d6 0x1a643d287070cce))) (q (q (w 0x253c46f4e0192de 0x380e2e58dc4929f 0x138a702c2910c65 0x10e43c54e078942) (w 0x32bc2784e098d3a 0x8d41178084995f 0x383633b86669c17 0x171a109c2131a1d)) (q (w 0x1d7c0cf4e0f87de 0x18e43228d8e9c23 0x2f0e0de8bc28c8b 0x1aba709c5930e51) (w 0x212a70ac2dd05b6 0x348270bc8f900e2 0x2a7a70cc9151aae 0x16243d54e1b890e)))))))) (q (q (q (q (q (q (q (w 0x387e55185b49c3b 0xb0a710c3e91939 0xfac2164e238e0e 0x389e08686a29c4b) (w 0x19ca714c3e916e9 0x6d43154e2b8b32 0x38b607e88288c57 0x38be2e58e1f1be9)) (q (w 0x2fae2258beb0c25 0x1a62718c45d0c21 0x30cc21743198632 0x38d61ef85c29c67) (w 0x38de4ef83e9137d 0xe0a6adcd5b1ac5 0x43c5b34e39999e 0x38ee425890b137e))) (q (q (w 0x38f631a88770911 0x38fe34085b109e1 0x390628d817b1365 0x390e07b80fd1052) (w 0x32361c085171919 0x390e0878e431215 0x1a8a722c41118fd 0x7b41254e478186)) (q (w 0x29a631b8a689c93 0x2d12725cc3513f5 0x333c2714e4d8822 0x393e26e89d4999f) (w 0x191a728c9f50a95 0x3dc4f34e538926 0x38ec5b58b6714da 0xabc159869093cf)))) (q (q (q (w 0x395628c89be9c77 0x1d9a72bc5a31579 0x128c0a34e5989aa 0x152c26b8da8828f) (w 0x397632486909cb7 0x373272fc3250d51 0xd044384e618d3e 0x39961a888d49cc7)) (q (w 0x165a733c38518c5 0x165e2b88575076a 0x1c1c13f808d16cd 0x3134686408d8d32) (w 0x10541c14e698aae 0x39b63088a3f1cd7 0x1174737cb2d0ece 0x39ce2cc8cfc9ce3))) (q (q (w 0x1f8a73ac4170109 0x2a841614e7780be 0x33dc30385229543 0x68c1614e798aae) (w 0x74c7064e7b85ba 0x1a8c2a686a91b8a 0xb0c13a827f1346 0x904126837105ae)) (q (w 0x3836193831f03ee 0x39f6084827f171d 0xb22706c1a31c19 0x68c6014e7f82a2) (w 0x4341938e7f0352 0x353c73e8b8f0606 0x3a0634c86b90e0e 0x279e5b6850913cd))))) (q (q (q (q (w 0xb7405e80c31805 0x1c1c0d58e010592 0x350a700c2810d32 0x1d8470a86af0346) (w 0x279c1918e010aa2 0x1c1c437890d0b5e 0x3a040f781f50d32 0x15c24f3c84b0502)) (q (w 0x1d84354855303a6 0x19403586ad0d46 0x389a700c1ab0482 0x68c3548e278212) (w 0x353c73f83270352 0x1ae43838b8f0606 0x255c2714e818d32 0x3a1616e8c029d07))) (q (q (w 0x17c216844d0fc5 0x277c425888f1c6e 0x245c34d89c516d6 0x244a743ce651232) (w 0x142456c8ac90c96 0x1f8c0c0844d0a96 0x26fc743891100be 0x27143da8b6b13be)) (q (w 0x3994447830712f2 0x230446a884b1c86 0x3a1e48c89170d36 0x33dc6c98e790be1) (w 0xdc415c819b033a 0x155c4d186310cc2 0x23a42d78e01121e 0x185c447886f121a)))) (q (q (q (w 0x5ec1918327063e 0x39f474383291052 0x2ba434c86f31152 0x1a6c5c7827513a2) (w 0x390c7328919122e 0xae646088d51096 0x1940358e0d0ee5 0x1e9455782b91222)) (q (w 0x2dac5c786f30e0e 0x2434474869912de 0x399444788a910de 0x245c34d884b1c86) (w 0x20a40bd8323064e 0x230448c8e870652 0x113473b42b991aa 0x277c4df851b0a96))) (q (q (w 0xca4414817b0572 0x399444788c11d0e 0xae642588d51232 0x258c1638b451bbd) (w 0x1dcc47c87e305ba 0x1ac038805f047e 0x21bc48688e916ce 0x7bc0fa8e431152)) (q (w 0x1a6438381f71222 0x2f47234cf78d36 0x380411f82c89c03 0xc8c17d8e7b0d52) (w 0x23a434c870719ee 0x1a6c454886f121a 0x15c267bc1ef03ea 0x2dd448985890ec6)))))) (q (q (q (q (q (w 0x243c2a685c90356 0x38dc44c85c70b86 0x7dc4888cf713be 0x245c34d82b903da) (w 0x212c48c888f1152 0xae64608e6511aa 0x1f8c0c0826f1cdd 0x25723b1c05f0b52)) (q (w 0x23e43f18181089a 0x2576425807100be 0x357c67bc517168d 0x26fc73b81811c1b) (w 0x68c3b94e4793be 0x39e60f781f50352 0x23e43f18963168d 0xae273ec07100be))) (q (q (w 0x399446a888f12ba 0x257628b8b448573 0x11344038e878a96 0x5743f182df0302) (w 0x26fc0aa815300be 0x23a434d8e8113be 0x212c48c886f121a 0x356a0aec9150502)) (q (w 0x23e43f1864b0302 0x1c402f8e7d0b52 0x3a026adc84b1226 0x245c6ad869d1c8e) (w 0x21bc48688e902ba 0x2454140884b1232 0x293c70c415d9152 0x1a6c48a89d113ce)))) (q (q (q (w 0x32024f3cd571232 0xadc19488290a36 0x170c2e385c90a9a 0x279c4ef89bf1c6e) (w 0xa0448c869b1aae 0x390c5b342b7922a 0x39f448b49199096 0x244445481ed056e)) (q (w 0x223c425815d03ee 0x235473288c10572 0xade0fb8ab682bb 0x1d8400a85530ae9) (w 0x1ab46598ca48573 0x16e24f3c27f0ee6 0x14b45a34ab78072 0x152a6adcd5f1967))) (q (q (w 0x1b542a84e199966 0xd4c0ae4e478d52 0x44355415d91aa 0x394c3124e7d832a) (w 0x1e84729c5510c42 0x1e8635486af0daa 0x15fa188c5570621 0x29a62ab863114d2)) (q (w 0x242c2db8525019d 0x212a01dc1130076 0x3a260a880cf86a6 0x3a2e41480fd019d) (w 0x38b44254e8d8686 0x3a341b8835302ea 0xb1c16b82df100e 0xc1c120824d1d12))))) (q (q (q (q (w 0xae2716c1ab02eb 0x279c00882c71c2a 0x23a471681f503de 0xae60d5886f121a) (w 0x39f20bac1f702e9 0xb240fa81ef05b6 0x23a41818e7b0586 0x279e0d5886f121a)) (q (w 0x5d44f382810571 0x2714379870715d2 0x2dac34c89d1011a 0xcf4731408d8356) (w 0x14cc5978ab882eb 0x17242e786931226 0x1dcc3af819f1b8a 0x3a2c1a1803b0d56))) (q (q (w 0x39e453483071222 0x23a413a827f057e 0x243c30b886f121a 0x279e0d181a90342) (w 0x17242c385ff1225 0x155c504857f1516 0x154431e8620965f 0x33a716c75f032a)) (q (w 0x1943554e638212 0x7bc1204e7d80d6 0x29414b421b8436 0x371401c8bfc9d17) (w 0x2ada5fec21f0b6e 0x1dcc35486d5033e 0xafc534891117fa 0x9d413b827f05f6)))) (q (q (q (w 0x243c437890d11d2 0x185c0d181a90342 0x3a363278690956f 0x242c5ab89fb0706) (w 0xd4c629884b021e 0xec4144e8f8aae 0x3a24162403b8206 0x23a47318bfc9d23)) (q (w 0x4041974bfd90de 0x1aa436986a30e32 0xec74882db17fa 0x23a45c78e8f1222) (w 0xc7c33a886f121a 0x1c1c5b58aaf121e 0x244201dc6170d32 0x7b40fb8239165e))) (q (q (w 0x2abc4878ab70076 0x1e1c4e8896516d6 0x68c0d481a112de 0x1b4e2ec86108077) (w 0x152c04383c713a9 0x23a473e884b02e2 0x11742a5471990de 0xe0a597c171156f)) (q (w 0x11745ff4bfd8c5a 0x3a3e29786929cc7 0x33a748cddf1095 0x1bb44e283071c86) (w 0xc1c74482c69d27 0x2dac34c89c50e0e 0x1b4c5eb88689d13 0x1a43b94e958bb2))))))) (q (q (q (q (q (q (w 0x1c6422688f900de 0x94c12887e3032a 0x93474a8913049e 0x24344748e930482) (w 0x245413f827710de 0x2d5c6ac47198502 0x21dc3d2838312de 0x243c2ab8a6918a6)) (q (w 0x356648a81a10356 0x7640b9817f1d21 0x18c42f0868710e2 0x155c5348a09187e) (w 0x1c1c4b2890f058e 0x245434c89d1011a 0x21c2046c8a91ab2 0x9941358175103a))) (q (q (w 0xae2534c5d91d2a 0x25a44f2897912b6 0xd4c71b42b98502 0x25a648a890f1132) (w 0x25a415c87a51589 0x7b40468a691226 0x9d44888d590e32 0x2364548281122a)) (q (w 0x5541838a03058d 0xd4c744884b02a6 0x25944f3415383ee 0x2dac4e889c5155e) (w 0x5560d58281122a 0x39dc15cc1811a05 0x1c6642589df1caa 0x54c0aa897986a6)))) (q (q (q (w 0x39b2046c8a9011a 0x1d8c4254153893e 0x23434f891306a6 0x55673e8194811b) (w 0x212c4ef89531bbd 0x254c47c476386a6 0x212c47cc0711bbe 0x22a438382c706a6)) (q (w 0x26fc55f8b1693cf 0x1ebc34c83531407 0x25e401d47af93ce 0xc7c48a87af0356) (w 0x1ebe4548281011a 0x2754348864f0ecd 0xcba4bcc17f093a 0x86c36d8e7d0e36))) (q (q (w 0x1c0c38286f10d6e 0x23a44038ddf058e 0x19d406788a910de 0x184a10dc31f12f2) (w 0xe0c438859b04d6 0x1794327865110d2 0xcbe34986910bce 0x27542cd83bb0b05)) (q (w 0x6840d5890f065e 0x1a5c34f89130436 0x23418f82fd0f5e 0x245413f8277122e) (w 0x385a046c8a90502 0xb7c403895306a6 0x22a4460808d0437 0x245c0ae8e65111e))))) (q (q (q (q (w 0xbc1d5408d91aa 0x16740f58583003a 0x25e40ba826b05de 0x377c067401d92a6) (w 0x2dac34f8913003a 0x1acc48782c50ec6 0x1c444e281a10356 0x7645483031542)) (q (w 0x390c4b481ab1525 0xd4c30b884b1232 0x244453489130d3e 0x22a400e81ed03ee) (w 0x1a6200ec8a90436 0x279438387a51406 0x6ac3b1803a805f 0x7445482c3058a))) (q (q (w 0xec1a9802e8077 0x2bf2017c01d063e 0x33c4548e431bbe 0x29a44bc891103ee) (w 0xc7c017869f1226 0x254c70b401d803a 0x230410d801c805f 0x574732888f1152)) (q (w 0x7604688d5122e 0xb0c35581ab1c59 0x7dc0fa81ef1cf6 0x29b438380c3017a) (w 0x2dac34c8b95171e 0x33e47c82c48077 0x390c55487110d66 0x5d645489151096)))) (q (q (q (w 0x2a2c347854d1519 0x7b40fb89110bb2 0x7ae4e28a6d0612 0xc7c0f586ff019d) (w 0xec34f891302ea 0x23a44258e430e32 0x245c454886f121a 0x39345e7403b922a)) (q (w 0x184a067c5190a96 0xd4c01d41758896 0xbc403403b911e 0xec1a9891705be) (w 0x230446a808d003a 0x574732888f1152 0x6042268b72803b 0x212c70b805f0fc6))) (q (q (w 0x223c00e88d506a6 0x2b3200ec15d1cca 0xfa464885c7008a 0xee1308610805f) (w 0x116111822f0b85 0x184430985e9161d 0x57622a845a811b 0x7dc18141eb811a)) (q (w 0xbbe2a786248437 0x1a42197c5571881 0x175a1d5c31f0a12 0x195c6d044558f06) (w 0x2dac55785b888b7 0x146c5ff47038a9e 0x11340bc8e188e33 0x1d8e0b68d5a8e37)))))) (q (q (q (q (q (w 0x31a23c1c5a70705 0x177c5a347af8526 0x21c622b8ab890df 0x16da447c3d11555) (w 0x11644ea48f996a6 0x24360be8e5a88b3 0x245e29488691c31 0x234a144cbe30511)) (q (w 0x17c42d491980c2 0x25e62ce8dee92d3 0x27961b98377096d 0xa260c480930511) (w 0x279e06289f70aa9 0x29fa501c0711201 0x8ac6db4a69871a 0x1c440c4a8d8466))) (q (q (w 0x2a8602f87ec9527 0x1f3a555c05f0fe5 0x1843f74abf80be 0x2c3e2d0858295fb) (w 0x184a5a9c05f0fe1 0x2f8e22785a504da 0x20025ffc9b11081 0x2ec3fb4ad795ae)) (q (w 0x234a61fc4a91bbe 0x8146ba441f883e 0x1ac635887dc840b 0x2782634c07110ad) (w 0x17c3f749e18016 0x356e02f87dc9ab3 0x38d26bac649143d 0x27bc5df4e178bbe)))) (q (q (q (w 0x99c136887e9c6b 0x25142ec893e9c87 0x395603888549c9b 0x13da72dc3ef0b85) (w 0x1a8c3bf4e6580e2 0x39de0a482f49cdb 0x3a2645f80711085 0x2d9a749c05f0fb5)) (q (w 0x41c4134e9584ea 0x3144554e9791f6 0x346f3490b9216 0xacc43f4de7800e) (w 0x3a6e08788a09d33 0x184a53bca77127d 0x9b44bc4e9d8b3a 0x146028808092f3))) (q (q (w 0x32aa74fc28116cd 0xd146c04cab8356 0x3439d4d81868e 0x1892750c00b000e) (w 0x1aaa751c28108d6 0x208a088c1110226 0x1b2c17349b7936e 0x3a966bf88888d97)) (q (w 0x1412753c64d0ce5 0x7dc5d4450588c2 0xa4613a82911176 0x13ba5d4c1f7175d) (w 0x52e2358bbf0296 0x78c5d7c22313c1 0x3aa60d58c8483c7 0x2132755c34118f1))))) (q (q (q (q (w 0x147c49f4ead80e2 0x23ea757c9411276 0xcf46bd4ead9d5a 0x3ace2d08eb18682) (w 0x215272ace551205 0x3f45264cf399e6 0x23240fb893a9d6b 0x66c0ce82729d6f)) (q (w 0x1f6c07e87ce84e7 0x25a64b487f29d73 0x360a75dcaa110a9 0x176466a4ebd868a) (w 0x1c46b886cc99ab 0x249408788cc9d7f 0x3b0e03888d29d83 0x3aaa762c07111fd))) (q (q (w 0x17643844eab833a 0x3b266028bd29d8f 0x3ab674489611d59 0x3b2e467810f124d) (w 0x17c3f2810f0fb5 0x3840c94ecd82ae 0x10bc17a4ecf81b2 0x15ee2bd86129da3)) (q (w 0x3b4e4a38b2b1285 0x250276ac3a119d5 0x140a76bc8cf03ee 0x3b4c4a24ed98816) (w 0x2c0038daa9da7 0x72e0e58da09b57 0x17ba5ddc6491775 0x3b6e0cc826b0b3a)))) (q (q (q (w 0xdc276ec24f0329 0x17c3fb4edf849a 0x25844154ee18f9a 0x153c3704ee3969a) (w 0x3b962e58b6e8dc3 0x1a92773c18f0b8d 0x18c4834ee9808e 0x7a41e44eeb8fe2)) (q (w 0x16611a805883d3 0x37fa1e4c237129d 0xaf461f494f830a 0x360619c8d80987f) (w 0x3aaa6c8c5391b21 0x1a7c6d74dff8a3e 0x2f562938bd49b5f 0x317263cc19d18f1))) (q (q (w 0x62c3224c5d830e 0x395e1bf8e568c8b 0x2d7a73cc1891cf1 0x158c22a4b5f8a7e) (w 0x158e0c4877288ab 0x337a0a5c5370295 0x5a4025477398fe 0x14e629c8dc08097)) (q (w 0x19125eac64f17a9 0x14dc31346458aca 0x189e34e878a8a6f 0xa420f5c26703d5) (w 0x8a44f042918a76 0x337e6e788508f17 0x2d326e0c0fd1d25 0x17c4284dcf816e))))))))) (q (q (q (q (q (q (q (q (w 0x3bb659684e29d57 0x1b3a777c1071071 0x51a367c7ab1656 0x59c40441478a52) (w 0x1f3a778c84d0fca 0x2d3c3fb4ef382ce 0x216c0b18838969f 0x21540b188329deb)) (q (w 0x152c4a88bd89def 0x3bee0b18b4c9df3 0x3bce5a781631de5 0x3bb277ec4d70ecd) (w 0x157c6c74eff94be 0x172c70189a7134a 0x363e4f288e8934b 0x3462780c5190a95))) (q (q (w 0x1b3e76987ab0d9e 0x37a21ec43d0e45 0x3bdc4084d1986b6 0x3bde0c082f49da7) (w 0x3c0e32185110cf5 0x3bda21ec43b0879 0x2be45804f0582e6 0x120427e4f078902)) (q (w 0x2f961948be49e13 0x3c2e40981631069 0x24f2229c4531601 0x24f641a88cb1d6a) (w 0x2ab267cc50f19f1 0x1f4275ac0f71a36 0x3bcc5a7881902d2 0x1fdc03087cc969f)))) (q (q (q (w 0x50c556884c9de7 0x343e0c78d0e9e1b 0x23ea787c0490859 0x383a788c8bf16d2) (w 0x14942804e0f8416 0x235c6a288d29e27 0x11ac1774d4591ba 0x238401488dc85df)) (q (w 0x2f841c14f1591b6 0x2a2c1128c789e2f 0x110478b4f199d8e 0x17746914f1b8702) (w 0x2a2c1128ec69a47 0x1b8637088dc9e3b 0x2382725c68b1c95 0x10ba370c8db0dc2))) (q (q (w 0x361c4694f1f94f6 0x3c8653d84269b0f 0x18d2791c3450d29 0x2122792c0a10146) (w 0x13fa793c8530a72 0x15645e94f2987ba 0x3cb61c28cd89e57 0x1a92712c44f1c49)) (q (w 0x352571c3eb15c6 0x14fc4884f2f88f6 0x275c60d491190a6 0x21342a088fa9e63) (w 0x5ec2a54ddb9bb6 0x33d41c14f338a36 0xd3c0654f3581aa 0x3ce664480d49e6f))))) (q (q (q (q (w 0x289a79dc3e9085a 0x150447f4f3d85ea 0x15044814f3f90a2 0x15044024f4190aa) (w 0x14ec4284f438fee 0x14ec42d4f45923a 0x177c5db4f47924e 0x3ba45714f4986fa)) (q (w 0x1c742a0886c95c7 0x216c2a0890890db 0x248429d88549dd3 0x3d362658bd29e97) (w 0x3d3e404853b0fed 0x2b3a7a8c4bf085d 0x11e621f80d508f2 0x214442b8a4910a9))) (q (q (w 0x3d4e5248914959f 0x1c764dd853f0e39 0x243e487853f10a1 0x26ee489853f10a9) (w 0x1e942558a530359 0x28e43c8896b12ee 0x2444519853f10ae 0x141e6a485068957)) (q (w 0x1eee2c486970f75 0x2924567853b1245 0x214a567cf4b1e8a 0x28a26a4c91f0a76) (w 0x1eec5f74a298812 0x3d562a089048f77 0x3d5e42985411201 0x25aa7aacf5510ad)))) (q (q (q (w 0x28c431c81ad14de 0x18e43dd41ad8996 0x248c29d88568f77 0x10b45208b9c94df) (w 0x29244b583cb0f5a 0x1eb62c485cb0d2e 0x2c5a4bbcc6112ed 0x2f3c0ce82331536)) (q (w 0x31942f64a498a32 0x323428c8bcf1492 0xe042058bd88bdb 0x372c71b8d1e973b) (w 0x26fc2258be7168e 0x2b6471b831a98c3 0x112c5f3854b085a 0x132478b431b937e))) (q (q (w 0x319622584cb0986 0x1f5268fca5b0a95 0x10bc1ca870d082a 0x3d663e5842c8fab) (w 0x32ea7adc1450305 0x10b41f487cb078a 0x2e8e0908ba28f97 0x2bd61f58af50a05)) (q (w 0x330e42f8cc3168d 0x210a7aecef7144d 0x13f27afc8bf0a82 0x2c021f7cb3307de) (w 0x3ba43dcc4cb0f72 0x33cc29f87e29ec3 0x210a3f1c9bb04a6 0x32a460c8c10a7e)))))) (q (q (q (q (q (w 0x229a7aec54b1eba 0x150679b88410a82 0x3d7606583511eb9 0x32a7b1c34d0195) (w 0x1aec7744f658302 0xb7c27e8bcf08c2 0x28c47a189510822 0x132c26684c31602)) (q (w 0x15047aa89df0d2e 0x30366068b328d77 0x35a617a83511ad1 0x6b425c8ceb1e7d) (w 0x3d0423089df0996 0x21a42ae8f571eaa 0x3d744ef8c0d08ee 0x6b67ae89df1ec2))) (q (q (w 0x170c7af82091e79 0x25446d484110502 0x277c2618b010d76 0x6b47ae85411eaa) (w 0x8260bf80ca835b 0x1aee2a082df1e86 0x1fda79ec3dd1601 0x210454382df0412)) (q (w 0x221a543cf370a7e 0x22a2443c1ad1e7a 0x22a679b88410a7e 0x318279fc53f10ad) (w 0x3d4a630c71d1496 0x26ec525890f0956 0x2d1c519871d18c2 0x221c48889dd191a)))) (q (q (q (w 0xf2c0d68a2b0a96 0x2a1c42b4c6189fa 0x3cdc00e88c10a7e 0x2a1c54f8c60950f) (w 0x2d1c51989dd0a96 0x2a1e44381ad191a 0x297e24b8a5f09c5 0x32345a38b45150e)) (q (w 0x3202543c887035a 0x2972630c1ad1c6e 0x2c5c42b8a390c6e 0x4f429f8c3f15ae) (w 0x309c00e88c102f6 0x3cd251cc8a91e6e 0x28e41878b170942 0x152c5a28a4b121e))) (q (q (w 0x32345a38c61150e 0x28e628081ad110e 0x1a444e2831f1551 0x12b416286370dfe) (w 0x215c3fb828105be 0x74460853f187e 0x3dc51c871d153e 0x2d144548f370a02)) (q (w 0x31845438af51466 0x6b44438c8d168e 0x32345a28b4714be 0x26f4256c1ad110e) (w 0x18e479f4887835a 0x245251cc9dd1aae 0x33ac48784ab0f5a 0x26ec24b84fd084a))))) (q (q (q (q (w 0x6b425680d50896 0x15745198a3913ba 0x12b2255c8871222 0x224425581ad1e72) (w 0x1892255c1ad095a 0x15341408aa914a2 0x4a429f8a8310ae 0x22a479b801d1182)) (q (w 0xc7c09e830f01ee 0x327428184610d22 0x221c22585ec861f 0x17b625581ad095a) (w 0x195471b830f1309 0x12ac2f68d5f1836 0x111421f888701aa 0x6b60d684ad0896))) (q (q (w 0x3cdc420853b1155 0x15840d58c5c861f 0x15d433e85b3007a 0x16d414082790ade) (w 0x359c1c285c9194a 0x3d14217870d0a9e 0x291c52989fd18fa 0x19a43d287a712b6)) (q (w 0x130c2648f4f05be 0x376c4df8697099a 0x29bc5168639061e 0x2b3a222c1ad1a92) (w 0x3d2c31c8ddb12ee 0x3b545378f450a9e 0x28b46ed89bf088a 0x11162ae81ad1a92)))) (q (q (q (w 0x25942b88ca71acd 0x1e1c3c4895b14a6 0x3d142c4854f0bfa 0x112c7a58ed50b96) (w 0x35242ae84450866 0xc3c6ed89bf0d2e 0x6b45378a2d0c72 0x12ae1ef8b00888b)) (q (w 0x12ac21644ad939e 0x11146ed89bf0957 0x26fa222c1ad1e8e 0x8247a7453b9602) (w 0x14ea104c30f05be 0x376c2228561887e 0x6b44df84cb035a 0x17b64cd8746888b))) (q (q (w 0x3d2c56287a512b6 0x31f47a2854f18ca 0x26fc2a584c30412 0x35242228ddb14de) (w 0x26fc26581ad145a 0x376c4df89bd035a 0x13244e04209835a 0x111410484cb0986)) (q (w 0x32a0d6c1ad137e 0x2e1a104c61106d6 0x284162886d015a 0x19a431b863304ea) (w 0x1df43bb870712ca 0x13347a182df0d2e 0x8243e044458a82 0xf2c2228b3b1e82))))))) (q (q (q (q (q (q (w 0x120428084fd008e 0x2f4c2a68559035a 0x3ba4599838118e6 0x6b42408f571462) (w 0x6b424084fd1e7a 0x111479e8c0c888b 0x11160d6848109fa 0x5fc3fb853f100d)) (q (w 0x150645482df0196 0x15343d28a470b65 0xe0c2c38c050cd6 0x13f463983cb1976) (w 0x82464185c90d2e 0x152c2a0891118da 0x277a32ac1ad13be 0x30fc1624777999e))) (q (q (w 0xc5c3be801d0e0e 0x153431985b304ea 0x2d143bb8c050942 0x140427e83cb07ba) (w 0x22a44ef81ad1e6e 0x2d123c4ca330a82 0x1e2423d877717ce 0x6b432a89bb0b96)) (q (w 0x2774519891113be 0x1f8a32ac54b088a 0xd4406547ad9eca 0x1ea43d68a210fc7) (w 0x195448787cb1376 0x24444ef854b0a82 0x150622289dd1466 0x15a32ac42d13bd)))) (q (q (q (w 0x4a414b819d055e 0x3cdc31980a1062e 0x12844d98a2b035a 0x3542a4847b0946) (w 0x6b42a0844d087e 0x16e202bc44513be 0x15347af8a2703ee 0x34ac5238c0906a2)) (q (w 0x19a459087a50196 0x1a4c35d8637027a 0x3034639854b0d1a 0x1a5c7ab8a311666) (w 0x13f402383cb00ae 0x3cf40d684810a02 0x11160d6848109fa 0x82423d85c90f11))) (q (q (w 0x2d142a581ad0eee 0x24444ef865507ba 0x2f5471c4541888a 0x11144ef865507ba) (w 0x150602b81ad0a82 0x35235dcc3f1d21 0x1dde225843f17aa 0x15c22289df0a82)) (q (w 0x370c32a4057835a 0x224402b84cb13be 0x15e02b84cb13be 0x111602b8f070359) (w 0x38dc4c28f2f0ca9 0x6b402b844513be 0x130c63e8dda80af 0x822222c057137e))))) (q (q (q (q (w 0x3d32104c9cf0816 0x1564632842f0972 0x152c58084c30412 0x1a4c1b280ca8413) (w 0x6ac3f1805a8a83 0x376c2138385145e 0x1e944ad84c9035a 0x13347a782df158a)) (q (w 0xc3c4df84cb145a 0x322c5e9465580ae 0x132c22285590986 0x15c6ed89bf035a) (w 0x2c0432a840b0a82 0x11147a28f4b0a96 0x6b44df8ddb0412 0x130c63e41ad80ae))) (q (q (w 0x376c4de81ac8413 0x376c2558057137e 0x376c2b08057137e 0x6b652d805780ae) (w 0x19ec2e5831b1375 0x244433487a713fa 0xeec29e8b1305be 0x142434b8545168a)) (q (w 0x273428c89dd1152 0x145428b838313be 0x206218dc1ad00ae 0x15c28d88290a7e) (w 0x28e418d4445835a 0xc6e0d680570a32 0x145c18d8b471465 0x4aa18dc057035a)))) (q (q (q (w 0x15641de8bd309ea 0x145c28c8c6d17da 0x277c4e68c7f0a2a 0x15c28a85170706) (w 0x230229fc1ad0636 0x15344ed83291ec6 0x109c1e584f517a6 0x277c4e68509072e)) (q (w 0x111428a85170706 0x14fc4dd85cb0636 0x15c28c81ad13ba 0xe64571871c888b) (w 0x145428b838313be 0x10a40d6831b00ae 0x15645e984f5090e 0x146428a8911088a))) (q (q (w 0xc6c4ef8057139a 0x15c28a865b035a 0x145c5a381ad13be 0x28543ea41ad80ae) (w 0x376c4df80570896 0x1eec7a2431b835a 0x157418d8f4b1daa 0x29bc51685091a92)) (q (w 0x376c26489d51e8e 0xc6e0d68057137e 0x102420a89cf0e19 0x26fc22584459602) (w 0x14fe0d68ddb00ae 0x15c4ea84090581 0x14fc256855b1602 0x26fc6ed84c90636)))))) (q (q (q (q (q (w 0xc6e02b8543035a 0x2ec44e784b91e55 0x127c2a28b01195a 0x27544df831b1bb6) (w 0x26fc50b81ad00ae 0x15c2a181ad1bb6 0x2f4c37e82c0895b 0x151402b453f8f92)) (q (w 0xb7c4ba87468a83 0x14ec5d8853d070a 0xc3c4df8057099a 0x3d140d68ddb145a) (w 0x3d2c29f854d0aae 0x15c4ea8541088a 0x376c256831b137e 0x6b44df84c9035a))) (q (q (w 0x26fc26580570a86 0x56c76c4057835a 0xfe01f8054835b 0x1562618f071381) (w 0x15a187c707158d 0x2cca02bc0cb06a6 0x32f2065c38108f6 0xc6e5db862f0816)) (q (w 0x64a0cbc1971a1d 0x12b62ac84459496 0x31120cbc193032d 0x2a4013453b8242) (w 0x2f12013c0ed01de 0x75c32940ef8b32 0x14f66f285990afe 0x32a1f9c40707e5)))) (q (q (q (w 0x9dc155454195b2 0x2e2c53840a98152 0x15862288b448557 0x228a329cc5b1689) (w 0x1a6c4a3465595ae 0x14e4493465b8d3e 0x249a34bc9411212 0x1a744a246fd9dde)) (q (w 0x1843f2471d8d36 0x15c788805716d2 0x15c08784ee8f13 0x1ea64b0874d0f4f) (w 0x208c40081631089 0x1a6c19483188f5b 0x241c4138e9703ee 0x1eee02b89011212))) (q (q (w 0x15c0838329195d 0x1fd43de881e8f97 0x1f2a3eac057106e 0x1ef445547e387a2) (w 0x1f543f189251012 0x1f8c41b47bd80ae 0x1ef63de869b124a 0x248441585cb173d)) (q (w 0x2b22403c0570e3a 0x1ed42db853905fe 0x26644b78aa30ea6 0x15c2e5869d1bea) (w 0x15c74a8bde90db 0x10543e48534910f 0x221a454cc550aae 0x1f2c54948c1820e))))) (q (q (q (q (w 0x221a487c3d103ee 0x20c449f83290d36 0x1f72443c143121e 0x2446422890f80c2) (w 0x103c439495b91a6 0x25d61a880de90e7 0x25de20784150e19 0x25d602b807112e9)) (q (w 0x116204804510e5 0x3462436c3d110d9 0x2302439c05700e2 0x1a7446f48c18652) (w 0x26f62078e749377 0x37a4dfcda710a9 0x5ec70c49db80e2 0x277e32d894c93bb))) (q (q (w 0x132c50988c11045 0x28866b6850911ae 0xd4406f8353110d 0x161c5a5488780ae) (w 0x7dc1a788070f7a 0x22a43dd8887123e 0x133426585430a12 0x15c510835101be)) (q (w 0x162438688328f77 0x230441b882f0faa 0x1c3438e47bd869e 0x1c3449047bd8f7a) (w 0xd3c45582df1c3a 0x2494404891d0d36 0x2c043dd84150f7a 0x13342648a211ada)))) (q (q (q (w 0x15c28485430996 0x1ef62e5888e8f77 0x25a23eac3d11675 0x268c1b8835304de) (w 0xc242a6831f04ea 0x37c76b85b9060e 0x250437e82f906a2 0x196c5b5480780ae)) (q (w 0x283435c8aa3100e 0x1a5c1e887550ea2 0x253449389091282 0x22e237ec0570dfa) (w 0x251c1a78e1d05be 0x22a44bb89390cb6 0x253440b88e50dfa 0x13242a28d6d1602))) (q (q (w 0x1eec28484cb099a 0x286c46f465b80ae 0x1eee02b89da8dfb 0x228a403c05712dd) (w 0x221e02b8655172a 0x25a602b89eb02ad 0x240a4b7c5d91869 0x24ea4edc9070d3e)) (q (w 0x248249fc93f0d3e 0x21524f5c9250d3e 0x24ca50dc8590d3e 0xc12510c9370d3e) (w 0x13244ea4a278286 0x22aa32dc65b145b 0x284c4724a31869e 0x21146f18b6a9427)))))))) (q (q (q (q (q (q (q (w 0x15c46988dd1046 0x16a519ca130a12 0xd645194a3985ea 0x1f52519c65b1176) (w 0x25dc5804a478a9a 0x294e32d88ba94a3 0x237c46d86551c39 0xd5402b8a1311c6)) (q (w 0x22a45298a51099a 0x1eb2519cda31466 0x28cc46b4a53899a 0x29761a988429467) (w 0x14245b58a0d1692 0x208446388bf1186 0x233434d80570cb6 0x297e519865b119e))) (q (q (w 0x20124efc71d13bd 0x297a537c82702c6 0x1ffa52fca33069a 0x15c2668e1d05be) (w 0x233446288c91142 0x29441a689df069e 0x297c454865b1466 0x6ac3ec465b9b46)) (q (w 0x132c32d48a98fd2 0x14b463683828cb7 0x35b432d45298a52 0x6d60da8b0e8cb7) (w 0x28ce1d381bd0b09 0x1b624ddc9bb11c9 0x381236cc4150812 0x196a24cc499094a)))) (q (q (q (w 0x36a4572465b945a 0x272e02b89ca94a3 0x214a52fcb851081 0x17646da4a8796fe) (w 0x33e4540883c9527 0x55e02b8156958b 0x13c2258c0570961 0x15c27744f180ae)) (q (w 0x13b602b84ec89df 0x12da25ac0570969 0x15c25944b780ae 0x13ce02b84f28967) (w 0x2caa211c0570845 0x15c5a64ac780ae 0x2b8e02b8b94959f 0x2ca2587c057172d))) (q (q (w 0x15c34c4b1380ae 0x274602b89d08d33 0x2662590c05716d5 0x15c3e2499980ae) (w 0x2ca602b8b8e8f8b 0x2e0a366c0570d99 0x15c5fc4b2b80ae 0x37e02b80de9693)) (q (w 0x6e255dc0571575 0x15c3eb41b980ae 0x2d0602b8b408faf 0x317a014c0570051) (w 0x15c4c14b4b80ae 0x1b6e02b86da9307 0x2db25a6c05716dd 0x15c5b34b6b80ae))))) (q (q (q (q (w 0x2db602b8cae96cf 0x38225b7c0571bf5 0x15c6fa4b7f80ae 0x2e1e02b8e2e9707) (w 0xada5c5c0571c7d 0x15c31342b780ae 0x2e3e02b8e808c4f 0x3502381c0570e05)) (q (w 0x15c18c4b9580ae 0x279602b89e48633 0x1b3a5cbc0571d3d 0x15c70e46cf80ae) (w 0x2ec602b8ee4973f 0x3b325efc0571dc5 0x15c77d4bf980ae 0x303602b8dce9813))) (q (q (w 0x3afa3d5c0570f55 0x15c6c74c3f80ae 0x317602b8f14988b 0x27c262fc0571a89) (w 0x15c5b449f180ae 0x2da61ad80de80af 0x1844216840b15e1 0x1d342784c618896)) (q (w 0x245421687b10796 0x112c3a74c8181fe 0x20d42878c808e9f 0x5cc0bd894b10ae) (w 0x204c5f389230a3e 0x132c5a3854b09be 0x136c470844b0e9e 0x27c605b89f08e9f)))) (q (q (q (w 0x1d3c482818115f9 0x2bf6470817310ae 0x9bc12f87931135 0x1d3c470854b02a6) (w 0x2c0a3a7c38b15fa 0x184c17882e903be 0x176c2ac85991c56 0x2e043b541df8bd2)) (q (w 0x236c2b781ab0176 0x361c40088d51146 0x1dac1ae82f48ed7 0x35ec721825900b6) (w 0x9d426d84df0996 0x2dec25a476b8a9a 0x2ec581c76915fb 0x200445188db0ade))) (q (q (w 0xa34145801d1b0e 0x153426f84cb0ed6 0x106c02085c28ed7 0x38c012819307ce) (w 0xa2c14781c306a6 0x97c132803310fe 0x2d941d4876b04de 0x18342ac85870b4a)) (q (w 0x2d1c0ef861110be 0x132c319862f10d2 0x2102020c4df09b6 0x28e20efcddf0d76) (w 0x136c137825f06a6 0x236c3c284b0851f 0x184414788d51b0e 0x33f45b285db0b0e)))))) (q (q (q (q (q (w 0x153426d84cb0ab2 0x2112147cb4710d2 0x3dc0b0815b1646 0xf4446b85030ece) (w 0x1d144c88aa30b66 0x228c05d84b30e92 0x10b440088dd11a6 0x102c17882e911aa)) (q (w 0x38ac2ab85c90bd2 0x2d1c147885f0b32 0x137c265854d10d2 0x632147c04108c2) (w 0x15f42258af5074a 0x132c2cc80ef0afe 0x1aee2258d048b87 0x70e12382cd0385))) (q (q (w 0x9c4146817106c1 0x60a146c36b10fe 0x2ac0a2876b86b2 0x6741158267052e) (w 0x9841af8f5a8157 0x21fc14682af0562 0x92055c36b0156 0xa2c1678e430066)) (q (w 0x16940c881c30156 0x32ec27d83e50c22 0x31ec26f840b081a 0x132c35d83a9014a) (w 0x2ae5a3854b09b6 0x1f4116813b007d 0x1cfa01fc6110836 0x26e4422407d8596)))) (q (q (q (w 0x210442888491956 0x1d144c8897d02ae 0x740ef84b30e92 0x161c2d2887f0516) (w 0xfc2f4807d0ce6 0x140c07b831702b6 0x2d1c0b08c4d0156 0x1aec23084df0a96)) (q (w 0x10431880a50b86 0x21a4265828f143e 0x1064f484b2807f 0x1f2a03ec16d1045) (w 0x1ac402d40ab8a1e 0x70e031805a8277 0x4ea116ccbb0859 0x4ee12d826b04da))) (q (q (w 0x9bc12f81c3001d 0x1c006800b1616 0x17a4216813b1b06 0x2d1c55e8cbb0c1a) (w 0x152a003c4db10d2 0x31ec003400b9e0a 0xfc336864d09b6 0x1e01f866d19fa)) (q (w 0x1a007c2650119 0xd7c06f400789aa 0x1e003874e807f 0x208c45d83290435) (w 0x4ba046c8e511ba 0x6c5dc815f18ea 0x360c0188003000a 0x1ac46bf81eb0102))))) (q (q (q (q (w 0x1694656842d082e 0x136c51a84df0c1a 0x10543a784d50a8a 0x211200dc007168e) (w 0x9843ee835f00c2 0x234c0a9801b01be 0x1c26d8cad085a 0x33dc00385430996)) (q (w 0x1d6c3a4401b800e 0x337c42084b70356 0x10b417a413b90a2 0xd4c656815304de) (w 0x136c00d835101be 0x3be2003c0070a86 0x135426581c395b2 0x7ae1b183651cae))) (q (q (w 0x15143088b9d0705 0x70a146c3710a92 0x132c26d828d06d6 0x1c30b81eb09aa) (w 0x395c56c8e588387 0x70e0e1836906ce 0x7ae1c68b0314d1 0xa3622886051791)) (q (w 0x2102147c35305e9 0x1d5435c8aa9069e 0x50c28783290fae 0x206442d884308d6) (w 0x28c2158c51f109a 0xca436289c51552 0x20ac4938809181a 0x1c1588aad0a3e)))) (q (q (q (w 0x5840b9817b02fe 0x25846ee42cf8386 0xac471a831782ae 0x5cc0bd80070386) (w 0xb3c46142b182c2 0xd3c0ef42cf8386 0x5cc25482cf0562 0xd3c00e42b182fe)) (q (w 0xac626582b1059f 0x37a1b3c35101bd 0xd34158436980be 0xea61ab80de8563) (w 0x2da220dc063007d 0x120c5a844a980be 0x217c1178b3e8a8b 0x170e1a98856845f))) (q (q (w 0x1a622f4c26f1ce1 0x32fa187c583061e 0x1d743838587070a 0x1a7c36786990f56) (w 0xd3c45a89491286 0x1b3c1a189f48d9f 0x30045a38b01122a 0x2e7c18789348d9f)) (q (w 0x1b3c77683bb078a 0x1a7c1a788b505be 0x2dc4a485e91286 0x170c5808915168e) (w 0xc3e40981611802 0xc3c3f781670b85 0x3c2c2e1430f9026 0x10b43c9430f861e))))))) (q (q (q (q (q (w 0x54c137825f1136 0x58424e854b195a 0x97e1878561061e 0x6e22b0c52f1ca1) (w 0x248c18c85c916ba 0x2b6407e8329113a 0x137441a893d0a12 0x35644658d07121a)) (q (w 0x201c35c87b50b87 0xc3c4a5869d0d32 0x226c1a98857069a 0x1b3e12f894306a2) (w 0x83426f8b431689 0x274c12f890d0a96 0x393c18781610d9e 0x2c8212fc30f0d9e))) (q (q (w 0x97c470430f93fa 0x1b3e1e3803084bf 0x2ca239fcda90109 0x255c4ea474f83ee) (w 0x1d6e5df88d68eab 0x1f723c2c1671001 0x112c3b947938872 0x1f2e31c88e48ee7)) (q (w 0x272a44dc50f00f9 0x25bc6da491588d6 0x1ac406f49278bb2 0x24f603180de926b) (w 0x279e14080fd13cd 0x1144270859d1e2d 0x319a4f4c37d0702 0x3fc4db4a318f06)))) (q (q (q (w 0x11ac27949b7821e 0x1d363a684f29473 0x60a57ac55d1789 0x39b42eb4b0386be) (w 0x5b40bc89109617 0x1424287854b1046 0x2834235845109da 0x2d9446982850e82)) (q (w 0x166446d84db09aa 0x316c46b88e519fa 0x2d1c4dd801b0c2e 0x2d0e50984cb11aa) (w 0x226e284889b0a95 0x16642ad8bdd1685 0x6c30b8cfd0bb6 0x2d0e4dd8a13168e))) (q (q (w 0x361a5aec451085d 0x12c41c28b5d01de 0x185c5a1855d168e 0x6c26588d508d6) (w 0x2b52077ca131376 0x283427683cb07a2 0x114444d80ef0e82 0x2d0c47288dd168e)) (q (w 0x6c26588d508d6 0x236a077ca131376 0xe142c385991926 0x234c216842f1976) (w 0x208c60087dd00c2 0x1d144c8897d0f62 0x211405b8bbf0e92 0x132c46a801b01de))))) (q (q (w 0x2d1c22884df1002 0x2d0c46e89bb1426 0x222401d87dc81df 0x336c469807100c2) (w 0x2d1c07788d708a2 0x1f7201dc9bb1426 0x2e7401d48899802 0x2b6400d86170996)) (q (w 0x2d1c26d80ef11ae 0x12f200dc9bb1426 0x6c4228b2f0d62 0x136c07788d715b2) (w 0x235c35d8a131376 0x6e50989bb01de 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,16712081522),(5,990906281056804911),(6,98967590600851),(7,9187564032779745763501),(13,16913006721),(14,117660227911766),(16,9187577560622870315190),(19,25577393804898231889894538207783788586574031274001),(20,4722884455657577693222),(22,954875282531164297),(23,8670987648569691291822),(31,1302574),(32,3210102794784923336726),(34,1085496717645291693),(37,3166841946425577600608726120151796729356886022),(40,7674566196924947456136),(42,9335169523211935867080),(43,4722776342873476685846),(44,130302598029450),(45,133604085973038),(62,105563922096156),(70,777502515631795554164232568879),(83,1099011914909573335),(84,8458052024947925037261734990290969),(85,4612095886679368613917),(101,8966171583096624423118),(103,9335169527060226113689),(104,968361891486449817),(106,14228791503),(109,114363102060679),(111,1425454),(113,963870386419859607),(115,1540294300586926150),(122,86871082917935),(136,122407096840672632358789126),(138,720663362091008139),(145,990912328102273183),(147,1094503917570736158),(149,132505044336838),(150,116562259992776),(155,9335169527061367193780),(157,38219483505852613669947778816893239318),(161,711654509138894875),(163,959370085461631116),(165,856757874586225719177164103711),(169,132505983910064),(170,2028404384168122559704495900844050),(171,1288047087694594070),(174,132505379938449),(186,132506722099376),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,9298240006262598221958),(207,194621209362531),(210,2089335797133173826439968242941962),(214,8744747603266630852767),(216,121510733349021),(217,10847144907794660253702),(218,1121523314097250473),(219,8892398125847945208020),(220,4722780864068108902429),(224,819750800968704134),(225,136905372688577),(226,128106460790951),(227,2332704912893443004169322554933273),(229,9335151511563211866289),(236,869298093518282912),(237,132505379897520),(239,963870386419859479),(241,128105185681579),(244,128103306305670),(245,31133455808771750302703638),(254,163425616307353245215308726278),(255,10994736874783114616842),(256,10994736881380184383498),(257,1117024664621293736),(258,1085496717980688557),(259,8966203117640938758375),(260,15503909071),(262,1080981022584717456),(263,837765199746654346),(264,1053944578930204810),(265,9298240006267967193133),(269,11585037196439035723823),(272,128452353101016640017219596),(278,9298244509318241714383),(279,1121528813870252205),(303,16241279009),(313,1080963428250927248),(322,12618090917005437362255),(323,11289920813158069854226),(324,282270278373146871828672757766),(326,72846451650959023888015566),(327,113262650851375),(328,4929100957977402257311998371291167),(330,1094477525801844870),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(341,916142128071627735384957280306),(344,136905372475553),(347,4722848401019082522671),(348,120960172171409),(352,9298240006267967611082),(359,117660697706582),(370,247605237042488134778759692312),(372,1121521114201645228),(373,1094495120404078731),(375,111829881547431942942285874),(376,9187577554575019221164),(378,113260302041135),(391,3121280),(392,9335174031210683621558),(393,9335115471767922434203),(394,986403780873633931),(395,86445058993852977741291542),(396,576493741612023834),(397,5132053817913626321131127415873736),(407,9335147005214604058805),(435,1581102),(436,11677196305),(445,14794739153262386675778),(451,16617195862012337906097615151594356742),(453,16712081617),(455,132506923425997),(457,12027664488512367419398),(463,76473561182725833286451372),(465,118211392749703),(468,1531950),(469,139104596238397),(470,73450730012249808406995078),(471,126458200121478),(476,9187577560622870315189),(479,571983915489858026226276548746),(484,1080969473349263407),(486,2028466290842674116885172300431366),(492,12175256455500821782538),(493,12175328513094859710474),(496,2028466291749516060052333485178886),(503,8117553796213143863435),(505,1053957225595887754),(507,1053968769527734371),(524,1085497264380821551),(525,10670956561),(527,113262583226439),(529,1504246261309063238),(533,114363102478407),(542,122407908650548009959440401),(545,70730204169238078947467402),(546,8523418193532327968906),(547,9335137965575863779358),(553,14430118033),(554,307042983687456028022492430370),(556,139103053684881),(557,76473745650166568704188588),(568,2332724719933924086383570313297926),(569,12470404365078758055954),(570,12470512451469814947858),(572,1094492920978464918),(582,133055739748507),(588,1094496219781619895),(590,1646745),(595,1085482422987112495),(596,12281176081),(597,129207046373583),(598,8634098657974585278602),(600,188022327492678),(601,188022327492630),(602,188022327394326),(603,1540278906820018198),(606,12886204462),(610,16711868620),(615,71032730754029767500349595),(616,14430077081),(620,16711778457),(624,1085496718383546573),(630,1558296054712647754),(631,1558296054712647706),(632,1558296054712582170),(633,1558295504352788506),(635,810742502202261534),(636,968389382498336903),(642,990912328102002771),(643,8929210537655118545042),(655,139104932995265),(657,8560329705972183711912),(660,9298244509318174711965),(665,139103053611165),(667,4243192539750297124886),(668,12765628834750780792858),(669,1058466873409265803),(670,623997044324487282064853745838),(671,623996742166846378499186073800),(672,8966171582546465898696),(674,8523382168583599734931),(680,194620672491619),(681,194621209395299),(682,10551929453568162258970),(684,15705358563),(685,16242229475),(686,16242262243),(688,139100838690973),(689,2028404386284037923462673126735878),(694,777500098112323837167787278395),(701,8892371089404491858087),(711,2454431560583041301546289728946210),(714,2535600816102142132265419658395682),(715,891425031574052344718489354278),(724,132505178193967),(725,136355080093864),(737,63144699075618250297460304142573887519),(738,129207784546474),(745,9298244509317503516873),(747,13429788193594314162220),(753,1058472916629209118),(756,132504104468625),(758,108206535633355625212993634),(759,9298244509318241452204),(772,16980582641),(785,1878064824006098994),(787,563012083009585200),(789,1121523315976298665),(790,133606435250377),(802,37783396502000237560561704),(803,13724936103172250435636),(805,1135039612953682121),(809,1090000317138518169),(810,1116998272919207993),(813,1094496220117393614),(814,111225787599529898527817745),(815,626472622208523650349258932396),(816,9298276039463032750258),(823,284758853980834193189330411567),(833,86441553801710807428620317),(843,856730678146176996341057290266),(844,3539072),(848,1783496379261190256),(849,14351864145614343323654),(850,1035945575932575878),(851,14499438098204019736582),(852,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,113262583742511),(857,3449143),(858,16624574910307145563291670),(859,3514655),(860,3547451),(861,136905372688591),(863,3514649),(864,3514653),(865,3547421),(869,297135834677144667480610062360),(870,576478346570055702),(871,92369178402950),(872,14647165183078376472610),(873,1139543212648169648),(874,3187043),(875,3186983),(876,1058467422225785007),(877,10551785325185745502233),(880,61484137663799689551095824978300895386),(881,3252579),(883,2711851),(884,3252597),(885,864793390217551915),(888,3481903),(889,3547439),(891,106108710928407),(893,14647165200672710262850),(894,136355549544577),(896,1085497266461483177),(897,4722884455657577725994),(899,3547447),(900,8707921672960638042284),(902,9150670557827942711496),(903,16711844044),(907,14228775114),(908,120410483171473),(909,136903090479249),(910,136355549028477),(911,3318099),(912,129206576603275),(913,14942313105852063088706),(914,1035926881885814886),(915,3039519),(916,15052993570294320398402),(919,262473514573395310948597170186),(921,12281397278),(922,3210102807980673679430),(923,3481935),(924,3514703),(925,1080944184179867760),(927,954859888764395660),(929,3449175),(931,13208413754460270772294),(933,136905439797450),(934,1292583126337929242),(935,4722848400468722704410),(937,3514715),(938,1139537714150506703),(939,1116991675178483832),(940,1053941280395296874),(941,12618554836696934572054),(942,576508585757302815),(945,136903090495645),(946,7302553858654636807934968194465862),(947,132505916833952),(949,7084391985955942367376),(953,108208159100010381362126946),(954,120960239001757),(955,1139544312092696783),(956,990906280116985886),(961,1085495617529675945),(962,864774693553692689),(964,4422075381112613579960434238414870),(965,130304208887976),(966,65894353330339971014918343),(967,8892199938323725557814),(968,9298275992726473170974),(969,864770300876300367),(970,287236849716500806075570118703),(975,8892375600151817486536),(976,4125806661722910743014263376384913609589063714),(977,9335169527061367455956),(979,12765561280206010277919),(980,27808651527885493341773846),(981,70376865202232),(982,864778000343957537),(983,1094498968963309715),(984,10551947485558790660121),(985,100949254004974105169363023),(987,1139539913106628796),(988,1139543761397407953),(989,11677589535),(990,896306371543924372040243961903),(991,9150670557827942686920),(992,132505916858528),(993,1139547611231748280),(994,3473536),(995,4722884453457749270607),(996,133605831188693),(997,1135012667334762611),(1002,109412398870107956041179215),(1003,12765561280206010277917),(1009,309517351981630540618521722909),(1027,3383424),(1038,1139544312226742453),(1054,11585118278274758623261),(1055,12953460790),(1070,9335169527061703000269),(1071,1121528814205984976),(1073,819735405792378934),(1074,32644945066126123295170586),(1076,16174973137),(1078,37783101309053563839307835),(1079,139104932962539),(1080,132506990731465),(1081,12281569311),(1083,133605831123122),(1085,1139544860908855457),(1086,918845935957803149),(1087,98968060395688),(1089,1135006073687965820),(1090,7822360836893427728552),(1091,74960485185570016955088918),(1092,112712828035088),(1094,74962367014719950362837190),(1095,109411771653779054783848495),(1096,16711819471),(1097,9298244509318174605513),(1098,16980582621),(1099,1058472920723611783),(1100,1094503917571096746),(1102,114852675792881974466011165),(1103,127008023109782),(1108,8486322008206566809616),(1120,73446966471072129072193565),(1148,13356379571894910541866),(1157,8043744286519219970071),(1158,14765203601),(1159,105562780590111),(1160,105563720646735),(1162,4722884447410435317786),(1163,1121528813198770333),(1164,113262582816785),(1171,1139543212648005808),(1178,113262583988368),(1182,11677589521),(1183,1117024664687747178),(1191,1819518574713471015),(1192,14228791499),(1193,139102114029721),(1194,13893189833),(1195,127007553347785),(1196,1035914785378320431),(1197,113262583857296),(1198,14832853145),(1199,2941231),(1200,10551947470165694996502),(1201,129206509478033),(1202,3449209),(1203,1094503917638443206),(1204,16926990787607296603275286),(1205,1693419988130340967),(1206,8486484160886587252763),(1207,1139543212648112304),(1208,3088695),(1209,9335174030110165172429),(1210,12952657951),(1211,9150670554528803823816),(1212,1085494517682217105),(1213,7121262966551994310710),(1214,3481959),(1215,120407261946010),(1216,120960977551443),(1217,66528239034471),(1218,1058466873409683663),(1219,9150666051479267770566),(1220,14228775110),(1221,113813212455110),(1222,16443343048),(1223,116562259992721),(1224,3547423),(1225,129758144512043),(1226,11142297321521979711530),(1227,13892198471),(1228,3506304),(1229,13960339527),(1230,819750800297426998),(1231,15503843529),(1232,13893157009),(1233,9298276039463032791218),(1234,34714767716475112885402438281566097306805923577890),(1235,13577348635934796931113),(1236,72846340956976084891861126),(1237,851278747542053002),(1238,106115087073334),(1239,121508920787034),(1240,927841582420713503),(1241,120960977207450),(1242,1139547611231568050),(1243,7084400972809868927003),(1244,12952387614),(1246,995408229403197585),(1247,8855491084563197567006),(1248,9335169527061300281544),(1249,2842939),(1250,3416379),(1251,2580767),(1252,105562915291270),(1253,576511335945879578),(1254,121510733422799),(1255,1040449725382910154),(1256,3440768),(1257,139102113759385),(1258,16980353224),(1259,1139531116141191322),(1260,139102919065754),(1261,1117024662808698958),(1262,136903157883037),(1263,138555110064257),(1264,98967590625448),(1265,120960977641674),(1266,188022327369750),(1267,284752505349182113926925770781),(1268,9335169526511544410281),(1269,1117024663614005338),(1270,1139531116476776608),(1271,2810143),(1272,3210048738393644548121),(1273,120960709157024),(1274,16980254908),(1275,1292563883072307222),(1276,1139544860908986573),(1277,139103053766856),(1278,3416445),(1279,6715335502891617730614),(1280,14315123807345938333762),(1281,1053955569616281631),(1282,18136064257745605194104854),(1283,1139547611231699122),(1284,1094504467595583658),(1285,139104395960529),(1286,3416411),(1287,2842967),(1288,1134993976173994014),(1290,127008023118031),(1291,118211460325577),(1292,1135022013384884302),(1293,1117024659587473438),(1294,7822320312742178685040),(1295,9003105606939157643476),(1296,1117024664419311718),(1297,7822356349788219818144),(1298,123615100291544634567647238),(1299,94906506713487256108621874),(1300,14832754893),(1301,990912328639307915),(1302,16980353239),(1303,13208413754460270542886),(1304,9335137998014074421417),(1305,1040455773166362759),(1306,14832697501),(1307,8633787858466026315806),(1308,12765664862997775466522),(1309,132505111175335),(1310,9150670557827942449320),(1311,16174882992),(1312,3481969),(1313,1139539913106604205),(1314,927841588460568607),(1315,109416162059945487457017935),(1316,1139547061408719021),(1317,127007553347719),(1318,94905289007684416478355482),(1319,3449203),(1320,954878032853196847),(1321,968379483605401633),(1322,1139545409590984885),(1323,8486484158686758821927),(1324,1914089222441615402),(1325,14832853207),(1326,106115354804254),(1327,819742003264348214),(1328,11179190810219624415279),(1329,136353804820632),(1330,2028404384168011861222355525255174),(1331,2170465435547780508135207559380998),(1332,108202661326189092844003375),(1333,1630414672786972770),(1334,3416435),(1335,7600761203478323535903),(1336,13651153631026661179442),(1337,38690090808156164995727385),(1338,1085496717980852429),(1339,9150639005139001606187),(1340,990912328639144095),(1341,132505379938511),(1342,136905573728361),(1343,13208332681418425950255),(1344,3121467),(1345,129207784136843),(1346,129207314800711),(1347,8634058098081557733406),(1348,13872528070709923864632),(1349,1139543212648317098),(1350,1121528813870096557),(1351,139104060407925),(1352,139102985822269),(1353,1139543212648104124),(1354,1139544862318485724),(1355,13651108582383788974135),(1356,1139531116342493384),(1357,136355885498548),(1358,139102986403957),(1359,990912328639144083),(1360,1080943082922696735),(1361,3481963),(1362,2974011),(1363,139104060407989),(1364,11585073225236054728730),(1365,1134986279256449055),(1366,981870484633411611),(1367,3416427),(1368,963853886832238615),(1369,132505044328646),(1370,139102985756733),(1371,132505916407953),(1372,1085497268072218825),(1373,11437765008663691845682),(1374,132506722140336),(1375,702640709861367836),(1376,1058466323049865370),(1377,1139544860908855483),(1378,37783396492986988307562525),(1379,68727597850680),(1380,14020088508102268911676),(1381,14765596832),(1382,120410416431258),(1383,10551803340134145040406),(1384,139104060407869),(1385,8486466158589753491595),(1386,114362766852174),(1387,1116998270905163831),(1388,14832853192),(1389,864776898751209531),(1390,120410953367706),(1391,120960239001745),(1392,118211393192086),(1393,576491542320398358),(1394,105562780590127),(1395,13577366650333239574576),(1396,3449191),(1397,116562259869774),(1398,129207314784410),(1399,7490215850328657715346),(1400,4746653365566915466453483746058440),(1401,1139544312226996437),(1402,8929278101547080401102),(1403,14765654049),(1404,129207314825421),(1405,118211594215559),(1406,235851083202582),(1407,1810641),(1408,1761484),(1409,7084337942760413921424),(1410,1139547611231781084),(1411,579425459663930110651060027592),(1412,12886335518),(1413,20605305834435705607050464214988701702),(1414,117661570228358),(1415,4722911466257004249113),(1416,1094498968963555482),(1417,70376865300536),(1418,120410617389210),(1419,139104597270716),(1420,986406529988247702),(1421,819734300642893855),(1422,819750799357165599),(1423,120410617782426),(1424,3408000),(1425,10551929440923711389721),(1426,87971601760283),(1427,120960037953681),(1428,576493191252230170),(1429,7708172398800220013494626989596701),(1430,14295892128),(1431,132505916399761),(1432,1099011915513651410),(1433,8634067138824709456076),(1434,1135037413930541228),(1435,7505387856700126030729720984199195),(1436,1085497268139204777),(1437,13356005721448725102666),(1438,109412682498185),(1439,1121528813870252208),(1440,563012083009781840),(1442,1671321),(1443,2040012),(1444,38690238400125353480118301),(1445,576524531696156754),(1446,576529479565672540),(1447,711654513233231905),(1448,1040449725517127830),(1449,1116971880478531615),(1450,262466865186225991416331452422),(1451,1139539913509396685),(1452,1139539913509298381),(1453,1099011914909311159),(1455,3210048751038095417370),(1456,129206576603341),(1457,1085494518957400233),(1458,129206845038792),(1459,576493741612089370),(1460,1499182),(1461,563016481593065532),(1462,27808651491857247890653210),(1463,10551803352778528759833),(1464,15200693646216236204092),(1465,139104932724896),(1466,16174932170),(1467,111838699131638170830815314),(1468,1139544311153000629),(1469,3514711),(1470,12765561280205473407007),(1471,4612194984014454849553),(1472,1950088878576943126),(1473,28455182449),(1474,819734302320672799),(1475,563012083009732650),(1476,819754099772031030),(1477,63145347830456800377835441619514777626),(1478,11437373169657520209951),(1479,174245343079359018887799839951105105870879),(1480,599233709292125307270466224332),(1481,139104060350652),(1482,576487143736950822),(1483,4722884429816101527578),(1484,940873120095320660024565923891),(1485,16174932166),(1486,8929291605748087439565),(1487,576527280341049400),(1488,626470808782878213465190285513),(1489,990912328303370379),(1490,1121523315976560841),(1491,12654984380961251581974),(1492,94904624852840169098043423),(1493,14020088512500852293692),(1494,76171292834334579537576138),(1495,98967926169768),(1496,4722929496602325114972),(1497,1540278906819895327),(1498,1121529913046130869),(1499,139104597409992),(1500,119861130453138),(1501,76473745663680668939780263),(1502,73450914556265487358607560),(1503,1540294300586926102),(1504,16980476117),(1505,1040455772629491847),(1506,1044962122311319758),(1507,1121529911972389045),(1508,8707921672962785788108),(1509,10588994098295986184221),(1510,1058466323251216591),(1511,1139547061408858332),(1512,1695945),(1513,9298276039463033012434),(1514,9335147007963584700620),(1515,139104530301141),(1516,8929215044004330766538),(1517,120960976576539),(1519,86446239585456102966550550),(1520,76473708761179823231574216),(1521,1121528812259319953),(1522,11585118260681968443421),(1523,120410483581133),(1524,14698537165),(1525,1085494519024705712),(1526,9298244509318241714380),(1527,114852565094406983399596124),(1528,9335151511563212128465),(1529,9335151511563212128460),(1530,2028466291749516073565333873770527),(1531,954871984868147254),(1532,708167595791243854139286085654),(1533,9150666051477522112583),(1534,1094503917571178700),(1535,927841589400092719),(1536,13758603409),(1537,29922832695026112912244742),(1538,16309305557),(1539,9298240006267967471818),(1540,10551803339584254976022),(1541,5132046386646391757549858316468368),(1542,86441406101644783734988825),(1543,3357699279667662995482),(1544,819698566514982929),(1545,133606435250389),(1546,34760602292582301121044559),(1547,12215115830),(1548,9335110968169972957372),(1549,76473745650166570851860680),(1550,10551929440373620023313),(1551,120960977616923),(1552,12214255646),(1553,896337203100432245440337813611),(1554,76171182131347190535807180),(1555,837756402579759239),(1556,1139543212648267957),(1557,1085494518957547718),(1558,132506990542953),(1559,1085494518957662409),(1560,1666456664482406450),(1561,132506990485703),(1562,132506990485680),(1563,1085495067505336465),(1564,76171477315286115515269330),(1565,1094504467595583690),(1566,1139544311555875029),(1567,4178636939805184104210838994542614),(1568,1139544311555612853),(1569,127558852821063),(1570,188030850195478),(1571,1058466873409249419),(1572,1094495670428213395),(1573,222108463186019),(1574,1085496717980950733),(1575,9335156015712461103312),(1576,8892371093253520957623),(1577,127008761258150),(1578,73450951463264434129682638),(1579,139104396075209),(1580,1139547609687875765),(1581,1090000317138518221),(1582,73148646198845037141868582),(1583,104580717454789901032243226),(1584,596757829582484924594896044208),(1585,1612416766616059942),(1586,1139543212312682703),(1587,1139543212648366292),(1588,1089957978893312047),(1589,9335174031210750632136),(1590,1135039612953878729),(1591,139104597278893),(1592,1085495067773624465),(1593,130306826453197),(1595,1914087023150121030),(1596,9335169527061702738093),(1598,127008023150799),(1599,129207314809039),(1602,13208386729564038815782),(1603,1044962122311327951),(1604,129207314849999),(1605,14430134479),(1606,1089991520709894349),(1607,1058462474557808840),(1608,8670987639222433071242),(1610,13893156939),(1611,1103511116020621519),(1612,8929215044004330725581),(1613,13208918209852317950050),(1614,120960977551507),(1615,1040445877025063113),(1616,129207314800794),(1617,106115086336030),(1618,13208413748962376736809),(1620,1139544860908855453),(1621,108202698242195238399959087),(1622,14832722120),(1624,127006881923177),(1625,16711917725),(1626,981899631557959818),(1627,1121529913046376658),(1628,9150666051479267508390),(1629,9298244509318241714379),(1632,93700311349817185785012246),(1633,1121528813870252239),(1634,1058460275534569670),(1635,1085496716705767622),(1636,73753441168080973772538068),(1637,139104060276936),(1638,139104396075212),(1639,1117010369560830104),(1640,86441553801713007995387935),(1641,851282596369686674),(1642,9335137998015349399721),(1643,869283249371987984),(1644,132505044304017),(1645,132505849684173),(1646,9298244509316631068777),(1647,8486430102296889712670),(1648,127007486197895),(1649,13355924648406880313355),(1650,1040455772629557383),(1651,133055538421906),(1652,1040449725315375251),(1653,1117024664487215302),(1654,58336611359628461123166238),(1655,130306356682952),(1656,1121530463137489065),(1657,8855148803289835233310),(1658,114363102470279),(1659,16711917787),(1661,111225898316026437949849648),(1663,1053962173465280650),(1664,129207314800841),(1665,120960171901073),(1667,10537345169),(1668,7121294492848293650486),(1669,1121530461862592696),(1670,8966176092743230144716),(1672,1139543210836074669),(1673,544755278406032920444406988938),(1674,1040448076048335047),(1675,869251356622643230),(1677,1139531116342476954),(1678,127008761233447),(1679,120410953351328),(1680,13651113095330338922551),(1681,9150670557278186627245),(1682,98416425255046),(1683,8966135548799832473746),(1684,114852675792886373519163437),(1685,1094498968963571890),(1686,73450582456316567458594962),(1687,3367548648892260790728930442054176270729756678),(1688,8523413684433464967302),(1689,127007083511974),(1690,1040455773166624934),(1691,69823804979453883109982342),(1692,111829918476942290041921591),(1693,129206173147179),(1694,129204025663563),(1695,1612416766616289318),(1697,11437499272096421175334),(1699,8855139785649448001595),(1701,963870386017198219),(1702,1121528813870399654),(1703,11585118260682304167978),(1704,114362967916701),(1705,113810192179353),(1706,113810192146577),(1708,1089950282311655455),(1709,105562780327967),(1710,139104932716704),(1711,136903963304096),(1712,1058472370632253579),(1713,13893189777),(1714,14027448473),(1716,113262650966160),(1717,13355924648408021327914),(1718,14832820381),(1719,1000293334364073782189368819741),(1720,7600896314770914394139),(1721,8855274911783164182555),(1722,76473745663672971553325268),(1723,13577366650333306880080),(1724,113261375897744),(1725,124806650757288),(1726,105563720114223),(1727,113262583857199),(1728,1139514620849135674),(1729,105565197271208),(1730,1094503917571063974),(1731,1035945575865385031),(1732,1094503917638443174),(1733,995415378779332754),(1734,1139539913509036205),(1736,12322906976431257542726),(1737,923341288442667156),(1738,8634062630277010899082),(1739,15906562251),(1740,684626313499500568),(1741,1139547611231781052),(1742,7600878270131204579382),(1743,8486321992267675230262),(1744,9335151511563211866284),(1746,1135026966354985116),(1748,14228791441),(1749,98967590600871),(1750,596758434229920705695758803117),(1751,13577348635934797389872),(1752,1085494518957547689),(1753,8892141388778314014750),(1754,139104060244156),(1755,1121528814205984944),(1756,1139547610761617589),(1757,12550651934),(1758,1139544862318485692),(1759,8633913996085943459883),(1760,6862837339606898417691),(1761,136903896195275),(1762,13355929156955920621615),(1763,118208103432216),(1764,9150404784419448447030),(1765,13893189793),(1766,113643749955257346237980728),(1768,1040418382992457758),(1769,511805950032624824711865959433723600863266),(1770,11437499272096421175318),(1771,927828389891792913),(1772,8486430115490425069607),(1775,963870386016215063),(1776,1139543210634838204),(1778,75264524642109965081100456),(1779,810742502202146832),(1780,837756396002205713),(1781,837756401773658159),(1782,981871589849776175),(1783,1085495067438088337),(1784,1094495120403939478),(1785,1094502817254269082),(1787,11437373169657520111647),(1788,869298093987987513),(1790,11437247068317056942099),(1791,1139543762806513837),(1792,117570471175457090184601610),(1793,109412398870107956040917039),(1794,1099011913835569335),(1795,1117027412125221016),(1797,1067467472507240593),(1798,136903896195232),(1799,1058470171944280203),(1800,222109000056931),(1801,1010195646232350740450671951938),(1802,123617129618052973334986786),(1803,1139539912234213546),(1804,136903157612701),(1805,1094495670428459155),(1807,1914089222441812010),(1808,1058466873409659027),(1809,1950089428668399654),(1810,1085487920612253835),(1811,117570471193471488694116358),(1812,132506923524303),(1813,1121530463808970936),(1814,549957784193497929607120731413282958934050),(1816,132506990280849),(1817,1085497266528706761),(1820,14228775116),(1821,139102986346675),(1822,8966135553199758000274),(1824,120409476538522),(1826,1067482319001608397),(1827,262474119626695491017844785186),(1828,96768768655403),(1829,9335137990317962666160),(1830,9335169524304802873450),(1831,16980353177),(1833,61816607172050968150277726847409487922),(1834,1080977170870698031),(1836,136905372696736),(1837,1062978719373934731),(1838,1139547611231649980),(1839,960671695881713977011655163933),(1840,13872496542763753201720),(1841,132505916383377),(1842,6641602578040926887983),(1843,1612416773058781222),(1844,73451135930705171090948302),(1845,130306960687304),(1847,132505111232672),(1849,136905372819687),(1851,113259361722399),(1852,247607957310063223079140941863),(1853,11437526291494759424041),(1854,14942159963120948469778),(1855,11437229051169768464411),(1857,74961924175755945094799512),(1858,2454416691398852932159992309563398),(1859,120410483196057),(1860,927843788423381039),(1861,950361788171845811),(1862,1139544311153205436),(1863,139104060145821),(1865,837748699420811295),(1868,134702188298408),(1869,6863008500583537827867),(1870,1085494517749383337),(1872,1080962878159519856),(1873,111829881506892948957519927),(1874,113262583988382),(1875,1121529913448792245),(1876,108203104088588605979025455),(1877,1035914782559297553),(1878,5801308950768048777592174132060182),(1879,8633945489401927565418),(1880,1139535513248047272),(1881,76473745618639724662497469),(1882,76472306623941944652587035),(1883,8855491099955487432747),(1884,6862891436128740794384),(1885,1080950781652107311),(1886,9334917296340881178781),(1888,9150566947541339070491),(1889,113262582947871),(1890,1035941170838364191),(1891,76473450479738993033724076),(1892,1135043461848514770),(1893,9298140900131283918875),(1895,1022435325195247754),(1896,936857584748593199),(1897,8855148809893817745441),(1898,9150666051479267893455),(1899,9298212957725321977899),(1901,9298244509318174482601),(1902,1000289707586574404256400736290),(1903,869298094524858417),(1904,711652313672310808),(1907,8670987639219748421766),(1909,1117005966950203439),(1910,9150548945242827260056),(1912,8043492068451037167649),(1913,711652313672572952),(1914,9297870667660967288857),(1915,927847636916224047),(1916,8929215044004330766496),(1918,132505916407961),(1919,9150548945243297022104),(1920,139102919458976),(1921,114852675792889122365546525),(1923,133606435152087),(1924,1094495670428688586),(1926,981871590654828571),(1927,114363102224523),(1929,1139531116342124698),(1931,76473708761179823500034248),(1932,626472622208528154501192302766),(1933,76473708761179823164465352),(1934,76473450479738993235148974),(1935,132505379922118),(1936,1085484072322023622),(1937,9335151509363249029277),(1938,133605830647955),(1939,856725236946700783730016108570),(1940,8117553796213210980506),(1942,132505043869767),(1944,5132066196407619980652129329676442),(1945,120410483466397),(1949,15772377295),(1950,120410953343179),(1956,139104597401805),(1960,968389932321726615),(1964,623996742093032377856596500680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b4041804300b1 0x10e13080828077 0x9c2077c3851311 0x31f478b42719a22) (w 0x1bf422584c30992 0x26ba44dc01b0996 0x168c58349bb88d6 0x184459f86130bca)) (q (w 0xf2c51c45a38da6 0x2c1e4e385549427 0x1d3607f874d0d05 0x60a5a1c4db0df9) (w 0x152c5a2813d02b6 0x109400d84a10d22 0xe0c24b8d1b1736 0xf7400d8bd113f6))) (q (q (w 0x10945a386fc884b 0x38ec318442587ba 0x48c5d184ad0692 0x3d2409e85eb0306) (w 0x152c63586491cba 0x327406a8bd90706 0x137c28c84d50a06 0x6c5e8889b0dfa)) (q (w 0x48e2128b75084a 0x2f4426a812d0859 0x15c2096cb750dfa 0x16cc2dc85f5047e) (w 0x153c3cb897d1546 0x1094547861e884b 0x2c14470846b0a9e 0x6c46f8b470816)))) (q (q (q (w 0x235c44d88d50796 0x2f440968cad0246 0x16941388694884b 0x17942d1860d0cda) (w 0x48c44d801b0882 0x32b446d8425168e 0x9c611b8bd1025a 0x1bf478d844b15e1)) (q (w 0x6c2d78271084b 0x4b40918bd11136 0xe0c26a86fc84e3 0x2f4400d83df199a) (w 0x17d42d94441825a 0x25f455183850ade 0x2dc259874519fe 0x11ac2a7835f108a))) (q (q (w 0x2b4c2058b0511c2 0x137c4488b471002 0x23541e5801b11be 0x236c09188d71136) (w 0x37c5e8812d195a 0x12b622088dd04e2 0x360c0c1866d1e45 0x96412d835f0c1a)) (q (w 0x2d1c2a58c610bca 0x226c00d844b09be 0x2f440968cad0246 0x110446e827101be) (w 0x6c2208425095a 0x4b40918bd11136 0x43c03e884484e3 0xce43b5407d820e))))) (q (q (q (q (w 0x109600d86910673 0x22ec235807d181d 0x37a256c42511aa 0x1f414b835b10ca) (w 0x2f5c2e488dd1176 0xc7c24b86331c76 0xe1425688e10d22 0x1bf42258b2d085e)) (q (w 0x235c1c083f50012 0xf2c26b84410246 0x6c26a889b025a 0x1a4418584a1093e) (w 0xe1425688e10c66 0x235c225842f165a 0x125c26a84d70dfa 0x226c00d84a1093e))) (q (q (w 0x12b609683cb0246 0x168e37e8c0b0035 0x9642d2caa71b05 0x1844306859d0b46) (w 0x112c5a28cad0816 0x226c00d86fd09c6 0x12b4138812d17a2 0x11ac0838c0e8b47)) (q (w 0x208c08787788bd7 0x17ae23585eb181e 0x22ea256c4ad01a9 0xe1419c88d50bd6) (w 0x1574470866d0afa 0x235c582868d0d26 0x152c2208b470816 0x168c26f84ad195a)))) (q (q (q (w 0x48c09683cb04e2 0x48e00d889b17a2 0x3fc096c9d711ad 0x27c2138c01b01ee) (w 0x200413888d501de 0x13545a38823108a 0x5e40b881610996 0x3be091854b02fa)) (q (w 0xdf41c08c7d09c5 0x110655c8cca8673 0xf2c432804301bd 0x172471284fd00b2) (w 0xe144f888008087 0x235445d8eb5085e 0x128424b8691066a 0x179c6c18e3906fe))) (q (q (w 0x25e419c8b010882 0x6c07786fd108a 0x5f40bc817102c2 0x1b3a02cc1230a96) (w 0xd2461380430336 0x5f40bc81711176 0x23745e085e70246 0x3dc2508691063e)) (q (w 0x372c56983f51a36 0x333402c854b18ca 0x6c24b837f0702 0x9b401d40438dfa) (w 0xcd44e48d830056 0x179c1fa8043153e 0x2f045698ccd0d22 0xdfc1c084a1092e)))))) (q (q (q (q (q (w 0x31946e5812302f2 0x1642a586fd0036 0x6c37e8c65199e 0x164091854b02fa) (w 0x2c1423588e08077 0x372c5f4840b11ae 0x1b1c3a184b30036 0x208c13881611646)) (q (w 0x136c26a838302f2 0x21140be8801016e 0x132c46a812302e2 0x48a01dc54b0076) (w 0x2f444ea4043889a 0x6c021803b00b3 0x10e3a985388077 0x3be0fd81f31615))) (q (q (w 0x1d9a091c03b11a5 0x150c00d81fb9782 0x185c57a42718a92 0x2468943398076) (w 0x38ec14b80a10692 0x18cc348835b06ae 0x179c22e833911c2 0x128c2508b010c0a)) (q (w 0x150c2a48767092e 0x1144138801b0bb2 0x152460287668673 0x176419c85590a86) (w 0x2352256c01b04e2 0x236c25688e1182a 0x125c59988d70672 0x48c46e87671602)))) (q (q (q (w 0x6c13885c90bb2 0x152422885430076 0x117401d86b084e3 0xc12138c27101be) (w 0xc2c35c88bb00fa 0x30142a685b30efa 0x235c1e88271165a 0x2374091803b1666)) (q (w 0x1a4418f8bd70b92 0x12843198275093e 0x125c00d8381199a 0x200405d88a28617) (w 0x184c13684248673 0x30546c188db0b3a 0x1a442e485e7066a 0x13cc03e88bb179e))) (q (q (w 0x135c2508741141a 0x48c1e88271165a 0xc2c470846b11ba 0x2ccc46b84c311aa) (w 0x127c1c08497199a 0x109626a801b0076 0xd5445d807d10c9 0x2f3c34885c9063e)) (q (w 0xf441388b2d0942 0x16140dd80df11ba 0xce42ae80e7070a 0xa1446d84d7177e) (w 0x130c46a8123084a 0x2ccc46b830b11c2 0xec24f8497199a 0x1f61c084d50036))))) (q (q (q (q (w 0xc2e10f8219060d 0xe0c58083c51789 0x12b628c8b90884b 0x28345e7850909d9) (w 0x305423587410b92 0x12b446b83d1050a 0x6c58088db11aa 0xa1646e803b11a6)) (q (w 0x1092256c52b10b9 0x12b466682850aba 0x238403e803b0036 0x25ca256cb47050b) (w 0x9c400d84ad0a56 0xa040204285850a 0x6c2b38f168083 0xa1430b800700fa))) (q (q (w 0x360a256c3c504e2 0x12b446d859d1a22 0x6c3498aa704e2 0x35fa256c2710c1a) (w 0xec06f86b1165e 0x1a441a28b028b3b 0x28fc12d8d830ca2 0xe0c1e2859d18e2)) (q (w 0x12b42f385e5168a 0x152c142801b00fa 0xd6445d434584e2 0x90403881f7108a) (w 0x16cc06f877d0de6 0x153412681a1048e 0x109451f85830b92 0xf1403e82710882)))) (q (q (q (w 0x146446b83d10776 0x275462b852b11ba 0xec469801b068a 0x15646278a1e884b) (w 0x28b462b83c5084a 0xa141a289d50a32 0x1f600d827100fa 0x77c1ab89611175)) (q (w 0x1df41ad88451322 0x2dcc2d9835f02c2 0x35d42e484110a9a 0x14ac26f84cb160a) (w 0x2d0c37e84d50706 0x9c6272801b00fa 0x25844118d810d21 0x200426588d50f62))) (q (q (w 0x13541c1852b09be 0x6c03e8b430dfa 0x152a142c1611612 0x2f14336828513f2) (w 0x14ac265803b0c56 0x2d0c37e84d50706 0x1cd2142c01b00fa 0x132c46a803b1b0e)) (q (w 0xd161e8807d0dfa 0x864009809303f9 0xd429b85b9166e 0x153c1c68c150aea) (w 0x2a8c4be88f11266 0x28342798a6d0e8a 0xf4423584b30e82 0x17e460a88da83fb))))))) (q (q (q (q (q (q (w 0x2644142834503fa 0x157411b84b30e92 0x9c4470846b0b5e 0x1bf426588d507a2) (w 0x2dc58441fd80fa 0x200426588d503fa 0x7f603e86fd09be 0x5c410ccda90a95)) (q (w 0xec5728d7f04e3 0x1bf426a83830a56 0x37c00d807d1686 0x27bc0ab41fd83fa) (w 0x140c23080f70966 0x361a142c40b18e6 0x27c41c283458afa 0x157426f88010076))) (q (q (w 0x19b477c81610b5e 0x7f446b8b9d0d1a 0x2d0c26a83830a56 0x1bf426588d50036) (w 0xe14211442580fa 0x1c4c0d08737004a 0xa045548033140a 0x10e419c88a30332)) (q (w 0xd7445d83491392 0x56453c811f0fba 0x237c46a84df04e2 0x2f641f283cb11c2) (w 0x4f407b831f154e 0x2e743498ef9163e 0x13541c1852b0996 0x6c03e8b430dfa)))) (q (q (q (w 0x942128844804b 0x2d0c1c18b1f01ee 0x1bf40fe88d709aa 0x15f4370402580fa) (w 0x1d143a08aa314da 0x200446a80b70966 0x1a34336855d09be 0xe0c29584cb173a)) (q (w 0x1bf400d8b4309aa 0xd1439a403380fa 0x211413887dd0872 0x122c0028b0d0066) (w 0x19b4012846109f6 0x2f645ce83cb0d1a 0x132c46a803b0aba 0x1bf426a83830a56))) (q (q (w 0x7f446b85af1686 0x9603e88df0036 0x2c1420881ad16e5 0x1bf426a83830a56) (w 0xce00d807d1686 0xcc42280b70509 0x2c142088b7302c2 0x23540fe88d7004a)) (q (w 0x14ac26f88010996 0x2d0c37e84d50706 0x24d2012c01b00fa 0x14ac01d835f04e2) (w 0x1bf426a83830036 0x208a019c07d1686 0x26443d88c1d1112 0x2dc4db8bbf0e92))))) (q (q (q (q (w 0x316c46b8033108a 0x177c582869311c2 0x14ac091802511ba 0x135446a88010706) (w 0x1bf45a184cb09be 0x6e00d867500fa 0xb22012c179121d 0x21a430640338502)) (q (w 0x1f623584ee8077 0x48e5ef83171185 0x4f62df84071791 0x2a2c02282250d25) (w 0x293c4e840458bce 0x29043e241598c42 0x7f605b84b2835b 0x7fa18bc50f1181))) (q (q (w 0xf41fe83db0dce 0xc143d384f3042e 0x1e6435c87530612 0x7fe08786250f36) (w 0x12da1a2c69d1211 0x188c59043db96f6 0x13cc21084b687cb 0x109607f86da87fb)) (q (w 0xb3a220c44f0c21 0x1f12256c8d5069a 0x28d477e44b794b2 0xb3c46a44ef893a) (w 0x14de00d8998859f 0x1f12176c2ed1d4d 0x201c5b8457d9546 0x722cec5cb0d3a)))) (q (q (q (w 0x5bc4e9401d869a 0x7600e88d48b47 0x10b421783dd1a29 0x3dc58845eb931e) (w 0x17e6727890c8beb 0xe0a224c44912ad 0x60459380cb1596 0x67422d46238572)) (q (w 0x1b3e1fa842888b7 0x2754293859b1579 0x13be0bb84ee8dc3 0x6a373c7391331) (w 0xf4425b46fd869a 0x1cd67118698896f 0x13ca3a0ca1110b1 0x229c458846b07a2))) (q (q (w 0x5cc52f47459156 0x1d1c46d47498302 0x440f98a648ed7 0x27143668307006e) (w 0x28b45e747799642 0x1a7c54488ae8f2f 0x1b9c3d9479b916e 0x10dc21a87288f4f)) (q (w 0x10de57e8998886b 0x104c0a047b1871a 0x219631c8b4c8f67 0x10b421783bb1959) (w 0x226e2a789329113 0x140202ac4c900a9 0x1aa227ec4fd15de 0x2c82460c32b065a)))))) (q (q (q (q (q (w 0x15f42dc49578036 0x2586444854a8afb 0x20644158b7d1041 0x248408788c892e7) (w 0x8cc3458b34936f 0x275e5c086988d17 0x27be0cc85e71479 0x1fc24f8c2811651)) (q (w 0x10924fcc7cd05be 0x271c5f244259796 0x28461408b6f138f 0x12d251ec69d1331) (w 0x16f41084a41974e 0x8461258f0f0452 0x92e34982250b81 0x204a52cc35311c1))) (q (q (w 0x7141084a5f9a0e 0x37bc220842d085e 0x716227835b04c2 0x1582108c55b1e31) (w 0x29961a1844182f6 0x1a6c4a180071291 0x29646344a798d3a 0x248a544c35101be)) (q (w 0x215c07b810f12fe 0x297c3f7492394b2 0x248c0ab805f016a 0x1fbe52c885704be) (w 0x215c5b785c31025 0xd3c45a88cb14b2 0x1ed4470835101be 0x1a6435c8991100e)))) (q (q (q (w 0x20d40bd87ee8b87 0x22d434c89910b86 0x23841a880df069e 0x3f436645c39196) (w 0x29944098835016a 0x97c2e1894b12a6 0xd3c45a8a5910ae 0x232c4708a89120a)) (q (w 0xc94032856284bf 0x68c0d48e79060e 0x252416f82c5058e 0x37c49688f30a3e) (w 0x271407e80b506a2 0x2dbc36386b30d8a 0x2a2448289531026 0xd3c45a8a5910ae))) (q (q (w 0x3562162ca65106a 0xd4406f8b730302 0x25244488a5910ae 0x252c16289430d3e) (w 0x2a24482825f14f2 0x15a12fc8cb11c2 0xac03f42c5816a 0x135c26e89c08057)) (q (w 0x54e57f815280ff 0x2d1a0acc54f02b1 0x103443e45c39802 0x204e3ad88d48fdf) (w 0x1f7241ac549085d 0xd5c58e487d9232 0x8be1c5822e916b 0x12d2465c3cb1675))))) (q (q (q (q (w 0x113421788f3870a 0xecc1da85fc920b 0x24b605d84b49247 0x10c20c7c0a1031d) (w 0x5cc42a49439316 0x58441988c9159e 0x252e32481ca9293 0x20624c5c9c7159d)) (q (w 0x1a7c3ab49c7957e 0xd144814a599d42 0x297e02f8a1a868b 0x2d4a53cc9430705) (w 0x2a3e5558a898d36 0x6045444a9f8e82 0x1d0455581730e82 0x220a544c18102e6))) (q (q (w 0x25823abc7570d36 0x1642a548838896 0x1a6c48340598896 0x2d4c34f8aa09557) (w 0x2b4e22687dc9543 0x237446d815911c1 0x148464c41598036 0x1e0e3c18abc95cb)) (q (w 0x3be2577c1bd18a5 0x2bc678084a10f72 0x208c42281650fb9 0x97e1a6825e95eb) (w 0x18ba270c38109c1 0xac400d4afd8c92 0x2c0e1c08bd48563 0x2172584c1631819)))) (q (q (q (w 0x145c5d1485d8a42 0x2c3629787749617 0x3c0a0e1c1c30035 0x10545ce4b298d36) (w 0xfbe51583ee966b 0x35523f1c50f0fc5 0x5247564a2b82fa 0x2a619080a89687)) (q (w 0x1fa4bbc37d12ed 0x1a745d8407f89be 0x221e00d888696a7 0xa12077c18701dd) (w 0x5a40134285882a 0x2d7634f8b9e804f 0x2a25b8c01b18b9 0x1a6c43240a985b2))) (q (q (w 0x156265805490cb 0x1ee2146c44b0519 0x6c14845438a86 0x1a4420a8d9a8523) (w 0x2e061d38cea8f73 0x2e464aa8cef0859 0x140a5cdc3271a51 0x1e5e28c87971b2e)) (q (w 0x1a7c41b80fd1199 0x1fb25cec1491ae6 0x2cca5cfc7f10d3e 0x1d9c2288497199a) (w 0x1a6c3f84ba39e02 0xcf45bc4ba78fe6 0x233434d88ce96f3 0x2f060b2882a9763)))))))) (q (q (q (q (q (q (q (w 0x2f2e41b869f1065 0x2f46464869f1199 0x21fa5eac30f0cfd 0x78c3064bdd9c76) (w 0x17142ed813d0c22 0x216c765869683c7 0x2f7e16f8b128d2f 0x212447d810f117d)) (q (w 0x303e07f881e981b 0xa2260ac14d0a71 0x313e16482c7053e 0x216255acab5111d) (w 0xc6262ec8511b9a 0x6ac39a4c618286 0x2c1239ac80d0ffa 0x2012582ce5d0466))) (q (q (w 0x23ec45388bf058a 0xe342584c699092 0x31c61528d6e98d7 0x31d62df878b0b8d) (w 0x272263dc4c90e19 0x2142090c121023e 0x1e7a640c8af018a 0x20323cfc49f15fe)) (q (w 0x31ac25988af0176 0x320e23084b298d7 0x31d41dcc64d0771 0x2ecc6ce8c809927) (w 0x12c466f84b30962 0x47608e897e9903 0x326642581df0f61 0x2632653cc011601)))) (q (q (q (w 0x1d024c6c52f1596 0x16643cf4caf800e 0x32fe1a78844997b 0x31843da8a0d1715) (w 0x332e0a188071642 0xd34667c3171085 0x216c56c884d195e 0x185c51a881913aa)) (q (w 0xd344214cef908a 0x201c3da889d19f3 0x33bc42a89bf0d3a 0x216c2848127108a) (w 0x49e51a881913aa 0x50c3eb89c31551 0x137c3d649c38652 0x11ac4e1884299df))) (q (q (w 0x2064265884b1b76 0x2b161408ac499fb 0x2b1467fcdbb1085 0x142467e88591a0b) (w 0x28d440c8ad9109a 0x32fc09388571082 0x72093c9d510b6 0x34144204cfd8996)) (q (w 0x206442d8ad9109a 0x215c4ea8859146a 0x10b44244cbf997e 0x2bfc656884b0f8e) (w 0x214456c884d0996 0x6c65f8857024e 0x33e2682c34f0f8f 0x132c425846b1386))))) (q (q (q (q (w 0x216c56c884d0a12 0x215c51a881913aa 0x1f1c6828841197e 0x153463b87c48f8f) (w 0x2d942df858719be 0x10542048cc909c2 0x32bc4288ad90702 0x212c3e3861713aa)) (q (w 0x215e5a381270996 0x2f544e1c32919fd 0x216c28488570c6e 0x27546578a351032) (w 0x227242bc7c70c2e 0x210c1948c611a76 0x18c1e580df06ae 0x1e9c21187d110a6))) (q (q (w 0x2f5640c843308ba 0x17244e1c9c30d01 0x337c5ea88190e1a 0x201c3da87c50e6e) (w 0x215c424865b1096 0x21443e38617195e 0x21344ea885b024e 0x2f562848a3515b2)) (q (w 0x112c5968e6b0e19 0x2f5642b812717aa 0x206442d85091385 0x1f1c30b8caf146a) (w 0x49c42b870d0b92 0x32bc187854713aa 0x2f543e389d50c2e 0x163436a88c0861f)))) (q (q (q (w 0x212c5348cab0aa6 0x213c41d88490cb6 0x21141a788410c2e 0x210c36c80df16ca) (w 0x19fc1c188530652 0x142431b84a516a6 0x214451a881915b2 0x25f440387b5024e)) (q (w 0x216c42a869d0f8a 0x215e3e3830f13aa 0x216429f854d0bd9 0x214456c865b0996) (w 0x1a743e2897d024e 0xc3c4ea885b10aa 0xea4421453f8f8e 0x21642a680208bdb))) (q (q (w 0x313a5eaca2f0aea 0x6ac5ea8391095e 0x210c24c88410bda 0x13b42788143020a) (w 0x211c5b2842d0796 0x206456c884d0a12 0x28f43a98617146a 0x1a64383812710a2)) (q (w 0x215434e87c512fa 0x1f1c18789d510b6 0x41629f884b10ae 0x12be15e81ab17a9) (w 0x210466782f90e65 0x206456c884d095e 0x25f40938851146a 0x216c42a869d0f8a)))))) (q (q (q (q (q (w 0x1f1c42b830f13aa 0x1b6424c8382895f 0x158a24cc3171086 0x227418584f1007a) (w 0xca40a18c61144e 0x69c0d783571086 0x37c24c884117aa 0x212c0828cdf095e)) (q (w 0x142442788470a7e 0x28d440c8ad9109a 0x49c4288a3d0ea6 0x1a6435c88070f6a) (w 0x215434e87c512fa 0x1f1c18789d510b6 0x26fc4e1410590ae 0x28d440c8509020a))) (q (q (w 0x215434e88070f6a 0x2bfc18789d510b6 0x49e1ad88b2820b 0xc2e16b834f0f35) (w 0x238a24ccaa11435 0x6c46f88db19f6 0x14fe2e58d76895f 0x17b607f81431041)) (q (w 0x20c236ccaad1186 0x21a399c7eb02ca 0x2ae2016c269005a 0x167c4ea47c78bce) (w 0x215e0fb83188b3f 0x34e24e1c26b1d39 0x29b44e28aa91522 0x17645eb8a30944f)))) (q (q (q (w 0x2ab674d88aa9463 0x2f561c2888d1b0d 0xf443e28aa30b65 0x313e00d88d711ba) (w 0xb7c40f834f1045 0x1f741e4865c98c3 0x283c3eb465d91be 0xeb2507c46b177e)) (q (w 0x31843fa43ad800a 0x3060608dfc98c3 0xfee1fd84030b65 0x100e0ea81cd0ae1) (w 0x3c92125c5e10495 0x14c474645e18aae 0x10244e7865a8a63 0x31de2f286930a42))) (q (q (w 0x70250aca150cb5 0x28542408afb18a2 0x91c6bd86510d22 0x28fc3e385831476) (w 0xe0c1cd859b185e 0x78a0e0c9f518ee 0x367c45841e3989a 0x28fe0fb89949477)) (q (w 0x2bee6448d010705 0x2722628c01b0d31 0x1dd2066c0cd01a6 0x75c6f240d3946a) (w 0x1eaa3bacd4d1b6e 0x15c42a987611c2a 0x3aa263bc7c512fa 0x13bc3c24caf8b12))))) (q (q (q (q (w 0x304c5fe47858fba 0x12a625487dc97fb 0x261265fc44d1495 0xa4471e4cc98362) (w 0xf7446e855911ae 0x292c216838307be 0xd74422898f19ea 0x333e1ad80df069e)) (q (w 0xa443a785f511ad 0x32fc2ac887704ea 0xd74422801b11ba 0x37c1a783551176) (w 0x3324613429186b6 0x17d61bf8ca108f6 0x332622681791659 0x20043d680b700ad))) (q (q (w 0x332424f890d19f3 0x333c14885f511ae 0xd7442288d50036 0xa461a783551176) (w 0x333e422801b19f1 0x333c48685091229 0x208c07e801b11ae 0x236a667c34f108a)) (q (w 0xf2c65f81f70e06 0x333c650850711ba 0xd7446a801b184e 0x23841ad80df1176) (w 0x33241a783550522 0x23740fb87028a0f 0xe0c46d83cb07be 0x263c67a8a4b085a)))) (q (q (q (w 0x37c14888e10a0e 0x6c1aa835b1176 0x13ca148c34f1392 0x2112283c46b021e) (w 0x1f741ae835b06d2 0x2b9a148c34f0522 0x180a1b4c8df0792 0x1e4462e41ad835a)) (q (w 0x213417788528c07 0x9345ca470390a2 0x19243dc4ae783da 0xf7e1ef8c908f73) (w 0x2d92613cb7b0965 0x141484c5d89aa 0x3142664c4cb0006 0x38427c4c51869e))) (q (q (w 0x13e668089fa81c3 0x294a667c49108e9 0x28ac57a4cf5869e 0x33ee1a78cf98f5a) (w 0x79e2bf81e71971 0x134267fc29f1c59 0x1194415882915f2 0x15445a5846108ce)) (q (w 0x17542ca86af0ec2 0x20b45b58865054a 0x20c434f88251036 0x754630863916a6) (w 0x260c34f86690cca 0x201c3d246698c72 0x20dc34f86691053 0x34060bf88228cd3))))))) (q (q (q (q (q (q (w 0x20c42858c5b1055 0x209440d85cb0b2a 0x180418f8ede9057 0xb5c16d882b0cfa) (w 0x13342198ac70cca 0x142430b854b168a 0x201c3da87a50f0e 0x207c31c8d010d3e)) (q (w 0x20dc3348823069e 0x19a46308ac68cd3 0x35942a54669906e 0x265473e8e109057) (w 0x9440aa4c6183ee 0x5567018c61049e 0xbc2020c46b0081 0x1a4463785591d66))) (q (q (w 0x19242958d751e92 0x2152178cb4709aa 0x349a630c85b1682 0x353225fcd31097e) (w 0xe8a680cdab1af6 0x341669a8d37003e 0x334a687caff1429 0x5ac08a4d15890a)) (q (w 0x5ae1d08a78822b 0x1d7c31f85511695 0xf4c1e886ab079a 0x51c029839e87a7) (w 0x152c6008da9131a 0xb7c4fb439f8a5e 0x2d1a4c6c0b50db6 0x9ac3c149f7964e)))) (q (q (q (w 0x113444482b894f3 0x127456c8efc9a33 0x34ee67b8e589a53 0x23e63e28aa311f1) (w 0x1a4a6a0c06b0ac5 0x23826a2c3370bce 0x244279425f84be 0x26643a9810b0d9a)) (q (w 0x352616f82c691c3 0x2a522bdc57b085d 0x5fc4154d559c96 0x11b405f83fc9aaf) (w 0x10fe21f8cc487fb 0x33162258d4d1dd9 0x18825f0c37d17c1 0x41c4114d598cee))) (q (q (w 0x2cde1e58b369acf 0x1bec13e84690c49 0x11543bf87810d46 0x8740e985f70bae) (w 0x2e541da8039002a 0x29b43e2897d190a 0x153c2be83ff1642 0x14244608baa84fb)) (q (w 0x5423085010d46 0x7f407b80fb01f2 0x26445bd82e302ae 0x10dc56381630f6a) (w 0x207c40386991332 0x218445288ad1156 0x201207cc34f17be 0x18dc18d40fb8956))))) (q (q (q (q (w 0x130c06a8b011306 0x319440884c90ab2 0x20342658815100a 0x195411c8b688637) (w 0x1f341d98b27145e 0x8540ca843d0e46 0x16dc153864303a2 0x260c5ae8b410bfe)) (q (w 0x200c3fc85890b96 0x201c3c383f91016 0x1a6c3e28aa312fa 0xf2c2658815101e) (w 0x20420e8cb010812 0x132c20581d10e1a 0x201406a8b010992 0xc6c40b880d0986))) (q (q (w 0x130c38b880483a3 0x10ac3a341d183a2 0x35434f87c512fa 0x132c40a84c3100a) (w 0xa9410b858e842b 0x2a8c332867d0b6a 0x1f1424887a50f6a 0x2b1c4328b4b100e)) (q (w 0x205c2e486390d36 0x200c3fc8f1b0e1a 0x20342a7881507f2 0x102c5e788168473) (w 0x260c10a86390812 0x97c2a782391022 0x2054264880d03a2 0x201406a8b010996)))) (q (q (q (w 0x130c63e880f0986 0x201406a80fb100a 0x366402d40fb8986 0x196c4008351164e) (w 0x107458084c91e0e 0x18e44c1405b81f6 0x97c4e0881703a3 0x130c264805b102a)) (q (w 0x31ea02dc4cb101a 0x16c40888690bb6 0x16e2618b010996 0x199210ac36b1001) (w 0x8543e042399052 0x21a458085db0c22 0x18e411c42158986 0x205c687869b04be))) (q (q (w 0x161c10a89d515b2 0x205458084c909c2 0x1ffa10ac05b0996 0xca411cc801069a) (w 0x1fd462a825f16d6 0x28d456c8415102e 0x2dda18dc50913aa 0x165435484670daa)) (q (w 0x8e210fc639043e 0x142c3918195064e 0x1fe4152821f10ca 0x2744527880b1006) (w 0x87e2c981d50d3e 0x17542ca872319fd 0x87c33f867d0a16 0x18e440588030ff2)))))) (q (q (q (q (q (w 0x274452788070f6a 0x87e2c981d50d3e 0x12e430f854d19d5 0x87c4048af908c2) (w 0x27443d28a4f0cca 0x97c31c8ac7100e 0x159c2d78b0107f2 0x132c40a869f00b6)) (q (w 0x30e210fc2151022 0x19d410f888d0972 0x16c26184c90996 0xd444004215842a) (w 0x92c1f3830d041e 0x1a4c2ab85bf1412 0x85440b89c10bbe 0x107402d831b0986))) (q (q (w 0x2c04265881501f6 0x3854709405b8992 0x2d4c58986650a16 0x1f5425b81f10c8a) (w 0x1e1c2e589a70f4a 0x1a7c3e28aa3100e 0x1f341298b7e83e3 0x7c44048ad9164e)) (q (w 0xfe440588030ff2 0x20020f8c34f0ffa 0x12042b64215869a 0x20442e4803a843f) (w 0x19942ce867d0b0e 0x87e10f825e8473 0x130c11c86370c72 0x2b643ff84cb102a)))) (q (q (q (w 0x1e9434c86b90992 0x203c10a88070f6a 0x7c41b3423980b6 0x20040bd87671022) (w 0x2c0411c83290fea 0x3ec26588150986 0x1ffc2b3805b101e 0x7c62648ad9042a)) (q (w 0x132c3cb84811a35 0x102c78442398992 0x27c418f825f0d26 0x1ff43fd81f710ae) (w 0x3dc400834f06a2 0x2c040f888170472 0x16c10a87ff101e 0x18420f8c4c915b2))) (q (q (w 0x21a42f2869306c6 0x1a6c34f88171022 0x132456c81f10036 0x132c40a84c31602) (w 0xd4403187fa83e3 0x2c0459387cd01f6 0x364211cc4c913aa 0x261c3e283850e6e)) (q (w 0xc6e2f9869f0872 0x3bca11cc2391001 0x20041d9cb2702e6 0x3ec58083e78f82) (w 0x10f61948b6a8857 0x28d450a87f504be 0x1324434842b0a12 0x1ffc26588150986))))) (q (q (q (q (w 0x8e440b81f1042a 0xc6c5518a468857 0x329c3e6869b0f8a 0x20442e58b490fea) (w 0x8e440b869b0856 0x1ffc0f8880907a2 0x132c40a84c9042a 0x7c607d805b101e)) (q (w 0x200210ac6390b39 0x1f34053865b164e 0x2d044c184390c6e 0x3ec407841d1602) (w 0x20542c4805b0ab2 0xc6e0f8880d0996 0x18bc318834d1a29 0x260a215c34f0d22))) (q (q (w 0x132c40a842b0c6e 0x16c0f88559101a 0xc6c40b84c913aa 0x200218dc8011022) (w 0x18e440b89d51586 0x204426489830c6e 0xc6c12f84cb102a 0x16d2215c1f1101a)) (q (w 0x1ca435785cf03e6 0x18ec55187470712 0x1f1457482a70806 0x1ffc4e887ab1306) (w 0xc6c12f854f0856 0x1fe4408869f0b12 0x2c041fc880b1006 0x203407d805b101e)))) (q (q (q (w 0xc6e265881503e2 0x1884140827b05c9 0x2ba45278b9b0806 0x18e440389d10f6a) (w 0x2f8440b869b158e 0x202c3fc825f0a9e 0x1fd2215c815101a 0x142428887c102f6)) (q (w 0x19ec2e4870c88ab 0x163a234c8150d36 0x11a43fe845505b6 0x19945cd8801069e) (w 0xfe440187f91626 0x2c0418d84c310d2 0x201c3da87a50992 0x16c40787ff0d36))) (q (q (w 0x132c40a81f1101a 0x29c32d83e688ab 0x107440b84550c6e 0x21a43ff842b0ab2) (w 0x3ec0f8831b0986 0x132c580805b101e 0x132c0f88b0117c2 0xf9e261831b10d2)) (q (w 0x1a6c1aa86551625 0xf9c1a68815102e 0x1952215c4cb0472 0x1fec3e087350766) (w 0x18c41ab865b04ea 0x18e412f8b5b014e 0x205c34d842b0c6e 0x156418d83e70472))))))))) (q (q (q (q (q (q (q (q (w 0x3ec20e805b03e2 0x16e2658b01102a 0x1f52053c6e71b21 0xca45b340fb8a9e) (w 0x172444741f18d3a 0x2e5c27383e48473 0xc6e31c828116d6 0x1a3a1d9cd8504bd)) (q (w 0x1d4418f8aa30472 0x7dc1e8853916da 0x4566a581148473 0xe0a1f3c7b904bd) (w 0x2e3a215c98f142e 0x9fc0aa445583ee 0x1bcc551828104ee 0x55634c87c508aa))) (q (q (w 0xf92234cd2b04bd 0x138614089f117b6 0x139e55f8dc10d99 0x6045b98059127d) (w 0x17c48087eb089a 0xd4c00d456d80e2 0x281405d801c8b1f 0x20c408383290996)) (q (w 0x24c40d58e59122e 0x137c48f853d101e 0x185c1408d3b0aba 0x147c00382b11d5e) (w 0xd3c45882370cc6 0x26322eac93b0036 0x5cc41888530286 0x6c1a788b102f6)))) (q (q (q (w 0x187e2b6801a8baf 0x10231dca2d0f81 0x175c31d801d0176 0xd3c458828105be) (w 0x14645d145d78036 0xd4c429464580b2 0x6c30fc61f0cf7 0x12744ea8efc8d5f)) (q (w 0x1a6c3578ed68dab 0x8dc46385d514ee 0x2502357c01b069a 0x6c357869d0ada) (w 0x2f422b6c01b0cf6 0x6c1a684df0daa 0x19ec26f8bb08cf7 0x15b40fb801b069a))) (q (q (w 0x1094235801c8cf7 0x230c48b88210996 0x232469d8e59000e 0x36fc76b8bb10d3a) (w 0x1ffc1a98843069e 0xd342b681f70cf6 0x58c41044258036 0xd4c6ae8e888cf7)) (q (w 0x6c1a6856d03ee 0x16474446af884a 0xd4c21286af17a2 0x15b40fb801b069a) (w 0x1abe5558908884b 0x18c5d346e780c6 0x1fcc34e87ec8df7 0x216c34e88548e1b))))) (q (q (q (q (w 0x1c5e05a805a8d3b 0x1cd6386805f0d39 0xd3c459869f116d 0x5cc6f547478036) (w 0x7dc00d86fd0302 0x2052212c4250ada 0x3aa22b6c8170d36 0x29f43a8c99512be)) (q (w 0xeec2c189588eff 0x1ad40d081ab13aa 0x77a3c0c01b06a6 0xd3c31d8797968a) (w 0x1a3c30387810036 0x2f7443f852b0566 0x10941a9836b107e 0x9bc135824d04ea))) (q (q (w 0x26523c0c01b04ca 0x1d5c29e872514c2 0xb5c156878f1af6 0x9d42128237069e) (w 0x6c132826b049a 0x22e434d88b68f9b 0x5cc1588a9e8feb 0x17c45447f98036)) (q (w 0x77c2a586b5061e 0x19cc26584db0c16 0x20fc54f8e2b09be 0x1e043e687f906a6) (w 0x9ac13782651d32 0x9d4212801b069e 0x17c386460b849a 0x6c1a987348ce7)))) (q (q (q (w 0x1c444483448f03 0x1e046d489f70f9b 0x6c1a9869d09aa 0x1fee30589df0f03) (w 0x200e00d81811541 0x28845cf82691971 0x9044ca805f0342 0x2e7418487130de2)) (q (w 0x18a45e88a1b0ac2 0x72c15982991296 0xd341a9836b107e 0xd3c126860b0ff6) (w 0x72e13a84250036 0x6840d581e71441 0xc2438886b30586 0xdc42b082d7173a))) (q (q (w 0xd4c50d834d17a2 0x286c40187470036 0x3a620f3c01b06a6 0x18442f385e50f06) (w 0x18a432781e710d2 0x2a945d441e784ea 0x24fc50d89eb0b6a 0x15642e486e117a2)) (q (w 0x18bc34786910a9a 0xa5c05281e7162e 0x9d4212834f0532 0x6c1a9834d0396) (w 0x27541de8ed083cf 0xdc40c085470c26 0xab41598e3b1b42 0xd4c0e581e7033a)))))) (q (q (q (q (q (w 0x1ee45a341e78036 0x147c22d82990567 0x6c1a6834f03ce 0x151e1be8de083cf) (w 0x14f471586290ab9 0xac433883708c17 0x192c7ac46298036 0x1d0403886af0c97)) (q (w 0x184e2d486130c52 0x10bc0f282f31679 0x604226808706e2 0x1c402f83450e1a) (w 0x79600d89df0d3a 0x6045158d051989 0x1abc5d38beb0af6 0x2cfc3a0807100be))) (q (q (w 0x7942d486131126 0xd4c11b801b069e 0x6c0e581e703cb 0x28d43d983828397) (w 0x19ca0f3ce190782 0x79c1a582310e7e 0xd344ef869d09aa 0x79e00d836506a6)) (q (w 0xb2118c77712c1 0x36a4042854b082e 0x8c600d823105ea 0x36a42a5852b0059) (w 0x8c443f402d8036 0x25c0f383411606 0xd9466982990142 0x6c1a7834d06a6)))) (q (q (q (w 0x6c1b181cb055e 0xd3414c41e78396 0x6c1a780070c2e 0x8c60f381cb055e) (w 0x1d5c11983530831 0x79c0e582af0036 0x29476442f38462 0x3b6c2ac834f19a6)) (q (w 0xd3c3fa43458036 0xd4c3a0434b8036 0x72c37e834486c7 0x8c611881e705e6) (w 0xd3c11886fd0531 0x8c60e582af0036 0x1c305877f0e49 0x1e3c3ab87591d32))) (q (q (w 0x9341b6822b04d6 0x8dc00d834f0462 0x79c0e582af084a 0x6c135800c8463) (w 0xbce28c8500801b 0x1a1c2a587011ded 0x18bc2d4801b0d12 0x21fc2d48e9d0ab2)) (q (w 0xa640528353001a 0x8c4199834119a6 0xabc00d834f03ce 0x54c72c400d8396) (w 0x1fe400d8353153e 0x24e434d89368397 0x8c62258e6e83cf 0x6c14cc05f06c5))))) (q (q (q (q (w 0x152c3458e30868b 0x72c22e801b0302 0xd8e0c087f88397 0x72e00d81cb03c9) (w 0x157429e83531d55 0x6c1a780070c2e 0x14f445481e5846e 0xd3c00386170aba)) (q (w 0x6c0e5826f046e 0xdb40d5883e86db 0x229a1b6c01b0396 0xf2c1e883850256) (w 0x34ec2dc85751156 0xd3c45888af1476 0x231a095c0070036 0x105e00d85d5069a))) (q (q (w 0x161c2e484d50075 0x1c2a787510b6a 0xee12086ed155e 0x105c01d81e50fd1) (w 0x1bbc5578ae90256 0x14f41b682410dda 0xd3c00386170aba 0x9343fc85f3046e)) (q (w 0x109400d81cb04de 0x4ae31a825e8077 0x6c0e5826f0df5 0x220c35741e58076) (w 0x9bc3fc803b03ca 0x26a201dc01b0396 0x1d541cc83bd06d6 0x27542938059085e)))) (q (q (q (w 0x375a0e5c03b0036 0x54c13787e106a6 0xec505801b0396 0x381c1dd8ed082a7) (w 0xdbc2f286911602 0xae40ba81730c1a 0x147c02c89530896 0x6a0e5c03b0036)) (q (w 0x2e1a984a70016 0x72e0a9801b0396 0x2e0a9800b0035 0xf1463284c302d5) (w 0x5ac703887a82d7 0x2c02c8953078a 0xec28f81530396 0x30d46da400b8036))) (q (q (w 0x17c1a984f682a7 0x54c13782651bce 0xa3a0b5c01b103a 0x2c20e801b04de) (w 0x77c038813a8397 0x26415d835305ae 0x118424486e1168a 0x149c32d801d0c66)) (q (w 0xd3c3288b79162e 0x2c20e801b001a 0x21dc0ed413b8076 0x17940e5813b1af6) (w 0xec006816b0bce 0x6c1a98e64801b 0xec2f3800b0277 0x1a4432c81da82d7))))))) (q (q (q (q (q (q (w 0x203a0e5c03b0bca 0x50c11c8e4d0bae 0x6c01d851f0be6 0xb7c33741e58016) (w 0x247c492891d1012 0x147c1a781e51156 0x7962e4801b0076 0x2d140f2834d1d11)) (q (w 0x146429786850dc2 0x107400d81cb0a12 0x163c01d85e50016 0x36006825f02d6) (w 0x9bc1a980f50015 0x38c2006c01b001a 0x6a0b5c01b04de 0x3c9a0e5c16b051e))) (q (q (w 0x72a0a1c84d0286 0x36006800b083a 0x341a0833d0275 0x36005801b0076) (w 0x275443485a70c29 0x3413585270d16 0x152a09dc01b0076 0x1c403185a919ae)) (q (w 0x2c2c781cb8036 0x150412f413b8276 0x1e0c29381ca83cb 0x9ac2c7800b0a8e) (w 0xec006813b0036 0x362b183028017 0x11842a6861d0255 0x41c4ec89ea8077)))) (q (q (q (w 0x18c4ed413b81ee 0x357434e41cb973e 0x17c6ae870c8473 0x1b1211cc2f50472) (w 0x1b640918ded144e 0x2c9c4ee8b4f050a 0x22543498b4713ea 0x741a682b304be)) (q (w 0xd3c1a984cb03be 0x3a4a147c4df0036 0x22541478b47164e 0x1ad2147c01b069a) (w 0x2144679857f0342 0x2d1c1408795164e 0x19b414781df1086 0x172431b84df0996))) (q (q (w 0x157444a86930d22 0xd341a982b304be 0x2c212801b069e 0x27da147c01b0c3e) (w 0xaee0c08b7308b2 0xa3c00d834f1636 0x6c1a7828f1946 0x2c2c78238851f)) (q (w 0x6c1b2828e86db 0xaec00d428f86da 0x17e417b428f851e 0xd041a7826306e2) (w 0x1c468c89da84c7 0xa3c00d805f173e 0x163c50d42f78016 0xa3e005828f05ee))))) (q (q (q (q (w 0x6c1a0833d14b1 0x13546d487cc85ef 0x6c4fb83530d3a 0x1cd4005828f13be) (w 0x6c005828f06a6 0xa3e1a185608017 0x1e0415d83530471 0x176c38442398036)) (q (w 0xd34434800f0a6a 0x32f42ad84d50a3e 0x396448b86171b4a 0x8e428f80070386) (w 0x1e00d800b046e 0x3b82007c45d186d 0x1c00d81730302 0x18843938b6e8387))) (q (q (w 0xa042b2855f109e 0x267c70b83828473 0xdb600581ed05ea 0x68c3888a4f0f41) (w 0x17c35a83091076 0xc94190823906da 0x19d42b386630b5e 0xc4412f828104a6)) (q (w 0x94e00d834f0016 0x12c28484db1831 0x6a43608b7b188a 0x281438a81850346) (w 0x8e414082531552 0xd3c005831104be 0x316c387404b8036 0x41c07e884d04a7)))) (q (q (q (w 0x5ec0c089c70096 0x2c18883650386 0x1c0b981df09aa 0x5cc6f4801b069e) (w 0x394a025c01b000e 0x1ba41408a6d05b2 0x232436289e70dc6 0x252441988550d42)) (q (w 0x1ea21b6c1610036 0x1b142358a270a12 0x94c5b780fd0fca 0x12c3ed87cf19ae) (w 0x16bc00e81df06da 0x5ec0c081610cc6 0x159c0e182b102e6 0x2c188825f0cea))) (q (q (w 0x1c00d84d5069e 0x1cd400d834d0996 0xac400d81730302 0xf7c5a3404b800e) (w 0xacc2ad88910e42 0x2c1b286fd046e 0x6040b982b10e6a 0xbd4025801b000e)) (q (w 0x6c00381730302 0x60411b834f133a 0x1e003801b02e6 0x277c00d826f151d) (w 0x12c2d48e6e8097 0x277c00d83530e82 0x1c00d8a89000e 0x6044938aa08097)))))) (q (q (q (q (q (w 0x70e005801b06e2 0x43c5e5816312d1 0x1d1c4f5852f016a 0xad46de8b170d22) (w 0xcf400581c305ae 0x249c5e841c38036 0xcf400581c3069a 0x249c50d41c38036)) (q (w 0x1a7c40842538b1e 0x70c40a89270563 0xcf4003800b04a6 0x21a455c41c38036) (w 0x20745c989d50ab6 0x204476385d91852 0x8dc40a869f069a 0xcf4005819d000e))) (q (q (w 0x38cc5d042b38036 0x2e4c28c89d510d2 0x2c2ec8c29103a 0x12c1b6c01b067a) (w 0x10b40f589da86df 0x288450f854d0b76 0x97c328881d17fa 0xd3405d8bd1141e)) (q (w 0x22145e58b01003a 0x1464293852f13d6 0x6741a785090a56 0x1d1c159833d0016) (w 0x70c11b836f000e 0x381a0f5c01b0096 0x2c9c56586911602 0x60419e800703d6)))) (q (q (q (w 0x70c11b836f04e6 0x97a0e1c01b0096 0x1fe42a541eb98aa 0x9ce2f980631432) (w 0xdbe3578a191111 0xdbc03185e9174d 0xdbe2f980070036 0x2e9a1b1c3630035)) (q (w 0xdbc2a5845d04e6 0x39ba139c00706c6 0x148a1b1c6050c0e 0x9ca1b7c01b069e) (w 0x3baa139c36d0d36 0xdbc2dd8b75001e 0x79c00582370036 0x1c0e1834b0356))) (q (q (w 0x2ec2007c27306da 0x20dc3a08a11069a 0x3c1b1817b02e6 0x25342b6834b0036) (w 0x3e003836d04e6 0x3c12f82071b11 0x6ac0f381a10016 0xdb400381c30696)) (q (w 0x79e1a68708801f 0x5ac5d380070689 0x3e1b6800f000e 0x7bc11c898d0f41) (w 0x1b144e28a6d0612 0x2f2c5ce8163159e 0x2d412f82810882 0xd4c65c8a1b0aae))))) (q (q (q (q (w 0x6ac51086fd17a2 0x1d1c17b82b30346 0x61400789df0e3a 0x6c14e81c30342) (w 0x3e00580070b5e 0xd4c24c818104c5 0x1c00d800f14b2 0x35ec1a68ec68387)) (q (w 0x81e00582370036 0x81c1328341124d 0x3c005801b0386 0x2e9c22586e68387) (w 0x9942ee816b0c22 0x3c0e189df0eae 0x3e003800b0036 0x94a0e1c509144d))) (q (q (w 0x2c003804b00be 0x8e61588814840f 0x60401689f51659 0x12c66a8207173e) (w 0x1c00d800b001e 0x2e7c1a98a5e840f 0x1c103826904a7 0x2c007804b19aa)) (q (w 0x1c12942078036 0x2c007804b19aa 0x2c2450d42538036 0x2aa438a83530d6e) (w 0x2c04609801d04be 0x604016813b0702 0xc7c1a18bcb04a6 0x2f4411c8747040e)))) (q (q (q (w 0x6c1a786fd19aa 0x12c007800b000e 0x7d40f78d40805b 0x19412785628277) (w 0x24bc09d899500d6 0xb7c164894511ea 0x1b244b486b30de2 0x2dbc0b180fd0d8e)) (q (w 0x2d41a68bd10356 0x1d1c00d83531436 0x4ec5328bca8277 0x12c00781c90036) (w 0x4ee01680071442 0x249c51883330421 0x8e2103c26b13d2 0x12c01682070276))) (q (q (w 0x8dc00d8007001e 0x254c0e540078016 0x1c4ef85f90036 0x12744ea81fa801f) (w 0x6c003817f0bb2 0x3bf2016c00b001e 0xa645d3404b82fe 0xb4007801b02d6)) (q (w 0xb42ed8b44805b 0x137c007800b000e 0x26d412f4007800e 0x3e38b8ab08017) (w 0xb62658bbf0039 0xd9a09dc51f08b5 0x97a003c01b000e 0x85446f401b875a)))))))) (q (q (q (q (q (q (w 0x23720b5c8e511ba 0x18cc57c86370b3a 0x2da442b88dc8397 0x2ecc4518cfb17aa) (w 0x2d140e584610962 0xbe452982cf09ba 0x2d9c13a89d10e86 0x2394194884501fa)) (q (w 0x208c3d68af50bf2 0x1eb426f800711be 0x72c18b88d68397 0x1eb457a85f911ca) (w 0x23720e5c0071046 0x332c44e84f11a7a 0x72c69488d70a1e 0xc643da8a0d03da))) (q (q (w 0x3f40b088071642 0x17e44728329108a 0x1c41187ad15ea 0x272c3da8b988397) (w 0x143c003880716ce 0x3f40b08d2911ae 0x17e44728329108a 0x7ee41187ad15ea)) (q (w 0x137c471865302d5 0x228c5958cf511ae 0x2e5c3da89c5141a 0x97c0fd88071642) (w 0x2394194884501fa 0x208c3d68af50bf2 0x24320e5c1cb000e 0x137457a81fb820a)))) (q (q (q (w 0x1d7445142078f5a 0x23747028b6517aa 0x237c33f8ac90c6e 0xe41f04211800e) (w 0x228c3ae8923002a 0x219c31b86771c0a 0x8e6003846111b2 0xcac11c8dd31699)) (q (w 0x1ed450684f10422 0x118423189650f0e 0x272c4e888071642 0x237c07f850f1176) (w 0x208c43388d10396 0x23941fc8e8711ae 0x238c2fc8b451b52 0x137426684ad040e))) (q (q (w 0x1eb457a816109ae 0x7ea07fc00719de 0x305446e41fb893a 0x1c5908a0d11a6) (w 0x81c62a8976840f 0x137c5a284151456 0x34a446b850f121a 0x239441180ff02c2)) (q (w 0x21143d68af50bf2 0x72e0e588ba81ff 0x2d2a0d6c0070359 0x81e003846b0c72) (w 0x237a085c10b07f9 0x8fc4eb42118ed6 0x8e600389f10502 0xee2129ca0904bd))))) (q (q (q (q (w 0x18dc6de42638aae 0x9ce240825e84d3 0x97a145c28b04bd 0x18c412f42998c9a) (w 0xace317825e8563 0x97a17bc63304bd 0xa5412f43338aae 0xd1630b855c852b)) (q (w 0x97a14dc6170535 0x193c12f434b8c92 0xdb6003866a86c7 0x199a1b7c0070cc9) (w 0x11ec12f4399800e 0xee623f825e875b 0x97a1efc6170915 0x121412f43e1890e))) (q (q (w 0x1056003860087fb 0x1a0220bc0070bf9 0x1c2ff4419800e 0x1106003867c884b) (w 0x97a22cc0070cfd 0x185c2ad42938526 0x11fe30b8a9a88f7 0x97a240cb1104bd)) (q (w 0x1c571448597a6 0x12260038b0e890f 0x97a245cbc704bd 0x1c3ae449997ae) (w 0x149e581825e894f 0x1e8a2a0cc3904bd 0x30f412f45578c2e 0x15764b3825e8ab7)))) (q (q (q (w 0x2c4a2b0c007100d 0x1c34c456d800e 0x15fe00389d08af7 0x26622c7c0071641) (w 0x1c3e245a7800e 0x16ee3e4825e8b73 0x97a2eac87704bd 0x1c36645d795e6)) (q (w 0x17f60038b2a8bbb 0x97a2ffc0071691 0x185c5ec46019876 0x181e50f825e8c0b) (w 0x2702305c61718b5 0x185c5e746138c2e 0x18a6446825e8c3f 0x1d2a317cc0504bd))) (q (q (w 0x304c12f46318c2e 0x18d6624825e8c67 0x97a324cd2d04bd 0x2eb412f40218042) (w 0x193e686825e8c9b 0x6e2246c6170919 0x1c01441b9800e 0x19460038b4a8053)) (q (w 0x97a329c9a304bd 0x198412f4665940e 0x199e5de825e8cc3 0x97a335c61718f1) (w 0x1c539466f9b36 0x4de30b81368ce3 0x97a32fc6170cbd 0x349c12f46738f86)))))) (q (q (q (q (q (w 0xbae175825e8cfb 0x97a33fc00716cd 0x37c412f46819be6 0x33e30b80ce8d0b) (w 0xada343c0071715 0xcbc12f42b7800e 0x1a26620825e865f 0x97a345cbb504bd)) (q (w 0xc4412f46999c7a 0x1a6e30b8c8c8623 0x97a34ec89904bd 0x1c5ca469f9c36) (w 0xc6600383188d43 0x97a357c007172d 0x3c1c12f46b59662 0x1b2630b8dfe8d8f))) (q (q (w 0x1eaa366cbbb04bd 0x1c44e46e3800e 0x1ba60038c3e8dcf 0x97a376c61716e1) (w 0x185c78c46ef8f5e 0x15e00380568df7 0x217237ec6171669 0x11e412f47018c2e)) (q (w 0x150e30b854288f3 0x97a386c6171491 0x196c12f470f9e4a 0x32e065825e8cb7) (w 0x272a388cf0904bd 0x1c18b4713800e 0x1c3c4431784be 0x1c5e00389148e2b)))) (q (q (q (w 0x97a38ecd7504bd 0x188c12f472195fa 0x1c9e00389f08c47 0xb1239ac0070ef1) (w 0x362412f42c5800e 0x1d0600387b08e7f 0x15f2176c2ed04bd 0x1c25b457d800e)) (q (w 0x1d1e00387a6896f 0x56221bc007086d 0x185c57241598c2e 0x1d4630b8ce68e97) (w 0x1fa3abc61715e1 0x1c1f2407f8c2e 0x185e0038b9a87cb 0x97a3acccb704bd))) (q (q (w 0x2de412f475d960a 0x1de60038c988ed7 0x2f7a3a7c0070e9d 0x1c634477f800e) (w 0x1e0e5ea825e8f03 0x97a3c4cc9304bd 0x70412f478f9a1e 0x14c6298825e8383)) (q (w 0x215a316c62d04bd 0x178412f4795800e 0x1e865fe825e8bc3 0x2b9a25fc4bf04bd) (w 0x1c30147a3800e 0xf4e00383d28c07 0x97a3d3cec904bd 0x17d412f47778eee))))) (q (q (q (w 0xbc6178825e8beb 0x23823d4c00711f1 0x1c63b47ab800e 0x9f6003827c8f5f) (w 0x29a07cc00701f1 0x39a412f40a7800e 0xc6e003831a8f63 0x55222ac00708a9)) (q (w 0x1c2704155800e 0x1e00384e689c3 0x97a07fc0ff04bd 0x2574486425f84c6) (w 0x22ec5d488dc84c7 0x35aa273c8d7108a 0x236c46b88d30a9e 0x143c02185a68f67))) (q (w 0x1ee61398d948087 0x143c1948687060d 0x14245684307820e 0x1a442f28a548d0f) (w 0x7c38d26 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,56220806644775441016283158),(5,1139547609016713330),(6,427411269541433626037819477481425268195334),(7,83566574952471),(13,8486470661086043594866),(14,14362787926),(16,9187577556224219463794),(18,864779649677910047),(19,3122240454699491197496891871067355355661123601),(20,517972787932479526),(21,6494015110253449937031),(22,12618694442787824951318),(23,8670987648569691291822),(25,11437499272096353927190),(29,97863179329587),(31,1302574),(32,34759975013187610843996182),(33,4612167953620597448730),(34,9335137998015013953709),(37,132505916678297),(40,7674566196924947456136),(42,139103993290967),(43,409860003831472150),(44,139104395845792),(45,14429650968),(62,12765664863547799822362),(63,139103992750195),(70,777502515631795554164232568879),(83,481935193277063238),(84,126034796605192810220724249),(85,4612095886679368613917),(96,11437373171306787553299),(101,8634067138824910782578),(102,968379483269816458),(103,9335169514411882913907),(104,968361891486449817),(105,114362632364189),(106,14228791503),(109,114363102060679),(111,1425454),(112,968389382498607239),(113,963870386419859607),(115,1540294300586926150),(119,20605305834445075151186452002658992134),(122,86871082917935),(124,262723909744483116662304611527929087860758),(125,896306371617738378730550288463),(127,864778000343646241),(130,121509457936414),(133,104584701379487241093767187),(136,122407096840672632358789126),(138,64684246680384153739993227),(142,120409073909917),(144,986393882181984390),(145,86446239720617418101612566),(147,131953140301878),(149,124258908258418),(150,9334984859132726820954),(155,9335169523759611019379),(157,9335174026260062372021),(158,8707921672962785812686),(161,7018293144695921463864569297854494),(163,959370085461631116),(165,856757874586225719177164103711),(169,1139543212715114672),(170,20771479611373917140677596261455773727),(171,1288047087694594070),(172,8634112159971267207218),(174,132505379938449),(181,76171182126824892633342012),(186,132506722099376),(198,91819019944070),(199,806238351946498182),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,9298240006262598221958),(207,194621209362531),(210,2089335797133173826439968242941962),(214,62129386946608),(216,121510733349021),(217,10847144907794660253702),(218,1121523314097250473),(219,8892398125847945208020),(220,414381198463688733),(224,76473450461718548955234418),(225,8458391237142673787398800298926106),(226,1085481322133446801),(227,2332704912893443004169322554933273),(229,864793393640996897),(232,563016481593237607),(236,869298093518282912),(237,132505379897520),(239,963870386419859479),(241,8892389113699075989684),(242,8634062631926278717554),(243,8707921672961107804332),(244,128103306305670),(245,71335294367430789385797746),(248,4612194957624229470234),(253,86871687438366),(254,1540278906819698713),(255,19109802617489906538005272892369387551),(256,10994736881380184383498),(257,1117024664621293736),(258,1085496717980688557),(259,4612231017210795745367),(260,15503909071),(262,1080981022584717456),(263,837765199746654346),(264,108207716328598167253434438),(265,9298240006267967193133),(266,4612231017211802509372),(268,120960507445393),(269,11585037196439035723823),(271,777500097263769103972054827067),(272,128452353101016640017219596),(278,9298244509318241714383),(279,136905372786861),(280,132505044123808),(284,4243016879570935824406),(293,1139539913509404845),(297,1062978720179241074),(303,1121525515335147634),(305,14698094737),(308,1139543212648005749),(312,120960507437201),(313,120410953375858),(318,1382802750310584181911351040286974821047517218),(322,71636935409356817899446294),(323,11289920813158069854226),(324,282270278373146871828672757766),(325,100617462112370),(326,8892389117548708970705),(327,139101174235293),(328,963884131992879242),(329,100617327632498),(330,842271545871089778),(331,837769598330101906),(332,136905640812658),(333,819754100241612915),(341,916142128071627735384957280306),(344,134155586650226),(345,134155586912370),(347,481918149437308975),(348,120960172171409),(349,139104932602001),(352,9298240006267967611082),(354,3357573164031870754841),(359,14362820694),(370,247605237042488134778759692312),(372,1121521114201645228),(373,986406527370879090),(374,1121523863517569138),(375,111829881547431942942285874),(376,9335174017465378676850),(377,139102919475354),(378,113260302041135),(379,134154512908402),(387,940939013525403961419945697309),(389,113648177664769731943342134),(391,1085489019654225950),(392,9335174026812368273522),(393,9335115471767922434203),(394,986403780873633931),(395,563012631691485213),(396,32989308600346),(397,37783396492986988374745143),(407,9335110974215340597362),(409,129208120270962),(412,864791194214522903),(418,15705333875),(421,139104933027954),(433,139104664330354),(435,1581102),(436,911196411547415071453705011247),(438,206716307046456),(439,206716307144808),(445,14794739153262386675778),(451,16617195862012337906097615151594356742),(453,16712081617),(455,132506923425997),(457,12027664488512367419398),(460,1693419988130267192),(463,76473413581726353521352849),(465,118211392749703),(468,1531950),(469,139104596238397),(470,120410819158130),(471,126458200121478),(473,1058472919313989746),(476,117112149532786),(479,571983915489858026226276548746),(484,1080969473349263407),(486,2028466290842674116885172300431366),(489,11419263973348417458889450578661860031988794277894),(492,12175256455500821782538),(493,1932092074401251350),(495,963886882650996851),(496,120410684416114),(498,63779392602162),(499,1139547608681250930),(503,990912328639283339),(505,1053957225595887754),(507,1053968769527734371),(509,1630361895557537869),(510,118211661160562),(513,1612345298024603689),(522,1657386792527724592),(523,1657386792527921232),(524,1711436585126035516),(525,10670956561),(527,113262583226439),(529,1504246261309063238),(530,1657386792527921200),(533,968390482010407057),(538,123314603015258981840576578),(539,5839044630),(542,4612231017210392829981),(543,129206509478086),(544,1711436585663037500),(545,70730204169238078947467402),(546,8523418193532327968906),(547,9335137965575863779358),(548,127007486189713),(553,14430118033),(554,20771357899574858552920570202153041951),(556,1711436585662906428),(557,9335174029561348718773),(564,1017933926738837618),(568,2332724719933924086383570313297926),(569,12470404365078758055954),(570,12470512451469814947858),(572,968388832742522994),(573,15436898419),(575,136355884990579),(576,1017933926604423282),(578,9298276030116244635762),(579,30790016974870),(580,544983387359035417),(581,1121511768218574962),(582,121510196109427),(588,139104060350578),(590,1646745),(595,47833453879327),(596,105565398368287),(597,129207046373583),(598,1753174),(599,111230326070596811302240304),(600,188022327492678),(601,188022327492630),(602,188022327394326),(603,486447589735653418),(606,12886204462),(607,38386042735230309766337391595998986354),(610,16711868620),(615,71032730754029767500349595),(616,14430077081),(620,16711778457),(624,66499000275189672045895722),(627,777497074875311477974374957103),(630,1558296054712647754),(631,16174522521),(632,1558296054712582170),(633,1558295504352788506),(635,810742502202261534),(636,1139539913173852367),(638,66499000698567076326113426),(642,990912328102002771),(643,104576326557677776622018591),(655,139104932995265),(657,8560329705972183711912),(659,1139542662825287794),(660,9298244509318174711965),(664,1139527816330846322),(665,139103053611165),(667,3506368),(668,12765628834750780792858),(669,1058466873409265803),(670,623997044324487282064853745838),(671,13577366650333239771216),(672,76171477279255118197964914),(673,139102651031667),(674,8523382168583599734931),(675,139104395829436),(680,194620672491619),(681,194621209395299),(682,10551929453568162258970),(683,9335169523761758765171),(684,15705358563),(685,1139534964968824946),(686,1058473471284658290),(688,413),(689,2028404386284037923462673126735878),(694,8121122872),(701,432),(702,58830449360938),(703,420),(711,416),(714,2535600816102142132265419658395682),(715,891425031574052344718489354278),(718,563013732679901244),(719,1139547610560651485),(721,139102113751193),(722,9335115471768257921192),(723,428),(724,132505178193967),(725,136355080093864),(732,424),(733,124259646742642),(737,16711393425),(738,129207784546474),(745,9298244509317503516873),(746,124259109585010),(747,1139540462795399282),(750,17594266632214),(752,1058472916428152946),(753,1058472916629209118),(756,132504104468625),(757,1040451924674601105),(758,6862900449929091866651),(759,9298244509318241452204),(762,581898015011997952938223919218),(764,16979796113),(766,940939013525403965817992208413),(767,4612172457219889520669),(768,1062978720179503218),(769,7626810007714714941075601494573086),(770,8117553798412569755763),(771,9003029041347177382002),(772,16980582641),(773,1058466323318284403),(777,9335169523211465982067),(779,14020088509751536082989),(783,1139547061006073971),(785,8634067138823568105586),(787,563012083009585200),(788,74962256311735308865028210),(789,1121523315976298665),(790,129208120057970),(791,15168348274),(792,136903896154227),(793,129208120156274),(794,990912325082046578),(797,139104395911328),(802,139104395944096),(803,13724936103172250435636),(804,68312389450507019835555954),(805,76171477306278366437572815),(806,76171182131349938308202610),(807,8671010163818982113394),(808,63779392733266),(809,9298276030114432434290),(810,1116998272919207993),(813,995415378846400626),(814,911196411547415071453705003055),(815,626472622134709627167352127603),(816,9298276030114096889970),(818,1139547610090455154),(819,71032952232058840738758770),(820,9150287690829002579996),(821,9335169526508390031475),(823,1139547610761625714),(824,4464580488031405129753),(825,1139547610493157490),(829,6862891388849875050521),(830,8338874179505261527154),(831,32989308665882),(832,1049459124130234482),(833,86441553801710807428620317),(834,986406526230118514),(835,139104059367485),(836,1139534962821079154),(837,1121520564311597170),(843,7018337715373481954060030612308060),(844,8338910223695174844530),(845,986405980031524979),(846,1058472919582457970),(847,990912327095312498),(848,26391433527334),(849,14351864145614343323654),(850,1035945575932575878),(851,14499438098204019736582),(852,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(855,517946946456313882),(856,113262583742511),(857,3449143),(858,1099007517198532722),(859,3514655),(860,3547451),(861,136905372688591),(863,3514649),(864,3514653),(865,3547421),(867,129207314866290),(868,1139543209829310579),(869,297135834677144667480610062360),(870,76473745650164369412382834),(871,70730204164734479723184266),(872,14647165183078376472610),(873,1139543212648169648),(874,139104395460761),(875,3186983),(876,8043618172539943247899),(877,10551785325185745502233),(880,1139543212379840688),(881,8121024568),(883,14020088505352482938909),(884,510087517066062468189822115862),(885,864793390217551915),(886,8634112159971199729702),(887,1017933924591100018),(888,3481903),(889,3547439),(891,106108710928407),(893,626472622171607639805522198643),(894,1067473522573025395),(896,9335169526510470668403),(897,7505070978810781734718419558088734),(899,3547447),(900,8707921672960638042284),(902,1139547059864838259),(903,124255217016946),(904,990912328974811250),(905,50583642456090),(906,539804123670973299462550839318),(907,517964540790104090),(908,120410483171473),(909,136903090479249),(910,76473745587107379573063794),(911,3318099),(912,1139547610090717298),(913,14942313105852063088706),(914,1035926881885814886),(915,517946396431958042),(916,15052993570294320398402),(919,262473514573395310948597170186),(921,8633778867209890963487),(922,1193225992035504769351963476334033625973735442),(923,3481935),(924,3514703),(925,1080944184179867760),(927,1058473471284396146),(928,56630687948822),(929,3449175),(930,7018293144695921571928420030791706),(931,3948067152569081397327),(932,869294794445807670),(933,9335038907277064642675),(934,225331384312115152915699851293),(935,481917599077490714),(936,119860928594035),(937,3514715),(938,1139537714150506703),(939,9335156004166716096627),(940,1121520566325100658),(941,12618554836696934572054),(942,1139547609687761010),(945,136903090495645),(946,7302553858654636807934968194465862),(947,132505916833952),(949,1139531664957284466),(953,108208159100010381362126946),(954,75264524664630714949877934),(955,1139539362612633714),(956,64684246675877802044678174),(959,66528238559257),(960,539804123671144490682269941792),(961,5030631863956759284345368887574599),(962,8892195420977785741343),(964,9187537018878160076914),(965,130304208887976),(966,65894353330339971014918343),(967,1040453024588947570),(968,9298275992726473170974),(969,864770300876300367),(970,481918149437284378),(971,963882482658426903),(973,113648177664763679797084214),(975,132506722214088),(976,129208120082546),(977,97318255058982),(979,1135043460707532914),(980,936862529195171882),(981,409868250168680467),(982,864778000343957537),(983,20106885893416393068388679796971061282),(984,72846451641947976074117234),(985,896338109720951423425949032490),(987,1139539913106628796),(988,70730241089747271422132338),(989,11677589535),(990,896306371543924372040243961903),(991,9150670557827942686920),(992,132505916858528),(993,9335137989766931775669),(995,9335137995814782705837),(997,1135012667334762611),(1002,109412398870107956041179215),(1003,12765561280206010277917),(1009,37782879876059936313393181),(1015,111611974221965),(1033,12618554848796730089494),(1045,120960171901081),(1050,13893157025),(1054,11585118278274758623261),(1055,12953460790),(1071,1121528814205984976),(1073,819735405792378934),(1074,563016481593196636),(1076,16174973137),(1078,37783101309053563839307835),(1079,139104932962539),(1080,132506990731465),(1081,12281569311),(1086,113262583742495),(1087,98968060395688),(1089,16174932128),(1091,9150449851754151821334),(1095,109411771653779054783848495),(1096,16711819471),(1097,9298244509318174605513),(1098,16980582621),(1099,1058472920723611783),(1101,8855473046524315656291),(1103,127008023109782),(1108,8486322008206566809616),(1114,842273195540529183),(1125,13356357008817132494946),(1145,188029843726358),(1154,1540344881745682454),(1157,8043744286519219970071),(1158,14765203601),(1159,105562780590111),(1160,105563720646735),(1163,1121528813198770333),(1164,113262582816785),(1171,1139543212648005808),(1174,1540278906014588953),(1178,113262583988368),(1182,11677589521),(1185,13893214406),(1191,1819518574713471015),(1192,14228791499),(1193,139102114029721),(1194,13893189833),(1195,3408064),(1197,113262583857296),(1198,14832853145),(1200,13960339616),(1201,129206509478033),(1202,3449209),(1205,1693419988130340967),(1206,8486484160886587252763),(1207,1139543212648112304),(1208,3088695),(1209,856720400505552597449374777372),(1210,12952657951),(1212,1085494517682217105),(1213,7121262966551994310710),(1214,3481959),(1215,120407261946010),(1216,120960977551443),(1217,66528239034471),(1218,1058466873409683663),(1220,14228775110),(1221,37781108803955435071840278),(1223,116562259992721),(1224,3547423),(1225,129758144512043),(1226,11142297321521979711530),(1227,13892198471),(1229,13960339527),(1231,15503843529),(1232,13893157009),(1234,34714767716475112885402438281566097306805923577890),(1235,13577348635934796931113),(1237,851278747542053002),(1238,106115087073334),(1239,121508920787034),(1240,927841582420713503),(1241,120960977207450),(1243,8855419042361449373723),(1244,12952387614),(1245,8154325639885516103763),(1246,995408229403197585),(1247,8855491084563197567006),(1249,1085494517749522601),(1250,3416379),(1252,105562915291270),(1254,121510733422799),(1255,1040449725382910154),(1257,139102113759385),(1258,16980353224),(1262,136903157883037),(1264,98967590625448),(1265,120960977641674),(1266,188022327369750),(1270,1139531116476776608),(1271,9335169526511208628397),(1273,120960709157024),(1274,16980254908),(1275,136903963189393),(1276,9150269686871960772624),(1277,139103053766856),(1278,3416445),(1279,6715335502891617730614),(1280,14315123807345938333762),(1281,1053955569616281631),(1285,139104395960529),(1286,3416411),(1289,12766061192959392145434),(1294,7822320312742178685040),(1297,7822356349788219818144),(1298,123615100291544634567647238),(1300,14832754893),(1301,13892788369),(1302,16980353239),(1303,13208413754460270542886),(1305,1040455773166362759),(1306,14832697501),(1307,8633787858466026315806),(1308,12765664862997775466522),(1309,8634112154473641828406),(1310,28723617905),(1311,91277847448039477437923375),(1312,34759827362673827502284822),(1313,1139539913106604205),(1314,927841588460568607),(1317,127007553347719),(1318,94905289007684416478355482),(1319,3449203),(1320,954878032853196847),(1323,8486484158686758821927),(1325,14832853207),(1326,106115354804254),(1329,136353804820632),(1330,16980123805),(1331,2170465435547780508135207559380998),(1332,108202661326189092844003375),(1333,1630414672786972770),(1334,3416435),(1335,7600761203478323535903),(1336,13651153631026661179442),(1338,1085496717980852429),(1340,1085484072120623273),(1341,132505379938511),(1343,13208332681418425950255),(1344,3121467),(1345,129207784136843),(1346,129207314800711),(1347,8634058098081557733406),(1349,1139543212648317098),(1350,1121528813870096557),(1352,139102985822269),(1353,1139543212648104124),(1354,1139544862318485724),(1355,13651108582383788974135),(1356,1139531116342493384),(1358,139102986403957),(1361,3481963),(1363,139104060407989),(1364,11585073225236054728730),(1366,8043618185727237677083),(1367,3416427),(1369,132505044328646),(1370,7342858740676651187795383269417007),(1371,132505916407953),(1373,11437765008663691845682),(1374,132506722140336),(1376,1058466323049865370),(1378,37783396492986988307603485),(1379,68727597850680),(1380,14020088508102268911676),(1381,14765596832),(1382,120410416431258),(1383,10551803340134145040406),(1385,114912858210320),(1386,114362766852174),(1387,1116998270905163831),(1388,14832853192),(1389,864776898751209531),(1390,120410953367706),(1391,120960239001745),(1392,118211393192086),(1396,3449191),(1397,116562259869774),(1398,129207314784410),(1399,1040455772226838663),(1402,864778000343892001),(1403,14765654049),(1404,129207314825421),(1405,129207314800844),(1407,1810641),(1408,1761484),(1411,11621840609843316252698),(1413,120410281861259),(1414,139102180860061),(1418,120410617389210),(1419,139104597270716),(1420,986406529988247702),(1421,819734300642893855),(1422,819750799357165599),(1423,120410617782426),(1425,10551929440923711389721),(1426,87971601760283),(1427,120960037953681),(1428,14020088512500382474269),(1430,14295892128),(1431,132505916399761),(1433,8634067138824709456076),(1435,7505387883296789250697935456788507),(1436,1085497268139204777),(1437,13356005721448725102666),(1440,563012083009781840),(1441,708167596529302768272017711126),(1442,1671321),(1443,2040012),(1447,711654513233231905),(1448,1040449725517127830),(1450,262466865186225991416331452422),(1451,1139539913509396685),(1452,1139539913509298381),(1454,66528037625912),(1455,3210048751038095417370),(1456,129206576603341),(1457,1085494518957400233),(1460,1499182),(1461,563016481593065532),(1463,10551803352778528759833),(1465,139104932724896),(1466,16174932170),(1469,3514711),(1470,12765561280205473407007),(1472,9150666051479267893383),(1473,28455182449),(1474,819734302320672799),(1475,563012083009732650),(1476,819754099772031030),(1478,11437373169657520209951),(1480,130306356666570),(1490,1121523315976560841),(1493,14020088512500852293692),(1495,98967926169768),(1497,1540278906819895327),(1499,139104597409992),(1500,119861130453138),(1503,1540294300586926102),(1504,8043483027159472398353),(1505,1040455772629491847),(1506,1044962122311319758),(1508,8707921672962785788108),(1510,1058466323251216591),(1517,120960976576539),(1520,9335169526511208890573),(1521,1121528812259319953),(1522,11585118260681968443421),(1523,120410483581133),(1524,14698537165),(1526,9298244509318241714380),(1527,114852565094406983399596124),(1528,9335151511563212128465),(1529,9335151511563212128460),(1530,2028466291749516073565333873770527),(1531,954871984868147254),(1532,708167595791243854139286085654),(1533,9150666051477522112583),(1535,927841589400092719),(1536,13758603409),(1537,29922832695026112912244742),(1539,9298240006267967471818),(1540,10551803339584254976022),(1541,5132046386646391757549858316468368),(1542,8043708259925788049435),(1543,6715317454403549782043),(1544,819698566514982929),(1546,104576031414278396255150111),(1547,12215115830),(1549,76473745650166570851860680),(1550,10551929440373620023313),(1551,120960977616923),(1552,12214255646),(1553,896337203100432245440337813611),(1554,76171182131347190535807180),(1555,235851083300886),(1557,1085494518957547718),(1558,132506990542953),(1559,1085494518957662409),(1560,1666456664482406450),(1561,132506990485703),(1562,132506990485680),(1569,127558852821063),(1571,1058466873409249419),(1573,222108463186019),(1574,1085496717980950733),(1575,8634058116775201751119),(1576,3539127),(1577,127008761258150),(1579,139104396075209),(1580,1139547609687875765),(1582,136904969937096),(1583,104580717454789901032243226),(1584,76171181784504590567866398),(1585,1612416766616059942),(1587,1139543212648366292),(1589,103371643899063401735405647),(1590,1135039612953878729),(1591,139104597278893),(1592,1000293334364073784938147889181),(1593,130306826453197),(1594,1058470170803470504),(1599,129207314809039),(1600,103371644007166290231484498),(1601,188030649032726),(1603,1044962122311327951),(1604,129207314849999),(1605,14430134479),(1607,1058462474557808840),(1608,8670987639222433071242),(1610,13893156939),(1611,1103511116020621519),(1613,13208918209852317950050),(1614,120960977551507),(1615,1040445877025063113),(1616,129207314800794),(1617,106115086336030),(1618,13208413748962376736809),(1619,14429692049),(1620,1139544860908855453),(1621,108202698242195238399959087),(1622,14832722120),(1623,886401642377635721902182293551),(1624,127006881923177),(1625,16711917725),(1626,981899631557959818),(1628,9150666051479267508390),(1629,9298244509318241714379),(1631,127007485730951),(1632,93700311349817185785012246),(1633,1121528813870252239),(1635,1085496716705767622),(1636,136903090692231),(1638,139104396075212),(1639,12470512455318239862802),(1640,86441553801713007995387935),(1642,9335137998015349399721),(1643,869283249371987984),(1644,132505044304017),(1645,132505849684173),(1646,9298244509316631068777),(1647,8486430102296889712670),(1648,127007486197895),(1649,13355924648406880313355),(1650,1040455772629557383),(1652,1040449725315375251),(1653,1117024664487215302),(1654,58336611359628461123166238),(1656,1121530463137489065),(1657,8855148803289835233310),(1659,16711917787),(1660,932350686586437665),(1662,16711598166),(1664,9187564043223227007144),(1665,120960171901073),(1666,8523413693780991590574),(1667,10537345169),(1668,7121294492848293650486),(1669,1121530461862592696),(1672,1139543210836074669),(1673,544755278406032920444406988938),(1675,869251356622643230),(1676,13893116049),(1677,1139531116342476954),(1678,127008761233447),(1679,120410953351328),(1680,13651113095330338922551),(1681,9150670557278186627245),(1682,98416425255046),(1684,132505849299097),(1687,3367548648892260790728930442054176270729756678),(1688,8523413684433464967302),(1689,127007083511974),(1690,1040455773166624934),(1691,69823804979453883109982342),(1692,111829918476942290041921591),(1693,136905372688544),(1694,129204025663563),(1695,1612416766616289318),(1697,11437499272096421175334),(1698,1139543211641364653),(1699,8855139785649448001595),(1700,11437526291493953937430),(1702,1121528813870399654),(1703,11585118260682304167978),(1704,114362967916701),(1705,113810192179353),(1706,76473561187229983072297136),(1707,120960172171417),(1708,111830250518345513156714546),(1709,105562780327967),(1710,139104932716704),(1711,136903963304096),(1712,1058472370632253579),(1713,13893189777),(1714,14027448473),(1715,864776896469491739),(1716,113262650966160),(1718,14832820381),(1720,7600896314770914394139),(1721,8855274911783164182555),(1724,113261375897744),(1725,124806650757288),(1726,105563720114223),(1727,113262583857199),(1729,105565197271208),(1731,1035945575865385031),(1733,995415378779332754),(1734,1139539913509036205),(1737,923341288442667156),(1738,8634062630277010899082),(1746,1135026966354985116),(1748,14228791441),(1750,596758434229920705695758803117),(1751,13577348635934797389872),(1752,1085494518957547689),(1753,8892141388778314014750),(1755,1121528814205984944),(1756,1139547610761617589),(1758,1139544862318485692),(1761,136903896195275),(1762,13355929156955920621615),(1763,118208103432216),(1764,9150404784419448447030),(1768,1040418382992457758),(1770,11437499272096421175318),(1772,8486430115490425069607),(1775,963870386016215063),(1778,75264524642109965081100456),(1783,1085495067438088337),(1787,11437373169657520111647),(1788,869298093987987513),(1792,117570471175457090184601610),(1793,109412398870107956040917039),(1797,1067467472507240593),(1798,136903896195232),(1799,1058470171944280203),(1802,123617129618052973334986786),(1804,136903157612701),(1807,1914089222441812010),(1808,1058466873409659027),(1811,117570471193471488694116358),(1812,132506923524303),(1813,1121530463808970936),(1824,120409476538522),(1826,1067482319001608397),(1827,262474119626695491017844785186),(1828,96768768655403),(1829,9335137990317962666160),(1834,1080977170870698031),(1836,136905372696736),(1837,1062978719373934731),(1839,960671695881713977011655163933),(1840,13872496542763753201720),(1841,132505916383377),(1843,1612416773058781222),(1847,132505111232672),(1849,136905372819687),(1851,113259361722399),(1853,11437526291494759424041),(1854,14942159963120948469778),(1855,11437229051169768464411),(1857,74961924175755945094799512),(1858,2454416691398852932159992309563398),(1859,120410483196057),(1860,927843788423381039),(1861,950361788171845811),(1863,139104060145821),(1868,134702188298408),(1870,1085494517749383337),(1873,111829881506892948957519927),(1874,113262583988382),(1876,108203104088588605979025455),(1880,1139535513248047272),(1883,8855491099955487432747),(1884,6862891436128740794384),(1885,1080950781652107311),(1886,9334917296340881178781),(1888,9150566947541339070491),(1889,113262582947871),(1890,1035941170838364191),(1891,76473450479738993033724076),(1895,1022435325195247754),(1897,8855148809893817745441),(1898,9150666051479267893455),(1901,9298244509318174482601),(1902,1000289707586574404256400736290),(1907,8670987639219748421766),(1910,9150548945242827260056),(1912,8043492068451037167649),(1914,9297870667660967288857),(1919,9150548945243297022104),(1920,139102919458976),(1926,981871590654828571),(1929,1139531116342124698),(1931,76473708761179823500034248),(1934,76473450479738993235148974),(1935,132505379922118),(1936,1085484072322023622),(1940,8117553796213210980506),(1942,132505043869767),(1944,5132066196407619980652129329676442),(1945,120410483466397),(1949,15772377295),(1950,120410953343179),(1956,139104597401805),(1960,968389932321726615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f162dc854f1c3d 0x110230cc6190881 0x1f8c41147c99502 0x37123e6c8dd11a6) (w 0x1f3e4288853146e 0x9ec10d82a907c9 0x3a10dc57b0d72 0x4c0d942a982fe)) (q (w 0x56236bc6a90dae 0x228a3f0c8a30502 0x1f8e46d88dd1d52 0x15b23fac2810e9d) (w 0x22e23fcc2f70c6e 0x142445b843d145a 0x1fee26588a1103e 0x2102401c34d1145))) (q (q (w 0x1724220480786b2 0x1f6459388a29017 0x200c3fd481582d2 0x144417085948ff7) (w 0x10f4563844106de 0x229443083291b92 0x1ed43d288b7103e 0x22e240bc8a10ac2)) (q (w 0x152c45988170a86 0x133402d84c30ece 0x200e3fd88030996 0x210440bc3511639) (w 0x1fec593880302e6 0x18123fdc8a31602 0x1484302480393c6 0x77a302c38107c6)))) (q (q (q (w 0x1fc3a2481d86a6 0x2284083881d12a6 0x1d4c5df88a3069a 0x207c45585a716f6) (w 0x77a3a2c7fb003a 0x26cc451835302fe 0x1d1428c880309f6 0x5cc451481d8ff6)) (q (w 0x137c4f681df1053 0x1fec3a2881d09aa 0x207660b81de89ab 0x135430f86fd168a) (w 0x13563fd87450a32 0xcf4126802b1711 0x22cc5e6820d082a 0x27b42198b1717e6))) (q (q (w 0x218c78087570c8a 0x3024420811f02e6 0x1184450850107de 0x2dec45184b3069a) (w 0x15842d387870d6e 0x172437e8b450ffa 0x207c386861f0fde 0x1d1428c8803003a)) (q (w 0x22ba015c4d50ff6 0x1d0433684371886 0x1814453868d068a 0xac5a38dc30dfa) (w 0x1d1428c880309aa 0x2102015c7fb003a 0x3dc2a585dd1052 0x11844018501080e))))) (q (q (q (q (w 0x137c3fe88150966 0x2efc4558b470a2e 0x1fec00e85a716f6 0x137c40e44d5903e) (w 0x22ca26ac7fb09aa 0x182c69488b1042a 0x8565d5850f1156 0x854195832d05c9)) (q (w 0x2dc5a288a302fe 0x22b460b884103be 0x7543da881f10c2 0x37242b087a506de) (w 0x22dc56387fb003a 0xcae01588b909aa 0x37243fe80f90ca9 0x2efc26a88b7158e))) (q (q (w 0x22e42d38b7b0656 0x21043fd801d0056 0x5fc10a40f9982e 0xfe439188a318e2) (w 0xed423280f9168a 0x75419584370966 0x22dc6e48ac706de 0x1e943da8b7b09aa)) (q (w 0xac45c85610b4e 0x22b440f87fb003a 0x2912015c8a510c2 0x28d46ab88411802) (w 0x228c5a2802b09ba 0x85641f837081f3 0x12440f3854d0ca1 0x22cc2ce85951162)))) (q (q (q (w 0x11042e483511672 0xc7c19f8d091756 0x1954170817b042a 0xdbc2c380f90ffa) (w 0x158416b87a50f6a 0x21843318639158e 0x229a07cc02b114a 0x307403080f71e52)) (q (w 0x22ac23085c30fb2 0x1adc5bd8bbf0966 0x377c29687fd0b4e 0x132c5a384df003a) (w 0x210401580f9116e 0x1d5c1a18b1681f3 0x3dc2ee81611146 0x2efc23088ab0a02))) (q (q (w 0x377c2d38b7b03fa 0x1ff42978841003a 0xb8601580f91172 0x150c2a5817b1145) (w 0x3e445c82e10a5e 0x20ac52242e18056 0x14bc17081770bf2 0xac42080f91172)) (q (w 0x104426f861e81f3 0x137451a8b4501a6 0xdea170c0f90056 0xf4c35e84ed0a16) (w 0x29c400b808f0192 0x22b42358bbf01ce 0x3ac0a488a510c2 0x2d141fc84cd003a)))))) (q (q (q (q (q (w 0x293c2d3875316f6 0x28d441588a70afe 0xdbc2c9898309ba 0x1e9417088b91b92) (w 0x13bc459816d0ac2 0x137c45b80f90056 0x50404c83de8193 0x324455811709fe)) (q (w 0x28d406984070826 0x133426e8b4509ae 0x26601580f902da 0x3260b6811712fd) (w 0xf2c1c38431114d 0x2c40af80f71472 0x12cc1c28017015a 0x11ac5bd87530962))) (q (q (w 0x123c261801d0b4e 0x22ac3fe8861115a 0xac0b680990192 0x1d0c2bf401781f2) (w 0x1f62073cbbf0163 0x35445382710836 0xac0b6854b002e 0xc7c10a401781f2)) (q (w 0x2b1c5b582d70caa 0x14bc70c88b9116e 0x26400b850915fe 0x5e01580f902da) (w 0x1ff440f81631841 0xa3c451402b8bf2 0x364a015c1610056 0x1ff410a8b4501e2)))) (q (q (q (w 0x210445181670686 0xd4c01587d902c2 0x59461040999146 0xac3ec8099103e) (w 0x1ff448687d88057 0xd4c420816302ca 0xc5c4504099903e 0x5c1a688b9103e)) (q (w 0x26457f8e871156 0xd4c42081630ffa 0x228c0b0802b103e 0xbda078cd070133) (w 0x3c44d640f98142 0x9d417b40f19146 0xcc4450867f05c3 0x3dc451831f0132))) (q (q (w 0x128c24b81470282 0x2bdc6d4807b0942 0x1ee00b809902c2 0x22ac60a850d17e9) (w 0x22bc35a88b10c46 0x77c0fe8741096a 0x2dec3a98c171082 0x22e443088ad0b4e)) (q (w 0x5c07887fd0056 0x229c6d484970942 0x264653801d089a 0x58403d80871146) (w 0xac4bd88a28057 0x22cc2c1830a8057 0x2e2453c821503b2 0x25ec0448053027e))))) (q (q (q (q (w 0xf1c2b087a51146 0x2bfc1e284db0776 0xac51a852d093e 0x3082015c09902c2) (w 0x3c43fe87d902ce 0x2c40fe402b8056 0x329c17b801d08c2 0xab40b387d9002e)) (q (w 0x26419d8215056a 0x305c42088a302c2 0xae01580f10ffa 0x14e06f83511145) (w 0x226403807b80e2 0x19540d6823d0ded 0x16241c685730e82 0x1e9445b88af0f36))) (q (q (w 0x2fec3ea40998ac2 0x79445540a7814e 0x2643d088b1014e 0x22e45c1897d1546) (w 0x26645388b3002e 0x26429883431145 0xf0422e8da9089a 0x746838c010866)) (q (w 0x26600b8ca70b86 0x2e41e68b2509e1 0x2104231846d015a 0x22b403d8c6b0e82) (w 0x1d4c5bd87fd10c2 0x2fdc03dc8af0b4e 0x15a053c01d0f42 0x2e6015884103be)))) (q (q (q (w 0x1ec4368c6d1165 0x4541fa8d63114e 0x29c458801d0172 0x146c455852f1172) (w 0x142477683b10776 0x5c04c8b2d0a96 0x341c65385c31802 0x224450407b82f2)) (q (w 0x144367407b80f6 0x22ac053807b114e 0x146c1d883bb078e 0x152c5968eed0a12) (w 0x170c60080170132 0x1460bc8d07194e 0x210405c88b51141 0x177203dcc1700a2))) (q (q (w 0x77c4bf808981ee 0x228c0bd80c91082 0x1ee03d88ab0056 0x2666b6817b13e5) (w 0x304203dc07b1146 0x26442bd40a780c6 0x14405387d88173 0x22444ee4051914e)) (q (w 0x3260bb8d52814f 0x146028807b80f6 0x3442078c22b13dd 0x146408ac69310d2) (w 0x24f209fc5e70bae 0x19b4637414184b2 0x1a4c115860f0a32 0x19120a3c5e70a32))))))) (q (q (q (q (q (q (w 0x3c433541ad82c2 0x72078c13f028e 0x3dc6748aa9160e 0xaf468d84fd1666) (w 0x37c0d6835f088e 0xe0c15b8c6f0936 0x1b2414088dd1c96 0xd1c19b831f0e02)) (q (w 0x8ac2f380f1186a 0x22ec09f81470cd6 0x51c33583370d92 0x179c6d641ad827e) (w 0x19ac11581ad01e2 0xd82078c13f028e 0x3c40a3866b066e 0x3c609f86c9057a))) (q (q (w 0x3c468d815b0c89 0x30d438083830936 0x8ac0d685e71aaa 0x3c609f81470cd6) (w 0xf1430a822b0cd5 0x2bfc24f852b0706 0x67423f8c6f0bce 0x67419b8136828f)) (q (w 0x179c1328152835b 0x54c2b688e282a7 0x7662f3868f0c6e 0x179c24c88690c21) (w 0x51e0a381d90456 0x5840a986d515ad 0x58436a41d9828e 0x7640a3834115ae)))) (q (q (q (w 0x39645058b72828f 0x3a3a0a3c14702c2 0x37920ecc3470bce 0x8560cc8db704b2) (w 0x236a115cc331855 0x25f42dc4265947e 0x54e1a08152855b 0x1832022c0451999)) (q (w 0x37c3f1858715fe 0x22ec19b869306ae 0x11ec2f382bd008a 0x1160a9857f15d2) (w 0x2a2c34786370fc1 0x1c9c35781ed063e 0x179c15e88d7020e 0x11423d80f102a6))) (q (q (w 0x1160a981d91046 0x19ac31b8c310429 0x235a083c5e70d1e 0xc7c55482b59ace) (w 0x76415e8281020e 0x293c2bd86b9008a 0x41e0a980f10afe 0x2a341a284571525)) (q (w 0x8562f3821510be 0x8540d681071175 0x54c2f382bd008a 0x41e44a875c808b) (w 0x11408386e113dd 0x9fc02e8b54835b 0x13c40a081f5009e 0x9944ca8139060a))))) (q (q (q (q (w 0x208c15a88db0fba 0x1ae4506886711ae 0x15ec2c786f30d86 0x14240ec814701e2) (w 0x96406f8267049a 0x2752027c153035a 0x1264434804f0f8e 0x126408a80450bce)) (q (w 0x22ea027c0450bce 0x30b41cc40f19a8a 0x18dc2bf8965022b 0x13c45d83370d1e) (w 0x1142f3849910d2 0x137456b414182a6 0x3c44ea8141028f 0x54c0228107009e))) (q (q (w 0x54c022810711c6 0x259408a88e2809f 0x129443486370afe 0xc7c33786930d1e) (w 0x54c02285e7009e 0x19bc0a989d5028e 0x13c18f8693008a 0x266c52040458bce)) (q (w 0x3c61dd8d32809f 0x41e0a7814d0471 0x1a1208ac1a90591 0x1924234870f013a) (w 0x31cc1898b1e813b 0x132c58084850a2e 0x274317846904e6 0xe9c36385588283)))) (q (q (q (w 0x5060a082730982 0xac06e85dd1081 0x140407b8141015a 0x2ffc029414184e6) (w 0xeec250838307ba 0x26c05084c105ee 0x11c0a08863023e 0x11e13987110a02)) (q (w 0x11a029c63705c1 0x98c5c2404794b6 0x506023814903be 0x2b1a0a3ccdd06dd) (w 0x293c2bf415385be 0x7661ed85a6835b 0x238a10ac46b07c9 0x2b6c472416b82d6))) (q (q (w 0x1f6287807c84b3 0x1abc38b867907c9 0x163a132c28108d6 0x1f12170cac913fa) (w 0xd440f3430b8b96 0xb60ef802c83cf 0xc4e2bf87430965 0xb3a195c4330829)) (q (w 0x118405683550626 0x3aec06f43138976 0x38c6b280da865b 0x38e189809f01d2) (w 0x344a074c2591175 0xd5c45e42598112 0x1fac0aa87f28627 0x1f6c3ef87e70fa6)))))) (q (q (q (q (q (w 0x38e25d80e28663 0x2ee219dc49701a9 0x5bc26e854b15b2 0x3d4204fc09f01ca) (w 0x36c04f40e58676 0xd7419d80e301ca 0x13d46c5409f81c6 0x38e1c281d881b7)) (q (w 0x29d40f140e5885e 0x1a8c1908e5e83c7 0xa040818101056e 0x6a60d181a90fea) (w 0x2e1a19dc0bb1a91 0x160c428433f8a9a 0x6841c2856b0b0e 0xb7c19d892d0dc6))) (q (q (w 0x2dec2bd87070fee 0x15f21a0c84b0b4e 0xde41ba80df03ee 0xd341a88343917a) (w 0xdc61ac8846868f 0x23421bdc5870dc5 0xd7c4234347868e 0x1e645bd89e5018a)) (q (w 0xddc1bc82810c4a 0x39bc0c088d0870f 0x1843ef845d04c2 0xf161a888d08777) (w 0xf361bb8379152d 0xf4e1998a750f41 0xe841f48c891e41 0xe1c0ff88e911d6)))) (q (q (q (w 0xddc1bc83d30502 0x239c11b834711de 0x239a0ffc3130776 0x6b41e6431380e2) (w 0xdcc06281d8835b 0x331c580438786ee 0x23bc1c388e90742 0x7fc4458313068e)) (q (w 0x2092189c37103ff 0x12040a288eb0156 0xa5c04b80a10b76 0x78c33088f70706) (w 0x6740228225044e 0x8ac3ba870903da 0xccc15e837504a6 0x23bc1af8313117a))) (q (q (w 0x25e0ff8847068e 0x23bc04b85db0f41 0x22f204bc1ad068e 0x7fc423809706b2) (w 0x2ae0d688bc812f 0x5160d582ad0ae9 0xde41b983c51116 0x51204bc09711da)) (q (w 0x29fa0a2c37306f2 0x23b20ffc37906e6 0x5c47804145828a 0x16fa112c4330fbe) (w 0x89e1f48c251c8a 0x1f7a115c34d11a1 0x108c031843315be 0x16e40388737108e))))) (q (q (q (q (w 0x10741ba83730cb6 0x211c031822484a7 0x2e0c038842311ee 0x7fc3b4897d0e72) (w 0x94c04e833311da 0x222c15e837506e6 0xd0c477809711e2 0x8ac45e81ad0456)) (q (w 0x2ae11580aa812f 0xdcc2bf87430961 0x25e04b88e906ee 0x34120d6c333005d) (w 0x222c15e81450666 0x23bc055809711ce 0x23a204bc22b0686 0xdcc05880970962))) (q (q (w 0x2c0204bc3c506ee 0xd3c46840ab887e 0x306a04bc097114a 0xeb43ac41458a3a) (w 0x8961e987b083ff 0xcbc5458baf0da5 0xefa115c33316c6 0x6760ce828b0ca6)) (q (w 0x11440db87a30c21 0x18b41c186290b8a 0xccc2ae81a10c66 0x6f61d981bd01be) (w 0xccc0de866d0041 0x861d981bf0aba 0x9240dec5c50f41 0x841998d310766)))) (q (q (q (w 0x80c1dc87588493 0xfc421780d5051a 0x6f2101c1dd031a 0xdf432641bd8666) (w 0x1a242ea81b70b5a 0x180463a828b0d16 0x77419981bd0092 0x6de12483b30aba)) (q (w 0xdf41aa82031921 0x15740ee83330b5a 0xecc12481bb0042 0x19b415841bb836e) (w 0x19820eec333059a 0xb4c166822b033a 0xccc0ee81bb051a 0x6dc124855d0766))) (q (q (w 0x1754149818c833b 0x17144c483f08377 0x6dc0dd819d0d3a 0xccc1d980210492) (w 0x6341f686668043 0x66465c85ad0046 0x1e82011c3330be2 0x35409e419d8bbe)) (q (w 0x6de25c878c827b 0x67424c8bc906fa 0x323a0ddc3330042 0x21f42f141dd872e) (w 0x26ac1a4835f02f2 0x152c095830d06ca 0x6ec349824b154e 0x12409e81dd03d6)))))))) (q (q (q (q (q (q (q (w 0xccc0ce84990c02 0x199a024c1bd0042 0xacc2a084cb0cda 0x1240108333036e) (w 0x7745e4837d027b 0x18bc30080210666 0x18cc09e419d8666 0xd54004820e827b)) (q (w 0x90c74c85230d32 0x193455e860703ae 0xdf462983bd0736 0x16f402480210666) (w 0x18cc0de819d0452 0x845c8813c8043 0x6f40ce85bd0c66 0x16bc1fb857c8043))) (q (q (w 0x4f61ae8d7c8093 0xad40dc86870f29 0x18420cec4e51046 0x300a0aec62f02ba) (w 0x57446f41b783a6 0x1242d785590f7a 0x2abc20e86b107a2 0x93425b85c90b1e)) (q (w 0x228c0fb81ab0d42 0x1a4a0ddc8db027a 0x34167831f0cb6 0x237c2fd82510e8e) (w 0x139417c88d902ba 0x1ac403485af0ab2 0x15ec35c806f083a 0x93425b821d0b92)))) (q (q (q (w 0x4f445181ab0d42 0x1240dd88e511b6 0x3604b83d103ee 0x1f3447283d10339) (w 0x4f620e85af03ee 0xd8c42282710d61 0x118428482f700e2 0xc2462f84f104ea)) (q (w 0x1df43bd86b90ea6 0xf4409e85c9111e 0x1f3447284e5056a 0x4f620e85af03ee) (w 0xe0a0aec4831631 0x3274094419d88ee 0x59c42241298a06 0x720ddc8010fba))) (q (q (w 0x6f61c283a1094e 0x198206cc0d90a89 0x2c9c58041d38666 0x59c65387f283af) (w 0x2c520eec85b1dea 0x9cc01041eb822e 0x11a2101c3a70982 0x841758685031e)) (q (w 0xccc10187a10b8a 0x1bc03486a2831f 0x2b444f420f812e 0x16241b6421d803a) (w 0x9d431b82b08457 0x37c1ac8e548487 0x7c1d383b28493 0x32c4371401f8406))))) (q (q (q (q (w 0x94e12e88de8407 0x1fb212ec40116a9 0x215476981650bf2 0xd4446f428b9066) (w 0xab61a788de851b 0x350c16e84d31289 0x244c35186a9034e 0x17742aa80c3006e)) (q (w 0x1b6c4a388110516 0x1acc19283290642 0x15fc33f87270d6e 0x21e404582810b4e) (w 0x47c42a80f71256 0x46441981251192 0x25c15688b31266 0x26142078c7e8117))) (q (q (w 0x11a400d855915f6 0x6e05180a10136 0x6c48980c50bb9 0x22cc08f885501ee) (w 0x1fb200dc08b055a 0x2154769816504c6 0x47c00d808b9066 0x39541b3401b8232)) (q (w 0x1774062891319d2 0x464045885501ee 0x6c1a788b3023e 0xf8456e801b91be) (w 0xbdc31b84588137 0x262c362827513fa 0x28619480c5159e 0x251a051c35311bd)))) (q (q (q (w 0xbcc419808b0142 0x215446485090a36 0x28678989468117 0xf8400d808b0a01) (w 0x22cc051809b1226 0x2b04124408b855a 0x6c1f0808b06ae 0x37c2f58eba8137)) (q (w 0xbdc252855906ae 0x4ac04d8d950a02 0x24045829507c2 0x22c1ac801b000a) (w 0x22e1e58acc8013 0x2b3204dc4611765 0x69e00d812589ea 0x346c0d88d47128d))) (q (q (w 0x232400d8501133e 0x19dc34a89468363 0x18dc1e585b70b92 0x11840d383e50a06) (w 0x16e418f8aa30362 0x6c49d8eb7056e 0x37c00488c90502 0x38840d38ac08363)) (q (w 0x24ca0d3c01b0362 0x153c0d083c30b02 0xe1431282c9085e 0x15fc0ec8a6d0d66) (w 0x244c23080c50b1e 0x24ec1af88550906 0x2400d8ca1068a 0x11f41ee8383024e)))))) (q (q (q (q (q (w 0xa041ab88c8824f 0x24093835b1166 0x49600d81250a06 0x392093c359065a) (w 0xd6442a8461018a 0x120c489847d131e 0x39609383551166 0xa040d3889b0c49)) (q (w 0x163c53682ad1166 0x232409284611276 0x6c650800901ca 0x35cc22a80a081cb) (w 0x2324495887910aa 0xa043fa80a3012e 0x2406f82ad1166 0x6c0728ac11276))) (q (q (w 0x355a004c28d1192 0xd3446f401b8a36 0x153c49d40098012 0x1c414680de8143) (w 0x2642a80091206 0xd4c00440a386ba 0x35c0c7400991be 0x4960d5833a81cb)) (q (w 0x39a093c46100a5 0x14ac2a541a7818a 0x15e433941b19602 0xba416a86cd0cca) (w 0xa2e04b8a668493 0x1aaa000c0970001 0x25c356428d812e 0xab604b8a00852b)))) (q (q (q (w 0x1a8a166c0970e51 0x25c35342d3812e 0xba604b859485ab 0x692175c0971449) (w 0x25c69741a5812e 0xcb604b8e7c8627 0x158a197c0971c01 0x25c7134343812e)) (q (w 0xa2604b8288868f 0x9a088c0970221 0x25c0774027812e 0xd8e04b873481df) (w 0x5521b8c0970869 0x25c13e4155812e 0xdce04b845484fb 0x121a04bc0970351))) (q (q (w 0x712029c56d00a6 0x52436c41a986ae 0xd5e0a485ec838b 0x1d2209dc33d0275) (w 0x245c72c433d869e 0xdde0a486e886eb 0x2bd21bcc2f90e29 0x3f418c43878f0a)) (q (w 0x22ec35788a28737 0x2b644f180d48773 0xeee1f5842d12aa 0xcc63f683310fa1) (w 0x3b9a1dec2830591 0xeec0c983bb1c42 0x9cc28043bf993a 0xf1616982ac8787))))) (q (q (q (q (w 0x121c2d3861b184d 0x2ee16f80bb0efe 0x338a1e6c16f1a51 0x1bac46e43d387aa) (w 0x241c16f880487ab 0xf7e16986a887b7 0x94a1f5c3e9077d 0xccc33e425384c2)) (q (w 0xfc613e87c487db 0x1daa1fcc4eb03b1 0x82c72d44018a32 0x103e2b486208417) (w 0x22ea208c0af0519 0x1dfa209c8d7021e 0xb7c371441b953a 0xd3c083802a8847))) (q (q (w 0x208221ac367020f 0x16aa21bc7db02d2 0x1e7c656826b139e 0x1f0473784c90996) (w 0xb7c5ae426b8896 0x7bc0fa8342887f 0x15ec35c83050632 0x1fcc0b4883883eb)) (q (w 0x20dc0b487f0888f 0x1156562866888a3 0x115e3f581691061 0x27222cc3330a45) (w 0x6ac41780210666 0x41c2bd8707058e 0x118e1a7802b05f2 0x118c232c34d1041)))) (q (q (q (w 0xd3c0158163016a 0xd4406f8ca700b6 0x2c040828b2688c7 0xd4c231847d8992) (w 0x7740aa846488c7 0x20b440d802b13aa 0x20c41a7835101be 0x16c1a9847d02c6)) (q (w 0x20dc16f8ca708c6 0x75c1a7802b0996 0x329c264847d02c6 0x2c020eec35300b6) (w 0x774769826f137a 0xd4c0b08ca703ae 0x2d3c04c82f483bb 0xd4c1a880df03ba))) (q (q (w 0x118e16a872a83bb 0x3a220eec4cd03b9 0x118409544658472 0x39ec723862088ff) (w 0x3e61fe80f8891f 0x111a1fec7510981 0x19542288543158e 0x16c26582710a96)) (q (w 0x5840af848d022e 0x1304266849703ba 0x1406e83a707fa 0x1d4c62f444786ba) (w 0xe8c23081dd0a6e 0xe9c260827301ee 0x57c06e8447031e 0x12ba223c0dd02c2))))))) (q (q (q (q (q (q (w 0x1f0421984cb0792 0x7740b08a3501a6 0x4ba228c5610f0e 0xc65384531a3e) (w 0x1fd421b412f800a 0xe741fe443788ae 0x4bc21b811708a2 0xac266800500b6)) (q (w 0x57c07b835906ba 0x58406e835f01be 0xe740694437888e 0xc08b83fd196a) (w 0x208a1cec0dd000a 0xe741fec7dd02d2 0x57c26681dd00b6 0xc21b8c910746))) (q (q (w 0xd641af844708f6 0xd64097816101ba 0xe7606e816102be 0x5841ac812f02bd) (w 0x11e449a412f81ba 0x4bc0ee839d01ba 0x152c514865a81bb 0xd7c06e839d1602)) (q (w 0x1564242412f82c2 0x9cc36384cb0986 0xd7c06e81b1025e 0x3760b08447073a) (w 0x1eb4097cca70375 0x3740afc1dd099a 0xe7626681ba81bb 0x13fa1d1c60310a9)))) (q (q (q (w 0x4ba21bc4830232 0x2bd2097c1dd099a 0x774223c7ad04c6 0x47c0ae412f825e) (w 0xc544e440d781ae 0x77406b80dd1602 0x47e06e81dd0242 0x57606e81dd0241)) (q (w 0x1f746d48a5b15bd 0x208c068805b02d2 0x5744bf816103ba 0x4bc0b0811f08ee) (w 0x47e4c7842c81a3 0xc2097c275056d 0xc6040808503c2 0xff46a880d50d61))) (q (q (w 0x5841c084cd00b6 0x2c041af80df03ba 0x58432d854a80b7 0x238c21e88e48103) (w 0x35b4042c8bb1046 0x5840d88af70a12 0x20604084cb03ba 0x1324580840d0061)) (q (w 0x2046b180dd02c2 0xc60688453099a 0x3c34357405b80b6 0x16c018839c8103) (w 0x258c215403183ba 0x34614d831c80b7 0xc6018835902bd 0x130206ec20f0d51))))) (q (q (q (q (w 0xe94221415d9916 0x15a0afc0031496 0x2f6c2594169818a 0x78603682ea83bb) (w 0x3b409981351551 0x1c1437f86bf138a 0x5401440ed9baa 0x6d406f41338026)) (q (w 0x104c38b88d6826b 0x3d607a80de836b 0x29a416482750075 0x303c2ee403b8356) (w 0x1b7a107c0511156 0x230a14dc1b3051a 0xb52175c28108d6 0xb740d986dd00ce))) (q (q (w 0x1c1c1408dd50592 0x1d0c40943158af6 0xdb44b88d4286bf 0x314019436d8b0e) (w 0x28e051873a8067 0x229a1cec051103d 0x11fa0a0c0c50282 0xa543b043fd84ea)) (q (w 0x1eac169440d8aa6 0x22b445882ad07a2 0x7b418c42ad80ce 0x110e65382ce87a3) (w 0x228c4ad85f9001d 0x15c03880df06b6 0x114645d841d0292 0x117407481771cdd)))) (q (q (q (w 0x256c1dc8253001e 0x1c406f835b1146 0x22ec087845100ae 0x94e20e85f30292) (w 0x28345bd85090295 0x11744ab85a70a96 0x58401884ad070e 0xb3a0a5c14904a6)) (q (w 0x11460078253899a 0xd6c22bc8a319a2 0x22ec02b807101be 0x14a223bc5a70d6e) (w 0x3fc22e854b0a5e 0x8423b8161070e 0x52e46b81490296 0x2b4062818f059d))) (q (q (w 0x11fe0a588d288ef 0xa1e143832d0df1 0x3a72241c2a1011e 0x82423f448584b6) (w 0x28ac05b8800891b 0x37c02f87dd00ae 0x22ec24682cf06b6 0x5a4451447f88fe)) (q (w 0x11fc24682cf1176 0x321c0d0836c82d3 0x5a446b436d9a6a 0x113c5158efe82d3) (w 0x584018838711a6 0x52e0a4814b02d2 0x1aa20b4ce7701bd 0xe84055447f865e)))))) (q (q (q (q (q (w 0x10b450982ce8157 0x43c2d387530412 0x123643988d28743 0xc4256814f01cd) (w 0x129606481ba8943 0x15c439899108ad 0x22ec46b88d30af6 0xe8402f8ad288af)) (q (w 0xb3a1d0c8bb16d2 0x15c257c0c50412 0x115c1d084b19146 0xc5225bc8bb11ae) (w 0x128425b431580da 0x31422844a191ae 0x12de250802088a3 0x317c29c873d199d))) (q (q (w 0x2f406288dd052a 0x1d4c036806708ee 0x21cc45185a700ae 0x235c43384a111a6) (w 0x239225cc8bb0826 0x842fc88dd1c06 0x2004196875f033e 0x17c05b80bf0fba)) (q (w 0xb3c4ab8057155e 0x12842b38b690412 0x237c45d88d710ce 0x12e425884b90296) (w 0x862258c8d71176 0x340a10cc5270a5e 0x67c3ea44b98a5e 0xa5410c876111ca)))) (q (q (q (w 0x18403680670fba 0x2abc085802111ba 0x169c4ab8b7b0ea6 0x3fc0b0856711a6) (w 0x235c43384a10292 0xc4256814b11be 0x11b4143410b8962 0x1e540a782a10966)) (q (w 0x12b415e8b690e9e 0x219c2d38b7b0062 0x1d431388e4850f 0x6ec3ee89d300ee) (w 0x24b4400407582c2 0x1d44d08a2b070a 0x169c5bd82870056 0x237c08584b711ba))) (q (q (w 0x12b446b84131176 0x52c25084b10062 0x126c68d40758292 0x249c4b783831aaa) (w 0xa3437240778e02 0x1cfc54186808217 0x7c23482d11a4a 0x32820a5c333031e)) (q (w 0x33841df428781ee 0xa86266800e851b 0xb461998b570f41 0x145416080db0a81) (w 0x66438440db8666 0xecc6298cb90046 0x32440cb83e3037e 0xd6c19986ef0296))))) (q (q (q (q (w 0xeb42f083ec8047 0x8920a5c3330902 0x327a0dfc333013a 0x2bea112cad9139a) (w 0xece05582c18d36 0x11b61f482250519 0x14644d780e91755 0x120627285090a36)) (q (w 0x2004250c5f90fb9 0x272225bc0610963 0x14041f781191466 0x1184411854d15f2) (w 0x18e45388be50c42 0x1ae4240805511ca 0x15fc2bd87b5149e 0xa0447180750ac2))) (q (q (w 0xc5208cc8bb1146 0xb3c06285dd0212 0x37c5b488a30232 0x22ec43385671d86) (w 0x272208cc8d311c6 0x3a943c18e0f15de 0x150423083e103b2 0x6fc23b82cf05a2)) (q (w 0x1234451809d0296 0x52403a81190666 0x327467089c88233 0x4641f483bb044a) (w 0x2adc1c3411980ea 0xa320dfc1610292 0xb44011428d87d2 0x11840588bb28047)))) (q (q (q (w 0xa045a288868163 0x22ec246802b018a 0x464018860b095a 0x72c28d828d00ea) (w 0xa3603a81190292 0x11840ec838519d5 0x12b4011814107da 0xccc0df8c470062)) (q (w 0x72c28d828d0c6a 0x225c03a81490232 0x311c14686351392 0x52408c81cb0a36) (w 0x674599402380ea 0x4661a28c2f0e02 0xeec69a80d90319 0x33432a40d999ca))) (q (q (w 0x238c1dd836d0a8a 0x347401940cd9146 0x3647678b50831b 0x2aca0cec3bb04e6) (w 0x1e5406f428d872e 0x1a14167431586b6 0x16d42a682b087db 0x7cc30b85d10c6e)) (q (w 0x7860f085dc87df 0x78406180bd0529 0x12ee65382f488ef 0x3c02260c14906ee) (w 0x1464322875717e2 0x6fc6368ad889ab 0x200c08d83f289eb 0x46e28d854b12fe))))))))) (q (q (q (q (q (q (q (q (w 0xf2c2db85c90c3d 0x237414881f7193a 0x37c4ab8aaf1176 0xeec28c80d906b6) (w 0x1234011834500ea 0x1e9466d814681b3 0x238c47285610c72 0x123401180750896)) (q (w 0x113438c414781b2 0x5ac074805f0fba 0x3640a3835b01be 0x366246802300ea) (w 0x15f456c83cb1939 0x7dc377854d051a 0x37c45d88dd0522 0x6741dd802306b6))) (q (q (w 0x51e03a80d9091a 0x60a146c0c91d05 0xf745a283830892 0x3c04293828d0252) (w 0xeec01185190eee 0x3642468149033a 0x1bba146c14700ea 0x237c47281f7067e)) (q (w 0x22ec46e8b690522 0xeec0118147051a 0x1d406c848d033a 0x51e3bb8f0081b3) (w 0x76c1c1824701e1 0x2ccc04d82ce81e3 0x221a04dc7010232 0x208c277819d801e)))) (q (q (q (w 0xa0404d88e517ca 0x238c45d80750902 0x2dec2b087b51146 0x8c2bd86b90b4e) (w 0x12142d2409b81b2 0x32c07888690bca 0x1f72078c519027e 0x2dbc030880102fa)) (q (w 0x4fc0128822827f 0x31b40f28ad90ece 0x52404d836101e2 0x228c46988bb00ea) (w 0x8c06c85a70d6e 0x26e0ce88a2804b 0x3c609f81771045 0x1bd420a806104ad))) (q (q (w 0xb7470a86d106e2 0xc8c1938491158e 0x5542e58bef14e2 0x3c426a88e502d6) (w 0x219c03a82810136 0x237447188bb11b2 0x1ed43c388a311a6 0x293c2d386b70ac2)) (q (w 0x237c06c80230afe 0x2dbc25b40f1804a 0x243c0bc8218827f 0x228c45d813f1046) (w 0x18dc10f82ce827f 0x1b9c2ce85550a12 0x22ec41180e901fa 0x2e1a0bec8e50b96))))) (q (q (q (q (w 0x7841808761033e 0x219c007809b0bba 0x67c465419d9146 0x78407b87610a06) (w 0x314129419f8bba 0x5f428d819d033e 0x237c078813f11ca 0x1adc35c8aaf004a)) (q (w 0x169c2bd89570f6a 0x237446988a30ac2 0x1d42b388671176 0x2d12012c0d90046) (w 0xeec094818307ba 0x4fe79e871081e3 0x18d427184450c5d 0x152c078813f02ee))) (q (q (w 0x31b41b08ad90352 0x4fa078c3bb0896 0x3c027413f94b6 0x2c045a282cf0caa) (w 0x22ec012844b0e02 0x13e03a80d91146 0x1adc0648acf1045 0xb3c2d3809b018a)) (q (w 0xd14012804f1daa 0x228c45d82810046 0x32404d404f81b2 0xb3c062898b1046) (w 0x37c5e189c9019a 0xa0402788e506e6 0x1d401283bb068a 0x237445d88d910ce)))) (q (q (q (w 0x13e06c88a30046 0x228c0a381bd1069 0x2cec2a68bc28137 0x146c31a83cb1392) (w 0x1ae407b817d159a 0x37c55186b70f6a 0x169c2b0857b0bba 0x3c446f81551706)) (q (w 0xb3c062809b11ca 0x2374451804f027e 0xeec43388d91176 0x8c03a8149004a) (w 0x1b5c019402581b2 0x15fc24386b305ba 0xa040aa8323064e 0x237447288df02d6))) (q (q (w 0x219c46c88bb11c6 0x1d42b384d509ea 0x12b406281610046 0x364012802b0062) (w 0x149c05889ec809f 0x32468181ba8137 0x308c67540b182c2 0x129c5d9838508c2)) (q (w 0x2e0c2d38aa316f6 0x26c46e88e511be 0x13c07f851b037e 0x58401884ad0056) (w 0x1d401180d9004a 0x18dc27040258292 0x16cc3d580ee809f 0x101402b80110afa)))))) (q (q (q (q (q (w 0x37a03ac5b316fa 0x118459b409b9c92 0x3661ee8bf2819b 0x16d2077c3470d51) (w 0xe7a078c1f30ba2 0x173420b417782f2 0x146c1f5418387f6 0x2a2c1228926833b)) (q (w 0x208c12d8ebc8353 0x3dc20980fd00ee 0x7b40d4831f0632 0x11ec37d8a8b1a46) (w 0xb9203bc0251176 0xbfc10b85dd08fe 0x100c2d987c5007a 0x6a6152857f15d2))) (q (q (w 0x6fe07b85030825 0x17740ca80b30821 0x6a401e82ff042e 0x2ba420185b30f8a) (w 0x1a4a01ec2a50afe 0x14640df40b3935e 0x9ec1b141a98826 0x6fe2ee867f011e)) (q (w 0x104c0d480cd05e5 0x313c46940cd81ee 0x56431b8b75162e 0x16cc3e283cb05f6) (w 0xfdc4ab8aaf11b6 0x23920f0c31f11ba 0x2dd43d940b38166 0x139403a83cb0b62)))) (q (q (q (w 0xc7c0f085c90166 0x169c3a985f31176 0x941fb8957155e 0x1d6472807711ba) (w 0x15fc52780cd1175 0xee2066c957155e 0x237403a80cd062a 0x9445d807707ee)) (q (w 0x3284209407591ca 0x10bc20f407781ee 0x228a0f0c433070a 0x17e40f9c35b001e) (w 0x8f403c80df0fba 0x1e4c46942198bba 0x6a441183e90e32 0x28bc10c841301fa))) (q (q (w 0x36bc20b843303c2 0x238c46f85891176 0x2ba42b0878711b6 0x239401280750afe) (w 0x1a3424d85568353 0x3dc20982f30a32 0xffc238872e83c3 0x2df41d884670072)) (q (w 0x1a4c28489d50e26 0x239446c88670166 0x8662e485a70ea6 0x86418f89930631) (w 0x17240f085dd0022 0x22ec23d85af0352 0x1220d4c02511ca 0x93404d41e1992a))))) (q (q (q (q (w 0x26e6d78dc50f8a 0x12441ad800f0559 0xe2429c80df0bf2 0x234c6bf895b18be) (w 0x2abc0c1875310ce 0x15843c3814912ae 0x236c2c485710032 0x17742d3857f15d2)) (q (w 0x235c1fb88dd019a 0x60e57082ce8033 0x7842d885071286 0xe143a988d70032) (w 0x33404d85dd015a 0x16242b881a10b4e 0x2abc1fb857f15d2 0x236c2b0878712ae))) (q (q (w 0xe6200cc8dd1176 0xc7c31b81bf0806 0x139428c80b30d1a 0x33404d85c90032) (w 0x237410885710342 0x2ba455781a907ee 0x255c2c487870f4a 0x1d446f85610afe)) (q (w 0x22ec46c886711ca 0x6601288db11c6 0x110428482fd0555 0x1d607b863910ca) (w 0x140c3ee83e91231 0x3f424088231cc6 0x238c45d80f70826 0x12aa04dc5610f6a)))) (q (q (q (w 0xb3c653895b0896 0x208c27788011646 0x22ec0a488d70bfa 0x1ae43a985610f6a) (w 0x2ce2d386b70af6 0x398c30880e91015 0x37c3ee845d04c2 0x5244698d7f00c2)) (q (w 0x2cc2408e290cea 0x238c00c86390136 0x1f7204dc5610f6a 0x237a059c06104c6) (w 0x18e446d809b1306 0x26e01288e30032 0x208c1678ca70951 0x22ec46b8307040e))) (q (q (w 0x1dcc24640cd91ba 0x1ae43a98675019a 0x15fc57487e10af6 0x18e404d83f711b6) (w 0x238c00c85610f6a 0x33601285a71176 0x5ac73085cb0079 0xfdc46e80cd11be)) (q (w 0x255c3d28aaf0136 0x22ec46c88670ac2 0x18e433a802511b6 0x3bb200cc8e30032) (w 0x329c0bc8da91596 0x1d0201ec52f0bf2 0x13741c1409b82a2 0x1eec60640cd87ba))))))) (q (q (q (q (q (q (w 0x2b406283ec82d7 0x3c7c1ca8f168353 0x6fe2ac855b14f6 0x78640685f90fd1) (w 0x11a2103c4790955 0xeec13980e10322 0x112c32540e18dde 0x17e40f980de8433)) (q (w 0x15c0a4895b1afe 0x60a0f9c8bb11ae 0x17e44b188011646 0xd6c06f805f0fba) (w 0x60c22888a28307 0x15c056841303e6 0x169c35b88bb11ae 0x2dc06488008307))) (q (q (w 0xc5c4118207059e 0x115c05688d71176 0x6402b818311ca 0x20020c1c8d71176) (w 0x1cf423a80b7121a 0x2442488509052a 0x256c62f853900ce 0x104c433814911a6)) (q (w 0x235c02b801111ba 0x19e2d387531176 0x10bc1fa8003075d 0x112c5ba81bf17c2) (w 0xc7c1b140038432 0xa9c17180af0d22 0x260c5ae88010c6e 0x219c26489d5099a)))) (q (q (q (w 0x37a057c8dd11b2 0x20041ad85f91ab6 0xb3c06280b71146 0x110a057c8bb015e) (w 0x1f7451588011646 0x2d044118daf00f2 0x2bc47283070b96 0x19c00188df0b12)) (q (w 0x1ed435b87530d72 0x15842d3857b0f0e 0x104c0c188dd00ae 0x238c45d801911ae) (w 0x2722001c02511b6 0x17d464b86a501f2 0x1e665083e90776 0x2be0388b690281))) (q (q (w 0x26e363809b059d 0x177436380af059d 0x236c00c88d30136 0x2baa057c003004a) (w 0x1e620e8c7f00f2 0x640128149015e 0x38404e40af8006 0x228c377829081c3)) (q (w 0x140428d882281f3 0x2720c1c0f701fa 0x20020f9c8d310e6 0xb3c3a080b70166) (w 0x2ce46d88d303e6 0x7f428180cd1001 0x208c23083ad0a36 0x2de07b80fd0306))))) (q (q (q (q (w 0xb3c05b855501f1 0x2dec05983bb01c2 0x2bc2ac85a70d6e 0x9400c88bb0006) (w 0x52451583868007 0x13c469e84188033 0x12b40a78740815f 0xf2c56a80b38062)) (q (w 0x1174731850909e2 0x1d4c0a480ff070e 0x2cc46d40b78b4e 0x2ce012800311a6) (w 0x12b40da85090161 0xc405981490396 0x12940e540cd8006 0x38600180b30292))) (q (q (w 0x266c108854d0f4d 0x10b41e584f308c2 0x58407084b9089a 0x1d4c05981490396) (w 0x2dc2bf8ae90b4e 0x236c20988e3019a 0x2de012800311ae 0x2cc05b851b0161)) (q (w 0xe0a480030396 0x2a2c7638223124d 0x1f2418240b39e3a 0x140413a863701ee) (w 0x1a3205bc12b0566 0x18dc2308bf318e6 0x2202066c6210c4a 0x61c0c58875170e)))) (q (q (q (w 0x19f42f0850081c3 0x53e5a1836681f3 0xde20dac2cf018a 0x25d43c041f3994e) (w 0x7f60a4834f099a 0x3142d386b7029d 0x229a0a7c1fd059e 0xd3c0a781fd92ea)) (q (w 0x7340c2829a829f 0x3c26083668423 0x98c1ed421f899a 0x1b740d9807105ea) (w 0x61400981cd05aa 0x1acc01a81090066 0xa04243857f0bba 0x1ffa0d9c0c50292))) (q (q (w 0x1843ed82630176 0xb3c0d988bf119a 0x5c0a78567043e 0x188c17a41b3869e) (w 0xd3c04e8a5b0666 0x6cc1a880df0292 0x3dc72041b3829e 0x3140e6c5dd06ee)) (q (w 0x37c0d982cf043f 0x37c4d8814f06a2 0x6d20a7c34f06a2 0x53c2d386b70996) (w 0x6d61a780168367 0x88e4808307104d 0x6ce1a781b303f9 0x132c167821f1361)))))) (q (q (q (q (q (w 0x53c1a7835101be 0x25d445f414f8366 0x42410882c88367 0x53a108c2811baa) (w 0x8443ff421f895e 0x32425a80150176 0x15fc35985a716f6 0x91676081c5006a)) (q (w 0x2fe2123c3851341 0x8241678245120a 0x169c2ee86b716f6 0x91610f814f0ace) (w 0xcc2129c209029d 0x2684230844b05e6 0x32840de8bb3085e 0x17745bd805f01ee))) (q (q (w 0x53c0a4834f0b4e 0x87c1228253059e 0x48a10fc35101be 0x1adc0a784af014e) (w 0xb3a122c21f0b4e 0x87c06282538996 0xae4003836684af 0xd145d280a715b2)) (q (w 0x9142ee80f71942 0x6d40a7821f04ae 0x5fc4ae882a843f 0x22e418388b0848b) (w 0x1ec4a98021103e 0x1d4c35c82451156 0x15842d3857b0f6a 0xd3c450821f029e)))) (q (q (q (w 0x227c0a4834f03be 0xe7203dc14f015a 0x228412bc5dd01fa 0xa3602b88aa84c3) (w 0x1ee1a7807b04c1 0x268422587770661 0x9860a481bd085e 0x155402f80f71942)) (q (w 0xd3c167807b029e 0x2e410f835101be 0x53c10f813e8173 0x68410140b98172) (w 0xcec16f81bd0407 0x1acc0e280c91012 0x15c492857f0bba 0x3141a780b9029e))) (q (q (w 0xa22148c07b059e 0x1dfc19d82a30026 0xd5c06487ff0912 0x15fc2ee86b3006a) (w 0x31414888cd1186 0x1ec10f814f059e 0x87e0a782090172 0x3142ee80a70389)) (q (w 0x87c03d814f059e 0x1ee10f84cb0172 0x116205cc17f1a51 0x31341c1859b1b62) (w 0x1f020a7c3330296 0x2714111421f82f6 0x842111c9fd141a 0xd4429e4291821a))))) (q (q (q (q (w 0x147c14dc34f068a 0xd3c0de85848547 0x1acc1a280330342 0xac01884ad0afe) (w 0x1ffa152c34f00f6 0x18e4284877f1aae 0x232446388cf17de 0x58426a82a5119a)) (q (w 0x1ec01585610f6a 0xd140c642a5869e 0x2dec06288f2831b 0xac01884ad0b4e) (w 0x39c46142ab869e 0xa94155818d055b 0xac062857f0d66 0x1ec01884ad069e))) (q (q (w 0xa9601882c0831b 0x1ea0c6c18d00f6 0xac06282ad020e 0x1ec01884ad069e) (w 0x357a0c6c0df031a 0x5844cf82ab95b2 0x2082159c18d00f6 0x8e446188cf00fa)) (q (w 0x71406285a70ea6 0x6341598d5d014e 0xc4256816101be 0x1f61a7807b0056) (w 0x5943ff80c91041 0x1f20b2c7db02ce 0x534232407d86a2 0xd3c01580c50292)))) (q (q (q (w 0x1f403d8031095a 0x33dc4fb407d86ce 0x152c565845e831b 0xace21a807a8473) (w 0x1f6c410845d0e31 0x2e43ff816702c6 0xd3c0d3802a8583 0xacc03e82c11186)) (q (w 0x1f603d8031095a 0x5840b2826f0461 0x23f40aa8908834f 0x52472a807101c2) (w 0x52c62683828463 0x17c130426f8666 0x1f403d80df0056 0x1c45374261869e))) (q (q (w 0x8c61188a028567 0xb060a485f91af1 0x8c4160828f0565 0xac0b080df04c2) (w 0x9861a8834f00f6 0x26cc11c8407099d 0x15041f080db0a96 0xb44199826309be)) (q (w 0xd3c1a881ad0296 0x13ec64842c18042 0x146c4bf8c4701f2 0x193a07cc0210666) (w 0x3e45a7818d14c6 0xd4401081ad0582 0x5840a4834f04c2 0x98603e807b0062)))))))) (q (q (q (q (q (q (w 0x2cb444981bd1445 0xac0b0844b00b2 0x7941c142d5869e 0x34ec05c8c6d14c6) (w 0x88c47d42dd8c8a 0x14244ea869700e2 0x52424e804b09de 0x37c2d387530b1e)) (q (w 0x1f413082d505ba 0x88e03d81610062 0xc40a485a91dd9 0x31b216ec16106ea) (w 0x88c15982dd051e 0x1ec0b080df05aa 0x82111c35104c2 0x9841118351029e))) (q (q (w 0x29aa0a7c07d069e 0x34c421385cb0a9a 0x292c3aa81bd119e 0x231c0b282b9089a) (w 0xac2c78aaf029e 0x37c744834f00f6 0x23241a8814f0292 0x19ec3ff41bd829e)) (q (w 0x6f41a882c101f2 0x1ec0188161069e 0x6ca03ec14f00fa 0x1ec0a7807d034e) (w 0x1f652b8e7e80f7 0x3e649481551271 0x53e128824f0685 0xb1a07cc0f91265)))) (q (q (q (w 0x28fc0d5824d1bf2 0x1e540c4831f01f2 0x15fc359814d0e9e 0xac0b0857b0de6) (w 0x124c23940f9869e 0xb220a6c6250c42 0x1f20d3c0711bb2 0x1acc06f834f021e)) (q (w 0x1f6140807b0afe 0x6f6180814f1329 0x69c47f88fd1206 0x6a4038806b1942) (w 0x15fc35980f7021a 0x6f20d3c57b0de6 0x246c0a882c900d6 0x4344b689b714ae))) (q (q (w 0x15fc359834f021e 0x6a603d857b0de6 0x6a20c5c18b0819 0x69e03d834f034e) (w 0xb9a02dc4c700b5 0x1c2c2b884030b12 0x30413b832d0316 0x21ac6ec82c9058e)) (q (w 0x5241a78e5511fe 0x1c42bf8ae90d66 0x6a6062806500d6 0x1d3c3ca84830bb9) (w 0x2f42318392837b 0xa2a111c0c50186 0x1ac130c28304f2 0x9de2bf86b30592))))) (q (q (q (q (w 0xb24163829f0511 0x55c01a81ab00d6 0x228201ac9910e0e 0x1ffa0abc34f08a2) (w 0x29c06488cd087e 0x177407b8ca10246 0x1adc45088c502ae 0x6cc03d834f0b4e)) (q (w 0x11442ee41239192 0xbc0da807d0513 0x48c03d847b06a2 0x11c5f4879680fb) (w 0x11e0a4834f08a2 0x1f409181a70bb9 0x95c0d3c35101be 0x1f4091834f008e))) (q (q (w 0x44032825c836b 0x6e4360808f0272 0x142451e81f10652 0x10740bf8d5713fe) (w 0x14440f88b310c2 0x81c0ef4139869e 0x11444558aad0272 0x16bc0a4834f015a)) (q (w 0xd4406f807d0246 0x69c146407d836a 0x48c1a781b500fa 0x50436382ce80fb) (w 0xd3c22881fc8273 0x7341b3414180fa 0x6d63a082ce834f 0x7144b68c0d194e)))) (q (q (q (w 0x1ec0a485dd06f2 0x48c03e8141034e 0xd3c023813880fb 0x241c1ed822a808f) (w 0x229a091c90311fe 0x2c040ef4141867a 0x2e40a4834f0373 0x1ec23d8c4d034e)) (q (w 0x69a103c07d1c52 0x1f47148207008e 0x69e0e285dc808f 0x81e225817b12c1) (w 0x6e402385dd038a 0x52403e838f168a 0x6ce0d9807d869e 0x11c15081f3034d))) (q (q (w 0x17720d3c1b300fa 0xb3c062835102d6 0x1f40238149034e 0x11c03e81fc808f) (w 0xab42564047869e 0x10d4023407d8062 0x12b406282a500fa 0x11c1a7802b0062)) (q (w 0x23143a088be80fb 0xc401584ad018a 0x1f421a807b069e 0x34640b2407d808e) (w 0x3245e0416b808e 0x69e0a48ef10fca 0xc425680c51209 0x7d20d9c34f0056)))))) (q (q (q (w 0xa7c0a784030626 0x30416382c90316 0x1fa43f387d31152 0x194035805f1d76) (w 0x37c0d981a7021e 0x1bcc3838ae906a2 0x169c2bd857f16f6 0x12b406285af0292)) (q (w 0xc479d834f0056 0x1ec023807d02d6 0x43e02381611106 0x634091c0710245) (w 0x15843d2802b04c6 0x52417a807b069e 0x37c2f482f4829f 0x341c091416b86a2))) (w 0x91c5610f4a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1787947744971800582),(1,136352328269855),(3,56220806644775441016283158),(4,131956093378672),(5,1139547609016713330),(6,69520318659500675223216175),(7,83566574952471),(11,12214755382),(12,8892262994214253764639),(13,986402130800910489),(14,14362787926),(15,1058472920454586482),(16,129208120197234),(17,9150643533478849101855),(18,1117019714067316767),(19,381132868005308981046687492546814489575441),(20,517972787932479526),(21,12214255649),(22,846826250399497324248616034395),(23,8670987648569691291822),(24,1761313),(25,93695994163116321102151711),(26,8782565639842110285384908540207126),(29,7261870192064704909931283600498710),(30,1139547059394945169),(31,1302574),(32,34759975013187610843996182),(33,4612167953620597448730),(34,139104395567159),(35,1058452027786657823),(36,8486367028263948730410),(37,132505916678297),(39,74054824005140013426073642),(40,12215099446),(41,7748177509188844838934),(42,139103993290967),(43,409860003831472150),(44,139104395845792),(45,1058464123824840849),(51,579421832443650317701834080287),(58,7708231791210006797421539622346779),(59,8670902065331953721371),(60,581901339779362825353383100530),(61,127006546542623),(62,1058452027787337759),(63,139103992750195),(64,65892287042749350055206967),(66,76171477085575591450533980),(68,85214298890262),(69,120410416037963),(70,777502515631795554164232568879),(75,2332742053813671624023010051375133),(76,118211393101981),(77,581898014015454892557527670811),(78,8338914727845095194738),(79,14161666199),(80,8855491060922825105507),(81,8855423544313554976880),(83,136903090774173),(84,126034796605192810220724249),(85,129208120172751),(87,7708172374925484602595248007774234),(88,8117499743118789156897),(89,9335137998015013798062),(91,4584369330238999902557572564484155),(92,132505849569433),(93,544998782669348889),(96,11437373171306787553299),(100,13892821145),(101,8634067138824910782578),(102,7505118023555179703296150748282930),(103,9335169514411882913907),(104,465521978768795551508016021619),(105,114362632364189),(106,14228791503),(107,120410952949907),(108,626471413208890030132980998347),(109,41875712499088807383011130715090862194),(110,247611886060686520946245517330),(111,1425454),(112,138554169499683),(113,109407246106646),(114,8671010164365583343730),(115,63228026216470),(116,1135012671697158205),(118,2332707379100971301852674569478166),(119,2028387053007461865898507810070534),(120,13356005718149585920045),(122,95668115996751),(124,41875550215040479087311972043013218326),(125,896306371617738378730550288463),(127,864778000343646241),(130,121509457936414),(131,7120961158847781937183),(133,1346594981489491974),(135,1058459724839075871),(136,14942272559708702466054),(138,11437229051170372370439),(140,42041866001037499714235459890570707059),(141,70730241085243672197570675),(142,120409073909917),(143,116562125734033),(144,986393882181984390),(145,5030631862445306641215275560984607),(146,93696215596118192817561625),(147,64329081315379),(148,66499000662538279307149450),(149,124258908258418),(150,9334984859132726820954),(151,806203161198420015),(153,63229100089351),(154,1121523314097201198),(155,9335169523759611019379),(156,581898014753648958112138518551),(157,1139547610627449013),(158,475416127398890580098064801839),(159,120410953343090),(160,927847638325534774),(161,7018293144695921463864569297854494),(162,626472924366164547869290889416),(163,9335106464020253900914),(165,71032915284526946693070962),(166,916177787546131378791088799762),(167,594277415146534288253048332319),(169,563016481592762393),(170,2535581007247792588184223685558303),(171,869296986556456983),(172,8634112159971267207218),(174,118211393142934),(175,8634116677870652891271),(178,7637789795215175065631),(180,113261375782943),(181,1085480772847272094),(186,132506722099376),(187,9335133493863080239249),(190,284378443718082695142725151395720944907689239892983839),(193,8080619765763607355419),(197,4206335084793312657414),(198,136903896080529),(199,1058472920454709362),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,9298240006262598221958),(206,1058466322848129158),(207,270900657559073929753023882701572205005344138055639062),(210,255045873156951779398740230154),(212,2676402517832777719168129698307196022520274968),(214,71032915284523648158122098),(216,139102651023520),(218,963872581751529494),(219,259997331082647404038888439814),(220,918834390146154519),(221,864778000075456545),(222,2312459631818345799072432349503514),(223,626472622171603138406864511090),(224,76473450461718548955234418),(225,8458391237142673787398800298926106),(226,981886983817388059),(227,2332704912893443004169322554933273),(229,864793393640996897),(230,542280004007987621631562604566),(232,563016481593237607),(233,76171477279255116050219122),(235,120960709042321),(236,47834259308566),(237,132505379897520),(238,12618563858737716748310),(239,963870386419859479),(240,1139537156407230480),(241,1085496717980836020),(242,8634062631926278717554),(243,1062978719843885228),(244,128103306305670),(245,120410617405597),(248,4612194957624229470234),(253,86871687438366),(255,1121520566727778418),(256,10994736881380184383498),(257,1040440373694365735),(258,1085496717980688557),(259,132505044263069),(260,15503909071),(261,1062978719373975691),(262,1080981022584717456),(263,8043600100958507622422),(264,421969244703354975981790823339307602886662),(265,9298240006267967193133),(266,522480784801194034),(268,9298276038364058403023),(269,4243233067197262110767),(270,1040445325590577175),(271,1085488470905331869),(272,128452353101016640017219596),(273,193140409412957761349448032266),(274,1040453024655990986),(275,9298240006267967594703),(278,9298244509318241714383),(279,136905372786861),(280,623994323983012536758233849887),(284,8855428060561995464848),(289,124252666609715),(290,120410416357529),(291,13892722759),(292,5132066196407361559579368845656178),(293,1139539913509404845),(297,16711630934),(300,36557907891832599816247581592617476118),(303,1121525515335147634),(304,2332742053813524032056022133964806),(305,14698094737),(306,37783175023969513712836634),(308,1139543212648005749),(309,1085485721589391520),(311,596758131850837812301245366386),(312,120960507437201),(313,120410953375858),(315,19109822904840388723010964683852341270),(318,168799163856272483143475468774585410043938),(322,71636935409356817899446294),(323,129207314800667),(324,837699769408413722),(325,264949393471234821048244518918),(328,51509917566327511716527200114661572614),(329,100617327632498),(330,1841990940500246534),(331,837769598330101906),(332,136905640812658),(333,76171514199766513923661939),(337,9187564044875917172851),(340,869283242459783191),(341,1121516717631668384),(344,134155586650226),(345,7600761203476243161119),(346,981890282352500763),(347,481918149437308975),(348,120960172171409),(349,139104932602001),(354,3357573164031870754841),(358,1837523629186318408),(359,14362820694),(360,1139539913844940914),(361,1751918947952836614),(368,563012083009683516),(372,309521583996843522005055995938),(373,65893319875754501448589363),(374,1121523863517569138),(375,111829881547431942942285874),(376,9335174017465378676850),(378,113260302041135),(379,134154512908402),(387,940939013525403961419945697309),(389,4612203994514123972650),(391,1085489019654225950),(392,9335174026812368273522),(395,563012631691485213),(397,37783396492986988374745143),(405,1657439569421631536),(406,1823983689890258962),(407,14351814606019314769930),(408,5111761502068101277265795230326800),(409,129208120270962),(412,864791194214522903),(413,11437526309087280939033),(416,7895918115859816964126),(418,15705333875),(421,139104933027954),(431,15533140412442839244822),(435,1581102),(436,911196411547415071453705011247),(438,4685796232328693161147684136353847),(439,206716307144808),(440,15053052125886106181711),(442,136905372205213),(445,15637356600),(451,8892195421527541555231),(453,16712081617),(457,12027664488512367419398),(460,1693419988130267192),(461,270248416054075421),(464,571990867145398238511377375263),(465,7626810007715084200239888490496030),(468,1531950),(469,139104596238397),(471,126458200121478),(473,1058472920723611763),(476,7084387493898434871322),(477,14698537099),(478,11437499269896189689875),(479,8670960626971927199878),(481,990912328974418034),(482,247613398103517339262421909510),(484,1080969473349263407),(486,132505849290905),(488,94012271190042),(489,13355924648407215857675),(490,1053947878403596331),(492,12175256455500821782538),(495,247603725516224686323537100806),(496,120410684416114),(498,63779392602162),(499,1139547608681250930),(503,940943844211168035737010921517),(504,20605366676720917908702815054700265506),(507,1053968769527734371),(508,3357699275819103510550),(510,124252465029171),(512,1139531115201470578),(513,1612345298024603689),(519,111829918476949987696984103),(521,981890284365537307),(523,1657386792527921232),(524,1711436585126035516),(525,9335043396577268260889),(529,66527433252889),(530,1657386792527921200),(533,968390482010407057),(539,8117553798961654112403),(542,4612231017210392829981),(543,544997684231462937),(544,1711436585663037500),(547,986393882114883617),(552,102258272624663),(553,14430118033),(554,5030423856781267796783771928715319),(557,9335174029561348718773),(566,129208120205519),(569,12470404365078758055954),(571,1012658830597341971164761939978),(573,15436898419),(574,968380033361125406),(579,30790016974870),(580,544983387359035417),(581,1121511768218574962),(583,276895188119542529707702894009510433681369394770706466),(588,139104060350578),(590,1646745),(592,139101107068944),(595,47833453879327),(598,1753174),(599,8523328109434951163927),(600,139101106012176),(601,188022327492630),(602,188022327394326),(605,968387180186804271),(606,12886204462),(607,38386042735230309766337391595998986354),(610,16711868620),(616,14430077081),(618,1139539363283337331),(620,16711778457),(624,66499000275189672045895722),(627,777497074875311477974374957103),(630,1558296054712647754),(631,16174522521),(632,1558296054712582170),(633,1558295504352788506),(635,810742502202261534),(636,1139539913173852367),(642,990912328102002771),(655,139104932995265),(657,8560329705972183711912),(659,1139542662825287794),(665,139103053611165),(667,3506368),(668,12765628834750780792858),(669,1058466873409265803),(670,623997044324487282064853745838),(671,13577366650333239771216),(672,76171477279255118197964914),(673,139102651031667),(675,139104395829436),(680,194620672491619),(682,10551929453568162258970),(684,15705358563),(688,413),(701,432),(702,58830449360938),(703,420),(711,416),(715,891425031574052344718489354278),(718,563013732679901244),(719,1139547610560651485),(721,139102113751193),(723,428),(724,132505178193967),(732,424),(737,16711393425),(738,129207784546474),(745,9298244509317503516873),(750,17594266632214),(753,1058472916629209118),(756,132504104468625),(759,9298244509318241452204),(764,16979796113),(766,940939013525403965817992208413),(767,4612172457219889520669),(771,9003029041347177382002),(772,16980582641),(773,1058466323318284403),(777,9335169523211465982067),(780,114852565067381536404766771),(789,1121523315976298665),(792,136903896154227),(797,139104395911328),(802,139104395944096),(803,13724936103172250435636),(807,8671010163818982113394),(808,63779392733266),(810,1116998272919207993),(813,995415378846400626),(814,911196411547415071453705003055),(815,626472622134709627167352127603),(818,1139547610090455154),(824,4464580488031405129753),(825,1139547610493157490),(833,86441553801710807428620317),(845,986405980031524979),(847,990912327095312498),(848,26391433527334),(855,517946946456313882),(856,113262583742511),(857,3449143),(859,3514655),(860,3547451),(861,136905372688591),(863,3514649),(867,129207314866290),(869,297135834677144667480610062360),(883,14020088505352482938909),(886,8634112159971199729702),(888,3481903),(889,3547439),(897,7505070978810781734718419558088734),(899,3547447),(900,8707921672960638042284),(907,517964540790104090),(909,136903090479249),(910,76473745587107379573063794),(911,3318099),(912,1139547610090717298),(914,1035926881885814886),(921,8633778867209890963487),(925,1080944184179867760),(931,3948067152569081397327),(933,9335038907277064642675),(934,225331384312115152915699851293),(937,3514715),(938,1139537714150506703),(941,12618554836696934572054),(942,1139547609687761010),(945,136903090495645),(946,7302553858654636807934968194465862),(947,132505916833952),(955,1139539362612633714),(956,64684246675877802044678174),(959,66528238559257),(964,9187537018878160076914),(965,130304208887976),(967,1040453024588947570),(968,9298275992726473170974),(970,481918149437284378),(976,129208120082546),(980,936862529195171882),(981,409868250168680467),(982,864778000343957537),(983,20106885893416393068388679796971061282),(987,1139539913106628796),(988,70730241089747271422132338),(990,896306371543924372040243961903),(991,9150670557827942686920),(992,132505916858528),(993,9335137989766931775669),(994,517973337956999210),(997,1135012667334762611),(999,7342811701979354568379362254905374),(1003,12765561280206010277917),(1008,70730646814520904912887867),(1009,886435798775146797732618633263),(1018,4243233054552609906714),(1020,945853786403782712),(1035,869294793304752159),(1054,11585118278274758623261),(1071,1121528814205984976),(1076,16174973137),(1079,139104932962539),(1080,132506990731465),(1087,98968060395688),(1089,16174932128),(1091,9150449851754151821334),(1103,127008023109782),(1108,8486322008206566809616),(1157,8043744286519219970071),(1159,105562780590111),(1160,105563720646735),(1171,1139543212648005808),(1174,1540278906014588953),(1185,13893214406),(1191,1819518574713471015),(1192,14228791499),(1193,139102114029721),(1195,3408064),(1200,13960339616),(1201,129206509478033),(1205,1693419988130340967),(1209,856720400505552597449374777372),(1212,1085494517682217105),(1214,3481959),(1216,120960977551443),(1224,3547423),(1226,11142297321521979711530),(1227,13892198471),(1231,15503843529),(1232,13893157009),(1234,34714767716475112885402438281566097306805923577890),(1235,13577348635934796931113),(1239,121508920787034),(1240,927841582420713503),(1244,12952387614),(1245,8154325639885516103763),(1247,8855491084563197567006),(1249,1085494517749522601),(1252,105562915291270),(1255,1040449725382910154),(1264,98967590625448),(1274,16980254908),(1275,136903963189393),(1276,9150269686871960772624),(1277,139103053766856),(1286,3416411),(1294,7822320312742178685040),(1301,13892788369),(1303,13208413754460270542886),(1307,8633787858466026315806),(1308,12765664862997775466522),(1309,8634112154473641828406),(1310,28723617905),(1311,91277847448039477437923375),(1313,1139539913106604205),(1314,927841588460568607),(1317,127007553347719),(1318,94905289007684416478355482),(1319,3449203),(1320,954878032853196847),(1326,106115354804254),(1329,136353804820632),(1330,16980123805),(1332,108202661326189092844003375),(1334,3416435),(1336,13651153631026661179442),(1338,1085496717980852429),(1341,132505379938511),(1343,13208332681418425950255),(1346,129207314800711),(1347,8634058098081557733406),(1349,1139543212648317098),(1352,139102985822269),(1354,1139544862318485724),(1356,1139531116342493384),(1361,3481963),(1363,139104060407989),(1367,3416427),(1370,7342858740676651187795383269417007),(1373,11437765008663691845682),(1378,37783396492986988307603485),(1379,68727597850680),(1381,14765596832),(1382,120410416431258),(1388,14832853192),(1396,3449191),(1397,116562259869774),(1398,129207314784410),(1404,129207314825421),(1407,1810641),(1408,1761484),(1413,120410281861259),(1414,139102180860061),(1421,819734300642893855),(1428,14020088512500382474269),(1430,14295892128),(1431,132505916399761),(1437,13356005721448725102666),(1440,563012083009781840),(1442,1671321),(1443,2040012),(1447,711654513233231905),(1452,1139539913509298381),(1455,3210048751038095417370),(1456,129206576603341),(1460,1499182),(1465,139104932724896),(1466,16174932170),(1469,3514711),(1472,9150666051479267893383),(1473,28455182449),(1476,819754099772031030),(1478,11437373169657520209951),(1480,130306356666570),(1490,1121523315976560841),(1499,139104597409992),(1500,119861130453138),(1506,1044962122311319758),(1517,120960976576539),(1520,9335169526511208890573),(1521,1121528812259319953),(1522,11585118260681968443421),(1523,120410483581133),(1524,14698537165),(1526,9298244509318241714380),(1527,114852565094406983399596124),(1529,9335151511563212128460),(1535,927841589400092719),(1536,13758603409),(1537,29922832695026112912244742),(1539,9298240006267967471818),(1541,5132046386646391757549858316468368),(1549,76473745650166570851860680),(1551,120960977616923),(1573,222108463186019),(1576,3539127),(1579,139104396075209),(1580,1139547609687875765),(1582,136904969937096),(1584,76171181784504590567866398),(1585,1612416766616059942),(1587,1139543212648366292),(1590,1135039612953878729),(1600,103371644007166290231484498),(1601,188030649032726),(1608,8670987639222433071242),(1613,13208918209852317950050),(1616,129207314800794),(1617,106115086336030),(1618,13208413748962376736809),(1619,14429692049),(1620,1139544860908855453),(1621,108202698242195238399959087),(1623,886401642377635721902182293551),(1625,16711917725),(1629,9298244509318241714379),(1631,127007485730951),(1632,93700311349817185785012246),(1633,1121528813870252239),(1636,136903090692231),(1638,139104396075212),(1642,9335137998015349399721),(1643,869283249371987984),(1644,132505044304017),(1647,8486430102296889712670),(1648,127007486197895),(1654,58336611359628461123166238),(1656,1121530463137489065),(1657,8855148803289835233310),(1660,932350686586437665),(1662,16711598166),(1664,9187564043223227007144),(1666,8523413693780991590574),(1669,1121530461862592696),(1675,869251356622643230),(1676,13893116049),(1680,13651113095330338922551),(1688,8523413684433464967302),(1691,69823804979453883109982342),(1692,111829918476942290041921591),(1693,136905372688544),(1695,1612416766616289318),(1697,11437499272096421175334),(1702,1121528813870399654),(1703,11585118260682304167978),(1707,120960172171417),(1708,111830250518345513156714546),(1709,105562780327967),(1710,139104932716704),(1712,1058472370632253579),(1713,13893189777),(1716,113262650966160),(1718,14832820381),(1720,7600896314770914394139),(1725,124806650757288),(1727,113262583857199),(1729,105565197271208),(1731,1035945575865385031),(1734,1139539913509036205),(1746,1135026966354985116),(1751,13577348635934797389872),(1753,8892141388778314014750),(1756,1139547610761617589),(1758,1139544862318485692),(1761,136903896195275),(1762,13355929156955920621615),(1763,118208103432216),(1768,1040418382992457758),(1770,11437499272096421175318),(1783,1085495067438088337),(1787,11437373169657520111647),(1793,109412398870107956040917039),(1797,1067467472507240593),(1798,136903896195232),(1802,123617129618052973334986786),(1804,136903157612701),(1812,132506923524303),(1813,1121530463808970936),(1836,136905372696736),(1840,13872496542763753201720),(1843,1612416773058781222),(1849,136905372819687),(1853,11437526291494759424041),(1855,11437229051169768464411),(1858,2454416691398852932159992309563398),(1860,927843788423381039),(1861,950361788171845811),(1873,111829881506892948957519927),(1876,108203104088588605979025455),(1880,1139535513248047272),(1884,6862891436128740794384),(1885,1080950781652107311),(1889,113262582947871),(1890,1035941170838364191),(1898,9150666051479267893455),(1901,9298244509318174482601),(1902,1000289707586574404256400736290),(1910,9150548945242827260056),(1919,9150548945243297022104),(1926,981871590654828571),(1935,132505379922118),(1942,132505043869767),(1944,5132066196407619980652129329676442),(1945,120410483466397),(1949,15772377295),(1956,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc07581a91d11 0xac25685af0292 0x11c018810f00fa 0x48a03ec07b069e) (w 0x1f417a80eb8b86 0x11c087802b0292 0x5ac1b3807b069e 0x11c0b08149021e)) (q (w 0x1f62518258808f 0x138a087c09d0369 0x2b2c15c8a6300fa 0x6c053809908a2) (w 0xd3c028817b0a36 0x3464003401b8776 0x5c07e81bc800f 0x114443088b1103e))) (q (q (w 0xd3c023800702ae 0x1e1a880df0036 0x3e41988167101d 0x5240b28107028e) (w 0x3140b0807b008e 0xd3c0158031095a 0x2d1425383851342 0xc4256802b17d2)) (q (w 0xd4406f834f000e 0x37c22881cc8037 0xd3c4d8801b06a2 0x53c00d835101be) (w 0x6e1a880df0036 0x8e420389811901 0x3bb203ec34f0a96 0x34ec322854b0ba6)))) (q (q (q (w 0x41e22580b904d6 0x41c0c08b4f000d 0x11c0a4844b1e66 0x792003c01b0172) (w 0x1f0456587670236 0x1c00d817b0a36 0x5240b5411b808e 0x3ae2091c0070036)) (q (w 0x5242ee8d7100c2 0x184154814080c3 0xd3c00381230302 0x17a45a740078236) (w 0x2e408d800702c2 0x3bfa003c1490036 0xb1a00dc17b089a 0x37c02f88a913f2))) (q (q (w 0x15ec383801b06a2 0x29c0648099001e 0x6e03d834f00a2 0x7141a78289102d) (w 0x18600d80071a32 0x25cc5a281631011 0x10a41e5840909e2 0xae428484a7070a)) (q (w 0x1c0e28149089a 0x169c3a984ad0056 0xd9a08dc34f0062 0x1ccc0b2895301f2) (w 0xac062811b169e 0x6c0308031095a 0x11c03d834f0292 0x6c07583668037))))) (q (q (q (q (w 0x1461a7805100f6 0x6c028835102d1 0x1440e2828880a3 0x75c0ef4061800e) (w 0x22e429c85f90a12 0xd3c2d380430ea6 0x22ac453881f041e 0xd3c0a480611162)) (q (w 0x1440e2801b008e 0x1845224043800e 0x10e00d834f0086 0x3a22030c2a90bb9) (w 0x5241a880df0462 0x11e023834f0056 0x11c2fc82b306cd 0x35a402180510036))) (q (q (w 0x17a200dc1490036 0x81c6b4404382f6 0x10e00d81490086 0x6c0a4888302d5) (w 0x37c0308b1a8037 0x10c0e2834f06a2 0x6c0c08161000e 0x356200dca5d000f)) (q (w 0x10e42887cf0a9e 0x6ac023c27d14fd 0x2ba442887cf0a9e 0x213c2c78aaf0afe) (w 0x312a028c1f71076 0x1861328ea30222 0x269419380730441 0x1ee2ec81e680e7)))) (q (q (q (w 0x9ec10d84eb0611 0x1ea075c57b0d72 0x2e040cb407b808a 0x385456340d781ae) (w 0x188419385510ec2 0xa042b386390636 0x188207cc57f149e 0x1ec2a68eb104d2)) (q (w 0x11c6e2407b99aa 0xadc0218050808f 0x2abc2bf8a4f0502 0x40406e40438b1e) (w 0xadc3fa8321064a 0xec0ec40dd8502 0x1a4060818b018e 0x16bc0d5838d14d2))) (q (q (w 0x15fc574857b0e0e 0xf2c4388a988203 0x15646e2857d0b92 0x7dc04e82730a9a) (w 0xefa088c58f155e 0x3d208dcce109f2 0x2a4427040f586a2 0xd4406f81f7056e)) (q (w 0xd4c2f141238502 0x199474587208283 0xd941f38b468293 0x55e03189b8829f) (w 0x19d442180511371 0x10c4dc4051800e 0x350c20783988087 0x1fda0b1c2810c72)))))) (q (q (q (q (q (w 0x59600389530846 0x17e40b3c1570fa1 0x10fc3fb4169800e 0x59442481690317) (w 0x216442a88510b12 0xeac3eb4165800e 0x5a640c884d0102 0x19c20cbc35302c9)) (q (w 0x13540a341a78b12 0x15403e82ce828f 0x1f628c82bb1aba 0x6a61f483bb0251) (w 0x6a40d9c2f51371 0xaec28c807d02f6 0x1f600385a716f6 0x6d615d8d5d0365))) (q (q (w 0xbc40dec1c30e2d 0x70e78684cb059e 0x1f442681b502f6 0xd4c00388430b1e) (w 0x28dc14080cc80fb 0xd3c28c813b0292 0x70a09dc0071086 0x2134421858f014e)) (q (w 0x15fc52788510276 0x6d6003807d0ab2 0x212421c874704a5 0x1f4409d884d036a) (w 0x215442888530576 0x15fc5278559000e 0x1f60cb835300fa 0x1e9442c879112d5)))) (q (q (q (w 0x1c42a88510ac2 0xb3c65589b88277 0x214442c8589036b 0x1b1c003884910aa) (w 0x2e0c4be813b1e76 0x4ee003885510b6 0x34e416f8dc7059d 0x216442187910746)) (q (w 0x15fc52785610f4a 0xc5c40c41c3800e 0x5fc6d241c58132 0xd040648d57020a) (w 0x716426885b038a 0xc5c06f84bb1031 0x21240da81cd86a2 0x4ec42681c3038a))) (q (q (w 0x21645c1858912fa 0x210c42a885110b6 0x1f41a9813b800e 0x28dc3c88d20836b) (w 0xd4c0e1c84310a2 0x75e2bf8a4f000e 0x77c12a82df004d 0xae46ab87d10fee)) (q (w 0x1b9c59485090a26 0x36bc2198f331032 0x214c4df85890a7e 0x2154428885b10b2) (w 0x1c427883b1086 0x1ed43c385a70d7e 0xd3c0eb809d0ac2 0x62a0ebc3530ab2))))) (q (q (q (q (w 0x213418388190192 0x214442d885910a6 0x1d4c003884310aa 0x1ed42bd86b90b4e) (w 0x62e1a981d70ac2 0x41423e84dd0ef1 0x33b421c854b0fa2 0x21242c48c610866)) (q (w 0x2154428885910a6 0x1c0c58353069e 0x75e3de83668317 0x6d603e81b50315) (w 0x2064268081062d 0x29c40c83291e76 0x7ce0c681b283cf 0x17f440c85c30365))) (q (q (w 0x7d60f9884d10b6 0xd44167810101bd 0x7cc42681f5039a 0x1d4c42181e71092) (w 0x15ec35c885b147a 0x215442885610f6a 0xca404041cd800e 0xd4c0e640819032)) (q (w 0x142456582aa839b 0x206418386e7109a 0x14240a141f3814e 0x6cc2e189f7031a) (w 0x216c4df885303e6 0x3dc1e5850483e7 0xa043578b3b0c4a 0x2abc2bf8a4f146e)))) (q (q (q (w 0x4a20fac8530b1e 0x32040fec3bb1b86 0x27405b82cf08c2 0x1b9c426850903ea) (w 0x5ec40c83070652 0x216c42989bf03e6 0xd3c421885510a2 0x1d4c5bd8559000e)) (q (w 0x1ed42bd86b90b4e 0xd4c05bc1cd0ac2 0x333203ec07d036a 0x6d62ec8c570f7e) (w 0x6e416f8d17058d 0x254c22587f717c2 0x15ec383885910a2 0xbd20dcc34f000e))) (q (q (w 0x18ec3bc89b903f6 0x1c4248851069e 0x1c0288852839b 0x13cc1fe8aba80a3) (w 0x21345438f0d06a2 0x1de416f8051013a 0x7340bf817b0fee 0x1d4c38381b91092)) (q (w 0x214442c85a70af6 0x15641a780071086 0x1461a9807d036a 0x152c5b082070a69) (w 0x7120dcc44b165a 0x6e40bd8819158a 0x210c03e8e29109a 0x1c028885910b6))))))) (q (q (q (q (q (q (w 0x1b1c18b884c838b 0x1de440c82df02c6 0x5ac0bf817b0fee 0x15fc38387a5149e) (w 0x714424857b0ac2 0x210c428885b10b2 0x14403e8007069e 0xdec5f6416b86a6)) (q (w 0xb7c183884d17ce 0x5fc0bd87f71032 0x2164421844b1106 0x214c42d85a70ea6) (w 0x15843da857b0d72 0x2743bc41c5800e 0x736003834f0172 0x13bc3bc865b043d))) (q (q (w 0x73442683071032 0x293c0e181c51092 0x15fc3a986b90f6a 0x214c2d3857b0ac2) (w 0x1c421885110b6 0x7161a98559069e 0x7120e6cd6d0f81 0x146028807d02d6)) (q (w 0x396469d8da50209 0x38a4040416b86ea 0x5ac0bd885b1086 0x26e20e2c0070a3e) (w 0x77c66f81d90076 0x2ba4265803b859e 0x21242bd857f0e0e 0x21440b5817f038a)))) (q (q (q (w 0xd4c28f8007069e 0x210c0218852838b 0x27401d4043800e 0x213435d88490086) (w 0x1ed45748819060e 0x5ec3a987070d72 0x15ec2b0857f02fe 0x216c429816b0b4e)) (q (w 0x1c1a7884310a2 0xd4c0e285590a3e 0x10e03e80510077 0x33c16784890fed) (w 0x210c140885900aa 0xb7c0204051800e 0x2ac3fb82cf03be 0x178c421834f12a6))) (q (q (w 0x8343094041800e 0x178c0d8847d0782 0x1f403f834080fb 0x2164028884d0082) (w 0x2062020c0070bc6 0x8e4284851b087a 0xb3c24487f704c6 0xf942308af91602)) (q (w 0x210c2f182810766 0x3e44264051800e 0x10442d879100a2 0x2164421883b109e) (w 0x10600385e30b5e 0xa042448055059d 0x5fc3fb88430bc6 0x8940d44051800e))))) (q (q (q (q (w 0xba41cc405587d2 0x293c054851100ea 0x10f40f887a50f6a 0x1e442b0857f0b1e) (w 0x215441d805110b6 0x206442185e30502 0x5fc3fb82df02f6 0x14600388590082)) (q (w 0xb3c0ef80ed038d 0x1fdc16f8843069e 0x6ca03ac00710b2 0x213478680750156) (w 0x5ec0c0881900a2 0x10c2f1804102fe 0x14a028c0071086 0xb3c0ef80539906))) (q (q (w 0x1fdc16f8ac7027e 0x1c0a3885b048a 0x1d61a785a716f6 0x2ec25981270efd) (w 0xb3c0ef87f70912 0x55c3e8847d04c6 0x2dec42c80751092 0x1d6003834f0b4e)) (q (w 0xd0426180d50361 0x2641a0407d92a6 0x216c18388190192 0x2ad43ca407d80fa) (w 0x50c78680df0a12 0x163c5578a6506a2 0x1d4426807d1092 0x15ec35c85610f6a)))) (q (q (q (w 0x216442985a70ea6 0x216a04cc0071086 0x1f4424809903ae 0x21544218075109a) (w 0x169c3a9885310b2 0x15843da857b0d72 0x1d6003858f155e 0xeec28c80d90251)) (q (w 0x33cc02682208133 0x26e4289802703ee 0x190c09f86e703be 0x216c3c889bf0652) (w 0x213c3bf86370132 0x16e442988431076 0x15843da85a70d7e 0x206466b8181069e))) (q (q (w 0x5fc3fb82df02f6 0x35a4003885900ea 0x2eda013c0750302 0x132458089cf0816) (w 0x1dfc1a086370a92 0x216c6b487f710b2 0x2064013884d060e 0x1d40bf817b0302)) (q (w 0x15843a986b90f6a 0x14442985a70af6 0x13600380431086 0xd82028c25b01bd) (w 0x8dc6054099846e 0x33e11b85228153 0x34c206ac2371921 0x8dc69b40d9846e)))))) (q (q (q (q (q (w 0x49e11b870881db 0x2ca017c237005d 0x8dc29e40b3846e 0x55e31580de8287) (w 0x34120b5cd8d01bd 0x8dc25f4181846e 0x37e10580de8353 0x12b20d6c2370359)) (q (w 0x1e4469c41b38062 0x71e5428a7e838b 0x123c0f783270605 0x1c1c35c8a4f05b6) (w 0xa042bd857f158e 0xc9c09783ee83af 0x5020f9c9a5025f 0x53a0a0c0070766))) (q (q (w 0x2ec20041238246 0x2c044e1801d09ee 0x13442c80450896 0x214c09483dd0246) (w 0x5cc0bd88430fee 0x14646ab8141028e 0xeec0218007069e 0x267c56c81fc8177)) (q (w 0x9e2368027014e 0xa8c3c8877f10b1 0x740ef81dc8247 0x48c1b3813f149a) (w 0x2b645bd86b91032 0x169c2bd817b0fee 0x9c08380b918da 0xd3c421885b10a6)))) (q (q (q (w 0xd4c013c46d000e 0x32a205dc0430176 0x169c3a981690a5e 0x7140538080820f) (w 0x11ac31b810710b6 0x2134055801d1a72 0x293c003834f1086 0x2ec02180210afe)) (q (w 0x77c073408186a6 0xd02073c4cb003a 0x39c42c82df06da 0x2162073c7f7068a) (w 0x152c0a783650836 0x1fdc07387770eaa 0x1b9a073c34f12a6 0x20642b0850f0f6a))) (q (q (w 0x216c02689bf014e 0x210c05d884d01ce 0x41e00380430102 0x1ed43a986b9060d) (w 0x15842d3857b1032 0x39c42d8107040e 0x1c4218853109a 0xd4c02180810176)) (q (w 0x2ee1c282028103 0x357402c8041032d 0x4ea073c08102c2 0x5840f38f3b0372) (w 0x39c42d88430102 0x29c40c4107800e 0x374442685fd038a 0x1ae4527810708da))))) (q (q (q (q (w 0x15ec2bf87b50ea6 0x39c42d85610b4e 0x2040d980071086 0x1d2073c3530b5e) (w 0x62a02ccd5d00b2 0x41e02c8883016e 0x1f440c80a710b1 0x41c013884d060e)) (q (w 0x210c429805910b6 0x15843da8161000e 0x15ec35c85a70ea6 0x9e1a9808101ce) (w 0x10202cc1b502c9 0x1ec020c04d02c2 0x178c140857f149e 0x166003884300b2))) (q (q (w 0x213405c81530fed 0x10c2f1804101f2 0x16bc42c805910b6 0x1c427883b1086) (w 0x212415d81668083 0x1660038041004e 0x59a03dc03b016d 0x206003807d831a)) (q (w 0x20442684cb0059 0x9c424834f09be 0x1c2f185a716f6 0xb6020805900f6) (w 0x10607b8aed168d 0x1d2016c3530059 0xb41a9804d02c2 0x1342f480f4809b)))) (q (q (q (w 0x16601380071092 0x1d66ea811903bd 0xd941b5854703b5 0x9c28c80750196) (w 0xd3c016857b0e0e 0xb7c4218043009a 0x216402c817f0fee 0x1fd41b34075800e)) (q (w 0xd9426181c080f7 0x1d4786834100f6 0x216402c817b02fe 0xb4003884310a6) (w 0x1661a9804d0086 0x1c02583530209 0xb402c804d18da 0x2b1c065404b8086))) (q (q (w 0x25c1b340758ece 0x138a03dc7071a86 0x79452680f70786 0x5ec40c807b06ce) (w 0x216c3fb82df00ea 0x20ec427885310b2 0x31b456c857b0d72 0x134003802706a6)) (q (w 0x6c021802d00b2 0x87c40c40758096 0xc3c42683070682 0x1ed4429885910b6) (w 0x1ae42d387530ac2 0x12c03a83530af6 0x1c0268c6d0036 0x6e02c8043005a)))))))) (q (q (q (q (q (q (q (w 0xd4c1b3802705e9 0x59a021c01b0576 0x2a1c2ff88190b86 0x216c4df807d109a) (w 0x9c00388431092 0xd4c00d8043005a 0x8bc1768d00804f 0x147c76d829b0b32)) (q (w 0x6c01680270076 0x1e1a780071946 0x1bcc0f7824f0481 0x6ac2c4857b0f5e) (w 0x9e00188448037 0x1c45d402d800e 0x10e01f802c8077 0x39846a182430585))) (q (q (w 0x15ec38385610f4a 0x16240d585710a9a 0x1ac2025c57f15d2 0x1954026c5a30bf2) (w 0xaf446d88df0096 0x319a03ac00700b3 0x236c24c81ab1a7e 0x1764059854d08f6)) (q (w 0x15fc574803b00ea 0x1d6021802d000e 0xad428783d1015d 0x1d4c2b087b511ae) (w 0x6a03dc8230b4e 0x236446d88e503a2 0x16bc00388bb10ce 0x7200dc04300ea)))) (q (q (q (w 0x5b40e684ef0672 0xce436388d480fb 0x1f4074807b079a 0x1e9415e8163058e) (w 0x293c2bd87070ac2 0x239446d88bb0afe 0x3a403d4081800e 0x20432a84ef079a)) (q (w 0x22ec46d88e50356 0x237c01682bd000e 0x1d400380430036 0x1c02c88ba8037) (w 0x6c00388e280b3 0x1c03b85548037 0x26203ac007108a 0x20615e8077800e))) (q (q (w 0x31c169879d0c8d 0x44c2768495054e 0x34e416182c90182 0xa040d581bd08d6) (w 0x22ec43388db11ae 0x1c1c2c78675000e 0x293c2d387530af6 0x358406a83cb0afe)) (q (w 0xbc5ac84c5003a 0x6c33182bd08f6 0x15942af8620814f 0x236c08088d2815f) (w 0x42a05bc0071176 0x61c10b8201011e 0xb0c16380370022 0x460d589951a86))))) (q (q (q (q (w 0x6c01bcb59168d 0x11840c140b988f6 0x3142aa81d90826 0x1c45d857b1322) (w 0x39e01f88448197 0x132c00e8d870196 0x2e400d82bd000e 0x4c0c280ee8173)) (q (w 0x1eb2065c0330aaa 0x3be5a381bb1802 0x40601f80f589be 0x2e600d80070172) (w 0x4161a58f49168d 0xce205cc01b0172 0x132c00e80630942 0x236c46981ab0592))) (q (q (w 0xa042bd8707057a 0x2e400380a70076 0x29e00d81050036 0x2d405cc4d31001) (w 0x177414388d6820f 0x74083810b80ae 0x15ec4c882bd00ea 0x1d600388450036)) (q (w 0x22ea083c0071afd 0x243a03ac00700ea 0x170c4884113994e 0x2f94411807511a6) (w 0x239445d8281108a 0x1c2bd86b9014e 0x32446940758036 0x72c2e181bb1222)))) (q (q (q (w 0x6c003803f00ea 0x2c665980b080eb 0x48e003811999f2 0xc409dc60b168d) (w 0x7426f8338827f 0x6ac0a0c2c90996 0x1c01d828111b6 0x1d42bd8707057a)) (q (w 0x1c03c40758036 0x234a0a3c07500f3 0x177400388db0136 0x1d415e81470272) (w 0x15a04dc007108a 0x4e600388d708a2 0x1c422809b0076 0x236a0a3c03f0137))) (q (q (w 0x1c017854d038e 0x51e0a3857f15d2 0xaf40a7c0b719f9 0x26c01f81470036) (w 0x1ec472414780ea 0x53c003876301d2 0x26c01f803b028e 0x6c0538075057a)) (q (w 0x26e05880fe80f7 0x1d8c7068da518b9 0x1d405380070136 0x26e00d807b02c2) (w 0xfc48885c301fd 0x1d400380b711a6 0x26c00d807b0366 0x1d627787f68037)))))) (q (q (q (q (q (w 0x1ee46b82b504c9 0x6c00380231089 0x8941df409b807e 0x2c60038844814f) (w 0x35a05bc5431619 0x188446b854d0a76 0x2dc472863901f2 0x219c14085af1ada)) (q (w 0x15fc52788e311b2 0x6c01180b10076 0x11840f540b7800e 0x239407c8a7111ae) (w 0x74244880100fe 0x2c42d782bd016e 0x238c46c88670502 0x8c01d857f149e))) (q (q (w 0x184a058c0070036 0xdf458040b78986 0x2f6c46b40b7816e 0x35e53881f10a12) (w 0x2dc472808508aa 0x15fc52788e30502 0x2c4411803b11be 0x35c21e4085800e)) (q (w 0x200403f88e508aa 0x208c042801d0912 0x237c2bf8a4f0162 0xa0400382bd11c6) (w 0x18e40eb407f8076 0xad41dc408591ca 0x36f429989fb063e 0x188431b8c57152a)))) (q (q (q (w 0x293c45d80b30a9a 0xaf404280070afe 0x219c00d85670b5e 0x1c45d828111b2) (w 0x1c471807f0136 0x216063811480ff 0x7c0c780e50351 0xb44010401f8666)) (q (w 0x74a04dc07f0036 0xf84067819b052e 0x52c13785410b36 0x8c2f1803f0666) (w 0xf8c32740b1800e 0x36c29d80d50167 0x52c058854107c2 0xfc00f8021035a))) (q (q (w 0x1c01185e30136 0x1fc15e801b0666 0x4d2011c4c5003f 0x290c0c98d7b074e) (w 0x37c5538129086e 0x8c2ef852107c6 0x1c00f801b0132 0xfa408d4023857a)) (q (w 0x2662d08bc480ff 0x293c31082eb0ca1 0x55c4f0409b8afe 0x14ac2e28127154e) (w 0x33a058cb470bbe 0x6640b5824b0b3e 0x21bc55340b18162 0x8c08b8348816f))))) (q (q (q (q (w 0x2d1c3058aed0f6e 0x2dc15e80b1000e 0x8e00f801b0a32 0x8c52183e3168d) (w 0x7a011c01f0a32 0x132c00f40b7968e 0x153404d801c818f 0x177c34686370046)) (q (w 0x7c05880b70a56 0x8e06382bd0036 0x1c42284af0215 0x18446b409b8036) (w 0x293c042886711ca 0x6cc2bd857f0e0e 0x26c01d40618502 0x1d8c03d88e4810b))) (q (q (w 0x8c003803b010a 0x7c23684cb003a 0xfa03dc2bd0036 0x1ec01d812300c2) (w 0x8c2b385af000e 0x1ee00d801f08da 0x35fc06282910aa9 0x2f944118113003a)) (q (w 0x264438386b900da 0x234c42282810af6 0xaf400388bb11ca 0x1ec011801b0ace) (w 0x8344a8863080db 0x2160b685c31c32 0x21407480410771 0x1c03d8023057a)))) (q (q (q (w 0x170c3584041803e 0x10446b883d1046 0xa042bd86b9007e 0x8c00388bb11ca) (w 0x39cc036807b003e 0x992020c01f0036 0x239442288d70826 0x7c01d813f000e)) (q (w 0xfc01180410366 0x1b409d806080db 0x159c2d780070076 0xc400f80230036) (w 0x2cc3c440238082 0x8426582270132 0x6c00f83330622 0x1e82020c023057a))) (q (q (w 0xccc020825f03c6 0x6e00d801f0046 0x24ca00fc37f0289 0xfdc06640238142) (w 0x15fc52780070a32 0x10601d82810036 0x146c27f800f0111 0xf2c41184610192)) (q (w 0xfdc59d8be50c4a 0x239446f80e711ba 0x293c2bd86b9000e 0x6c2c78aaf0afe) (w 0x186020803b0502 0xb341b8858b1681 0xf4c31f83cf08ee 0x23741fb87e11676))))))) (q (q (q (q (q (q (w 0x239446f88d3108a 0x2abc15e886711b6 0x293c14080af0b1e 0xec00d80070afe) (w 0x10601f80610082 0x237400182ef19f9 0x1c46d884511ae 0x6c2bf8a4f057a)) (q (w 0xec1408041007e 0x5c422981b08083 0x1c0c07a800280c3 0x1c01d8281007e) (w 0x293c0b084d50366 0x1b6020801b0afe 0x1c08c80030385 0xf7a03dc03f0036))) (q (q (w 0x15bc23781cf035e 0xf4c31286410052 0xfdc3f08d8701e2 0x236c47288d311ba) (w 0x2abc57482bd10ce 0x293c14080af0b1e 0x293c03d80858afe 0x6cc036803b0afe)) (q (w 0x1c00d80410062 0x28fc2fb8dc48083 0x237c46e83f70fc6 0x1c45d82bd11b6) (w 0x15fc574857b0de6 0x10400d858f155e 0x7419c88868083 0x39a036ced50b46)))) (q (q (q (w 0x1c0208025804a 0x43400982108113 0x39c01980c50aaa 0xaf404484cb003a) (w 0x264445d80410ace 0x4e003857b0e0e 0x4c08080070049 0x306a009c041000e)) (q (w 0x1a42012c74b13f6 0x208c2928033809e 0x3f427388e5063e 0x5540fb87f5056e) (w 0x237c46e88450502 0x1c45d886711b2 0x6c009857b0d72 0x2264fd8f30809f))) (q (q (w 0x37441189f51619 0x238c0368e7b11a6 0x15ec3838345057a 0x219c2bf8a4f015e) (w 0xa0446e82b7063e 0x1d8c04482b480db 0xca044c0f7174a 0x5dc3ee40338a32)) (q (w 0x234c01982b500c6 0xadc18f806d0112 0x1c46e81f70fea 0x6c0098041068a) (w 0xce01d8281009e 0x13a423084ff11ad 0x3dc5f78a710a12 0x197446940418796))))) (q (q (q (q (w 0x10447187630b86 0x7dc3fa85cb0b6e 0x237c46e88e5011a 0x15843da8787000e) (w 0x15fc527857b0d72 0x6c009858f155e 0xcc01d8281009e 0x524157845a8027)) (q (w 0x4c00d82bd0cca 0x1062058b908067 0x1a846e285f706dd 0xbdc15f854d0c6e) (w 0x15843d287f90256 0x9d40fb858f155e 0x2edc14288d6809f 0x2d1c2288057003a))) (q (q (w 0xfc42284cb09b6 0xec15e80430696 0x24b202bc013000e 0xc1c46b406d8176) (w 0xec009882302fa 0x1ed447288dd11be 0x15ec35c89910ac2 0x1c00d85a70ea6)) (q (w 0x26626f80428113 0x2742808c830039 0x177446b80f70a36 0x2114044800f058a) (w 0x2dec01d8013057a 0x200400d85590b4e 0x15c04c84bd000e 0x370c469409b800e)))) (q (q (q (w 0x3dc28d819f0a06 0x3c16285dd11ae 0x237c433803b0112 0x2abc00988e511ba) (w 0x1c400801b0b1e 0x26c2b3809901ce 0x3e021800700ae 0x1045f940578102)) (q (w 0x1dfc3aa86370d1a 0x6c00985270eee 0x9c409e89ae8083 0x234c03187dd007a) (w 0x16402688010082 0xec00388dd11c6 0x149c33a8057001e 0x1ca01ec01b0026))) (q (q (w 0xf243ee83691b5e 0x7ca020c5cb03ee 0x235c13186550096 0x1046b188d30f7a) (w 0x172c2db83cb0083 0x16e400988e311ca 0x163c55787b50f0e 0x23740fb88df01c2)) (q (w 0x6c01e80070ac2 0xf6007803b057a 0x2edc2e48dc511b9 0xcc1a5854d09b6) (w 0x2abc009803b000e 0x6c007803d0b1e 0x17408183c48067 0x144421283b70876)))))) (q (q (q (q (q (w 0x1f743ca841904fe 0x23441183c906d2 0x15c3b18d6301d2 0x1ae42b087b50f0e) (w 0xf2c46c88670af6 0x172c01d81f70b6e 0x237c46e803311ca 0xf42c78aaf000e)) (q (w 0x1672025c01b001e 0x170c074808d0486 0x153402588d30cba 0x237c46e88e51c06) (w 0x1e1c009803b000e 0x2abc2bd86b90ac2 0x6c007803d0b1e 0x1c080400f8066))) (q (q (w 0xfc0038027001e 0x121c641804e804f 0x211402686550672 0xec15e800311c6) (w 0x14dc5bd88dd11be 0x9c00781b3000e 0x2baa019c0130036 0x149c0198b7314a2)) (q (w 0x3c00381610026 0x238a019c01b004e 0x16e443382bd0082 0xf2c2b087b50f0e) (w 0x7dc46f85cb0b6e 0xb8201ec58f155e 0x3a441187950262 0xda2020c00711ca)))) (q (q (q (w 0x10470c85c30866 0x1e1c01988e5007a 0x1c46f88dd0ac2 0x3c0b0803b0026) (w 0x2872007c01b004e 0x17cc0b7849d09ae 0x6fc46940138cea 0x9e46b88dd001a)) (q (w 0x4844e483e10a01 0x208a019ca4b0776 0x37546a1807d012e 0x1c1c46c8867057a) (w 0x444013403d8af6 0x238c46d8125003a 0xf4400857b0e0e 0x10c15e80130caa))) (q (q (w 0x6c46e8003108a 0x9e003800f1176 0x1e3c58085490151 0x1c08880610c76) (w 0x106007801b057a 0x10400e833900a5 0x4c32a803d004e 0x2114021853716f6)) (q (w 0xaf445d88dd11c6 0x3c00380030036 0x7dc0d580468027 0x219c46e88db07ee) (w 0x2bc2c78aaf15d2 0x9e2bf8a4f0502 0x4e0098609001d 0x10647187cb02b1))))) (q (q (q (q (w 0x2d4023c0b90039 0xa0415e8dd5171a 0x177408484728097 0x65405a82c50e3e) (w 0x12c20186cb0196 0x18fc32080f10c4a 0x236c1fb88e5108a 0x264443388dd02b2)) (q (w 0x2abc574857b0e0e 0xa0405786630b1e 0x3712025c57f149e 0xfdc01382b70cee) (w 0x163c55788dd02b2 0x21400e40278502 0x12a026c2bd0996 0x104026807b097a))) (q (q (w 0x293c00388bb0502 0x10600d80130afe 0x6c00380270075 0x318c65d40278082) (w 0x29ec78f842d070a 0xec35d81388083 0x12e0038003001e 0x234c0338451021d)) (q (w 0x1c46d88450096 0x9c00d8559057a 0x6da026c03f0097 0x1a46558a6900de) (w 0x3040ff804111a6 0xaf404e812f003a 0x1c1c2b087b50ab2 0x163c557857f15d2)))) (q (q (q (w 0x353c0d586f3147e 0x7dc472857b0d72 0x1c46d803b11ba 0x3c026801b0026) (w 0xf1c043404f804e 0x2cbc0b888d715b2 0x234c358800d08ba 0x3a415a8794801b)) (q (w 0x8643b1804f00a7 0x236c51f824d001a 0x1bcc007800711ba 0xec00d80130af6) (w 0xa025c04b009a 0xfc07f884506ea 0x584013800f000e 0x49403a403f8096))) (q (q (w 0x3c001885910a2 0xfc0d9857b0e0e 0x9c003804b01fe 0x3c00380ff06ea) (w 0x9e0258161004e 0x28fc12682190019 0x1c45d88dd11b6 0x4c2bd86f3001e)) (q (w 0x36013803f0036 0x23741ba8d3b00a5 0x4c00780071176 0x58401f800d0036) (w 0x13bc046400d8096 0xaf401e82810caa 0x22ec007801b0026 0x9e0038003108a))))))))) (q (q (q (q (q (q (q (w 0x1e5415a8ad90065 0x22ec22580d301d2 0x4c0068c6d000e 0x1ee2019c00f0036) (w 0x152c58584e302b6 0x79456c88690706 0x1174358403d879a 0xf446b813d01a6)) (q (w 0x31b4013803311a6 0xc00688bb108a 0x3c46e857b0d72 0x10c00d8013000e) (w 0xb7c036833a8007 0x169c5bd857b0e0e 0x35340d08140804f 0xce15e83450502))) (q (q (w 0xce47158cc10969 0x360c26f801d0532 0x8bc2f780510996 0xc2cc82bd0066) (w 0x2dec2bd8707001a 0x3c00388bb0b4e 0x217a019c01b0026 0x15346e285c90716)) (q (w 0x163c55780330286 0xaf400388bb11ba 0x3400d8013001e 0xe0400f40038006) (w 0xc00388a2801b 0xb2007cb690007 0xf52009c00306ba 0xd74001401b800e)))) (q (q (q (w 0xb603b800e803f 0xce23d80370025 0xde3ee871b1045 0x1ae402f8a0d0bfa) (w 0x158462889570f6a 0x1c42288e511ae 0xec0078013005a 0x3c23d802f0066)) (q (w 0xbc0828012805f 0xee01780788067 0x3c18b805f006d 0x235c00388bb0026) (w 0xbc003884511ca 0x235a017c03b0066 0xb400388450742 0xcc0ce80548067))) (q (q (w 0xbc009802d1992 0x33241f480a6806f 0x8201dc013005a 0x86017803b006e) (w 0x17c006811f0fb9 0xc2c2be88e50796 0x211446e801b07ee 0x3c010800711b6)) (q (w 0xb40098cc90146 0x9440ca400d8776 0xbe0d28241065a 0xde14983e10015) (w 0xdc0c981910561 0xde1a58cc90776 0x1d742bb8aff085d 0x122c165887f0ce6))))) (q (q (q (q (w 0xd2c67887210016 0x173c05f802e8017 0xb3c2ee80eb0de6 0x235c1eb8c510f8a) (w 0x12446d84cb0826 0x22ec009802d001a 0x1c46e88d910ce 0x3600780210036)) (q (w 0x132c4cf80250065 0x360108013001a 0x208a012c00711bd 0x1f7438d80e90736) (w 0x1c45d801b00be 0x3400dc013001e 0x181a006c021004a 0xd2c29385590996))) (q (q (w 0x2943ae8248804b 0x1d5438e809f1772 0x1ddc01284cb0016 0x3400d8527006e) (w 0x2114009802d0042 0x4c0038119000e 0x2d1c1d78942800f 0x4c0168cc90996)) (q (w 0x1c009844b1986 0xd740078107003e 0x1e17c80038006 0x2e46f8daf11c5) (w 0xa006c3350005 0x1c100400f863a 0x6e1aa80028027 0xa00fc3a90005)))) (q (q (q (w 0xd34001402186b2 0xb61868002804b 0xa017c3370005 0x36e4001403398b2) (w 0xee34f8002806f 0xa01ec2050005 0x344001403f823a 0x1e00380348007)) (q (w 0x23c0488a3b0c49 0x28e44854035817a 0x742d385dd0ea6 0x88c3b687648087) (w 0x326c1164049865e 0x1a0c46b404b8a9e 0x16f409b404d9146 0x6ac51783850862))) (q (q (w 0x236c47188a31afe 0x9401685b912fa 0x13e01288df003e 0xb409b82290cbd) (w 0x89c6bf404f809e 0x2392028c01f08f6 0x237c46d88e303a2 0x2114062875a80a7)) (q (w 0xac0d9853716f6 0x13c012805280ab 0x15cc4cb8416809f 0x238c45185890356) (w 0x25f42b0878711b6 0x15e2e488df0b72 0x2a02ccd7f0b82 0x236c11d85c10b92)))))) (q (q (q (q (q (w 0x162005c5610f0e 0x35fc00f405988f6 0x9402c801e80bb 0x32bc46e404f809e) (w 0x25f446d88e31146 0x7c02788df0b72 0x494258404f804a 0x211446d88e300be)) (q (w 0x16600f857f0d66 0x208a030c02b0366 0x7434180638b86 0x32844b184c511ae) (w 0x14dc35b804f1afe 0x7c01288a3108a 0x2d4062804680cf 0x1bb42c683f104ee))) (q (q (w 0x1f7403388dd0fc6 0x219c46c805f0356 0x9442288db1146 0x16e44be8675009e) (w 0x11e01288df003e 0x39fc16c80b90085 0x93c0ca82790586 0x15fc35986a104a2)) (q (w 0x10e0d588d910ce 0x10c0f682130025 0xf2c3d5832d0dca 0x89c4b188d7180e) (w 0x17c3ee8d7f00ca 0x16bc23d88db10ce 0x10e42288a30027 0x3ec13c873d0299)))) (q (q (q (w 0x314111828b052a 0x7e413b80350186 0xc2c014858b0b1a 0x23743f183f70356) (w 0x236c43388d911ca 0x228c033c5b912fa 0x21144ab8a6d155e 0x7c02388df0086)) (q (w 0x982021c04f004a 0xa42c682c90722 0x23743f181ab0616 0x31446d88d911ca) (w 0x9407a8042808f 0xb409b4043809e 0x10c23d8a8b0bb2 0x9e431e8158805b))) (q (q (w 0x9dc01a80c30516 0x6ac2c8802907e2 0x219c46c88dd0fc6 0x211446d88e31146) (w 0x15fc52785b912fa 0x9433a802d006b 0x2f8c762402d803e 0x1c94027c05f0fd2)) (q (w 0x10c304802c80d3 0x15cc2c38174805b 0x25f4056815d070a 0x1952036c1ab0b72) (w 0x9b43ee406f89a2 0x29d403782c700da 0x15fc35981ab00be 0x28ac3ee406d803e))))) (q (q (q (q (w 0x1b400e8df70caa 0x10c01e8d831afe 0x6ac2bf86b308f6 0x236c00f805f004a) (w 0x228c0128845004a 0xb6c161406d804a 0x3cb4376406f84f2 0x17c6bf80738fba)) (q (w 0x9446d80758356 0xe41ef4077803e 0x1f142be81330ba2 0xe400a828a8073) (w 0x29fc310806f0506 0x216c51b81ab194a 0x21443c8885910a6 0x25f403b883b109e))) (q (q (w 0x15fc52786b30b72 0x8645ff4015803e 0x10c00f806d002a 0x131400e4015805a) (w 0xb24037c0c500db 0x7c2bf86b30356 0xe4c0ea8df680ef 0x29fc2b88597076a)) (q (w 0x76403640798356 0x7c2d4842e80db 0x1b41c28d7f00f7 0x1dbc39680790c3a) (w 0x17cc012832d052a 0x1c4032806b0cc6 0x25f403780770506 0x7c2bf86b30b72)))) (q (q (q (w 0x7c03480770312 0x10c00a81e3007a 0x94422406988f6 0x1b2034c06900fb) (w 0x153c30e87eb1e5a 0xa543b7872d00f2 0x1dc0c48283065a 0x17cc020838100de)) (q (w 0x1acc2dc897d0cc6 0x1c403581ab0afe 0x10600f805f00ca 0xa7c201828b0071) (w 0x177416382c90126 0x3aa401483b50092 0x242447e886b0a9e 0x1c403280411202))) (q (q (w 0x198c2f981ab00d6 0x15fc35985b912fa 0x3cc0f44039803e 0x382c0018083000a) (w 0x1844119878b046a 0x1c942278267045a 0x17c02788ff0fd2 0xe00f803900e2)) (q (w 0x16e44be85a90095 0x164288853003e 0x16cc2e485a90c29 0xbd44248db30842) (w 0x3aa453f8587000a 0xc4288853146e 0x1a42dc897d1546 0x10c00a802d003e))))))) (q (q (q (q (q (q (w 0x1f645f18bfe8007 0x210401e8b8900be 0xe6227804a800b 0x144588bff1636) (w 0x22bc42085b912fa 0x7c01680150006 0x234a001c04308f6 0x9432a80710032)) (q (w 0x3142bf86b3058e 0xac00f81ab0366 0xe1c66c88d2800b 0x18740368385004a) (w 0xa543b7872d00f2 0x1ac0388065065a 0xa0c002866303c6 0x25f435982c90312))) (q (q (w 0x7c0d585b90afe 0x6cc01580c50be6 0x16021847b0006 0x1400ac02511b5) (w 0x9403988d2800b 0xac0d5807100be 0x10c0028015003e 0x1a3a001c07d0006)) (q (w 0x2d64215865900ae 0x3400f83c91afe 0x1a840f6800a800b 0xc012847b000a) (w 0x72002c01f0356 0x236c012800500b2 0x127c6854005804a 0x131400e8df705ae)))) (q (q (q (w 0x7c2bf86b30356 0x177c46d86570066 0x940018005006e 0x1a8412888de800b) (w 0x4c46f400b8346 0x9400f800500a6 0x1600b8025108a 0xd2009c3b50445)) (q (w 0x6633a800d08b6 0x293c2dc8aa300cd 0x9400c88df0afe 0x94451401980fa) (w 0x7c0028019005b 0x6ac35040058006 0x1e430c88e48033 0xa5418f872d0ee2))) (q (q (w 0x1dc13a8283001e 0x7b42e085c50b92 0x1ed423d8019030e 0x1acc2dc897d0ac2) (w 0x194038806b0afe 0x1ea019c663003e 0x35fc3ee8def1cce 0xcc1268037803e)) (q (w 0x6ac01280050be6 0x5402f85b912fa 0x1eac7424033803e 0x235c10b801114fe) (w 0x1ec6508441070a 0x1ed44718d7f0c72 0x16e44be86f10ac2 0x194035857f0d66))))) (q (q (q (q (w 0x7c00c85af11ca 0x17042e385c90796 0x4600f801903da 0x16e44be81ab006d) (w 0xcc008824d00be 0xc14e8005004a 0x4600f801508f6 0x2112019c0bd0779)) (q (w 0x62008c0250022 0x2a2c49381ed049a 0x7c00a8011001a 0xb4002800308f6) (w 0x237401c87dc8023 0x16e44be805f1afe 0x440028025108a 0xd200ac01f002a))) (q (q (w 0x5433a80250c12 0x1600f8011000a 0x1c4469844f12c1 0x7c0128161070e) (w 0x460028025108a 0x14012805100a9 0x9403040158022 0x9407a8005002a)) (q (w 0x25f40234015800a 0x942bf86b30b72 0x54002802b0366 0x9446f8845003e) (w 0x116c03040198022 0x5400c800d004a 0xe00180050022 0x17c3ee805b1001)))) (q (q (q (w 0x155400e85dd016a 0x7c07b85370d6e 0x7c01280031afe 0x944518025108a) (w 0x460128d7e800b 0x3aa4014858b0445 0x29fc0098570802b 0x16e44be88790046)) (q (w 0x4c01440198356 0x4e480886b1d52 0x23fc3f48a2b1019 0x2d400f805f00e2) (w 0x1d4011c0f70bba 0xc00f8005004a 0xb40338018805b 0x177403280250046))) (q (q (w 0x2a8c00180f700e2 0x142bf8a4f0b72 0x1f4a011c07d003e 0xed42178223089e) (w 0x23747548029070a 0xa60d585b912fa 0x52009c1ab0025 0x6443388dd0356)) (q (w 0x78401280130052 0x17c03880b500ca 0x15fc57480f70bba 0xc011807d003e) (w 0x234a001c017000a 0x1554056801d113e 0x15ec4c880710bba 0x4e2658ed4800b)))))) (q (q (q (q (q (w 0x724006802f1b05 0x9d40f68277001e 0x23642bd87070592 0x2c76e8240801f) (w 0xcb414f88d9001e 0x1c1c01982c9058e 0x2e2bd86f310ce 0x10c41ec838507f1)) (q (w 0x15f42da83cb07fe 0x1ea2007c58f155e 0x562b087870656 0x238c10a812d09b1) (w 0xb6416d894f1002 0x3c6018279090e 0x19419680010e62 0x54407b807100d6))) (q (q (w 0x600f81a3047e 0x173c00080950965 0x2c11e823f002a 0x7c43385a716f6) (w 0x7446f815101ee 0xc00283450026 0x7c76188dd003e 0x7644dd87c28003)) (q (w 0x3b41c28397003a 0x360c525842f001a 0x19d43ee8979089e 0xd1400f804500be) (w 0x155410e400b82a2 0x2c2bd89910bba 0xc00f80011d86 0x600b807d004a)))) (q (q (q (w 0x762005c011003d 0x1f7446b846b048e 0x9400f805f00fe 0x2ac000400d818a) (w 0x1d6a007c00b0006 0x2008c5a716f6 0x740058003001a 0x600b807d001e)) (q (w 0x2a006c02511c9 0x18a007c0030156 0x5602f87dd009a 0x6600f85a70d6e) (w 0x328400780110039 0x7c00280f702a2 0x1092007c0030016 0x8ec13b82c703aa))) (q (q (w 0xf2c2e585b7047e 0x6456688dd11b2 0x15843c3857b0e0e 0x6600f858f155e) (w 0x269c2db823f04ed 0x237447188d90b96 0x163c55785610f0e 0x8c04580108047)) (q (w 0x1cea008c01f0032 0x261dd8009197e 0x248406c846b01c5 0x4475d800902be) (w 0x1400e80f702a2 0x7c00783450026 0xc000800b001a 0x5e44114005804a))))) (q (q (q (q (w 0x235c3ee846b0e9a 0x36012800e8013 0xe1424b8c1f16bd 0x1a6c2178ad90706) (w 0x60400e844b18da 0x22007c01f068a 0x3c5ba88830796 0x74000800500be)) (q (w 0x2c00683450302 0x2114012801f0006 0x600d8017004a 0x40b0803f088e) (w 0xd7c2bf4003804a 0x6cc01580c50062 0x9400d80010006 0x60108025108a))) (q (q (w 0xe05a80070af5 0x69a002c02100b9 0x237c46d88e30356 0x12003c8011146) (w 0xc46d40098412 0x7c42288011146 0x1f72001c0010036 0x27241d2805f1342)) (q (w 0x267c56c803b108a 0x4002801f0776 0x7c00a88448003 0x42bd89910036) (w 0xc00d84cb003a 0x24013801c8003 0x6c451800111c6 0xaa000c0031002)))) (q (q (w 0x238c400801b004e 0xe00081b301de 0x7c0018883000d 0x1400d81b302c2) (w 0x94010800101de 0xe6ad801e8003 0xc0008a2b00b9 0x128021108a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  intro h7 h32 h55 h59 h61 h95 h97 h108 h112 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3925 u32 32),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,(R u34 Z1912 34),(R Z2883 u55 55)⟩,⟨⟨(R Z401 u71 71),Z4015,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1248,Z2102,(R Z3201 u61 61)⟩,⟨⟨Z624,Z4109,Z624,Z624⟩,Z1464,(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨(R u112 Z823 112),(R u98 Z1739 98),(R Z2643 u119 119),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1100,(R u7 Z1971 7),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R u108 (R u98 Z2157 98) 108),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨Z659,Z4129,Z659,Z659⟩,Z1506,Z2363,Z3632⟩,⟨Z917,Z1789,Z2682,Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3964,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),Z2040,Z2972⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,Z1344,(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,Z1541,(R u63 Z2402 63),Z3718⟩,⟨Z964,(R u108 (R u98 Z1836 98) 108),(R (R Z2748 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3983,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1218,Z2064,(R Z3017 u114 114)⟩,⟨⟨Z558,(R Z4076 u32 32),Z558,Z558⟩,Z1410,(R u108 Z2269 108),Z3506⟩,⟨Z777,(R u95 Z1600 95),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u82 Z1008 82),Z1882,Z2788,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u98 Z1936 98),Z2901⟩,⟨⟨Z405,(R Z4019 u32 32),Z405,Z405⟩,Z1260,(R Z2112 u97 97),Z3222⟩,⟨⟨Z630,Z4113,Z630,Z630⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3582⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,Z2652,Z3828⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,(R u82 Z1109 82),(R (R Z2006 u71 71) u111 111),Z2947⟩,⟨⟨Z471,Z4039,Z471,Z471⟩,(R u18 Z1306 18),Z2170,Z3321⟩,⟨⟨Z665,Z4141,Z665,Z665⟩,Z1510,(R u112 Z2368 112),Z3641⟩,⟨Z934,(R Z1793 u97 97),(R Z2696 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3969,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1166 95),Z2044,Z2992⟩,⟨⟨Z533,Z4061,Z533,Z533⟩,(R (R Z1367 u31 31) u59 59),(R u112 (R u108 Z2254 108) 112),Z3464⟩,⟨⟨Z724,Z4165,Z724,Z724⟩,Z1547,(R u112 (R u108 Z2479 108) 112),Z3724⟩,⟨Z970,(R u98 Z1841 98),Z2753,Z3886⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3988 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1225,Z2074,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z564,Z4081,Z564,Z564⟩,Z1424,Z2285,Z3531⟩,⟨Z788,(R u95 Z1638 95),Z2598,Z3791⟩,⟨(R u82 Z1012 82),Z1892,Z2795,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1074,(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z637,Z4119,Z637,Z637⟩,Z1478,Z2348,Z3593⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,Z2656,Z3833⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3956,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z516,Z4045,Z516,Z516⟩,(R u82 Z1322 82),(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨Z675,Z4153,Z675,Z675⟩,Z1529,Z2374,Z3665⟩,⟨Z938,Z1799,Z2710,Z3866⟩⟩,⟨⟨⟨Z275,Z3975,Z275,Z275⟩,Z1189,(R u112 Z2051 112),Z2998⟩,⟨⟨Z545,(R Z4065 u32 32),Z545,Z545⟩,Z1381,(R u108 Z2258 108),Z3489⟩,⟨(R u7 Z735 7),(R u127 (R u95 Z1588 95) 127),Z2511,Z3738⟩,⟨(R u18 Z981 18),Z1866,Z2762,Z3897⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3996,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1229,Z2083,(R u108 Z3117 108)⟩,⟨⟨(R u108 Z607 108),Z4095,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1438,(R Z2300 u61 61),Z3540⟩,⟨(R u112 Z812 112),(R Z1658 u128 128),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z1027,(R Z1900 u97 97),(R Z2805 u114 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3940,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z2921⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1283,(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z651,Z4123,Z651,Z651⟩,(R u95 Z1487 95),(R u112 Z2358 112),Z3602⟩,⟨(R u82 Z906 82),Z1779,Z2678,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3960,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1130,Z2021,Z2966⟩,⟨⟨Z521,Z4049,Z521,Z521⟩,(R u82 Z1334 82),(R u108 Z2198 108),Z3339⟩,⟨⟨Z695,Z4157,Z695,Z695⟩,Z1536,(R u63 Z2396 63),Z3686⟩,⟨Z953,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3979,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1212,(R u112 Z2055 112),Z3010⟩,⟨⟨Z554,(R Z4071 u32 32),Z554,Z554⟩,Z1397,(R u108 Z2265 108),Z3496⟩,⟨Z751,(R u127 (R u95 Z1595 95) 127),(R (R Z2537 u97 97) u114 114),Z3763⟩,⟨(R u82 Z998 82),Z1874,Z2781,Z3901⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4009,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1239,Z2093,Z3196⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,Z1447,Z2311,Z3560⟩,⟨(R u112 Z818 112),(R u34 (R u1 Z1669 1) 34),Z2624,Z3806⟩,⟨Z1039,Z1905,Z2873,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3926,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,(R u34 Z1917 34),(R Z2884 u55 55)⟩,⟨⟨(R Z402 u71 71),Z4016,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1251,Z2103,(R Z3202 u61 61)⟩,⟨⟨Z626,Z4110,Z626,Z626⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨Z824,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3946 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),(R Z4035 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),(R u108 (R u98 Z2158 98) 108),Z3317⟩,⟨⟨Z660,Z4130,Z660,Z660⟩,Z1507,Z2364,Z3635⟩,⟨Z922,Z1790,Z2690,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3965,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,Z2041,Z2977⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,(R (R Z1363 u31 31) u59 59),(R u112 (R u108 Z2250 108) 112),Z3458⟩,⟨⟨Z720,Z4162,Z720,Z720⟩,Z1542,(R u112 (R u108 Z2472 108) 112),Z3719⟩,⟨Z965,(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3984,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1222,Z2065,Z3071⟩,⟨⟨Z561,(R Z4077 u32 32),Z561,Z561⟩,Z1414,(R u108 Z2273 108),Z3517⟩,⟨Z778,(R u95 Z1634 95),(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u82 Z1009 82),Z1886,Z2789,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3932,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u98 Z1937 98),Z2904⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1265,(R Z2114 u97 97),Z3223⟩,⟨⟨Z631,Z4114,Z631,Z631⟩,(R u95 Z1474 95),Z2335,Z3586⟩,⟨(R u18 (R u1 Z840 1) 18),Z1754,Z2653,Z3829⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u82 Z1113 82),(R (R Z2007 u71 71) u119 119),Z2948⟩,⟨⟨(R Z509 u66 66),Z4040,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1311,Z2181,Z3325⟩,⟨⟨Z667,Z4145,Z667,Z667⟩,Z1519,(R u112 Z2369 112),Z3644⟩,⟨Z935,(R Z1794 u97 97),(R Z2697 u114 114),Z3861⟩⟩,⟨⟨⟨Z249,Z3970,Z249,Z249⟩,(R (R Z1178 u71 71) u119 119),(R u112 Z2045 112),Z2994⟩,⟨⟨Z539,Z4062,Z539,Z539⟩,(R u95 Z1368 95),(R u112 (R u108 Z2255 108) 112),Z3465⟩,⟨⟨Z725,Z4166,Z725,Z725⟩,Z1551,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3733⟩,⟨(R u18 Z971 18),Z1852,Z2755,Z3889⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3993,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1226,Z2076,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,Z1429,Z2294,Z3536⟩,⟨Z805,(R u95 Z1640 95),Z2604,Z3792⟩,⟨Z1021,Z1893,Z2799,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4026,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z638,Z4120,Z638,Z638⟩,Z1479,Z2349,Z3594⟩,⟨(R u82 (R u65 Z866 65) 82),Z1768,Z2664,Z3835⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3957,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1120 82),Z2011,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z517,Z4046,Z517,Z517⟩,(R u82 Z1323 82),(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,Z1530,Z2375,Z3670⟩,⟨Z940,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z287,Z3976,Z287,Z287⟩,Z1192,(R u112 Z2052 112),Z3001⟩,⟨⟨Z547,(R Z4067 u32 32),Z547,Z547⟩,(R u95 Z1384 95),(R u108 Z2259 108),Z3491⟩,⟨(R u7 Z739 7),(R u127 (R u95 Z1589 95) 127),Z2512,Z3739⟩,⟨(R u18 Z983 18),Z1867,Z2767,Z3898⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4006,(R u7 Z357 7),(R u7 Z357 7)⟩,Z1231,Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u108 Z609 108),Z4097,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1439,(R Z2302 u61 61),Z3543⟩,⟨(R u112 Z813 112),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨Z1032,(R Z1901 u97 97),Z2859,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1087 18),Z1955,Z2922⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1285,(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨⟨Z653,Z4125,Z653,Z653⟩,Z1490,(R u112 Z2359 112),Z3603⟩,⟨(R u82 Z907 82),Z1780,Z2679,Z3841⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3961,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u7 Z1132 7),Z2027,Z2968⟩,⟨⟨Z522,(R Z4050 u32 32),Z522,Z522⟩,Z1337,(R u108 Z2200 108),Z3341⟩,⟨⟨Z699,Z4158,Z699,Z699⟩,Z1538,(R u63 Z2398 63),Z3704⟩,⟨Z961,(R u108 (R u98 Z1827 98) 108),Z2732,Z3876⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3980,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1215,Z2056,(R Z3012 u114 114)⟩,⟨⟨Z555,(R Z4073 u32 32),Z555,Z555⟩,Z1398,(R u112 (R u108 Z2266 108) 112),Z3498⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1597 95) 127),(R (R Z2538 u97 97) u114 114),Z3765⟩,⟨(R u82 Z999 82),Z1875,Z2782,Z3902⟩⟩,⟨⟨⟨Z392,Z4010,Z392,Z392⟩,Z1242,Z2096,(R Z3198 u61 61)⟩,⟨⟨Z620,Z4104,Z620,Z620⟩,Z1452,Z2320,Z3564⟩,⟨(R u112 Z819 112),(R u34 (R Z1729 u2 2) 34),Z2630,Z3808⟩,⟨Z1043,(R u34 Z1906 34),Z2875,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R u34 Z1922 34),Z2897⟩,⟨⟨(R Z403 u71 71),Z4017,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1254,Z2106,Z3220⟩,⟨⟨Z627,Z4111,Z627,Z627⟩,(R (R Z1470 u31 31) u61 61),(R Z2327 u125 125),Z3578⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R (R Z2646 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3947,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1107 82),Z1985,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3318⟩,⟨⟨Z663,Z4131,Z663,Z663⟩,Z1508,Z2365,Z3637⟩,⟨Z924,Z1791,Z2691,Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3966 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1157 95),(R u112 Z2042 112),Z2978⟩,⟨⟨Z531,Z4059,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),(R u108 Z2252 108),Z3462⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,Z1545,(R u112 (R u108 Z2474 108) 112),Z3721⟩,⟨Z967,(R u108 (R u98 Z1839 98) 108),(R Z2751 u125 125),Z3884⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3986,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1223,Z2067,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z562,(R Z4078 u32 32),Z562,Z562⟩,(R Z1415 u32 32),Z2276,Z3524⟩,⟨Z779,(R u95 Z1635 95),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 Z1010 82),Z1887,Z2793,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,(R Z2115 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,(R u95 Z1475 95),Z2337,Z3589⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,Z2654,Z3830⟩⟩,⟨⟨⟨Z186,Z3953,Z186,Z186⟩,(R u82 Z1114 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2958⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u82 Z1316 82),Z2183,Z3327⟩,⟨⟨Z668,Z4147,Z668,Z668⟩,Z1520,(R u112 Z2370 112),Z3651⟩,⟨Z936,(R Z1795 u97 97),(R Z2699 u114 114),Z3862⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,Z1182,(R u112 Z2046 112),Z2995⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,(R u95 Z1378 95),(R u112 (R u108 Z2256 108) 112),Z3467⟩,⟨⟨(R u7 Z726 7),Z4167,(R u7 Z726 7),(R u7 Z726 7)⟩,(R u127 (R u95 Z1583 95) 127),Z2488,Z3735⟩,⟨(R u18 Z972 18),Z1854,Z2756,Z3895⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3994,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1227,Z2077,(R u108 Z3111 108)⟩,⟨⟨(R Z588 u44 44),Z4091,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1433,(R Z2297 u61 61),Z3538⟩,⟨(R u112 Z807 112),Z1643,Z2610,Z3793⟩,⟨Z1023,Z1894,(R Z2802 u114 114),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4028,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨Z646,Z4121,Z646,Z646⟩,(R u95 Z1484 95),(R u112 Z2356 112),Z3595⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,Z2665,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3958,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1121 82),Z2014,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z518,Z4047,Z518,Z518⟩,(R u82 Z1329 82),(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨⟨Z690,Z4155,Z690,Z690⟩,Z1533,Z2380,Z3683⟩,⟨Z950,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3977,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1198,Z2053,Z3003⟩,⟨⟨Z550,(R Z4068 u32 32),Z550,Z550⟩,(R Z1391 u123 123),(R u112 (R u108 Z2261 108) 112),Z3493⟩,⟨(R u7 Z742 7),(R u127 (R u95 Z1592 95) 127),Z2513,Z3741⟩,⟨(R u18 Z985 18),Z1868,Z2768,Z3899⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4007,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1235,Z2088,Z3177⟩,⟨⟨Z612,Z4099,Z612,Z612⟩,Z1441,Z2307,Z3547⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z1037,(R Z1903 u97 97),Z2870,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z1958,Z2932⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R u98 Z2152 98),(R u63 Z3266 63)⟩,⟨⟨Z654,Z4127,Z654,Z654⟩,(R Z1498 u125 125),Z2361,Z3613⟩,⟨(R u82 Z910 82),Z1781,Z2680,Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3962,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u7 Z1135 7),Z2030,Z2969⟩,⟨⟨Z524,Z4051,Z524,Z524⟩,Z1341,(R u108 Z2205 108),Z3427⟩,⟨⟨Z700,Z4159,Z700,Z700⟩,Z1539,(R u63 Z2399 63),Z3706⟩,⟨Z962,(R u98 Z1828 98),Z2736,Z3880⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3981,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1216,(R u112 Z2057 112),(R Z3013 u114 114)⟩,⟨⟨Z556,(R Z4074 u32 32),Z556,Z556⟩,Z1403,(R u112 (R u108 Z2267 108) 112),Z3500⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1598 95) 127),(R (R Z2539 u97 97) u114 114),Z3769⟩,⟨(R u82 Z1000 82),Z1880,Z2783,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z393,Z4012,Z393,Z393⟩,Z1245,Z2097,(R Z3199 u61 61)⟩,⟨⟨Z621,Z4106,Z621,Z621⟩,Z1453,(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨(R u112 Z821 112),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨Z1044,(R u34 Z1910 34),(R Z2880 u55 55),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,(R u98 Z1932 98),Z2898⟩,⟨⟨(R Z404 u71 71),Z4018,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1259,Z2109,Z3221⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,Z2647,Z3826⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),Z2946⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3319⟩,⟨⟨Z664,Z4132,Z664,Z664⟩,Z1509,(R u112 Z2367 112),Z3639⟩,⟨Z926,Z1792,Z2692,Z3859⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3967,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1160 95),Z2043,Z2991⟩,⟨⟨Z532,Z4060,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),(R u108 Z2253 108),Z3463⟩,⟨⟨Z723,Z4164,Z723,Z723⟩,Z1546,(R u112 Z2476 112),Z3722⟩,⟨Z969,(R u108 (R u98 Z1840 98) 108),(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3987 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,Z2070,(R Z3093 u59 59)⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,(R Z1420 u32 32),Z2283,Z3525⟩,⟨Z782,(R u95 Z1637 95),Z2594,Z3789⟩,⟨(R u82 Z1011 82),Z1888,Z2794,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3935,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4023,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z634,Z4118,Z634,Z634⟩,(R u95 Z1476 95),Z2339,Z3591⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,Z2655,Z3832⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R u82 Z1115 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,(R u82 Z1319 82),Z2185,Z3328⟩,⟨⟨Z669,Z4149,Z669,Z669⟩,(R Z1526 u32 32),(R u112 Z2371 112),Z3661⟩,⟨Z937,(R Z1796 u97 97),Z2700,Z3864⟩⟩,⟨⟨⟨Z262,Z3973,Z262,Z262⟩,Z1186,Z2047,Z2997⟩,⟨⟨Z543,Z4064,Z543,Z543⟩,(R u95 Z1379 95),(R u108 Z2257 108),Z3488⟩,⟨(R u7 Z729 7),(R u127 (R u95 Z1586 95) 127),Z2499,Z3737⟩,⟨(R u18 Z974 18),Z1855,Z2757,Z3896⟩⟩,⟨⟨⟨(R u7 Z319 7),Z3995,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1228,Z2080,Z3112⟩,⟨⟨(R Z590 u44 44),Z4093,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1437,(R Z2299 u61 61),Z3539⟩,⟨(R u112 Z810 112),Z1646,(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨Z1025,Z1898,(R Z2804 u114 114),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z2912⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u108 (R u98 Z2145 98) 108),(R u63 Z3235 63)⟩,⟨⟨Z648,Z4122,Z648,Z648⟩,(R u95 Z1485 95),(R u112 Z2357 112),Z3596⟩,⟨(R u82 Z902 82),Z1778,Z2673,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3959,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1129,Z2017,Z2965⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3337⟩,⟨⟨Z694,Z4156,Z694,Z694⟩,Z1535,(R u63 Z2394 63),Z3684⟩,⟨Z952,(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3978,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1203 u32 32),(R u112 Z2054 112),Z3004⟩,⟨⟨Z551,(R Z4069 u32 32),Z551,Z551⟩,Z1394,(R u112 (R u108 Z2262 108) 112),Z3495⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1594 95) 127),Z2525,Z3756⟩,⟨(R u82 Z997 82),Z1872,Z2779,Z3900⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4008,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1236,Z2091,Z3195⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1444,Z2309,Z3553⟩,⟨(R u112 Z816 112),(R u34 (R u1 Z1668 1) 34),Z2623,Z3805⟩,⟨Z1038,(R Z1904 u97 97),Z2872,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),(R u7 Z1965 7),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),(R u108 (R u98 Z2154 98) 108),(R u63 Z3269 63)⟩,⟨⟨Z657,Z4128,Z657,Z657⟩,Z1500,Z2362,Z3620⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1782,Z2681,Z3845⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3963,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u7 Z1141 7),(R u112 Z2039 112),Z2971⟩,⟨⟨Z525,Z4053,Z525,Z525⟩,Z1343,Z2211,Z3437⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,Z1540,(R u63 Z2401 63),Z3716⟩,⟨Z963,(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3982,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1217,Z2060,(R Z3015 u114 114)⟩,⟨⟨Z557,(R Z4075 u32 32),Z557,Z557⟩,Z1404,(R u112 (R u108 Z2268 108) 112),Z3505⟩,⟨(R (R Z772 u71 71) u111 111),(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u82 Z1007 82),Z1881,Z2787,Z3904⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4014,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1247,Z2100,(R Z3200 u61 61)⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,Z1455,(R Z2324 u111 111),Z3574⟩,⟨(R u112 Z822 112),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨Z1046,(R u34 Z1911 34),(R Z2881 u55 55),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
