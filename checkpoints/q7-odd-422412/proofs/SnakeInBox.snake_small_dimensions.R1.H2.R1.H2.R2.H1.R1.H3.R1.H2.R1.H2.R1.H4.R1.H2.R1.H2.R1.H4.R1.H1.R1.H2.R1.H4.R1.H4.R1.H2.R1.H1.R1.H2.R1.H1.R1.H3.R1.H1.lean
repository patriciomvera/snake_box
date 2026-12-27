import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12885737536) (lf 155659) (lf 155659)) (lf 1368103) (lf 13758980237) (lf 208915598770268)) (node (node (lf 936845490254913676) (lf 133056611369066) (lf 936845490254913676) (lf 936845490254913676)) (lf 62125695688745) (lf 8929206032956583854226) (lf 3522881)) (node (lf 84122707067016) (lf 1531963) (lf 121510733455517) (lf 3539325)) (node (lf 10671571094) (lf 1630403) (lf 110016824881924623227781164) (lf 119857371365406))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 1450153) (lf 114363102478534) (lf 3514795)) (node (lf 14161207443) (lf 106114751783057) (lf 5973401623) (lf 3490127)) (node (lf 87421711769739) (lf 35738222026805) (lf 9298167940976408625308) (lf 9664512016)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 16175194287) (lf 14362632278))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (lf 8633913991695816810658) (lf 123709085573321) (lf 3490079)) (node (lf 1237015) (lf 11289920812058490978322) (lf 1794139) (lf 3375457)) (node (lf 8043492070650799079562) (lf 139100906021045) (lf 128658095751330) (lf 123155503644696)) (node (lf 88521223381137) (lf 50033081294923) (lf 7718199347) (lf 105564793733166))) (node (node (node (lf 5301854225) (lf 15033213024) (lf 5301854225) (lf 5301854225)) (lf 15906349229) (lf 63228026200147) (lf 3195187)) (node (lf 118208171532435) (lf 12685058227) (lf 1810525) (lf 3375473)) (node (lf 121508719763613) (lf 1581121) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 352291) (lf 129206509461643) (lf 942183) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 10847144904496058220550) (lf 15906611405) (lf 16980598973)) (node (node (lf 5570207763) (lf 138554706460786) (lf 5570207763) (lf 5570207763)) (lf 35737416605713) (lf 5704933397) (lf 3227973)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 139103322218709) (lf 86871082516496)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 139104127639757) (lf 128653464518686))) (node (node (node (lf 84122371432583) (lf 16241279043) (lf 84122371432583) (lf 84122371432583)) (lf 58827831894059) (lf 1712209) (lf 3293453)) (node (lf 7748434236364146507923) (lf 132504104607917) (lf 118211661586583) (lf 3342675)) (node (lf 120407060603027) (lf 68723570860085) (lf 1585320401323098144) (lf 138548129792016)) (node (lf 53330676293657) (lf 927851487757353094) (lf 1080995317913600174) (lf 15033720928))) (node (node (node (lf 909820593553113227) (lf 14362132566) (lf 909820593553113227) (lf 909820593553113227)) (lf 1417261) (lf 123709085573265) (lf 3260709)) (node (lf 47830836371475) (lf 102816485367955) (lf 1558296054712582170) (lf 3514795)) (node (lf 8043618172539877081226) (lf 106115557138589) (lf 6913024071) (lf 131951596797976)) (node (lf 123705863938193) (lf 50033081278475) (lf 16309313747) (lf 117659421818926))) (node (node (node (lf 3154370567) (lf 133055940280416) (lf 3154370567) (lf 3154370567)) (lf 1360113478899417126) (lf 102158438002440724053245970) (lf 3359035)) (node (lf 14429708439) (lf 1548469) (lf 53332555816989) (lf 3506545)) (node (lf 8117288054694580748428) (lf 1441187618644951072) (lf 9224444023324234498250) (lf 131951865233436)) (node (lf 1400995) (lf 8634058123378647646346) (lf 16980599027) (lf 12483084346)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (lf 783718705347707014) (lf 1695823) (lf 2048238)) (node (lf 5570453523) (lf 62126769446929) (lf 1745107) (lf 3162439)) (node (lf 50029725442067) (lf 138001394393267) (lf 139103322218653) (lf 105562780467216)) (node (lf 53328528793625) (lf 1745097) (lf 132507057627309) (lf 11678277678))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 53331750412305) (lf 3522841)) (node (lf 46731190542357) (lf 132503030800529) (lf 118211594469526) (lf 3211609)) (node (lf 102815008776339) (lf 68723839311917) (lf 123709890896033) (lf 95667712540696)) (node (lf 106113677910173) (lf 12101460473106039095304) (lf 1657386792527724592) (lf 15704809578))) (node (node (node (lf 112709673787531) (lf 138552827412566) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 132505178579089) (lf 3309863)) (node (lf 118207768879251) (lf 16308920467) (lf 121510733439131) (lf 3359079)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 1974441) (lf 10940022812)) (node (lf 123708011454617) (lf 120410416455883) (lf 1126033512673722546) (lf 128654538260526))) (node (node (node (lf 3288604689) (lf 16107044965) (lf 3288604689) (lf 3288604689)) (lf 96768768688294) (lf 133605361361107) (lf 3522875)) (node (lf 31337759301653) (lf 1458342) (lf 68725987057749) (lf 3449251)) (node (lf 1302559) (lf 12953551008) (lf 9224435015574619766954) (lf 10940039198)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 16846315755) (lf 138550948364346)))) (node (node (node (node (lf 319495) (lf 15033983072) (lf 319495) (lf 319495)) (lf 11879653543) (lf 131405666967755) (lf 3293443)) (node (lf 12013707411) (lf 132503030849709) (lf 1745045) (lf 3342667)) (node (lf 32437673615371) (lf 1126003273486450842) (lf 8265136760400524181660) (lf 117657408552976)) (node (lf 18143888220177) (lf 47834058006599) (lf 1135037413930401964) (lf 1335363))) (node (node (node (lf 221195) (lf 13825261646) (lf 221195) (lf 221195)) (lf 129205167055019) (lf 62128917192721) (lf 3359007)) (node (lf 99516339658901) (lf 8855301943827497287824) (lf 48934106505241) (lf 3473755)) (node (lf 120409073901723) (lf 106115557187757) (lf 15101198496) (lf 13087473688)) (node (lf 123705863954585) (lf 1712329) (lf 1085498367919390896) (lf 16241680498))) (node (node (node (lf 112711552868493) (lf 128657491050586) (lf 112711552868493) (lf 112711552868493)) (lf 15906218155) (lf 132506252353681) (lf 3506479)) (node (lf 10268893319) (lf 3825639475) (lf 990912328639266970) (lf 3506539)) (node (lf 121506840682651) (lf 9298023808194401697948) (lf 59930564976683) (lf 10469531676)) (node (lf 8265006124671624773784) (lf 120410282221707) (lf 2072789) (lf 105565599039546))) (node (node (node (lf 114910844690577) (lf 16107044966) (lf 114910844690577) (lf 114910844690577)) (lf 130853629149350) (lf 133605361344659) (lf 3408193)) (node (lf 84628054252200188107210772) (lf 11946737814) (lf 123709890977997) (lf 3391869)) (node (lf 87971601793174) (lf 581699) (lf 62129722712141) (lf 10603749406)) (node (lf 1417385) (lf 7315628109) (lf 16846250171) (lf 117660629778496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655746220096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003282983) (lf 14832771277) (lf 208915598770236)) (node (node (lf 936845490254913672) (lf 138554169589866) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416622097) (lf 8929206034056095482002) (lf 3547567)) (node (lf 87971199107208) (lf 33539064422427) (lf 139103053766861) (lf 3383707)) (node (lf 1318945) (lf 1663171) (lf 139104396091627) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 15705071722) (lf 13356032135) (lf 13356032135)) (lf 1384585) (lf 130855844045002) (lf 3547567)) (node (lf 12013756563) (lf 132504104607919) (lf 5839151127) (lf 3539279)) (node (lf 102815008792731) (lf 35738222026797) (lf 1843297) (lf 128652524994576)) (node (lf 53330676293661) (lf 118211393167559) (lf 16040943823) (lf 14630469667))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 132505178595529) (lf 3522847)) (node (lf 17044108140563) (lf 12550840499) (lf 50033349713947) (lf 3408225)) (node (lf 8043618172539944263826) (lf 103916399599773) (lf 133056142262434) (lf 10201374744)) (node (lf 106113677893785) (lf 58829174317131) (lf 16846315747) (lf 11677491246))) (node (node (node (lf 5301985297) (lf 15033221216) (lf 5301985297) (lf 5301985297)) (lf 8707709976289488486540) (lf 50033483997203) (lf 3277107)) (node (lf 14429642899) (lf 12148170901) (lf 53332555817045) (lf 3408241)) (node (lf 121506572181645) (lf 35738221944865) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 417827) (lf 129207314768011) (lf 942167) (lf 119859250413626)))) (node (node (node (node (lf 1597575) (lf 13825065027) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 14832738445) (lf 16980353213)) (node (lf 3422740499) (lf 62126769446957) (lf 5973385237) (lf 3260741)) (node (lf 17044376608779) (lf 1414162721943142426) (lf 123709890928797) (lf 10939924496)) (node (lf 53328528793629) (lf 1646787) (lf 139104127639725) (lf 131951999451166))) (node (node (node (lf 110510650499207) (lf 16241942642) (lf 110510650499207) (lf 110510650499207)) (lf 102816082665643) (lf 53331750412365) (lf 3424531)) (node (lf 15944596496403) (lf 132503030833297) (lf 14430126278) (lf 3359063)) (node (lf 102814874558603) (lf 68723570860077) (lf 1585320401323032608) (lf 85772107743256)) (node (lf 53330676293649) (lf 963880284776317062) (lf 1974385) (lf 1335397))) (node (node (node (lf 9887797121270329483274) (lf 128657222615126) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288703019) (lf 132505178595473) (lf 3309861)) (node (lf 47830836371463) (lf 133603213615283) (lf 1558295504352788506) (lf 3539297)) (node (lf 1286173) (lf 139101174472885) (lf 6913024039) (lf 133051108442136)) (node (lf 123708011454621) (lf 99739700883462732043010058) (lf 16309313715) (lf 119858445107246))) (node (node (node (lf 5301854215) (lf 138553498501216) (lf 5301854215) (lf 5301854215)) (lf 97318524510375) (lf 120410953392339) (lf 3391803)) (node (lf 14429642887) (lf 1482901) (lf 68725718605909) (lf 3539313)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 9224444023324234498218) (lf 133051376877596)) (node (lf 1466531) (lf 8634058124478159274122) (lf 16980599019) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 5436465227) (lf 3162371)) (node (lf 82814444134824463330082835) (lf 91882494582086001678942224) (lf 14295916693) (lf 3211591)) (node (lf 50031738724379) (lf 102816351084699) (lf 139103053717661) (lf 9664225296)) (node (lf 35736342749201) (lf 1745101) (lf 139104127393965) (lf 12483584058))) (node (node (node (lf 900812294115631238) (lf 119860592590926) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167038635) (lf 62127843434513) (lf 3391773)) (node (lf 10182981059645284720658) (lf 132504104607889) (lf 53332287348821) (lf 3277145)) (node (lf 120407194820755) (lf 68723839311901) (lf 15101296848) (lf 102264782405656)) (node (lf 123705863954589) (lf 14027399367) (lf 202317723467824) (lf 16107044899))) (node (node (node (lf 112710479093899) (lf 123159932829786) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 132506252353737) (lf 3359023)) (node (lf 87421443301511) (lf 133603213598867) (lf 138003542139083) (lf 3359083)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 1646761) (lf 95667980976156)) (node (lf 123708011454609) (lf 129206509478091) (lf 2072819) (lf 131953073193006))) (node (node (node (lf 97316510998665) (lf 16241279077) (lf 97316510998665) (lf 97316510998665)) (lf 1071953480082866342) (lf 133605361377491) (lf 3326269)) (node (lf 48932092846103) (lf 1458326) (lf 68725987057741) (lf 3187075)) (node (lf 2080595991) (lf 106115489988768) (lf 9224444022773874507946) (lf 95668115193886)) (node (lf 1384611) (lf 6241787981) (lf 16846315739) (lf 12885450816)))) (node (node (node (node (lf 11208302727) (lf 1597541) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 131405666967751) (lf 3326211)) (node (lf 14161191059) (lf 106114751783081) (lf 1761367) (lf 3359055)) (node (lf 50029859659787) (lf 1126003273486385306) (lf 9298167940976811344028) (lf 119856431841296)) (node (lf 35736342732825) (lf 56630151028807) (lf 1135039063399170220) (lf 1597603))) (node (node (node (lf 614411) (lf 128656685744206) (lf 614411) (lf 614411)) (lf 129204361715851) (lf 123709085573325) (lf 3408159)) (node (lf 117108525703317) (lf 8855301943827363070096) (lf 53332287332377) (lf 3490139)) (node (lf 120409073868947) (lf 106115557187741) (lf 123709823778976) (lf 113259898847256)) (node (lf 106113677910161) (lf 14027399305) (lf 1990771) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 131956025983066) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 8855378520966094717072) (lf 3522863)) (node (lf 118207768879239) (lf 3557187605) (lf 1126020867820241050) (lf 3539307)) (node (lf 121508719730843) (lf 9298023808194401632412) (lf 58830516477995) (lf 13087506460)) (node (lf 8265006124671624741008) (lf 129206375243915) (lf 2072757) (lf 12482797626))) (node (node (node (lf 792721505079361672) (lf 16241279078) (lf 792721505079361672) (lf 792721505079361672)) (lf 1450033) (lf 8929206034056162730178) (lf 3440961)) (node (lf 720660063086346376) (lf 35737953542169) (lf 139103322218715) (lf 3416479)) (node (lf 87971601793174) (lf 614467) (lf 62129722712109) (lf 13087522846)) (node (lf 1482921) (lf 14027432139) (lf 16846119099) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 15906513101) (lf 208915598639164)) (node (node (lf 1812111379) (lf 133057014022256) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 1744981) (lf 3178821)) (node (lf 87971199090824) (lf 1414163272303001642) (lf 121510733389981) (lf 83572547584016)) (node (lf 18144022470681) (lf 1728707) (lf 132507057873101) (lf 10604027934))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 130855844044998) (lf 3383707)) (node (lf 14161240211) (lf 132503030849681) (lf 5839052823) (lf 3162451)) (node (lf 120407194837147) (lf 35738222026781) (lf 53332555800657) (lf 131951059927056)) (node (lf 35736342700049) (lf 118210990497927) (lf 16040943791) (lf 14631067738))) (node (node (node (lf 13624369291) (lf 123159664394326) (lf 13624369291) (lf 13624369291)) (lf 8633913990596238000266) (lf 114912858284177) (lf 3178789)) (node (lf 17044108140551) (lf 12148170899) (lf 1558296054712647754) (lf 3473761)) (node (lf 8043618172539944263818) (lf 139100906021037) (lf 827491) (lf 10201382936)) (node (lf 123705863938201) (lf 58829979623499) (lf 16846315731) (lf 13087653934))) (node (node (node (lf 3154370571) (lf 128657893703776) (lf 3154370571) (lf 3154370571)) (lf 1433647) (lf 50033618214931) (lf 3309875)) (node (lf 10671546503) (lf 1482931) (lf 53332555817037) (lf 3457393)) (node (lf 121508719730837) (lf 1441187618913452064) (lf 138004616011947) (lf 10469818396)) (node (lf 811043) (lf 8043708269824413548682) (lf 843863) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (lf 11342766215) (lf 15906480269) (lf 1139548160517701820)) (node (lf 5570224147) (lf 35737416572945) (lf 6241820693) (lf 3293509)) (node (lf 32437673631771) (lf 103916399648939) (lf 139103322218701) (lf 95667175669776)) (node (lf 18144022437905) (lf 1745091) (lf 130307900154029) (lf 133051511095326))) (node (node (node (lf 110511187370119) (lf 16912449603) (lf 110511187370119) (lf 110511187370119)) (lf 96218878664843) (lf 53331750412361) (lf 3277077)) (node (lf 29138736029715) (lf 106114751733905) (lf 14430126230) (lf 3424599)) (node (lf 120407060603019) (lf 68723570860061) (lf 1585320401054597152) (lf 86871619387416)) (node (lf 88521357631641) (lf 1646665) (lf 202317723697232) (lf 835619))) (node (node (node (lf 86321394720907) (lf 131955757547606) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 132506252353741) (lf 3326245)) (node (lf 87421443301523) (lf 12550824083) (lf 121510733439179) (lf 3195235)) (node (lf 51131384569883) (lf 106115557073053) (lf 1612345298024710182) (lf 138548666662936)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 16309182643) (lf 123156980039726))) (node (node (node (lf 5301985311) (lf 835685) (lf 5301985311) (lf 5301985311)) (lf 131403519221927) (lf 133605092925651) (lf 3473723)) (node (lf 7895918115861830975622) (lf 12013854871) (lf 68725718605901) (lf 3252619)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 8781713157805590528170) (lf 138548935098396)) (node (lf 1859747) (lf 1679437) (lf 16980599003) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (lf 3825541159) (lf 1504246261309063238) (lf 3187075)) (node (lf 10134659219) (lf 106114751783085) (lf 1810645) (lf 3408201)) (node (lf 32437673615379) (lf 846779546229620890) (lf 139103053652125) (lf 13087408144)) (node (lf 53328528793617) (lf 116561924391106) (lf 1135039063399415980) (lf 12885426211))) (node (node (node (lf 900812294652502150) (lf 123159127523406) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204227498123) (lf 62128917192781) (lf 3490077)) (node (lf 86321931657363) (lf 8855234388183685070992) (lf 53332287348809) (lf 3359067)) (node (lf 102815008776331) (lf 95509714816837451367415836) (lf 15101296800) (lf 105563317338136)) (node (lf 88521357598865) (lf 1646791) (lf 16175194289) (lf 16107462768))) (node (node (node (lf 95118293082253) (lf 14630559834) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 123709085524113) (lf 3408175)) (node (lf 10671562903) (lf 8929061900174174208146) (lf 121510733373595) (lf 3391851)) (node (lf 88521223397525) (lf 139100905906333) (lf 16107765928) (lf 102265050841116)) (node (lf 7084274890716363292816) (lf 113813212455051) (lf 1990869) (lf 133052584837166))) (node (node (node (lf 114910844559501) (lf 16912449637) (lf 114910844559501) (lf 114910844559501)) (lf 130853696299178) (lf 120410953375891) (lf 3350935)) (node (lf 48932092846101) (lf 11946737814) (lf 68725987057693) (lf 3219847)) (node (lf 1288047087694594070) (lf 12953452704) (lf 1941613) (lf 102265185058846)) (node (lf 1417379) (lf 7315529805) (lf 16846315707) (lf 13087801408)))) (node (node (node (node (lf 13355786375) (lf 835651) (lf 13355786375) (lf 13355786375)) (lf 1384615) (lf 131405532717255) (lf 3350935)) (node (lf 10403111059) (lf 97318524493969) (lf 5973401683) (lf 3408207)) (node (lf 50031738740763) (lf 1126002723126591642) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 53328528777241) (lf 47834057990151) (lf 16175194347) (lf 13825761358))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 132505178595533) (lf 3440927)) (node (lf 954862087250813074) (lf 1466419) (lf 53332287234073) (lf 3539291)) (node (lf 120409073868939) (lf 139101174472891) (lf 1859683) (lf 117657945423896)) (node (lf 123705863954577) (lf 1646729) (lf 7718330451) (lf 16912769148))) (node (node (node (lf 918820095555379338) (lf 133055537627226) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686285) (lf 8855446076609772716176) (lf 3211569)) (node (lf 14429659287) (lf 4094107701) (lf 1126020867820175514) (lf 3244397)) (node (lf 121506840682645) (lf 9298010295745849426076) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 8265006124671490523280) (lf 129207314800843) (lf 1745077) (lf 13087752250))) (node (node (node (lf 936836693155217544) (lf 16912449638) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416622125) (lf 8043744303020015894674) (lf 3473729)) (node (lf 720660063086346376) (lf 35737953443865) (lf 123709890977949) (lf 3473789)) (node (lf 10738720922) (lf 680003) (lf 68727060930637) (lf 113260301500446)) (node (lf 1482925) (lf 14832738507) (lf 9298289549712696230074) (lf 123158187999296))))) (node (node (node (node (node (lf 1204359) (lf 133053792796736) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 14027432077) (lf 1711436585126035516)) (node (node (lf 3422724115) (lf 138554572243056) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 5973385299) (lf 3195205)) (node (lf 1269787) (lf 1414163272303001626) (lf 139103053766813) (lf 85771570872336)) (node (lf 18144022470673) (lf 1859779) (lf 132507057873069) (lf 10604036126))) (node (node (node (lf 9740205152083120300038) (lf 16107724912) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827831877675) (lf 130855776895174) (lf 3293449)) (node (lf 14161436819) (lf 106114751766673) (lf 12617969311018801217558) (lf 3293523)) (node (lf 102814874558611) (lf 68723839311931) (lf 1585320401323098192) (lf 133050571571216)) (node (lf 53328528744465) (lf 118211393151111) (lf 16040714415) (lf 15033172003))) (node (node (node (lf 13624500363) (lf 14362124374) (lf 13624500363) (lf 13624500363)) (lf 8633913991695749628042) (lf 132506252353743) (lf 3195173)) (node (lf 47830836387863) (lf 16308936883) (lf 1558296054712647706) (lf 3490145)) (node (lf 8043618171440365453450) (lf 139100906021021) (lf 893029) (lf 128653061865496)) (node (lf 106113677893777) (lf 58829979639883) (lf 16846315699) (lf 113261375242286))) (node (node (node (lf 5301854219) (lf 131956428636256) (lf 5301854219) (lf 5301854219)) (lf 3288719403) (lf 63228026183699) (lf 3211577)) (node (lf 118208171532423) (lf 12685058197) (lf 68725987057755) (lf 3482023)) (node (lf 6936696433977169445004) (lf 1441187618913386528) (lf 131407411962027) (lf 128653330300956)) (node (lf 1368227) (lf 8634004080183119200394) (lf 205616325640278) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 11745419399) (lf 8707854109071898132620) (lf 2056431)) (node (lf 3422773267) (lf 62126769446953) (lf 14832804051) (lf 3342661)) (node (lf 50029859676187) (lf 103916399648923) (lf 123709890863261) (lf 102264245534736)) (node (lf 35736342749209) (lf 1679561) (lf 139104396091565) (lf 138549069316126))) (node (node (node (lf 92919001391241) (lf 16913031292) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 62128917192783) (lf 3424537)) (node (lf 46730922074131) (lf 132504104607913) (lf 14430027926) (lf 3539287)) (node (lf 120409073885339) (lf 68723839311925) (lf 12986944727638820388896) (lf 10939990040)) (node (lf 88521357631633) (lf 5973352521) (lf 202317723697200) (lf 1335398))) (node (node (node (lf 95117487743115) (lf 133055269191766) (lf 95117487743115) (lf 95117487743115)) (lf 3288702989) (lf 123709085556881) (lf 3162407)) (node (lf 10268893331) (lf 16308986035) (lf 138003542139091) (lf 3342691)) (node (lf 85835946946058649289785356) (lf 139101174472877) (lf 1974473) (lf 86871887822876)) (node (lf 123705863905425) (lf 99740291233316286277107722) (lf 138005018468531) (lf 11677777966))) (node (node (node (lf 1187857) (lf 15704342629) (lf 1187857) (lf 1187857)) (lf 131403384971431) (lf 118211795902611) (lf 3506491)) (node (lf 1253401) (lf 11946737814) (lf 68725718605853) (lf 3342711)) (node (lf 8117414157133615890572) (lf 12953551024) (lf 9224444023324234301610) (lf 10603487262)) (node (lf 368675) (lf 5436448843) (lf 16980598971) (lf 133053390143546)))) (node (node (node (node (lf 873787397950750854) (lf 15033172035) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 114912858300615) (lf 3260675)) (node (lf 10403094675) (lf 97318524526737) (lf 14832803989) (lf 3162443)) (node (lf 50029859659795) (lf 1126003273486450858) (lf 9298167940976811344076) (lf 113259361976336)) (node (lf 53330676293663) (lf 1630279) (lf 1080994218401956012) (lf 12886237248))) (node (node (node (lf 1138699) (lf 13825253454) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 62128917192777) (lf 3522845)) (node (lf 117108257235091) (lf 8855301943827497320592) (lf 53332287348761) (lf 3391835)) (node (lf 120407194820747) (lf 106115557187765) (lf 123709823778976) (lf 10201096216)) (node (lf 106113677910169) (lf 13490512009) (lf 16174948529) (lf 16241279011))) (node (node (node (lf 112710479126669) (lf 14630568026) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 132505178546321) (lf 3457327)) (node (lf 118208171548823) (lf 1482805) (lf 1126020867820241098) (lf 3457387)) (node (lf 103914654638235) (lf 9298023808194401697964) (lf 1925227) (lf 105563585773596)) (node (lf 8264866511433774596240) (lf 129207314784459) (lf 1990837) (lf 138550143057966))) (node (node (node (lf 114910844559497) (lf 15704342630) (lf 114910844559497) (lf 114910844559497)) (lf 130853696299174) (lf 133605092909203) (lf 3375425)) (node (lf 84628054144109948558278664) (lf 1360022) (lf 123709890978005) (lf 3375485)) (node (lf 88521357615255) (lf 1597507) (lf 68727060930667) (lf 105563719991326)) (node (lf 1482915) (lf 5436448781) (lf 16846250203) (lf 113262583201856)))) (node (node (node (node (lf 11208417415) (lf 1597542) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 1071971074416656582) (lf 3482023)) (node (lf 12013723795) (lf 132503030849705) (lf 5973401671) (lf 3457359)) (node (lf 87421711769747) (lf 1548349) (lf 9298154428528259072156) (lf 9664503824)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 16175194319) (lf 14362001443))) (node (node (node (lf 11476770955) (lf 133054732320846) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 114912858316945) (lf 3473695)) (node (lf 954862087519248530) (lf 63225878437907) (lf 12691760790363645214744) (lf 3318163)) (node (lf 6862900449933387776138) (lf 103916399665309) (lf 106994141352965631956762658) (lf 119856968712216)) (node (lf 123708011454623) (lf 1663051) (lf 7718330419) (lf 102266258800686))) (node (node (node (lf 3154370577) (lf 138553095848026) (lf 3154370577) (lf 3154370577)) (lf 15906250925) (lf 1728595) (lf 3162419)) (node (lf 10671546515) (lf 3825639445) (lf 1126020317460381850) (lf 3285391)) (node (lf 103914654638221) (lf 9298023808193998979228) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 319523) (lf 120410416439435) (lf 138554707181748) (lf 113262180548666))) (node (node (node (lf 936845489248239752) (lf 131957099724906) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622121) (lf 8929188018558074372242) (lf 3506497)) (node (lf 87971199107220) (lf 1405154423310975000) (lf 139103053766869) (lf 3506557)) (node (lf 10738720918) (lf 811075) (lf 110016824868412175078228012) (lf 117658348077086)) (node (lf 98967590600866) (lf 15906480331) (lf 2072701) (lf 12885729344))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f32445c4730955 0x1f02446c71d050e 0x1c42447c2870522 0x223e447870d050a) (w 0x108a448c42f0829 0x1c82449c4270766 0x1c0c368489580be 0x225e38186388da3)) (q (w 0x1c0c33b48998cee 0x227608e81749137 0x1a0244fc43f0845 0x4743f246818c46) (w 0x228e38186529143 0x1fa2452c1970a59 0x1b02453c857023a 0x1c0c33448a9912e))) (q (q (w 0x21e421c87208cd3 0x1e2c21c87089157 0x1a3435f864a915b 0x22543c348af83e2) (w 0x194e44d86529163 0x109a459c3dd09ad 0xfec21248b5874e 0x22e638186e0916f)) (q (w 0x22ee21f84450729 0x190a45ec3d50729 0x1bb436e46438c46 0x15fe1c4857f0d12) (w 0xda245fc23904f1 0x2740be48c1850a 0x30417948c382fe 0x231e069817e918b)))) (q (q (q (w 0x23260cb81930e39 0x232e0f582d3002d 0x197a466c1bd02fd 0xb04322865f8de6) (w 0x3a40c048cf83e2 0x234e00d803491a3 0x84246ac3b3095d 0xa6413a48d78046)) (q (w 0x19da46dc22f11b3 0x6fc0bf48dd8cd2 0x1be437d86c291bf 0x238e06b817e91c3) (w 0x5a472c0d502f5 0x1b1a473c8110f42 0x23ae33f88e98d92 0x23be1b388ed8a56))) (q (q (w 0xdd234fc6e70d3d 0x114c29c48f1855e 0x1a8636486a091e7 0x19e247ac8a90a55) (w 0xd9c47bc6f90df6 0x4a4096801691f3 0x23f638186b491f7 0x188433748ff8d82)) (q (w 0x19ae37d866a9203 0x240435d49038c76 0x20543d280169203 0x241647e86f68f4b) (w 0x1ef63de882f002d 0x1e5e3fa8797002d 0x1ea63d48819002d 0x1e4e3ee8793002d))))) (q (q (q (q (w 0x7c431686df0c91 0x96c1ae40b38166 0xe52316c37106ea 0x14e428685090882) (w 0x14241ca46498a6a 0xf4426e49078a1a 0xd9a484c5ed0a06 0x187c32b48eb91d6)) (q (w 0x51400681428caf 0x51621d83948287 0x5409f490b8fee 0xe1426b490d8022) (w 0xaf4183490f8706 0x1ab637886ac9223 0x18e2355c7030d55 0x188c32d46399172))) (q (q (w 0x244e11682748cb7 0xe5248ac29506e5 0x1aac36045038a06 0x246637d86f8922f) (w 0x7fa310c6210c81 0x1bd43234641843a 0x5f248dc1f10cce 0x1e840ff491d826a)) (q (w 0x247e34283888f43 0x18760f8861d0c99 0x19361c482df115d 0x4c4457c0cd02f5) (w 0x248e2f786109243 0xce41b78253062d 0x79c2eb8640924b 0x249e2f7831a8c83)))) (q (q (q (w 0x12b2494c1390301 0x7ac17c492b88ea 0x4d40c0492d83ce 0xe041c284b0925f) (w 0x24ce2d386109263 0xdba49ac0e902fd 0x238429749378546 0x24e62f686108a5f)) (q (w 0x1a6a49dc13302f5 0x1bec35b493d8e06 0xe542268532927f 0x25062ec854f120e) (w 0x7fa4a1c3a30849 0x251612d82e90442 0xbc24a3c2a906e5 0xdd44a281e703d6))) (q (q (w 0x25260e8894586e2 0xb9c24b8165017d 0xb9e1c083aa82cb 0x14d424bc09502c9) (w 0x1224a5c1050206 0x50e1fe84f90286 0x252e0e8894b06e1 0x10924a6c3df09ad)) (q (w 0x1db21d5c5a70756 0x1d924a7c327064a 0x1fba4a8c7e9064a 0x1f5a4a9c76b064a) (w 0xbfa4aac7530666 0x1f1400b491b9236 0x24b400b49578f22 0x1e7400b492d9262)))))) (q (q (q (q (q (w 0xb8c05f479d901a 0x256611b827485c7 0x8424adc46f0959 0x171c16a495d83ce) (w 0xa6c13b495f85ca 0x178442749618416 0x4343b249638bca 0xc5a4b2c7e90f0e)) (q (w 0xbca4b3c3370586 0x187c3724969859a 0x21ac277885292d7 0x10142cd496d8ec6) (w 0xe441c9845c92df 0x1c0e38186d292e3 0x25ce19682290611 0x157c2d788b90da5))) (q (q (w 0x25d61d384248da7 0x25de06b81ad02f5 0x5ea4bcc8f706c9 0x38400b497b823e) (w 0x8ac13a497d81ce 0x2606379861292ff 0x260e0f880030c8a 0x184e30a86130005)) (q (w 0x1b8a30ac3b305cd 0x8421249859232 0x109c30a8422930f 0x262612982448c2b) (w 0xdba46ec8dd0611 0x2636157898b86ba 0x19c24c7c4430729 0x15d430346238c46)))) (q (q (q (w 0x150e0f685428ce3 0x15ca4c8c6690ded 0x109a4c9c043008a 0x22e434d499587ba) (w 0x187e30f867c8d37 0x1b9245cc23904e9 0x13fc281461f8c3e 0x1c72281c4d709ff)) (q (w 0x265e3c186e580be 0x19b44ccc6e70dad 0x95412d82749337 0x267e10c8274933b) (w 0x266e2b0899b0611 0xc1236ac6fb0da9 0xe1426f49a18c46 0x1bcc35249a38706))) (q (q (w 0x1bcc34b46a58d0a 0xe241e586850d2f 0x269622385328797 0x269e3e982830e49) (w 0x269a4d4c265050a 0x15dc30349a7911e 0x26b61d184ae9357 0x123c2998417095d)) (q (w 0x26be4d684ad072a 0x26c62f9847309bd 0x242a4d9c5770b61 0x242e3fb87f50882) (w 0xe524dac3a30729 0x13dc29949b789f2 0x26ee19687569373 0x107a4dec0230841))))) (q (q (q (q (w 0x10c13a49bf8746 0x270e1e883949383 0x18424e2c1330301 0xe9c25849c78b3e) (w 0x272e22385b89393 0xe524e6c2290fb1 0x13dc4db49cf891e 0x27462678610936f)) (q (w 0xade15c81f9056d 0xae625584cd0841 0x512266c0450845 0x169c21341458882) (w 0x1ce439780168883 0x274e20d84aa8e5f 0x189631286f70c0d 0xe2400189810d09))) (q (q (w 0x260617083708d0b 0x14d24eac5a50a81 0x5a4ebc4ad091e 0x114c1ca41f383e6) (w 0x276609b817c88a7 0x14d24edc2cf05f1 0xc724eec5390806 0x278630789df859e)) (q (w 0x8460fd821105e1 0xdc24f1c3390635 0x1d7a4f2c37504b6 0x5f24f3c8430226) (w 0xba41af49e9837a 0x23ac29449eb8c16 0x146c1c9851c91d7 0x147621c852c8a37)))) (q (q (q (w 0x12b24f6c6c90dd1 0x125426d49ef88e6 0x6e449049f188e2 0x100c205807e93e7) (w 0x38c075801693eb 0x137c1fe84da93ef 0x28c187813e93f3 0x27f6063817493f7)) (q (w 0x27fe2fa82cf0ba1 0x18ea500c2c505e5 0xf243424a038df6 0x240c18443c18782) (w 0x281608689fd0793 0x136c26b804507cd 0x14d40e4845a940f 0x28261c983910a66))) (q (q (w 0xc62505c4090b31 0x189435a4a0d8272 0x15dc2ae4625898a 0x741db8034941f) (w 0x284e0e183709423 0x227435bca030d6d 0x114a501c11d0992 0x43c2644453889a)) (q (w 0x1b9c35c4a15878e 0xf1c2b184c50dae 0xb9417483168daf 0x285e454852c8dcf) (w 0x184250cc10d02e9 0x139c2644a1b8bea 0x267e4cf8278943b 0xefc2114a1f8b4e))))))) (q (q (q (q (q (q (w 0x131c47f85289443 0xf4c2c485689447 0x289e0da817e944b 0x16b2363c9ed0d8d) (w 0x4940be49ed886e 0x1c32515c1af1453 0x285c0ba4a2d80c2 0x28be21785ac942f)) (q (w 0x6743b981210ea5 0x8f44ef4a318322 0x8644ae49df8be2 0x28d62f287c89467) (w 0xe2251bc1910e61 0x17c4308468f8d1e 0x184251dc5a31473 0x23dc3034a3d8b46))) (q (q (w 0x29062238422947f 0x181a521c1cf0a71 0x1efc19683071322 0xaf40518017027a) (w 0x1f1447d8753020e 0x22a40ba48fb8f22 0x1dcc0c1817c9153 0x291e1968752948b)) (q (w 0x292625580210959 0x292e3e485e50f9d 0x5fa526c32d060d 0xc5c3df4a4f8376) (w 0xdba528c31f065a 0xea42554a53855e 0x2043864a559492 0x16c4038818304f6)))) (q (q (q (w 0x168c3e3842f0a56 0x1bec36186e30c22 0x1f5c2f886010df2 0x8c01082f680e3) (w 0x10142ba80708dc7 0x139c2c287d3081a 0x17541ca85890fae 0x10bc2d840718f8a)) (q (w 0x1c429987cc881b 0x1f141ca8409080a 0x7c4ae40718baa 0x1f2a2c4c2f105e6) (w 0xffc2f8807109ae 0x1f142ea83950812 0x1be632082f080e3 0x14aa52bc0710b9a))) (q (q (w 0x65c2638a5991fe 0x163452b4a5b823a 0x295e24883948b1b 0x1c603887c50b1a) (w 0x18422c6c31b0f7d 0x11cc51a4a5d8b3a 0x298605082f294bf 0x6a43b988e30e61)) (q (w 0xe22531c183032e 0x261430046898d12 0x108a533c5ad14cb 0x10a45104a6987c2) (w 0x1f142d18a5494d7 0x14aa536c5f10c22 0x28dc3b94a6f8d82 0x5c4be80d1146f))))) (q (q (q (q (w 0xc2a4bec7c50f22 0xa403e4a71823a 0x6fc4aa87c094e7 0x14cc29c850f12ab) (w 0x14d40d9895494eb 0x28d24aaca750806 0x1552536c7cf14da 0x4742644a75843a)) (q (w 0x1a36346838894ef 0x28e253cc1bf13b9 0x1a941c44a7b8b3a 0x1aee36486ba8d4b) (w 0x1ad253ec13d09bd 0x3540bf46b59136 0x29fe08381809137 0x29b2540c9910c09))) (q (q (w 0xfec2994a838b92 0x15c4543c3fd150b 0xe5454180710be2 0x1f145368a4b08da) (w 0x27dc11a86f880e3 0x1e463e2879105e6 0x29b452580710b9a 0x150e1c3854280e3)) (q (w 0xb8a469c21b11a5 0x7b42a042e38132 0xb560f582d48a83 0x120223ec38508f9) (w 0x7a411f4481870a 0x9060f48240847f 0x90a122c1e90489 0xe0c1f2424383d2)))) (q (q (q (w 0x11ee1c2847a87cb 0x120a23fc38508fd 0xe041d44483870a 0x91e0f482468753) (w 0xf9a1f4c38307d1 0xe0c1f543e78706 0x257e0f5895e87d7 0x26224d3c361134d)) (q (w 0x7b44ea498983d2 0x235e0f388d693ab 0xf3a1d0c3790741 0xdec1e643cf86f6) (w 0xb060f182c0879b 0x1602103c1df040d 0xdf423445818a8e 0x8260ef820888d3))) (q (q (w 0x14fa1cfc379073d 0x3444ad453f83ca 0x2a0e2d3895893ef 0x236a544c5a7113d) (w 0x17cc4f848db8b42 0x78e0f188ce93e3 0x2822108c1f70421 0x143c0a148cf8a16)) (q (w 0xeae00883aa8287 0x26ba1e0c37b0781 0x63444e49af9262 0x186630c80029413) (w 0xa30dc61b0005 0x18ac04940038c2e 0x185e32281f08127 0x7c2315c64703e1)))))) (q (q (q (q (q (w 0x1a1c1c441f18c96 0xe2634583888c8b 0x179a1d8c6950761 0x1bec31945e78dde) (w 0x18be378862e8c67 0x18d2049c6f10125 0x1a0c31846358d92 0x18de34186368c63)) (q (w 0x193a323c6f30d21 0x1bd4366464b8de6 0x198637a86608c9f 0x1912315c6f50c55) (w 0x1bb434446458dea 0xe36f80028d07 0x189a1c4c6df0711 0x1afc31446278d7e))) (q (q (w 0x1a1e35f86a68c53 0x1a3230cc6bf0c31 0x19d433946898d7e 0x186e33a861a8ce7) (w 0x5a0f3c1e7002d 0x7b400b41f783ee 0x7a60f4801683db 0x5a0f5c1eb002d)) (q (w 0x1e6400b41f583ea 0x1a2e3d580168ceb 0x5a346c771002d 0x1ee400b46918f5e) (w 0x1a9e3da80168d2b 0x5a35fc751002d 0x1c2c00b46c98f62 0x2600481fe802f)))) (q (q (q (w 0x7fa007c00f03fd 0x1e6c0ff40138026 0x15141bf853e83ff 0x1b361c385408a7f) (w 0x19d20f6c38703d9 0x206c345467586ee 0x1b7e2cf8a408d17 0x1a32376c5f71165)) (q (w 0x207c348468d8ef6 0x1a5641586948d23 0x1afa353c8270d4d 0x208c36446bf8eb6) (w 0x5e38a80168d93 0xeaa0a1c40b0285 0x61450243ab800a 0x1bc60898a4c8ddf))) (q (q (w 0x1f14379c5d50729 0x1bee2f486108deb 0x2572385c9910c05 0x240f547518036) (w 0xf542114771801e 0x131c08987528f33 0x16e23cdc4e10a1e 0x10ec2d447ab8812)) (q (w 0xb3c3df47af889a 0x1c0431186f10f63 0xaf42e987d70f96 0x1c43e285410ba2) (w 0x181419687b08f6b 0x138428787530f6a 0x15042e885d30fae 0x1ec637a80710f8a))))) (q (q (q (q (w 0x14cc21d8a551469 0x1f143e787b10f6b 0x1a1c33247b18dea 0x179424482c108d2) (w 0xb6c04388fd0f36 0x18dc31181510de2 0xcb430287010dee 0x138428787530226)) (q (w 0x27743da81830f96 0x1bd43e785bb0f8a 0x17d43df85d30fae 0x291c30240878f62) (w 0x90a16dc4e10a1e 0x29e41af44898086 0x278418c877304aa 0x19963a98107021e))) (q (q (w 0x294418c80430281 0x1bdc302831f12aa 0x199633284c711fa 0x1a1e18c82550485) (w 0x3405287b1863a 0x14cc3d786108f6b 0x1f2c3da86648f5f 0x1d4c27087d708be)) (q (w 0x1e6a332c6110a1e 0x1efc16d86f711fa 0x1f5c22f87cb0cca 0xc0e181856085b7) (w 0x19961b3861f0b61 0x175c2e982db0f5d 0x17342e280710dea 0xf544ab4071810e)))) (q (q (q (w 0x21e2128423074e 0x13e42f98a8509ad 0x1bd403887cf14be 0xb6e1e8842280e3) (w 0x132237ac4910ba1 0x2414264479b9442 0xcb427781130c0e 0xe741cc86848f5f)) (q (w 0x1ed6090817c873b 0x1ee607280df03d9 0x206e193861f06cd 0x28b2459c4ef1429) (w 0x14f42e849558392 0x237e06a88de940b 0x5fa50ac9850c05 0x186c3544a2d81ce))) (q (q (w 0x1c0a34a4188d2 0xaf422f8a04948f 0xb4406f82f2940b 0x294615e82f2949b) (w 0x255a52fc33d0c19 0xbc2542c0e301d6 0xad42e68a8b8432 0x2782546c37513ca)) (q (w 0x135a343c2cf0d0e 0x17cc299847307f6 0xc7c1b94a8f89f2 0x24643024a9184f6) (w 0xf0623383c09527 0x181254ac905098d 0xf1c3124a9791ee 0x1adc26346258aee)))))))) (q (q (q (q (q (q (q (w 0x1f542f087ce9533 0x181254ec0711537 0xcb40898a95952a 0x2a861738424953f) (w 0x22641b24aa3800a 0x1a6c20a4aa582ea 0x23e4302469b8b5a 0x2a9e0ba877291f3)) (q (w 0x15cc554c2590b35 0xaf44624aab8ad2 0x2abe072817e955b 0x136c04e804512ad) (w 0x255e2568a4909ae 0x2a7a471c1b911c5 0x96c15a4a9f89de 0x180a558c37506e2))) (q (q (w 0x15dc2d64ab39232 0x170454086f0956b 0x41c26d4ab789de 0x2aae1ee8aaa9573) (w 0x131a55dc45f0959 0x298255ec10f09de 0x2b062408abf814e 0x2f2561c2e90c19)) (q (w 0x25e0b7816b012e 0x1602562c3fd0ad1 0x23aa2c0c55d049a 0x1a942344ac78346) (w 0x144c28a83948d4b 0x14562bb86008a27 0x13141cb845f0955 0x12ac05084809593)))) (q (q (q (w 0x117c2634acb895e 0x1842567c107159b 0x3742574ad18bf2 0xfcc1f8841495a7) (w 0x2b56159837487e7 0xec1e74ad7838e 0x36c51b43cf882a 0x15724bec97d01ce)) (q (w 0x255a1f8c3f907e2 0x18424abc5f308e6 0x4b42904a378bee 0xf8c1c783911362) (w 0x26c256cc47314da 0xb8c0804adb825a 0x27864f08a1a85c7 0x5d256ec33d0635))) (q (q (w 0x4ac18d48f591ea 0xbca570c23d15bf 0x25543b94ae38146 0x40c24b810492ab) (w 0x15f42d6449786e2 0xe441d98aca95cb 0x2941f384dc95cf 0x2ba6503847f001a)) (q (w 0x2fa575c2cf05e1 0x2560818105012a 0x14aa54cca9902e9 0x14041ca4aed89ea) (w 0x102455445018a0a 0x247a554c5690ae6 0x12ba1e7c3cf0d2e 0x6bc0be43a5874a))))) (q (q (q (q (w 0x14ac47086068d2f 0x1d4a577c4f5065a 0x153c1ca4af18d2e 0x13c4259852695e7) (w 0x2bd619383648a4f 0xd9a57bc12909b5 0xd143064af9864e 0x2b3c0c04afb8b16)) (q (w 0x2242567c0e9095a 0x130c57ec4ab072e 0x246430044c388be 0xba42ef4aff8d86) (w 0x2c0e47e8ace9603 0x40a582c18302fd 0xe4454e4b07805e 0x206e40d85b29613))) (q (q (w 0x2c2e2aa81fb0bbd 0x2a9a1e0c4610781 0x1842230c0c101d2 0x60c03e4aa78bd6) (w 0x2c3e1da84aa961b 0xdd43e04a6d94da 0x14ac13d818314c6 0x24fc4b586c30b66)) (q (w 0x1e444f04b118d72 0x2c0c5374791859e 0x4743b98a4514df 0x131c08387910f7e) (w 0x10bc536845f1622 0x139c51c859d0fa6 0x1f3c51a8a9b0fae 0x25e64bc86048f23)))) (q (q (q (w 0x11cc56c8a850959 0x1e443e58a4b12ae 0x2a6c2e98a9b0f9a 0x29b62d486108f23) (w 0x23f426284c30991 0x15dc2d686e1127a 0x130e27383c7085e 0xbcc17880eb12b9)) (q (w 0x15442a78a550b9a 0x10443e284c30fa6 0x292c3eb87d11536 0x1e443e68a9b0ba6) (w 0x10241ff84d68987 0x2b661da8a548f23 0x2c4625584110f8a 0x2c42589c4030729))) (q (q (w 0xb3c18c4b1188e6 0x2a6c5888a4a962b 0x2ad2261c4c30f96 0x3a44aa4ab5885e) (w 0x14cc25785390a3e 0x130458485e50f92 0x1f3c1dc83b5071e 0x130654d84c300e2)) (q (w 0x13043e5888b1469 0x130c03887cf076a 0xce41b744c19536 0x255616785888987) (w 0x130654d85d30981 0x4740898af10ee5 0x25f40bf4af1820e 0x6443b98a451462)))))) (q (q (q (q (q (w 0x96411f497d8306 0xa4c315865c847f 0x18ae2a8895c8527 0x1bb232ec5d90729) (w 0x28da518c4950922 0xf742114a458b46 0x2c5e04f83189623 0x137258cc6c70b61)) (q (w 0xe8c5654b1b8a02 0x168c5344b1d8722 0x2c7e0eb837494d3 0x1462054c0b70151) (w 0xa3c30e40b78722 0xb640f14b218516 0x2c961da84249647 0x1d4c593c1c706e1))) (q (q (w 0x1efc193832d0f82 0x2bfa3a9c31f0bea 0x2572594c7d10aee 0xbdc08183a7005e) (w 0x1cc40c180dd095e 0x190c44e4b2b92fa 0x2ca2597c701165b 0x96c3204b318be2)) (q (w 0x3741ba837105ee 0x25f453187310f82 0x2aec2634b338306 0x1bdc32188fd08c2) (w 0x1d4c57886070e02 0x2ccc29584390e1a 0x17d43df85e50f92 0x1f442bb85f30f96)))) (q (q (q (w 0x1f5c3e98b310be2 0x168c59444618f9e 0x1f4c26087c70c22 0x1f3454d84610fae) (w 0x2ca609e89de8ea7 0x11dc598c0e30959 0x37454684ac9667 0x298c59587310f82)) (q (w 0x1802398c18312fa 0x3a43df8773165e 0x1f0625689ff0182 0x12a44bec2cf05e5) (w 0xefc57884210f7e 0x1f0422f84c5098e 0x174447d89b08f7f 0x222c23983a7083a))) (q (q (w 0x1bdc47e87bf0f96 0x10a421c870d0c02 0x15dc30887310a56 0x1f2451e87d10a82) (w 0x1f3c3e987c50bca 0x1f1c3eb84610ea6 0x174c54d87cd0982 0xf4c44f44619536)) (q (w 0x1c361ff84228a83 0x21a398c43d131d 0x2ccc2ea8af3087a 0x2a6c230859f0f8a) (w 0x26fa043c4c10f8e 0x11dc25644618886 0x21e0438a4a8ea7 0xa26144828d03c5))))) (q (q (q (q (w 0x2c92146c2d30639 0x273a169c4430b3e 0x1b1c296444387fa 0x2a6c27089568f7f) (w 0x21c3eb84e70f96 0x11e457b40878f9a 0x21c52547c18be6 0x16ca043ca9b0ba6)) (q (w 0x232c18c47cd8d8e 0x1f4e06f817a8fa3 0x51421283a31495 0x1f1426087c71612) (w 0x1f2244fc087153a 0x23ee2dd85e3163a 0x18424abc9010611 0x280c2c6498f8be6))) (q (q (w 0x2a1421083bf008e 0x1f241d189ad0182 0x14e40c187cb0bca 0x514038853309c2) (w 0x5843b987c51612 0x14cc28f81b302b2 0x2a6c038838f0a72 0x1f140438b09028a)) (q (w 0x1f1c44f87cf0c1e 0xe8c255458d8982 0x28d43e5c4730ee7 0x1f3c2c68a9b00e2) (w 0x163626087c7010e 0x241a3e7c2bd05e1 0x5143ea853311f6 0x1f1426087c71612)))) (q (q (q (w 0x16342e980870b1a 0x227c27d8532913f 0x21c58481450b1a 0x21e3e284c10f8e) (w 0x1b62260c4950729 0x2c6428e458d8d42 0x44c26347c58872 0x7c05081e68f8f)) (q (w 0x23ee0738180913f 0xc6a1d3c3a7095d 0x22405949bf846e 0x93c07a848b05be) (w 0x54c0a884c7042e 0x18dc47e836506ce 0xc9436586c10d02 0xfdc245864c8113))) (q (q (w 0x54c0a88217049e 0x3d602181e88167 0x54e27388ed15f1 0x9d2127c32d0c0d) (w 0x2be216fc309044a 0x8f418e43f7947e 0x193630f89b28917 0x273e08a81190c35)) (q (w 0x28d619388dd15f1 0x28f608b811b0c31 0x28fe287850b0729 0xbec1b24a4b8a66) (w 0xb8418e4a638642 0xd1c3064a858636 0x2a6e1528274951b 0x2a760d5828302a5))))))) (q (q (q (q (q (q (w 0x9e2578c09103c5 0x135a4c4c2771312 0x183257bc4dd014a 0x6cc0be4b098bde) (w 0xfa2592c1231633 0x23fc2624b2b87f6 0xf9259ac529165f 0x2cde2b9856b07fe)) (q (w 0xdd259cc4490a6d 0xd241b84b3b855a 0x20410f8a10967b 0x6ec1ba4a1180fa) (w 0xc6c0518316967f 0x2d0e12d85b89683 0x26aa281c5ed0a05 0x264619689731322))) (q (q (w 0x2d162f684ff09b5 0x26aa5a3c5f30ba1 0x12ba297c4390a5e 0x18425a4c4ab113e) (w 0x17ec53e4b4b8bf6 0x2d361d1842694fb 0xc725a7c8dd06cd 0x27c0f54b5185da)) (q (w 0x13742478b1296a7 0x2cac2124b1389be 0x10c4c44b2b8882 0x38449d4b5584f2) (w 0x2d5e23985d09277 0x1936148864d15f1 0x9e25acc5a104e9 0x11025adc1e903ce)))) (q (q (q (w 0x1cfa5aec3810706 0x28ec4324b5f8352 0x2d8e070817e96c3 0x2d96192819f06cd) (w 0x15a25b3c4090b35 0x5ea11fc573047e 0x384397417b81c2 0xecc5894b698e7a)) (q (w 0xbca5b5c4270846 0xbdc4ae81fb05aa 0x814101898296db 0x260e27a8990840b) (w 0x15ba5b7c2870e1d 0x168c5684b718aea 0x2dd650a85ae96e7 0x2a9a5bbc40308b9))) (q (q (w 0x194c1344b798b46 0x2dee1da84ae8ca7 0x6ec5bec0630e39 0x2e063058b0096ff) (w 0xf5c26e84090ae1 0x9842cd4b838bee 0x2e1e46a8942970b 0x13725c4c28315f1)) (q (w 0x2e2e2f681250a0e 0x2e3607280df11cd 0x2dc62d8822516e1 0x29f423f848f09b9) (w 0x2e465c68180971f 0x9a418282010f9d 0x2d4a3e7c65b0c46 0x2e4e17b82f101ca))))) (q (q (q (q (w 0x262a5cac48f08fd 0x7ec5cbc1f90432 0xbcc17880e512ba 0x14e428581449733) (w 0x164e2c9860c9737 0x180a5cec3b505cd 0x2ac0a84b9f8aee 0xffc2b940ab8222)) (q (w 0x1843c541118ad6 0x1843ba4ba18e4a 0x2e963ef8ba38e1e 0x2e9e031806d0e11) (w 0x2ea63be805f0e2d 0x1b43c14bab974e 0x2ebe1998762975b 0x1ff43bb81950e21))) (q (q (w 0x2ece2f287869763 0x4343ae4bb58efe 0x1da25dbc7df0efa 0x2ee63f6878b021a) (w 0x21a5ddc4f50a51 0x1b43bb4bbd9756 0xa844034bbf8fee 0x17bc52f4bc18e4e)) (q (w 0x3c004869494bf 0xa6c14a80089787 0xa6c14a8bc2978b 0xa6c14a8770978f) (w 0x2f2e12a82449793 0x2f3600780090f25 0x2f3e09c85fb0639 0x9ca457c133115d)))) (q (q (q (w 0x3c00481e903ce 0x4c5e64bd183fe 0x2f4e09a831a979b 0x26745e8c01317a1) (w 0x1344247848097ab 0x24007868c97af 0x4c3cb4bd98026 0x23625edc009001e)) (q (w 0x36417c48d98b42 0x169413a4bdd841e 0x2f862d0827297bf 0x11f25f1c99d0635) (w 0xb407e4be5891e 0x9e4117898897cf 0x2f8e1158be297d3 0x20f25f5c5fb09b9))) (q (q (w 0x1db25f6c4310872 0x5fa5f7c4e709d2 0x169c13a4bf18372 0x2fd603187de97e7) (w 0x10525fbc5710b51 0x47c0bd4bf9878e 0x5ee098817a97f7 0xf9a5fec023095d)) (q (w 0x24b21f3c4df13f2 0x83c17c4bff81d2 0x16942fc8b369803 0x300e2378394966f) (w 0x217a602c16d03b9 0x2fbe5f7876109ea 0x147a603c59d0d99 0x7fa604c53513ba)))))) (q (q (q (q (q (w 0x8e459b4c0b8536 0x22fe2d288be966f 0x30361c783910a3d 0x14d24b6cbef12d9) (w 0x15dc3c44bef981a 0x113c22a8394981f 0x304600f8276889f 0x304e14f829917b1)) (q (w 0x100c48384ff0a31 0x150a28cc4950a26 0x15b62b7856d0be2 0x30562ef839114e9) (w 0x2f6260bc42f0a55 0x150a60cc2ab0562 0xc407e45cb8b96 0x307619e836e9837))) (q (q (w 0x1832561c5831585 0x17843c345198a32 0x3086022813e983f 0x14ca611c5e10f19) (w 0x307c3c64c2588a6 0x30a62f2877e984f 0xe52615c3c70991 0x1c1d4445788ae)) (q (w 0xc22616c4811596 0xe611486690072 0x1e02617c2290abd 0x1140a44c3189ce) (w 0x30ce22484228293 0xd661ac81fd06b5 0x15521adc60f1541 0x8c5a44aa18b3e)))) (q (q (q (w 0x30d614d83749693 0x277429a83b90981 0x29c16a4c378a72 0x2d62053c2e50b9a) (w 0x30e61dc85550b6e 0x116e1c8839308b5 0x20c261dc3c71105 0xbc261ec73b096e)) (q (w 0x29c1794c3f85ca 0x239a621c4ad1883 0x2b642554c45925a 0x219425b874695b3) (w 0xa541a7836e988f 0xbc404f82d49893 0x8941384c4b85ee 0x2a9e2d28aa6989b))) (q (q (w 0x2f625f8c0d517e1 0x9d2627c34d0692 0xaa45ec4c518476 0xc441784c53855e) (w 0x4c46224c559896 0x315e07488d1026a 0x31665ce8c390849 0x316e1c783e91125)) (q (w 0x2d4a62ec0df12d1 0x317e18c831b046e 0x318627084db12d9 0x232438481ab0f05) (w 0x318e2ee83949193 0x2a4a632c4fd0a69 0x10bc2964c67865a 0xc940d188ee98d3))))) (q (q (q (q (w 0x27561c389d491df 0x2e0244fc385113d 0x2945eb4b81892a 0x2e360748b8c97af) (w 0x2cf2464c8c91761 0xe142214bb18386 0x30ce2d38c328887 0x2b825abc5f316ad)) (q (w 0x17ac57d4ae18bf2 0xa362fa828c95f7 0x289a3b8c0130ee1 0x17ac56140d381a6) (w 0x30060758c009587 0x31425c8c8d11721 0x243c5034c518b4a 0x2aae2fb8aaa940f))) (q (q (w 0x1a92343c5f50d0d 0x268c58946a586fa 0x8160ef82049627 0x3162574c90f15d1) (w 0x11c1f24c598b4e 0x1182635c5690ad6 0x7fc3b844618b3e 0x2b762f78adc8ee3)) (q (w 0x2ada555c5a31555 0x287c62c4ab7865a 0x226089808898b3 0xfa22cbc2590b2d) (w 0xbda636c04509aa 0x1c09f4c6f841e 0x17943f4413f800a 0x31ce199897898e3)))) (q (q (q (w 0x5fa5e5cbcb04e1 0x145234c75803e 0x31de1ee8b6a948f 0x31e627a88e90a51) (w 0x1eba63dc34b06dd 0x82c5e84c7d878e 0x2bbc4284c7f84ee 0x2572640c75f108a)) (q (w 0x3154641c2d5000e 0xea42574c8585c2 0x322648c89aa990f 0x47c3e94c8b8d86) (w 0x2cac62d82e6991b 0x32460238614991f 0x324e00781ff03cd 0x1d5a64ac45f0ba1))) (q (q (w 0x74c3844c97833a 0x10bc2198c998f06 0x28a60d88a289937 0x312a64ec0550101) (w 0x6c459e4c9f8432 0x2e4c10781e69943 0x37c0728b5a9947 0x1c742198834994b)) (q (w 0x32a66278370994f 0x166e2b581110b35 0x32ae007801316b5 0xa5414d81ff178a) (w 0x3c0098690995b 0x32be14d8295178a 0x1852571c0df15c5 0x602658c00507c2))))))))) (q (q (q (q (q (q (q (q (w 0x2d746518ca515c6 0x32d62bb87c49967 0x2c4738b8d1261 0x32e61e384ca996f) (w 0x202265dc3c70ac5 0x8ac46c4cbd89ce 0x33064828604997f 0xef401a4cc3957a)) (q (w 0x331e15484c2998b 0x7f44b384890631 0x25741774cc9866e 0xbca177c007013a) (w 0x17d418b4ccb81ba 0x333e2c7860c999b 0x33464aa821915d5 0x24007801303d9))) (q (q (w 0x3356161877099a7 0x3c66bc01303cd 0xa542614cd983fe 0x337624885de99b7) (w 0xcdc4b3826b06dd 0x337e14d836e92cf 0x2d0418d80450281 0x338e24a8b0a99c3)) (q (w 0x2f7a672c8930aa9 0x8c2124bdf8472 0x33a62398a4899cf 0x42608581090c35) (w 0x13d4085cc8b182d 0x316062861a99d7 0x26164d589851365 0x335254dc5a11535)))) (q (q (q (w 0x33b618e831b0686 0x33be19f82c30629 0x3352678c5430ae1 0x3332679c2a7055a) (w 0x2bfc60b4ccd859e 0x2bac00f82f299eb 0x33541794cf7859e 0x33ee00f820d19f3)) (q (w 0x9da67ec5f90ad5 0x13546704cff841e 0xb3c16185de99c3 0x33be0958cee9a03) (w 0xb3418a809d05e5 0x34162d285729a07 0x1c22683c0dd0e59 0x82c13b4d09850e))) (q (q (w 0x343607182f29a17 0x2f62687c30d06dd 0xbc419c8337043a 0x344e1678c269a23) (w 0x87c24b4d119a22 0x7460e883750a6a 0x125e2ef84911491 0xd062f783410631)) (q (w 0x345602180471361 0x2da624d80e716d1 0x345e06f80e50e5d 0x2400780130e5d) (w 0x346e1158b409a33 0x3476009800903d1 0x4c00780090f39 0x34862f086909a3f))))) (q (q (q (q (w 0x178442b4d238d2a 0x349e08687609a4b 0xbc2694c5ef062d 0xaa40ff8d2b83ce) (w 0x1dc4009800f0012 0xdbc1548a530bb6 0x4c0048d2a94a7 0x34b60ff800f0ee2)) (q (w 0x294e529834b069e 0x294a697c10d0ecd 0x8a44cd4a538aa2 0x2fd65fa870e9337) (w 0x34c641a83c710a5 0x2204699c5e110ed 0x349e08e8d269a6b 0x34a269bc3c71405))) (q (q (w 0x16840434d29867a 0x4c00487a89a73 0x6743824d3b801e 0x2c5a44d3d8342) (w 0x44c08e874e9693 0x6340c8871c9a7f 0x350e00780169a83 0x3c00980090d21)) (q (w 0x351e1a583709a8b 0x1dd25e1c0131785 0x1e226a4c70f00be 0x8a46a5c72300be) (w 0xed44454d4d84d2 0x27e44d184c11a9f 0x354623985f309b6 0x20d24cfc239133d)))) (q (q (q (w 0xa141b34d5396fa 0x26a444788049aab 0x26a62bb8c2e911f 0x355e3a2818f0f0d) (w 0x330e19984ef1985 0x90e4ea85670485 0x13226acc2a706e5 0x168c5884d5b92ae)) (q (w 0x1c6402f877e9623 0x1a226afc7c91abb 0x4844734d6189e2 0x10d45724d6382fa) (w 0x35965c6817e95cb 0x359e27984f10d1d 0x15ca50aca150b59 0x13cc6b04d6987c6))) (q (q (w 0x35ae06c82f69ac3 0x6613480190411 0xf2a104c06d0efd 0x139c27984f1085e) (w 0x25ac4d589b313da 0xd9c33c867d1232 0xefc53b43cb8aee 0x185c32580189adb)) (q (w 0x15fe1fc857e8033 0x192e1688a610ba1 0x1dfa530c4e70a55 0x2acc33c4d6f823a) (w 0x35c61ef84229567 0x16e26b9c1190c25 0x47450e4d7588b2 0x35de1df83dd1086)))))) (q (q (q (q (q (w 0x15ba6bcc5a50c21 0x14e21ebc58507ae 0x142c2274d7b8892 0x1d7c6bec5390a6a) (w 0x64c0c488450e32 0x35fe4088183032e 0x2c660838b1913cd 0x11f2066c0cd12f5)) (q (w 0x13224bdc5d10dea 0x2a526c0c6070ab2 0xd343d04a9588be 0x21345cf884a9b07) (w 0xdd26c2c5a10b4a 0x16843084d878386 0x362e31182de9b13 0x2ec414d82950f41))) (q (q (w 0xd246c14d879b0e 0x298621c8a609b07 0x14e26c6c4051621 0x19344254d8f889e) (w 0x169c2d2884d17da 0x2a041834d918b42 0xcb408684f51503 0x47427388f49b27)) (q (w 0xb7e33482de9b2b 0x24ca6cbcd8b0d95 0x5142994d998bd2 0x367627487c69b37) (w 0x23ba6cfc10d060d 0x2ddc2114da189d2 0xd3c3d04b779126 0x369603688309b47)))) (q (q (q (w 0x1c640de84590a71 0x369e1428283109a 0x71c6d4c05f0e31 0x35dc5b54dab8ebe) (w 0x204403688310b46 0x35de08e8843020e 0x21326b9c1151ae5 0x272e2ba85771396)) (q (w 0x1cc26d6c4e70c09 0xd2c6d14daf8bb2 0x1a403286189b47 0x36ce2ce85b89b63) (w 0x14de0de84590a6d 0x14d26dac0630e31 0x241c29a4db78366 0x36d66da88309b73))) (q (q (w 0x2daa6ddc4e71525 0x23926dec5730086 0x210c3af8125035a 0xc22472c4e709ea) (w 0x19a447e89191b02 0x14aa6c0c6770cf2 0x1af43658a7714d6 0x360457c827b1b16)) (q (w 0x212c42184e7023a 0xc9c3088a390be6 0x21140cb87e110a2 0x36ec33c4dbf8b4e) (w 0x370e1e38a769b83 0x28e46c5884b0d7a 0x212a6e2c7e1023a 0x16842d2884d0216))))) (q (q (q (q (w 0x370457c827b1b8a 0x1f84428832709ce 0x36fc4188845032e 0x10bc2bb8a149b8f) (w 0x16842d2884d1096 0x371c42185f30c22 0x21143f08851064e 0x12fa50acdbf1062)) (q (w 0x1dfa358c6450d62 0x23f453b4a15942a 0x108c30383bf0dee 0x1c6422585b90aea) (w 0x370457c8b8904f6 0x21140cb832709ce 0x167c4c74dbf8b3e 0x28543e48dbf1086))) (q (q (w 0x36fe3f088510efe 0x371e129825f0add 0x15dc01c83cb0ac1 0xd9c33b87030452) (w 0x2dc201cc327050a 0x35dc5888a350852 0x19f44b5867711fa 0x65c193828506ce)) (q (w 0xe442583dd0b46 0xd9c6e088430be6 0x203c6df884d050a 0x1f844288327108e) (w 0x1f24422877f032e 0x164457943cb942a 0x114422b4b718b72 0x27e26bbcb7108af)))) (q (q (q (w 0x153c2c48395014e 0x36fe2f988110aa2 0x28543e483cb1b49 0x175c3d043cb8efe) (w 0x190250ac299053e 0x9dc6e4c275045a 0x20445268ca3142a 0x8a41824a158796)) (q (w 0x23e619388f89b97 0xb1c2c44dcd89ce 0x16e42c385510f42 0x373e54986c28b0f) (w 0x26826e8c4290a56 0x16241148701057a 0x15d42a8884b0c0e 0x9ec6e885b90b0e))) (q (q (w 0x139c50a87c91b9a 0xc9c422898f1086 0x23ba2c3c7e110a2 0x1d7c2b184f50826) (w 0x5f413481af0a96 0x41c45187030e32 0xd9c51a867700c6 0x104e1148327108a)) (q (w 0xc1415e85510b11 0x279a50ac6770cd2 0xf1c6ad81070d2e 0x21143f0884309ce) (w 0xc140478b2293cf 0x27c46df408f8612 0x181427a875f024a 0x279c04786690dee))))))) (q (q (q (q (q (q (w 0x9f438c8a1506ca 0x8a4209828304fe 0x1f2441888491096 0x161c2d0859f0b3a) (w 0x21441938845108e 0x4961e585bb0fc2 0x5e409080d311cd 0x1cf438c80d5149a)) (q (w 0x68c0d481ab0ebe 0xf2c42281250306 0x104e51c884a824b 0x161e33c89191356) (w 0x82c13a822d0f41 0x175c52682771946 0x20442c38af904f6 0x49442687e1064e))) (q (q (w 0xf2c4c7884309ce 0x104a2c3c851108a 0x203c2c387c90072 0x214442287e1108e) (w 0x328a209c125109a 0x6bc646817d0242 0x1c6421785771902 0x16946c888311096)) (q (w 0x214442288110b4e 0x49442683cb0fc2 0x10bc40d45878826 0xe442585a31062) (w 0x104c2c387c9050a 0x21444228847101e 0x496092884d0fc2 0x5e415e81071501)))) (q (q (q (w 0x1cf406a88e505e6 0xf2c09281830352 0x1f844288327108a 0x213c2f08848824b) (w 0x4963fc812502f3 0xc1a1e5c2e51829 0x225c334889d155a 0x104e08e83670cee)) (q (w 0x161e42485d312c5 0x492472c0cf11cd 0x174c62541258b0e 0x1b144b58a2e93cf) (w 0xb8417849f1982e 0x47458c877e942b 0x1f84092898f1086 0x32063298af89647))) (q (q (w 0x14e26c8ca3902f1 0x20c46dfc4490392 0x374602f806d0e32 0x2a4a6e9cc8d1ac5) (w 0x37443af8dd589de 0xb7c13d84129baf 0x1f8408e83270cee 0x272e4e586029bb3)) (q (w 0x89c578c2d915e1 0x29026edc309060e 0x2274033806b011a 0x13ac6ed866f0c42) (w 0x20c41e38dc50996 0x362c37b86bd1396 0xd9413d821705be 0x203c08e8dd915f2))))) (q (q (q (q (w 0xc9c092879f108e 0x212c3fc87e110a2 0x1f8216fc5bb1b22 0x36dc3af49cb9632) (w 0xc9c6c084e109de 0x9dc6e48ca29483 0x290457c827b149a 0x17f416f877f1396)) (q (w 0x214409288110c22 0x364442587f90fc2 0x13bc33842df9086 0x374422c875f0b72) (w 0xa0c37b884d0e32 0x28d4334827b050a 0x19c6193811d0612 0x184451a8b230bf9))) (q (q (w 0x8a4338877f1b4e 0x1f8442182df0f92 0x212c42881250ff2 0x263c0bc42df9b22) (w 0x1bec0bc42df85be 0x82c625417985be 0x5f40de871885bf 0x19c651a810700c6)) (q (w 0x272e3388d6f1469 0x272c520cda70411 0x1f24418884b0452 0x272e2d0859f0b3a) (w 0x2c6633e896b0b5d 0x113a591c57715f2 0x1c640e48539119e 0x1ebc3af8b230522)))) (q (q (q (w 0x20c442583c70aee 0x213440885a70b4a 0x2c8c42548cf9396 0x1f2414285a31647) (w 0x35be4e5884d119e 0x18c38c81bd0a69 0x13843024d81824a 0x1dfc6b788311b02)) (q (w 0x2be433c89191bae 0x213446787c9050a 0x5e409288431396 0x1fe43f08851064e) (w 0x152c38189a8919f 0x8a457c8c810cee 0x2134424884b050a 0x169c2cf85a30f92))) (q (q (w 0x290433882089397 0x16743e4884b0452 0x272c41881250b42 0x1f843fc817910a2) (w 0x113c27b85348413 0x29060de86718a72 0x1b43bf80630e32 0x20c440885a50f92)) (q (w 0x233c59189cb9396 0x1f843fc812502f2 0x2c8e104884d10a2 0x320633c89191b09) (w 0xc1c045865f0581 0x298c0868a190c2e 0x73c0e4873d0ebe 0xc9c092879f108e)))))) (q (q (q (q (q (w 0x19a444b87f90fc2 0x197e37b86028c2f 0xc9c64085e10c2e 0x1f844e5884b0aee) (w 0x2124145828f10a2 0x233c33882850f92 0xa4438c881102f2 0x82442687f91646)) (q (w 0x6f43bf4179824a 0xa4438c867102f2 0x233c104884d1646 0x161c09287f91022) (w 0x8260e7853482f3 0x161e28584530a71 0x35fc3bf8bf10249 0x3592092c1790ff2))) (q (q (w 0x1cf40cd875f0f6a 0x35fc3bf8183024a 0x360a092c1790ff2 0x4941b88375055a) (w 0xdd41568da282f3 0x1e3a30bc12506e2 0x8dc56f467180be 0x233e0958cec8f93)) (q (w 0xd7a4bfc29712fd 0x272e18c831d04aa 0x21a56fc06d1081 0x128c4544b2384ee) (w 0x2a62454ca230a52 0x22a6454849d0942 0x2a662f285e310f5 0x21a5f8c29704e9)))) (q (q (q (w 0xfb41ca4c8180da 0x36065df80869adf 0x1ca26c2c05f0e49 0x17c3834d8b80be) (w 0x1c5c21787249b23 0x178c4424bed97da 0x369e03087269b47 0x34026dbc06d107d)) (q (w 0x29d417b4dc5892a 0x374617e81f09b93 0x375e420806d0f1d 0x34726ecc29d1a15) (w 0x1c9a68ec1ff001e 0x17c3884ddb80be 0x22a26efc7771bbb 0x546914de1821e))) (q (q (w 0x37960058de38022 0x1e2a6f3c0630e35 0xa142064de980da 0x37ae1f1856e881b) (w 0x19f46f6c96b0b65 0x37c62f088629bdf 0x1f3460b4df390d2 0x139c38d4df5885e)) (q (w 0x30c43c74df78e52 0x1da419988869863 0x37ee02f871a9bf3 0x2a72454c11d1151) (w 0x1b43ba4dfd8862 0x1c3a700c7df1bff 0x1b43ef4e0380be 0x37866f087549c0b))))) (q (q (q (q (w 0x22a26ffcdff010d 0x1c82703c71b1bee 0x179442b4e098bca 0x38362f288389c17) (w 0xd546674e0f80da 0x20cc089875c999f 0x384e2f288629c23 0x1c7248dc2d91235)) (q (w 0x99c1844e1580c2 0x19fc33783671c2f 0x32761558c9c9c33 0x162270dc1ed12f5) (w 0x1c0a04e1d99aa 0x23046fc4e1f800a 0x33541a04df986ca 0x4ec3ce4341801e))) (q (q (w 0x4c6a14e21827a 0x112c64e4d438012 0x388e27388a8993b 0x34aa712c05f002d) (w 0x86c17b4e2783d6 0x38ae00283a89c53 0x1f2716ce131089 0x6ac3834e2f809a)) (q (w 0x2a644244e318346 0xf042634e3392c6 0x15dc41e43c18992 0x18c3944e359076) (w 0x18c3834e379082 0x2400986be9c73 0xb3c7194e3b801e 0x38fe05d80fe9c7b)))) (q (q (q (w 0x1a9a720c5070c19 0x390e00780090026 0x21623a8c21b0ea1 0x38ca722c88309ce) (w 0x38a40814e478ba6 0x20042f287f89c53 0x392e0c587569c93 0x1d5a538c22914e1)) (q (w 0x16345074e4d89d2 0x393e48286008b1b 0x884728c2531a39 0x395603687889ca7) (w 0x1e0272bc06d0f0d 0x18c3904e5980da 0x37a66f4883c9cb7 0x103a684cd090f15))) (q (q (w 0x1f7a039c07700e6 0x8a443f40779bfe 0xb8c6654dff8fda 0x8a44d042e381ba) (w 0x7f415a49a18d96 0x2dbc3f64e5d83f6 0x397e0c58a1896df 0x1ca4730c0610f1d)) (q (w 0x1e0a732c8411cc7 0xb842c44e679c2a 0x1c3c08687069cd3 0x1ca25dccbb9050e) (w 0xce46ac46718ce2 0x36166c2878a9cd7 0x1cd26f0c8a91bc1 0x1cb2736c1970322)))))))) (q (q (q (q (q (q (q (w 0x2002737c1970352 0x178c6ed4e718bca 0x39d602f87049ce7 0x4c00780090f49) (w 0x6440c5872a9cef 0x1cb40ce874e9cf3 0x178441f4e799cf2 0x39f60368e7b9072)) (q (w 0x2eaa73fc1c717d9 0x1c62740c371038e 0x1c1a741c73d034e 0x34f669e872b034e) (w 0x3a1639d8bb713f9 0x3a1e3ae84f51081 0x47402f89fd0e09 0x1b47434e899c06))) (q (q (w 0x1b461e4e8b8a52 0x1d3425b8850987b 0x3a3e0e383749d1b 0x3a4e5d58e91855a) (w 0x3da74ac06d1065 0x69c3964e97804e 0x6443824e99832a 0x210a74dce990e12)) (q (w 0x179443e4e0b9c16 0x1d1274fc8511d3b 0x3a8e2f28ea1896e 0x3a961ae82e11731) (w 0x181a753ca151895 0x347a754c8411c6a 0x71c1b889e50692 0x3ab62eb87709d57)))) (q (q (q (w 0xdba757c2650b12 0x3ac61548765069a 0x3ac43c58e7f1d15 0x20e42178eaf13ca) (w 0x126c719852d0bca 0x3aac5d54e7f89ea 0x3a16077877d1d0a 0x1b43a78c4f1d01)) (q (w 0x39fc36586431d0a 0x17cc7194e7f89ea 0xa9c4554e81938e 0xb1c3b8834d06de) (w 0xd245e14e8b8b12 0x39cc0e38371069a 0x178c1328e8b0f1a 0x179474087650bca))) (q (q (w 0x3a2e73f84f50936 0x151c4378c2f0fcd 0x1a4c32786450a7e 0xde41ca83ad073e) (w 0xf4422f8471094e 0x243c26e84db07ba 0x17942f184110be6 0x220429f89a8873f)) (q (w 0x22144e78a450d9e 0x14fe3f788290f6e 0x41c0348e81073e 0x178c24d80c713fa) (w 0x1c0c2f287870bca 0x1b2c36086430d56 0x13c42708e8b0a5a 0x32a21cfce7f09e6))))) (q (q (q (q (w 0x19160c18e790322 0x3a121cfc0ef073e 0x1b2c3218bb300da 0x2792327c39f0a52) (w 0xb1c3b88693838e 0x14fc2c489650e42 0x9942f185e51d02 0x27f402f80690936)) (q (w 0x1b0438186cb0c86 0x2ecc327839f0a52 0xe7e74e80ef0c8a 0x64427388a91c09) (w 0x190c744453f9d2a 0x37842948ad70d96 0x191624d8e0b09ce 0x193e1a683491ced))) (q (q (w 0xdc2367c4e71c15 0x381c3b081c70c9e 0x17c3f488a91cbe 0x1b3c29486cb0c86) (w 0xe7c2f280c70936 0xe7e2f2887d0322 0xab4367ce911315 0x7e40fd8bab0fcf)) (q (w 0x2b5e1438cb490df 0x64443c872110ee 0x1f9c52285e5096e 0x17fc2a881f903f6) (w 0x12dc2ff839f10de 0x391456b885a90df 0x2ece2ff84e71bee 0x1b2c3218e891bf5)))) (q (q (q (w 0x39cc51d8bb30a52 0x1f9c25b819101de 0x7e4437853f0c8a 0x3bc2ff839f03f6) (w 0x2c9a1cfc4b70322 0x391c74e453f86a2 0x1a1a1cfc49b073e 0x27414689ff0ace)) (q (w 0xbcc076800d157e 0x38cc1678cf71436 0x126c0778265073e 0x97c72081d6851b) (w 0xe7e1b8836f054e 0x1744106847901d9 0x1d7a2b3c2f105e6 0xaa46c9836f069a))) (q (q (w 0x19163d088510fc2 0x1a1e0ba806d176d 0x222a3f3c28d1b49 0x12b40758b0f0752) (w 0x27923f3c7e708e6 0xb1c3b88d931b56 0x21be1328589057a 0x1c640bcc1c702f1)) (q (w 0xaf46c9875f00be 0x2914366886f0ace 0x159e2f988510fc2 0x2a82437c3831385) (w 0x263c23989c3961e 0x222c20e84d693cb 0x2c9e23985f3092a 0xdc41b782ad03ad)))))) (q (q (q (q (q (w 0x2ece0fc81fb06ba 0x135c0ac815b06e1 0x21bc23985f31362 0x263c5938b0f1766) (w 0x159c437c9e508e6 0xa3407785230fce 0x98412f836e8acf 0x162211ac2350ae2)) (q (w 0xea425547e7814e 0x2c3c4f2c4ad01d6 0x1225dbc7e7164f 0x9945db4c2f87fa) (w 0x1622654c28d1b4a 0x3a4c5d94cb58b8e 0x378610e82f69b57 0x381e1568e8f1765))) (q (q (w 0x3bc65485231b55 0x12ec25e86a49953 0x29c426385290122 0xfbc335893f0d82) (w 0x280c6ca863b112e 0x4742738191113a 0x23a453087189c83 0x1d7c337884d0d26)) (q (w 0x1dc46c98a710c8a 0x30417982bd058e 0x1f8451d884b1c82 0x6444218851108e) (w 0x47442f46458b76 0x29c4e14e458fe2 0x32d413286110b12 0x9942c449c384ca)))) (q (q (q (w 0x32a44e18644996b 0x212a322c28d0ace 0x214442387e11c82 0x7e437c49c39086) (w 0x57c0ab80488df3 0xdbc1ba81f3083a 0x171c11083810c22 0x90437c80a70956)) (q (w 0x3ac13281f91476 0x474387415f81c6 0x9060ba805f0e36 0xa34060815f1385) (w 0x32a451d85670b76 0x148c07786451766 0xbdc0fc864082bf 0x25520afc64502be))) (q (q (w 0x57c20ecaeb043a 0x10945d5415f84ca 0x159e15985b70b6a 0x27c2dac2e505a9) (w 0x1362322c15f196a 0x159c1b746f9825a 0x1c01182d505c2 0xbdc1e582650c56)) (q (w 0x8a4441456785e6 0x19142b349c38fe2 0x339c5b6456782be 0x8c5b6464585ee) (w 0x312a5d9cabf05ee 0x57c654c1fb043a 0x2afc25645678ace 0x38766638e1c99cf))))) (q (q (q (q (w 0x3322720c56704ca 0x33cc2614cc98586 0x24946494e7399aa 0x177a649ce7305e2) (w 0x162416185550722 0x57c72082651ce7 0x178443c4e418ace 0x14a2740c8851cff)) (q (w 0x1dac645c4f51916 0x1d92742c8891102 0x178443e88771916 0x39f45b98e811d0a) (w 0x8841b7831f0676 0x57c2b38e410aa2 0x1a430d4c8b8322 0x1a3c0ba81170236))) (q (q (w 0x299c38084350c86 0x21342bb84e70c02 0x203c423884b1086 0x390208dc8510f3e) (w 0x2b6461e479f8aa2 0x186c08b87609087 0xdfc2a2868f0212 0x16bc133855f03ca)) (q (w 0x5d457280690aee 0x1bf4321870312d6 0x79630287010dee 0x2224133c5e110f9) (w 0xdc7408d3503ca 0x2dcc08d849703e6 0xb3463084db1086 0xc3c1c684910182)))) (q (q (q (w 0xc7c19d8b8118aa 0xdbc2ef82f705e2 0x7ec2918221182a 0x12ec25e8e410f3e) (w 0x3bc0af85671916 0x335a08dc28d0322 0x57e00781ff0012 0xdba0f2c5d30235)) (q (w 0xcee17885890432 0x32a42a2c5b50b11 0x15122b3c26501c6 0x159c6f084ad157e) (w 0x29c256454584ca 0x15162a28e328acf 0x25742c4800705a9 0x177e2ed8c4b043a))) (q (q (w 0x297a2a2c1e50a89 0x94c12f8ced02b2 0x2eaa3cfccd503ae 0x324a421c2f319e6) (w 0x38c1568cf30422 0x210c6d28bab01d6 0xcf42f7826506de 0xbdc10c8cd48423)) (q (w 0x842421cc1d05e6 0x84608d8545051a 0x17bc2c48c930f3d 0x88419e837106de) (w 0x332429180eb01c6 0xcf41b785ef16e6 0x2c742898a5e851b 0x33cc1cf825f03ae))))))) (q (q (q (q (q (q (w 0xa3417989311086 0x148c1b783711c66 0x79413285ef067a 0x46c108854501de) (w 0x1d3c63c866e8237 0xdbc18f8c4f1b96 0x162415e82c718a6 0x75e53d878904ca)) (q (w 0x1dd407785231b56 0x46c613811b0f1e 0x3424747874e83cb 0x15dc4d98aef04f6) (w 0xf6c11a42118f16 0x2c3c0758b53072a 0x29c2e58bd9095a 0x381c2c485d70baa))) (q (q (w 0x1e1c2f2877f1756 0x309c3bd82650be2 0x3bc29182110f12 0x1e2c217878f0eea) (w 0x1b144b5811b0efa 0x1e2c217852d0423 0x79608d877d03ca 0x8d61b88e91189d)) (q (w 0x148c1b88e07189d 0x3a64384811b01de 0x3bc0f281831cf2 0x29c52a41e58236) (w 0xa362a8854f0b12 0xa343c58211182d 0x1dec0f284b70efe 0x79608d877d04ca)))) (q (q (q (w 0x2eac108c1c70469 0x1e3c0f284f50e9e 0x84438441e58236 0x79411ace791d32) (w 0x75a0f2c11b01de 0x1e1c611878f0aa2 0x1c220ebc11b0eea 0xa363c58d090f8a)) (q (w 0x13d419689a10a51 0x8442c4874f057a 0x9942bb828d1c0e 0x1dd43c780ef0a46) (w 0x75e08d81d70f16 0x75c3c48a3b1845 0x75e0f2811b0f0e 0x16240538b3112bd))) (q (q (w 0x1e02146c9c70aa2 0x23a43c68a6110de 0x10e42d986e90bc2 0x1e2c3c78d090e12) (w 0x12dc3bf8787051a 0x3bc0f2823503ae 0xe7e08d82650a46 0x16242aa80a7161d)) (q (w 0x1dfc146839f1c0e 0x99411a81d7096e 0x79408d80ef0a46 0x1e1c2e98c2283af) (w 0x3d20ebc1d70236 0xc6418b82f3013a 0x17d41678cf71a22 0x154470e40f58ef6))))) (q (q (q (q (w 0x3d607a8c2683cb 0x34b208dc11b03ae 0xad20ebcbb1069a 0xd741b6423584be) (w 0xdb659e8d18851b 0x28021cfc1d71425 0x19ac4b94545819e 0xba41b745cb8c76)) (q (w 0x39d23e2ce5d0f3f 0xb943b848478236 0x32141b782a910df 0x297453d85510b12) (w 0x280651d8baa9343 0x1f14572cc151895 0x268613289a11402 0x1cac34981c706d9))) (q (q (w 0x381c2c482bd1b26 0x2cc629187330e9a 0xa9c0eb8e6906b9 0x7341ba8371055a) (w 0x46c13289a11662 0x268606e84ac83af 0xbdc236821b05c5 0x397a10dc0dd095a)) (q (w 0xb8e3958d93155a 0x71c3498e0706d9 0x7e4156828c86db 0x320c625428d83f6) (w 0x16244c08aad8b12 0xdb44234981851a 0x172a1b6c11b0a46 0xdb439582e3021a)))) (q (q (q (w 0x46c399874d0e8e 0x17946d441d783ae 0x225417b80dd05c7 0x70c1ba836d8432) (w 0xab41cf45cb873e 0x75c2e581c306ea 0x21f46c987648b97 0x29c4d04b318fd2)) (q (w 0xb8c5ecc589167b 0x162415e8b3103ae 0xdba171c5cb04ca 0x7ec0fc835d06da) (w 0xb8e2e581d705c6 0xdc41ba825b1d5d 0xb8c0e6828d039a 0x2602146c1d70b96))) (q (q (w 0xa342e582e3039a 0x26ca0ebc26503ae 0x1c24375828d8872 0x314c15687cf0f16) (w 0xdd418f8c4f04f6 0x70c1148bb11426 0x70c50087888387 0x1e3c08d872d0422)) (q (w 0x2f620e1c1d70eea 0x70c3c38c290436 0x75c08d872d04ca 0x70e0eb87871846) (w 0x17843a241d78ba6 0x22743b042118e96 0x9942ef421b9432 0x1d2a0e1c1d70386)))))) (q (q (q (q (q (w 0x9943a2841d0bc2 0x10720ebc1c30236 0x38ca171c1c304ca 0x305417b836d81ba) (w 0x9940f28e7303f6 0x75e0eb82e30386 0x30720f2c1e90ae5 0x268471942e399a2)) (q (w 0x94c52f8add17ae 0xb8c70e82b5046a 0x75c4238c1d04ca 0x70c60e82210386) (w 0x291439d42b583ae 0x8f4177806d0282 0x346469483191992 0x73415382ad19e6))) (q (q (w 0x30741b882b50a7e 0xcf42f7811b04ca 0x70a08dc1d70386 0x162207ac11b01ea) (w 0xdd41a682af0ee2 0x9940d88ca106e2 0x21dc2f2884a8237 0x1c8403188388387)) (q (w 0x75c2f28db483af 0x1f9c25642af938e 0x3d413282af01d2 0x99408d8b990b8e) (w 0x51c5c842af81ea 0xbdc239895d000a 0x293424d80e9095a 0xabc0fc898c856b)))) (q (q (q (w 0x99408d8b99058e 0xf7c713411b81ea 0x3a42b342af8706 0x9942a885891c66) (w 0x213208dc11b01ea 0x1da2171c749096e 0x216a177c7070872 0x311c425441d9356)) (q (w 0xdd41108ab08a7f 0x46c07a81b10acf 0x179442645cb84ca 0x17943af45df90f2) (w 0x319c36147e78eca 0x1f9c74f884789ea 0x28ec5f68bf50a5a 0x26062e58d3d0236))) (q (q (w 0xad60748de10569 0x211e3f3884715d9 0x263639984b70fc1 0x34f44c08e8d108e) (w 0x28ec15a811b17da 0xad613280f50b96 0x2e642d485c70c21 0x1c62423c0f504ca)) (q (w 0x70c2ef85e50a5e 0x22ac17784f5065a 0x26062bb8aee8a5f 0x26860e185df0fce) (w 0x2b5c3f6452f8a5e 0x3a7c297870f0fd6 0x188c6e581c28a5f 0xbbc19686050e02))))) (q (q (q (q (w 0x3a344c689a10a4a 0x2572177cd3d0a5e 0xbdc05389c9172e 0x46c42382ef01d2) (w 0x172c5cc82c7057a 0xad615a80f504ca 0x32841ba8c9f1561 0x46c07a82650362)) (q (w 0xb841b742ef856a 0xbbc5728b991cba 0x3d4132811b056a 0x5fc0728e268237) (w 0xab40ff42b5949a 0x1ed415a83751942 0x2e6215ac1bb0d26 0xdd4153835d058e))) (q (q (w 0xad40dd826506e2 0x5e215ac0f50236 0x1ed434a89350bc6 0x46c0dd8c8d155e) (w 0x3a9215ac2b501ea 0x6ec1b88375054e 0x99407a811b056a 0x40c71480328237)) (q (w 0x46c0db889a8067 0x6c43da411b81ea 0xad60228614836f 0x1ec04083bb0069) (w 0x14961a6894685df 0x31b2297c59d15a1 0x88c66245cb87fa 0x211e132888e8d27)))) (q (q (q (w 0x345a447c0d716d1 0x5e4092494781aa 0x26860088cb682f3 0x1502500c49b18ad) (w 0x6b406645418b46 0x2b5e0d787b49427 0x32ca576c5a31961 0x151c2bf4b318b4e)) (q (w 0x15fe5dc8d088a8f 0xc6a58dc9a31635 0x544d04b6999c2 0x26562d189949343) (w 0x323a5c8c2ab1aed 0x19045754b978b4e 0xb3c2fa83190672 0x38cc16782f302ee))) (q (q (w 0x7a25ccc0f50236 0x1c8a5d8c0e501be 0x33441ba4bb98aee 0x2e6408d82651c66) (w 0x3a45fe8a009733 0x308e0748bd985ee 0x46e5cc811b01ea 0xdba5ccc2591a39)) (q (w 0x13721a5c34b1cba 0x391c08d4c29855e 0xb5405188d0987b 0xd2c07482f31846) (w 0x9942e981bb14a6 0x24d407a8c3d0236 0x21921a5c0f5187a 0x31c50c4c238aee)))))))))) (q (q (q (q (q (q (w 0x37fc1438722987b 0x2b5c3d44c478452 0x15ac2d183e4989f 0x44c3b6456b99e2) (w 0x1f8c277875498af 0x31b60c28a1898c3 0x31e610484f71b1d 0x96c19b82211a59)) (q (w 0x321608989909907 0x322e3b2811310ad 0x1ca2647c2cd03d5 0x24dc0434c9380c2) (w 0x21c1518374993f 0x32a62d28a389943 0x1d143b28c3d0f0d 0x2452658c8490fd2))) (q (q (w 0x74c5d54915869a 0x21e414387209967 0x33161058270996f 0x9c266bc0610e41) (w 0x16945684ce1846e 0xdd40e9872895a3 0x108a688c27b050e 0x1843924d178b4a)) (q (w 0x35de0df8cb29a7b 0xdba16fc1fb05bd 0x28da6c9c34d052a 0x1843c64a378b4a) (w 0x319e633863a9b4b 0x36a623985f309ad 0x266c270896d077e 0xcb408685771322)))) (q (q (q (w 0x1d8c3f2878310ca 0x26461968d9e821b 0x1d3c3c084ef1909 0x113a4cdc7750f12) (w 0x1e2a498c93113ae 0x434433499b9336 0xd2c435410d90d6 0x117c52a47d78fae)) (q (w 0xe041c1842693af 0x2a2e5458588990b 0x38526d5c0610e09 0x23fc6154db5838e) (w 0x378608984e9182e 0x381e3c38a190ec9 0x35625bfcb7f1759 0xb346864d59869e))) (q (q (w 0x38a668a82749c2b 0x24aa720c1e90b35 0x95c177492b81c6 0x39bc3bb425784ea) (w 0x1340ec4e759cda 0x1c42041c08300fe 0x6bc3e94e7d834e 0x108c12f896e8fa7)) (q (w 0x8ec1f082750ada 0x23a4634456d8b4a 0x3a16023842292df 0x2bda490c1b51241) (w 0x289a744c3dd0bee 0x4b458d4e8b81aa 0x25ec30584dc9d1f 0xc6418e86cd008e))))) (q (q (q (q (w 0xd141a0460b93be 0x2d6a749c5ef0636 0x182a74ac5a716ba 0x1114210460b859e) (w 0x137425484ff1d33 0xd0274ec3df09be 0x182a1a0ce930462 0x3a72305c00d0bde)) (q (w 0x24241ca4e938022 0xb340f449098746 0x239274ec31b0632 0x4ac3a748e581ba) (w 0x194c1b34ea5826a 0x1efe3df85b28ca7 0x1cd2755c6bb1c31 0x70407d4e7d9cfa))) (q (q (w 0x168c11f40fb816a 0x392c3bb423f87ba 0x4cc5c6892c9c97 0x48406a872a925b) (w 0x3ac617682709d5f 0x1fea6b4c23b1ad1 0x65c3a74e4d9c9a 0x1df2725ce4b0346)) (q (w 0x1e1a759c7f7032e 0x1a3275ac801032e 0x365a75bc797032e 0x37b431f4d9784f6) (w 0xb4423c8b469bdb 0x3ae624c816c968f 0x321e2408391190d 0x3aee40085e1100d)))) (q (q (q (w 0x12b275ec59f084d 0x23443bb4c87990e 0x342e14f8d0a9d7f 0x168414f820b04e5) (w 0x342e2d08d0a84e7 0x35a24dfc9bf1d39 0x2afc5b64d698bee 0x3b0639884249d3b)) (q (w 0x107a761c3b70201 0x9ec45c4ec58e62 0x79648781e49173 0x24b2761cec305cd) (w 0x1742496c49b026e 0x24d2763c0a3014a 0x6a43824ec9835e 0x65c5ed4ecb8356))) (q (q (w 0x2f6e29188c91832 0x38c43ab81a10e21 0x31de2fb8c769833 0x3b362cf844b1ae1) (w 0x27ba767c3271b75 0x29441834ed181c6 0x51a769c66f14a3 0x3940c04ed58366)) (q (w 0x8a446e8b649daf 0x83c2d3898891bb 0x3b6609c88d09313 0xc7276dc1370301) (w 0x303453a4edd846e 0x3a76fc1cb05e2 0x5b2489ccad1226 0x11b42564ee1817a)))))) (q (q (q (q (q (w 0x1742772c1451dc7 0x2e3a168c2d108ee 0x12b25c7c00d027a 0x300e4d680151806) (w 0x12aa773c3d909ad 0x108a774c3850702 0x24b40c04eeb8886 0x2944684eed81d2)) (q (w 0xe5454384229ddf 0x282e50585b89de3 0xf661ec813d09b9 0x281a779c6230611) (w 0xf7c5c74a079dce 0x3b9e3e58394971f 0x241a77ac4f715e5 0x10cc3264ef78746))) (q (q (w 0x289e06b8a269df3 0x3902070c0e10ea5 0xa444c24e4183ea 0x39060f68e40930b) (w 0x26aa644cc890cf1 0x1fb43f88efb8666 0x295277ec7550fd6 0x4d43534eff88da)) (q (w 0xfa42134f018262 0x3c161d984aa9e07 0x2f24c2c3331309 0x4d44f4409b8136) (w 0x3c262478a549e0f 0x31aa785c23d03d1 0x38ac0a34f0d8b06 0x3c3e1938d5a9c57)))) (q (q (q (w 0x220c4208c2b10bd 0x3c4e24a8c089e23 0x143c29c83b90729 0x315c42f450f8a16) (w 0x3c5612e82ba98af 0x131c20ec41d10b1 0x3c4648c893f1e22 0x202463ec57718f9)) (q (w 0x1d5c3fd88030fee 0x31f43c54f17900a 0x1e043be87890e9e 0x64c0c4870698fb) (w 0x3c6e2a78a3e9e33 0x1c6a78ec0c11405 0x4742634f1f80c2 0x3c8e0e48c929e43))) (q (q (w 0x3c8c29c844f1925 0x3c8e1dc85389927 0x3c9644e86b71e41 0x3c9e28d815911a1) (w 0x149629282b31415 0x24f447e8ac917f1 0x3c7c3c04a0b878e 0x17162e28ad89593)) (q (w 0x3a6c3a08d410f05 0x3a6e1518bbc9a83 0x200a759ceb31069 0x1fea794c865032e) (w 0x1ed43cb4f2b832e 0x1c6c0d587fa9e5b 0xb6404581e29e5f 0x29dc48289aa9e63))))) (q (w 0x21946988783064e 0x3cce3fe886710a6 0x30479ac6bb1da5 0x3cae79587809e6f) (w 0x1bdc2d88a911355 0x10bc50585770dc2 0x1417 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,50180425894263872336332128754988285986),(25,7379418289546906960006),(28,20771479611373918284407259527203119136),(56,1094498417932353582),(57,71334740848004539675189385),(59,927843789497942074),(65,4543774792309250200227002211983496),(67,1425454),(68,58654213782778251633642296189116481565),(71,6368958896100940945220405467365416),(73,127242468005662085500534803),(74,7822230223157177032840),(75,544757697290793403921059741836),(77,954879131560116373),(83,14161494195),(84,64383048328715367900954771),(85,703177750965524787600633831443),(89,212523165492200682788326650029407069528578917757329434),(91,8265136760399987286172),(98,1012654900665982928595003260938),(102,720663362091032723),(105,87421443252359),(112,133605092483219),(122,106113476075567),(125,5792966772361025167496),(132,123615100178952994481725446),(133,309519165923789313519502458912),(134,343045006025035666513286353274002941411375),(136,9224444022773874532522),(141,138551417905199),(146,117660630597718),(159,837756402579759239),(161,68010231737543660301172875),(162,1013426478418354370),(164,8043694749126906568850),(169,309514329630138468605683433504),(175,98967590600871),(178,121508719665298),(188,963872585375948886),(189,968376734960574611),(219,106113543676043),(225,15705227370),(232,123708011520153),(235,113259362172975),(241,34458075442046894512341010),(242,41543202663664421016295617641596403846),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(255,107214464712872),(258,2089335797133173826439968242941962),(259,1324083581899038726),(260,123709823328401),(264,16241590296),(269,86446239585456102966550550),(282,8855504605810728960144),(287,619041052373507220360624717962),(288,708167595791243854139286085654),(289,1076485117055426698),(290,1053944578930204810),(291,1053944579064422538),(295,14020088505352482938909),(299,4827649293459813953038448726253702),(307,16912449651),(313,132502896591017),(324,282280554500868013210067943441),(326,111225787599529899735777297),(329,2271877479334687806636249575604240),(343,986402131471908998),(346,8781614063215860342918),(347,1080969475564880016),(348,8154447287109476278470),(352,1378164161628233746),(360,1126033512673763475),(361,16174932169),(362,1089973376486105234),(365,1071977121797759181),(367,133053390643369),(369,8855401009271242760281),(371,117661167575174),(375,53198934889711963091337350),(385,109411771653769707727052827),(413,106115490005166),(416,1139513521337483403),(421,12952805423),(428,1135012671898730652),(429,9261229409685554659462),(438,16241598615),(452,14794739153262386675778),(462,16617114724944771795730637837180223498),(463,106114147655833),(464,12027736550504451858438),(466,118210990096519),(467,118211392749703),(468,113263121064070),(469,7896143326083057836171),(472,15348087430078920179720),(480,57491443542417847953778846112267059206),(484,1292566082363932698),(485,1135040163111919783),(486,12175328513094859710474),(487,454634856505781752285016908601761049657410),(491,75566756128543770051977386),(492,9224362949183079407755),(498,981897982156300426),(499,75566497788544600430035082),(500,1053962173263995018),(501,1053962173398212746),(504,1630361895557636173),(505,1504253408134668358),(507,309517654212968340240143351840),(518,111225344855148633803726895),(521,27505460743210812423012383),(526,940906974040123966614305194044),(544,113813011087535),(545,121510196502728),(551,1013426478418247825),(553,1085491219483205826),(555,1085484072456175761),(557,1080981022584717456),(560,1085485721589465289),(564,12470512451469814947858),(573,1089990970954121427),(574,981902380739747986),(575,1089988771796639890),(576,1089990970819895442),(577,1089990970954113170),(580,1053937981860438171),(581,9224430485583491711115),(587,1135040161434206343),(608,121509726716098),(609,106115422879917),(614,1071971074416271499),(639,1139532216458084546),(640,995415927595483293),(641,9335038905077705801922),(647,1013431425213661341),(649,1139532215182966941),(650,1711436585461702748),(652,76473782525626574523875516),(653,1135030266232520860),(654,12987016787981636993041),(658,41875570517269519063728295760819888273),(659,12987070831177098764368),(663,16175161531),(667,1085491220019667089),(671,8634085150470546735193),(672,129206509478033),(673,1982691),(674,12147957907),(675,307042076882487431396084695084),(691,1080970025119252624),(693,5071201635227226074951005039313034),(694,9298240006266692165771),(703,594267439737468380210417491995),(704,7383693401798483610300883088785451),(707,8892344074953217540253),(708,11946803368),(710,12359881541468409315402),(713,9335178522163913654445),(715,1080994218401956011),(717,623997346519066714172260974762),(730,133053390676114),(738,1130537111562862786),(741,128657693171867),(751,16107880560),(755,224308023312470),(773,9335146993666778939531),(777,14351864145614343323654),(778,1071974372951539846),(779,9335016373882610393174),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,3023169),(784,3514655),(785,3547451),(786,309519165923766794971811274812),(787,3318025),(788,3318029),(789,132502829457542),(790,9298028310144358809756),(791,3449113),(792,3547417),(793,3416349),(794,3514653),(795,3547421),(796,3023135),(800,16308863143),(801,3547423),(802,599234917775169005539369861266),(803,3187015),(804,1139534414675984544),(805,137455262777491),(806,309519165923712737481087778833),(807,8043649714780571410522),(809,19647258394225192691089440),(811,3481903),(813,3547439),(814,139101912760514),(815,226507784814652),(816,3219763),(818,34156139261156903793066016),(820,3383611),(821,3416379),(824,1134993977180651567),(825,3350845),(826,80273610948675),(832,3547457),(833,14647165200672710262850),(834,2028448957264014187361744988487686),(835,5801279234161443803717103689916438),(836,14942313105852063088706),(837,80273610948709),(838,711649014735487006),(839,15052993570294320398402),(840,80273610948710),(841,10201669766),(842,1089951383434608754),(843,87421711761553),(845,4169450593403881996358),(847,3481935),(848,3514703),(850,282280555275775397087943393298),(851,1080944184179867760),(853,3383639),(854,3449175),(856,247614909629780805311978291224),(858,2842945),(859,2842911),(861,3514715),(863,702641815480746012),(867,3023201),(868,1053922586415644778),(870,1917155),(871,623980117333627604528285425809),(872,3383655),(873,4169450608248563826730),(874,3416427),(875,32342381650910976496230442),(879,132506252337354),(881,1630343),(882,1008885487811026975),(883,137451504312490),(886,1058466873409683663),(887,26296350451642499535708185),(888,11585118278274758623261),(889,133604354621634),(890,1126033512673747122),(892,8117553796212875042955),(893,16980533486),(897,3383659),(901,173181470867516),(902,1071987017402409165),(919,684627416971264024),(920,1085484072456282306),(936,11678310537),(937,133605092409491),(952,98968060395688),(953,118211594543305),(968,1126030213669077197),(969,837749804301860922),(971,864771402066083904),(972,1071971074416681099),(973,104580864983707037479952410),(974,927821796849270862),(975,12953493680),(976,963869287847886934),(978,981864992377716826),(980,1008886590141939808),(981,8892402621749313249456),(983,4612172457219889520669),(984,75566497644411818020651146),(986,87971601817739),(988,124805241299082),(990,1134987379708313724),(991,4169401058206094327840),(992,1094495670428213395),(994,1080970025589129360),(995,12765561280206010277917),(996,9224218816400803995787),(997,1094495120404373705),(998,194071386259504),(999,15975150616248928559146),(1000,619043469044415206315850285190),(1001,716158662750658705),(1003,1135030264353112188),(1011,14362574876),(1037,37783101187441528345591840),(1057,1139516821147582614),(1059,1080969473349263407),(1079,12013895848),(1093,133605361377478),(1094,8264925050529462878257),(1095,968361341193633816),(1096,12322934001327489499206),(1097,130855776895177),(1098,79171682689055),(1099,3383583),(1100,2629919),(1101,10738720921),(1102,10551947470165694996502),(1103,116009685147786),(1104,8264979067335235330075),(1105,3383599),(1106,12986944725439260139551),(1107,981886980193509403),(1108,29319845736439718850330655),(1109,1080943082252017745),(1110,8855148803293056737310),(1111,986376289995923603),(1112,86871083106351),(1113,104576695564619044209549341),(1114,1071974922707353735),(1115,1071970524526633158),(1116,1071985916481232945),(1117,954878033860771985),(1118,7822351843989569159307),(1119,129205167055014),(1120,11806425149669892284448),(1121,10738720915),(1122,1458199),(1123,87971601784967),(1124,1008911880251637793),(1125,8965991420966902775942),(1126,123705729663121),(1127,9224214303454858027147),(1128,14429708442),(1129,109962371203209),(1130,118211527385238),(1131,109413085282471),(1132,132502896615594),(1133,132506923163821),(1134,2170378777931900061016850704842769),(1135,123708011438233),(1136,3121505),(1137,123709487833241),(1138,689133765377704022),(1139,963850593868234838),(1140,3514721),(1141,29319845722916825407553568),(1142,1445708812874547232),(1143,29319845686888028321480733),(1144,132504104542368),(1145,132506252288160),(1146,29319845686869884500394006),(1147,3121473),(1148,4612100385331193708576),(1149,118208171556999),(1150,3383643),(1151,2892123),(1152,2842939),(1153,2580767),(1154,3121499),(1155,1139534415615557826),(1156,626463856500081148675191488666),(1157,8301989711202151415872),(1158,878304192523108507),(1159,137453719216323),(1160,1414228693312036890),(1161,8781519472781621002379),(1162,869290946961080477),(1163,2892119),(1164,3416445),(1165,30225248648897905192878104),(1166,102815075917963),(1167,14315123807345938333762),(1168,842260551761551505),(1169,16980492475),(1170,1126006022265520301),(1171,1139514072368496794),(1172,120409073901718),(1173,14698602643),(1174,986406526565703814),(1175,102815008735371),(1176,8302003221998886633617),(1177,16778911919),(1178,14429716639),(1179,132504104698031),(1180,16980492507),(1181,986406526632845459),(1182,3383631),(1183,3416411),(1184,139104395993282),(1185,1071974922774503625),(1186,1581216),(1187,87421308977176),(1188,15101075609),(1189,123708011389064),(1190,9224362949183415115915),(1191,1134992872366907451),(1192,837755299443515453),(1193,8929061886975671803965),(1194,133603213557928),(1195,1562782060006162458),(1196,1071959527463968907),(1197,118211795402899),(1198,95668787273862),(1199,138001193001106),(1200,130854837149865),(1201,16242098279),(1202,837756402579324955),(1203,9224241334399343648935),(1204,12550586515),(1205,3481969),(1206,1135030266030686301),(1207,15827815375332908326944),(1208,1080987070167130256),(1209,94905289007684416478355482),(1210,1071974922774503559),(1211,968361341596418201),(1212,4612100385331260882976),(1213,75566829861467523177136274),(1214,16308986006),(1215,1071959527396843665),(1216,309519165923789306921090285597),(1217,309519165923789295375412863002),(1218,309519165923766788923356061713),(1219,1071971074416238727),(1220,8634008573885262413959),(1221,76169447916702588443394204),(1222,7896044216647773003834),(1223,16309403867),(1224,11585118260681968443421),(1225,9224444022773874122891),(1226,129207314800838),(1227,1008893187614048303),(1228,3481963),(1229,4868357726708106529163214493966366),(1230,130854568714413),(1231,1071985916481233065),(1232,13087531094),(1233,137453651910810),(1234,132506252443855),(1235,1080959577744744497),(1236,109412398870107956040917039),(1237,14020088508102268911676),(1238,118211393167510),(1239,8302003220902328230038),(1240,1094495120404332698),(1241,13577366650333239574576),(1242,7933054828629255053506),(1243,1013431426891710658),(1244,123709756711120),(1245,7084252354570109820987),(1246,936862535503896711),(1247,75565021909394468753326214),(1248,1071953480082743435),(1249,9298212957725321977899),(1250,120407194779795),(1251,16779190479),(1252,968389382498336903),(1253,623997344747949569275357003930),(1254,7084387452663326171179),(1255,123615100291544634567647238),(1256,130856716558547),(1257,1076478522536108239),(1258,16040878255),(1259,968387183005679699),(1260,120407261962379),(1261,133603213492374),(1262,15101173920),(1263,1094503914617913483),(1264,133603213525146),(1265,9224241334398806737050),(1266,118211594535112),(1267,139100704637094),(1268,123705729695889),(1269,995401083450130588),(1270,1657386792527863881),(1271,133605361377430),(1272,4169450602750603288608),(1273,1013412731167121555),(1274,995408229403074696),(1275,118211795427475),(1276,1126020317460406426),(1277,6973675491067398676618),(1278,10551929440923711389721),(1279,133605831098555),(1280,118210050646150),(1281,27808651491856696322809878),(1282,1126033504149856307),(1283,75566497793053148128592011),(1284,86441553675596823252877329),(1285,35726917287951714529312380844937797711),(1286,9224358428539813773471),(1287,13356005721448725102666),(1288,7674741838960152158348),(1289,87421711753363),(1290,12685058214),(1291,29319698112917294823981078),(1292,10551803340134145040406),(1293,16309403835),(1294,12765709902292852490266),(1295,113811198918825),(1296,130855844044875),(1297,29319845736440270149648410),(1298,76473782534648069174714573),(1299,118208171548817),(1300,120409476554909),(1301,120407194837137),(1302,118208238706823),(1303,1657386792527863887),(1304,129207314849999),(1305,97318457368710),(1306,37781330205425513064038426),(1307,15772377263),(1308,16309403883),(1309,16309379279),(1310,122407096840658888262115334),(1311,1013431425616593053),(1312,1013430325702025361),(1313,123709018022033),(1314,15772377295),(1315,981886983818403975),(1316,14430126215),(1317,1013424278791012509),(1318,16308756627),(1319,106113543618705),(1320,1414212750393434138),(1321,16980517057),(1322,968389382431637698),(1323,116012168577218),(1324,1562802403186180128),(1325,240188176272891670370858786847),(1326,16779190507),(1327,1139540462862344379),(1328,106390084321065885076029457),(1329,11806208973589042167833),(1330,202868284817500),(1331,563012083076792400),(1332,129206576603275),(1333,130855775903819),(1334,1126031863943119022),(1335,64985629305801505275248672),(1336,94904624852840169098043423),(1337,7674566194725924208775),(1338,16107765927),(1339,12765561280205473407007),(1340,123708817023135),(1341,16309428459),(1342,986403780672577675),(1343,10671538203),(1344,4612100382582414655514),(1345,932347939015483531),(1346,1126002723327918234),(1347,15101173963),(1348,932357836364963985),(1349,11946827950),(1350,9335178530961013301405),(1351,1094498419207758029),(1353,229256563753020),(1354,7785088999642494369818),(1355,176480005619772),(1356,1982551),(1357,132502896590993),(1358,309514329630138468605683425297),(1359,562999986703786013),(1360,131405532692648),(1361,8781614063769106317451),(1362,19647258430245742634549270),(1363,16980467887),(1364,623997346519066714172261376202),(1365,76171182131347190535807180),(1366,1089973376486064296),(1367,10738720903),(1368,8855306445777454497936),(1369,176480005750844),(1370,13577366650333239713871),(1371,4612203982417885093917),(1372,1126020867820240923),(1373,14429634643),(1374,12765709898993713274909),(1375,1728659),(1376,133055538430163),(1377,1139543212648267957),(1378,75566645439072129009819853),(1379,29319845722916825407553565),(1380,981871589849776207),(1381,1089990971021230278),(1382,1558361475721682970),(1383,1558363679241240667),(1384,15772115119),(1385,14430027929),(1386,132504104468625),(1387,87421711687819),(1388,118211594535106),(1389,8966104026352293486731),(1390,1139516821147566234),(1391,1135020364116910111),(1392,1058449279075721355),(1393,10671579283),(1394,1135040163111977140),(1395,1089990971021205705),(1396,5071201634622209731294083287728332),(1397,16308986022),(1398,129206979256459),(1399,37782916796570231252451357),(1400,34458075581661781965504552),(1401,132505379897538),(1402,11806479192865622130720),(1403,1126020867820175507),(1404,11806479192865622065184),(1405,1139539913106481325),(1406,100953238983591281860141130),(1407,194072191795292),(1408,138554707181757),(1409,1860104854275063899),(1410,10671538209),(1411,761196308224721041),(1412,1139540462862303419),(1413,1135040163112190152),(1414,936828446482432033),(1415,14430126281),(1416,129207314809039),(1417,9224358440085692678298),(1418,1126033510123397274),(1419,9224218816399394660499),(1420,176479200444464),(1421,9224358436237267411098),(1422,1089990971021189321),(1423,67706967134352091976499344),(1424,123616834470152191827386402),(1425,130853696225326),(1426,123707608785053),(1427,14430126286),(1428,1094503916765667467),(1429,71939720325195463474405514),(1430,15975290227836303171606),(1431,1589821252104241226),(1432,113811198828682),(1433,16309215379),(1434,29319845736440270149992480),(1435,71032730812578761746538634),(1436,1013430876330262673),(1437,106114214789265),(1438,118209983701145),(1439,106114684543121),(1440,1126003273486385299),(1441,8892402629995650326701),(1442,9335038905077571535002),(1443,133605831172243),(1444,118208708296839),(1445,15973703867),(1446,1071974922707353801),(1447,19647258443765338347929626),(1448,9224214303454790893719),(1449,873796744135131270),(1450,8781704123664878059675),(1451,1094498968963571890),(1452,132502963740842),(1453,8781523973630522900614),(1454,13893132463),(1455,8043465016613079097377),(1456,1094497868645744736),(1457,118208238706835),(1458,11806208973588706598929),(1459,1135039063399309484),(1460,619036820284448719183235235996),(1461,75566645362495540570898586),(1462,8929061896873693036678),(1463,8855274904080005603375),(1464,72846562236837976755011757),(1465,15772278971),(1466,563012083076530224),(1467,72544330835984662687989904),(1468,16980467919),(1469,14430052502),(1470,1008885487811289135),(1471,8265010628267090763823),(1472,16242155709),(1473,8670987648569556943002),(1474,1135039063399170237),(1475,1071974922707345558),(1476,96718677547955175890878481),(1477,1139531115805270173),(1478,87421308977238),(1479,75566792936451978873495691),(1480,8892402616800571138193),(1481,106663769268362),(1482,1089992620221554834),(1483,70730204191756075540758662),(1484,130304208887976),(1485,8302030242499421012125),(1486,14362927238),(1487,1711436585461702716),(1488,1080950781652107343),(1489,837756401773830202),(1490,927843788424085562),(1491,86871082917935),(1492,927828394321231919),(1493,113260302041135),(1494,1008893184392683567),(1495,8264843975289668640829),(1496,873792346625597578),(1497,8929174500610688794774),(1498,14362591262),(1499,968387182065991848),(1500,8633724813569472438288),(1501,12987070831177165439005),(1502,113261375897744),(1503,927847086958313519),(1504,8929021365024385925136),(1505,1089970077414260850),(1506,869293696008708231),(1507,73147133340642768407642226),(1508,58640023505268317957251218),(1509,70729134154481968390389898),(1510,837768498281513018),(1511,986391134678106271),(1512,8781460923787441963176),(1513,9224218816400468467851),(1514,8781501458383178686632),(1515,133055739748507),(1516,118210050646166),(1517,4888536137863330962968760355135521),(1518,97868280176775),(1519,129205167063215),(1520,1085464278964977830),(1521,9224443996382172651674),(1522,995415378779332754),(1523,7416311777694326096007),(1524,8781487944835316105354),(1525,990912328102273178),(1526,1080977169931051089),(1527,9298172442926029996188),(1528,1071952930192834705),(1529,113811266068650),(1530,927843787483856943),(1531,5071196684373800191622427538997418),(1532,12322906976431257542726),(1533,968361891486474387),(1534,118208708395143),(1535,968361340858089606),(1536,118209446797447),(1537,968387733029568659),(1538,37222846487516248348453008865515143308),(1539,16175194339),(1540,9298172442926768193692),(1541,7195099482442733838508),(1542,1135028616763613340),(1543,8633787863964255625246),(1544,1071953480082710663),(1545,8892141388779454971934),(1546,1135040163111927975),(1547,12987016787981905813536),(1548,864776900026572833),(1549,7416311777694326096017),(1550,139101174456496),(1551,10604142622),(1552,7490215850328657715346),(1553,8634085101539662078048),(1554,1085491220020101314),(1555,16241639454),(1556,75565981279708883805421702),(1557,12765628834750780792858),(1558,73148055835491684713087176),(1559,8154384211972057038987),(1560,9298140884736309698590),(1561,1013423729169260689),(1562,106114617516192),(1563,15101083808),(1564,114910710546600),(1565,9298212923638247186507),(1566,86441406101644783734988825),(1567,1482918),(1568,14161494166),(1569,14429929622),(1570,675620217716523094),(1571,594281947880267333963476230187),(1572,139101174358189),(1573,133053390684326),(1574,96768768655403),(1575,67705712670180088998838368),(1576,129204428857483),(1577,8892199937224012447774),(1578,1130536560062005414),(1579,9298140883638609731611),(1580,963884131456204934),(1581,8781704141259211874442),(1582,12550660243),(1583,619028659481759488027248484486),(1584,8043618171438351753274),(1585,112163609395381),(1586,123709756276893),(1587,1292601818706567197),(1588,12987016787981637378080),(1589,619041959436878880848242917580),(1590,10551803339584254976022),(1591,11745280135),(1592,12482961466),(1593,4612100385330992250909),(1594,91819959640199),(1595,8781708645408595001498),(1596,8302021228151058931857),(1597,139101174407344),(1598,4868357726708844398926162876129310),(1599,1071955679173271724),(1600,11677589535),(1601,106115557187761),(1602,15973605571),(1603,73148055835488382084071558),(1604,11843372707404541820988),(1605,981870487519322139),(1606,87971601817747),(1607,873801144060690566),(1608,8781614063216934084742),(1609,623989789699478253340780519455),(1610,1126033512673460307),(1611,7084252339176946802713),(1612,7121168378859754864656),(1613,58336611359628461123166238),(1614,8892262983769364078737),(1615,132504104697902),(1616,132504104468526),(1617,873794545648812170),(1618,8781523973631395422346),(1619,8265069165717538734161),(1620,16309379247),(1621,71938244414515186939265158),(1622,1071962826267304111),(1623,869293696008708198),(1624,708166386865487349836331925536),(1625,8301962680806214451247),(1626,11946754095),(1627,1080943082251624495),(1628,12765628834200420999194),(1629,13355924648408021327914),(1630,9298023757610624966720),(1631,132503701938349),(1632,190773656780860),(1633,4612095891077817688093),(1634,96768768688297),(1635,132504104689837),(1636,9224425985283003424942),(1637,14429864089),(1638,133603280773290),(1639,9335178533709792256157),(1640,133603213582510),(1641,124806650757288),(1642,102816351092904),(1643,79171682951199),(1644,810742502202335366),(1645,106115422871725),(1646,138554707173556),(1647,106115489980585),(1648,842269899086938251),(1649,1135040163112263880),(1650,1080994766345814184),(1651,14429634707),(1652,133605361377415),(1653,309519165923789306371401580573),(1654,9224214303454858027162),(1655,842272647530389643),(1656,9224462037722743783594),(1657,869297544433639569),(1658,37783101313559912312856608),(1659,16308985991),(1660,102815881298070),(1661,102815881289863),(1662,8781713157805590405290),(1663,130853696299143),(1664,138552693711027),(1665,103366643761299),(1666,9224430507025579237546),(1667,968360791436935192),(1668,8855148803289835233310),(1669,16174669993),(1670,14429864083),(1671,869297544433631403),(1672,76170628539817712691847215),(1673,102816350978078),(1674,1094495120404078731),(1675,1058460275534545071),(1676,810742502202212376),(1677,9224218816400804126867),(1678,98967590625448),(1679,927840490828922958),(1680,80273610948723),(1681,133050705985670),(1682,14630674522),(1683,981870484633411611),(1684,1139516821147631786),(1685,873796194043773062),(1686,12081004712),(1687,8633778846316015902747),(1688,8265123242997524987979),(1689,15704416362),(1690,16242262122),(1691,264946977058585753522872246294),(1692,16175194158),(1693,1008905284121591904),(1694,1080943082922958879),(1695,711654509138894875),(1696,1008893188151312417),(1697,810742502202146832),(1698,98967590600806),(1699,139101174407328),(1700,837756401773658159),(1701,1053929183887835183),(1702,747786511718636819923165634598),(1703,133605361377481),(1704,133605361377434),(1705,1008919575893114927),(1706,11806425149670160719904),(1707,711652310853885985),(1708,1139516820207960209),(1709,27808651491857247890653210),(1710,963857191340261423),(1711,963865988373282902),(1712,122408351372412926619615298),(1713,64683435023644910116978774),(1714,87971601662038),(1715,123315045737123898500644930),(1716,8781708649257690849419),(1717,11141324935),(1718,12766061180315008196639),(1719,116561655906381),(1720,1071977121797759115),(1721,117570471193471488694116358),(1722,8892402629996791070865),(1723,1013423178809352239),(1724,16779141295),(1725,123708950970513),(1726,1013416579524960401),(1727,963817603619627039),(1728,927847088032825408),(1729,7896075762190894997590),(1730,1080950781652107311),(1731,7896075754493575372886),(1732,16779190447),(1733,1134986279256449055),(1734,1067482319001608397),(1735,1013426477411336337),(1736,702640709861367836),(1737,106114617548957),(1738,309514329630138465305336471574),(1739,106696485019333034512883738),(1740,139104530063535),(1741,1013430876666192066),(1742,12765583798204147130397),(1743,11584825526706189361181),(1744,29319808793399880902377501),(1745,133057014005847),(1746,1089957978893312017),(1747,1089950282311917599),(1748,1094495670428688586),(1749,684626313499369496),(1750,1711436584387829820),(1751,1139543210903331010),(1752,14942159963120948469778),(1753,1085497268340654256),(1754,67706967066797543782998047),(1755,1089984367172116511),(1756,1139534414206222496),(1757,1878069770600538172),(1758,5071191731404348264080576941146251),(1759,123708950945937),(1760,1445724206372970556),(1761,104576031414278396255363103),(1762,138553297690803),(1763,9224444022772263690413),(1764,16107765910),(1765,11585037196439035723823),(1766,37782510941170765541015584),(1767,194072191664188),(1768,1000285777286411091199117246489),(1769,7895927126909778968662),(1770,1878069770197631005),(1771,1135020366399242287),(1772,130853629141137),(1773,1089950282311655455),(1774,864770297587687455),(1775,864777999537930287),(1776,279806791223248854758038175773),(1777,16241942662),(1778,1982659),(1779,981863889644412975),(1780,1080977170870698031),(1781,75566645439072128539639947),(1782,157787502542896),(1783,176479200215088),(1784,15033327712),(1785,16242180192),(1786,4169401060405050474528),(1787,9298140877039728304144),(1788,792357796324418850233786949664),(1789,981863889644150815),(1790,309514329630133965006056054801),(1791,8855491099955487432747),(1792,927843788423381039),(1793,837748699420811295),(1794,927843781712404511),(1795,86444025976190899132301334),(1796,9664389136),(1797,14631485530),(1798,13825138766),(1799,113255536517151),(1800,8043708243427744768027),(1801,15033172055),(1802,14429937811),(1803,11584825526706122383386),(1804,129357461045743320324898842),(1805,619043469929976010495881199750),(1806,1085473625619153064),(1807,981871590655615111),(1808,8080601748622762098766),(1809,37782510941182860168790047),(1810,5387097863744825712671),(1811,106662426919046),(1812,73451025178174335816687755),(1813,539804124187729901333234540690),(1814,15034138720),(1815,7674566196924947456136),(1816,702640713217089569),(1817,1982678),(1818,8855491110951476633678),(1819,1135020365459718191),(1820,702640712008982556),(1821,810742502202245148),(1822,14362828979),(1823,959354692097482902),(1824,5111786262684194522481567974113414),(1825,1080962878159519856),(1826,9298140900131283918875),(1827,2072790),(1828,14362869824),(1829,864778000343506977),(1830,8043645193034236928064),(1831,190773656911964),(1832,98967926169768),(1833,12081045675),(1834,1053929181337477167),(1835,86868264345647),(1836,981871586225807407),(1837,79171682951215),(1838,1080963428250927248),(1839,10551974491763392094230),(1840,1134993975838105617),(1841,1134993977180651599),(1842,1135020366399406204),(1843,1008893187614048335),(1844,103915996954792),(1845,869297544030847121),(1846,864774697848676383),(1847,711652310518341665),(1848,12885614656),(1849,9298249016213383790760),(1850,864778000075071521),(1851,981883686357368922),(1852,711654513232846881),(1853,16242032718),(1854,7084234350619175419937),(1855,16107069552),(1856,16242311280),(1857,7895891089862395871265),(1858,1071971074416402571),(1859,9298086840441269624910),(1860,1058466873409659027),(1861,10671562897),(1862,9298122867041077305433),(1863,9224358436237267411083),(1864,106114214764689),(1865,5132068665940136963578541955489931),(1866,932341339932147846),(1867,381160117260342301880228378392609048100870),(1868,932356187030601873),(1869,8892258491165993844880),(1870,8929174493463057711238),(1871,16913186940),(1872,684603224963620951),(1873,83569393999959),(1874,842258351797813276),(1875,133053592060070),(1876,940910601039015841510602686524),(1877,104876713198547079537098778),(1878,133602676670632),(1879,5866762756404336099352),(1880,806241102068007063),(1881,8265069192108837552161),(1882,864777996719628321),(1883,58034269170230913495998497),(1884,8117526762517462990988),(1885,16241918016),(1886,132505044336838),(1887,968379483336212510),(1888,8892402616801443758274),(1889,7896102763996241887366),(1890,72846562236837427536249026),(1891,1126033512673271955),(1892,118208171581585),(1893,684626314707607585),(1894,1085487920612253835),(1895,15385147560759608746043),(1896,133605361377427),(1897,1927623107913670682),(1898,557138910998504083376164716682),(1899,10671571079),(1900,120410953179295),(1901,120407194779787),(1902,9224214307853374275723),(1903,623994323651038784846308982945),(1904,4462655056206179551408873255616652),(1905,133605092925590),(1906,73450545544810724404510870),(1907,73450324183883489157415106),(1908,1761475),(1909,8781645590615832518856),(1910,120410952949894),(1911,118211661258899),(1912,71939388256781089298251970),(1913,1950091627960025114),(1914,8892344074954895622338),(1915,76472860120872193640423618),(1916,309519165923708233881460408337),(1917,114852565058373786924490781),(1918,7707939643711617683618049972248634),(1919,8966086010854541164738),(1920,8855279415932480438384),(1921,71939720325195463877247114),(1922,118211594559689),(1923,1013412731167056011),(1924,8154429271611320893634),(1925,8670843515787013144710),(1926,5132068672590077647826769537515724),(1927,309512818472836928721450778650),(1928,69291121041790809157195973726378098714),(1929,9298172444576438288540),(1930,8855301943827094438029),(1931,5111761502069282085085689812615227),(1932,702640711069343775),(1933,1085491220087062685),(1934,45640344301230065883283487),(1935,981863889644412959),(1936,12765561280206010277919),(1937,15101141152),(1938,27808651527885493341773846),(1939,76170591772482038731645087),(1940,8634085138372831223839),(1941,8043645194133748531233),(1942,58034343015764449656094784),(1943,8043645186437167136801),(1944,34458075464564892649193495),(1945,326709956706777189055988631770224998973499),(1946,1562831538096660506),(1947,1562782060006031383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3202548c7b50f79 0x60c49a4f39854a 0xf1c69f8d5a9e77 0x1cd40c287769e7b) (w 0x63c39541858eae 0x44c1968d5a9e7f 0x1fea7a1c3c71e83 0xc9c6d64b5f96be)) (q (w 0x26ac2bb83029b5b 0x30ac1e38dad100a 0x2464360870311fa 0x1072181c5290d86) (w 0x1e2a20ec7fb064e 0x3c7a6d6c85b1b86 0xa640434dc3838e 0x3bf448288b29e3f))) (q (q (w 0x3bf63f887eb0eaa 0x17127a2c18f0fe9 0xa2437845c59dd2 0x188c5b28a630156) (w 0x1f1c35e86810c6e 0x295439d871708be 0x30240c181b9037a 0x1384606875d1dfe)) (q (w 0xc9c41988370b76 0x6cc47940ab9082 0x3c2428f41b9947e 0x1fda144cc0d14f2) (w 0x2ae0dc82890156 0xf1c1148f411c71 0x38e669c86108de3 0x1c8c3e386b51711)))) (q (q (q (w 0x3d0a378c6f10ece 0x1bc440187570452 0x6f452a845f1bce 0x138477f8c090306) (w 0x17146c480870156 0x253c6ad46f1981a 0x202462b89c3078e 0x1384378888310be)) (q (w 0x17146c480870156 0xa22055c1b90602 0x171452e80ab0372 0x1aec4eb87c68157) (w 0x362404389730cde 0x20cc3ae8e111076 0x8a479e41b99082 0x38e41938e550de3))) (q (q (w 0x13842e28c0d0372 0x1bc471c47678156 0x1d9c4018757065a 0x17140558c0d0372) (w 0x1b471c46f189c2 0x6e437887810ecf 0x13842e280ab181a 0x1b44b9874e8de3)) (q (w 0x131c35e86231a96 0x30240e98a5508be 0x30340dc8d3f1dfe 0x1bc46c4808709c2) (w 0x21c72c80ab0b8a 0x2ac60681b91b12 0x1e3a378c4e10b8a 0x13840dc86f10ece))))) (q (q (q (q (w 0x297460680ab0b8a 0x2ea404340ab8b8a 0x1ddc03087108373 0x25ce2e28d888de3) (w 0x1842055cf1b0155 0xe4428b49d78b8a 0x2ac7934ba9871e 0x158c50284c49bcf)) (q (w 0x19a41e382291b96 0x24d2502c70311fa 0x41c4684de79bce 0x1d040d2871c9c23) (w 0x25cc0434e559d96 0x1fda72ccde71756 0x9ec47c46f18de2 0x145c20184090b72))) (q (q (w 0x23e605584e1092a 0x3aae08e8eab1e41 0x1af457a8623011d 0x9fc13e84c50cee) (w 0x37341e38229140a 0x1e0c3c2877d0f12 0x2954043845f1d56 0x16ec27088f90b42)) (q (w 0x2ac6f38ba90b8a 0x168464048f9864e 0x102479c85b9140b 0x20cc24a85170806) (w 0x2ac6f388f90f02 0x15d430048f99cb2 0x10a42d082a50b72 0x1bdc036852b010e)))) (q (q (q (w 0x47461588fd0d82 0x1fdc3fe87771006 0x379c27088f90ff6 0xea247cce590156) (w 0x3742578103003a 0x760c187831cea 0x4741e382291ab5 0x1684043801d1e52)) (q (w 0x2ea4270832713ae 0x2ac6f388f91d66 0x175c5ed85b8803b 0x10245c880dd160e) (w 0x60c24a85170806 0x2ac6f387fd1cea 0x2f6c2d08d8097b7 0x379c47c8e59003a))) (q (q (w 0x747958852803b 0x29746f380ab11f2 0xaac73b401d8b8a 0x100c3d542b18562) (w 0x4744ab8f208f57 0x255e2eb8c5291f3 0x1eac2d0834b010d 0x125428b895717b7)) (q (w 0x746f380ab0f06 0x314e08d8ca092af 0x1c742d081c70a49 0x20d40368061010e) (w 0xacc15181b88a4b 0xa8c64041b997b6 0x2f6c50287aa97b7 0x100c28d85250372)))))) (q (q (q (q (q (w 0x2ac4ab84950a2e 0x1eaa0dcc01d1bce 0x145c69d83fd1b8e 0x16742eb84950aa2) (w 0x6e62e280ab0372 0x314c0b0811b193d 0x2ac00e851b0372 0x21042e28766803b)) (q (w 0x7600e8de70f1e 0x2ae3fb83271d51 0x12bc6068e2b11a1 0x5640bf41b981d2) (w 0x1e020acc0e911a2 0x115429c45259b86 0x28163618c1692af 0x1a925edcdcf182d))) (q (q (w 0x14ac243842b085a 0x1bfc47e88e9098a 0xf1c18186050dee 0x188c04583068607) (w 0x1af431d889d0606 0x36b408e8ecf032e 0xc0e2dd88710f16 0x200c3c4819717b5)) (q (w 0xecc29c4bdb90fe 0x6e42578a3f0366 0x38618080e101d2 0x117c629ccc11e41) (w 0x13846068c7d14aa 0x3c8415e8c9498fb 0x47431188fd060e 0x2ac3be87010dee)))) (q (q (q (w 0x18946608dac8157 0x32546298788992b 0x28fc0558b0f08be 0x171427086cd18fa) (w 0x2952055c0e1003a 0x13846068d3f152a 0x2be40c18f22952b 0x2aa42d28087050a)) (q (w 0x3c84262878b077e 0x23f4587845f0b92 0x181438086f70d02 0x3c92629ca3f09c2) (w 0x30422f85390306 0x31f65bd8ad90772 0x2a5451f8c530eee 0x742e284e10156))) (q (q (w 0x31f451f40ab81c2 0xc9c19687770eae 0x2ae27080e10156 0x2ac54ac1590a35) (w 0x3fc0b1808098a7 0x1c5c214873b0382 0x14ac13d80c101e6 0x2be444e852914c2)) (q (w 0x2a5c31d86c315ea 0x1df475983271d9e 0x138441a883d0fee 0x15742a48eb498fb) (w 0x24f43818c1717f2 0x15dc21786f715fe 0x2f6c1e383031356 0x16ca181c49b1e66))))) (q (q (q (q (w 0x16942178087050a 0x3c84554878b0f06 0x2aa6270845f0b92 0x29525edcccb1ce9) (w 0xff447e896b1552 0x181428b86f70dfa 0x31f41818ba9092a 0x740558c530a36)) (q (w 0x30aa181c4e10b8a 0x2f6a37ec9ab120a 0x23a41838c17057a 0x181438086ff0c46) (w 0x1ddc3fe811d09c2 0x314c63e8303100a 0xc0e00e80ab0a36 0x1b046658e6d182d))) (q (q (w 0x117c0538f2111fa 0x2ea452a830109c2 0x1ddc3fe801d100a 0x314c63e8303064e) (w 0x2ae00e80ab0a36 0x14e478983b9147d 0xc0e54a80ab037e 0x1e2a37fcef30e01)) (q (w 0x72c2874905981e 0x29540538ede8a1f 0x2ac1808c0d1e26 0x143e055850f003a) (w 0x38d438b8aff14c1 0x33d254ac835107a 0x60c3c58783120a 0x18045dc87249553)))) (q (q (q (w 0x3c8447e86f700c2 0x60c0e38a951552 0x38d47278f20952b 0xc7c1b84aa98efa) (w 0x1e0c505878895ff 0x2bfc3024a0b8f16 0x282c79088fd0dee 0x20d2505ca951552)) (q (w 0xd2c3c14a958696 0x16940438a9500da 0x117c2e48a0b0ad2 0x8841ba4a0b94aa) (w 0x10241fe8a0a9553 0x146c5d48495072a 0x171427083030a1e 0xbc2055c0ab003a))) (q (q (w 0x2954053830394ea 0x143e00e8301181a 0x3c8c0d981c91591 0x2ac419850f147e) (w 0x8942d2856e8a1f 0xa3c145808f010e 0x2be457a841d050a 0x1b0c34086231232)) (q (w 0x216c42a852b0d96 0xea2505c7fb064e 0x2d7c06b84af14e6 0x282c0c18f2b1e5e) (w 0x145c20184090816 0x138452a848f0886 0x10bc5d485c50b76 0x216c419850f10a6))))))) (q (q (q (q (q (q (w 0x21a205c01d0156 0x6c42924a0b8b4a 0x24541298bf68a4b 0x2aa43278e7706e6) (w 0x29542e485250c22 0x175c05588330a36 0x145c1fe8409003a 0x17142058ba9092a)) (q (w 0x63c79240ab8a1e 0x374074874d0f1e 0x296453b43738182 0x3004043440b832e) (w 0x60c1d48eab0a1f 0x6e460484af0f1e 0x188c18382bd06e6 0x11dc24787c70d7a))) (q (q (w 0x315c4a78a5508be 0xc042708c0d0eda 0xdce055880910be 0x142c0708c930f1d) (w 0x386055884106e6 0x117c0ac8a5b0f1d 0x2ea44358a55085e 0x217c27080e10a36)) (q (w 0x2ac44388091082 0x74c73140e1803a 0x123c1ca8c0914f2 0xdce4208c0d14aa) (w 0x11dc46a80e71521 0x72c29c83b30956 0x113c3948e61147e 0xdcc28581cb0a72)))) (q (q (q (w 0xdce07080ab1082 0x1d343eb8c35073d 0x1b0460b81830322 0x5643c78f2111fa) (w 0x2ea44358a5508be 0x217c27083730a36 0x2ac420801d110e 0x62479f401d81c2)) (q (w 0x38665480868157 0x216a0c8cc2310cd 0x3821b9c833085e 0x36b443f40e181ea) (w 0x142e1e38a0e873f 0x3b4a292c4551485 0x36743ae464f864a 0x6243c147c79066))) (q (q (w 0x1f5e72587fd0ec6 0x245605a80d101f9 0xe9205bc38f016d 0x39f43fe43a581d6) (w 0x2a9c0434a439caa 0x762e9801c94b7 0x1b5a539c9030615 0x23a476946d78452)) (q (w 0x76774801c94ef 0x21a548cbab00e1 0x66c3a74aa997ea 0x2ae0c280ab0e5a) (w 0x13120c2c0e912f9 0x1f641e383331982 0x1f7c3f587f10eaa 0xccc3bb4ac98fc6))))) (q (q (q (q (w 0x375c0ba86051d4a 0x1af447e86430dee 0x27d257fc107098e 0x50457f82b10d26) (w 0x304075817703aa 0xb3c66589cb12fa 0x362403885d70a3e 0x295422f84771592)) (q (w 0x7477f8c090306 0x303428d85c509c2 0xa240e98a908563 0x3bfc60482b11b12) (w 0xa2628d8c0d0b8a 0x1f7c3ec8efd0ee9 0x10ce21989848563 0x1d543ec87ed0e1e))) (q (q (w 0x26163ef87eb0fe2 0xea247bc8f71aa9 0x272c0bb84af1802 0x15520bbc1bd130a) (w 0x10c18b835f03f2 0x5dc15889cb0282 0x11dc2e685d714da 0x3c4639417794aa)) (q (w 0x6f439f878102ea 0x544219871b039e 0x190c31b89cb020e 0x216c77d83330e02) (w 0x1f8c3b087fb10b2 0x17340bb883310be 0x13840c18a550bae 0x146c606801d0b8a)))) (q (q (q (w 0x173476f40f18512 0x175460480f114aa 0x3c628d8c0d0512 0x6e20a8c5c514ba) (w 0x2a5c6aa4177830a 0x61666183330f16 0x6e611e81411395 0x1d543ec81850fe1)) (q (w 0x13840bb81b90fc6 0x1c40c1801d0b8a 0x32ca0bbcc0d0a36 0x1694038817714f2) (w 0x17342e485690ae2 0x302420481510bae 0x117c23b84430a3e 0x146c0788a551e12))) (q (q (w 0x1dc2038c5c5181a 0x1f42078c2cb0456 0x3c418c41518f92 0x49c0f440f18636) (w 0x5de6668b150086 0x2aa20c2c0091955 0x740438e011d92 0x1ec20dcc97300e2)) (q (w 0x5dc0ad8343001e 0xb3c2a8897d01d6 0x1c44b981b90bae 0x48c4bb41b98b8a) (w 0xa2609381ec8247 0x26ca158cad70e5d 0x23a43708c1706c6 0xd8e21786d90e06)))))) (q (q (q (q (q (w 0x232c09381e9062d 0xa220a8c7c902a2 0x64443542898256 0x20246aa88868887) (w 0x146e47b89aa88ef 0x2c3c22f8e4f0989 0x142a28fc4e1147e 0x24f438188910a92)) (q (w 0x1dd40cb8c170d82 0xf1c27087d902b2 0x1fc43f687df0fd6 0x58461a46378fca) (w 0x21c6c98bcd19be 0x1f9431b85d70236 0x1fa41e385770a3e 0x1f7c3f587f10fda))) (q (q (w 0x147e11b81e88237 0x30040bb815b063a 0x16a450d4637859e 0x46c36682d10c6e) (w 0x171400e80710372 0x1c416886368237 0x7408d87e30b8a 0x16a44eb411b8d9a)) (q (w 0x1c3a08dc1b90236 0x380403181b312ae 0x743ef8d79010e 0x1c451f85c50236) (w 0x27844ef81e88373 0xe940dc817702b6 0x1c42e28a3f1666 0x172452a415b8236)))) (q (q (q (w 0x21c0ac8e0082ef 0x46c038801d1952 0x3ac7858570803b 0x2ea44be81771666) (w 0x125428b83fd0812 0x742e2811b02b6 0x11540de8538803b 0x46e317867a80e3)) (q (w 0x5663a7819f0e11 0x56e58a80431999 0x2eaa0bbc8991aa9 0x174c00e41b9837e) (w 0x3c640ac401d9dd2 0x29547848c2c82b3 0x17164db8455803a 0x20ac42785330a9e))) (q (q (w 0x18de13a80868b93 0x1b43ea467b80c6 0x1ec62778f408ec3 0x22ca3e4c3c70452) (w 0x63438847d1927e 0x23de0898d5a9167 0x255e3b2832d0fd1 0x2ab24b9c06d0ef5)) (q (w 0x25de70e858905c2 0x1e1a4c2c90d1345 0x20324ebc72100c2 0x1bbc3b2497392e6) (w 0x1bbe3a287e90f0e 0x1fba536cb810a65 0x24e44444a7998be 0x24e627484f510ba))))) (q (q (q (q (w 0x5a2548c3330c09 0x12f43474169809a 0x124452a4a978976 0x153c415844708a6) (w 0x123c56044539c66 0x1e6a554c0e9095a 0x3040ba863b127e 0x1e340878eeb095a)) (q (w 0x60c3b5885d1552 0x292c2cf84e1136e 0x114c2e485330a72 0x21ec71985e50a9e) (w 0x8841b744539056 0x184460a8ce518aa 0x37420d841703aa 0x177424884ad0956))) (q (q (w 0x114c41581450bb2 0x20ac4838ce28b93 0xe8c15c8b1c8f37 0x172215cc5330f36) (w 0xae622982b90892 0x1fbc44b867715f1 0x1726083812b02ea 0x12450f825d1785)) (q (w 0x17c0438a83046e 0x17246f68a090fde 0x105c34a86f910ba 0x12b425580c101c6) (w 0x17742488889092e 0x10a40a285310bb2 0x7143a581831056 0x1c9c0e588070522)))) (q (q (q (w 0x105e22988850392 0x14cc52584fd1639 0x1e3415c84171056 0x14e424a81448573) (w 0x38cc41582b90a6a 0x105e3c68db70573 0xee419e82df0aa9 0x14ca24bca6d1602)) (q (w 0x30fc1dc826d13a2 0xdbc66f8bc70aaa 0x2afc2408453092e 0x20ac56c87610922) (w 0x38cc15c883f0f1a 0xd1c1ec89fa892f 0xb7c1788a871626 0x29d41ca84810c12))) (q (q (w 0x2afc2488cdd0aaa 0xba45c08ad90772 0x20ac20b808714da 0xf6671982b908a6) (w 0x101428c85ef1895 0x2c2c53a83950bb6 0x21a20bc82b0772 0x190c6aa8c6d14f2)) (q (w 0xccc30287010d02 0x13ec27e88890ed6 0x374565874b099e 0xe945bd83b50182) (w 0x13843cd8bd70306 0x124420b85330a72 0x114c442882b15b2 0x201c71982b90f1a)))))))) (q (q (q (q (q (q (q (w 0xbda15cc3d9092e 0x12440a283a90046 0x12b4257882b11aa 0xf6671982b901d2) (w 0xf642998bd70301 0xae471980e9095a 0xf660de89348573 0x256a229c2c51a19)) (q (w 0xa14403449781c6 0x146615c88690696 0x13722e4c0e319cd 0x10401e836f1702) (w 0x3a406e807f0106 0x2dec24883bd1596 0x20ac56c8555076a 0x338416f479b8572))) (q (q (w 0x1a923cdc79b0416 0x12b2243c487093a 0xfe42d8449d81d2 0x10d436086e10a56) (w 0x20fc1d18a5687f3 0x1acc1c483ed00da 0x37425f84ad095e 0x20a4439882b01de)) (q (w 0x1a963c68a99109e 0x37221d3c0eb074d 0x1b441f84af0746 0x17b4749495b8f1a) (w 0x10d440d89d19112 0x22746b9885d123e 0x1a43db882910e6 0x1b441f805f0e4e)))) (q (q (q (w 0x3040ba8107109e 0x21a41a58807032e 0x152c2af481b8572 0x9a4440857910f6) (w 0x21724fdc225047a 0xc7c272831b0bf6 0x1a044748d550a56 0xd2c40386eb0dd2)) (q (w 0x1ba615c8869086a 0x15e44448b791101 0x27ec37485b10afa 0x1ba615c8869086a) (w 0x29f458d84a91d31 0x1dac42e85fb07be 0x1a3c3098109022e 0x206c3f786e9123e))) (q (q (w 0x38c0ba8695020e 0x228c381895b0182 0x1edc4148873112e 0x21a41a58807032e) (w 0x19403485ab0572 0x20fc1d3805f0e4e 0x426427878d00da 0xbf40f882510b5d)) (q (w 0x23046aa868905f6 0x21cc33b86e107f2 0xd2c40387b71052 0x1d2c08482b910d2) (w 0x201c0cb8a990d4a 0xae4434878d0696 0x12446b783888213 0x12fc256854f0d66))))) (q (q (q (q (w 0x295a077c0ef01ba 0x257417b43898a9e 0x1b441f83a707f3 0x424442855104ca) (w 0x12fe54c878d109e 0xaac1ca85dd1785 0x112c211808307aa 0x20ac036883f0b3e)) (q (w 0x21a41a586a58f1a 0x376c2a785510572 0x3ac07186950d26 0x2214077878d097e) (w 0x20a454c884f0212 0x3372077c82b10e6 0x42617984ad05ca 0xf2c1728c491785))) (q (q (w 0xd2c04382f705e6 0x2f0a25fc2b910d2 0x21c6248c1d05be 0x1ace15c88690696) (w 0x2b9466e8a8315b1 0x38c34a8bc70d66 0xd2c043882b01d6 0x12fa359c2b910d2)) (q (w 0xd2c04382f70416 0x1acc25fc2b910d2 0x184212883e8d67 0x105c1da8bc104da) (w 0xba42ee8a7506de 0x3a43c686b3187e 0x21a41a58087097e 0x38cc40385ab0572)))) (q (q (q (w 0x9541748bc2882f 0x2214151836f0aa2 0x21a41a58087082e 0xa8c13a88070572) (w 0x21c20b88850b42 0xae443488070696 0x24e46338e5e882f 0xe543d5816d0ed6)) (q (w 0x176c17585dd1112 0xbcc060854f05d2 0x1fbc468878d05ca 0x79c11b803f0086) (w 0x38cc15c886908a6 0x2d6410785a11056 0x8b42e481e6897f 0x83c5ac84bf1786))) (q (q (w 0x12fe4158e330416 0x9da359c0e30d29 0xfc225fc5a1097e 0x37b21f8c3f30a92) (w 0x14ac1f88a971642 0x225c36a869f0d82 0xfc6217863b0c7e 0x158438186e1145d)) (q (w 0x273c34785790786 0x12f41f8817500d6 0x339441f43c38976 0x1edc41488730786) (w 0x21ec20b82b910d2 0xb5c0238225110a 0x9d40238ce48787 0x38c34a82770416)))))) (q (q (q (q (q (w 0xfc625f8e3301d6 0xc1419385db1111 0x1ac00186630582 0x285c36581150c46) (w 0xfc441f842f114a 0x22045e182d70786 0x8dc11d822d0fde 0x9dc1058275044a)) (q (w 0x1a5401b87b71052 0xd8473a80eb01c6 0x1d2c15c8869082e 0x38cc074878d01ba) (w 0xe25f88850182 0x8dc09e8b5104e1 0x1c9c1dc879a85af 0xb5c16f8da50aaa))) (q (q (w 0x2b6425484911596 0xc30785a7107e 0x3a407580e30d2a 0xe25f882b1c66) (w 0x3400185b505e5 0xf2c09e83408787 0x12fc1e18a83190e 0x83c1058e3305e6)) (q (w 0xf0e006800305ee 0x83c1e18ce703cd 0x20ac719800305ee 0x1dac2148da08007) (w 0x21746438121099a 0x1fbc571892d0d2a 0x9b47198a0111a2 0xae443482f7041e)))) (q (q (q (w 0x38ca1e1c27b082e 0xc1e183f181d2 0x9e411b85b48787 0xfce00685a705e2) (w 0x108c12e80750575 0x2c7453a40758092 0x105c1b08075055e 0x38cc00680050b4e)) (q (w 0x1d6001826b0416 0xabc1ea8b1d18c5 0x12fe00680051056 0x2f0c25f8c390845) (w 0x9ac10585a70532 0x12fe0018e3307e6 0x12fc03a804519c9 0x1d62d383f30416))) (q (q (w 0x38cc1f9c0eb0d65 0x3a5a03ac075097f 0xbac0b64549810a 0x534083876b009a) (w 0x2f0c1b38175063e 0x138414b86810c86 0x16cc6fa87270dd6 0x9ec217822100c2)) (q (w 0x105c3c681970006 0x12fc41f82b910d2 0x5361e180c100ea 0x53444282a51b4d) (w 0x1e340018075107e 0xb945e140758786 0xbdc10582f30532 0xbca0a6c0750006))))) (q (q (q (q (w 0xf2a175c07505ca 0xbcc00682d51246 0x53417b82eb04da 0x144a25fc00300ea) (w 0x76c4448101077a 0x254c0b38af902da 0x385405180990fde 0x37bc1b384bf03ce)) (q (w 0x96c12e87270872 0x22141758bc3052e 0x82c1078e33029a 0x65c03a82f705e6) (w 0xc13d83c30f1a 0xd8415c88691056 0x2dec2aa4003882e 0x2662568e3280eb))) (q (q (w 0x33b20a6c0c30c35 0x14643e6412f825e 0x3ba175c0030faa 0x1214175852d097a) (w 0x10fc44283950a32 0x224c214844b05d7 0x374023874b1d0a 0x21a44158e3307e6)) (q (w 0x20fc02f87270572 0x1e3400187d500da 0x3543a543c387e2 0x21a40cb81a90f1a) (w 0x1d82242c4170572 0x3a4c42e44bf8006 0x15dc0f88889147a 0xb7417e85af04a2)))) (q (q (q (w 0x1b840ba836906ce 0x196445186210cee 0x105c3db882910e6 0x38cc1f980430c1e) (w 0x168c440836d0e96 0x1464034805f0e4e 0x12fc41f859f110a 0x1f5406084850786)) (q (w 0x144c54645b58006 0x43c08e876b0fde 0x2224749885d163a 0x183c41585750aee) (w 0x167c44285a31102 0x284428981d88cc7 0x10a418f84210c1a 0x25ac33b85b306ce))) (q (q (w 0x3a4c31f8897163a 0x15dc331888902ea 0x9a42a586d30aea 0x146402f87270b6a) (w 0x167c43d8881110a 0x11c25f883f0b46 0x38cc1f9803f0086 0xd8415c882b02e2)) (q (w 0x30400187d5082e 0x12141e1860f044a 0xfc43c643c386da 0x22221e1c3c307e3) (w 0x85413444bf924e 0x112c22282ea842b 0xae4434882b0852 0x3743a58171090a))))))) (q (q (q (q (q (q (w 0x1f54036883f1c66 0x3ba175c3f10006 0xae443484bd0976 0x36c2077c0030faa) (w 0x152603486270a92 0xc8c19884bf0fdd 0xc7c083854903e2 0xd9c0ba82dd05fa)) (q (w 0x1a04321863106d2 0x105c3db882910e6 0x121406080030faa 0x1d2c077806f0786) (w 0xfc40b88e3301ba 0xf0e2bd85ae85bb 0x28f46b089d110b9 0x41c3db882910e6))) (q (q (w 0x12340428684897f 0x230408d80f8810b 0x3e417d8dd081f3 0x20a443984bf010a) (w 0xdc06084170f6e 0x1b441f806907e6 0x3bc16e86cb0a52 0x1d2c00187d50a32)) (q (w 0xfc40b88e3301ba 0x21624282b910d2 0x1a2401380af01ed 0xbf40f886271b62) (w 0x18bc33b836905f6 0x2140ba863d112e 0x10d416e86eb0786 0x146407787bf086e)))) (q (q (q (w 0x21a43db882910e6 0x121406084170572 0x3743a5806f02e2 0xbac534888100d2) (w 0x1b441f8e3307e6 0x9e1f880030faa 0x154458e80350d49 0xae401388851d9a)) (q (w 0xfcc0b8841706c2 0x1b441f80dd01d6 0x38cc1f880030faa 0xc3ea83f11bb6) (w 0x2162c78b42804f 0xc1d3855107f1 0x36dc54c884f004e 0x2be00187d50f1a))) (q (q (w 0x20ac71983890959 0x1202077c393004e 0x12b45d98abf1db2 0xc0778e33095e) (w 0x62001c0af004e 0xed46e440af842a 0xc71980ef895e 0x17e42454003804e)) (q (w 0x1c451f4027826a 0x16944cf40f78a6a 0x46e1998d5481f3 0x2faa10acb6919e1) (w 0x139c26242b98272 0xb3404e831c85bb 0x83c16681e685d7 0x13721e1c2f705e6))))) (q (q (q (q (w 0x182c4bd835f02c2 0x17d458a82cf0d9a 0xfce03c845c87e3 0x109421085a30b95) (w 0x2f6220bc53107f3 0x1adc265443581ce 0xf961fe83e4890b 0x3242245c8db0309)) (q (w 0xc6a246c245000a 0x3a1402444bf868a 0x14c61ef84cd0a33 0xc222a4c5a11339) (w 0x2ba2126c251049a 0x3ba4408425189f6 0x16d64798db88af7 0x5a23dcc2d08f5))) (q (q (w 0x2e422e5c011002a 0x182e667860f0bb2 0x35142e985e11785 0x18be2a8858f0c4f) (w 0x122313c5510c4d 0x17641ca83d5099a 0x7d42dc825304ba 0x167c2a7862f0c4e)) (q (w 0x279c2f78b4084bb 0x9742cf85b91466 0x189c12980850532 0x2162cf862f0b72) (w 0x174c04289751c65 0x1082042c5db0b3e 0x21604283810706 0x36bc1c183811d79)))) (q (q (q (w 0x17843f44085810a 0x8c0028f0284bb 0x31aa313c59f0c56 0x2fc21fdc56907f6) (w 0xd142c9462f845e 0x18c625181748b27 0x16e2331cba7010d 0x2c52342c44b0b3e)) (q (w 0xf7426f46898bea 0x1d7c592877e8d2b 0x2b5c49088e68d4b 0x3c1c47346b381a6) (w 0x21143bf89f301a6 0xdc4174862c8d6f 0x5e60c181790c2e 0x60c0bc833706e1))) (q (q (w 0x185c59d87a08c2f 0x5e60c181791cd6 0x68c0c486b70e79 0x5e43fc81250336) (w 0x5e459281248c2f 0x2c3235bc6170ebe 0x35fc3bf46e98052 0x1ade0bc87f90d6e)) (q (w 0x65c39e86b30efd 0x1d7c35b88450352 0x5e409287f90c2e 0x60c5098d6282f3) (w 0x6843af81950efe 0x5e44228e830e32 0x3a0c0ca877f118e 0x5e438c8183108a)))))) (q (q (q (q (q (w 0x185e0c188c6832b 0x64c3fc8d871abd 0x5e438c86170efe 0x61c463877e8c2f) (w 0x1c640c186170ebe 0x35943bf461782f2 0x1430b873d031a 0x185e0bc87190306)) (q (w 0x1cf40cc8dd30ebd 0x6540bc87191296 0x60c1ba821f0c2e 0x6340e8873c843f) (w 0x5e438c821f0efe 0x237c39e41d1832a 0x1d7c0c381990efe 0x5e438c81d11b06))) (q (q (w 0x6660c18371032a 0x1fe40cf81930d49 0x1c640ca8199024a 0x97c5ef417982f2) (w 0x66621c852a832b 0x14cc0e8c5d90289 0x132627484c8843f 0xc5a146c2910519)) (q (w 0xba418cc3190912 0xb2c0fe85f50b3a 0x12cc25a868e8597 0x12ce08984c88913) (w 0x132626b8c2109b5 0x3a0230bc5c50a65 0x82c67c46a5999a 0x1ade18782f28d67)))) (q (q (q (w 0x3a02393c5a519f9 0x1acc12a86b713c2 0x1acc3448e808d67 0xf0c02186a48d13) (w 0xf0e34486b3104e 0xf0e1e189db1d01 0x2bac44f86cd13fd 0x1a9a344c2370472)) (q (w 0x17d467b868905d6 0x3ac35346b38786 0x178c42646b781c6 0x1acc44283c30d6e) (w 0x21344f08da28d67 0x141e180e91e02 0x3a0235bc6b3046e 0x1f4431d473d95d6))) (q (q (w 0x6241a28175110e 0x216c17487691c86 0xb5c43f81070256 0x183c2d2883d063a) (w 0x8dc06082751506 0xf0c176878b0d66 0x1adc402873d0416 0x96c1748e428e97)) (q (w 0x1a9439e820b0e96 0x2c2a352c6b3046e 0x1c94030883d1126 0xc5430782a1008a) (w 0x17742eb86e706de 0x34a466d8e43066e 0x1cf4176820b0d4a 0x1acc11b86b70f16))))) (q (q (q (q (w 0x4743f643c38786 0x39b43fe46a590b6 0x1ade14282688d67 0x1b9e1b88c8306e9) (w 0xfa239ec9031321 0xa3a5c5ed0bd6 0x117c265475f8bc2 0x103630f840c8ec3)) (q (w 0x187e1f0823b1a09 0x2c5a3b5c3dd1b79 0x10346aa478d813a 0x1e6e0168100881b) (w 0x23923d0c1c11835 0x169445c47b781b2 0x1f4609381668f9b 0x1f23eac23d17a5))) (q (q (w 0x30e403f402b8056 0xe4468047ef8d26 0xa643b847f98aaa 0x9ce161827317c2) (w 0xb340f582cf1bc5 0x201c0758e3c900f 0x1e0c0c786b2900f 0xd9a359ce750e82)) (q (w 0x2ad43c748119b82 0x206e3c4877d0f16 0x20a65e48d0f04e1 0x143628685ef0b25) (w 0xaae155875f1129 0x32fc01e808704c6 0x163c1a282310682 0x15443b8459383f2)))) (q (q (q (w 0x201c16182cf0b26 0x8dc13945939a26 0x20ae52a8e3284e7 0x13c01a844b00fd) (w 0x38cc44a80dd15b2 0x1466e82ab0ebe 0x1dc42a78d130022 0xb0c2c980870aa2)) (q (w 0xbb44038273059e 0x371475c8d0084e7 0x164e0748e3c8557 0xb8c433427384e6) (w 0x96c110877085c7 0x17ec09e89bf05ae 0x201c00880050586 0x20fe248848085af))) (q (q (w 0x4416782d715b2 0x164c403800501da 0x38f216bc087059a 0x1fe216bc2d701ba) (w 0xbb4138884d8442 0x213e403823704e6 0x2ac2ec82230129 0x154c28940958306)) (q (w 0x8f410a485d82d6 0x21a61188262842b 0x21ce44382851011 0xb5c73d875f1cad) (w 0x1e0a16bc2cf0b26 0x2ebc3fe487b9862 0x88c110807a9103 0x23240958ced009a))))))))) (q (q (q (q (q (q (q (q (w 0x219a442c1830fae 0x2322444cbed194e 0x25b244ac18300f6 0x14d244fc13d0256) (w 0x88444a88a59b8a 0xfc0c185930446 0xb0c40382310ee2 0x225442e8094912b)) (q (w 0xc4c118803f0ee2 0x164c40380110586 0x1f5a01fc18306e2 0x17bc18d812b0c92) (w 0xaaa189c1830022 0x1f5c464812b009a 0xdc401f8313114a 0x60c16b8593100e))) (q (q (w 0x201c4528884807f 0xc4418681830b26 0x2541a042ab807e 0x201c16182ab068e) (w 0x1b9c01f830f0b26 0x274c076403f8306 0x2524536861119ba 0x21c07a8df2812b)) (q (w 0xb5c0028311012a 0x201c00885931052 0xb0c16782cd05da 0x254426836e812b) (w 0x2a84491409584e6 0x8d409e8b09016e 0x17bc1a08e51119e 0x3074110833d183a)))) (q (q (q (w 0x241c27d8b1c816f 0x2dc4a4821f01da 0x20a404a8c1d19e6 0xbb416182cd059e) (w 0x9cc4038011000a 0xd0204ac2d70b26 0x241c2a983b5082e 0x176432481450a66)) (q (w 0xfe41a040b78022 0x3d61dc8553076a 0x88c4fa875f1161 0x3d455083950442) (w 0x4430885a7010e 0x30a207ac5d90bde 0x22c2111c005027a 0x106c3af82210106))) (q (q (w 0x1a4c58e8acb1542 0x169c043800501da 0x176407a822306da 0xb3c04a80b70c22) (w 0xb34403859305ae 0xf7c42b40b78bde 0x1341128a3d0092 0x41c390801903e2)) (q (w 0x1a43b2832f0662 0x46c1b3817500be 0x1bac340865b0c86 0x21b414285770b5e) (w 0x21f43c3881d0f5a 0x1d7c7408d351002 0x201c06087f90426 0x164c04a8087007e))))) (q (q (q (q (w 0x213c16b8b73059e 0x357200cc273016e 0x256043803f9532 0x2de002804f05dd) (w 0x1dc42a883cb05ed 0x3d600c82c3059e 0x211208dc2390e4d 0x8644f342358bca)) (q (w 0x43c3188abc84e7 0x2a42155c8fd112e 0x1e1c15582cd8dee 0x179440084ef0bca) (w 0xb5e14b80868557 0x72c30284ef0fcd 0x32bc1b78375063e 0x126c2f28a990bae))) (q (q (w 0x13bc30242ef9232 0x126c18087e712ae 0x27f431d89190bca 0x2444545430d823a) (w 0x72c1b88375063e 0x18ec33582ef061a 0x4744a4874513fa 0xbbe2f28e2310c6)) (q (w 0x156425383990799 0x13b434786030972 0x119479084cb09d6 0x18740f186990002) (w 0x2be453182170496 0x2464356867715ea 0x18ec31e8897127e 0x4742f180c713fa)))) (q (q (q (w 0x85c48d4001864e 0x180c57a8af9049a 0x18ec44b89190cee 0xc9c2f2886d0f5a) (w 0x92c462889c8497 0x20743d683090002 0x2004193811d10da 0x92e15e85e505de)) (q (w 0xbfc16086610ccd 0x2be4064821705b2 0x19dc44e89fd15ea 0x92c33786690c42) (w 0xbbc400811d0bc6 0xec4347424b8bca 0x14ec30d80250852 0x13ac276803b0206))) (q (q (w 0x1d1479084cb09c2 0x32425080cb0946 0x22744fe80c1094a 0x19bc33586210d76) (w 0x20743d6824b060e 0x388c431811d10da 0x17941778801064e 0xc240008306804b)) (q (w 0x1d144fe863b0cd6 0xc9c3f38025038a 0x218c17788010556 0x1eb424d811d1c46) (w 0x17944368787103a 0x964de82f68003 0xee02383f102f9 0x2d740748aed1949)))))) (q (q (q (q (q (w 0x1415a40c98b4e 0x92e2d382b48197 0x169c4e080790999 0x2c2c58e8c5880f3) (w 0x169c491424d803e 0x336c1058cd48557 0x297a15ac2f705e6 0x278c73988d7082e)) (q (w 0x20c2160c1f90dce 0x20e425682ef8bca 0x31241e585c71266 0x82c17280a70ee2) (w 0x1df217fc2f705e6 0x190c0748b570436 0x180c2f287011062 0x32a471a86cd1d62))) (q (q (w 0x60c41c831f04aa 0xdd41b78ae51082 0x7f414a8c491b26 0x86e3ef82ff0182) (w 0x20e468f85d70ebd 0x2f22186c21b0416 0xbc404f880d187e 0x136c23982ee861f)) (q (w 0x2fb46ca88330be6 0x72c0b0877d106a 0xd740e381b102ae 0x174c0c187df1082) (w 0xdbc41c8a151d4e 0x86c186830f06ea 0x21f20abc2ff0182 0x62f28e0b0002)))) (q (q (q (w 0x169c2eb899d18fd 0xba4572421b86de 0x24cc1b7821b0c12 0x9341578ce48437) (w 0x2b942ee8c591a1a 0x169c00f82ed04d6 0x30fc625401f8536 0x176c656401f803e)) (q (w 0x32b200fc5a7003e 0x169c10d801f0bae 0x109a00fc2ff02ae 0x3a411a4157916e) (w 0x86e43186e50f06 0xa6e176821d0b11 0xa9c1b88ead1d4d 0xbc459f81bb055a))) (q (q (w 0x3a9c12d8eac855f 0xbc459d837106ea 0x3a9c6e58b6085df 0x37ca17fc7e5063e) (w 0xdbc15682a71d5a 0x286431d866b05fe 0x71c64c87e50ec6 0xabc177818303a6)) (q (w 0xaf4060834b00de 0x1c0430142ad85e2 0x21ac221832d0f9e 0x17c3c181b10ec6) (w 0x1f9438e88650452 0xbfe1b7827b0696 0x24143a7832d16e9 0x1cf450c430d8f16))))) (q (q (q (q (w 0x60c1868d91061f 0x72c15e80c11a92 0x6fc186c671037e 0x312c51d85d305fe) (w 0xbc41b7827b1cba 0xbfe043829b055a 0x5d2189c09f12bd 0x2dbc2bf8c4714e6)) (q (w 0xaf4060830d1a12 0x174c0df81cb0306 0xbfc753821b1476 0xa6c15682f10696) (w 0xa6c1568567010e 0x3444134421b810e 0x221c182866d0cae 0x1c8a14dc9c30fe2))) (q (q (w 0x1bdc02f8725173e 0x2dbc62383050cd2 0x34bc3c442ad9a12 0x19543358dcb060e) (w 0xab46a482ff9a9a 0xab60e981cb037e 0x864186c25b0ee1 0xc7c14d82ad06ea)) (q (w 0x1d3a14dc2bd0402 0x30f442842ad9b22 0xbfc196874d0f1e 0x353432c8621055a) (w 0x74c0e581bf1a92 0xdbc1b8827b0306 0xb8414d42ad9292 0xbdc1008087055a)))) (q (q (q (w 0x86c62182f3057a 0x72c1a883708537 0x21c2e9803e855b 0xfe14d821b1886) (w 0x2cec6ac8d470ee1 0x86455842ff83a6 0x6fc01f432f86ea 0xbcc14d82ff065e)) (q (w 0xf2a01fc21b05ee 0xbdc01f8b791476 0x21aa01fc21b05e6 0x19ac2e98305065a) (w 0x8a413486550ebe 0x2b9214dc8630402 0xa6c4328b791476 0x22340d8876305ca))) (q (q (w 0xbcc15e82f7065e 0xfc43387e50436 0x86c52780870696 0x2cec170830c8363) (w 0x1dc214dc37106ea 0x432153c219054e 0x31c4228aad1476 0x1dc41a7886b061e)) (q (w 0x1d8c17982bd010e 0xdbc10e87e50f06 0x60c0d882f7054e 0xa6c0e68741038e) (w 0xd2c01f821b05e6 0x86c17982e5010e 0xfc0d887830dca 0x20d201fc0870696))))))) (q (q (q (q (q (q (w 0xfc1a580c78372 0x7c2b3801f010e 0xdd414d8a8a821b 0xfc41a810d03a6) (w 0x7e00f80870696 0xbdc15e80c1061d 0x174c556403f85e2 0x31242ed8d1e821b)) (q (w 0x6e650a83708363 0x271c178831305ed 0x16dc322421b803e 0x167c17682c5058e) (w 0x39a41b7429b9516 0x10f4313429b8536 0x25dc2dc8a3b0be6 0xdbc2c4877104c2))) (q (q (w 0x57a130c9c70b3e 0x86c14d82610552 0x235c212421b803e 0x7c2a8821a84c3) (w 0xba41548d1e8437 0x35dc478837106ea 0x2a5410d8087003e 0x23d210dc0870436)) (q (w 0xa8c3cf429b8182 0xa8c49b85a117aa 0x7c10d85a112c2 0x31ec1618a8a803f) (w 0xaac66f81b08437 0x37ca0d8c01f067a 0xcf41a5836f19a2 0x6c60d88087003e)))) (q (q (q (w 0xa9e1b7884d0675 0x3d4154c21d05e1 0x332415383391a76 0xaae043834b16e6) (w 0xc4419b82a91a75 0x20d415582a70672 0x7c0d880870696 0x17ec1268e7a8553)) (q (w 0x259c2eb85dd04d6 0x83c66c833706de 0xad407a82f10416 0x7c0d882a919b6) (w 0x3b45878b0a8363 0x9ac2fd8d03107e 0x259c2eb85db0bba 0x83c66c833706de))) (q (q (w 0x6fc00c82f10416 0x1b9c4a48cdb056a 0x9ae0d8801f049b 0x42458780190605) (w 0x2d2c4918e15107e 0x6fc0e980948213 0x6c4084826b0dce 0x6417b4095803e)) (q (w 0xb04063410985e2 0x210c60e825f04a6 0x21c29180190796 0x6c437381d304d6) (w 0x7c08480950c1e 0xc6419e8c1484a7 0x24940638b731992 0x148c04a860f04a6))))) (q (q (q (q (w 0x1b9c0e9826b010e 0x25600f81090362 0x17d416789250c81 0x25600f8109012a) (w 0xcdc1b789371515 0x3d467d855119b2 0x7c5298109198e 0x7e42c4401f812a)) (q (w 0x8745754095859e 0x362416580951a3e 0x25650d859f0bea 0x23240d3894702fd) (w 0x31e0c180050e22 0x69e011802113b5 0x6c617582550f19 0x7a40f6838513fd))) (q (q (w 0x17d4666878d04a7 0x6c412189fe84d7 0x342fa82eb0142 0x33dc710424392fa) (w 0x5d431d8dd51066 0x1d74420877d0312 0x272c083831f0fee 0x7f41a282cf0686)) (q (w 0x1622154c5f5003e 0x7e406082a90b4e 0x3a470d42a9859e 0xaa409a813901ca) (w 0x7f41a283431396 0x90c16785f5003e 0xb3c013803a8553 0xee4f0825313c2)))) (q (q (q (w 0xec09a81391c35 0x7c07280e905d2 0xaa412182cf0bea 0x389a01dca1b12fa) (w 0x7b44ff82ab870a 0x174c1af42b58486 0xaa400f82b50256 0xad650d82e912fa)) (q (w 0x377c329820115d5 0x22ec0a288471a82 0xb0607684a90842 0x88c3a881650209) (w 0x3741f8897b15d6 0x16a44ff86f50582 0x277c11b86cd010e 0x89412980470022))) (q (q (w 0x90c00f82b513c2 0x2544be82a9063e 0xb3c50d82e90076 0x9aa01dccf70bea) (w 0x25f401d815b19ee 0x416719803b8bea 0x183c27d821f04a1 0x87e2a9858882cb)) (q (w 0x2d12111c1391dad 0x422128c39108d6 0x167c7624253841a 0xad610682608553) (w 0x1d5c3bb81870e21 0x16946b4418782b2 0x56e2fa815a8583 0xb2a161c5f70d29)))))) (q (q (q (q (q (w 0x17e43ea42c58b42 0xb2e2fd8a0c858f 0x251a17fc11f0fa5 0x8b446c43039d5e) (w 0xc462ce83d6861b 0x3afa0adc15b04d5 0x2534503426b803e 0xc660028a008627)) (q (w 0x3c20a8c5f502a1 0x13bc7a140f18bea 0xcbe2d38530865b 0x35ea097c5fb025d) (w 0x65408d41cf839e 0x2de0fc80b68237 0x258a0cac6e705dd 0x5c434342ef8b76))) (q (q (w 0xce61c089088663 0x3c3219dc3911e11 0x7fc0c243418bd6 0x7fe2d38b2a830b) (w 0x1daa1a8c3850711 0x3ba422a436d8b46 0xe262ce848a8703 0x95a07bc1af01ed)) (q (w 0x3ba42e2425783f2 0x85657082148733 0xc421d8c1bd1af5 0x17ec5c743118bee) (w 0x8fe2fb823e879b 0xd0219dc38d0675 0x441b643418b3a 0x92e002824a86db)))) (q (q (q (w 0x95a1c6c0d90f35 0x3740774257852e 0x856163821481df 0x3b72163c4fb1c3d) (w 0x55405f43d7827a 0x5560368c98817f 0x326a139c1fb04e5 0xfc62088ca7037e)) (q (w 0xb7a1fccc7b13cd 0x106e6248d2d0ba6 0x275a22ac2e91a59 0x8844c544658bca) (w 0x2c2c2aa85d703f2 0x7c208845b0772 0x74c0df84648917 0x7a232c01f128a))) (q (q (w 0x353c3af44a380c2 0xfc2998a75181a 0x128c38387290e32 0x72c245846513ae) (w 0x25140c181bf03a6 0x35e4482403f803e 0x138460684cf14ce 0x14cc30b8087164e)) (q (w 0x1dfc3c7877b00c6 0x148c01f8c9907e2 0x72c24584650822 0x7c4a281bf03a6) (w 0x74c0df801f1746 0x6fc00f8ba1128a 0x34b201fc94503a6 0xcde261836f066e))))) (q (q (q (q (w 0x93601f824d054d 0xcda153c2431435 0x424126836b043a 0x2ef201fc945007e) (w 0x74c1fc8d2d0416 0x31ec60e834f037e 0x104401f836f06ea 0x3124556421d803e)) (q (w 0x174c13985db1a5a 0x28cc163860c849b 0x3944624825f15ba 0x8640df85db1a5a) (w 0x424373833d0bde 0xfc156821d049a 0x21c1a58b7e807f 0x106c00f803f06ea))) (q (q (w 0x93410ecc7b183a 0x85426a83e4849b 0x97c52f85a919e2 0x39446968add199a) (w 0x864308826d0436 0x934084833d0bde 0x86e00f8411043a 0x173417684b10469)) (q (w 0x7e460a858911ae 0x21c1a5886303fa 0xf2a10ec03f0436 0x93610d85891d5a) (w 0x1e0c1538db506b9 0xdbc1ba87a9149a 0x7ec10c820d182a 0xd2c00f821d049a)))) (q (q (q (w 0x87601f821b010e 0x7c10e8b931759 0xfc043834b1032 0x304461f8cac843b) (w 0x93617b821d0b4a 0x42410d8c3f15c9 0xa9e5e5836e84e7 0x175c084824d178a)) (q (w 0xa9a126c21d04e6 0xa5460542a78212 0x9346548e27054e 0xbdc04f82730bae) (w 0x260204fc21d05e2 0x1b243c986bf085e 0x192c3d487bd0d4e 0xdbc0c1899d0c1e))) (q (q (w 0x364c14a8cdb0c5a 0x86c00f85d71a5a 0x1b3404f820f0416 0x2c2a126c21d007e) (w 0x38ca0f3c1e70716 0x17740f382739a1a 0x86c1268c150796 0x79e10e809f041e)) (q (w 0x28e410d83cb04e5 0x87404f81e70b4a 0x169451c820f1a46 0x27e10e809f03ce) (w 0x3441f849d1c65 0x3a462141e7813e 0x21c654884a843b 0x21143f0834b1bc2)))))))) (q (q (q (q (q (q (w 0x21da126c03f003e 0xd2c6f080871952 0x9342f288630fd2 0x9362ef803f003e) (w 0x382c12681b70fcd 0x6de0f3821d013e 0x79e3f485e50fc1 0x32a40e189811d3d)) (q (w 0x79c71985df0fce 0x86c1a58bed010e 0x38b410e801f0822 0x6dc514821d007e) (w 0x7c01f8e66836f 0x141458f41e7836e 0xc4c5e480dd072a 0x2d5c2ea84ad161e))) (q (q (w 0xfc2eb85f308e6 0x1b3404f800d0022 0x1d7c2f28719043b 0x79c1a58087036e) (w 0xd2c0438a370e42 0x310c38c424d83ce 0x37dc6ca88a90182 0x128c394824d0e36)) (q (w 0x79c00f841117da 0x38440d424d8436 0x14ac362875f12d6 0x86c00f84111862) (w 0x38410e877e84e7 0xd2c043875f0bca 0x9343c382730f0e 0x10440f38bed036e)))) (q (q (q (w 0x6dc00f8ba3003e 0x6de331801e81c3 0x21ac653819114cd 0x9ec2fd896d1bea) (w 0x34b419b896719de 0xf0c66d8ad10416 0x27c10d81b7046e 0x42401f801f0822)) (q (w 0xdac19b419181c2 0x8dc427820b062a 0x1b9c084821b125e 0x16a20dbc09f026a) (w 0x1f1460a8a1b13be 0x4240c88135036e 0x86c00f841101c2 0xd2c0aa40e1813e))) (q (q (w 0x6ec037801f010e 0xcda0aac0e10dce 0x4240aa820b0542 0x13c3f7415581c2) (w 0xba44898d2d04de 0xdbc04f80050416 0x3841508375039a 0x9c4116835c809f)) (q (w 0xdd40e3804f142a 0x27c10d82a106de 0x1d8a027c15501c2 0x3040e38c99061e) (w 0xbdc0ca82af057a 0x6463f2806f05e2 0x28cc0fd81f90d9d 0xd2c435819112ba))))) (q (q (q (q (w 0x3840aa804f010e 0x27c002821b007e 0x8641748912809f 0x3860028a3304da) (w 0x2f24043834b16f9 0x38417881950372 0x13c0c1837106ea 0x34008803f003e)) (q (w 0x2df400f403f813e 0xdd45bf801e809f 0xacc027409f8696 0x13e1a5809f007e) (w 0x13c0438549126d 0xba468e409f807e 0x27c13a896101c3 0x21c15189370b42))) (q (q (w 0x2b52027c03f009e 0x104474d409f83a6 0x25140df809f003e 0xfa0aac03f009e) (w 0x5541b7825511b2 0x294c66380f48323 0x27c5de4195807e 0x64400f8411037e)) (q (w 0xb840e5819506ba 0x25140aa836f14a6 0x14ca00fc03f009e 0x154422a404f8732) (w 0xfe0aa836f007e 0xfc0fc81910b11 0x4638401f803e 0x27e0748ee2807f)))) (q (q (q (w 0x16141fd8e530b71 0x25fc04341118222 0x1ca40a9871a82ab 0x1dda0c8c70f0e22) (w 0x1e043ba878f02a6 0x6de08e8cb8832b 0xd020dccc3b10bd 0x2eb404341118222)) (q (w 0x19ea0dfc8350377 0x2fb40c841c7844a 0x2cb436d41918e3a 0x1e2c14887088397) (w 0x21020cac1950eee 0xccc3f841cd89ce 0x20ca0e9c94f0eaa 0x32f43fd41cd839a))) (q (q (w 0x15ec77b84aa83cf 0x6bc55742198936 0x13745ca84de835f 0x87619383f68437) (w 0x3a3a126cc8d1e59 0x4cc3cb426d87be 0x31c1264133826e 0x6843ab88c90306)) (q (w 0x7d2063c7fd0e22 0x7c09241a1874a 0x1ff40cf871c824b 0x1fda0cfcc190ec6) (w 0x2b6a126c805085e 0x10bc3f6426f87c6 0x2740f685d084e7 0xf8c25684db16a6)))))) (q (q (q (w 0x9d66d484731492 0x36401680bf0205 0x10b46b3402d871a 0x341a05fc5290a5a) (w 0xebc05942a181d2 0x167c1d18ec08167 0xa9e05a87d08547 0x752156c6ff0c0d)) (q (w 0x742fe42af9996 0x1ec42cf8a208567 0x1e043c7874f1336 0x1dec4db8907147e) (w 0xb1e3ba87890452 0xa1457c85d30f1d 0x1a0401d826b0eea 0x1e041df84c50d7a))) (q (w 0x222c210841708be 0x21c27084110956 0x60c2cf878b0b4e 0xec163426b8a72) (w 0x168c043826b0746 0x135c4110b4e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76170370379994962885828640),(1,1982578),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,12550824087),(14,1094496220117393614),(15,193),(18,936862535503757447),(19,1058448728715944075),(21,7674750846158937096327),(22,64080484841426132845871239),(25,7379418289546906960006),(28,20771479611373918284407259527203119136),(29,16308985934),(31,76170370380010360813576224),(39,1013428127618678984),(56,123708548309137),(57,71334740848004539675189385),(58,131955825115286),(59,927843789497942074),(60,7637740264971633303691),(65,4543774792309250200227002211983496),(66,16980517071),(67,1425454),(68,58654213782778251633642296189116481565),(71,6368958896100940945220405467365416),(73,127242468005662085500534803),(74,133606837542990),(75,544757697290793403921059741836),(76,16242065558),(77,954879131560116373),(79,133605092925599),(83,14161494195),(84,64383048328715367900954771),(85,864778000343957537),(87,50180425894265383641185104880162127906),(89,25942769225122153660669548427196984680334556897306),(91,6494033124652429222027),(95,8276094665860160089353458796740640),(98,1012654900665982928595003260938),(99,1008911879311458337),(100,1058459723630895255),(101,1071974372951154827),(102,720663362091032723),(105,87421443252359),(112,103915392950440),(119,16107888793),(120,8965964399368870363290),(122,138551015923884),(123,1013416579457851537),(124,129205167055017),(125,5792966772361025167496),(130,14362828878),(132,1532070),(133,309519165923789313519502458912),(134,1139512972387139752),(136,5132068672590077647826769537515700),(141,1058470169796796589),(145,968376734893449369),(146,14362820694),(151,986391134141218973),(153,8080538682834816122944),(159,837756402579759239),(161,68010231737543660301172875),(162,1013426478418354370),(164,8043694749126906568850),(166,1012654900665982928595003195398),(168,73449401725068867697614982),(169,309514329630138468605683433504),(170,1071959527262396462),(171,130855776919750),(172,711654512695713825),(173,1094478076094636166),(175,98967590600871),(178,42041744301628117425705959874344091842),(180,66496823744058005491163275),(187,10588940040805330313248),(188,14362001441),(189,968376734960574611),(194,1071955679106138280),(195,864778000343892001),(200,343044507239979073989135416893476788502544),(202,343044507118220237439298888728319677956126),(204,12987016787981905428497),(207,1008911880117420065),(208,7933005281884447588490),(211,133604018970759),(215,87421711687815),(216,1126002722790891667),(219,104576031409769848825667615),(220,9298212975317508284491),(221,1008901984646594639),(223,1008919577906888800),(225,15705227370),(227,1071953473639374865),(229,13392746057516965945366),(230,9298140911124588765262),(231,123708950913169),(232,1139534414810308802),(233,1135009371148263485),(235,113259362172975),(241,34458075442046894512341010),(242,41543202663664421016295617641596403846),(243,9298140903428007370816),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(255,8634058125027579388042),(258,2089335797133173826439968242941962),(259,1324083581899038726),(260,123709823328401),(264,16241590296),(266,619043168362698492726625132683),(268,9335065932723656474831),(269,75566792936451978537681042),(270,37782916774043986778521632),(271,13490340014),(273,120409073901703),(282,123159664451680),(287,71032730817082911062605962),(288,708167595791243854139286085654),(289,133606703325331),(290,1053944578930204810),(291,1053944579064422538),(293,963884131456082059),(294,8855365002463449587776),(295,14020088505352482938909),(296,9335038907827223019674),(297,12550742151),(299,71937543406706940905136262),(302,12483190842),(304,8781587041619371425959),(307,16912449651),(309,4929217337036366107382337529692190),(310,9224358438986046480523),(311,8966176086146227085451),(313,8855274878243026100282),(314,75566829902001019670945986),(324,1022419930287661190),(326,111225787599529899735916561),(329,2271877479334687806636249575604240),(333,45640528773177699329105946),(336,118207633670168),(337,8892299034010014261442),(339,56826413324833400894414988),(340,8892285520462017511618),(341,116008275755142),(342,37782916774041237999403034),(343,64986847155739877570740368),(344,48060594291948071934803992),(345,623997648529084118404787978426),(346,8781587041619371417735),(347,1080969475564880016),(348,990912328102273183),(352,1058470171944280203),(353,1058466323049865370),(354,1094507216642728117),(357,986391685037965471),(358,1855551772127928349),(360,1126033512673763475),(361,16174932169),(362,1089973376486105234),(363,97318390079534),(365,1071977121797759181),(366,12765709902292852555850),(367,133053390643369),(369,8855446079355061403737),(371,117661167575174),(373,1126002722589565075),(375,14362239079),(383,87421711704209),(385,716157563036729368),(390,132502896615563),(392,1085496717511073962),(393,9224426000128558121099),(396,118210050646155),(406,37782879876059936313393181),(407,8080610766818475344011),(408,708163969013839053447290413078),(412,76472638732920062094139546),(413,121510465020110),(416,76473450479738995181469900),(424,16174964940),(428,1135012671898730652),(429,9261229409685554659462),(433,7362824205291480153206371719323709),(438,9224430507026720350347),(441,8855419053355559501905),(448,995415378846400712),(452,8892389096105144869032),(454,110511187460231),(460,1013431426623324360),(462,16617114724944771795730637837180223498),(463,7018308004812538888719964559761467),(464,12027736550504451858438),(467,14430101639),(468,113263121064070),(469,7896143326083057836171),(472,123708950962321),(480,57491443542417847953778846112267059206),(481,131953946124400),(484,1292566082363932698),(485,1135040163111919783),(486,8929210537655454359691),(487,454634856505781752285016908601761049657410),(491,9224358427989453955211),(492,123709487833233),(499,75566497788544600430035082),(500,1053962173263995018),(501,1053962173398212746),(505,72543814259587258091184289),(517,240188176272882659873069162527),(518,279807093454649707523289243680),(521,27505460743210812423012383),(526,7707909931336695836263705259753531),(537,309519165923766788373600247825),(538,118210050646151),(544,113813011087535),(545,9298240005718076661856),(551,1013426478418247825),(553,14429888659),(555,1085484072456175761),(557,1080981022584717456),(560,1085485721589465289),(564,12470512451469814947858),(571,792357796324581012256233742368),(573,8929206032956583952584),(574,981902380739747986),(575,1089988771796639890),(576,1089990970819895442),(577,1089990970954113170),(578,1292583126337929242),(579,34458075608697675058839570),(580,123314123386405015691821122),(582,71939720307181064159592619),(587,14430150803),(601,12765583798203610259485),(607,9335178504019824165018),(608,121509726716098),(612,619036518643388704525888225426),(614,1071971074416271499),(639,1139532216458084546),(640,995415927595483293),(641,9335038905077705801922),(645,109412398870107956041179215),(646,1139534414541709485),(647,118209446469678),(649,1139532215182966941),(650,1711436585461702748),(652,71938761044961282944499851),(653,309519165923766780676683456544),(654,12987016787981636993041),(655,7158178969948368552070),(658,123708548259985),(659,12987070831177098764368),(663,16175161531),(667,1085491220019667089),(671,8634085150470546735193),(672,129206509478033),(673,1982691),(674,12147957907),(675,307042076882487431396084695084),(693,5071201635227226074951005039313034),(694,9298240006266692165771),(701,1597526),(704,7383693401798483610300883088785451),(707,8892344074953217540253),(710,12359881541468409315402),(715,1080994218401956011),(717,623997346519066714172260974762),(730,1139543211976966304),(740,1761427),(741,107212048482320),(751,16107880560),(755,224308023312470),(773,76473450412167405564567697),(777,14351864145614343323654),(778,1071974372951539846),(779,8302003221452218237122),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,9224430507025914781835),(784,3514655),(785,3547451),(786,309519165923766794971811274812),(788,3318029),(789,132502829457542),(791,1071985915675910289),(793,3416349),(794,3514653),(795,130853696258094),(796,3023135),(801,3547423),(803,3187015),(806,309519165923712737481087778833),(807,15791088502777569320986),(809,19647258394225192691089440),(811,3481903),(814,139101912760514),(815,226507784814652),(818,34156139261156903793066016),(820,3383611),(821,3416379),(825,3350845),(826,80273610948675),(832,3547457),(833,14647165200672710262850),(834,1085497266461343889),(836,1094477525533679767),(837,80273610948709),(838,711649014735487006),(839,15052993570294320398402),(840,80273610948710),(843,87421711761553),(845,4169450593403881996358),(847,3481935),(848,3514703),(850,8855419042361449373723),(851,1080944184179867760),(853,3383639),(856,247614909629780805311978291224),(857,1008911880251703329),(858,2842945),(859,11142342363015744405542),(861,3514715),(863,702641815480746012),(867,3023201),(868,1053922586415644778),(870,1917155),(872,3383655),(873,4169450608248563826730),(874,3416427),(875,264948790484262719457119920175),(879,132506252337354),(881,1630343),(884,7674534665130150518817),(886,1058466873409683663),(887,460561452940104994336547504170),(888,927847086958968896),(889,133604354621634),(890,1126033512673747122),(892,8117553796212875042955),(893,16980533486),(894,309519165923766794971609792538),(897,3383659),(901,173181470867516),(902,1071987017402409165),(919,684627416971264024),(920,1085484072456282306),(933,1139548708125892746),(937,133605092409491),(943,1982567),(944,1558361475654434842),(947,137455127355423),(953,118211594543305),(968,1126030213669077197),(969,837749804301860922),(971,864771402066083904),(972,1071971074416681099),(974,927821796849270862),(976,7416298266895443984529),(978,981864992377716826),(980,1008886590141939808),(981,1085498366912733360),(983,4612172457219889520669),(986,87971601817739),(987,84122774093910),(988,124805241299082),(990,1134987379708313724),(991,4169401058206094327840),(992,1094495670428213395),(995,856720401243413320762238025787),(996,37782879876059936313434141),(997,1094495120404373705),(998,129205167054897),(1003,1008911880251736097),(1011,14362574876),(1032,37782510941170765608124448),(1045,1089986572370641090),(1055,133055538421906),(1059,1080969473349263407),(1076,71333560175304735051579531),(1079,12013895848),(1081,9298239982621621100591),(1085,9298167939323516395550),(1088,8265006121920630620221),(1092,1080987069696835665),(1093,133605361377478),(1095,968361341193633816),(1096,12322934001327489499206),(1097,130855776895177),(1099,3383583),(1100,2629919),(1101,10738720921),(1102,10551947470165694996502),(1103,9298167922280885215325),(1104,8264979067335235330075),(1105,3383599),(1107,981886980193509403),(1109,1080943082252017745),(1110,8855148803293056737310),(1111,986376289995923603),(1112,86871083106351),(1113,7084198277837396107289),(1114,1071974922707353735),(1117,954878033860771985),(1118,7822351843989569159307),(1119,129205167055014),(1120,11806425149669892284448),(1121,10738720915),(1123,87971601784967),(1124,1008911880251637793),(1125,8965991420966902775942),(1126,123705729663121),(1128,14429708442),(1129,109962371203209),(1130,118211527385238),(1131,109413085282471),(1132,132502896615594),(1134,2170378777931900061016850704842769),(1136,3121505),(1137,123709487833241),(1139,963850593868234838),(1140,3514721),(1141,29319845722916825407553568),(1142,1445708812874547232),(1143,29319845686888028321480733),(1146,29319845686869884500394006),(1147,27808651491857247890653213),(1148,27808651527886044909617183),(1149,118208171556999),(1150,3383643),(1151,2892123),(1152,2842939),(1153,2580767),(1154,8855491084563197567006),(1155,1139534415615557826),(1157,8301989711202151415872),(1158,878304192523108507),(1159,137453719216323),(1162,7932820613957418115208),(1163,2892119),(1164,3416445),(1166,102815075917963),(1167,14315123807345938333762),(1169,16980492475),(1172,120409073901718),(1173,14698602643),(1174,986406526565703814),(1175,102815008735371),(1176,8302003221998886633617),(1177,16778911919),(1178,14429716639),(1181,986406526632845459),(1182,3383631),(1183,3416411),(1184,139104395993282),(1185,1071974922774503625),(1187,87421308977176),(1190,9224362949183415115915),(1192,837755299443515453),(1194,133603213557928),(1196,1071959527463968907),(1198,95668787273862),(1202,837756402579324955),(1204,12550586515),(1205,3481969),(1206,1135030266030686301),(1207,15827815375332908326944),(1208,1080987070167130256),(1209,113262785183791),(1212,4612100385331260882976),(1213,75566829861467523177136274),(1214,16308986006),(1216,309519165923789306921090285597),(1217,309519165923789295375412863002),(1218,9224358432388037197980),(1219,1071971074416238727),(1220,8634008573885262413959),(1222,7896044216647773003834),(1223,16309403867),(1225,9224444022773874122891),(1226,129207314800838),(1227,1008893187614048303),(1228,3481963),(1232,13087531094),(1233,137453651910810),(1234,132506252443855),(1235,1080959577744744497),(1236,109412398870107956040917039),(1237,14020088508102268911676),(1238,118211393167510),(1239,8302003220902328230038),(1240,1094495120404332698),(1241,13577366650333239574576),(1242,7933054828629255053506),(1243,1013431426891710658),(1244,123709756711120),(1245,7084252354570109820987),(1247,75565021909394468753326214),(1249,9298212957725321977899),(1250,120407194779795),(1252,968389382498336903),(1253,623997344747949569275357003930),(1254,7084387452663326171179),(1255,123615100291544634567647238),(1258,16040878255),(1260,120407261962379),(1262,15101173920),(1264,133603213525146),(1266,118211594535112),(1268,123705729695889),(1269,995401083450130588),(1270,1657386792527863881),(1271,133605361377430),(1272,4169450602750603288608),(1275,118211795427475),(1276,1126020317460406426),(1279,133605831098555),(1280,118210050646150),(1281,27808651491856696322809878),(1282,15348200029416728420384),(1285,16040943662),(1287,13356005721448725102666),(1288,7674741838960152158348),(1291,29319698112917294823981078),(1293,16309403835),(1294,12765709902292852490266),(1295,113811198918825),(1297,29319845736440270149648410),(1298,76473782534648069174714573),(1299,118208171548817),(1300,120409476554909),(1301,120407194837137),(1302,118208238706823),(1304,129207314849999),(1306,37781330205425513064038426),(1307,15772377263),(1308,16309403883),(1309,16309379279),(1311,1013431425616593053),(1312,1013430325702025361),(1313,1008911879848984609),(1314,15772377295),(1315,981886983818403975),(1317,1013424278791012509),(1318,16308756627),(1320,1414212750393434138),(1324,1562802403186180128),(1325,16980467758),(1326,16779190507),(1328,106390084321065885076029457),(1330,202868284817500),(1332,129206576603275),(1333,130855775903819),(1335,64985629305801505275248672),(1336,94904624852840169098043423),(1338,16107765927),(1339,1589853135860883482),(1341,16309428459),(1342,986403780672577675),(1343,10671538203),(1344,4612100382582414655514),(1345,932347939015483531),(1346,1126002723327918234),(1347,15101173963),(1348,932357836364963985),(1351,1094498419207758029),(1353,229256563753020),(1355,123314123386405014953541657),(1356,1982551),(1357,132502896590993),(1358,309514329630138468605683425297),(1359,562999986703786013),(1360,131405532692648),(1361,8781614063769106317451),(1362,19647258430245742634549270),(1363,16980467887),(1365,76171182131347190535807180),(1367,10738720903),(1369,176480005750844),(1371,4612203982417885093917),(1372,1126020867820240923),(1373,14429634643),(1377,1139543212648267957),(1378,75566645439072129009819853),(1379,29319845722916825407553565),(1381,1089990971021230278),(1382,1558361475721682970),(1383,1558363679241240667),(1384,15772115119),(1385,14430027929),(1387,87421711687819),(1391,1135020364116910111),(1393,10671579283),(1395,1089990971021205705),(1397,16308986022),(1398,129206979256459),(1399,37782916796570231252451357),(1400,34458075581661781965504552),(1401,132505379897538),(1402,11806479192865622130720),(1403,1126020867820175507),(1404,11806479192865622065184),(1405,1139539913106481325),(1406,100953238983591281860141130),(1409,1860104854275063899),(1410,10671538209),(1411,761196308224721041),(1413,1135040163112190152),(1415,14430126281),(1416,129207314809039),(1417,9224358440085692678298),(1420,176479200444464),(1422,1089990971021189321),(1424,123616834470152191827386402),(1425,130853696225326),(1427,14430126286),(1428,1094503916765667467),(1431,1589821252104241226),(1432,113811198828682),(1433,16309215379),(1434,29319845736440270149992480),(1435,71032730812578761746538634),(1436,1013430876330262673),(1438,118209983701145),(1440,1126003273486385299),(1443,133605831172243),(1444,118208708296839),(1445,15973703867),(1446,1071974922707353801),(1447,19647258443765338347929626),(1450,8781704123664878059675),(1451,1094498968963571890),(1453,8781523973630522900614),(1454,13893132463),(1457,118208238706835),(1458,11806208973588706598929),(1459,1135039063399309484),(1461,75566645362495540570898586),(1462,8929061896873693036678),(1464,72846562236837976755011757),(1467,72544330835984662687989904),(1473,8670987648569556943002),(1474,1135039063399170237),(1475,1071974922707345558),(1476,96718677547955175890878481),(1477,1139531115805270173),(1478,87421308977238),(1480,8892402616800571138193),(1483,70730204191756075540758662),(1484,130304208887976),(1485,8302030242499421012125),(1486,14362927238),(1490,927843788424085562),(1493,113260302041135),(1496,873792346625597578),(1498,14362591262),(1499,968387182065991848),(1501,12987070831177165439005),(1503,927847086958313519),(1511,986391134678106271),(1512,8781460923787441963176),(1515,133055739748507),(1518,97868280176775),(1519,129205167063215),(1520,1085464278964977830),(1521,9224443996382172651674),(1522,995415378779332754),(1523,7416311777694326096007),(1524,8781487944835316105354),(1527,9298172442926029996188),(1529,113811266068650),(1530,927843787483856943),(1532,12322906976431257542726),(1533,968361891486474387),(1534,118208708395143),(1535,968361340858089606),(1536,118209446797447),(1537,968387733029568659),(1538,37222846487516248348453008865515143308),(1539,16175194339),(1540,9298172442926768193692),(1545,8892141388779454971934),(1546,1135040163111927975),(1547,12987016787981905813536),(1551,10604142622),(1554,1085491220020101314),(1555,16241639454),(1557,12765628834750780792858),(1559,8154384211972057038987),(1560,9298140884736309698590),(1561,1013423729169260689),(1563,15101083808),(1564,114910710546600),(1567,1482918),(1568,14161494166),(1570,675620217716523094),(1574,96768768655403),(1575,67705712670180088998838368),(1576,129204428857483),(1579,9298140883638609731611),(1580,963884131456204934),(1581,8781704141259211874442),(1582,12550660243),(1584,8043618171438351753274),(1586,123709756276893),(1588,12987016787981637378080),(1591,11745280135),(1594,91819959640199),(1595,8781708645408595001498),(1596,8302021228151058931857),(1599,1071955679173271724),(1600,11677589535),(1602,15973605571),(1603,73148055835488382084071558),(1604,11843372707404541820988),(1605,981870487519322139),(1606,87971601817747),(1607,873801144060690566),(1611,7084252339176946802713),(1614,8892262983769364078737),(1617,873794545648812170),(1618,8781523973631395422346),(1620,16309379247),(1624,708166386865487349836331925536),(1626,11946754095),(1627,1080943082251624495),(1629,13355924648408021327914),(1630,9298023757610624966720),(1632,190773656780860),(1634,96768768688297),(1637,14429864089),(1638,133603280773290),(1641,124806650757288),(1643,79171682951199),(1649,1135040163112263880),(1652,133605361377415),(1653,309519165923789306371401580573),(1655,842272647530389643),(1659,16308985991),(1661,102815881289863),(1663,130853696299143),(1666,9224430507025579237546),(1669,16174669993),(1674,1094495120404078731),(1675,1058460275534545071),(1676,810742502202212376),(1677,9224218816400804126867),(1678,98967590625448),(1679,927840490828922958),(1680,80273610948723),(1682,14630674522),(1683,981870484633411611),(1685,873796194043773062),(1688,8265123242997524987979),(1689,15704416362),(1691,264946977058585753522872246294),(1692,16175194158),(1693,1008905284121591904),(1694,1080943082922958879),(1695,711654509138894875),(1696,1008893188151312417),(1697,810742502202146832),(1698,98967590600806),(1701,1053929183887835183),(1703,133605361377481),(1704,133605361377434),(1705,1008919575893114927),(1706,11806425149670160719904),(1707,711652310853885985),(1715,123315045737123898500644930),(1717,11141324935),(1718,12766061180315008196639),(1720,1071977121797759115),(1721,117570471193471488694116358),(1722,8892402629996791070865),(1725,123708950970513),(1726,1013416579524960401),(1730,1080950781652107311),(1732,16779190447),(1733,1134986279256449055),(1734,1067482319001608397),(1735,1013426477411336337),(1738,309514329630138465305336471574),(1739,106696485019333034512883738),(1740,139104530063535),(1741,1013430876666192066),(1742,12765583798204147130397),(1743,11584825526706189361181),(1749,684626313499369496),(1752,14942159963120948469778),(1753,1085497268340654256),(1757,1878069770600538172),(1759,123708950945937),(1760,1445724206372970556),(1763,9224444022772263690413),(1764,16107765910),(1766,37782510941170765541015584),(1770,1878069770197631005),(1772,130853629141137),(1774,864770297587687455),(1775,864777999537930287),(1778,1982659),(1780,1080977170870698031),(1781,75566645439072128539639947),(1784,15033327712),(1788,792357796324418850233786949664),(1789,981863889644150815),(1790,309514329630133965006056054801),(1791,8855491099955487432747),(1792,927843788423381039),(1793,837748699420811295),(1794,927843781712404511),(1795,86444025976190899132301334),(1796,9664389136),(1797,14631485530),(1798,13825138766),(1799,113255536517151),(1800,14429708315),(1801,15033172055),(1803,11584825526706122383386),(1804,129357461045743320324898842),(1809,37782510941182860168790047),(1810,5387097863744825712671),(1811,106662426919046),(1812,73451025178174335816687755),(1815,7674566196924947456136),(1816,702640713217089569),(1817,1982678),(1818,8855491110951476633678),(1819,1135020365459718191),(1820,16779190318),(1821,810742502202245148),(1823,959354692097482902),(1824,5111786262684194522481567974113414),(1826,9298140900131283918875),(1827,2072790),(1828,14362869824),(1830,8043645193034236928064),(1834,1008889889078911009),(1835,86868264345647),(1837,79171682951215),(1839,10551974491763392094230),(1842,1135020366399406204),(1847,711652310518341665),(1848,12885614656),(1852,711654513232846881),(1853,16242032718),(1855,16107069552),(1858,1071971074416402571),(1859,9298086840441269624910),(1860,1058466873409659027),(1861,10671562897),(1862,9298122867041077305433),(1864,106114214764689),(1866,932341339932147846),(1870,8929174493463057711238),(1871,16913186940),(1872,684603224963620951),(1873,83569393999959),(1882,864777996719628321),(1883,58034269170230913495998497),(1885,16241918016),(1886,132505044336838),(1889,7896102763996241887366),(1891,1126033512673271955),(1892,118208171581585),(1894,1085487920612253835),(1896,133605361377427),(1897,1927623107913670682),(1898,557138910998504083376164716682),(1899,10671571079),(1901,120407194779787),(1904,4462655056206179551408873255616652),(1905,133605092925590),(1906,73450545544810724404510870),(1907,73450324183883489157415106),(1908,1761475),(1910,120410952949894),(1911,118211661258899),(1912,71939388256781089298251970),(1914,8892344074954895622338),(1916,309519165923708233881460408337),(1922,118211594559689),(1927,309512818472836928721450778650),(1928,69291121041790809157195973726378098714),(1930,8855301943827094438029),(1931,5111761502069282085085689812615227),(1934,45640344301230065883283487),(1935,132503030833198),(1936,12765561280206010277919),(1938,27808651527885493341773846),(1944,34458075464564892649193495),(1946,1562831538096660506),(1947,1562782060006031383),(1949,14429708321),(1954,878307482668359705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c21283fd1369 0x12543bd814504d6 0x746a789b684d7 0x9ae5da877b04d6) (w 0x5660c18d7b02b1 0x20aa163c26b184d 0xe4c21d838f08f6 0x183429985e90bda)) (q (w 0x1972170c25b04be 0x379429982e10772 0x96c12f860d0bd2 0xba62f0881e85c3) (w 0x241c1da8acb1c8d 0x13ec2e985091bca 0x34fc3aa42e185c2 0xc3e69387e3021e))) (q (q (w 0x49218ac5e30249 0x376404343378bca 0x2d0441f8098867b 0x183412c83170032) (w 0x19721a5c5ef068a 0x243c09e81650342 0x14342ec86110696 0x96418d8b4115f6)) (q (w 0x5961a285ef0c1a 0x142424082191c65 0x6860b284fb12d2 0x6c441f82190209) (w 0x10440b284fb0342 0x8542b541a18bde 0x17bc2c582330a86 0x59427d83450a1a)))) (q (q (q (w 0xf417088688363 0xb841314215868a 0x8540a088cd00ba 0x8ac18b831b0032) (w 0x17bc30885a91a36 0x13ec28883450a1a 0x1760d081b102ca 0x16a413882ed0131)) (q (w 0x2d0424083170c22 0x17412f82590a12 0x59427d81b10342 0x241a02ec5ef068a) (w 0x59402e8de50a9e 0x3304615405d8ba6 0x1c4419984ef0226 0xfd42ae4099803e))) (q (q (w 0x168c63b414187de 0x1d040d1873482cb 0x66c3b141a18e56 0x6c626681808347) (w 0xd0210ac525136d 0x16742f58583158a 0x1e1c03887208433 0x21e2038c06d00c6)) (q (w 0x2c4443b854f0a36 0x13e477a434190fa 0x14e40c183408697 0x26dc27b84e1028a) (w 0x13ec43e8333103e 0x20e21a7c4fd0eca 0x207c4db834f00e2 0x17cc2f481e680e3))))) (q (q (q (q (w 0xd3e00f8e4883cf 0x7c0c18aaf0d65 0x4fc28086ec86bb 0x4fe1c8816508e2) (w 0x1d920b2c11d0995 0x921b5c87d0666 0x33fa012c4210042 0x1044082436f8b4e)) (q (w 0x60c55788c8820b 0x6f45574375803e 0x4145f48008874b 0x8842d3820f000a) (w 0x8862d3820f04ee 0x886110820f187d 0x40a1d7c03f0249 0x14841de838d02ba))) (q (q (w 0x57600580d9072a 0x4041dc84990729 0x364005826102ae 0x6c011820d0442) (w 0xee455041019ad6 0xd640d68aae82af 0x7c15b8263075e 0x91e0828005048e)) (q (w 0x41412380d3075d 0x91e20083ff07a2 0x91c0c1807d06e9 0x942d1801b0802) (w 0xb94086815f02ae 0x40406c82f30b3e 0x8840828d6b041a 0xb40ae84da8037)))) (q (q (q (w 0x9400d839507d2 0x43460a85d502ae 0x167c17980a705ca 0x834080860f0b46) (w 0x1c00580d91ad6 0x6e1108105000a 0x218c3f4803910f9 0x1794012c81d10da)) (q (w 0xb609285df0386 0x5c454c85d30001 0x4fc45d88b080fb 0x1f42e9802d1622) (w 0x2a641a7800b0b56 0x88404381710bca 0x1f608281250a46 0x51429c8183007d))) (q (q (w 0x49400585d30baa 0x2bd444c889c807f 0xfe01f8e328203 0xfc5578ed51dad) (w 0x1e1d38007000a 0xfe13d836f134d 0x1fa2086c34b1349 0x2544499808711ba)) (q (w 0x1f9c0e185f30e42 0x43401f8a990bca 0xe940d98a45020e 0xd3c0058aaf1dae) (w 0xe9c0828007024a 0x36fc4a886ee807f 0x1c402f87210412 0x1fa449980870452)))))) (q (q (q (q (q (w 0x17945da81c30be6 0xd3c01f81251532 0xe9c0828007148a 0x261c15a82f6800f) (w 0xfe1d382210b3e 0x2a6209fcea30a59 0x41409287310baa 0xfe005803f074e)) (q (w 0x21e413289a70f7d 0x3a820abc03f1156 0x1c1d381250036 0xe9c082415782ae) (w 0xea0abc157020b 0xe9c092415d8822 0x55c2f2875f02ba 0x3ac62089c882af))) (q (q (w 0x1b8c4ca8a46841b 0x1f43c38ed7035e 0x177c09285e50fd2 0x1f6082803f041a) (w 0x83471985d30059 0x1c0ab807d020a 0xe9c110403f807e 0x218c1d3823480fb)) (q (w 0x1f40438007007e 0xfc1d3834e807f 0xd741d3801a807f 0x2012003c007007e) (w 0x6e3fe87110a3a 0x272201fc0051311 0x2844be407d81d6 0x41616789ff12f6)))) (q (q (q (w 0x168c1f08e850add 0x28404e82c282af 0x83646b84ae813b 0x83c115829917c1) (w 0x60c49885388443 0x3743eb8187046b 0x61a123c01f0156 0x98605587d7039e)) (q (w 0x62435f4263803e 0xf540288518856b 0xad43cb42b7899a 0xb960d48302856b) (w 0x1dda08dc11b0b35 0xa181c78b0c9a 0x14cc444434b931e 0x10f43cc434f8852))) (q (q (w 0xe4423689e486b3 0xdbe78289e486bb 0x218a069c0d30d21 0x4840c0437589ce) (w 0xe963268704871b 0x19d436480390f2d 0xef63de86a70d16 0xf96444864d0e39)) (q (w 0x26638d80990e0d 0x32321f4cea110c5 0x12dc59a43ef8366 0xfd60e48d7c87e3) (w 0x17e411c85a50235 0x17dc1b6823e8237 0x18540238c5a847f 0x53454b436d85ce))))) (q (q (q (q (w 0x2be435a8a1c829b 0x3ac071879687ef 0xfd438243f9803e 0xa8e1c882a287f7) (w 0x30941fec46d06dd 0x1d7c1ffc9a50a66 0xe62200c7450e72 0xa8a200c4010a9e)) (q (w 0x111c2cf8ef10e72 0x269424a84010e72 0x69c25744018802 0x4c439787450ebe) (w 0xc644478181111e 0x19dc3348a508633 0x1cac1488b65064a 0xf6408381210e0a))) (q (q (w 0x1ccc39a80e911a2 0xf6620087490632 0x105e1ec888f0301 0x1cbc0a38ce90421) (w 0x5fc0d984ad014a 0x105c18c83d9111e 0x2ac0c983fa828f 0x51c39687350e72)) (q (w 0x14cc2708f208633 0x30422484ad08be 0x1cfc02f889d0e0a 0xc6439981470e5a) (w 0x5d21ecc8fd112e 0x1f2c06089b71572 0xf6423989ef0be6 0x51c3968739112e)))) (q (q (q (w 0x1d321ecc3190422 0xf6433b8af90ba6 0xc643998735050a 0xf6620087490422) (w 0x1d321fdc3270c09 0x366c27083fb1b32 0x1cd439c86f70baa 0xf6404382110e66)) (q (w 0x1cfc6b68422882f 0x366c0a284e1131e 0x51c39687390baa 0x21c2d382110e66) (w 0xf6620b88fd07b2 0xe661cc8d4f0039 0x1d34214844f0749 0x1d1c1cc85d30a66))) (q (q (w 0x1cec03680871952 0x1cd439c85d507b2 0xc6439981470e5a 0xc6610884010e92) (w 0xd9c3a387cd010d 0x246433b89ab1aaa 0x2ac0ba863b112e 0x1d244f784fd0182)) (q (w 0x51c39687350802 0x721ccc4e10632 0xc641cc815d82ba 0x5721ccc2110e9a) (w 0x1cba1d2c31909fa 0x17d459982cf07ae 0x1cec036808719d2 0x1cfc44589b70746))))))) (q (q (q (q (q (q (w 0x1cb439c872b021e 0x8441d28319028e 0xe94395410f8732 0x1d3439a810f0666) (w 0x574108410f8422 0x43e18c810f09f6 0x1ce422483fd089d 0x1cb46d5810f0a66)) (q (w 0x84418c803b028e 0x3c3a0aec01f021f 0x139448f421189ce 0x3234158431989c6) (w 0x6840c18e6f155e 0x68672a874106c2 0xdc2158cb570005 0xcce0d087350306))) (q (q (w 0xd241a68e911a31 0xcce0d087350666 0x1cd41998a291a81 0x24ec39743338342) (w 0xccc73c89d9145a 0xa199c7410306 0x174400143498bea 0xd8637d8002869b)) (q (w 0x27921b8c4fb121d 0xa1ccc3850716 0xec3af43a58ba6 0xff63a9800287b3) (w 0x10061238e710249 0x35ec63c801d0411 0x61c0c18c78882f 0x1754227441b8156)))) (q (q (q (w 0x60c135877b0a76 0x1d6c20b87e68877 0x61c0c1843b0312 0x5e20c4c7d70156) (w 0x6243fa84171ce2 0x1f5c05581870306 0x105e0d087348313 0xc0a21dcf170fb1)) (q (w 0x1e3c3848775034a 0x1c12181c72d0eee 0x1cb222ac709031e 0x115622a81a50326) (w 0x119608e8327060d 0x15b2245c33f19a5 0x1430a846b0a06 0x207c1ef85a71126))) (q (q (w 0x62e0c589808933 0x12761ef85010df1 0x62c1998a270f0d 0x12743b28981033a) (w 0x1fa443e849910ee 0x22ec2358a7d0a06 0x185421188930852 0x207c61985a710c6)) (q (w 0x3b3443c83df000a 0x260c5188876833b 0x21f453e87e910f2 0xf7c1c8846b0a06) (w 0x11244dc4333903e 0xcce766833310c6 0x1fa40c5865d10f9 0x4dc09e88630f0e))))) (q (q (q (q (w 0x108458984290892 0x185417388770c1e 0xe441c9833315da 0x21e41ef8005103e) (w 0x62e0ce80871d9a 0x22ec21080051739 0xf7c40f87650316 0x187c11f419d9072)) (q (w 0x11cc00143338bee 0xb562dd82d488e7 0xa24cc5f30005 0x232c00144a38be2) (w 0x12c62e18002894b 0xa240c5bb0901 0x11b400144b98bd2 0x11c6238800288db))) (q (q (w 0x120a23fc5bb08fd 0x11e400144838b76 0x130e2e6800288f3 0x17f226ac5cf0005) (w 0xb3c00144ed8b76 0x13be2ea8002859f 0x150a27bc9b10005 0x27fc00145058b76)) (q (w 0x143650d80028a13 0xa288c5d70005 0x16ec5654519951e 0x148e52680028a3b) (w 0xa292c6f50005 0x222c001453194f6 0x15262dd8ae68a87 0xa2a9cb330005)))) (q (q (q (w 0x16ec58e455d92aa 0x15ae51d80028acf 0x2db22b7c7c10005 0x16ec585457f8b76) (w 0x16262dd8bd68b07 0xa2c5c5bb1829 0x33dc001459399d2 0x16de66680028b37)) (q (w 0xa2e1caeb0005 0x345400145c59472 0x17366a880028b8f 0xf2a2e7c9ef0005) (w 0x16ec71943cb8b76 0x174e2dd8e7a8ba3 0xb7a2eacca90005 0x16ec75d42df8b76))) (q (q (w 0x17a64be80028baf 0xa168c2d10005 0x3b9c00145f1968e 0x17d62dd8e9c8be7) (w 0x321a2fecee50005 0x38a400146098b76 0x187e76880028c1b 0xa1e6c5bb0799)) (q (w 0x7400146279d8e 0x5460a88002803b 0x338a078c0f10005 0x2784001462d8b76) (w 0x11ee2dd847a8c63 0xa320c6890005 0xec00142c5858a 0x25604a80028077)))))) (q (q (q (q (q (w 0xa322c5bb107d 0x27c001415b82b6 0x90e1218002813f 0x86a0d3c1a70005) (w 0x9ac001421b8b76 0x9d613a800284d7 0xa137c26f0005 0x2ca400141e783ce)) (q (w 0x192677180028b77 0xa1aec35d0005 0xffc0014105820a 0x192e379800287ff) (w 0x822001c1890005 0x29c44014189842a 0x8563fd87770fb2 0x31ba32dcb3d1995))) (q (q (w 0x4c45ff466181ce 0xf9a098c1350cc2 0x4c446843e788e6 0xa7414b800e8263) (w 0x51e4718146853b 0x19864758d970a51 0xf1c6ab81cb0ac1 0x215c40087e90f0e)) (q (w 0x1c2c18241cb8bc2 0x1c0c32f46638b7e 0x21f419386630abe 0x20042fd85ed0fd2) (w 0x18222afc5e1003e 0x10c46881cb0182 0x91432d8005001a 0x72e00f82250ba6)))) (q (q (q (w 0x185c43184e70c01 0x166443e838f080a 0x1c0c37b81cb0bde 0x157c42b83c70ac2) (w 0x9642f085d1103e 0x15d411285650ba6 0x157e23d89e48397 0x72e2b281cb1a65)) (q (w 0x200c3fb832d0ead 0x15442888b98865b 0x15940e584b90b2a 0x10f438641cb84b2) (w 0x9642b2860f0b32 0x17843b245618396 0x72c04285608b33 0x17bc74282448ac3))) (q (q (w 0x15842cb8595080a 0x183c2b282590396 0x9162f7865a8397 0x17b442b85e10971) (w 0x6860d481a084b3 0xd5a202ca2d189d 0x2e6c29a435784b6 0x159618f83668ac3)) (q (w 0x182a2cac4fd0039 0x2fca2cbc54f0a26 0x3adc40c4601845a 0x1e5a305c00b0022) (w 0x185e5fd8ad7145a 0x68a32fca110955 0x325c3fe41a38352 0x2c620d1c4170346))))) (q (q (q (q (w 0xb6a331cd55050a 0x6ac3cb42db887a 0x2022333c0170f52 0xfea338c1d31376) (w 0x3ac637467b8dee 0x243427e890e8d0f 0x7260e48c648d13 0x120a345ceb70f51)) (q (w 0x1a4e208803b079a 0xe140a282c70a65 0x307c23642c78922 0x2cbc2954695976a) (w 0xa8c45e82a88d33 0x1ab61d2878e8553 0x10942d380870072 0x1ddc3bc87851176))) (q (q (w 0x1e24154878b003e 0xc0e1d283028d6b 0x18c43ba86b5115a 0x11c02284810f12) (w 0x1acc3c183df07c2 0xaa406e801f058e 0x2841d3868d0d2a 0x1161c28bb50952)) (q (w 0x22b400f803b0605 0x1e1c2d185e10f12 0x3741638783084e 0x1141c286950552) (w 0x12a405083a70d1a 0x1082154c411176a 0x11415482c79176 0xe145da84a90d2a)))) (q (q (q (w 0xaa624888ba808b 0x1fa419982291a65 0x29a181c5050bc2 0xee453a82f10212) (w 0x3772053cebd0842 0x4742424333803e 0x1c6c3878241090b 0x17c39083d987b2)) (q (w 0x38941ef833308aa 0x117c20885a7010e 0xf7c1ec4333877e 0xefc20880170e42) (w 0x5721ecc45f00be 0xf6446484551166 0xe9c06e80a7003e 0xf6606080a1008a))) (q (q (w 0x30e2242c4851139 0x2d6c0238425143e 0x2841d38333070a 0x29c06e83d9010e) (w 0x1aca022c0c1008a 0x1092199c1830a72 0x11602283850552 0xe5410fc4c3043d)) (q (w 0x169c1c2864508da 0x2841ea83df008a 0xe141d38e27014e 0x1c07640458142) (w 0x1a42053c0450142 0x3643db83a78bca 0x11f2053c0a1014e 0x28402283d98922)))))))) (q (q (q (q (q (q (q (w 0x110445880868d2b 0x11c41ef82c70bca 0x2843498125070a 0x178c0538695008a) (w 0x2840538693024a 0x87c1734045808a 0xf7c1c28b6b0b4e 0x22c2053c4d10932)) (q (w 0x4b404385e5033a 0x29c26e81070496 0x4941ef84110932 0x8434981250bc6) (w 0x29e02284a90142 0x21a0b4c1c102d1 0xe4417341c19b0a 0x28401080a708fa))) (q (q (w 0x8415580450952 0x1f62010c0a1008a 0xd82022c67103a6 0x12143f840a78b46) (w 0x17941a041d390be 0x1140928e71010e 0x26dc27d803b1266 0x123c5f2847f099e)) (q (w 0x14cc0c181b309c2 0x2841c284110a72 0x87e01080e9003e 0x28409286931719) (w 0x1232155c02101d2 0x12440a243418c02 0x2fca10fc385043e 0x2daa1a0c5a70682)))) (q (q (q (w 0x11f423f83df0932 0xfcc1d54441870a 0xd0422083910726 0x324349824b02fa) (w 0x2841c285a716b6 0x8407480e5043e 0x1f644c088088683 0x1d5c3fe8803100a)) (q (w 0xaa61c282a887e7 0x25c423e81370881 0x3a410f80a10552 0xb440042a98042) (w 0x7745c5802d8bca 0x5f45898183088a 0x168c20c83d9026e 0x28434982a90c1e))) (q (q (w 0x3a406a801f043e 0xd0404382ab0042 0x39405083a68553 0xaa420cc2ab0042) (w 0x14b448b84a68553 0x11fe01c8734888b 0xb21ecc0a107b1 0x86c0be8183074a)) (q (w 0x183c1ec83df026e 0x21c155801f043e 0x29a405080e90d26 0xb61a080210552) (w 0x3a3439b874308fd 0xb8c25b853f131a 0x211c2b2801a85c7 0x14a44b6869702da))))) (q (q (q (q (w 0x1abc35586810d82 0x60c1b082e3094e 0x2f940be80410926 0x108c1cb848308fa) (w 0xb42128d71099a 0x7c10f845f0182 0x1a4c04382ab01aa 0xaa453480a101d2)) (q (w 0x87c70983410042 0x4fa00dc4190556 0x2a8a016c1ab0852 0x4fe6b8847d0722) (w 0x167c33f88e9005a 0x1042498c04805b 0x108c23e8be502fa 0xd42154cd71099a))) (q (q (w 0xd9c18f82a9087a 0x1bc0d58283005a 0x3822016c59f003e 0x3a4050813f0896) (w 0x106400d859f0556 0x120c288413f8042 0xe441738ebd07be 0x92c18681850882)) (q (w 0x87c01680871a16 0x167c15580e501aa 0x8407484190036 0xfc2016c13f0142) (w 0x120c3fd8361197a 0x7c22f83bf07be 0xe5c22241ab8b3e 0x6ac21184270852)))) (q (q (q (w 0xb45218735096e 0x30420c813f00de 0x7c10f80a108be 0xaac01080e901aa) (w 0xaac709801b0b3e 0x1b1c530401b843e 0x6b43da402d9366 0xb621c802c8143)) (q (w 0x4fe0298c2f02d5 0x6ae0fe8cfb0211 0x202a0fec06d0ef1 0xdec0b2421f80da) (w 0xdec16e416586fa 0xa6c25642a986fa 0x132c53f87788537 0xaae1be837b02ca))) (q (q (w 0x65c3898d7d102d 0xddc3bc80030326 0x15a216ec1830fe6 0xb8e1ee8aab1b1a) (w 0x2d3a10fc21f0ef1 0x1f6c3ac8229064a 0x4dc09e812d0006 0x208400f87f3020e)) (q (w 0xd061d2882c85cf 0xdfc1bd8351941e 0x2c3c02743979042 0x10a42f2880f08e6) (w 0xe5c36c86a1082a 0xdec1bc89331016 0x207424c8d89104a 0x3a410f43d98baa)))))) (q (q (q (q (q (w 0x13bc28c84ad0be6 0xddc2f2880f08e6 0x87e40e83d90f86 0x20721ecc5e5101d) (w 0x1d621f8c80f0bca 0x9bc3bc87db1cbe 0x19d406080e90b76 0x11cc10f8817095a)) (q (w 0x164c1f844199256 0x10641a88820884b 0x1a8c32183f106fe 0x205c448869d0daa) (w 0xde4412837b043e 0x10a414d4351884a 0x65c588829b89c2 0x22d4083892d0ef2))) (q (q (w 0x168c1ee86ed0586 0x87c40b801f0fe6 0xd4440583f108e6 0x1f0c14282e68833) (w 0x1de43eb829b065e 0x41c496803d025a 0x19d41ef831309ee 0x202c20c855300fa)) (q (w 0x20941f8847306a2 0x205c24c801f0fe6 0xa6c3bc407d843e 0x38c4083892d099a) (w 0xf7c4a6826d09ee 0xddc2cf82a31d9a 0x205c24c801f0fe6 0x14239807d043e)))) (q (q (q (w 0x1b454d87c2843f 0x1de403e80610e26 0x1f610f880b0b8e 0x1f410fc0e90b9d) (w 0x9b62a9867480fb 0x154c03e85930ce9 0xdec34c407d87e2 0xfec3ed429b86fa)) (q (w 0x1fcc03680950547 0x23f437b84e7003e 0x25603e88130552 0x202c36b85e90fb5) (w 0x3a452e859f1042 0x1f0c04a87790c22 0xfc41be837f1b12 0x25603e881309ce))) (q (q (w 0x1bdc04a83490545 0x20b415484e711fa 0x204c00f87f3074a 0x19ea04ac81700fa) (w 0xffc27084c511fa 0x1fcc1be837706f6 0xfc403e8813003e 0x1f6c1d2882d012a)) (q (w 0x149400e8c248547 0x14bc01d86cd0822 0x2541518349059e 0x25603e837707e2) (w 0x10a4416858d0829 0xdec1bc8533074a 0x7404a882506fe 0xd02151c07d0822))))) (q (q (q (q (w 0x10bc0d0829b09ce 0x1fcc66582a3102e 0x2544128813003e 0x1f4410803b059e) (w 0x68436681048343 0x7f20d0c34900fa 0xec16782f301d2 0xfc40d085a50f86)) (q (w 0x2a741a041a18a1a 0x51445d88170e26 0x1fcc1bb84230852 0x1f6c03e8813003e) (w 0x12120fec80b0342 0x12b43bc82dd0182 0xdf41bd846d013e 0x204c0d087db003e))) (q (q (w 0xf84136409f80fa 0x202c00385a303fa 0x1de204fc3f1013e 0x132c0b2810711a2) (w 0x8a42b186d90d76 0xdfc1bd809f1042 0x204c0d087db06fa 0x1d6204fc3f100fa)) (q (w 0xe3408386bb0c9e 0x1fcc07488d10556 0x204c0d087db003e 0x20920fec3f100fa) (w 0x26642ea8095072e 0x7f43bc81650d72 0x1f440981a10fb6 0x154c33a809f0f86)))) (q (q (q (w 0x27e1f8880b000e 0x1794407801d0a65 0x105440b8429103a 0x59435c869f1122) (w 0x1f4409837b06f2 0x27c20881a10fb6 0x2d920b2c095104a 0x1c4c35e82910d02)) (q (w 0x6cc0de84cb0eb2 0x3a4468817f020e 0x7c3f9837d06f6 0x6843ed8095104a) (w 0x5943bc807d1026 0x234440741a187b2 0x24fc26585e5020e 0x68440b88910d3a))) (q (q (w 0x204c1be837b06f2 0x254412809f00fa 0x1f640e81650ef2 0x367a04ac5e11039) (w 0x25403e409f864a 0x6ac1298d1c80fb 0x1f406180c4812b 0x59624580f0818b)) (q (w 0x1e5a0d0c44f0a65 0x6ae17f81af15ae 0x20220fec4570b71 0x155c114832d074a) (w 0x94c004426d8822 0xd341c28d2a8013 0xd2409581270512 0xcfc1a18009059e))))))) (q (q (q (q (q (q (w 0xa5c13840098b6e 0xa6e2d182e284a7 0x2e0c18d8b850ae1 0xa8e11e83e30a5e) (w 0x8f41198cfb03d1 0x1a345ad8c808467 0x2a140c2423d8f3a 0x169411c80f917c6)) (q (w 0x8e66f4808681f3 0x5d2054c46f0151 0x6343bb42a98792 0x63622a87350e22) (w 0xaae3bd8f450e71 0x220216ec0150c15 0xc7c40c886b02a2 0x656456819482a3))) (q (q (w 0x602171c11d0551 0x1ef2173c0df023e 0xbfe17f81af15ae 0x12fa10cc2191585) (w 0xa645b8432d8bde 0xd061f488488533 0xe72088c2190221 0x17c4473421980fa)) (q (w 0x7aa1a8c4a50562 0xd4409282b105a2 0xd462f285e10932 0xdde05a81c501fd) (w 0xde62ef8e7f0c3d 0xd9c1b28217011d 0x27a10bc6810c46 0x2bd21bdce5f1206)))) (q (q (q (w 0x14321bec4e711da 0x7142b042438486 0xf1c2c08cba838b 0x5d403380c486ff) (w 0x39fc2a985de872f 0xf2603e8618873b 0x1a0a1ecc07d0c35 0x1f448f43e980fa)) (q (w 0xfee03e868e87e3 0xf3a20ac07d0c25 0x1f44e743cf80fa 0x81603e82048833) (w 0xe2212c07d1acd 0x1f46d8403980fa 0x110603e8d72884f 0x2a5a227c07d0a8d))) (q (q (w 0x1f4358445580fa 0x11be03e848888db 0x2fa059c07d0165 0x1f418c40bf80fa) (w 0x1f603e814c8633 0xea0a6c4110075 0x24318447d9902 0x28041e182388013)) (q (w 0x69e25781a7029a 0x5341e180e90471 0xc04092414d834e 0x8e62f68370834f) (w 0x3e2180c171061d 0x169431740f98bf2 0x98e0b88262861f 0x6aa082c3490209))))) (q (q (q (q (w 0x161c29a41ab803e 0x600081a686e3 0x4420d3c4a304e9 0x6c26f41118bd6) (w 0x9d61ef81371db6 0x254439088dd10ed 0x1d940ce8aed196e 0x7c20887e91002)) (q (w 0x92c043812d020e 0xec0cec1250bca 0x108a125c4730822 0x44125859f0e62) (w 0x3102125c47107be 0x137c01084110076 0x8624c827507be 0xec00885f30339))) (q (q (w 0x167c1c8838f0822 0x67601083df1126 0x1fb43f8851b0fd5 0x181423b44718fb2) (w 0xc1c33486770dee 0x21c1a682bd08e2 0x133419786cd0b3e 0x41c3c8840302ae)) (q (w 0x13242708003007a 0x11424c8275001a 0x92c1ef819d0a06 0x104401d801f0022) (w 0x6742608021025a 0x92c006812d0992 0x9d4208803b0042 0x1852010c0110932)))) (q (q (q (w 0x167c1ef80050936 0x17d4029832e833b 0x6c23583950e62 0x840088005093a) (w 0x381a029c3df08c2 0x92e29586cb0c86 0x12b406080e9033e 0x1cc4431846b09ea)) (q (w 0x1d946b88429088e 0x17843f4887d00a6 0x7c008819d024a 0x14e2cf8ecd0042) (w 0x14c2fd813d16d5 0x14e2cf83df0022 0x6763878aef0e0d 0x1dd40cfc303169d))) (q (q (w 0x41c010801f0eee 0x67c3874461826e 0x1184083802100be 0x11846ee801f108e) (w 0x7c0228053108e 0x1c84326887c833f 0x97473f85e11a66 0xcbc2b684290bae)) (q (w 0x14c010819f010e 0x62a0cfc03d003e 0x224c1ca85990bc2 0xf7c00885a71512) (w 0x28d20c5c1070042 0xc0c3f4887d050a 0x8408385e11cfe 0x67c0c5808700a6)))))) (q (q (q (q (q (w 0x98400f80210bae 0x22c20c5c01f026e 0x178c2f0812511a2 0x7c16f82ba833f) (w 0xaec53a82768577 0x3c545f9422d845a 0x224c1168049143e 0x8400f83df0b4e)) (q (w 0x1240cf80868093 0x1260c580530042 0x1430a860f0435 0x15fa0cfc3df001a) (w 0x183c26f822d8036 0x841ef800d000a 0x11ac24a84d884ef 0x9dc21188bb0577))) (q (q (w 0x62c01083df033e 0x67a181c0490022 0xe5401083df0576 0x169c54488930022) (w 0xf7c0c580490606 0x67c23585828093 0x442d38893093a 0x4b4029802107be)) (q (w 0x2d3424e418b8092 0x107a15dc3df0022 0x6c2fa430391aa 0x8400282770576) (w 0x4b4010819f025a 0x99a024c0490316 0x7040438ddf0a36 0x3d20c5c8c91a66)))) (q (q (q (w 0x62c18f831b0462 0xe8c31640f5803e 0xbcc27080f5058e 0x26da07ac0110036) (w 0x14c07a418b935a 0x1414151846b04ea 0x137453e801b0316 0xf3409e83df0bf6)) (q (w 0x14e00880210092 0x4f402985a716d5 0xf7c00880490bf6 0x6c19c84ae8093) (w 0xf3409e8a7d04a2 0x12401083df0022 0xce413b830280a7 0x1374128801b09fe))) (q (q (w 0x34008821b09be 0x1242f6802107be 0x1dcc27f40f580a6 0x8b426b418b8b12) (w 0x3400880050316 0x1242f6802107be 0x8418a80f500a6 0x1242f6893300a6)) (q (w 0x1d8c12787e48043 0x792024c44310d6 0x7b401085f71d12 0x14e2fb8af70042) (w 0x3ac60084c30959 0x3a7c07584ae81eb 0x184426a84ac8317 0x62c01180eb05f2))))) (q (q (q (q (w 0x342c186800e8047 0x8c28885531c4e 0x1794428882f0b42 0x15445db402390fa) (w 0x1ca44178d7c8317 0x65c001819310d6 0x7c40481710306 0x166c0ad82f2832f)) (q (w 0x1d841a6419f859e 0x9ec5ef86cd0372 0x217c49f867706ce 0x5d41eb863b112e) (w 0x18c417581070f7a 0x67c0608641063e 0xb3c1a4859b05e6 0xec23e801f1012))) (q (q (w 0x272c162850c8383 0x18c439872905fe 0x89411b80870ca6 0x1ef418f8135063a) (w 0x170c2cd819f0402 0x7043c7803b0a46 0x7c40482cf0692 0x166c48e87bc8383)) (q (w 0x65c3c781830a46 0x48402241978382 0x3c744d741c1826a 0x42998a8709c2) (w 0x1b7c1df885f0f1e 0x63c22c81970fe2 0x20243c781cf0e9a 0x1754043418f803e)))) (q (q (q (w 0x8c56f8086839f 0x362a10dc78f03cb 0x21c3c7821b031e 0x315c46e418f8046) (w 0xa0c3f8876d008a 0x6cc1b8421b9012 0x86e417821b045b 0xec447b83c71081)) (q (w 0xbfc270876d008a 0x63c10d87290a6e 0x220c01180871386 0x65c3f8801f0a62) (w 0x37c1fe418f90be 0x31bc07583148437 0x16942e2820f117e 0x9d64e6880284a3))) (q (q (w 0x27c213bcc751d29 0x17942bd42a38aee 0x239a0f4c69103d2 0xe141c585e513ca) (w 0x1a244d142bb8d22 0x243c2838984858b 0x17dc11d8dea858f 0xbae21b83188477)) (q (w 0x1bac5fc844f0b61 0x227419a42f98d46 0xd9c1b482fb01e6 0x3ce17c86810c86) (w 0x45c2d9863902e9 0x3cc0f780c507b2 0x115432386730742 0x139c27484e50632))))))))) (q (q (q (q (q (q (q (q (w 0x19c21784bd0976 0x23fc1e040c580d6 0x24c31e40f38a56 0x4743ec4093815a) (w 0xa5446440ad8ff6 0xa40814117852e 0xa565fd840483df 0x165214bc1831239)) (q (w 0x2f9a17cca3f0a92 0xf6c6e342ff81b6 0x39e0738b048607 0x60c37485391191) (w 0x28fa197c0e7003e 0x1acc0c6853b0056 0x2c00f8183065e 0x7c199402b81ce))) (q (q (w 0x58c17f432f81ce 0x58e005853b147e 0x36c0b181ef1191 0x7c0c1802b065e) (w 0x14e43eb402b81ce 0x39c00f81830056 0x58e75a88628057 0x7be05583f50319)) (q (w 0x23240c38a3f0a69 0x39c005801f0306 0x2aa015c02b0776 0xac01486b307ea) (w 0xa6073800b003e 0x39c005801f03dd 0x36e06d81028057 0xae01481830056)))) (q (q (q (w 0x7c359802901b5 0xa6073802b0306 0xae00f865b0d65 0xd5a06dc5e102c5) (w 0x1340b4816b0172 0x13f40c1853481cf 0x440c441038056 0x5a600f80ab030e)) (q (w 0x40c0b482b50d19 0x40e0158029003e 0x319400a801f0835 0xae0c1802b0206) (w 0x60c0be80291259 0x9b4401402b8056 0x158417c85348207 0x5c0d2814682d3))) (q (q (w 0x35c11a41478f2e 0x66c07b8e3a81af 0x1e5c0fb81f503e6 0x60c5b18029003e) (w 0x35e06b815d1dd2 0x35f207bcf3b048d 0x57607b8ee90306 0x1e5a0cdc0d106ed)) (q (w 0x5e34680170326 0x44015818302d1 0x61c014819b002e 0x7c79d815d031a) (w 0xd541a9800e82bb 0xecc01483a883e7 0x9b61388086846b 0x3cec0ae8ad30d65))))) (q (q (q (q (w 0x19220aec235003e 0xb7435988bb01ba 0x7c0ae8f3b1192 0x7c79d81630bc2) (w 0x5c00881c4846b 0x11240c681870336 0xa400f815d046a 0x6c255415d9e76)) (q (w 0x8d64d683a30037 0x15520f7c2ab03dd 0xbc018800f193a 0x1f5c35981831c5e) (w 0x3441fe42719192 0x1444138868b0557 0x14e43598029003a 0x3fa17cc01f0306))) (q (q (w 0x2bca07fc0d1016a 0x9c415b82ff8bba 0x18b42cf80ff0d16 0x1f5c01485670a26) (w 0x14e435982dd1192 0x3fe17c801f0306 0xc448a80dd0c11 0xa417c80ff0702)) (q (w 0x14e435988c90fae 0x36a07fc01f0306 0x57400f81830a72 0x1cc1ca40db9e76) (w 0x5bc0a4825f0176 0xc41ab80e7001e 0x1347178081005e 0x1f5c35981830d16)))) (q (q (q (w 0x144415582dd1192 0xa407f80db074a 0x57429c86b30056 0xae00f8f3b0306) (w 0x59a039c2a5010d 0x145a040c0b9067e 0x2ec097832d027e 0x4ac118816b02ce)) (q (w 0x1541a182a70d16 0xac014818303f2 0x7c46487d70d66 0x232406e8b0680ab) (w 0x1f5c0958081001e 0x60c015801f0d66 0xbc07e40b980aa 0x34405a80810026))) (q (q (w 0x60c05c868b024e 0x1f5c359802b0052 0x20602a801f1192 0xe5400982c90151) (w 0x34405a87a1005e 0x15c3458915024e 0xb7402a8081009a 0x60c35987d71192)) (q (w 0xbe0158029003e 0x15ec0c189f71b1d 0xfd415a40558936 0x126c2bd80550d1a) (w 0x1560178029003e 0x1540c3819b002d 0x7bc0178029003e 0x5a202ac02f003e)))))) (q (q (q (q (q (w 0x60c29c824718ca 0xbe02a8011005e 0x51a02ac02b052e 0x60c015802f02f6) (w 0xba014c029003e 0xa602a802901ae 0x290c14a81a90c2d 0xa407b8123082e)) (q (w 0x60c00f802b005e 0xae0608ed28053 0x21a017c22b010d 0x3e404340558442) (w 0x5941a180f080af 0x2a646c80868103 0x21aa05cc8a110a5 0x1082068c0b9146a))) (q (q (w 0x7a42b940d787a6 0x1a9a06dc0150706 0x17940b140e786f2 0x3de13e821681e3) (w 0x16ca07cc27b0c6d 0x13cc29540fd885e 0x115405f40ff8856 0x2fe07f82fb0c3a)) (q (w 0x1da07ec6e101f9 0x2bd203bc1710baa 0x36240df40ff817e 0x1adc3d9412382e2) (w 0x6245d5412783be 0x71459c818c827f 0x167408841478306 0x5762f58a248223)))) (q (q (q (w 0x16b20b2c3271b81 0xd920a0c1410af2 0x8d451f41679566 0x5be03681ce82d3) (w 0x5ee45d89430729 0x61e23483d90d51 0x12641a6831303d5 0xfe01f8086831b)) (q (w 0x66e60b84e1034d 0x335a0d3c6211da5 0x7163b281a987ea 0x24ac07583e30f25) (w 0x1a12075c5cf09ee 0x26b41ca41df854a 0xc4419d852083d7 0x342e3826f0992))) (q (q (w 0x280a0f7c4730932 0x8862738d9514d6 0x10445888a311215 0x8c625886108457) (w 0x2c8423382bf0125 0xfec03e8415072e 0x3cc06284e50632 0x12f425d806700d6)) (q (w 0x31613987de8127 0x3ce29588e10839 0x1b541f486dd06fd 0x121431d84e30b7a) (w 0x91e1e3889d1406 0x12bc2a786870751 0x91c060806d010e 0x17842e88d3310da))))) (q (q (q (q (w 0x91e215842d0b56 0xa946ec85db17a1 0x1d942cb80870b42 0x184274872100da) (w 0x34cc40f83c70816 0x9742e982470bc2 0x44628285ff0222 0xe24628845303ed)) (q (w 0xb7c6c4868709da 0x207c036827b010e 0x5942f085d315f2 0x9741338e23024a) (w 0x2e445e841118222 0xa940fbc5a10aa2 0x21c28880610e1e 0x5c41d7835d1c0a))) (q (q (w 0x91e1d287df0fba 0x3c820f2c3a503c9 0x227435d80c11576 0x36ec043863b1c32) (w 0x139c193811d0baa 0x350c38a829884bf 0x7da138c5510b42 0x144413882a50af6)) (q (w 0x9c60308c8103ef 0x16842a882991a3d 0x3042564273901a 0xb8c14bc45f052b) (w 0x9cc043822911f2 0x139c19382711076 0x97e092825f0a22 0x14ac138c0c114ed)))) (q (q (q (w 0xd7412f84291b2a 0xc9c71184e7024a 0x444123811d03ca 0x1d9a0f2cd250223) (w 0x192a123c8330972 0x36cc2c2825f8a9e 0x5be0b7883284e7 0xa66214843103ed)) (q (w 0x1c6c153c45703ed 0x320424d8061102a 0x4440f2883306ba 0x4440f28247075e) (w 0xeb41d4411182e2 0x79603e84af08da 0x3652123caa704cd 0xaae2178c1704e2))) (q (q (w 0x91c19384e71cfe 0x97408e806d010e 0xa5c0db42478ba6 0xa5e44b88fd113a) (w 0xeb41d485d90a39 0x1b04634809308da 0x102c27184e5052e 0x21b43d6842f078e)) (q (w 0x126c2f08e7f1a66 0x139c2054093823a 0x24c43e842f078e 0x9742f08e7f1a66) (w 0x174a049c6870ba6 0x24c04382b580da 0x34942e88111048e 0xe946e688408127))))))) (q (q (q (q (q (q (w 0x21c036883d050a 0x388c74f42478baa 0x44412380768593 0x139c15140778126) (w 0x1fac1d287f1048f 0x2bf2151c7df0fda 0x74c31f845f0d3e 0x3040f241d3913a)) (q (w 0xa5c3608c6903a6 0x3d43dd88750936 0x138c272806700d6 0x6e4443842f0816) (w 0x3cdc69b41b99106 0x4740b8887f073e 0x6e419384e70556 0x3204151811d074a))) (q (q (w 0x227479884648373 0x1a04321862315ea 0x874380828f0516 0x7341938e351356) (w 0x20ec41e88371082 0x6e615181b9074a 0x6e409283a50591 0x24c08880770546)) (q (w 0xc3c6ec818480ef 0x1b442ad854c8373 0x1a6c37586e1042e 0x19441cd89ed040e) (w 0x1b422083c907e2 0x464332828b051e 0x2fc39f4119822a 0x225c0d386c101ba)))) (q (q (q (w 0x21543d18175154a 0x1b8c1d441a7864e 0x1f4257846d075a 0x3b4c474806718d2) (w 0x1ac08c81a70182 0x13c4332828f0516 0xc9c079857709e6 0x1f8c24d83a510be)) (q (w 0x21541b9883310b6 0x5bc42c88570f46 0x44404980771c16 0x37c42ea81ba80ef) (w 0x24e03b883502e2 0x206403082a70e39 0x5c41ae81bb0936 0x3ce4318337106a))) (q (q (w 0x104c232828f15e1 0x121431d82270cd6 0xc9c44e81010552 0x6dc04681868203) (w 0x3b4c03386bb00d6 0x1bf427581010182 0x1e9c1d2886b064e 0x214c41a849b10c2)) (q (w 0x3cc43383371a62 0x2e404988651be2 0x1de03b87e510c6 0x2a6c15281cb03f9) (w 0x2792049c5a10e42 0x18404940b988d6 0x153c6c485e10172 0x24e2e88c8100ee))))) (q (q (q (q (w 0x59a079c0b90b05 0x3bc590874505f6 0x3ce07983ad084a 0x25444b282710495) (w 0x10bc2708507182e 0x11c66281f28223 0x4b402684dd02da 0x11ac04d81d90bda)) (q (w 0x3c1898ccb016e 0x176c08882d5053a 0x1a441608e7f0bda 0xb7c28285e10d0e) (w 0x42c0798664809b 0x13443e83270aee 0xb0469980610e42 0x14140b886870d22))) (q (q (w 0x21b403b892b04ba 0x39fc21785e10f5a 0x174c2e88c810126 0xedc041404d85d2) (w 0xe542a1836f053a 0x3ac4fc80dd07ce 0x11cc288835d0b9e 0x16940dc40838932)) (q (w 0x13842c9818c8127 0xa5404dc47311ea 0x41c05bc0930d9a 0x1444030870f0106) (w 0x179409284730aa6 0x36240b887e9018a 0x2dc39040838932 0x10bc03580610832)))) (q (q (q (w 0x36243d688790bce 0x11cc28885530936 0x9bc11e40b78932 0x2c3c28040c58b4a) (w 0x126426d89f90a42 0x3ae23983a506ba 0x1ca411d85750339 0x24c11e80c51112)) (q (w 0x1da2079c5a50d0e 0x4b41bd809b085e 0x11cc25683510182 0x1b3415882bd020e) (w 0x18407580f30b26 0x154c28883a5016e 0x20c24c8d8902e2 0xc1a04dc077009a))) (q (q (w 0x136c15e81070e16 0x111205bc499069a 0x5cc20c821908de 0x19e033806b022a) (w 0x2c8433582d9060d 0x5d4552846f0c76 0x25bc769406b942e 0x19c03580c10942)) (q (w 0x13c427980b708be 0x15dc085866509c2 0xc9c2ea86cd10ee 0x21b43d683a51d3e) (w 0x4942ef85e5085e 0x12646c480830136 0x208a033c077009a 0x341427083270216)))))) (q (q (q (q (q (w 0xb1c41387bd03d2 0x541c187dd121e 0x19c1c3800b0022 0x13424c81711b12) (w 0x20ea033cc8100ee 0xd9c114827b04e6 0x225c33586770612 0x1ae3ef880d0c76)) (q (w 0x1ac041c29502e9 0x41c02f871708ae 0x21c42083270b9a 0x1f7c4068d89074a) (w 0x1ae24c847306ba 0x26e406810701d5 0x22240608e8711e9 0x1a1c04984ad018a))) (q (q (w 0x154c239880d02e2 0xaf42708a80818b 0x1b3471a834d016e 0xe9442084730932) (w 0x3864310808281e7 0x26c07980c5010e 0x1ac1d28841064e 0xcdc3ef84730a22)) (q (w 0x1dc02680671072 0x48a033cdf1009b 0x13403b80670932 0x14841818b6680d7) (w 0x9bc306823b0992 0x126434385a50f52 0xbb4626408388e6 0x9ec14584ad042e)))) (q (q (q (w 0x1384301821d0e02 0x1b3422182b1016e 0x11cc43388610106 0x21ac193835d0aa6) (w 0x5c40df87e5074a 0x19c431806b066e 0x7aa026c077009a 0x6e1ca83a30036)) (q (w 0x19e005801101b5 0x5f4461827716a9 0xa1c016406b8b4e 0x15dc27a824e80ef) (w 0x322c61588768107 0x82c043409b90ae 0x36e1178086818b 0x21a079c20f010d))) (q (q (w 0x9e40434111853e 0x46611b8086822b 0x21a091c2650b51 0x2a0c04341678b4e) (w 0x5c6132895c82df 0x21a0b9c3ab010d 0x9942ae418793aa 0x676132857e831b)) (q (w 0x21a0d3cb5b010d 0x304c04341b996ba 0x6fe59b80868377 0x21a0e6cbdd010d) (w 0x328c04341d39866 0x7a6652808683cb 0x21a0f5c933010d 0x99431541f39662))))) (q (q (q (q (w 0x81e4ac808683fb 0x21a105cb97010d 0x346c043420f98b2 0x8be68b80868433) (w 0x8fa11bcad1010d 0x15b4043423b84ca 0x92e12b8086847f 0x21a127c9bf010d)) (q (w 0xe2404342579a16 0x6160c2808684df 0x21a0ffc1ff010d 0xf0c0434271861a) (w 0x9de1eb808684e7 0x21a03cc079010d 0x28dc043427998fe 0x3260648086850f))) (q (q (w 0x21a106c2650419 0x147c043411b8236 0xa3e33080868517 0x21a14ac29d010d) (w 0x3a5404342978c02 0x4c60988086853b 0x21a14fcb55010d 0x94c04340818102)) (q (w 0x5460a8808684a7 0x21a011c023010d 0x9940c540f581ea 0x45e08b80868317) (w 0x21a128c251010d 0x24c04342658532 0xa6616f80868127 0x21a0fbc1f7010d)))) (q (q (q (w 0x1a1c043406b80d6 0x21e0ef80868547 0x19a0bcc02902f1 0x22bc0694067870e) (w 0x296461540d393b2 0xa9655b8a9e83bf 0x1972059c0b30a55 0x17dc14d42a78ace)) (q (w 0xaae00f8bbe8537 0x51e0c18b9b028d 0x8be21e83d3045d 0xe52160c6690cf5) (w 0x1a4205cc54f0172 0x3360d688c7019a 0x1e0a0d6c9070a65 0x1002164c01f032a))) (q (q (w 0xb5600f87f5028e 0x5a130c14704c1 0x4400a838303a6 0x197200bc2610016) (w 0x26d425541d38722 0xf4428141d383a6 0x34a0e9c1d3071e 0x13b430840d3836a)) (q (w 0x49e0f08126836b 0x2dc2050c0a10199 0xb6c57940cd9e3e 0x98638685b883c3) (w 0x786277859f03c1 0x47c14e80f305ed 0x3e208fc38d0302 0x5940098af901b6)))))))) (q (q (q (q (q (q (w 0x21f442b869108a6 0xebc2f087e91002 0x1c52d8299003e 0x8fc28281670536) (w 0x7ca06dcdf114b6 0x36e06d8a5b047e 0x76c45d82d700fd 0xe4c289805b012e)) (q (w 0x159c153865b006a 0x176c14c8007003e 0xd540b386110bda 0x1c84044819880b7) (w 0x1d94274824b051e 0x351402d81d912a2 0x207c4318787114e 0x1fa440087ad10da))) (q (q (w 0x39fc2e885e1048a 0x176c30882590bda 0xa640038167003e 0x8449581a680b7) (w 0x6d440f800702ce 0x16c2e885e102ce 0x16403f405b81b6 0xd40ee82d71176)) (q (w 0x159c0bf811f0726 0x7c07482a70cb6 0x176c0c281b9000e 0x59c30885ed0532) (w 0x27140d34035862a 0x6e40b3802103d2 0x16c01a81b500ff 0xd60b380db000e)))) (q (q (q (w 0x17c40d3405b839e 0x2260b38c850042 0x9ec14a802d0e1d 0x59c14b827881b7) (w 0x1f9406d87e281f3 0x36e3f587ed0fe2 0x6664b688ef0ed9 0x5b40ed80bb0035)) (q (w 0xf5420584e102d6 0x7c1df81490082 0x2ee06e8dc88037 0x101c05d81db012d) (w 0x108c5bb897108ba 0x10e40cc801b1126 0x7c404885f0e52 0xb43fd401b990a))) (q (q (w 0x1c6a04bc8030e22 0x25ac4088859051a 0x25c57c83270cfa 0x6e164801f0036) (w 0xfdc51a85590439 0x216c44386a509ce 0x7c00d880510fe 0xc9c209401b8592)) (q (w 0x6c3fe885310d6 0xd5c14a82c901b6 0x154c0d380f904f6 0x59c6428361003e) (w 0x1b3400380890a22 0x2241d7803500b6 0xd84003805b0d9a 0x77200dc167006a))))) (q (q (q (q (w 0x47c5c380790176 0x3a4468829d02fe 0x1c0b3801f0aa6 0x13bc28b8ee080b7) (w 0xd5c14a80d503ba 0x3e402083d50302 0x82c00680cb02fa 0x73c288805b0c2a)) (q (w 0x6c003836100fe 0x360b3801f006a 0x1acc34585450125 0x5fa00dc0071192) (w 0x7c576801b0192 0x6e00680290306 0x5e201ac0cb02f9 0xd403540418bc6))) (q (q (w 0xd6014818302ce 0xa5c31b836d03fd 0x2242888185022e 0x1b34464833d0082) (w 0x59c00f801b006a 0x3600680070052 0x17442b384970b05 0xa6c1288c85034e)) (q (w 0x59c52d823f0a0a 0x3e200dc1670b8a 0x2a1c0f5874b05c2 0x176c0e881850846) (w 0x16e0b38c85001a 0x134c29983b90aa9 0x840d3892b0c2a 0x59c642805b09da)))) (q (q (q (w 0x7ac14c801b007e 0x7440d6405b801a 0x50a035cee90ace 0x366c0a283951d0a) (w 0x154c2778235034e 0x3402d801b007e 0xd841d78167190a 0x16c0b386110932)) (q (w 0xa742fe81b080f3 0x6e40b3855301d2 0x82c023820e8113 0x1e403f80890c2a) (w 0x340b3803f00b6 0xd400b405b8036 0x3400f801b00b6 0x153c24b8394801b))) (q (q (w 0x321417f826e802f 0x3414c822f02ce 0xd6042800c8037 0x59c0d380170ba1) (w 0x38e401a84ed0042 0xb6c00d803f001a 0x6c01a84ed02ce 0x59c642800d1c72)) (q (w 0x3c78f80f88037 0x69a01ac00d04ae 0x59c642820b0aa6 0x73c24c8511006a) (w 0x3400d80071c72 0x6040d78a46801b 0x28c0ce401b81ca 0xd607488d105e6)))))) (q (q (q (q (q (w 0x2c1201fc01f04e9 0x60c55787a901be 0x1e607b86ca80b7 0x6ac03fc89b0345) (w 0x1fa044c183018e 0xb04184407f8306 0x7c2eb409389ce 0x19c15385d0812f)) (q (w 0x8ec2d185eb02ba 0x21f2051c00d0a0a 0x178414288571b9a 0x34282823b1cfe) (w 0x97404b80a31be2 0x2ee449864a8147 0x108c05d843f1c05 0x168c251806707c2))) (q (q (w 0x8c416840c7801a 0x179409280c70f26 0x128c00387e90eea 0x29a063c5a30146) (w 0x100c21140a78146 0x13bc16181290a42 0xf740298e4108f2 0x128c03380070042)) (q (w 0x19240bd40c98b46 0x30402f87110a82 0x20243fd80010442 0x3400f87770ffa) (w 0x32e2d184a300ce 0x168c25180670175 0x42a98e4107c2 0x29c00380c70192)))) (q (q (q (w 0x168c05184a300ce 0x1e3c2a08d8a8177 0x36ec2a08dfa81ab 0xa1457c8679064e) (w 0x36c2a0819481b7 0x35600680d5003e 0x32c06a8541132d 0x31c05380c9001a)) (q (w 0x3612051c0bb0146 0x3405d80a30a82 0x29e03585d08147 0x34282823b0146) (w 0x17c22487208177 0x17842b3862d0a66 0x141411d80bb0ba2 0x2ee60f80a3001a))) (q (q (w 0x300c19b40c7874a 0x7b427c8071013a 0x841ee822b00a6 0x1c006801f0476) (w 0x55a029c0a30b46 0x1e4c04ec64b0812 0x154c11a8d9b028a 0x28c00383af09de)) (q (w 0x168c05d84a300ce 0x3902064c053018e 0x8d46cd8145013a 0x32400084ef0aa6) (w 0x128c03380c700a6 0x28c2d180070176 0x22ec06b839480a7 0x2d471f80311d86))))) (q (q (q (q (w 0x2bb434580cf01f6 0x1f5c0148183000e 0x7c35988c905ba 0x32140a3403180a6) (w 0x14c01882d502b2 0x1a42018c01f0b46 0x17442f081d308ea 0x21f2029c021000e)) (q (w 0x178401240678072 0x25c02980259a66 0x1c0738031001a 0x17b4163409d8042) (w 0x543ee8819077a 0x3400f8021013a 0x14b204ec031000e 0x170420a8a2305d6))) (q (q (w 0x227453880c300fa 0x19fc44b866911d2 0xafc538407d8cee 0x7c432a84270cd6) (w 0x1f446082fd015e 0x1a403283210646 0x229c3a283ed169e 0x1eb4436886310ae)) (q (w 0xa1411480ef054e 0x39fc69985d10bc2 0x25c12e800d0062 0x39fa032cc1f013a) (w 0xc40068097004a 0x941748064804b 0xef41638350804b 0x17c43d487930d22)))) (q (q (q (w 0x3400f80210932 0x9401886cd000e 0x1a601283a480cb 0x9a4213828103e1) (w 0x240410a407d840a 0x1f64046808b1e42 0x852046c01f0ff6 0x3c9431d80910cd6)) (q (w 0x2b43ec808d02ea 0x121a046c01f0ff6 0x287429489ed078a 0x24fc47486e1098e) (w 0x1f432a86591146 0xab41958329011a 0x1a4404857709ce 0x4942a98797006e))) (q (w 0x1ff405687fb0bca 0x20144008803007e 0x7c3ec87950ffe 0x94032800d000e) (w 0x8d8062 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298140915526728638496),(1,864778000343646241),(3,1695879),(4,102815746990194),(6,13893058606),(7,98967590600843),(9,98967590600851),(11,1085485721388073107),(12,12550824087),(13,981886984019648647),(14,995415378846400626),(15,193),(16,14698537099),(17,1135039605570945070),(18,72543814250570160412712992),(19,1058448728715944075),(20,1761313),(21,1927573629823041559),(22,309519165923789312967666040849),(23,102815948431406),(24,1080993117078241438),(25,7379418289546906960006),(26,7932937708645966045231),(28,2535581007247792759326507889188896),(29,12550291534),(31,1053944571681431595),(32,942113),(34,1135012671697158205),(36,7707939643711617854771332781965404),(38,67707446821770989517668383),(39,1013428127618678984),(41,1139531116141101171),(42,1085470326144426030),(43,129205166882862),(45,1008893736967208993),(46,139103321940141),(50,72543814304624902692651040),(51,41872974044460062340485079954446737440),(52,76473413536700804352950304),(53,9335065931074389008499),(56,8302030249090315984943),(57,132503030603822),(58,131955825115286),(59,309519165923789312967598931985),(60,58654497756311884297828637389781024800),(62,3367566349723811174008506522734041219752673290),(63,1008911880318844961),(64,68613440102104832433602606),(65,114852565058373787259985949),(66,16980517071),(67,1085497266461089838),(68,1008911880318091297),(70,594278926340670754097522278431),(71,6368958896100940945220405467365416),(73,309514329630070911862493757466),(74,102815881322631),(75,942144),(76,539789010548616072404778049552),(77,856725237389413639797416255547),(79,11584848044704326213661),(80,87421711753318),(83,1139534415414288499),(84,132502762373166),(85,864778000343957537),(86,8043645209524696244251),(89,32156202863227121072993496880998664564072807374874),(91,4584369330238999902557572564484155),(92,8892317050057724100802),(95,3925101312742167678799194081404364583195639833),(98,11342766126),(102,72846562236837976754987054),(104,343041848662213785122819237991125008777247),(105,986375739837390950),(112,103915392950440),(117,67707926540710701169852530),(119,16107888793),(120,1008911880251170849),(121,11208286254),(122,118206560616494),(126,1855545175393820720),(127,32156604310669429878189600942421055399524454105113),(128,11419252837949405595159451846625899961209319538710),(129,4746559263381889697719562751402031),(130,1017933376915988594),(132,1532070),(133,309519165923789313519502458912),(134,1085491219952951490),(135,1013428126544494616),(136,132503030800430),(138,130853293572142),(140,102815813951534),(141,9298240006267967332398),(145,1080995317913600047),(146,14362820694),(147,1360219033223684131),(151,986391134141218973),(152,118210050646062),(153,8080538682834816122944),(159,68010157955075362331500591),(160,13578434003444926529613),(163,68009715179173298262220833),(166,1080982120619196528),(168,5111721875293159824528658563309614),(169,309514329630138468605683433504),(170,1071959527262396462),(172,8301967165164052029473),(173,846779544417386610),(175,98967590600871),(177,1008911880251293729),(178,11843372698607374835771),(179,16040714286),(180,8302030246898340216989),(183,932347939015188526),(184,92370185011247),(185,7896143326083057541166),(187,10588940040805330313248),(188,704545),(195,16040878126),(196,1013430325701976209),(197,1085485721522225199),(198,102815612420143),(199,9298244504369499177074),(200,343044507239979073989135416893476788502544),(203,138551015473266),(205,58490798723075880677968158066087682080),(206,6862864415637401133103),(207,12617998450),(208,1013430876666085521),(212,8301908617815516635167),(213,87421711687744),(215,87421711687815),(216,8781587041618364645515),(219,104576031409769848825667615),(221,8892141388778313203742),(223,71032730812578761746235438),(224,9298023791699646570557),(225,15705227370),(226,8301908587577402974236),(227,1071953473639374865),(228,123709756252305),(229,16846266539),(230,97866803634222),(231,15771516974),(235,113259362172975),(239,264948488252807814700314394650),(240,1085487920612655218),(241,34458075442046894512341010),(242,873785748683309102),(243,9261130278809323151424),(245,16778911790),(247,343044673616599911954116883166103008796786),(248,14905419600110310195234),(250,873793445264703622),(251,72845602988080061053517840),(254,132502359425071),(259,1071959527463673902),(260,123709823328401),(261,70730204191756073057697838),(262,968366290069798959),(263,963884131120365614),(264,309514329630111447007919161370),(267,8782565638935674197615564604915744),(268,9224218816400669696046),(269,118208171499634),(271,120410952949874),(273,120409073901703),(278,1085491218274836637),(281,8670843515787013316754),(283,15772114990),(284,139103322202307),(285,8670987648569691291695),(286,71938687199414003157778566),(288,708167595791243854139286085654),(289,12550561906),(291,37783101309056312618377248),(294,8855365002463449587776),(295,75565021909394467343876142),(296,15771689006),(297,779216205164716078),(299,16174620718),(302,12483190842),(303,132504842944626),(304,8892402614602420560048),(305,113809922727967),(306,596751176210287413101706469422),(307,16912449651),(309,1013431422797365278),(310,96768433111086),(312,132502762119214),(313,131953945608238),(315,9224358427989453660206),(316,1071955679173247022),(323,15772377134),(324,1022419930287661190),(325,7158178967747667476526),(329,2271877479334687806636249575604240),(330,810745249437671470),(332,102265923723310),(335,8781704123664273989678),(336,118207633670168),(337,14429511726),(338,563013181447299101),(339,76472601839429165694599283),(340,18136064199188913963876374),(341,113260301385775),(342,37782916774041237999403034),(343,64986847155739877570740368),(344,1017933926738837618),(345,623997648529084118404787978426),(346,113257415565343),(347,8781587041621451612299),(348,990912328102273183),(349,927848735421055110),(352,1418702608272990267),(354,9224385467180545163422),(357,986391685037965471),(358,1855551772127928349),(359,12550824050),(361,16174932169),(362,8301967180557349027873),(365,1085498366778532045),(370,48060520500441234064810012),(371,10671595667),(375,14362239079),(383,132504842944693),(384,981886983817388059),(394,14362820723),(406,1139513521673158810),(408,708163969013839053447290413078),(411,14362820711),(416,1008923974476546137),(420,16845856882),(421,15973703794),(423,1080984870673580113),(424,8338914716297001484391),(428,1085498365973209227),(429,9261229409685554659462),(430,118211795861618),(432,16980492402),(433,7362824205291480153206371719323709),(437,1134992874849968189),(439,118211594559694),(440,1085491218274844829),(442,1008875042853593179),(446,309514329630138468605683499040),(454,87421711728779),(460,14430093507),(462,16107331696),(466,2072690),(467,80273610948695),(468,113263121064070),(471,9298140915528608497696),(472,123708950962321),(478,343044507442738779007729504566237886537760),(485,1135039059506552947),(487,55497419007053436558229603100800909382),(498,326708294806515845435940535640251162910752),(501,1053962173398212746),(503,123705729720467),(505,41875550224953371713215537228148113440),(506,123708078530705),(508,118207634554944),(509,1837523629186318408),(511,8892344074404871290994),(518,279807093454649707523289243680),(537,309519165923766788373600247825),(538,118210050646151),(541,5111761502069282085085691826634816),(545,9298240005718076661856),(553,14429888659),(554,15052993577442018426905),(555,1085484072456175761),(557,1080981022584717456),(568,41875550224943700084874300167228350496),(569,120410953375858),(573,8043735295270669844595),(576,981901281160478835),(588,16846119026),(601,12765583798203610259485),(609,14161436786),(614,1071971074416271499),(631,1745010),(642,1859699),(644,124258908332146),(645,109412398870107956041179215),(646,15973441650),(647,118209446469678),(648,1482866),(649,1139532215182966941),(650,1711436585461702748),(653,309519165923766780676683456544),(654,981902930495455347),(657,10671513714),(658,1126024165952209010),(659,12987070831177098764368),(664,16175161458),(676,981902930294153331),(681,14429610098),(687,8043748806619307769971),(691,981902930159935603),(693,15772278898),(695,990912325082046578),(705,1135039061721415795),(709,1135039059573661811),(713,120410952753266),(730,1139543211976966304),(731,103366643761266),(737,12550717554),(738,15973834866),(740,1761427),(741,107212048482320),(742,120410952908914),(743,120410952876146),(744,1753203),(745,13825368142),(751,16107880560),(756,12550586482),(760,124259511984242),(772,65894390196772981538078835),(782,15089887040847405711394),(784,3514655),(786,309519165923766794971811274812),(787,1126024162059640946),(788,3318029),(790,1135039062325395571),(792,102815746965618),(793,3416349),(794,3514653),(795,130853696258094),(802,119860928594035),(806,309519165923712737481087778833),(809,19647258394225192691089440),(811,3481903),(813,14429929625),(815,64987511373633969777156236),(817,4169450585156269498400),(819,67706930105748257946779681),(820,3383611),(821,3416379),(832,3547457),(837,67706930159792552986853409),(838,711649014735487006),(840,80273610948710),(843,87421711761553),(850,8855419042361449373723),(854,86869741027358),(857,1008911880251703329),(859,11142342363015744405542),(861,3514715),(868,1053922586415644778),(870,1917155),(873,4169450608248563826730),(874,3416427),(879,132506252337354),(888,927847086958968896),(897,3383659),(919,684627416971264024),(920,1085484072456282306),(969,837749804301860922),(971,864771402066083904),(972,1071971074416681099),(978,981864992377716826),(980,1008886590141939808),(981,1085498366912733360),(983,4612172457219889520669),(986,87971601817739),(988,124805241299082),(990,1134987379708313724),(991,4169401058206094327840),(995,856720401243413320762238025787),(996,37782879876059936313434141),(1003,1008911880251736097),(1011,14362574876),(1032,37782510941170765608124448),(1059,1080969473349263407),(1079,12013895848),(1085,9298167939323516395550),(1092,1080987069696835665),(1099,3383583),(1100,2629919),(1102,10551947470165694996502),(1103,9298167922280885215325),(1107,981886980193509403),(1121,10738720915),(1124,1008911880251637793),(1126,123705729663121),(1128,14429708442),(1129,109962371203209),(1130,118211527385238),(1140,3514721),(1141,29319845722916825407553568),(1149,118208171556999),(1150,3383643),(1154,8855491084563197567006),(1164,3416445),(1169,16980492475),(1172,120409073901718),(1173,14698602643),(1175,102815008735371),(1178,14429716639),(1182,3383631),(1183,3416411),(1184,139104395993282),(1187,87421308977176),(1192,837755299443515453),(1202,837756402579324955),(1205,3481969),(1206,1135030266030686301),(1209,113262785183791),(1212,4612100385331260882976),(1217,309519165923789295375412863002),(1225,9224444022773874122891),(1232,13087531094),(1236,109412398870107956040917039),(1249,9298212957725321977899),(1260,120407261962379),(1262,15101173920),(1266,118211594535112),(1268,123705729695889),(1269,995401083450130588),(1282,15348200029416728420384),(1285,16040943662),(1301,120407194837137),(1306,37781330205425513064038426),(1312,1013430325702025361),(1315,981886983818403975),(1317,1013424278791012509),(1320,1414212750393434138),(1325,16980467758),(1330,202868284817500),(1335,64985629305801505275248672),(1347,15101173963),(1353,229256563753020),(1358,309514329630138468605683425297),(1361,8781614063769106317451),(1362,19647258430245742634549270),(1367,10738720903),(1379,29319845722916825407553565),(1382,1558361475721682970),(1383,1558363679241240667),(1387,87421711687819),(1393,10671579283),(1399,37782916796570231252451357),(1404,11806479192865622065184),(1409,1860104854275063899),(1425,130853696225326),(1427,14430126286),(1444,118208708296839),(1445,15973703867),(1447,19647258443765338347929626),(1476,96718677547955175890878481),(1478,87421308977238),(1480,8892402616800571138193),(1490,927843788424085562),(1493,113260302041135),(1496,873792346625597578),(1498,14362591262),(1501,12987070831177165439005),(1503,927847086958313519),(1511,986391134678106271),(1527,9298172442926029996188),(1530,927843787483856943),(1534,118208708395143),(1535,968361340858089606),(1539,16175194339),(1540,9298172442926768193692),(1547,12987016787981905813536),(1551,10604142622),(1554,1085491220020101314),(1560,9298140884736309698590),(1563,15101083808),(1570,675620217716523094),(1582,12550660243),(1584,8043618171438351753274),(1588,12987016787981637378080),(1602,15973605571),(1604,11843372707404541820988),(1605,981870487519322139),(1606,87971601817747),(1607,873801144060690566),(1624,708166386865487349836331925536),(1626,11946754095),(1637,14429864089),(1643,79171682951199),(1653,309519165923789306371401580573),(1655,842272647530389643),(1678,98967590625448),(1680,80273610948723),(1688,8265123242997524987979),(1689,15704416362),(1692,16175194158),(1693,1008905284121591904),(1694,1080943082922958879),(1698,98967590600806),(1701,1053929183887835183),(1705,1008919575893114927),(1706,11806425149670160719904),(1722,8892402629996791070865),(1725,123708950970513),(1726,1013416579524960401),(1735,1013426477411336337),(1741,1013430876666192066),(1742,12765583798204147130397),(1753,1085497268340654256),(1766,37782510941170765541015584),(1770,1878069770197631005),(1774,864770297587687455),(1780,1080977170870698031),(1784,15033327712),(1788,792357796324418850233786949664),(1789,981863889644150815),(1790,309514329630133965006056054801),(1791,8855491099955487432747),(1792,927843788423381039),(1795,86444025976190899132301334),(1797,14631485530),(1798,13825138766),(1799,113255536517151),(1800,14429708315),(1803,11584825526706122383386),(1811,106662426919046),(1819,1135020365459718191),(1820,16779190318),(1826,9298140900131283918875),(1830,8043645193034236928064),(1835,86868264345647),(1837,79171682951215),(1842,1135020366399406204),(1848,12885614656),(1855,16107069552),(1861,10671562897),(1871,16913186940),(1892,118208171581585),(1897,1927623107913670682),(1908,1761475),(1910,120410952949894),(1911,118211661258899),(1916,309519165923708233881460408337),(1928,69291121041790809157195973726378098714),(1936,12765561280206010277919),(1946,1562831538096660506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa1435b854b0da5 0x139c53285ae8123 0xa141d287f10aee 0x1fac3f687e50fc6) (w 0x373442c409d801a 0xbda051c8651106 0x118c79040af81ba 0x18ec1fd893f09c6)) (q (w 0x30c3df8175086e 0x1874057874d08aa 0x1f42bc82010406 0x1eec01b80910d6e) (w 0x1f6142822910ea 0xbd40f1821302e1 0x227415e80c10116 0x196433586210616))) (q (q (w 0xc84191807d0caa 0x391443a885f169e 0x341148285000e 0xc9c408885480fb) (w 0x7c1de807d0072 0x154c0068285000e 0x1f4436806680fb 0xebc051822901a2)) (q (w 0x274006828500d2 0xc40128065011a 0x1a6193809280cf 0x216c35283a5110e) (w 0x27403388671bfe 0xc40068065011a 0xe43564065804a 0x1ddc3c587830f12)))) (q (q (q (w 0x9403287750f0a 0x960068031003e 0x14543ab84e10add 0x26a438186f70106) (w 0x17c429e83a51012 0x19600380210f2e 0x14a033c3bd0f51 0x9405380250472)) (q (w 0x348449585d080a7 0x21f203ec0070042 0x225c33b85e115f2 0x12b406082408107) (w 0x160c29984910892 0x174400685670c5a 0x1f404b82850106 0x14c012800d04ba))) (q (q (w 0xd4434840539cfe 0x8424c85f1058a 0x1b340298025000e 0x114156407d8062) (w 0x13bc6cd84e102d2 0x20240568577075e 0x1fd44028803007e 0xe94006801f0fb2)) (q (w 0x1f4018802500a6 0x19e454989c2807f 0xc042388d55169e 0x366c2708169008a) (w 0xa1400f84ef1dd2 0x14c1d283af001a 0xfc03e8031004a 0x138416687688107))))) (q (q (q (q (w 0xc246cd83f50cd2 0x17c19384ef0e4a 0x1fb46ff86a5110e 0x1f401f8083104e) (w 0x9402983a5001a 0xfe60f80258062 0x2414029c3270cc5 0x1e2c01f83a50f1e)) (q (w 0x7c01287750eee 0x5e2012c00d0062 0xfe00f803181e2 0x35ec2e5407d804a) (w 0x1f416a81470326 0x60c003801f04c6 0x51c0ac4083804a 0x1ddc3bd807d0117))) (q (q (w 0x9600f80250106 0x1f6012808504cd 0x5941608e1715f1 0x229c431885709ce) (w 0x1f404b83270bc2 0x1414006823b04ba 0x20e042802480fb 0x174434882db002d)) (q (w 0x321400380210bc2 0x1a2046c0250b3e 0x229c43188570452 0x178469987e910fa) (w 0x1f4041808d012e 0x167c2e24069801a 0x97a03ec069004a 0xebc2a9879306b2)))) (q (q (q (w 0x321404181e1000e 0x23601280690b3e 0x1ef402f82b70e51 0x1e5c15b8ddc8123) (w 0x42a9825f087a 0x20c64281e1011a 0x1c012859f00d2 0x37ea049c01f001a)) (q (w 0x10f42cf87a5056e 0x1b2415b8d4a813b 0x28d413d82608147 0x10f42cf80a30452) (w 0x28c08e809c8147 0x97c21e80910126 0x78404680010aa6 0x3214003808300fa))) (q (q (w 0x1a4012859f001a 0x1a3203ecc1f00d3 0x154c12f87310f32 0x1c03e8bb509de) (w 0x1a4012859f190a 0x167c642810c80d3 0xa94525876480fb 0x178442b887d0a9e)) (q (w 0x167c642808504ba 0x94034807d088e 0x97c54386de80fb 0x94034859f190a) (w 0x4c345406980fa 0x13bc28882b71722 0x1c0b182ef04be 0x112c014859f190a)))))) (q (q (q (q (q (w 0x9400f88c90aa2 0x22c16a407d80d2 0x167c642806900fa 0x1742012c01f004a) (w 0x940068007006a 0x1d5a03ec56b00d3 0x6040d581071306 0x49403b80e90e22)) (q (w 0x202403285e50ff6 0x201440187fd1002 0x94006801f0fb2 0x196034807d074a) (w 0x1f8c0e084e708e1 0x1794010812511a2 0x1fa43f287f10f26 0x1c012800d003e))) (q (q (w 0x1de034807d074a 0x21c43b480b30a51 0x37e46aa83670092 0x195c33b86f7024e) (w 0x18d4474866d0cd2 0xaf4769896d060e 0xbcc08381210382 0x9403280e911a2)) (q (w 0xe9403b80670042 0x34003807d00d2 0xdd428d4049803e 0x3a7c70585e5064e) (w 0x12409285df0386 0x7c03b80670042 0x1f41d28007001a 0x1a4291806500d2)))) (q (q (q (w 0xd40064049804a 0x942cf8361000e 0x1242cf83610ba2 0x97c21e81b0806b) (w 0x3a42a989a117fe 0x196003859f0936 0x10a42258a9d0e41 0x3a7c3f486911546)) (q (w 0x7c73885e51c16 0x167c169834b000e 0x1a40328125001a 0x148c0128049006a) (w 0x49201ac069004a 0x218c2f085e500ca 0xd601a80250092 0x3a425684c305e5))) (q (q (w 0x20042bb80528093 0x177c2f28e9f0fd2 0xe9402481250386 0x3400f806900fa) (w 0x1941ad400d804a 0x1a4003861105a6 0x94006859f088e 0xb9434b400d806a)) (q (w 0x1ed4333805b02fe 0x1fc044814b191a 0x14e0c18035955e 0x5e202dc183186d) (w 0x19600f800d1ce2 0x69439789470065 0x4400a83b10b96 0x2abc032805b0716))))) (q (q (q (q (w 0x7c01280530306 0x13460f400d801a 0x25c006801f004b 0xaac029c1cf0067) (w 0x34012805b801a 0x23a40cd4025803e 0x2be40a9867f0f02 0xa141d2878f176a)) (q (w 0x1df43c58783085e 0x16c02687750ef6 0x3400f8053004a 0x4b41fc84ac804b) (w 0x1343fa847301d6 0x1fea029c00d003e 0x17940928053048e 0x20041d2880907e6))) (q (q (w 0x1fdc3fe8803049a 0x9400f804d100a 0x2da029c033001a 0x2ed419384730d9a) (w 0xc9c08584e110f6 0x1e241d2878f120a 0x1ddc3be878b0f06 0x9400f80530eea)) (q (w 0x2efa012c033001a 0x34019c01f009a 0x3bb4777860880a7 0x3a4151800d095a) (w 0x19618a802500b7 0x19e03181ab0e21 0x17240ce8bfd05ed 0x1f1c3ef406981d2)))) (q (q (q (w 0x23a42568c1708be 0x355433b867f11fa 0x3400f896d008a 0x94034806480ef) (w 0x3d45ff4065862a 0x1f60748553071a 0x7c46882a30265 0x23f46ce407f804a)) (q (w 0x12b460b845f0d82 0x1d5c03f87fb1c9a 0x1f6401280e900fa 0x19400f800d0fee) (w 0x1f600f8801066e 0x139c60b8b030d81 0x343ef87f10fc6 0x2b3c60b883280ff))) (q (q (w 0x25b476986bb11d2 0x23441c681c1020e 0x126c006801f188a 0xe9403f80f501d2) (w 0x194074821b0b9e 0x1940e7407f804a 0x1f9c51587208107 0x15dc2178aef0c9a)) (q (w 0x70c74f87e91072 0x49403e800d0bca 0x94032807f074a 0x139c08540858106) (w 0x382c3f48839064e 0x2142f281c31d3e 0x49403e800d0106 0x1f6032807f074a))))))) (q (q (q (q (q (q (w 0x1c440d580451525 0x139c60b86c300c6 0x87c3fd83a51012 0x34012801f0fee) (w 0x210203fc06500fa 0x343ef883302a6 0x3b24444819100c6 0xa1410f83a500ee)) (q (w 0x9400f80e900fe 0x1de006807d00ca 0x1dc092801f1ce1 0x2160068e0c80ff) (w 0x149c25a849f079d 0x19fc2be88e918d2 0xc9c57c893d081a 0x21b401c815301fa))) (q (q (w 0xe942f28e9f0fd2 0x1fc1428085085e 0x1f40328077024a 0x1de2738a6e8073) (w 0x1da40838f350965 0x1dc4448ec911a2 0xe941e38887064e 0x20f407485cf10b6)) (q (w 0x1fb400f88050bbe 0x21fc0068065004a 0x54a03bc0390106 0x20140068889108e) (w 0x1dc01c87ed003e 0x12b435d8acc80ef 0x3b243b481131da6 0x3a442d84e700ee)))) (q (q (q (w 0x941d28887064e 0xe440287ed00ca 0x19407485cf003e 0xe601c85df004a) (w 0x1de01c833710c5 0x1ebc3b18ec907c9 0x73c43284431a62 0x219c42983a510d6)) (q (w 0x1ff43f28077043e 0xe4012800d003e 0x41c528407780ca 0x2be433b866911a2) (w 0x1f941d2886b064e 0x1dc1428065004a 0x7c01c87fd10ce 0x218c2f2812501d2))) (q (q (w 0x53a012c039004a 0xeb41fd804b0162 0x18a42aa85bf0282 0x25ac0f8861d060e) (w 0xbf4319866b0daa 0x18ec31f822705f6 0x1d9470382a9154a 0x1bc1fa896512a2)) (q (w 0x7c40087870732 0x3443687ad0fd2 0xdc01cccd7004a 0x1e1c41c869110ee) (w 0x1d406082870bc2 0x7c49580ef021e 0x9400682a30532 0x19615281c48097))))) (q (q (q (q (w 0x21f452d803910ed 0x1a44087803700ca 0x1d406080e301ba 0x1e1c3f4883910ae) (w 0xa8c1cc804b0bc2 0x940068299003e 0x7240c48cb0806f 0xdc2e84039903e)) (q (w 0x4dc34840379cfe 0x23344f480e501be 0x16e02d85d08097 0x11cc5934037806e) (w 0x1be0068ba480cb 0x3401b8065066d 0x3b407982f080eb 0x19ac04f8ed3057a))) (q (q (w 0x18844b287e712a2 0xe41fa81890c76 0x7c3c387e91002 0x1940c385f119ae) (w 0x1d43c388390c22 0xdc24c82c5001a 0x1942ef4039804a 0x13bc00e81a080eb)) (q (w 0x3400f86f080ef 0x1c5c326883a80fb 0x1aec015810080ff 0x1c8c08e81b7078e) (w 0xc9c384871b0e3e 0x193403087888057 0x1f4037807f0056 0xd3c732836f08be)))) (q (q (q (w 0xe6403b83a50a66 0x940e7800d003a 0xcdc015c039006e 0x209c03b8d3c80df) (w 0x1bc3c585df107a 0xe401b800d004a 0xac1d2800080df 0xe403788790fd2)) (q (w 0x3be43904001806e 0x20043f488390096 0x70c1d285e51d3e 0x3400f8065024a) (w 0x340128075050e 0x262015c001006e 0x234c13640399df2 0xf40218bef00f6))) (q (q (w 0xf64f481bd1d16 0x2abc5ff83370d21 0x10e0d983ef0f6a 0x2025c8fb17fd) (w 0x1dc387406f83ca 0x31842f28433024a 0x1fa43f587550fe2 0x3421d87ed0fbe)) (q (w 0xa5401e4075803e 0x12bc46a83a8807b 0x1ee00e80e90a66 0x179441c80390bbd) (w 0x1ec09281c31d3e 0x10ec2888005007a 0x341d28075003e 0xac0e780010086)))))) (q (q (q (q (q (w 0x20e201ec025006e 0x3a7c46685e50072 0x37c1ce81250386 0x1d401e806f0aa6) (w 0x7c02183a50876 0x73c0158001001a 0xaea000c025006e 0x2e0058011002a)) (q (w 0x3802000c00d0002 0xfd45d54011801a 0xae00682aa802b 0x342f08e570ba5) (w 0x4400040378002 0x11cc1b785328023 0x3400a80008073 0x22641984015804a))) (q (q (w 0x173c02280c11aaa 0xf6006801f074a 0x179419281771961 0xf601e81250fce) (w 0x10e000800d1bd1 0xac021813f0079 0x940068001006e 0x2ed2008c011002a)) (q (w 0xdc008826b0072 0xad2008c025001a 0xde0008015801a 0x3403b8e0f0249) (w 0x4401b8001004a 0xde000800d1756 0x2ed42f080771755 0x9400880370f0e)))) (q (q (q (w 0x344b98001001a 0x345fa40118002 0x37541d2887c806f 0x35544ec86791c16) (w 0x179440089510d22 0x4942e885df0fce 0xfd455788c3126a 0x44000801f037a)) (q (w 0x6cc523403d804a 0x7403d88fb0a6a 0x179409280e90b9e 0x396a021c00d0bc2) (w 0x440218839007a 0x2c000800d004a 0x4601f8001801a 0x2ac10484951b1d))) (q (q (w 0x60c00f80111afa 0x27741ca40118002 0x232429c845b0772 0x40c1800d003e) (w 0x7c01a40118022 0x4461b80258306 0x2a000c0010306 0xcda000c001001a)) (q (w 0x4600f88010cb6 0xd6006801f0099 0x741ff40118022 0xf624c83ae803b) (w 0x38e44a0865b0ba2 0xbda008c0110002 0x1362a8803f841a 0x309201fc0dd007d))))) (q (q (q (q (w 0x17442f2807109de 0x250401f8125075e 0x44029802b0aa2 0x115c0fb40118002) (w 0x4941ae806100fa 0x1fdc40085e50bc2 0xd4000800d003e 0x342a7804e8057)) (q (w 0x19400e40358002 0x2e42268034803b 0x35d201ac001001a 0x7546a280730b1e) (w 0xa9443e85b50bb6 0xd442b81a90eca 0x7c2e985e10fd2 0x154469c8011001a))) (q (q (w 0x3400e80010056 0xf2008c02b0002 0x442e88e3906c2 0xcc008c0011a72) (w 0x5400e402b801a 0xac00680110002 0x440068e0e802b 0x85a008c015024a)) (q (w 0xbf417d8293038e 0xdf40a982490d96 0x6ec13c83270a56 0x8c61882650f02) (w 0xe941ae834b0a22 0x1dbc3ba85ab0bc2 0x1df400f87770f0a 0x34e424d8787001a)))) (q (q (q (w 0x44000865b0e5a 0xe9415983fe802b 0x38e400681cf00ca 0x543c185e10002) (w 0x13200ac0110f0e 0x164c34640238542 0x154c00083a503de 0x9fc07f402b801a)) (q (w 0x28d4474867704fa 0xc14083866f0cd2 0xac411482bd0b9a 0x1dbc01586cd0f12) (w 0x54011877d0f0a 0x17841d2878f064e 0x400687870f06 0x7c00887770eea))) (q (q (w 0xce19389788057 0xd6193827d1021 0x9ec2ba84571b65 0x2e2457c86070e12) (w 0x1b2c36186811232 0xcc17e8035017e 0xf619387850ede 0xcc17e8035011d)) (q (w 0xb0401e87890452 0xc9c01587811862 0x17841d2835d0f1e 0x1ddc3c287750f06) (w 0x1e1c006877d003e 0x400880150046 0x5460f801c802b 0x2ed40088001001a)))))))) (q (q (q (q (q (q (q (w 0x5602080118022 0x54001837101e1 0x7c008818302f2 0x4602d80038002) (w 0xc00880690ba1 0x2eec03c8ac68023 0x1fdc08187fa802b 0x8e006801f0fb2)) (q (w 0x604132810703bd 0x179409280e906ba 0xd2c0f388010ff6 0x343fb8d391c72) (w 0x4400185311006 0xcda015c01f0002 0x4400f8801043e 0x19c01140338006))) (q (q (w 0x1fdc3fe802b0066 0x44298800d003e 0x8e00180250002 0x396c0d78ad7074d) (w 0xce41c85f10057 0x13d406983410029 0x18c39083a51d3e 0x8a401987e712a2)) (q (w 0x1fa4436883910c6 0x87c09281c30bca 0x12641a58e39180e 0x40088531001a) (w 0x560118003004a 0x2ffc02580f3053d 0x34e400880030a62 0xe34019c5530002)))) (q (q (q (w 0xd6001801101d2 0x9e4291827103c9 0x2b5c3c9403d84f6 0xb9c00a80370036) (w 0x441d2401b8006 0xd0401e88ea806f 0x218c05084e7064e 0x17943f48e0b1d3e)) (q (w 0x34e401a8361024a 0x542888023004a 0xd600080110006 0xa0c408401b8036) (w 0xc9c01288330e2e 0x5401a80371c6e 0x8c00d800d0006 0xf1c7088210804b))) (q (q (w 0xf603187230e36 0x8a442c8dfd0e45 0x14c471b8025007a 0xdc00d80230022) (w 0xc7648015001a 0x3b246a98001006a 0x6e001800d006a 0x4942f2802b1071)) (q (w 0x3401a82e70036 0x95c007401b8006 0x44019400f84e2 0x26c06f8f348047) (w 0x20e43f48c8b03ca 0x3401181250bca 0x6c01b804512da 0x54288800f003e))))) (q (q (q (q (w 0x400180110a62 0x8c006818a8047 0x1f243f440258002 0x3a7c3f385e51072) (w 0x940928e0b0386 0x40088531001a 0x8c00a801b006e 0x6e29181e4802b)) (q (w 0xc00a80430fd1 0x1444007801a8047 0x3e00180110002 0x54520804303ad) (w 0x6e0068003001e 0x215c43b87c90ec9 0x63c01180431072 0x440078531001a))) (q (q (w 0x54116801b006e 0x3400580010006 0x2001c9230003 0x17e4000400b80ae) (w 0x3e09e8000801b 0x2008c13b0001 0x4d400040158272 0x8e09580008037)) (q (w 0x2012c3170001 0x17bc000402b8636 0xd61a380008067 0x201bc31d0001) (w 0xd24000403d8bf6 0x10e1678000807f 0x2017c02f0001 0xd1400040458232)))) (q (q (q (w 0x1360b780008097 0x2029c5090001 0x63400040578a1a 0x1960df800080b7) (w 0x2033c2070001 0x170c00040698b6e 0x1c610c800080df 0x203accef0001)) (q (w 0x8dc000407982aa 0x1f62f4800080f7 0x203fc24f0001 0x31740004083925e) (w 0x2261448000810b 0x2045c6310001 0x2d2c0004027804e 0x23e0978000811b))) (q (q (w 0x2048c2b90001 0x9cc0004093886a 0xee01d8000812f 0x204cc2770001) (w 0x424000409b8446 0x6600c8000813b 0x204fc15b0001 0xb2c00040a1913e)) (q (w 0x17602e80008147 0x2053c11b0001 0x15400040ab820a 0x2b65e7800080ab) (w 0x2057c9290001 0x4c400040b18516 0x2d664780008167 0x204ac0950001)))))) (q (q (q (q (q (w 0x2400040818102 0x2de11980008013 0x205cc1510001 0x90c00040bb865a) (w 0x3060cb8000817f 0x2061c14d0001 0xf40f54001833e 0x316062809c818f)) (q (w 0x2c400880e100fd 0x31401e802f012a 0x1784287869080ff 0xdc04c80110ba2) (w 0x272064c07f007a 0x33ac43e40cb8796 0x2ee01580bb063e 0x2d4079825319ad))) (q (q (w 0x1e1c3b280bb001e 0x21bc2f085d31a66 0x25c143803d0192 0x1fc06380c5011e) (w 0x31e07982528177 0x9b205dc0bb1be1 0x3260fa825b01e6 0x1a4288809906be)) (q (w 0x2ec02183a50be2 0xf4062807f011e 0xc400f82870d9a 0xc601e8e39003e) (w 0x19203fcb491645 0x1960068a0b1326 0x38e2047c51302d9 0x1c10540bb807e)))) (q (q (q (w 0x1fc088886e81a3 0x1540028d390a1e 0x296c71c80a6800b 0x114107400d801a) (w 0xd9a02ac0070416 0x1d413d836b1912 0x114c71380b1009a 0x59c001887d000e)) (q (w 0x1e2026c01f1002 0xa44016407582ce 0x1346a280750e42 0x215c43e880109ce) (w 0x7c2e885e11a66 0xc282800d018a 0x152001c09702ce 0x72c31b402d8052))) (q (q (w 0x1360b38073010e 0x1d61c9843d0199 0x2a40af835905fd 0x1e60b380c5022a) (w 0x351203fc0b10d22 0x1d6229801700ea 0x178403a800700fd 0x59c06280030ba2)) (q (w 0xc4282800d005a 0x25405840039be2 0x12c038402d805e 0x1822038c0330026) (w 0x18400c8721018e 0x1e1c6a2804b004a 0xb401985e10ba6 0x174406285db00e2))))) (q (q (q (q (w 0x23f42de84c4804b 0x305c1b186c10a16 0x20041e384e70216 0x174c699885710fa) (w 0x7c04b80250bc2 0x141400680030062 0x1643d5840e804b 0x5c00984510b22)) (q (w 0x19c1f5869108a6 0x1e1c030872100e6 0x17442f085d3000a 0x31401880251a72) (w 0x37c40018505001a 0x3c4450240038082 0x24083831f12da 0x117c016808b00d2))) (q (q (w 0xe9405580530aa6 0x1044018807b0d9a 0xc05d80970076 0x22c0508624800b) (w 0x117c01781f50172 0x34ec06085530a1e 0x14441d280ab00a6 0x214c03d86cd10ca)) (q (w 0x31400f8031000a 0x2ec04b803b0086 0x22404040058006 0x1acc3eb80ab039a) (w 0xc02180050052 0xe018801f018a 0x160228bb1015d 0x2b400c80830169)))) (q (q (q (w 0x792002c09b000a 0x17440554013810a 0x2cc00580178d9a 0x4a00cc003000a) (w 0xe00180190036 0x12442a4847b06dd 0xed428e401386de 0x4e009804f0722)) (q (w 0x104401d85050019 0x44007823c801b 0x2c00682511416 0x19428281ce8033) (w 0x2e005800d0032 0xdc05885c90ba1 0xf40038021016a 0x1552006c4110076))) (q (q (w 0x314208803b0ace 0x2c00680550033 0x3474229820a801b 0x1c01780450162) (w 0x2d41574025818a 0x159c03c85391496 0x1342238007003e 0xc08680251c72)) (q (w 0x9600584110076 0xa6001810d01a1 0x94014854f02e5 0x2c001800d088e) (w 0x2fc22985d0801b 0x314017802d1a3a 0x96c1e5826c805b 0xac01b886f00ba))))))) (q (q (q (q (q (w 0xae04580c5007a 0x22c01580130ba1 0xae0068003005a 0x153c4f284910abd) (w 0x34e40468057001a 0x34e402b85d10056 0x3c348400d8056 0x64009400f8022)) (q (w 0x17442f0850f001e 0x1a2007c00d0006 0x75460440118192 0x2640558ccb00ee) (w 0x189c0f5835f0022 0x14441d285250012 0x7c007803f00d2 0xc006800b0d9a))) (q (q (w 0x174065400f805a 0xc02180c510de 0x1334014400f801e 0x2c0018447004a) (w 0xe0078d39001a 0x153c4f280a50c89 0x2ec04680030ba2 0xe006800f1a72)) (q (w 0x2cc002807b002d 0x165df80038006 0xa005c06d0005 0x23a006cc1f056a) (w 0x197c0ec80350046 0x5c40fd858a801f 0x12040074011813a 0xe4c028843f017a)))) (q (q (q (w 0xa9c2ed806b01de 0x842b385c9003e 0x17c3908011001a 0x178400185c90d22) (w 0x3e2e8800d000e 0xc00781fd0139 0x1e60f800d000e 0x3600388d10ba1)) (q (w 0x2e3462280930ba1 0x3400d8ae30bc6 0x361d28007800e 0x2e003800b0075) (w 0xa1400482250ca5 0x80418f878b06be 0x429881fb03f2 0x14005805b00de))) (q (q (w 0x3400180070d66 0x1c2401c8076800b 0xec5da806304d6 0x1400580070006) (w 0x103418f8000800b 0xec00189050186 0x154402d4001800e 0x3043c180010006)) (q (w 0x2c3bb8bb5000e 0x600286b3001a 0x1842007c0070039 0x1c007803f0246) (w 0x600080050006 0x6000800b1769 0x10c0568bb100f9 0x5844f54005800e))))) (q (q (q (w 0x954023809102fa 0x5400280ad0146 0x1600380430002 0x1f2005c0070091) (w 0x9c366400f800e 0x2c055800f0f72 0x1400380430002 0x4208803a8003)) (q (w 0xd7a000c01f000e 0x2dc0fd81f90012 0x33c06c809f196a 0x400182f3013a) (w 0x1600680070086 0x184406c81fd0245 0xfc00182f3013a 0xec20880430002))) (q (w 0x600f8005000e 0xe140004003870e 0x142f08052800b 0x881f0006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h91 h92 h95 h108 h111 h115 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4073 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,Z917,(R u98 Z1938 98),(R (R (R Z3198 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z403 u71 71),Z4159,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1189,Z2115,Z3619⟩,⟨(R (R Z615 u92 92) u108 108),Z1447,Z2362,Z3879⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),Z2779,Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u116 (R u82 Z1009 82) 116),(R (R Z2006 u71 71) u111 111),Z3337⟩,⟨(R u65 Z447 65),Z1216,(R u59 Z2180 59),Z3686⟩,⟨Z646,Z1501,Z2381,(R Z3912 u115 115)⟩,⟨Z792,Z1770,(R u127 Z2841 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1071,Z2042,Z3465⟩,⟨Z512,(R Z1259 u27 27),Z2276,Z3758⟩,⟨Z666,Z1533,(R (R Z2537 u114 114) u115 115),Z3931⟩,⟨Z814,Z1854,(R u59 Z2928 59),Z4019⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4133,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1120 82),Z2070,Z3555⟩,⟨Z551,(R u82 Z1319 82),Z2329,Z3826⟩,⟨Z713,Z1606,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,(R u63 (R u59 Z3029 59) 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z941 u27 27),(R u98 Z1948 98),(R u122 Z3210 122)⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1196,(R u34 Z2126 34),Z3635⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),Z2367,Z3897⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),Z2787,Z3976⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,Z1038,Z2011,Z3378⟩,⟨Z455,Z1223,Z2211,Z3706⟩,⟨Z651,Z1507,(R (R Z2458 u47 47) u64 64),Z3917⟩,⟨Z796,(R Z1795 u115 115),(R Z2855 u115 115),Z4000⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4118 u115 115),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1076,Z2046,Z3493⟩,⟨Z525,Z1267,(R (R Z2300 u47 47) u61 61),Z3763⟩,⟨Z670,Z1538,(R u59 Z2608 59),Z3936⟩,⟨Z818,Z1867,(R u122 Z2946 122),Z4023⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4138,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1151 u31 31) u55 55),Z2088,Z3589⟩,⟨(R u91 Z557 91),(R u122 (R u82 Z1332 82) 122),Z2333,Z3831⟩,⟨Z719,(R (R Z1631 u31 31) u64 64),Z2747,Z3957⟩,⟨(R u82 (R u65 Z862 65) 82),Z1903,(R u127 Z3151 127),(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z966 u115 115),Z1958,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R u1 Z426 1),Z1202,(R u122 (R u98 Z2151 98) 122),Z3642⟩,⟨Z625,Z1480,Z2371,Z3903⟩,⟨Z784,(R u98 Z1736 98),Z2795,Z3982⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1057,Z2020,Z3439⟩,⟨Z472,Z1227,(R (R Z2222 u111 111) u123 123),Z3726⟩,⟨Z656,Z1515,Z2476,Z3922⟩,⟨Z806,(R Z1824 u52 52),(R (R Z2883 u55 55) u64 64),Z4008⟩⟩,⟨⟨⟨Z277,Z4123,Z277,Z277⟩,(R u18 Z1094 18),Z2053,Z3505⟩,⟨Z542,(R u91 Z1277 91),Z2309,Z3784⟩,⟨Z694,Z1542,(R u124 (R u116 Z2691 116) 124),Z3942⟩,⟨Z822,Z1880,(R Z2964 u123 123),Z4029⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4145,(R u7 Z361 7),(R u7 Z361 7)⟩,(R (R Z1176 u71 71) u95 95),Z2096,Z3596⟩,⟨Z568,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2341,Z3861⟩,⟨Z724,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2751,Z3962⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u127 Z3161 127),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z997 82),Z1987,Z3325⟩,⟨(R u65 Z440 65),Z1212,(R u122 (R u98 Z2163 98) 122),Z3670⟩,⟨Z632,(R Z1496 u95 95),Z2377,Z3907⟩,⟨Z788,Z1751,(R Z2804 u114 114),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1064,Z2031,Z3460⟩,⟨Z497,Z1233,Z2232,Z3738⟩,⟨Z660,Z1528,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3927⟩,⟨Z810,(R u116 (R u98 Z1837 98) 116),(R Z2909 u128 128),Z4012⟩⟩,⟨⟨⟨Z289,Z4128,Z289,Z289⟩,(R u82 Z1109 82),Z2057,Z3542⟩,⟨(R u91 Z546 91),(R u18 Z1290 18),(R Z2324 u111 111),Z3808⟩,⟨Z701,Z1549,Z2710,Z3947⟩,⟨Z826,Z1887,(R u124 (R u122 Z3003 122) 124),Z4050⟩⟩,⟨⟨⟨Z399,(R Z4154 u115 115),Z399,Z399⟩,(R (R Z1181 u71 71) u95 95),Z2109,Z3615⟩,⟨Z588,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2357,Z3874⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 (R u1 Z1663 1) 34),Z2756,Z3967⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),(R u127 Z3165 127),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4074,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z924,(R u98 Z1942 98),(R (R (R Z3199 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z404 u71 71),Z4161,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1190,Z2116,Z3620⟩,⟨(R (R Z616 u92 92) u108 108),Z1455,Z2363,Z3881⟩,⟨Z777,(R u98 (R u65 Z1692 65) 98),Z2781,Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u116 (R u82 Z1012 82) 116),(R (R Z2008 u71 71) u111 111),Z3339⟩,⟨(R u65 Z449 65),Z1217,(R u59 Z2186 59),Z3688⟩,⟨Z647,Z1502,Z2435,Z3913⟩,⟨Z793,Z1777,(R u127 Z2846 127),Z3997⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,Z2043,Z3467⟩,⟨Z513,(R u91 Z1262 91),Z2294,Z3759⟩,⟨Z667,Z1534,(R (R Z2538 u114 114) u115 115),Z3932⟩,⟨Z815,Z1855,(R u122 Z2943 122),Z4020⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4135 u115 115),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1126,Z2071,Z3559⟩,⟨(R u91 Z554 91),(R u82 Z1322 82),Z2330,Z3827⟩,⟨Z715,Z1620,(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R u63 (R u59 Z3030 59) 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z948 91),(R u98 Z1949 98),(R u122 Z3222 122)⟩,⟨(R u1 Z420 1),Z1197,(R u34 Z2132 34),Z3637⟩,⟨Z620,(R (R Z1473 u31 31) u61 61),Z2368,Z3899⟩,⟨Z781,(R u98 Z1730 98),Z2788,Z3977⟩⟩,⟨⟨⟨Z174,Z4098,Z174,Z174⟩,Z1051,Z2013,Z3405⟩,⟨Z460,Z1224,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3716⟩,⟨Z652,Z1509,(R (R Z2459 u47 47) u64 64),Z3918⟩,⟨Z797,(R Z1796 u115 115),Z2859,Z4003⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4119,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1077 18),Z2047,Z3495⟩,⟨Z530,Z1268,(R (R Z2302 u47 47) u61 61),Z3764⟩,⟨Z671,Z1539,(R u59 Z2609 59),Z3937⟩,⟨Z819,Z1874,(R u122 Z2947 122),Z4024⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4140,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1156,Z2091,Z3591⟩,⟨(R u91 Z558 91),(R u122 (R u82 Z1334 82) 122),Z2335,Z3832⟩,⟨Z721,Z1646,Z2748,Z3958⟩,⟨(R u82 (R u65 Z864 65) 82),Z1904,(R u127 Z3152 127),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u7 Z1962 7),Z3317⟩,⟨Z429,Z1205,(R u98 Z2152 98),Z3644⟩,⟨Z628,Z1490,Z2374,Z3904⟩,⟨Z785,(R u98 Z1739 98),Z2799,Z3986⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1058,Z2021,Z3452⟩,⟨(R Z483 u2 2),Z1228,Z2224,Z3729⟩,⟨Z657,Z1516,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3924⟩,⟨Z807,(R u98 Z1826 98),(R (R (R Z2884 u52 52) u55 55) u64 64),Z4009⟩⟩,⟨⟨⟨Z282,Z4124,Z282,Z282⟩,(R u82 Z1103 82),Z2054,Z3536⟩,⟨Z543,Z1280,Z2310,Z3801⟩,⟨Z695,Z1545,(R u124 (R u116 Z2693 116) 124),Z3943⟩,⟨Z823,Z1881,(R u124 (R u122 Z2992 122) 124),Z4030⟩⟩,⟨⟨⟨Z391,Z4147,Z391,Z391⟩,(R Z1177 u95 95),Z2102,Z3604⟩,⟨Z575,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2343,Z3866⟩,⟨(R u7 Z735 7),(R (R Z1656 u95 95) u128 128),Z2752,Z3963⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),(R u127 Z3162 127),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),Z1990,Z3327⟩,⟨(R u65 Z441 65),Z1213,Z2170,Z3680⟩,⟨Z633,(R Z1497 u95 95),Z2378,Z3908⟩,⟨Z789,Z1752,(R Z2805 u114 114),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4109,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1065,Z2039,Z3462⟩,⟨Z498,Z1234,Z2236,Z3739⟩,⟨Z663,Z1529,(R (R Z2487 u108 108) u128 128),Z3928⟩,⟨Z811,(R u98 Z1838 98),Z2912,Z4015⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,(R u82 Z1113 82),Z2060,Z3543⟩,⟨Z547,(R u18 Z1296 18),(R Z2325 u111 111),Z3809⟩,⟨Z707,Z1550,Z2719,Z3948⟩,⟨Z828,Z1888,(R u124 (R u122 Z3004 122) 124),Z4051⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4155 u115 115),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1182,Z2111,Z3616⟩,⟨(R Z612 u92 92),Z1406,Z2358,Z3875⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2757,Z3968⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u127 Z3166 127),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4075,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,(R u98 Z1943 98),(R (R (R Z3200 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4162,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2117,Z3632⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1469 u31 31) u61 61),Z2364,Z3895⟩,⟨Z778,(R u98 (R u65 Z1694 65) 98),Z2782,Z3973⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1023,(R (R Z2009 u71 71) u111 111),Z3341⟩,⟨(R u65 Z450 65),Z1218,(R u59 Z2190 59),Z3697⟩,⟨Z648,Z1503,Z2446,Z3914⟩,⟨Z794,Z1781,(R u127 Z2847 127),Z3998⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4115,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1074,Z2044,Z3488⟩,⟨Z517,(R u91 Z1264 91),(R (R Z2297 u47 47) u61 61),Z3761⟩,⟨Z668,Z1535,(R u34 (R u18 Z2551 18) 34),(R Z3934 u115 115)⟩,⟨Z816,Z1860,(R u122 Z2944 122),Z4021⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4136,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,Z2077,Z3560⟩,⟨(R u91 Z555 91),(R u122 (R u82 Z1323 82) 122),Z2331,Z3829⟩,⟨Z716,(R (R Z1629 u31 31) u64 64),Z2735,(R Z3955 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1900,(R u63 (R u59 Z3035 59) 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z951 91),(R u98 Z1950 98),(R Z3227 u128 128)⟩,⟨(R u1 Z421 1),Z1199,(R u34 Z2135 34),Z3639⟩,⟨Z621,Z1478,Z2369,Z3900⟩,⟨Z782,(R u98 Z1732 98),Z2789,Z3978⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,Z1052,Z2016,Z3417⟩,⟨Z462,Z1225,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3719⟩,⟨Z653,Z1510,(R (R Z2460 u47 47) u64 64),Z3919⟩,⟨Z804,Z1799,(R (R (R Z2880 u52 52) u55 55) u64 64),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z275,Z4120,Z275,Z275⟩,(R u18 Z1083 18),Z2051,Z3496⟩,⟨Z539,(R u91 Z1273 91),Z2307,Z3767⟩,⟨Z681,Z1540,(R (R Z2617 u52 52) u55 55),Z3939⟩,⟨Z820,Z1875,(R u122 Z2948 122),Z4025⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4141 u115 115),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1162,Z2093,Z3594⟩,⟨Z560,(R u91 Z1381 91),Z2337,Z3854⟩,⟨Z722,(R (R Z1653 u92 92) u95 95),Z2749,Z3960⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R u127 Z3153 127),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z972 18),(R (R Z1979 u47 47) u55 55),Z3318⟩,⟨(R u65 Z434 65),Z1210,(R u122 (R u98 Z2160 98) 122),Z3653⟩,⟨Z630,(R Z1494 u95 95),Z2375,Z3905⟩,⟨Z786,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2801 u114 114),Z3987⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4105,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1059,Z2025,Z3456⟩,⟨Z486,Z1231,Z2228,Z3733⟩,⟨Z658,Z1525,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3925⟩,⟨Z808,(R u116 (R u98 Z1828 98) 116),(R u116 Z2892 116),Z4010⟩⟩,⟨⟨⟨Z287,Z4125,Z287,Z287⟩,(R u82 Z1107 82),Z2055,Z3538⟩,⟨(R u91 Z544 91),Z1286,Z2311,Z3803⟩,⟨Z698,Z1546,(R u116 (R (R Z2696 u114 114) u115 115) 116),Z3945⟩,⟨Z824,Z1882,(R u124 (R u122 Z2994 122) 124),Z4031⟩⟩,⟨⟨⟨Z395,Z4151,Z395,Z395⟩,(R (R Z1179 u71 71) u95 95),Z2103,Z3613⟩,⟨Z581,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2345,Z3868⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2753,Z3965⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),(R u127 Z3163 127),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4091 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u116 (R u82 Z1000 82) 116),Z1996,Z3328⟩,⟨(R u65 Z443 65),Z1214,(R u59 Z2173 59),Z3682⟩,⟨Z634,(R Z1499 u95 95),Z2379,Z3909⟩,⟨Z790,Z1764,(R u127 Z2834 127),Z3994⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4110,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z2040,Z3463⟩,⟨(R Z509 u66 66),Z1235,Z2241,Z3741⟩,⟨Z664,Z1530,Z2488,Z3929⟩,⟨Z812,(R u116 (R u98 Z1841 98) 116),(R u59 Z2926 59),Z4016⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4130,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1114 82),Z2063,Z3546⟩,⟨(R u91 Z548 91),(R u18 Z1299 18),(R Z2326 u111 111),Z3813⟩,⟨Z710,Z1551,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z829,Z1892,(R u124 (R u122 Z3007 122) 124),Z4052⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4157 u115 115),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1184,Z2112,Z3617⟩,⟨(R Z613 u108 108),Z1411,Z2359,Z3877⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2767,Z3969⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z3175,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u27 27),(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,(R u34 Z2119 34),Z3633⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2365,Z3896⟩,⟨Z779,(R u98 (R u65 Z1695 65) 98),Z2783,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4096,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1032,(R (R Z2010 u71 71) u111 111),Z3357⟩,⟨(R u65 Z452 65),Z1222,(R Z2192 u47 47),Z3704⟩,⟨Z650,Z1504,(R (R Z2456 u47 47) u64 64),Z3915⟩,⟨Z795,Z1790,(R u127 Z2852 127),Z3999⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4116,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1075,Z2045,Z3489⟩,⟨Z519,(R u91 Z1265 91),(R (R Z2299 u47 47) u61 61),Z3762⟩,⟨Z669,Z1536,(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z817,Z1866,(R u122 Z2945 122),Z4022⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4137,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1132 7),Z2083,Z3582⟩,⟨Z556,(R u82 Z1331 82),Z2332,Z3830⟩,⟨Z718,(R (R Z1630 u31 31) u64 64),Z2739,Z3956⟩,⟨(R u82 (R u65 Z859 65) 82),Z1901,(R (R u59 (R Z3042 u27 27) 59) u60 60),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z960 91),Z1955,(R u127 Z3254 127)⟩,⟨(R u1 Z423 1),Z1200,(R u98 Z2148 98),Z3641⟩,⟨Z622,Z1479,Z2370,Z3902⟩,⟨Z783,(R u98 Z1735 98),Z2794,Z3980⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1053,Z2019,Z3434⟩,⟨Z463,Z1226,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3724⟩,⟨Z654,Z1513,(R Z2461 u64 64),Z3921⟩,⟨Z805,(R u34 Z1810 34),(R (R (R Z2881 u52 52) u55 55) u64 64),(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z276,Z4121,Z276,Z276⟩,(R u18 Z1088 18),Z2052,Z3498⟩,⟨(R u91 Z541 91),(R u91 Z1274 91),Z2308,Z3774⟩,⟨Z692,Z1541,(R u124 (R u116 Z2690 116) 124),Z3940⟩,⟨Z821,Z1877,Z2957,(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z353,Z4143,Z353,Z353⟩,Z1168,Z2094,Z3595⟩,⟨Z565,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2339,Z3857⟩,⟨Z723,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2750,Z3961⟩,⟨(R u18 Z886 18),(R u34 Z1906 34),(R u127 Z3154 127),Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4085,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),Z1985,Z3323⟩,⟨(R u65 Z437 65),Z1211,(R u98 Z2161 98),Z3661⟩,⟨Z631,(R Z1495 u95 95),Z2376,Z3906⟩,⟨Z787,Z1746,(R Z2802 u114 114),Z3988⟩⟩,⟨⟨⟨Z194,Z4106,Z194,Z194⟩,Z1063,Z2028,Z3458⟩,⟨Z489,Z1232,Z2230,Z3735⟩,⟨Z659,Z1527,(R (R Z2485 u111 111) u128 128),Z3926⟩,⟨Z809,(R u98 Z1829 98),(R u116 Z2904 116),Z4011⟩⟩,⟨⟨⟨Z288,(R Z4127 u115 115),Z288,Z288⟩,(R u82 Z1108 82),Z2056,Z3540⟩,⟨Z545,Z1288,(R Z2323 u111 111),Z3806⟩,⟨Z700,Z1548,Z2700,Z3946⟩,⟨Z825,Z1886,(R u124 (R u122 Z2995 122) 124),Z4033⟩⟩,⟨⟨⟨Z398,(R Z4153 u115 115),Z398,Z398⟩,(R (R Z1180 u71 71) u95 95),Z2106,Z3614⟩,⟨Z587,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2356,Z3873⟩,⟨Z751,Z1659,Z2755,Z3966⟩,⟨(R u82 Z903 82),(R u34 Z1918 34),(R u127 Z3164 127),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z4092 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),(R Z2005 u111 111),Z3335⟩,⟨(R u65 Z446 65),Z1215,(R u59 Z2178 59),Z3684⟩,⟨Z645,Z1500,Z2380,Z3910⟩,⟨Z791,Z1769,(R u127 Z2840 127),Z3995⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4111,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,Z2041,Z3464⟩,⟨(R Z510 u66 66),Z1254,(R Z2247 u60 60),Z3756⟩,⟨Z665,Z1532,Z2512,Z3930⟩,⟨Z813,Z1852,(R u59 Z2927 59),Z4018⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4132,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1115 82),Z2064,Z3553⟩,⟨(R u91 Z550 91),(R u18 Z1302 18),(R Z2328 u111 111),Z3823⟩,⟨Z711,Z1552,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,(R u122 (R Z3016 u114 114) 122),Z4053⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4158,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1187,Z2114,Z3618⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1418 u27 27) u60 60),Z2361,Z3878⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2778,Z3970⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),Z3177,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
