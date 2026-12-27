import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2400305 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (lf 352291) (lf 12953518256) (lf 6241787937)) (node (node (lf 25839664226315) (lf 10939924496) (lf 25839664226315) (lf 25839664226315)) (lf 129204361732267) (lf 58829979623499) (lf 59930564976683)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 66528306077753)) (node (node (lf 6107144219) (lf 15705071722) (lf 6107144219) (lf 6107144219)) (lf 1515577) (lf 118761685926086) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (lf 1482925) (lf 1745091) (lf 893029)) (node (node (lf 96216999387275) (lf 86871887822876) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 8634058123378647646346) (lf 7584194637)) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 12470386349580669698066) (lf 1990875)) (node (node (lf 981871590655615122) (lf 119861129461846) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 14564384981) (lf 3244337))) (node (node (node (lf 11342585993) (lf 3285391) (lf 11342585993) (lf 11342585993)) (lf 100617059360903) (lf 98531217785703672605851654) (lf 127008828350631)) (node (node (lf 7600770206283894702214) (lf 136349911810076) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360112928808026126) (lf 14027432077) (lf 1657386792259289136)) (node (node (lf 14429708439) (lf 117659958689846) (lf 14429708439) (lf 14429708439)) (lf 7852204085) (lf 6241820755) (lf 3260675)) (node (node (lf 990895282651873428) (lf 15436914790) (lf 990895282651873428) (lf 990895282651873428)) (lf 172627352502298) (lf 14698569931) (lf 3350935))) (node (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 7047028807) (lf 108807751488355205353373736)) (node (node (lf 792713258540826760) (lf 16241639454) (lf 792713258540826760) (lf 792713258540826760)) (lf 62125695688745) (lf 936862535504150670) (lf 16309182643)) (node (node (lf 14563860617) (lf 126456722931776) (lf 14563860617) (lf 14563860617)) (lf 31339772796951) (lf 14832803989) (lf 3162395)) (node (node (lf 10671571094) (lf 16242311280) (lf 10671571094) (lf 10671571094)) (lf 105565801316524) (lf 121510666338508) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 680003) (lf 1585318752055590944)) (node (node (lf 43432789811215) (lf 9664225296) (lf 43432789811215) (lf 43432789811215)) (lf 1053937981793255562) (lf 58829979607051) (lf 1630361895557480490)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 114912858284177) (lf 1693419988130267192)) (node (node (lf 50029859659787) (lf 1982659) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023607) (lf 118761685827734) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 1745101) (lf 1941733)) (node (node (lf 113809185431687) (lf 100066027552796) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 6241755211) (lf 132507057873069)) (node (node (lf 30238650327047) (lf 119858445107246) (lf 30238650327047) (lf 30238650327047)) (lf 133602945179827) (lf 118211795902611) (lf 7852630077)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (lf 12953526453) (lf 16711885013) (lf 3326259))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (lf 6715398561535624495238) (lf 127008023060679) (lf 127558852591782)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 1695823) (lf 132506990739664)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 12685058227) (lf 7852466261) (lf 3416479)) (node (node (lf 1302559) (lf 16108003440) (lf 1302559) (lf 1302559)) (lf 4362575925) (lf 1810525) (lf 3506497))) (node (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 14027399367) (lf 136904835915977)) (node (node (lf 936845489248256136) (lf 12214255651) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737416605713) (lf 1712209) (lf 8121131093)) (node (node (lf 14564139157) (lf 136352327729216) (lf 14564139157) (lf 14564139157)) (lf 1396146674501730326) (lf 48934106587207) (lf 3490077)) (node (lf 18144022470673) (lf 35738222010401) (lf 778331) (lf 3440975)))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (lf 434221) (lf 1728707) (lf 13060772240729089523746)) (node (node (lf 43433863536651) (lf 119856431841296) (lf 43433863536651) (lf 43433863536651)) (lf 7315234859) (lf 120410416455883) (lf 15772246187)) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 1080978823360118984) (lf 136904835801273)) (node (node (lf 85232590831888008332066826) (lf 119860592590926) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 11511056563710617616424) (lf 66526426882133) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 1630279) (lf 56631493189671)) (node (node (lf 96217938911371) (lf 117658213859356) (lf 96217938911371) (lf 96217938911371)) (lf 1433647) (lf 5436448781) (lf 1067481769849749676)) (node (node (lf 10256632915856606773254) (lf 128654538260526) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1089970077883973778) (lf 120410953375891) (lf 208914994790460)) (node (node (lf 86322065875085) (lf 14630559834) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184553) (lf 51133398212635) (lf 3211577))) (node (node (node (lf 5033287691) (lf 3309941) (lf 5033287691) (lf 5033287691)) (lf 3288670247) (lf 127007486173319) (lf 62129454243913)) (node (node (lf 44533509529617) (lf 113260301500446) (lf 44533509529617) (lf 44533509529617)) (lf 96768768655502) (lf 43435743043599) (lf 132506722107568)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 12416622741) (lf 14564368595) (lf 3547567)) (node (node (lf 17044242358287) (lf 16644874360) (lf 17044242358287) (lf 17044242358287)) (lf 499765) (lf 6241869853) (lf 3195205))) (node (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 14564335817) (lf 136905372803241)) (node (node (lf 3422724115) (lf 1597475) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 7583965263) (lf 136905641320629)) (node (node (lf 118759605059732) (lf 14630469699) (lf 118759605059732) (lf 118759605059732)) (lf 101717107859607) (lf 12617996333166656897094) (lf 3490079)) (node (lf 4362346527) (lf 1441187618913452064) (lf 6376087639) (lf 3178833)))) (node (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (lf 1482915) (lf 696397) (lf 8929278099347788546210)) (node (node (lf 43433863667727) (lf 128652524994576) (lf 43433863667727) (lf 43433863667727)) (lf 7315365933) (lf 129206375243915) (lf 62129722712141)) (node (node (lf 12147990677) (lf 16643981347) (lf 12147990677) (lf 12147990677)) (lf 7084346957107568115856) (lf 1080978823225868432) (lf 1121530463204868280)) (node (node (lf 120407060603027) (lf 128656685744206) (lf 120407060603027) (lf 120407060603027)) (lf 12416639157) (lf 8120901717) (lf 3506479))) (node (node (node (lf 7305658333200028598407) (lf 3457387) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059377319) (lf 56630687948871) (lf 1612345298024710182)) (node (node (lf 113810124955783) (lf 126454307012636) (lf 113810124955783) (lf 113810124955783)) (lf 25841409253391) (lf 15906480331) (lf 62129454063665)) (node (node (lf 12282159251) (lf 105565330604086) (lf 12282159251) (lf 12282159251)) (lf 4094074931) (lf 8929188018558074372242) (lf 3162371)) (node (node (lf 103914386137229) (lf 131956025983066) (lf 103914386137229) (lf 103914386137229)) (lf 4094058523) (lf 12765570287955624935450) (lf 3391803))) (node (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (lf 7046832169) (lf 8486466154191170060422) (lf 66528037642313)) (node (node (lf 114910844559503) (lf 15369224222) (lf 114910844559503) (lf 114910844559503)) (lf 26941189365777) (lf 12322848423038629232654) (lf 134706483716307)) (node (node (lf 10134659209) (lf 117660629778496) (lf 10134659209) (lf 10134659209)) (lf 16443154581) (lf 14832836821) (lf 3244303)) (node (node (lf 10551960965571011592206) (lf 136354877866086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4362575917) (lf 761933) (lf 3162439))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (lf 7181033515) (lf 15638012041) (lf 9150666052578913616040)) (node (node (lf 3422773267) (lf 13825761358) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 5436448785) (lf 1103514964915290292)) (node (node (lf 1269787) (lf 1876163) (lf 1269787) (lf 1269787)) (lf 101167352135830) (lf 119311441748167) (lf 3244321)) (node (lf 4362346513) (lf 106115490054320) (lf 6376054815) (lf 3342675))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539287) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 1597507) (lf 5973352481)) (node (node (lf 17043571204103) (lf 95667175669776) (lf 17043571204103) (lf 17043571204103)) (lf 129204361715851) (lf 58829979639883) (lf 1630362445917470794)) (node (node (lf 12013707411) (lf 1876003) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 132505178595533) (lf 66528305946681)) (node (node (lf 2080595987) (lf 16107044931) (lf 2080595987) (lf 2080595987)) (lf 35737953558581) (lf 972895731106496662) (lf 3260709))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (lf 1876141) (lf 1679561) (lf 958565)) (node (node (lf 113809185431691) (lf 10469269532) (lf 113809185431691) (lf 113809185431691)) (lf 12685025453) (lf 8634058124478159274122) (lf 7584194605)) (node (node (lf 30238650327059) (lf 13087653934) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 12470404363979179180050) (lf 1925339)) (node (node (lf 981871590655615114) (lf 14362124374) (lf 981871590655615114) (lf 981871590655615114)) (lf 12416639145) (lf 136903762043081) (lf 3309873))) (node (node (node (lf 13490069641) (lf 3375473) (lf 13490069641) (lf 13490069641)) (lf 127005875364007) (lf 118211393167559) (lf 127558852821190)) (node (node (lf 7600842263877932630150) (lf 10603487262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524510375) (lf 15906611405) (lf 132507057856689)) (node (node (lf 12282159239) (lf 119858981978166) (lf 12282159239) (lf 12282159239)) (lf 7852236853) (lf 7852433491) (lf 3293443)) (node (node (lf 990895282651873420) (lf 15704342629) (lf 990895282651873420) (lf 990895282651873420)) (lf 172627352436762) (lf 120410684874907) (lf 3375425))) (node (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 5973352521) (lf 136905372803303)) (node (node (lf 936828446616682632) (lf 136350046027806) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416622097) (lf 114363102478478) (lf 133605898215603)) (node (node (lf 14564139159) (lf 128655746220096) (lf 14564139159) (lf 14564139159)) (lf 30239992635415) (lf 16443416725) (lf 3277083)) (node (node (lf 10671571086) (lf 136355548954736) (lf 10671571086) (lf 10671571086)) (lf 103915929829532) (lf 995415378645057692) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 811075) (lf 1585318751787155488)) (node (node (lf 43433863553039) (lf 13087408144) (lf 43433863553039) (lf 43433863553039)) (lf 1417261) (lf 99739700883462732043010058) (lf 15906726059)) (node (node (lf 12013756563) (lf 15436374118) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 132505178595473) (lf 1693419988130136120)) (node (node (lf 6107160603) (lf 16643981379) (lf 6107160603) (lf 6107160603)) (lf 66524279136297) (lf 118211594469526) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 1876173) (lf 2007269)) (node (node (lf 96217938927759) (lf 105563585773596) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 7315497035) (lf 132507057627309)) (node (node (lf 47830836371463) (lf 11677769774) (lf 47830836371463) (lf 47830836371463)) (lf 133602810945683) (lf 133605361361107) (lf 7852499005)) (node (node (lf 33537319477275) (lf 131955757547606) (lf 33537319477275) (lf 33537319477275)) (lf 136902151184565) (lf 16711885001) (lf 3424565))) (node (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (lf 8486285992611741450374) (lf 118210990497927) (lf 127008761233574)) (node (node (lf 26940249612303) (lf 105563719991326) (lf 26940249612303) (lf 26940249612303)) (lf 96768768688294) (lf 44535523139655) (lf 132506990739632)) (node (node (lf 118208171532435) (lf 128655075131446) (lf 118208171532435) (lf 118208171532435)) (lf 12148170901) (lf 5973385237) (lf 3449251)) (node (node (lf 18144022454295) (lf 1982565) (lf 18144022454295) (lf 18144022454295)) (lf 4362575917) (lf 6241869909) (lf 3522881))) (node (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637881001) (lf 14564270279) (lf 136904835915945)) (node (node (lf 936845489248239752) (lf 12215148598) (lf 936845489248239752) (lf 936845489248239752)) (lf 62126769446957) (lf 5436465229) (lf 8121131061)) (node (node (lf 14564139145) (lf 13826023502) (lf 14564139145) (lf 14564139145)) (lf 1396146124410372118) (lf 48934106587159) (lf 3359007)) (node (lf 2214846493) (lf 35738221944865) (lf 778327) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (lf 10773348927599370633250) (lf 1859779) (lf 133606435250403)) (node (node (lf 25840603750407) (lf 9664503824) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 129206509478091) (lf 1062978719843958954)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 941365585509941392) (lf 136905574121688)) (node (node (lf 87421711769747) (lf 13825253454) (lf 87421711769747) (lf 87421711769747)) (lf 11511308765289750364200) (lf 5973401673) (lf 3408175))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (lf 56628003266567) (lf 47834058006599) (lf 1612345848116297798)) (node (node (lf 113810124955787) (lf 119857237147676) (lf 113810124955787) (lf 113810124955787)) (lf 26941189349415) (lf 7315628109) (lf 1974385)) (node (node (lf 10256777031044682629126) (lf 131953073193006) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1089971177395601554) (lf 133605092909203) (lf 208914994659388)) (node (node (lf 103914386186389) (lf 15369715802) (lf 103914386186389) (lf 103914386186389)) (lf 16711688377) (lf 50033349713947) (lf 3277113))) (node (node (node (lf 2885902347) (lf 3342709) (lf 2885902347) (lf 2885902347)) (lf 3825541159) (lf 127008023044231) (lf 62129454243881)) (node (node (lf 79724190736521) (lf 117658348077086) (lf 79724190736521) (lf 79724190736521)) (lf 96218677297294) (lf 12322848423588720623686) (lf 1085497268139327664)) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (lf 16443187381) (lf 14832804051) (lf 3383707)) (node (node (lf 10551960966121102983190) (lf 128658296356966) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 499757) (lf 6241869909) (lf 3260741))) (node (node (node (lf 112710479093899) (lf 3441023) (lf 112710479093899) (lf 112710479093899)) (lf 3154485291) (lf 15638077641) (lf 132506789159081)) (node (node (lf 1812127763) (lf 1335363) (lf 1812127763) (lf 1812127763)) (lf 91880723694654925561987088) (lf 5436465169) (lf 134706483601589)) (node (node (lf 972878684649324680) (lf 14631329882) (lf 972878684649324680) (lf 972878684649324680)) (lf 100617327796375) (lf 12617996333166656897046) (lf 3522847)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 6376087631) (lf 3162451)))) (node (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (lf 1417385) (lf 11953940565911115726914) (lf 1876069)) (node (node (lf 81605370651179753903570950) (lf 131951059927056) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11879686315) (lf 129207314800843) (lf 62129722712109)) (node (node (lf 14295474325) (lf 16644333688) (lf 14295474325) (lf 14295474325)) (lf 8855234388183685070992) (lf 1728595) (lf 136904768684216)) (node (node (lf 120407060603019) (lf 131955220676686) (lf 120407060603019) (lf 120407060603019)) (lf 136901614297269) (lf 8120901705) (lf 3522863))) (node (node (node (lf 9731907719) (lf 3506539) (lf 9731907719) (lf 9731907719)) (lf 127005338443943) (lf 47834057990151) (lf 128108608643271)) (node (node (lf 113811198697607) (lf 128653330300956) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899417126) (lf 13758980237) (lf 1657386792527921232)) (node (node (lf 14429642899) (lf 12214362166) (lf 14429642899) (lf 14429642899)) (lf 7852171315) (lf 8929206032956583854226) (lf 3187075)) (node (node (lf 121508719730837) (lf 16242131034) (lf 121508719730837) (lf 121508719730837)) (lf 4093992987) (lf 12765570287405265141786) (lf 3473723))) (node (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (lf 7046897705) (lf 1646665) (lf 66528037642281)) (node (node (lf 97316510998665) (lf 126454441230366) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688749) (lf 114912858267791) (lf 134706483585203)) (node (node (lf 12416376981) (lf 119859653066816) (lf 12416376981) (lf 12416376981)) (lf 9002857885867424759956) (lf 16443449557) (lf 3162391)) (node (node (lf 87421577519247) (lf 131957099724906) (lf 87421577519247) (lf 87421577519247)) (lf 4362575901) (lf 761885) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 85771570872336) (lf 112711552966797) (lf 112711552966797)) (lf 7181000715) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 7583965257) (lf 1117027413064843444)) (node (node (lf 2080612379) (lf 15435874371) (lf 2080612379) (lf 2080612379)) (lf 828762948696850582) (lf 119311441748119) (lf 3293473)) (node (lf 10625612834976808796176) (lf 106115490054320) (lf 6375989279) (lf 3359063))))) (node (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (lf 811043) (lf 581699) (lf 1585318752055656528)) (node (node (lf 25839664226311) (lf 100065222246416) (lf 25839664226311) (lf 25839664226311)) (lf 1053937981860438178) (lf 50033081278475) (lf 1630362445917470762)) (node (node (lf 10403111059) (lf 1335397) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 50029859659795) (lf 16107724912) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136309) (lf 118761685926038) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (lf 1876149) (lf 1745097) (lf 1876195)) (node (node (lf 87420906365063) (lf 10940022812) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 47830836371475) (lf 113261375242286) (lf 47830836371475) (lf 47830836371475)) (lf 11289650596080848748562) (lf 120410953392339) (lf 16242262234)) (node (node (lf 981870491076804746) (lf 15369683030) (lf 981870491076804746) (lf 981870491076804746)) (lf 136901614297257) (lf 14564384969) (lf 3162419))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (lf 127005338427527) (lf 127007486189767) (lf 127558852821158)) (node (node (lf 7600842271574581174410) (lf 10940039198) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524477583) (lf 14832738445) (lf 132507057660081)) (node (node (lf 14429642887) (lf 12214640694) (lf 14429642887) (lf 14429642887)) (lf 93091568025198314593337364) (lf 5704933397) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 15705350250) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 172626681348122) (lf 14698569883) (lf 3408193))) (node (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 7047094345) (lf 132506789404873)) (node (node (lf 7674638247921714299016) (lf 11677319203) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 114363102445710) (lf 1099011914909499570)) (node (node (lf 12416360585) (lf 131954281152576) (lf 12416360585) (lf 12416360585)) (lf 1396146674501828646) (lf 9003002018649834406036) (lf 3375389)) (node (node (lf 10671538318) (lf 16644980856) (lf 10671538318) (lf 10671538318)) (lf 1581121) (lf 121510666338460) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (lf 1859747) (lf 1630403) (lf 1859683)) (node (node (lf 25840603750411) (lf 113259361976336) (lf 25840603750411) (lf 25840603750411)) (lf 3288703019) (lf 99740291179273090748661770) (lf 130307900137643)) (node (node (lf 14161240211) (lf 15704342563) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 132505178579089) (lf 1693419987324829752)) (node (node (lf 6107127827) (lf 16644595832) (lf 6107127827) (lf 6107127827)) (lf 66524816023605) (lf 1777753) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (lf 56628003282983) (lf 1876181) (lf 1892455)) (node (node (lf 113810124972175) (lf 13087506460) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 6241787981) (lf 1080994218402152652)) (node (node (lf 47832447049751) (lf 15369355310) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 133604958691475) (lf 7315628093)) (node (node (lf 85837127663781805736280084) (lf 16242098262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622837) (lf 1117012018962530504) (lf 3424567))) (node (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (lf 8486322021408760414342) (lf 127008023109831) (lf 1908841)) (node (node (lf 44532435656719) (lf 10603749406) (lf 44532435656719) (lf 44532435656719)) (lf 792729753094504590) (lf 44535523139599) (lf 1085497268139327664)) (node (node (lf 118209782145171) (lf 131953610063926) (lf 118209782145171) (lf 118209782145171)) (lf 16443154611) (lf 7852499029) (lf 3482023)) (node (node (lf 18144022454287) (lf 1982693) (lf 18144022454287) (lf 18144022454287)) (lf 4362575901) (lf 6241869901) (lf 3547567))) (node (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 15638012103) (lf 128108608430249)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 5436465225) (lf 13724918087123332661300)) (node (node (lf 101165137297544) (lf 14362001475) (lf 101165137297544) (lf 101165137297544)) (lf 101717107957927) (lf 48934106488855) (lf 3408159)) (node (lf 35736342749201) (lf 35737953509409) (lf 778319) (lf 3490127)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 1384611) (lf 630857) (lf 8634112179769926238370)) (node (node (lf 43432789794823) (lf 15369109520) (lf 43432789794823) (lf 43432789794823)) (lf 3288702989) (lf 113813212455051) (lf 1941613)) (node (node (lf 10537312403) (lf 1982499) (lf 10537312403) (lf 10537312403)) (lf 132503030800529) (lf 1080978823360118928) (lf 136905574121656)) (node (node (lf 87421711769739) (lf 15369617486) (lf 87421711769739) (lf 87421711769739)) (lf 11511308769138242388008) (lf 8120901719) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 56630687899719) (lf 1612345848116297766)) (node (node (lf 113811198697611) (lf 10469810204) (lf 113811198697611) (lf 113811198697611)) (lf 26941189349391) (lf 14027432139) (lf 62129722695729)) (node (node (lf 10256777044238822162438) (lf 16241770542) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1482805) (lf 133605361344659) (lf 208914457788476)) (node (node (lf 103914386186381) (lf 126458467762266) (lf 103914386186381) (lf 103914386186381)) (lf 16711622825) (lf 12765570287955625001034) (lf 3309881))) (node (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (lf 7046766631) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 97316511015053) (lf 119857371365406) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 12322848423588720623630) (lf 16443662563)) (node (node (lf 118209782145159) (lf 13087801408) (lf 118209782145159) (lf 118209782145159)) (lf 12685058197) (lf 16443416787) (lf 3162383)) (node (node (lf 10551960966121102983182) (lf 131956831289446) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 499741) (lf 6241869853) (lf 3293509))) (node (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (lf 7181017131) (lf 15638143177) (lf 8855486620552901755048)) (node (node (lf 3422740499) (lf 1597603) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 62127843434513) (lf 136905641074869)) (node (node (lf 118759605059720) (lf 1876035) (lf 118759605059720) (lf 118759605059720)) (lf 828762948696850582) (lf 12617996333166656798742) (lf 3178785)) (node (lf 2214830097) (lf 1441187618644951072) (lf 6376087583) (lf 3277139)))) (node (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (lf 1482921) (lf 1646787) (lf 827491)) (node (node (lf 81605370723237347941498886) (lf 16241524752) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12684992683) (lf 120410416439435) (lf 7315742797)) (node (node (lf 14295670933) (lf 100067235512366) (lf 14295670933) (lf 14295670933)) (lf 8855301943827363070096) (lf 50033618231379) (lf 1121530463204868280)) (node (node (lf 120407194820755) (lf 16242032718) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 12691900403601495457864) (lf 3178801))) (node (node (node (lf 11342520455) (lf 3244397) (lf 11342520455) (lf 11342520455)) (lf 100616656707719) (lf 56630687883271) (lf 128108608643239)) (node (node (lf 113811198828687) (lf 131951865233436) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417102) (lf 14832771277) (lf 1657386792527921200)) (node (node (lf 10671546503) (lf 13087719478) (lf 10671546503) (lf 10671546503)) (lf 4094107701) (lf 1744981) (lf 3195139)) (node (node (lf 846763051944411276) (lf 136354072559706) (lf 846763051944411276) (lf 846763051944411276)) (lf 3422904347) (lf 14832853195) (lf 3506491))) (node (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 5436416071) (lf 108807456308923179341512744)) (node (node (lf 114910844559501) (lf 128653464518686) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 113813078204559) (lf 16309313747)) (node (node (lf 14563860629) (lf 12885729344) (lf 14563860629) (lf 14563860629)) (lf 1499191) (lf 14564368533) (lf 3211543)) (node (node (lf 87421510402190) (lf 16242262122) (lf 87421510402190) (lf 87421510402190)) (lf 106115557138589) (lf 121510733455517) (lf 3162443))) (node (node (node (lf 918828891648401546) (lf 86871082516496) (lf 918828891648401546) (lf 918828891648401546)) (lf 90068884478223274941366282) (lf 1663051) (lf 59930565173323)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 5436416017) (lf 2039929)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 101167352037526) (lf 119311441649815) (lf 3178789)) (node (lf 1335331) (lf 12953551032) (lf 6241853521) (lf 3408215))))) (node (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 614467) (lf 1585318752055656480)) (node (node (lf 25840603766799) (lf 105562780467216) (lf 25840603766799) (lf 25840603766799)) (lf 1053936882281627786) (lf 58829174300683) (lf 1630362445917274154)) (node (node (lf 12013723795) (lf 1876131) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 132505178595529) (lf 1693419988130267224)) (node (node (lf 2080595979) (lf 1982531) (lf 2080595979) (lf 2080595979)) (lf 35737953558569) (lf 972895731106496662) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (lf 1026919682631073954) (lf 1876169) (lf 1908965)) (node (node (lf 96216999387271) (lf 95667980976156) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 5436448843) (lf 132507057873101)) (node (node (lf 47832446984211) (lf 117659421818926) (lf 47832446984211) (lf 47832446984211)) (lf 100617462112403) (lf 133605092925651) (lf 7852630109)) (node (node (lf 981871590588432522) (lf 126458199326806) (lf 981871590588432522) (lf 981871590588432522)) (lf 16711622839) (lf 16711885015) (lf 3309875))) (node (node (node (lf 900812294115631238) (lf 3457393) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875298439) (lf 113812943986823) (lf 1044962122311188646)) (node (node (lf 7600842271574581174406) (lf 95668115193886) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 96218744414351) (lf 8707854109071898132620) (lf 132506789224625)) (node (node (lf 14429905047) (lf 15369420854) (lf 14429905047) (lf 14429905047)) (lf 12416622771) (lf 6241853525) (lf 3350935)) (node (node (lf 990895282651824268) (lf 16107044965) (lf 990895282651824268) (lf 990895282651824268)) (lf 1548349) (lf 990912328639266970) (lf 3473729))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 7047159881) (lf 132506789404841)) (node (node (lf 936845489248256140) (lf 11678277678) (lf 936845489248256140) (lf 936845489248256140)) (lf 62125695688721) (lf 113813011087502) (lf 2007157)) (node (node (lf 14563844233) (lf 16241918016) (lf 14563844233) (lf 14563844233)) (lf 1396146674501828630) (lf 1761367) (lf 3391773)) (node (lf 87421510402190) (lf 35738222010417) (lf 121510666272924) (lf 3408207)))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (lf 434217) (lf 1663171) (lf 13060754226330580041762)) (node (node (lf 43432789794827) (lf 117657408552976) (lf 43432789794827) (lf 43432789794827)) (lf 4094009387) (lf 99740291233316286277107722) (lf 15772442795)) (node (node (lf 14161436819) (lf 15704809578) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 132505178546321) (lf 136905641107641)) (node (node (lf 6107127819) (lf 117661569302606) (lf 6107127819) (lf 6107127819)) (lf 66524816023593) (lf 5973401685) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (lf 30239724199943) (lf 1026937276964864194) (lf 57731273482279)) (node (node (lf 113811198713999) (lf 113260167282716) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 7315529805) (lf 1080994218402152620)) (node (node (lf 47832446984199) (lf 126455514972206) (lf 47832446984199) (lf 47832446984199)) (lf 819754100241744018) (lf 133605361377491) (lf 208914994790492)) (node (node (lf 85837127663781805736280076) (lf 136353804124246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12953526441) (lf 51133398278219) (lf 3522871))) (node (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (lf 8486322024707295297670) (lf 118211393151111) (lf 66528037642343)) (node (node (lf 44533509398543) (lf 13087522846) (lf 44533509398543) (lf 44533509398543)) (lf 96768768688270) (lf 44535523106831) (lf 132506990543024)) (node (node (lf 100615985488007) (lf 16241836086) (lf 100615985488007) (lf 100615985488007)) (lf 12685090997) (lf 7852433429) (lf 3514795)) (node (node (lf 18144022421519) (lf 16643981413) (lf 18144022421519) (lf 18144022421519)) (lf 532541) (lf 761947) (lf 3178821))) (node (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (lf 8560118009301034123400) (lf 13490512009) (lf 136905372803273)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 62127843434569) (lf 136905641320661)) (node (node (lf 118757323341960) (lf 14362894422) (lf 118757323341960) (lf 118757323341960)) (lf 101717107957911) (lf 47834326425623) (lf 3473695)) (node (lf 2214846481) (lf 1441187618913452080) (lf 778271) (lf 3539279)))) (node (node (node (node (lf 873787397950750854) (lf 3375457) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417379) (lf 696393) (lf 8929260084949279064226)) (node (node (lf 43433863536647) (lf 126453501706256) (lf 43433863536647) (lf 43433863536647)) (lf 7315267629) (lf 120410282221707) (lf 7584194667)) (node (node (lf 99516339626131) (lf 1982627) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 1080978823360086160) (lf 136905573990584)) (node (node (lf 120407194837147) (lf 126457662455886) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 66526426882121) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3391851) (lf 13356032135) (lf 13356032135)) (lf 88859811120682653817520134) (lf 56629748359175) (lf 1612345848116068390)) (node (node (lf 96217938911367) (lf 15369207836) (lf 96217938911367) (lf 96217938911367)) (lf 26941189316623) (lf 14832738507) (lf 62129722499121)) (node (node (lf 10671546515) (lf 136351119769646) (lf 10671546515) (lf 10671546515)) (lf 3825639475) (lf 8043744303020015894674) (lf 3129438)) (node (node (lf 121508719730843) (lf 128657491050586) (lf 121508719730843) (lf 121508719730843)) (lf 9150449853405433594024) (lf 12765570287955625000986) (lf 3359035))) (node (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (lf 3825606697) (lf 8486430125394151096454) (lf 66527500754985)) (node (node (lf 97316511015049) (lf 10604027934) (lf 97316511015049) (lf 97316511015049)) (lf 35737416622125) (lf 12322848423588720590862) (lf 16443662547)) (node (node (lf 7896026205551422750854) (lf 113262583201856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443220149) (lf 14295916693) (lf 3211535)) (node (node (lf 10551960966121102950414) (lf 16242229350) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 4362575925) (lf 761941) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (lf 3154468875) (lf 14564270217) (lf 9150634525732254580904)) (node (node (lf 5570224147) (lf 13825064995) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645356941328) (lf 7583965261) (lf 1117027414004498644)) (node (node (lf 118759605043336) (lf 1597541) (lf 118759605043336) (lf 118759605043336)) (lf 101167352135846) (lf 12617996332616565440534) (lf 3211553)) (node (lf 4362346525) (lf 106115557171377) (lf 6376054863) (lf 3293523)))) (node (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (lf 1876137) (lf 1679555) (lf 860261)) (node (node (lf 87420906365067) (lf 136349106503696) (lf 87420906365067) (lf 87420906365067)) (lf 11611234445) (lf 129206509461643) (lf 7315742765)) (node (node (lf 954862087519248530) (lf 105564793733166) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 50033618214931) (lf 1990891)) (node (node (lf 120407194820747) (lf 136353267253326) (lf 120407194820747) (lf 120407194820747)) (lf 12953526455) (lf 136903762043093) (lf 3211569))) (node (node (node (lf 13490004103) (lf 3309933) (lf 13490004103) (lf 13490004103)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 6420178585566483398790) (lf 16241623068) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899384334) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 12282224791) (lf 113261912113206) (lf 12282224791) (lf 12282224791)) (lf 3825639445) (lf 5973385299) (lf 3227907)) (node (node (lf 990878240020267148) (lf 15435874405) (lf 990878240020267148) (lf 990878240020267148)) (lf 172627352502314) (lf 121510733373595) (lf 3522875))) (node (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 5973286983) (lf 108807751456828358694338600)) (node (node (lf 114910844559497) (lf 131951999451166) (lf 114910844559497) (lf 114910844559497)) (lf 26941189333009) (lf 114363102478534) (lf 16309313715)) (node (node (lf 12416376969) (lf 15369502784) (lf 12416376969) (lf 12416376969)) (lf 31339772796967) (lf 16443482325) (lf 3277079)) (node (node (lf 87421510402190) (lf 136355146301546) (lf 87421510402190) (lf 87421510402190)) (lf 106115557073053) (lf 121510733389981) (lf 3244363))) (node (node (node (lf 1171471) (lf 9663963152) (lf 1171471) (lf 1171471)) (lf 96218878664843) (lf 50033081294923) (lf 59930565173291)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 7583965201) (lf 66528306077785)) (node (node (lf 1946378251) (lf 15704342595) (lf 1946378251) (lf 1946378251)) (lf 100617260679318) (lf 118211661586583) (lf 3195173)) (node (lf 319523) (lf 12953551024) (lf 6241853473) (lf 3424599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x247a4f3c52f0b01 0x221a4f4c2e705e2 0x27a64f4888305ca 0x13c44f5c5ed09a5) (w 0x1014205863293db 0x7fc102863493df 0x27ce238842e93e3 0x27d6273846909c5)) (q (w 0x27de31984310b01 0x1daa4fcc0870579 0x27ee3e1876b90de 0x1f0a4fec85b0f29) (w 0x62c0e949ff90de 0x238c2f481f11403 0x18405f4a03937a 0x281e28284e2940b))) (q (q (w 0x1d443e54a09815e 0x216642d88588f97 0x10ba505c6130c85 0x21bc3c84a0d8b4a) (w 0x7c42f7860a8f23 0x28463278706941f 0x205a509c18b1369 0x21b439b4a158ed6)) (q (w 0x21bc40b4a178ea6 0x286e437886c9433 0x287e39b8a1d902e 0x21bc3db4a218c16) (w 0x225a511c8170f6f 0x21f2512c9d509fe 0x20ba513c8df09fe 0x286c42b482f8e9a)))) (q (q (q (w 0x28a61c083789437 0x1392515c2630cf1 0x12d44f94a2d805a 0x210a518c4e5145f) (w 0x28d64368a3390de 0x28de2828509085d 0x28e609c832d06f1 0x1dca51dc495085d)) (q (w 0x8c415d4a3d8ea2 0x29063c88842947f 0x290e4dc85d11179 0x21e2522c8770e6d) (w 0x1dce3b987370ea2 0x291e3cb88490edd 0x1392524c3cd1179 0x4841bc4a4b8862))) (q (q (w 0x293e0a28588949b 0x29462f485eb1341 0x7c4529c18b03a9 0x28c651884e694ab) (w 0x295e2f485ef11a9 0x231c52cc2790579 0x297638286c094b7 0x297e447844d112d)) (q (w 0xc943be885f0f49 0x54c0f347a58426 0x298e1c4836494c3 0x2996236863f0ced) (w 0x140c533c49509bd 0x29ae1e783ee94d3 0x1cc2536c3530df5 0x1b2a537c6eb07a2))))) (q (q (q (q (w 0x1af2538c6d1097e 0x1622539c2e10cb6 0x10ba53ac46908e2 0x29de23484570a06) (w 0x1f0a53cc347065d 0x198c3654a7b8f6e 0x29fe2d3871a94fb 0x2062540c3a9044d)) (q (w 0xfea541c86510ce 0x5040f24a858766 0x2a260a081e0950f 0x2502545c8c7124e) (w 0x2a360f0813f0282 0x5a547c0bd03c5 0x2c4548c96f11fa 0x2a561d1816c9527))) (q (q (w 0x1f2454bc821103d 0x1faa54dc6091533 0x2a7643a87eb9092 0x1fb254fc3130801) (w 0x1e663cc87ed9042 0x18223a5c74b0f59 0x219c3e24aa1942a 0x17c446a4aa390ca)) (q (w 0x2a9e4378808954b 0x1d3c3de4aa9902e 0x2ab643387b89557 0x2aac4084aaf8eda) (w 0x25cc48080169557 0x2ac65448a509203 0x23be4aa88ef002d 0x1004559c2a307c5)))) (q (q (q (w 0x1d1c3eb4ab587fa 0x137a55bc7870836 0x21cc39b4ab9889a 0x2a061d78a8090e7) (w 0x2642506c5a11419 0x268255dc929017a 0x264255ec5f30bee 0x1e5a55fc9010166)) (q (w 0x1f1c15f8ac18e9a 0x68c00681a09587 0x68e48380168343 0x17a44d94907885e) (w 0x1ffe42d87fe958b 0x55a3fdc86f0ff5 0x23ac00b4ac7820a 0x212443a48eb927a))) (q (q (w 0xafc3cbc7370f2e 0xe7c09f816c9593 0x1e6e3a8879a9597 0x9fc1674acd857e) (w 0x2b4617c83fe959f 0x25644a08389135d 0x2b56121837e95a7 0x2b5e4a0859512a1)) (q (w 0x1dc256cc86710c9 0x169c38b47718e9e 0x2b76131822695b7 0x84c3d888610efd) (w 0x1d3c40f86088f63 0x2b7e05981e28e9f 0x89a570c2f9044d 0x106a47ec9a511fa)))))) (q (q (q (q (q (w 0x1d1c3c34ae38f9e 0xcfc3eb87478426 0x2c40f1433f8836 0x2b9609b81e08f0f) (w 0x2b72570c2ff15c1 0x1c5c38d862b0de2 0x2a641f94add840e 0x2ba6298858495cf)) (q (w 0xdfa575c0b311dd 0x79a576c2070416 0x2bac4ab4aef8162 0x1034208858a95d7) (w 0x2bce05e81e695e3 0x78257ac30707f5 0x21bc3f24af7833a 0x202a57cc81710df))) (q (q (w 0x198c4d34afb90ce 0x27f43d64afd9356 0x27f618683fe8f5b 0x2bfe103820b06ed) (w 0xd542b081bb023d 0x137c03180be9603 0x103422c4b0389ca 0x2c1e1a48376960b)) (q (w 0x2b8207fc0ff1601 0x2b8657f8243160e 0x2bfe49285fb118d 0x2682552caa511a5) (w 0x2a9655285f90bea 0xb4a580c2430c91 0x11640348b078486 0x2c2605a84e509c6)))) (q (q (q (w 0x1cdc1f989ff10d9 0x1034209864a9617 0x2c3e38f8966961b 0xe4a588c64f0c6d) (w 0x5a1c9c9cf0f62 0x5a589c8e71246 0x5a576caf115da 0x238247cc96b11f2)) (q (w 0xd2c08f4b158bde 0x2c662ef81be962f 0x2c6e15f8a4703ad 0x161258eca770da1) (w 0x92a58fc5a10a52 0x11cc33b424b840e 0x21da590c6cf0d96 0x1dcc0eb48779042))) (q (q (w 0x189c31587149647 0x11c423a86d0964b 0x11c425a8518964f 0x211a594c4e509ce) (w 0x165449b4b2b8e9a 0x11442724b2d924e 0xf5413c83c2965f 0x2cce17183f49663)) (q (w 0x2b0e1718ac307e9 0x2cd602d806101c1 0x1b4436584bf0d61 0x160a59bc21f04d6) (w 0x113c01c4b398a4a 0x8c456188909677 0x26444ad8abb015a 0x2aee03f85ed0bd2))))) (q (q (q (q (w 0x2b0e4a182311369 0x11ea59ec19303c1 0xd3c1f14b3f84d6 0x2d0e42b870c9683) (w 0x2d160a8814b002d 0x26aa5a3c4e909c9 0x1ac25a4c4e90d9e 0x1f0c1f84b4b8c52)) (q (w 0xfc453d83c0969b 0x1eb63d682c0969f 0x1df45a8c85f0e71 0xb025a9c2130006) (w 0x11dc0234b5584f2 0x1cec39c800296af 0x1cee2348b048e73 0x1392422cad91089))) (q (q (w 0x1cec2714b59806a 0xa6c143473b89ce 0x2d76433879296b7 0x29ec1e14b5f8f72) (w 0x2d861f183fa94f7 0x2d8e10d821d0626 0x247a5b2c279126d 0x26725b3c91d0712)) (q (w 0x17b44c84b698bda 0x141c2174b6b8bd2 0x1d463a887be96db 0x185e10686250c2d) (w 0x7923dfc7b710c5 0x17ac4c74b6f8172 0x2dc62f68a510936 0x2dce27f82e70d81)))) (q (q (q (w 0x1f925bac64f0e19 0x1d343e347e59466 0xe24465474d908e 0x25541c4898c908f) (w 0x2dde08481e09467 0x54506813b0b05 0x20e642488388b07 0xa8c16747bb8f76)) (q (w 0x9741674849853a 0x2dee13c868696f3 0x1eee34387bb0785 0x3825bec867106d) (w 0x141c2724b7f8622 0xf1c3dc83c29703 0x1d441df47498e92 0x290652082bc8f73))) (q (q (w 0x2afa41bcb5d106d 0x2dac26480b90bd2 0x2d7634a86c8957f 0x1fca5c1c5e91369) (w 0x2e163e787f390be 0x2c4a3eec85f0fb9 0x9ba5c3c0b9017a 0x226a5c4c46f08da)) (q (w 0xb945c5c93305c6 0x27a45c54b8d8562 0x2e3e11483689717 0x259a5c8c6970e69) (w 0x2e564ad8b938e42 0x20b25cbc6970d7d 0x97c1bc482d90b6 0x11342734b998496))))))) (q (q (q (q (q (q (w 0x2e4c2f4895a9737 0x2e7e02f84e2973b 0x10ba5d0c3d51155 0x110c26f4ba38ab2) (w 0x255c05c8aea974b 0x2e9e235858495d7 0x1b2436782690ced 0x2eae227858a9753)) (q (w 0x10ba5d6c0b909cd 0xd4c37c4baf8aa6 0x21725d8c7130e36 0x193438d485d959a) (w 0x1c5c1358674959b 0x9a438d4bb38e26 0x2ede41c8686976b 0x2dd25dcc0bd09cd))) (q (q (w 0x92a42ec23110ba 0x2e641bf4b7584be 0x10041a783fe9733 0x1d4c43187349777) (w 0xc5a887ce8ea7 0xd241fe4b518836 0xc841918b52977b 0x1c41ef81bc977f)) (q (w 0x85610a80169783 0x78a5e1c2e710b9 0xf7c0e34bc5813e 0x26442f8898e978f) (w 0x2adc1094abd957a 0x26840c088b0956f 0x185631286149793 0x11610f8045085d)))) (q (q (q (w 0x181a5e5c46b08a9 0x10a42f34ae795ce 0x13fc30545e58bca 0x2f3603384e68bcf) (w 0x1612425c8211095 0x28345274bcf8a5e 0x2f4624d84de949f 0x55a5d3cba70b15)) (q (w 0xde25e9c035089a 0x219c3b64327864e 0x1cdc50d870a97ab 0x2f5e50f86069437) (w 0x16d45eccafb10e1 0x17a42e78bdb8e6e 0x11fc2428b5097bb 0x11cc234864897bf))) (q (q (w 0x2abe55783c297c3 0x1ac21edc3db07e1 0x1d4c40446b18986 0x15f42b247538b6a) (w 0x2be43024be38afe 0x1a0a57cc4f109aa 0x198c3684be58d2e 0x202e5ea880a97cf)) (q (w 0x2f560c585b91402 0x2fa628f851d16a1 0x1b4436482a70d61 0x1b2c355842e97d7) (w 0x1c7c29d4bed964e 0x28543054bef8e46 0x2fce0bd81d297e3 0x16e25fac44d0b15))))) (q (q (q (q (w 0x2de41694bf78b9e 0x13940178b0296f3 0x2e7e0338b9e97f3 0x2fee2db8aa90c0d) (w 0x12343a287c10fc5 0x2b42724bfd8006 0x207e425881e97ff 0x212e32884fb0d75)) (q (w 0x772600c19703c5 0x2fc40e94c03813e 0x301627886ba97e3 0x1002603c4ed0c15) (w 0x21dc4004c098622 0x1cda43bc5750e6e 0x176c5eb4c0b90e2 0x8f41d1837c981b))) (q (q (w 0x30462e78bd6981f 0x2196432886710e1 0x304e39788718e6e 0x106a08ec11d02e5) (w 0xec0b647d78fae 0x305e4318730982b 0x38260cc0370c89 0x2a8c39a4c1b82be)) (q (w 0x307e2748608983b 0x1812610c4e3102e 0x2002436c86d1432 0x219439a48019042) (w 0x4b443b48658e6e 0x286627484d290ef 0xf14611c75110f1 0x2a042004c258e6e)))) (q (q (q (w 0x1ebe3e687ae9503 0x1f3639b836710f2 0x309e2c080350b09 0x137a614c3a70e31) (w 0xf02615c4e30062 0xe042004c2d87aa 0x309c22b8580985f 0x220c05688c69863)) (q (w 0x137c61584589867 0x30d627886be88b3 0xddc1bc80330495 0x30e60c58c24986f) (w 0x1cda61dc12d03a5 0x217c3e74a35946a 0x2a023e7c41b104a 0x7bc48f8883062e))) (q (q (w 0x2a0649688e703e2 0x19ac322825f0e35 0x191401b8454987b 0x28ac3254c3f8c86) (w 0x198c3894a2b8c86 0x310e01784e49883 0x3116274847d08b1 0x5a623c8170c11)) (q (w 0x312649188e70276 0x19d2625c18b0789 0x1b9c3994c4d84c6 0x31460c585b8989f) (w 0x106a629c1470b15 0x17d439b47d58faa 0x7c40fc8c3298ab 0x21b643687369867)))))) (q (q (q (q (q (w 0x7940c980a5002d 0x229c4418195168a 0x7dc0fc8a8b118e 0x159c49188e703e2) (w 0x2d165c2841a91cf 0x7bc48f83171105 0x16a438b4b8583e2 0x2046410881098af)) (q (w 0x2022611cc230e6d 0x4b41b3480993fe 0x159608d856493ff 0x2c8262ccc230781) (w 0x24b45408b850436 0x315450e860898b7 0x2f642db4a1d8b9e 0x10e42694bd98e6e))) (q (q (w 0x27b621c89ec98ab 0x160262ec64d0e0d 0x1efc3994c5f889a 0x318e33186c898c3) (w 0x75254eca9d0e6d 0xe8438b4c658112 0x185e209861698cf 0x1852081c103162d)) (q (w 0x82c1984615841a 0x92610382488663 0x1bda127c207049d 0x104429b46f78c56) (w 0x1be631586f88a6f 0x115230cc20d0c31 0x104429d4455881a 0xa1610482848a77)))) (q (q (q (w 0x14e2143c209050d 0x81c12645398822 0xcce1058332849b 0x115a532c62714c9) (w 0x82c1974457881a 0x29b63158a6c865f 0xa2237dc62b0df5 0x103c25042898412)) (q (w 0x128e20784a28943 0x19d2517c40f145d 0x189c33c46758c4e 0x1ab631486ac8cf3) (w 0x19da357c6290d5d 0x82c53c46778c4e 0x2c5e1f28b8a94f3 0x2e1a55fcabf14ad))) (q (q (w 0x8245ad4b878166 0x2e2e2068bca96b7 0x9f25e5c41117dd 0x187c32e427d8402) (w 0x123e203848e8cbb 0x122a246c4070919 0x187c32f448b880e 0x198630f86608cbf)) (q (w 0xc92376c6230dd9 0x188435243258406 0x148e20485228d4b 0x8da290c4090a41) (w 0x1014220423783fe 0x10fe202843e8883 0x1842307c2050c1d 0x4ec58f4611840a))))) (q (q (q (q (w 0x28062fa8a00963f 0x2fda5f7c143181d 0x103453b4bf78bd2 0x2ac65588a5694ef) (w 0x1e9252ac5ef14a9 0xfdc57047a58406 0xe4e48c839287ef 0x2c22570c40717f9)) (q (w 0x2aec52b4b098022 0x2f7e2038bde9577 0x2fa25fec5e91821 0x17bc5f84be98812) (w 0x2fee2f48bfa97e3 0x287258ec40d1639 0x1d0c0014a1d8bde 0x1d163a280028e87))) (q (q (w 0xa39ec73d0005 0x1d04001473f8e7e 0x1d063be82128007 0x84a3bec77f0425) (w 0x1e0c109477f8f02 0x84e3c282128f03 0x106a1a2c7ab0689 0x1f4c20d47838fa2)) (q (w 0x1e1643c87368837 0x1d9a39bc8750e6d 0x216c1a2476790ce 0x1da64108768868b) (w 0x1f623d5c85f1049 0x217c3aa47d190be 0x1d6e42f875a8eab 0x1e223b0c85f0ec1)))) (q (q (q (w 0x218439e478990be 0x1df6430877c8e7b 0x1cfa3c1c8610f05 0x21543bf473f90aa) (w 0x1f4e42088268eff 0x1e02001c8410005 0x210420d47819082 0x1dee40a877a8837)) (q (w 0x1fda3ecc8150fc1 0x20543a147e1902a 0x1f5640a87d48e87 0x1d123d4c7c10f51) (w 0x81c00b47458f82 0x86610c8016840f 0x5a106c20d002d 0x82400b41fd83fa))) (q (q (w 0x82e10580168413 0x5a10bc217002d 0x241400b47c191e6 0x205646280168fef) (w 0x5a410c90b002d 0x244c00b4825922e 0x21064528016904f 0x5a42ac91b002d)) (q (w 0x220400b485b921e 0x260048226802f 0x89a007c00f044d 0x23d411340138026) (w 0x183e205860e844f 0x183a308c40b0c21 0x1874308460f8c3a 0x68e4bc81a28c23)))))))) (q (q (q (q (q (q (q (w 0x186242fc4130c29 0x98c53246198c4a 0x836209820c90c3 0x1f020fec8f103f9) (w 0x25dc3fb44038806 0x89e4bc82268f83 0x20823fbc8cf1029 0x2624412481592fa)) (q (w 0x20964c288269043 0x2152413c8ad1081 0x260442d4841931a 0x5e445801690ab) (w 0x2be242dc5f91875 0x17d45ea48678bda 0x21e60028b0890eb 0x1f5243bc5f910ed))) (q (q (w 0x137a2c8c5970b22 0x120c62a48818862 0x1f9e57d87e6914b 0xa9c10d86770da1) (w 0x60461648c59696 0x23d6018845691e7 0x241600780090415 0x242e32a8657156d)) (q (w 0x2e62487cb7506fd 0x1f0a489c0070212 0x28d435f4917942e 0x25e61dd86869237) (w 0x2c4a532c22906f9 0x124422c4af9892a 0x1fc0bc81e29613 0x137c03184a097ab)))) (q (q (q (w 0xa9c5a54c0f89ca 0x1d1a608c6c90da2 0x1bbc6204c2d87b2 0x78c02b81be9877) (w 0xf7c1ff4c55832a 0x31ae57d8c0a98d3 0x14da60ecc1d07e5 0x18345f24c6d8212)) (q (w 0x31c61e3873498df 0xfd2637c83918dd 0x2ae44924c73922e 0x70a63ac47d0906) (w 0x1d143fc4c7782f2 0x4c0048b128ff3 0xc3463dc00f18f3 0xff41ff83af0752))) (q (q (w 0x1c0d24c7d925a 0x320613a8ab698ff 0x24c4499869710c9 0xcb40a4837890cb) (w 0x32163318bea9907 0x3072514c31f1451 0x1b24368869505aa 0x1a5c48d4c878cc6)) (q (w 0x322639089289237 0x74a645c4530b15 0xffa646ca450ee2 0x324616a8c8f878e) (w 0xff2649c8630e65 0x120c3a94c958702 0xec463d4c978d2e 0xfc264cc92d0756))))) (q (q (q (q (w 0x1a543674c9b922e 0x16da64ec2d50e6a 0x2c142724c9f954e 0x1622650c063000a) (w 0xbc1034ca38242 0x293618f8a4c994b 0x2f7a419c7d51065 0x1f5441f4ca7824a)) (q (w 0x20c432e483f8d4a 0x18c589465d8efa 0x32a605281e49063 0x292e2ba807f1495) (w 0x54427380671625 0x2e1c0f181e50afe 0x32b60a781e49957 0xc3418983dd18f1))) (q (q (w 0x31e6496840107fa 0x2ada657c12103c9 0xc6a658c6a30d42 0xc6e20083fd0546) (w 0x1aea659c6c70801 0x1a5c35d4cb5946a 0x32e628d8584996f 0x16da65dc6e70e2d)) (q (w 0x244a65ec17d0baa 0xe7c1fe4913821e 0x330616a83fe997f 0x1b22661c0310b15) (w 0x24b463d4cc58c9a 0x1482663c2a318f7 0x120c5ed4b45968a 0x16d4265860497b7)))) (q (q (q (w 0x1ffc57d8a970ae2 0x33264398c0b148a 0x21b2665ca970c09 0x5042c24ccd89e2) (w 0x333c0e688c6999f 0x146c2dc84d50c12 0x2f6c57d87ed152e 0x33462418c0b148a)) (q (w 0x23d62c488f503c9 0x231a669c26d02e9 0xc3c63d4cd583ca 0x10c428d858099af) (w 0x42429d4cd98b6a 0x247a66dc5890b02 0x1a9266ec8e718fa 0x199432146a5907a))) (q (q (w 0x19345ae483d8892 0x16da66fc7070e5e 0x2a2c66781790a36 0xc5c1ff4ce1918e) (w 0x3396224864299c7 0x1a5c673c71f1261 0x6143fa852099d3 0x333c2dc841b118e)) (q (w 0x334428d8afb09d6 0x24ac2418bdb1816 0x11cc3654cd19242 0x5042c44ceb8d9e) (w 0x16346688ce699db 0x2cb42cc85950b36 0x20a2668c937126a 0x33be30785210fc2)))))) (q (q (q (q (q (w 0x1b42678ccd11999 0x1c7c49a4cf3862e 0x1a542a1872e99eb 0x3ec27684eb168a) (w 0x2b6454b85b90c0a 0x2f6c6058a4515f6 0x24ac67a89310906 0x1c1a67bc5671242)) (q (w 0x13ac5a28543198a 0x181407d84e909da 0x216457d8a970b72 0x2f6c4398c0b148a) (w 0x33dc67a89310906 0x24dc490892b0ace 0x3316678893319a2 0x10ec2ba801b09b1))) (q (q (w 0x1a2421c860e8877 0x1ce4026805309b2 0x1f5457188290876 0x16e430284ed09d6) (w 0x2bec5be87ed152e 0x21cc6058a450ffe 0x147467a89310906 0x33264938cc90a3e)) (q (w 0x2394490892b198a 0xca41bc4cc599a2 0x33c60a3858899a3 0x134a662c5cf1989) (w 0x1d1267bc4ad0952 0x135c26980510036 0x15d407b852299f3 0x1c8449a4cfb8ae2)))) (q (q (q (w 0x33166628cfd9252 0x3a67fc32918f5 0x1442474d0187ba 0x38a247c4d709a6) (w 0x5146244d038976 0x322e0aa8c8a9893 0x20d2682c4310b11 0x2a0c3034d078e8e)) (q (w 0xfc454c86069a13 0x3436020826e9a17 0x1912687c10302e5 0x1bea688c64b08da) (w 0x114c2c44d1386ae 0x2a8655081d29a2b 0xde268bc7c307e9 0xf3c5854d198216))) (q (q (w 0x25e64bc85b89a37 0xfba68ec7030e65 0x1ba4658838f05de 0x347e39a87330dd6) (w 0xff40ba80ff02ed 0x348635086ba81ff 0x336e212844919b5 0x348e21186651821)) (q (w 0x337a692c1211971 0x214a66fcad910b2 0x17742174d278e8e 0xc5c2004d298bbe) (w 0x247c44183b31a57 0x1c52696c1f703ea 0xfc439983810dce 0x208c40c87cb15b2))))) (q (q (q (q (w 0x321e64384e90c12 0x9f63bf878f04f9 0x321a3c7c1511a29 0x1f745714c878cc6) (w 0x1d3c5224d2f891e 0x34c6419865e8e9f 0x1cd2699c3a107f5 0x176c1ea86091506)) (q (w 0x34d603f81e29507 0x191432180370491 0xdf41a383309a6f 0x163438b4d3986fe) (w 0x34f61c083f49a77 0x309c2c2814b1625 0x28be2a88a2e9a7f 0x10ba6a0c3810e29))) (q (q (w 0x167c2174d438cde 0x19a4672459f8b46 0x33960aa8d148b47 0x35162eb858f0c09) (w 0x351e2d585a9085d 0x27ca6a4c3b30801 0x2ec24f9c559097a 0x1c6a5d8c4250cde)) (q (w 0xf3c1f84d4b8766 0x353e1e783f29a9b 0x18da6a8c6b70e69 0xe6c38b4d538c9a) (w 0x355e02081749aab 0x2b9a6acc47d0b75 0x2aa42dc4ae7879e 0x35760bc81e09ab7)))) (q (q (q (w 0x18145c284e90d9d 0x1bc46aa4d5f8c0e 0x30f661e8d369aab 0x348a643c3cf190d) (w 0x1aac63d4d6188e2 0x35961d387169ac7 0x173c66485a71989 0x163447289211256)) (q (w 0x32de2788cb69993 0x332649a8cc91911 0x181439784e916b9 0x2d762e7881710c6) (w 0x198c62086e7142e 0x33246628ccd1266 0x32dc6734d678b9e 0x35a650b89331086))) (q (q (w 0x24d4662864d0cc6 0x13b422f84d29ad7 0x2fdc29f80fb168a 0x24c42418bdb0d3a) (w 0x1c4c373872f0e3e 0x291443187ed1022 0x24d4490892b142e 0x359c2e78cc9198a)) (q (w 0x146c6184d679ad6 0x35a26b6c93117b6 0x35b26b4c9350c9a 0x248c6b4866f0e3e) (w 0x332466289350992 0x359e6b389270b9e 0x1c4c3738ce90e5d 0x331449a8cc91ace))))))) (q (q (q (q (q (q (w 0x33a650b88630b9e 0x134c29f845f1689 0x99466b4d698c0a 0x13a427986d31106) (w 0x1a745fb80fb1ad2 0x33d4498848317b6 0x1cbc34a8ce91266 0x1c4c38d86e70de2)) (q (w 0x218c3f688111ace 0x24ac50b8a45102e 0x332466289351242 0x745a84cd78b9e) (w 0x147c27684eb009a 0x22945fb84d90a3a 0x1fb42e7848317b6 0x339c21c8a451022))) (q (q (w 0x24bc41684390c6e 0x24ac3268d6b10e6 0x339e49a88e51242 0x331666487131989) (w 0x2d7436485691431 0x173c431872f0d2a 0x120c5ed86971266 0x1b9c3978cf51262)) (q (w 0x291443187ed198a 0x335c67385cf142e 0x286603b80e08ad3 0x15a649a85691911) (w 0x1d022d1c6130b45 0x11f44404c898f56 0x332605681e2998b 0x2a9c2b88cc50b69)))) (q (q (q (w 0x64c5c34cd78ff6 0x33a6353842e99cf 0x11626b3c44d0c85 0x33126b4c4df08d6) (w 0x18142b885b509d2 0x291440b88011022 0x33162b48925142e 0x62c28d8d3f118d)) (q (w 0x2cf269fcbf70b6a 0x231c5c38d6b8296 0x2494271807f14a6 0x1df43cf4d6d8ad2) (w 0x16226b7c2f50f3f 0x139a516c44f145a 0x1f742464d718146 0xecc65947dd95c6))) (q (q (w 0x32ce0fc891f1a96 0xf3c16a8a85123d 0x219434b86bd078e 0x24c432686631266) (w 0x30f2542ca171086 0x139261ec71b074e 0x113455c8a2d1062 0x1b9c1c087189063)) (q (w 0x35d6373871c9ae7 0x2c1401a802b02e5 0x35e640f86be9aef 0x28326bdc137170d) (w 0x24b44918ab90926 0x11026bec569124a 0x11062b985710046 0x113441881090b11))))) (q (q (q (q (w 0x31745ae483198be 0x2d764398a1710b2 0x317640c8cdf1035 0x20c266fc06109c5) (w 0x35f62b489251afa 0x2fd26bfca2d1625 0x11cc5154d81829a 0x312428d858a9b07)) (q (w 0x139423e80630b6a 0xbbc3a34d8589be 0x4b40eb4d8785d6 0x362e19b87a49b13) (w 0xff26c6c47d09c5 0x21443764d8f8742 0x14743978d918faa 0x285c66283d110c6))) (q (q (w 0x1a5c490892b10ca 0x1c8449489331262 0x9a43788c7a9b27 0x352c38b83fd0546) (w 0x247c2d383b30802 0x24dc6c9892711ce 0x181c30284f709f6 0x24cc49a8cf5143e)) (q (w 0x365625b8ba29b27 0x16944078c6f1455 0x13a44188c751b0a 0x24b42268a1f0c0a) (w 0x1bf44998569124a 0x1c3432d874698df 0x13dc27d83810fae 0x215c48f860507fa)))) (q (q (q (w 0xf3c1e883d3102e 0x219450b851d078e 0x24844958927198a 0x1af263ac93311ca) (w 0xf3c421891f1982 0x193c4328a17078e 0x1a5c63a8c6f125e 0x1c8438f89291262)) (q (w 0x360c6be4c6f9266 0x113449686131416 0x24d263ac569124a 0x1922637cd9318de) (w 0x20442dc4cc58c9a 0x1b5461e4d7d948a 0x163438f8a850e26 0x12046c84a85926e))) (q (q (w 0x212c39789790a92 0x210c431881116fa 0x285c5228c0b07a2 0x24a4498869710ca) (w 0x248449587210e3e 0x2a16542892f1266 0x364261ecd270dd9 0x138a1a1c3430a92)) (q (w 0x5342c24d27893e 0xd0c3974d838a66 0x2a1449a43438e6a 0x1bfc35d4a8598de) (w 0x21c450b872f1086 0x24cc63a89310d2e 0x15a4492883109d2 0x21c637e8b2d0b1a)))))) (q (q (q (q (q (w 0x7c49481d719c1 0x10c421f89e70046 0x84c3ed82510c6e 0xa4c37587d50f06) (w 0x1af4397860309ee 0x1dc4408882d0d76 0x21cc432884310c6 0x24c434b8a17148a)) (q (w 0x2394490892b19ea 0x2cb42cc85950b36 0x193c2b4858d0dfa 0x24d46378871125e) (w 0x281a432ca851266 0x12e436448718926 0x140c3318ab911cb 0x2cc52988c6940f))) (q (q (w 0x2a1624a84e300fe 0x1ccc637c3c718f9 0x2b641d987150dce 0x181c6438819123e) (w 0x326463c4c758cc6 0x138c0598c33123e 0x2e1415384b9118e 0x10bc2818a710d92)) (q (w 0x31d469688a70b52 0x24b4491871f1ac2 0x198c49a8569124a 0x35ec0f14c7590ca) (w 0x32664638c7d83c2 0x11f42dc81790316 0x13a44088d6919c3 0x24a440b8605148a)))) (q (q (q (w 0x24944918721142e 0x124c26f4cf58ad2 0x36162d38cf49ad3 0x36125b6c50316d9) (w 0x359a63ac93518ea 0x198c6208c5f0db2 0x1c5c1b786e49b0b 0x364e29386ef0b0a)) (q (w 0x35fe2818a851afd 0x10bc283866f1821 0x2e962838ba49b2f 0xf7c6a4831318f5) (w 0x3374453891f07ba 0x1612473cd2d11ce 0x239c5eb4d2d8a66 0x9946b14d9990ca))) (q (q (w 0x1b243688c110de2 0x358e3318c410e36 0x16e46af81791931 0x2c2423e84b91252) (w 0x3266491842308b2 0x32846cdc7210941 0x36766cb842508b2 0x291440b88111932)) (q (w 0x24b44918d63142e 0x32662b489250e3e 0x32646cfc4e910d9 0x219449a8c751b32) (w 0x3f434083c498eb 0x14fc2318b450686 0x205c2db85b90c12 0x1dac5568afb15b2))))) (q (q (q (q (w 0x7bc0c58a530eda 0x28c0598883118e 0x1c84271892900fe 0x2c4c6cb8495094a) (w 0x24ac4968d831b26 0x248c30a85671242 0x24dc38f89311b0a 0x15a4492858d145a)) (q (w 0x14cc33e89f69933 0x24a45428d7f1a7e 0x1a54364864d0e42 0x24ac30484630686) (w 0x285c43188171242 0x20b452288110ee2 0x24c46c2892f10e6 0x249449b858d0e3e))) (q (q (w 0x24dc47384a50ad2 0x1b940838a7891cf 0x1bbc490c5850e2e 0x32644738d970a4e) (w 0x248c38f8615125a 0x249449b858d1b0a 0x364c49048e78ad2 0x140c6cb85270dde)) (q (w 0x361438f861511ce 0x15a4492892d1246 0x24a230ac58d126e 0x108c584845919c2) (w 0x29144088d9d1246 0x24b4491871f1ac6 0x249449b858d0c2a 0x32cc3a746158ad2)))) (q (q (q (w 0x1854274850b1106 0x249449a8c750b1a 0x185643289370ad2 0x192a473c2650da1) (w 0x14cc36e8b13005e 0x28c45348c4917ea 0x10a44968923089a 0x33744318c709243)) (q (w 0x2ea434a8bd7142e 0x219449684231242 0x185437e8569124a 0x248c50689350b1a) (w 0x24862c68d9f125a 0x24ae21184290b59 0x31ec5cf8071037d 0x24be19683291626))) (q (q (w 0x231c0f28ce703c1 0x484497891d025a 0x1fec4798575114e 0x2f4a4fbc31f0f6e) (w 0x23cc453892f18aa 0x15d458988030ea2 0x11442188121020e 0x34ac023492f863e)) (q (w 0x24bc1be816d16ce 0x27dc42b870d0702 0x114431d88610dca 0x19343338c0f0862) (w 0x1bf42b489251822 0x24be39089290e3e 0x27de273806703c5 0x1574497858d1b3d))))))))) (q (q (q (q (q (q (q (q (w 0x16b42ad85590aa2 0x24d438f8cf51ac2 0x24ac493858d10ca 0x248630a86fd1242) (w 0x2db2497c4750b59 0x248c62f88310a4e 0x11f46b64831925a 0x1cd41ea8979114e)) (q (w 0x18242748ba90d2a 0x2df457d86fd125a 0x25e63c28a3d1816 0x2a2c667810d1955) (w 0x1cd434a8c5b118e 0x2a162b38cdd078e 0x108c545c443181d 0x2a14304897909d2))) (q (q (w 0x24c450b881710c6 0x1bf4390871f1252 0x20c62b489251062 0x1cd2462c4b91189) (w 0x18ec364869518de 0x45c0de49318dca 0x229c63d8b8707ba 0x604333830d118e)) (q (w 0x1b2436781790316 0x12e425d891f0b72 0x139426f8c3308fa 0x25e61a4832e8977) (w 0x31e41fe837d001a 0x1934430870d0702 0x33fc1244a858dfa 0x1b243228313054e)))) (q (q (q (w 0x23cc4538a8514e2 0x24a4498831f0dbe 0x2b6441187510e42 0x1b9c40d88591032) (w 0x24c6090845118ba 0x247c61981f119a9 0x10c42ba81211262 0x24a42b489250976)) (q (w 0x205c55387fb0e42 0x2d9c54288a69263 0xc7c090837d11e6 0x1c3437285750702) (w 0x193431d88610862 0x1b9c4988c11181e 0x31743a887fb10b2 0x249441188171036))) (q (q (w 0x1c8449486fd0ad2 0x31e445347fb97ae 0x1c34441838103ea 0x1b3c42c864d062e) (w 0x12e4406891f0d92 0x137c53484bb1866 0x12ee37e8b2d09ca 0x1bec536835707f9)) (q (w 0x7840c988a6901b 0x231c27181f5170e 0x33cc5c284b91106 0x357a40dca710d92) (w 0x138a441ca810d56 0x1b2440d84b91af6 0x10041a48cc69037 0xc3436748a787fa))))) (q (q (q (q (w 0x229c1a38c7b0d56 0x206c333863b0dca 0x2be2406c429101a 0x30cc27181e5026e) (w 0x220c463880d123e 0x1bf459684bb08a2 0x2d72406c7211252 0xaac1ff481b8dce)) (q (w 0x31ec18686cf1107 0x78a453c8a7068e 0x138c46384a1173e 0x229c48f8c3303e2) (w 0x199c31d881b0dca 0x1fec4068c11181e 0x249c2b4892517ae 0x24a438f86fd165a))) (q (q (w 0x12ec607463b8e42 0x2ddc5c344bb9252 0x5e40c584e3118e 0x2bec2da85b708fa) (w 0x12ec21885710ffa 0x146c66b88170c0e 0x249439089290c76 0x1bf459689270ad2)) (q (w 0x239460844bb8e3e 0x1fee4628ba88c77 0x24b449184bb08b2 0x1c7c37e8569124a) (w 0x1ff623e84e68977 0x1bf45968d9f0975 0x303c2368c108977 0x141c21187210e3e)))) (q (q (q (w 0x248441884bb101b 0x15a44928865126a 0x12dc5d744bb8c2a 0x18562ca860a8ad3) (w 0x139a40dc0d7008d 0x9ec344483188a2 0x12ec2e78cfc90cb 0x16240848c5e8977)) (q (w 0x4145fa48a7889a 0x11d451548c5821a 0xed438d48c78c86 0x12e426f48e58cd6) (w 0x1c3435c83f49243 0x2a5c42c87c30c16 0x248e5228873142e 0x77a492ca0d19d9))) (q (q (w 0x5240f0492d8326 0x29a61ee81bc9263 0xdda540caab0785 0x1fb441d4a85863e) (w 0x2aae3a883c29077 0x2be621784c30d91 0x1be2584c3b10e35 0x2cb638a8b138ab6)) (q (w 0x2d7627f8d790bcd 0x7925b3c3570e29 0x2b40f24b77827e 0x1bac3748cb0970b) (w 0x2ebe0c085b6970f 0x81a5e9ccbb0e65 0x2b9a619c0330212 0x152c19f4ae78b9e)))))) (q (q (q (q (q (w 0x6b412b82950962 0x64c4754295835e 0x152e0328208867f 0x2a6e2e78a9b1a9d) (w 0x29aa624c14115ad 0xc141684c5b922e 0x139c28284a098bb 0x31c61ea873498df)) (q (w 0x28c263ac271059d 0x2eac22785890aa2 0x196432d8cb098f3 0xcfe0ca833e98f7) (w 0x138a3a6c74d172d 0x32ae0518c998a16 0x1d12659c0b509c5 0xfc265dc183030e))) (q (q (w 0x1cca663c38d07ae 0x33561eb83f10682 0x335e16b82dd0e81 0x29ee1e78a7b1a9d) (w 0x337616b82dd0425 0x23aa504c4931411 0x33864a38013001e 0x25244a58a0b129d)) (q (w 0x33860048ce099cf 0xb42676c71f129d 0xc241674cf5814e 0x33fe34882ce99fb) (w 0x34fe0c58d5b0c09 0xb3a362c6c5059d 0x1c844a74d5b85fa 0x2d42734d5f9286)))) (q (q (q (w 0x35b62a885369ac7 0x35e65bc824d05a5 0xb4a676cced1295 0x1b926bdc2d116b6) (w 0xa1c165432b8656 0x361618482d09aff 0x1b3a6c9c23b0c89 0x2f42724d998d16)) (q (w 0x31b62a88c6c9b3b 0x33826cfc4b50941 0xebc2004ce1928e 0x368e1d483fc9b43) (w 0xff2634c30b18d1 0xf746704da587ba 0x4040e34da787be 0x98c1264da98386))) (q (q (w 0x36b637f872e9b57 0x36be0f280310b11 0x2cc26d8c2a30d9d 0x2e7c4754db38302) (w 0xebc6704db5820a 0x17d40ea4db78752 0x1114217417d82fa 0x36ee0fa88a09b73)) (q (w 0x295e52b87211629 0xf5459887bf1721 0x113c05484e0962b 0x113c05484e49b7b) (w 0x1f7e3bf87de9b7f 0x37062c08c330b11 0x370e10d82fd1641 0xaf26e2c7110ced))))) (q (q (q (q (w 0x9e45204dc78f36 0x1c845b44a41972e 0x6740f34dc996d6 0x41c1054dcb8296) (w 0x2ee45b88d7a9b9b 0x140a880350066 0x367c2724b7194ae 0x35ea6e7cbb91b3f)) (q (w 0x16226e8c2d300ca 0x1cc2517c4e5145e 0x52c57b4dd38d3e 0x1614235845695ef) (w 0xa3c5a94dd58b16 0xbc43a68d4e851f 0x375e121837c8e9b 0x376605e814103cd))) (q (q (w 0x17ac6ec87211359 0x26b26ecca571b92 0xb4a6edc7210bd6 0x2ee26eec209040e) (w 0x2ee26efc40d081e 0x376c2278bab0b86 0x67c0ce8ddd16e2 0x37246ef80bd1bb2)) (q (w 0x2f40f24b7194ae 0x26840a08a571b92 0x295c2f48b710bd6 0x27de05989f696e3) (w 0x2ee60a8814b1201 0x7940f088c5157d 0x113452b89f71772 0x9226e4ca5116d6)))) (q (q (q (w 0x926321864b04c6 0x77c08681951201 0x22cc0568141199e 0x37660fc81f71122) (w 0x16146f0c10d157d 0x50455885a703ca 0x294452b8389137a 0xf9455d8a869563)) (q (w 0x22442be8b849577 0x113c55d81f91bb2 0x7846f0858a9577 0x2ac455d814103ca) (w 0x2e0c5288b6b14ae 0x42c5cc4ab19b92 0x7940f08abf0172 0x2dac5b88a5702a6))) (q (q (w 0x26e255dcdc914a2 0x9ac4de86d11786 0x2f0e1c083b104ca 0x2f0c6ecc3e307f9) (w 0x26ea5e1c21d0436 0x20b431c860d0dca 0xafc009879506ae 0x10041fe82d5061a)) (q (w 0x3786494831b0462 0xb9c42e85a71379 0x1c3c37d485d8b1a 0x26ec372855b06a6) (w 0x378e41686390c1a 0xafc16a8dc50da1 0x21744dc8de30f2a 0x16345e18de10702))))))) (q (q (q (q (q (q (w 0x1614218844309b6 0x64c085810d0b16 0x2b45dc889103c2 0x295c03f80b3157e) (w 0x8c45288b6b158a 0x37245c18b711252 0x2aec4a18ab1173a 0x21765af83c28f2b)) (q (w 0x294452b8795150d 0x15442c447958bd2 0x32b2494c44f1756 0x18343444a518172) (w 0x2aee05c8b2e9563 0x192a41bc8370d0d 0x376c3ca4abf889a 0x2d7e2268248958b))) (q (q (w 0x1c8405980b91041 0x295c3ca8ac515ee 0x2da63ca872116d2 0x7940cf81511041) (w 0x2b1457b8b6903c6 0x1e5652b87950e42 0x87412f833106f1 0x31c252bcd390496)) (q (w 0x8b45a94ac58bb6 0x176c58a4b698466 0x2dc659289d096d7 0x2e0e38f86170d25) (w 0xaea28cc4bd0a31 0x359c4e04b9d8f36 0x2fd25dcc6250c4e 0x28be2268b9b145e)))) (q (q (q (w 0x2f0e2a885791461 0x2d4a656c49509c5 0x19226e2c40b0c3a 0x12744104649889a) (w 0x11d423685889b93 0x295c0178d389bb7 0x34162c68d049bc3 0x378e01780310c95)) (q (w 0x27826f2c10f0b09 0x29d45454de789fe 0xb8c6a74a8b8846 0x53c0a48a909bd3) (w 0x37b62748d8c9bd7 0xaec1df82291509 0x3732542c79b0ea2 0x37be1be8377029e))) (q (q (w 0x13925c0c4471701 0x141e2838c1108da 0xefa6f8c6630c89 0x33a26f9c32107a2) (w 0x11b45824ce9964e 0x37de2358b049beb 0x21f26fcc19503c5 0x22326fdc08b0132)) (q (w 0x37ee6fd88d1010e 0x135a57fcaff0975 0x13d43604dfd8872 0x380604c8b229bff) (w 0x380e46581ef110d 0x3816468817b115d 0x1352703c5db0c0d 0xb944ab4e0989e2))))) (q (q (q (q (w 0x382e35d86bd09e2 0xf3c706c7b90f09 0x255c04c88ca9c1f 0x227418289669c23) (w 0x3c00488209c27 0xbe40044e15939a 0xa741434e1785fe 0x8241654e198596)) (q (w 0x81c113800f0012 0x386e113800f0012 0x387609e80b703c9 0x329270fc19d15c9) (w 0x329616782cb00be 0x1fda70dc0131c35 0x4c46c8009001e 0x4c4774e2191b2))) (q (q (w 0x388e4af8009001e 0x3896120814306fd 0x2d2a713c0b711dd 0x1b2c3688e29897e) (w 0x389e0588e269c57 0xb4413f80b70411 0xe2716c2fd0596 0x344422a4e2f88a2)) (q (w 0xdfc08589309c63 0x38d6309864a9c67 0x2562587cb0f12c5 0xb2a71bc9610872) (w 0x14da71cc26504be 0xfc0b74e3b8aa6 0x38fe2c485369c7b 0xb22720c0b703cd)))) (q (q (q (w 0x266a721c26504be 0x19da722c4f309fe 0x97c1264ddb9bb6 0x391e16782cb016e) (w 0x1d1c724c82b0c1d 0x134e24184d29c97 0x78c7218065050d 0x39362998dd49c87)) (q (w 0x2dc05580b1002d 0x39460a98aec9c9f 0x2bb2729c24106fd 0x39560a9809f014a) (w 0x395e2e785db1165 0x3966242847f17d1 0x5b272dc04101d1 0x131403e4e5d84ce))) (q (q (w 0x79203ec1bd0382 0xec42004e5f8066 0x398e34b88dc9cc3 0x378c732c24505a1) (w 0x29c05087f69ccf 0xb401982d09cd3 0xc0c17e8e209cd7 0x1c5c23a8c4c9cdb)) (q (w 0x313438d44758e2a 0x11d437c855b084a 0x145421185168df3 0x144e21485128a2b) (w 0x1fda28bc2c306ed 0x1822737c0a30152 0x1841434e7189e2 0x97c10d8e3905a2)))))) (q (q (q (q (q (w 0x193c35e425f84ca 0xc3c18a8e209c73 0x39d6021816e9ce7 0x239a73bc4e90e9d) (w 0x120c46a48e78ce2 0x39ee24185b89cf3 0x373273ec50f085d 0xddc1be80b50176)) (q (w 0x1a5c65a4e7f85a2 0x2b9e3ca8ae6996b 0x1e9c11b820f0649 0x7407c87430f1a) (w 0xaec15e83bf0786 0xfbc3e187910f6e 0x1341e1420f84f2 0x1f0c3c887b7057a))) (q (q (w 0x83e13c83ef041e 0x2352740c2790d09 0x19ac3224e838b9e 0x3a1e03381a69d0b) (w 0xdda24dc49b09c5 0x6046be4e898742 0x3a2e01b8dc09afb 0x88c746c2ab1641)) (q (w 0x3a4614e82ca9d1f 0x38ca749c3a10e35 0x43c1984e338292 0xb3a36dc34d0db6) (w 0x1b1e23986750d8e 0x2a4274ac34d06ed 0x210c35d4e9795da 0x16042368c309d33)))) (q (q (q (w 0x3a6e03082ca88db 0xdf41bb81070661 0x3a7e38f88e09d3b 0xaac16582431641) (w 0x3882750c21b053a 0xb42751c3df07ba 0xc347104e9b9d36 0xeac7104ea58626)) (q (w 0x156c6744ea78762 0x33a638d8e2b0e2a 0x3aa6134826305a1 0x141a755c14b1bb9) (w 0x12844fa45078846 0x7dc54d4ead8846 0x3ac63388e2a9d5f 0x187c20284331a61))) (q (q (w 0x34c623780468867 0x3ace2c48175006e 0x3ad60f881f910f9 0x3ade5088a1710ad) (w 0x3ae6189830d19c1 0x3aee4a684f1127d 0x3af6185831119c1 0xeb475fc11902ed)) (q (w 0x4f44754ec19a8e 0x104c30c4ec3826e 0x30ce2088c328c33 0x1ac2636c57b18d9) (w 0x189c62646b18c52 0x37ae0a98dea989b 0x380a6dbc39f1b6d 0x103c6ca4e039d6a))))) (q (q (q (q (w 0x15a620885689b2b 0x3b0a737c0ad1cdd 0x17d46284eb5827e 0x2416009890498a3) (w 0x394a761c13d1951 0x17cc4524e5382aa 0x32f62fa8cbc914b 0x3512632c5fb18c9)) (q (w 0x17d45294d458bd6 0x2ec62138bb094a7 0x3622762c7950975 0x17bc52245f98bf2) (w 0x37161028dc49b13 0x2d12527c00b149d 0x188c6c84b458812 0x1f7620387dc9b23))) (q (q (w 0x11d25e1c4111785 0x86c7584475964a 0x10ce21c84329d63 0x2fb2760c2251d81) (w 0x17dc21d4bed8446 0x32c63108cb08877 0x31ea54dc5e91535 0x18845c34c7b8c3e)) (q (w 0x31e60058c78970f 0x242a5b4c1ff16d1 0x17a4757490b8c3e 0x31400280c69d5f) (w 0x31e1138904818b 0x39c2482c5ed1c11 0x88c6e14e098bda 0x33362f68ccc9b87)))) (q (q (q (w 0x373a5edc5f317b5 0xf345854dcf817a 0x1cfc3ac809c9ce3 0x19c2df84a09d8f) (w 0x330e0168cc28b7f 0x1f2764c2411a71 0x341ee81170326 0xeac5b383fc80fb)) (q (w 0x184c60c8454822f 0x1463f44559416 0x1a43488b5a9417 0x1a4627182d105a6) (w 0x18fe01b863f1b55 0x2d6e43d84f3115d 0x1a460cc2a1050d 0x3a6c60c468d8d1a))) (q (q (w 0x1c8446a4c198596 0x3b2e2118b4a98ff 0x3b36008801511dd 0x1842767c4390c6d) (w 0x1c1254ed19056 0xd24769ce9d0662 0x189c31486ca9dab 0x3b6636f86189daf)) (q (w 0x378a76dc4570b11 0xb41be4edd8dbe 0x3b2e76586769dbf 0x3b8640c8ad91721) (w 0x24c2771c72112b5 0x90c23a4ee58326 0x524196837e9dcf 0x9fc10b4ee99c4e)))))))) (q (q (q (q (q (q (q (w 0x3b34194832d1c46 0x3bae7568b049d9b 0x1946524dcf9b9e 0x191468886789ddb) (w 0x52468c89309a23 0x31fe63f88e09ddf 0x782778c0af09c9 0x341c32f4ef3827e)) (q (w 0x341e12e8e9c8cbf 0xdf277ac0b91701 0x2fa25d5cbab0496 0x9041034ef7886a) (w 0x53c6ee4ef99bde 0x2d43fb4efb8292 0x3a8c1fe4efd8176 0x3c0619486189dff))) (q (q (w 0xca43788ee706ed 0x275c32789e49e07 0x3c1e0098ddc9e0b 0xbfc1138e17001e) (w 0x4c40a4f0985f2 0xbfc17c8e17001e 0x3c00988409c2f 0x192a785c9d10012)) (q (w 0x210c5cb4e319c62 0x34660a48d189e1b 0x3c3e002849f0e75 0x2bc25aec69716b9) (w 0x3c460058a911bd6 0x1a22789c4830b75 0x1bcc3724f158906 0xb4443084e48de7)))) (q (q (q (w 0x3c660a383789e2f 0x38564e680131c29 0x2400780130419 0x90c6884f1b8c4a) (w 0x3c7e00982069e3b 0x3c8646085d51379 0xbca418c0bb1061 0x3b84704479f8f3e)) (q (w 0x1cf43ae81309dc3 0x2e444228b969e47 0x3c9601a837c908b 0x3b7a793cd870fad) (w 0x11c438d4edf805e 0xb9c43e4f2988e6 0x3b2e7658e2a9e57 0xdda796c14d06f1))) (q (q (w 0x2cb47494f2f8486 0x2342798c671165b 0x285c6494f338872 0x3cd638f88dc9927) (w 0x2c4c38d4f3791c2 0x2c4e1d8866b0e2a 0x375a79cc3b10e29 0xeac78d4f3b82a6)) (q (w 0x3c6a79cc7151e72 0x3c5a79ec39b074a 0x2442a4f17817a 0x3cfe4e28013001e) (w 0x3d0600980090411 0x4c007800911f1 0x8c449f4f43932a 0x50c1be4f45932e))))) (q (q (q (q (w 0x3d260bd88b29e8f 0x29627a5c1d514a6 0x34da41bc279106e 0x5ec45d4f4d8cc6) (w 0x2ab41df83c104f2 0x1eea7a7cf4b0eda 0x20cc33047bb84f2 0x3d46286842e9067)) (q (w 0x21d27a4c18b1e91 0x3b5c70d4f538906 0x3d5e13c894a9eab 0x3a2e002800b1d15) (w 0x3d660c0818b1141 0x291e15e8a4714a5 0x20527adc00f002d 0x270400780130012))) (q (q (w 0xaf43cc84d49ebb 0xff476a8c368f33 0x3d860438a469ebf 0x1b425cecb9d0f09) (w 0x540d34f638a16 0x26426c4f658022 0x4b41b44f678872 0x3dae1c083f89ed3)) (q (w 0x7827b6c55b14d9 0xb941f94f6f805a 0x3dce191836a9ee3 0x1782335c66b1611) (w 0x2c260e081bd00f2 0xc9437687a910a5 0x1b9c69d47a98676 0x18ac31387129a77)))) (q (q (q (w 0x10e424189d28c57 0x2592389c4d709aa 0x274a7bacb8d13d2 0xafc52c894b0462) (w 0x3de653589629eef 0x31ca7bdc6971d01 0xc141ff4c738712 0x3dfe74d8dee9efb)) (q (w 0xffa7c0c0ab19f9 0x13d448d4f838616 0x3e1e54085b89f0b 0x3e2615682a701cd) (w 0x7527c5c5c90385 0x3e3e0c58f8d810e 0x27d27b0c2791ec1 0x1dc44c78a5300fe))) (q (q (w 0x3e1c3de847d0906 0x175c3ea4f918786 0xf5e1eb8c2c9f27 0x78c7cac1951521) (w 0x348627b8d209f2f 0x1d3a7cccd8710a5 0x18045c84d519aa2 0x17642eb87d69f37)) (q (w 0xd047cc86ec9f3b 0x301e2cd8c069f33 0x3d1a7c9c5d91f25 0x20a43074f9f848e) (w 0x3e8e3758e4a9f43 0xaec15e801d046d 0x36b66d686049f4b 0x1c0635e87010e61)))))) (q (q (q (q (q (w 0x3e927d3c19315c9 0x13923c4c7410f12 0x2a45974fa980fe 0x363603f8d8c9f57) (w 0xb3a7d6c0ab03c5 0x1c844d04faf8506 0x1a127d9c5cf1f63 0x173c3044fb59072)) (q (w 0x3ee605a82ce9f6f 0x35ea7ddcde31c61 0x9041684fbd8176 0x34745eb4fbf8176) (w 0x3e747e0ca1710c6 0x331c1f88c070e8e 0x2f127e1ca17102e 0x3f045a64bc5832a))) (q (q (w 0x1f0c7e14b4d942e 0x12742714fc1942e 0x1ce27e2c0a31f87 0x198c38a4fc7830e) (w 0x3a1611d8e849f93 0x22c2352c77f0d49 0xa847154fcb82f6 0x3ed439b4fcd94fa)) (q (w 0x2aac3c24fb58d2e 0x17bc0f88c9a9557 0x3f4616a8a6a9f9f 0x3f3a7e9c6a911f9) (w 0xd846464fd5879e 0x62c7ea81f118b2 0x250439089a1154a 0x26b44698959079e)))) (q (q (q (w 0x7cc7d388b09faf 0x2dc058888f1522 0x4dc4964fd98156 0x3f6e278874e925b) (w 0x285a7eec4f30e9d 0x34ec3994fdf8f2a 0x2b4c2e78bfd1a77 0x3f864ac83f10702)) (q (w 0x2a440fb81951161 0x7940f181051c3a 0x1f0c4318fe11fb2 0x26844ac83cf1fbe) (w 0x3f7c3e14fd98e42 0xf3c7f1c3f11fc3 0x1cd434085b89fcb 0x26b47ec8fd69fcf))) (q (q (w 0x3fa61ef88fc9fb3 0xff41ff83a91e11 0x3fae4d28a5300fe 0x7541e1807f18e9) (w 0xf7c1d788fc98eb 0xb427f6c3ff0802 0xf746d14fef80fe 0xf8a7f6cfed1fe3)) (q (w 0x13fc4224ff386ae 0xc1c18289ab111e 0x1d4463a484585aa 0x21143c28c75947a) (w 0x26844d4818b0b9e 0x3faa7fac71f0e42 0x2a947fa83c70ee6 0x234c7ec87211342))))) (q (q (q (q (w 0xbfc17c88fc954b 0x3fa27f5cfed1fe2 0x2a944d64fe987ba 0x7ac7f588b0954b) (w 0x2a965528fd911a6 0x21127f5c71f1351 0x1c7c4d089a90baa 0x3fc445883d50e42)) (q (w 0x3f6417f82f911fa 0x1bc41d58716908b 0x3ede27f8fb69fdb 0x1e5427f85db0e9d) (w 0x3fde1d58da49feb 0x2d22422c8451359 0x1fac43184d51722 0x120c2dc880f154e))) (q (q (w 0x1fc05e898f157a 0x2f2415588490baa 0x97c7f488fd1162 0x1c8438f89a11352) (w 0x10045dd89ad078e 0x2a947ec884507fe 0x21160948738901f 0x3faa166c2710599)) (q (w 0x118c5a84aa59722 0x12c2a780ef0036 0x181c30487330962 0x6bc0d681d503a6) (w 0x1da43b88a9710c6 0x176c1e087bd0f6e 0x12e2f783d502f6 0x17bc0c585cf1541)))) (q (q (q (w 0x6be0c58fb081df 0x12c61a4834715e9 0x5c40b6802916ad 0x36aa2a7c34f06aa) (w 0x17445d74abd805e 0x78c09b8a929693 0x38747cb4a9383c2 0x64c5484bc9925a)) (q (w 0x38745e48a930162 0x2f262ae81c69527 0x14664fa851909c5 0x1d3a4facc1f0d9d) (w 0x1c7c4d64c1f8ba2 0xf3c1c08fce9fb3 0x1b9c2c68c409ff3 0x1c6c2ad8bec9ff7))) (q (q (w 0x2bf453e8fc919d2 0x269c4b789a51356 0x33a61728d1a97db 0x3e527fec2791fd5) (w 0x223c6648ec30326 0x3e560fb81f91162 0xb0431c82790c21 0x1d6c099801b0046)) (q (w 0xc841918cd70f56 0x4ce118836506d2 0x183c4c78f151341 0x26b43d58cc90e42) (w 0x37cc1e18cd702f2 0x1d447ec89a904f2 0xb8c4478c0b16fa 0x21cc41683cf0266))))))) (q (q (q (q (q (q (w 0x7243c2879b0f5e 0x1e5462d89a311f6 0x249c4ac8fd715a6 0x2c123adc941101e) (w 0x2b433784e51d86 0xb544478f630a16 0x1e143e58d1b1bd2 0x2b4c17289aa95a7)) (q (w 0x19827eccf951a36 0x268431a8bfd08ce 0x26b437e87210c22 0x335c3a387ab106a) (w 0xfc416e82d70706 0xf3c47d89a31a36 0x20b43c287cb0462 0x63462c466190e6))) (q (q (w 0x300439c89a10646 0x9cc03f80970e82 0xafc1c3838304ee 0x268c4b68c5b0576) (w 0x1e6c11883cf11f6 0xfb409948358f0a 0x268c0fb88b1106a 0x1ebc3cd81c911f6)) (q (w 0x4ce439882d0f0a 0x4cc68d82e50cc1 0x269c33d8fd9131e 0x263c7ca8ad28267) (w 0x1344d58739012e 0xb04172832319ae 0xaec7078df30786 0x25b409989a904f2)))) (q (q (q (w 0x8c41e788fb1346 0x269c3c287510f36 0xb941c08bec8267 0xf3c68d83f105aa) (w 0x318a330c7850f96 0x1c6c6a386a70a1a 0x25bc4d289ab15fa 0x173c24748358c5a)) (q (w 0x16343f184610c0a 0x1a8438d87470cbe 0x1b0435f864d0d46 0xe1c1c1883509e2) (w 0x23ec4d18c5b0702 0x2a5c3f6862d0dfa 0x19ec50b8843148a 0xed41d68fd2906b))) (q (q (w 0xb944d58bed14fa 0x3e544c7883505aa 0x18b433081f9111e 0xd7c15d46618266) (w 0x383c3c2879b18b6 0x183c34a8e80906b 0x335c4d587ab14fa 0x37cc41a82d505ca)) (q (w 0x2df433089a904f2 0x268c3c28c0b0ea2 0x1d6c099862d11f6 0x203c49389410f2a) (w 0x10ba099cfd712b2 0x19863678b270986 0x1d6e34f860f1d01 0xd9241ac3171ec5))))) (q (q (q (q (w 0xf0a569c38b0456 0x6be4d48279035e 0x8c457eccc10575 0x39dc36749a7934e) (w 0xbdc34a872d03de 0x183c7bd8e811356 0x1d1c3bf882b0f42 0x296416082d50456)) (q (w 0x1e6c1f288fb1346 0x9e46f98c0b16fa 0x2c9e1e987850ea2 0x2fb61e3827915f9) (w 0x3e560c183231849 0x1ce43a0822b17d9 0x3e54593808d0126 0xf1c1e989a70c5a))) (q (q (w 0x26a413c8df3035e 0x23ec4d1896d0e3e 0x4cc40789271282 0x1e543c287510f36) (w 0xb040e8836a835f 0x234c0d789ac934f 0x2c9e0c18fc6835f 0x8bc1158bed8e82)) (q (w 0xefc6f989a707a6 0x1d443d7879b184a 0x48c42249a78f0a 0x3e563088634908b) (w 0x9dc117822b177d 0x1a7c39a4fc784e6 0x1ce41ff8741078e 0x26842e7818f031a)))) (q (q (q (w 0x1c8447d89a312da 0x3f4e16a871f1352 0x8ac7e98c8f0785 0xaf416082d5045e) (w 0x166c3024fd39be6 0x2fdc0288bbe9faf 0xaec4d0822f0456 0xffc45882d51802)) (q (w 0xf0c1e383d507a6 0x3f4c03f8bd5078a 0x204447d89a312da 0x302c56c8aad148a) (w 0xf163ca87850f36 0xf144078ffd124d 0x6bc40789271282 0x1cca099c9ad0266))) (q (q (w 0x9e470641af8b9e 0x1d6e415875a878b 0x1d0a407c2e1170d 0xaea4a0c093011a) (w 0x15643304e0d84e6 0x3f4e3ca87848cc3 0x2a4c45881f71699 0xf3c3ca89a10b9e)) (q (w 0x3f5446989af0e42 0x6540c98e969527 0x3b0c09f8a8d1162 0xb8c1f8888f03ee) (w 0xd7450b8c5b0f86 0x249c09983cf0f2a 0x2945484a939526 0x234a62dc1dd1806)))))) (q (q (q (q (q (w 0x2a4e4d68fd51526 0x7c43ca8fb31699 0x3ece1e789af11a6 0x268445881971519) (w 0x3a5a7ecc5cf0bb6 0x79444780a500be 0x3f645a681f9151a 0x4fc1e7879506ba)) (q (w 0x4cc7d98c830266 0x26b44d78a930702 0x2b647f383c29527 0x1f0c3e287b7154e) (w 0x18247c88c44969b 0x21ac1218fe718a2 0x31d473f88131046 0xfc46a7838105aa))) (q (q (w 0x26842e7818b169a 0x25bc38f87211352 0x4cc0f883cf0f2a 0x173c5a68fea988b) (w 0x120c6284b4d8316 0x31d44d488131cff 0x353c16a818b0e3e 0xf3c3ca85cf169a)) (q (w 0x3ec4622898f03e2 0x1e0c403859c988b 0x201e62288d28f07 0x11f44318aa718a1) (w 0x19bc34a84590e6a 0x223c2858f630d9e 0x321c6a78de905aa 0x1e544b785cf169a)))) (q (q (q (w 0xaea622c1f1079e 0x31d63d28b6905ba 0x234c5498c451f61 0x3ec2622c807124e) (w 0x26ac17283f3169a 0x7c41e78795188a 0x2d36403892711a6 0x1ccc2a180fd0f51)) (q (w 0x2bec56c83c10b6e 0x62c529876d155a 0x1aac6a14c458b9e 0x39f26a1c6cf0da2) (w 0x3e466a18e7d8a1a 0x263c04c8c451f61 0x7c44038927169a 0xf3c3ca835d11a6))) (q (q (w 0x201e0998a930dfa 0x4ca4c7c69513e9 0x35524faca93074e 0xc0c57388fd0b1a) (w 0x2d3609982d505fa 0x33441b98c6d0dc9 0x9fc47e8add0de2 0x2d347bf8eb1059e)) (q (w 0x27d46418ef90162 0x321c4b7871f10be 0x201c39089a10b9e 0xdce54987950266) (w 0x20fc4fac279077d 0x15246c882110676 0x2b6439a8733095e 0x1f0c3e284630f6e))))) (q (q (q (q (w 0xf3c1f98a9b15ce 0x263c39a42118b9e 0x1f143e48ad9152e 0x23f41948c36931f) (w 0x1b3c36886a90ce2 0x1ccc66a8c3c8d53 0x10bc40c853d15b2 0x13a4286850f0c12)) (q (w 0x21ac18f87b895bb 0x26a439a8c3704f2 0x1b4435486950ce2 0xfc456e83810d9e) (w 0xb7416b888f131e 0x249c10882d505c6 0x26842e78c8706e6 0x26944d1896d0e42))) (q (q (w 0xf3c3ca896f11f6 0x1acc0998a930dfa 0xefc07c8d8a8423 0x3b0c54843738786) (w 0x4fc6418c5b032a 0x7e4458888f074e 0x201c549821103ee 0x2b6455242118266)) (q (w 0x9fc47e46a98f8a 0x3be47278239059e 0xbc47818c831efe 0xfc46a7838105aa) (w 0x26ac1e7896f0d52 0x1c844d085cf0422 0x1aa60998a93100e 0x1e543548ce9124d)))) (q (q (q (w 0x11d2354c2111356 0x1edc1238863189e 0x5e40ca83c11522 0xde41be8c5b063e) (w 0xe9c09f8fd91906 0x7dc0fc88b1111e 0xd7440382110d52 0x8460998a93079e)) (q (w 0x3732354c07701cd 0x375c1bb8e9b1cd6 0x8444d647b98486 0x3a6c6bf421192b2) (w 0x249e09c8a90900f 0xfc24c7c22906f5 0x143c36849a586e6 0x11f427046658cca))) (q (q (w 0x193c51a86c09527 0x19a42d5871a954b 0xd3c1bb45ab874e 0x26452946698692) (w 0x2d364a08cdc95bb 0x3a7261ec48316f5 0x36343434c458472 0x9e442e8a58989f)) (q (w 0x316e0b080e290bb 0xd2410e854f06e9 0x153e5fe895a86eb 0x267a668c5cf1379) (w 0x181c304859509e6 0x362e3338f629aff 0x33743ea84af0e69 0xb4425d4d8d8706)))))))))) (q (q (q (q (q (q (w 0xb5403f8229056e 0x3dfe17683f49e07 0x7125bcc0b516f1 0xa8c53e405b80b6) (w 0x2ec1694fb18556 0x181c2ca889e9f67 0x2d6c30a4d7f9afe 0x18566bf85db1182)) (q (w 0x226a23cc479008d 0x35fe722888d09e2 0x2642722c4ff0e9d 0x173c6494fd989e6) (w 0x19c418a86d09927 0xbec1674feb8a16 0x3ffe04c81d69ffb 0x4006180823905a1))) (q (q (w 0x3d02801c2e51615 0x16da7a0c227001e 0x2b22802c8110ad6 0x40146464ac98462) (w 0x2212802cbd7148a 0xfc4171889f0712 0xb9461a500787e6 0x40261038376986b)) (q (w 0x402e4ab808b110d 0x2242806c2e51c21 0xe3c1eb500f8b9e 0x404e0c59004a023) (w 0x22ba80ac18b1919 0x3a7280bc9910302 0x117467d5019847e 0x1dc415a8a52a037)))) (q (q (q (w 0xf3c5228d1b1556 0x187c38342b58316 0xe041be501d8c46 0x407e15f83f50452) (w 0x238c46483891935 0x4086331871a9937 0x408e4d0812d1285 0x4096209840d0c85)) (q (w 0x16e2354c30f0d51 0x1d3c57d9027894e 0x38ba814c5cd1816 0xec0a180a9048e) (w 0x40ae02080e09c5f 0x3d6e00480131eb5 0x40b60028007034d 0x6fa817c50b0d51))) (q (q (w 0x11c0bb503180f2 0x131c6d48e86a067 0x40de08d81bea06b 0x4640b650398bba) (w 0x66c0cc88f8a077 0x40261059008a07b 0x404a81fc26106f9 0x277a820c9bd0b9e)) (q (w 0xe8c6ab4b6596ca 0x2c20682489aaf 0x1d7409a50438826 0xe641948f188ebb) (w 0x411e19b8392a08b 0x31ca824c4651b21 0xc546c5504b85ca 0x1eb63d6836a9b17))))) (q (q (q (q (w 0x70a826c06d01c5 0x120c45d5035a06a 0x7e443d504f915e 0x4e43fb505183ee) (w 0x3f5e2768fd6a0a7 0x41561d686f10e2d 0x1c32767c2311d9d 0x5ba82bc3890b2a)) (q (w 0x18e282cc5590ac2 0x2940ee505b8872 0x1a5c4cd505d827a 0xe244cf505f9332) (w 0x16544585061927e 0x4c41350639182 0x300a832c00f0012 0x46c0b84c03832a))) (q (q (w 0x13b451050678b52 0x4c41250698b26 0x22ba835c00f0012 0x7dc738506d83ee) (w 0x23fc4b88ab6a0df 0x1fc07350719362 0x65442a507385aa 0x1b2c1558e2aa0eb)) (q (w 0x41e62e789b6a0ef 0x1d0a83dc12106d1 0x40fc0ba507d831e 0x41f60c6907ca07f) (w 0x1c523d8c7b10729 0x9e461c507f8de2 0x3dc7914c39863e 0x15d2791c5750ae2)))) (q (q (q (w 0x2ff277bc5731dee 0x24c0468ef7039e 0x3bde43987ff0b2a 0x2f5c30281cd204d) (w 0x205c57d8ef70b9a 0x3bde2ca8a171816 0x312a813c1eb1155 0xaac3654c4b84f2)) (q (w 0x62424485baa103 0x421614d8f40a107 0x421e4688f8f1119 0x277a844c30d1e35) (w 0x7bc43d508b84f2 0x3cac46f508d83d6 0x23046d989bc9e57 0x5ec598508f93be))) (q (q (w 0x424e46088e32123 0x425606f80db098d 0x3c6284bc27913b5 0x21f2687c1471a1e) (w 0x22326ddd08d1b76 0x2fca84cc99b05ce 0x7bc446509b83d6 0x218c5c8509d91a2)) (q (w 0x17447c7887aa13f 0x428652290130ee2 0x3ba84dc1212135 0x15143d450a383de) (w 0x23cc65e873301e2 0x2ab457d8ad9035a 0x7a40be876d0ece 0x2402078c3d5010e)))))) (q (q (q (q (w 0x5f6009800f0012 0x27520d6c9c920d5 0x62c4de41e98872 0x5f64d9817c8a8b) (w 0x23023b3c8951eb5 0x176c45748f38bb6 0x41ae04381d6997b 0x6b2852c5db1179)) (q (w 0x234a853c30b062e 0x39827c6c88f1f1a 0xe7454f50a98622 0x26440458890a157) (w 0x42b417382bea15b 0x3a72856c9b91122 0x417c39a50af8cd2 0x42ce38f8962a163))) (q (q (w 0xfe25b8cb71018d 0xf7470a50b58616 0x2c8c3ff8a4aa16f 0x292e51084e910e6) (w 0x42e61ef83dd02f9 0x2d7285dd0131371 0x403c83c89b905ce 0x38146464b5d8b9e)) (q (w 0xf7c4584e059c02 0x268c186804b07f6 0x23ee47e88fb12da 0x37524b6c55b0b09) (w 0x268e1be858b006e 0x290285ec4f11441 0x42fe04384ff05ce 0x181a85ac3df2169)))) (q (q (w 0x312c44c4b5d96ba 0x1d440eb80871122 0x2d765ae8823147a 0x1782860c8c70b11) (w 0x395c5eb50c3897a 0x21c0c58890a18b 0x2c52863c1d703a6 0x3402864c5db02f6)) (q (w 0x424c4ef50cb87be 0x43360cd85c6a127 0xd2476a86631659 0x13cc44e4b2d8742) (w 0x421c4c84ed5933a 0x210f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(34,7822338328240803946633),(37,30225580685782134242402333),(45,66497856824778177679360139),(62,58337349292467098156687504),(98,927837191354318991),(99,1026919683100868776),(119,409871548703563798),(120,2434116960910483817123252812333073),(127,995414277858197640),(129,116560246309013),(139,136904768495797),(142,7969952807730373902472),(153,14362787926),(190,981883686357368922),(208,119857371906203),(209,125903880405126),(214,1080962878159519856),(215,208914994651196),(244,8855473044873370263623),(254,80273610948643),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(263,17780493412830554714572116175968657442),(264,14362869846),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(275,107214464712872),(283,10847144912192706764806),(292,8523413684433464967302),(293,1035923583082487942),(294,1035927981128999046),(295,1035927981531652230),(303,128655277023401),(318,2150183021712667094620374800023562),(322,128654538801323),(323,128654404575370),(324,128654538793098),(327,16616688737389691836617105506075492358),(330,212523165492200682788326650029407069528578917757329434),(346,3468397749160768700447),(358,792729752825872427),(397,8855306451275415355536),(402,1378131176279400466),(403,828762948898046099),(405,9003105606938620502163),(407,100067639189650),(408,133052988022930),(409,133053122240658),(415,6715331001493094449206),(417,7707612787641750145155759992275010),(418,127243722429311588778786836),(441,777456570030575202079691063336),(442,6973698022811108556944),(457,74957828291419568188260392),(482,481936841202090031),(491,15089887047995372142626),(493,1441187618644819997),(507,69823878667341090608521391),(513,80273610948675),(525,14794739153262386675778),(537,297137346941367964621597106216),(541,103375480398456633684475911),(543,12027664488512367419398),(544,6937391252185562137352696987500616),(554,73450914556265487358607560),(555,1035941177416278150),(556,69521130771167260737863874),(566,70428415467721786926940354),(570,9187577558973266985127),(572,1049431081818857606),(581,12175256455500821782538),(582,12175328513094859710474),(583,6775141880085588885621298107613254),(589,1058466322915647630),(592,1053962173263995018),(593,1053962173398212746),(600,1085473625216540847),(605,11677712430),(617,100949253964441708053258310),(643,1085496166949920910),(649,959381633421082768),(650,131955422773392),(651,6789226075725338370219),(652,8855432564711244300430),(656,1522263958689046546),(657,1522266157712302098),(667,981902380739747986),(668,1089988771796639890),(669,1089990970819895442),(674,1117012562408628251),(677,873792346357121158),(679,981890277789138976),(690,9003002018649834406045),(692,1026942225236975816),(705,8412683686993852940435),(712,122408203798455938494070850),(719,9187505488733838868674),(721,9187573052624927908041),(725,136904701452471),(735,1053963822531436699),(754,14832844956),(755,12987016786332369551377),(764,10551929453568162258958),(775,23757373539),(776,23757406307),(778,871584748658485019619166445600),(779,16242229475),(780,16242262243),(789,16711983320),(797,1085496168627699915),(799,128106460790951),(804,1044962121573064870),(814,2271889873848535090615370251567138),(815,2434149150677748454006948261855266),(816,72846193342493847952310448),(818,1085494517279621265),(820,103916131229862),(821,1121523315305357481),(826,1080992019110232232),(827,1117020816129196200),(828,1117024664621220008),(838,15906463915),(840,936862533691949198),(850,2271899778577775211286597128749090),(852,8892267487368790024334),(854,131957302051020),(855,131957302050988),(856,130307833176236),(866,8892398111550401233038),(867,70428415436174596618125454),(877,16443400371),(886,1675405039931916340),(889,8966135550450710519986),(891,136355885498580),(892,616567288431679170616388649127),(893,136355885252788),(896,940945655496914586780666634288),(905,6774904233074746505169469876854798),(923,3473502),(924,14351864145614343323654),(925,8486466158039661658246),(926,14499438098204019736582),(927,14647012050793696149510),(928,14315123789751604543522),(929,14942159955973048975366),(930,15089733908562725388294),(931,15089887040847405711394),(932,229260858310682),(933,3449143),(934,4169446089803314757649),(935,51683221176352),(936,3547451),(937,32644465531862044113453116),(938,3186959),(941,15054173526042819813421),(942,14462634693044599930886),(944,3186971),(947,810742502202146832),(948,3514653),(949,3383583),(952,3514655),(953,2351198),(957,3318049),(958,14499591230488700059682),(959,14647165183078376472610),(960,14794739135668052885538),(961,297135835857889432578000748610),(962,3539038),(963,96217939001483),(964,411078048925814595148352666896638757109794),(967,1040450275608092807),(968,3383599),(970,95),(971,2482270),(972,232756908816962640674497576974),(973,3547439),(975,2028399432408039214169089823227920),(978,30225137972940911122120722),(980,4427745545029807398930),(981,3187043),(982,16624574905800796888285198),(983,3547447),(984,297135834935421606908995633186),(987,3383611),(988,8523269561548874842287),(989,3984978645767348936730),(991,3121467),(992,80273610948709),(997,3547457),(998,423369154989801494),(999,13097638698481107927106),(1000,3187015),(1001,3285347),(1002,14942313105852063088706),(1003,15052993570294320398402),(1004,3318091),(1006,262473514573395310948597170186),(1007,12212194965348715659298),(1008,3318099),(1010,3023183),(1011,2842959),(1013,3481935),(1014,3514703),(1017,3187027),(1019,711649014735487006),(1020,12507189738243388162054),(1021,614091105900292577526392905928),(1022,113812742193227),(1023,3449175),(1024,3514711),(1027,1053939081573400742),(1028,2842945),(1029,2842911),(1030,133606837706953),(1031,2454461274167221018898747011489826),(1032,3514715),(1034,1035908187906162790),(1037,7379494858986439647366),(1039,3023201),(1040,133050705985670),(1042,1080944184179867760),(1043,702641815480746012),(1046,3449191),(1047,3481959),(1048,1040445326933483655),(1049,2434166482744992868098160277864488),(1050,1085495067438227601),(1051,3984978645766543630350),(1052,3481963),(1053,2974031),(1054,1085494518957662409),(1055,2271899778577775247328590166507564),(1056,1116972981198831736),(1058,117570471175457090184601610),(1059,7084261359569871495198),(1060,103915594293390),(1061,1657386792527913033),(1066,1053922586415644778),(1068,3449209),(1069,10551929453568162258970),(1070,3947873474142919671822),(1071,15705358563),(1072,136355079839911),(1074,1630361895557480459),(1075,4169378540207890579470),(1078,51683221241936),(1079,3383631),(1080,1058459725644046478),(1081,3440734),(1082,3394610777812726177814),(1083,396364600662482975),(1084,64685206127272410331078795),(1088,114363102478407),(1089,130305081344173),(1106,100949254004974105169363023),(1107,1040450275608486035),(1122,1040449725315375251),(1123,74962256293719262833090758),(1138,136904701575337),(1139,1121528812326559913),(1141,819735405792378934),(1143,864771402066083904),(1145,136349911810141),(1146,69521204589668203077296278),(1148,927821796849270862),(1149,40047334286576244522141490011011547167),(1150,963869287847886934),(1152,981864992377716826),(1154,1504264403250921486),(1155,64080595611984007657504902),(1157,2454431560583041301546289728946210),(1159,69520060747405050101547142),(1161,1035943925054292115),(1163,2629726),(1165,508965588073840688),(1168,1067467474789310662),(1169,36574175430889938740510752),(1170,8412683683694915371167),(1171,7896030705301886910550),(1172,968391031765778567),(1173,136354006221005),(1174,87421711704206),(1175,1117020815256895700),(1176,100615985512595),(1184,122406174417886809864421391),(1206,1103500120501665942),(1212,103916064104594),(1223,828762948696719399),(1233,69521167673662056447795350),(1234,53175488755619836656162701969130324000),(1235,2028473713041858084581718307913759),(1267,1094495120471548102),(1268,864786795631353905),(1269,1504246261309063238),(1270,12322934004626561294410),(1271,196819561537603),(1272,196819561537571),(1273,1026942225639678146),(1274,1414189110893363247),(1275,113812742332555),(1276,11142049619144025038865),(1277,2629919),(1278,132504104698029),(1279,11437373169657520209951),(1280,1288079523354763286),(1281,86447346669378134168051734),(1282,6420237140058287759494),(1283,9187564043225576104141),(1284,1058459725644292241),(1285,119857237680263),(1286,1026940026482163906),(1287,1585315452715278367),(1288,13872496542763753201752),(1289,1035947767907999771),(1290,2892063),(1291,3383390),(1292,6494033123002691993736),(1293,544999332895195192),(1294,50033148035103),(1295,2891870),(1296,51682952740896),(1297,2892091),(1298,1080990364070625361),(1299,1080950781651853342),(1300,100615380738099),(1301,74962256293719262832951494),(1302,972895730972352647),(1303,8523422700980246069390),(1304,68916778559838786648817806),(1305,1116999922856960055),(1306,3022942),(1307,8412670175645416308881),(1308,133603012305043),(1309,68916594069877852527411339),(1310,3547423),(1311,11142297321521979711530),(1312,4169446089802174029838),(1313,1080983767806247005),(1314,3506270),(1315,27504833495356164219854862),(1316,1080949679992610877),(1317,62565379549307515298897942),(1318,101167351095319),(1319,1026938926232289415),(1320,113811735699591),(1321,1288079523354763278),(1322,1288079525569355790),(1323,73148498413213370851410054),(1324,1360145914559586318),(1325,91280319559469721832374286),(1326,111225640025567413313937456),(1327,7637848342013284106256),(1328,968374535870169230),(1329,11437526296992653131814),(1330,101167351906343),(1331,936862535705477259),(1332,7121258450306439741580),(1333,175926222979120),(1334,136355885252793),(1335,208915330334773),(1336,132506722082992),(1337,13577348635934796931113),(1338,118211527385238),(1339,72846267160992591470190726),(1340,101717040849042),(1341,292760366876983322),(1342,1121528814205984944),(1343,136904768676024),(1344,190769294295066),(1345,486440442171490333),(1346,130873009199294453656182826),(1347,14429708430),(1348,14429708442),(1349,8634058129426230091926),(1350,87421509877814),(1351,113811198828698),(1352,963850593868234838),(1353,936862535235256395),(1354,824251650608889992),(1355,3514721),(1356,2892097),(1357,409871550918295584),(1358,2744414),(1359,132504104665257),(1360,28413151322158912619364374),(1361,3121473),(1362,4464621029226762076208),(1363,3383643),(1364,2892123),(1365,51681073381402),(1366,3416379),(1367,157783945461786),(1368,1630427866859126826),(1369,103915929870492),(1370,106115221586076),(1371,2028448957264014187371642338213922),(1372,1040449725382910154),(1373,1040445877024710791),(1374,1049465169229701263),(1375,1040455773166624934),(1376,3481903),(1377,8486484158686758821927),(1378,25502253085),(1379,7896026205551691227270),(1380,3800452647788931833870),(1381,869295344067969160),(1382,136903694680169),(1383,792729753295634571),(1384,106115489980589),(1385,11437526291494759424041),(1386,1040432131183337622),(1387,1117010367546597430),(1388,3416445),(1389,136905573982392),(1390,10551947481161817915423),(1391,113810125045899),(1392,262466865186225991416331452422),(1393,14315123807345938333762),(1394,10671571091),(1395,409875948964806688),(1396,986407080079573139),(1397,7084265876919165763648),(1398,7932924192900087103622),(1399,788217356300238987),(1400,14430003350),(1401,932341340804694166),(1402,1085473625686343855),(1403,120410952949907),(1404,596757225045801650684908077250),(1405,3416411),(1406,11142702718605899153446),(1407,113261375897646),(1408,1044962120432017583),(1409,62871780463815627174445190),(1410,1035945575462789254),(1411,1040432130981970062),(1412,65894279435247594815783057),(1413,423374103127654432),(1414,15503745190),(1415,12885770304),(1416,13208413754460270542886),(1417,9187568546823726858409),(1418,4169446096399176540186),(1419,1080959577744744497),(1420,8080597228530393317516),(1421,232747236229651964539936358414),(1422,596757225119620152176533700742),(1423,14430150803),(1424,74962293209726508034556072),(1425,423355959239426062),(1426,16711983288),(1427,14351864145615215878150),(1428,8855414550312466382990),(1429,3481969),(1430,5050919227133181985890723310190760),(1431,1040445877024571527),(1432,1414189110020775962),(1433,11806208971939372072977),(1434,792727552393306248),(1435,8892384587557446713513),(1436,8080646800016091431062),(1437,64987400504012844940984455),(1438,87421711728787),(1439,65289669010057027776749704),(1440,103916265373852),(1441,1855549573910167608),(1442,30226318708694410943070226),(1443,113812742193233),(1444,1558297154224275485),(1445,130307833036972),(1446,16616688747293212372292601788047179791),(1447,2398346976349565222938),(1448,2028448957264014187361744988487686),(1449,2028404384168011861222355525255174),(1450,1360145914492403726),(1451,977373487780929670),(1452,936862532081139847),(1453,927827294809628700),(1454,326709956584899482454504014537262937399318),(1455,69823804979453883109982342),(1456,7121271973751182164124),(1457,1085473625417785500),(1458,1117021362126258219),(1459,1121523863249158325),(1460,2089335797133173826439968242941962),(1461,508965584919306266),(1462,8892357580805304344770),(1463,113810125013127),(1464,6789212565475876470904),(1465,1657386792259018769),(1466,1035929630799093894),(1467,12282224782),(1468,932341341543014539),(1469,1630362445917274159),(1470,3416427),(1471,7121204400513036157064),(1472,1085481323139809415),(1473,1062978720112394410),(1474,113810125013137),(1475,299616854756740847033538379810),(1476,7416487435123968778406),(1477,977398780709625990),(1478,1080943079768596527),(1479,1396207697464320022),(1480,1711429987989159996),(1481,14698414144),(1482,12885639232),(1483,1657386792460615728),(1484,8486326530506415587462),(1485,1040449725315760270),(1486,423364756406353958),(1487,114363102093451),(1488,105563585773629),(1489,8412710712439907877058),(1490,1085485721589465289),(1491,118211594494102),(1492,74962293209726508034818248),(1493,4665486586533020221603570274074774),(1494,932356186828955783),(1495,12765570287955625000989),(1496,1121529364297220297),(1497,75264635363109006095352008),(1498,1121515066820534441),(1499,1914089222441615402),(1500,125908511481958),(1501,12953493680),(1502,106115221594291),(1503,2028404385074964498368057458114566),(1504,7121222421509420777611),(1505,8412692696942356586638),(1506,87421711687819),(1507,8117436682278578323596),(1508,8117544790661948219532),(1509,129206845071506),(1510,932353984919879819),(1511,1094495120471548054),(1512,1058466322915647686),(1513,14020647011086079066172),(1514,10670530575),(1515,51683221241888),(1516,423388948615282714),(1517,481935743771099215),(1518,6107578442),(1519,2028466290842674116885172300431366),(1520,127007620407462),(1521,73752592532275843088703636),(1522,1630365194696540234),(1523,1121528813870252208),(1524,2028466291749516060052333485178886),(1525,8892384613399460028624),(1526,2028404384168011861222356397809670),(1527,12282306695),(1528,3246987262537337356310),(1529,10551960966121103007766),(1530,1040449725517127830),(1531,190221619118106),(1532,62871780463815627778539664),(1533,3394610785512663023642),(1534,6107627552),(1535,936862535235395729),(1536,120407194837134),(1537,716158662482206859),(1538,1657386792527921231),(1539,12987052815128784871456),(1540,106115221495953),(1541,3407966),(1542,51682952347677),(1543,8634058125577939419334),(1544,1085496168627699916),(1545,63778922938460),(1546,828744804741554311),(1547,226507180834876),(1548,1067481766359851174),(1549,6826088023829811150988),(1550,3984911086825136062496),(1551,423388398120861725),(1552,124526997282158517112504352),(1553,2580574),(1554,51680402292762),(1555,118761685926023),(1556,1121530463204868279),(1557,114363102478471),(1558,123616354697178089397747746),(1559,12953452601),(1560,69521204589670402503540930),(1561,116009685147786),(1562,13577312604387052888111),(1563,8486331036855090659496),(1564,6604416315231301918751),(1565,9187573055923462799573),(1566,13355929156955451023407),(1567,70126220951341723301773506),(1568,1121530463808970968),(1569,936862535235461255),(1570,8929052894624254124201),(1571,1855534729697820704),(1572,9150404803113427607606),(1573,11585037213480861949983),(1574,1080992019110232231),(1575,109415461452963107158966287),(1576,1558296054712582175),(1577,118211594469559),(1578,990879339733221515),(1579,136905573966008),(1580,51681073446938),(1581,8006823759735298310284),(1582,869290946491195534),(1583,1040450275608510671),(1584,173180866756668),(1585,1121528814205984976),(1586,10551893412126692425745),(1587,1121530462130938039),(1588,106114483200145),(1589,2842718),(1590,119861331779735),(1591,579421832554398342737652990090),(1592,208914457788445),(1593,4464535439940503601184),(1594,27586992029122431126017288727831015972910527561738),(1595,990895282651758619),(1596,8412683685340961161351),(1597,299615645683329272013247643682),(1598,113810125045806),(1599,10603937822),(1600,17780452892580513814275791073520713762),(1601,1094475876803010707),(1602,75264524655623515829674192),(1603,75264524642037391272976416),(1604,13097638680886774136866),(1605,1040449725516931207),(1606,423355959239458838),(1607,12953452605),(1608,12952510513),(1609,63777983389756),(1610,12953550905),(1611,279806791112572900514021892156),(1612,1085481323206942862),(1613,614073271439935583372760580126),(1614,14020610977884839313457),(1615,15237433993832704917530),(1616,69521130771167260804972683),(1617,118761685827607),(1618,7158129430352400441490),(1619,136128068501605072126751667825461470355462),(1620,87421241925767),(1621,1085481323206942859),(1622,936862535705018507),(1623,10671472663),(1624,279807395206457740615961870370),(1625,936862535503962251),(1626,508965588745044048),(1627,1657386792460812367),(1628,118761685434451),(1629,15089733908563597942790),(1630,113260167405646),(1631,12953551031),(1632,12953550897),(1633,118211594018951),(1634,127006881923177),(1635,1441218405574549536),(1636,113810125045905),(1637,1932095923363184720),(1638,62128581705807),(1639,118761685926047),(1640,136354072559709),(1641,1049457472782540950),(1642,14020966698481915174944),(1643,117269494144196338226946082),(1644,856719797112265680849350508615),(1645,8929264583050610270409),(1646,122105197422654854925770786),(1647,936862535503929483),(1648,819754099772031030),(1649,132504104698001),(1650,1040450275608289415),(1651,8560181062990123810870),(1652,508958439301832736),(1653,132506990485680),(1654,12214681654),(1655,3763581694684496027666),(1656,118761685827767),(1657,1085495067505336465),(1658,792729752825897095),(1659,12322848430735546228806),(1660,67963555842068352477073370509482319890),(1661,846853144571350802404473471046),(1662,1085463728873414798),(1663,1058457524674879630),(1664,68915893012521213693763723),(1665,7674768884196946591880),(1666,118207567044679),(1667,8929052894624254140585),(1668,1715923141249400864),(1669,28413151358205853526589472),(1670,8560118009301034123409),(1671,65289927314005958895829128),(1672,9150666051479267508390),(1673,136355885252797),(1674,1040450275608019079),(1675,1855518784363036704),(1676,828762947421692051),(1677,51681408974880),(1678,14020070482157679116345),(1679,517282369294109227816516188389196844990498),(1680,202317723664461),(1681,1085496168560591049),(1682,118761684885527),(1683,1058460275534053515),(1684,8412710713539151020189),(1685,132504104665233),(1686,1094493471136465043),(1687,3724368744495445259213762556098501381221564482),(1688,896308694488260742),(1689,1121502422705299632),(1690,10671570959),(1691,8560329705972183711912),(1692,1089971726278901906),(1693,14020646993487718981692),(1694,1441253589946597408),(1695,28413151371729298134745119),(1696,136905574121529),(1697,616566985757421333402327842989),(1698,193519885656144),(1699,1121521666105114818),(1700,16711688368),(1701,136904768684225),(1702,175926222979104),(1703,175926222913568),(1704,114852122250939376490389536),(1705,1612416766616059942),(1706,1121529912375042229),(1707,972878136168595601),(1708,12766061181414520012826),(1709,1085463729074946190),(1710,10671538203),(1711,12214550582),(1712,1085496168560664777),(1713,932356186829086859),(1714,136905573990583),(1715,1044962122311327951),(1716,1058460275534569670),(1717,118208171581587),(1718,981904030141407378),(1719,2271877479334687806636249575604240),(1720,932356186828841099),(1721,1121523865060548665),(1722,1121523865061097589),(1723,69521204585161304848138388),(1724,8486322025257252274310),(1725,1053938531213361290),(1726,423388948615217181),(1727,131955220938833),(1728,8523364151436311453843),(1729,1094493471136735379),(1730,1085463728604979342),(1731,123616834470152191827386402),(1732,3506207),(1733,1085494517682217105),(1734,284358893970282417376535748159319813009581750503202850),(1735,136902151209143),(1736,36272091504896278249619508),(1737,1044962122311000233),(1738,1026942225639629000),(1739,616566985978854322080776290498),(1740,1085496716772638891),(1741,1094503366003351690),(1742,936862535235526815),(1743,70730204160228680669446282),(1744,12953452713),(1745,12953551029),(1746,106115221594269),(1747,7121294492848293650486),(1748,990895282651816076),(1749,1049465169229701254),(1750,940940819793613608618845503568),(1751,972895727683551367),(1752,1085497266528559277),(1753,1414189112973713437),(1754,62871780391747587306209334),(1755,106115288629302),(1756,69823878752919380542677186),(1757,86871888756769),(1758,7933036814230610911367),(1759,968388282986668167),(1760,7969961822627082592394),(1761,9150670557827942441133),(1762,29922832695026112912244742),(1763,1950085030084952078),(1764,8929210533806894891142),(1765,986406526565638286),(1766,873796744135131270),(1767,38884584370724171464149310769110007942),(1768,1053938531213467790),(1769,1711431637256339501),(1770,8486470663288824971398),(1771,1040432681274695830),(1772,869295895233265820),(1773,9150634525731381903510),(1774,7158124910807975280774),(1775,113812541137055),(1776,73148498413213370851410063),(1777,127008760782983),(1778,972895729025728659),(1779,133057013751825),(1780,1441187618040840209),(1781,824246153117778006),(1782,113808983597131),(1783,7158165463547197513866),(1784,1121528813870399654),(1785,172627016982570),(1786,1049465171377447046),(1787,1035947225669755014),(1788,87421711663243),(1789,927828394320977935),(1790,100949106390486919353589774),(1791,13577312602188029493265),(1792,3468343696068628963350),(1793,105563720646689),(1794,510079054511258966313863995414),(1795,1585318751786762269),(1796,1585329197416046624),(1797,111228776327857510518947887),(1798,1360113478899441702),(1799,51681408991274),(1800,7600923336362504347663),(1801,1089968428347293712),(1802,133052987965608),(1803,69521647212432485109850214),(1804,8633927503594411835530),(1805,8412526042313250930856),(1806,11745353863),(1807,14698143891),(1808,810742502202261534),(1809,864790096045736000),(1810,100617260753031),(1811,7084337941660231131200),(1812,130307833077932),(1813,1085496168627437740),(1814,72844938756707060769087634),(1815,1040445325658169479),(1816,8523413693231168536710),(1817,100616455315603),(1818,1094503917571063974),(1819,8486466149785069477952),(1820,13577348635934797389872),(1821,995415378779332754),(1822,972888030498160775),(1823,65894427117316265315844242),(1824,788217356300238983),(1825,70728986530987583386935438),(1826,508958441113649169),(1827,69520060742900351029821599),(1828,27381252195),(1829,30831298194872739230449698),(1830,73450730012249808406995078),(1831,788217355763310608),(1832,7932924197847889428614),(1833,968374537145409671),(1834,7932924197847889485967),(1835,14631010397),(1836,2028466291749516073564784185065478),(1837,936845490858893454),(1838,828759649557856404),(1839,91819892392071),(1840,136902151110825),(1841,1053929181807484958),(1842,1040428282691043463),(1843,1040455770549117063),(1844,6457072074813548388382),(1845,96768768532615),(1846,8892141388779454971934),(1847,932325396946477086),(1848,423374102322216989),(1849,8892141388778314014750),(1850,972888030498160785),(1851,114905274089504),(1852,8043492043707663343646),(1853,104576031423286146071388186),(1854,8892357580805304238225),(1855,12765628834750780792863),(1856,1630362445917470767),(1857,119857371389982),(1858,1121523315976298665),(1859,981896329801457810),(1860,1121502422369714342),(1861,118761685573767),(1862,614091105752709596294837280936),(1863,74962293182682366792278184),(1864,851277098341736614),(1865,1121523865061171383),(1866,1103483076057931942),(1867,6752183951195412414550),(1868,1855545176132223056),(1869,96768768655499),(1870,1089972277175812262),(1871,15771877406),(1872,614091105678746976315996758189),(1873,7121294485151041167390),(1874,8892199937224012447774),(1875,9187347845151808798750),(1876,128104850071694),(1877,532372856252041408883350126726),(1878,8634058125027780444298),(1879,409871550918295581),(1880,1121528814071316649),(1881,65289927187896372162642064),(1882,87421308977206),(1883,4464634545523806421080),(1884,8892199938323725557814),(1885,1080977172481056822),(1886,7121262966551994310710),(1887,972878686729773192),(1888,9187397389696116170888),(1889,10671497351),(1890,1425454),(1891,1582191371073917348503010435743750),(1892,8929048386624566739079),(1893,614091106010991057464523587752),(1894,4929100957977402469016370397888576),(1895,108202698242195238399959087),(1896,27381284963),(1897,599232499037977971053705937064),(1898,133054732566609),(1899,16175112368),(1900,15705333939),(1901,69521204589668203077222534),(1902,1094501715057696903),(1903,101167351849095),(1904,4169446096401324277792),(1905,133603548414016),(1906,100615985537171),(1907,75264635363083714307678375),(1908,601696894284332867983982583872),(1909,4746653365566915461945481910894726),(1910,7158129430351393734795),(1911,101167351980179),(1912,936862535235526801),(1913,12282224794),(1914,1085481323139948679),(1915,20106662772052449671260007542577946639),(1916,58639691477383589835980938),(1917,58639654547857848767987850),(1918,7637740263321761865758),(1919,7121271967152904314910),(1920,1053967119656853683),(1921,51680335159311),(1922,1117025763930808425),(1923,4624869764775942602002249773301894),(1924,8412584591307564245134),(1925,1116991675178483832),(1926,1855545176064917552),(1927,8671005660219421343883),(1928,7195054434899507363926),(1929,104576031423285595711594522),(1930,13355924648408021327914),(1931,74961997935707891241967775),(1932,118209849516210),(1933,124806650757288),(1934,74962256293718160435437736),(1935,564559297457987292910505246854),(1936,1117012564825276509),(1937,465521898161861758626222792861621575303174),(1938,896317493198766215),(1939,18777373889419200718953653516160606242),(1940,136903225057464),(1941,8855148803289835233310),(1942,968375087236792467),(1943,1040432681274720431),(1944,616567288468406001388272124073),(1945,7600770183740147687454),(1946,133601266843678),(1947,10604068894),(1948,9187577554575019221164),(1949,8523364137141049614495),(1950,1121521114201645228),(1951,1053941280395296874),(1952,1026919682631098536),(1953,927840490828922958),(1954,8486430115490425069607),(1955,101167352037511),(1956,119857236664347),(1957,86446239585475344420036622),(1958,75264524642109965081100456),(1959,38884340828268089574222861235298492430),(1960,72846193301957052722593937),(1961,32342160285471891928637462),(1962,8892141388229699272872),(1963,1053942371987087403),(1964,86871888322587),(1965,8412526040113757683728),(1966,1035926881885814886),(1967,73148498458254866898075816),(1968,32342123198311368346558481),(1969,1085495067438088337),(1970,119859854950555),(1971,826975079550868842794516340767),(1972,11437373169657520111647),(1973,106115489988665),(1974,136355885293753),(1975,87421510344839),(1976,11806425149670160719904),(1977,1396146123604934675),(1978,8855301942176215605295),(1979,91282533493058971835424782),(1980,11806970155047147995184),(1981,1630365194696540207),(1982,106115489980561),(1983,11806208971938969419793),(1984,1085463728873529489),(1985,106115489964177),(1986,4169446097500835807249),(1987,28413151371721600210911258),(1988,1067467472507117710),(1989,846763051944345693),(1990,5801299032739074844463298571927578),(1991,86441664500185250148900881),(1992,616566985757421325704538464401),(1993,1824012830908153922),(1994,13209463089325224550438),(1995,64683398121143515860746326),(1996,2434178864563237361124119297794082),(1997,14020034461606460489761),(1998,1837523629790265410),(1999,127005942538375),(2000,27112816739),(2001,299616854350871959857212489762),(2002,747804643539490373091471999016),(2003,10671595667),(2004,114363102445583),(2005,1040445877024596103),(2006,96217939001489),(2007,1058442681200525451),(2008,1121528813870096557),(2009,932341341542989959),(2010,508965588342390826),(2011,12987016786332570877969),(2012,932341891634380939),(2013,8523413693231168536719),(2014,8634008567837344481415),(2015,932345739992227975),(2016,164713282846423644983823088130838208200736),(2017,986402681496125579),(2018,986402681496150155),(2019,247607957162471253891663323170),(2020,1121530463808970936),(2021,963856087935868955),(2022,75264524655624065786445995),(2023,35738154893343),(2024,175933739245624),(2025,432),(2026,4362534943),(2027,12987052815129657335881),(2028,981897974504890385),(2029,508958441114034208),(2030,423388947809566737),(2031,413),(2032,321),(2033,35738154893344),(2034,4362534944),(2035,7708172336237054321208571025776666),(2036,7896075762190894997590),(2037,1121528812259319953),(2038,1121529912375124149),(2039,96768768655375),(2040,12953493661),(2041,134702859387036),(2042,62124554690577),(2043,136902151151773),(2044,12415672351),(2045,1121528813869506649),(2046,788225053955334286),(2047,86441664446142054620454934),(2048,824254950418817166),(2049,4169387534761486311456),(2050,28413151371728745157353498),(2051,792356585258722879859044245536),(2052,7158165463545855164550),(2053,7600923328665922953231),(2054,62266763971508573785415695),(2055,119856431865872),(2056,123617129618057371784257570),(2057,3468402267056731586591),(2058,423388394899628054),(2059,981897978934050843),(2060,8929264564356697718953),(2061,6937420960328505773297446674899017),(2062,206716307021912),(2063,6491118844266153468700924303376398),(2064,1121528813870317752),(2065,8043744286519219970071),(2066,15571148995),(2067,864776894657339423),(2068,423388397919535130),(2069,792726452881703052),(2070,119857371897991),(2071,8892262983769162653838),(2072,8117490716677812420753),(2073,65289373785574159600976006),(2074,4787193425973211725245748421566604),(2075,990909026547220620),(2076,986405426919850124),(2077,828761847775805576),(2078,8080601732130087682126),(2079,972878686864089238),(2080,74961444137006784365985823),(2081,127006680727726),(2082,133605092679861),(2083,74957828291419568121151528),(2084,297140974382909596262176669748),(2085,36574175430877293685628960),(2086,7674552679528794251400),(2087,8634004053787322966044),(2088,85771571175457),(2089,6752219982741210447902),(2090,136905506881717),(2091,13872496536164938293303),(2092,121510330286216),(2093,13208332681419566997542),(2094,87421510361223),(2095,1080992567254687822),(2096,9150512902143969075257),(2097,1117010365801766940),(2098,8412526040113757782044),(2099,1121513417552928918),(2100,423386199030833184),(2101,86441664302018620140208145),(2102,927827290380312609),(2103,51681408974877),(2104,539769061058762446553242501160),(2105,936828446481719311),(2106,70728027219221609805037674),(2107,1085496168627544240),(2108,128657491050589),(2109,1396198901371297830),(2110,14942272563556993163270),(2111,1121529913448792245),(2112,1085495066230128813),(2113,104576031423285595711201291),(2114,1026919682966642856),(2115,5801308950767015696899493224374304),(2116,8892353066758370107560),(2117,1117021358501781547),(2118,85771570913311),(2119,94909827478771120194125871),(2120,1414189110020792349),(2121,94909827478738134845292591),(2122,71334740848004539675189385),(2123,1080992560945946667),(2124,8855364976073895190575),(2125,1288112512864346141),(2126,927828394321231905),(2127,1855545176065015868),(2128,386280817054942533674212786207),(2129,409871548636381201),(2130,131951865233501),(2131,7121253957702868148336),(2132,136902151053457),(2133,132504104657065),(2134,747788327321254800621033611302),(2135,1089975026022015142),(2136,114856808354500720858873916),(2137,133603548545088),(2138,869295894763380881),(2139,8929093430318898413725),(2140,8043649714780571410522),(2141,594277109446645590700887113759),(2142,508958440845598752),(2143,508965584919322641),(2144,614090803558148201128545271958),(2145,121510666338513),(2146,981870486982688800),(2147,708167594241492171966315225110),(2148,508965584919322653),(2149,8412584596254762442891),(2150,8117553796212875042955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400305,get4 s2400305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db2867c2791739 0x2ee45fc85890aa2 0x2bc43168bf5089a 0x273c02588c097f3) (w 0x26e2868c98b1232 0x403c27f808714a6 0x1dcc50f86070c16 0x11345dc90c08ee7)) (q (w 0x277c85f89e2943f 0x18b450f50c1913e 0x406610e9018943f 0x190a869cbfd02f9) (w 0x87479850d58c4e 0x11342c44f31873a 0x89c0048f1ea1af 0x285c5a14f1f801e))) (q (q (w 0x43660c589909687 0x436e0eb81d30132 0x28c286ec64f1685 0x11345cd8a31881e) (w 0x285c3938e98a1bf 0x13c43278eb7199a 0xc4c3338e2a9d33 0xf7c0d650e18436)) (q (w 0xf7c79f50e39fe2 0x28f484d50e59fe2 0x181c18f882306f2 0x439445d85db0096) (w 0x426e4bf890d1386 0x2400982071d11 0xf7c0078227018e 0x363c84690e79fe2)))) (q (q (q (w 0x181c51183c2a1d3 0x42e413c85cf0316 0xff484d90c5078e 0x2d72511c7210e3e) (w 0x100418983110e42 0xdf41bb8121063e 0x288e38f8a23047e 0x423444a8ff11eb5)) (q (w 0x3e6c5cb4b5d83de 0x9e4542884d10d6 0xb541e390e521c6 0x2e727adc3fd0802) (w 0x22ec33482790452 0xc5c7ad4f9b87c6 0xff420082a316ba 0x226418f83c49eb7))) (q (q (w 0x3d6c11f831106ee 0xf1c16a82a31f36 0x7ac0f783fd0802 0xfe2511c71f1446) (w 0x12c45e4f5ba196 0x260e4c18911138e 0x278c4ef90c91181 0x292e5258e049f37)) (q (w 0x21ea702cfcb1f19 0x28c42734f8d8096 0x3852846c07f1463 0x426e7f883fd07be) (w 0xff27a5cdfb1e95 0x292c4d650c587be 0xd241bc8f190242 0x1004151909b07c6))))) (q (q (q (q (w 0x3fc470a4a4b87fa 0x100415188bf21c7 0x406452581eb07fa 0xd5c6c74a239446) (w 0x2c9487383fc9497 0xc9e09c8326a1d7 0xfea749c6631d25 0x3e3c16a876d0e92)) (q (w 0x62c13c81ef1ec2 0x22540638f188e93 0x173c80987491fd2 0x43941ef90b916ba) (w 0x16127b0cff107fa 0x3e3e0a38f190dc2 0x42862ca90a11379 0x26a444787491341))) (q (q (w 0x3d846dd8f8f2142 0x1c7c39090e11a56 0x1d26511858d1d26 0x3fa4759c1471d65) (w 0x3a741ef8f0b0b2a 0x3d862c68ff107fa 0x51c7a58bf906f9 0x428452289ad0ee2)) (q (w 0x40647b08dbb0562 0x2fe6695858d1d26 0x23044de817b01e1 0x1c8c5fc40f1913e) (w 0x343a5fcc7491446 0x20f42c280470a4a 0x424a292c14719ca 0x2ab45984c239846)))) (q (q (q (w 0x26a44588fcb0eda 0x149461185951c0a 0x1c94695909b1b76 0x1d2480c8bf90c32) (w 0x1496511858d1d26 0x438a3a4d0eb1ec1 0x1c7c80c8749216a 0x363c1518ff28e93)) (q (w 0x163438b8bf99a92 0xcc2611ca230e92 0x43c5e58047023a 0x3c64672858519b6) (w 0x3c42ca89ad028e 0x16341ae87231cae 0x227a08ed0190e92 0x23ce4f188f31c8a))) (q (q (w 0x308c38f811d1445 0x267c6938840823b 0x2f2e4d68e010b2a 0x35c5e581eb20c5) (w 0x91c0bb812101be 0x19a41aa83791e32 0xa8c1f183270692 0x1d242c683fd0802)) (q (w 0x5c42ab81028e93 0x40e0a38f190b0a 0x1c7c61187490239 0x42fc448411d9446) (w 0x395c80990bb136e 0x43ac5fc47498e42 0x288c2c6866b0e2e 0x223c85f89aa9797)))))) (q (q (q (q (q (w 0x8fc7594bf99352 0x16545fc814706fa 0x1e12611c58d2182 0xc4479f8279150a) (w 0xff420083c705aa 0x22c266dd0b51fe2 0x16544d489ab2192 0x308c66d81031f36)) (q (w 0x4742928a230b1a 0xb541fc411d9796 0x288e2c68bd68a4b 0xc345b8834d18ce) (w 0x43a472b8b2d1a66 0x1c8c79890eb186e 0xd3659286fd0e3e 0x1be659286f91d39))) (q (q (w 0x1c7c37c821d0635 0xd3608e82b1069a 0x439c1f18349186d 0x35246c783110616) (w 0x4741588b25069a 0x2cb63278b72869b 0x2dce20083132135 0xdf401b810f14ad)) (q (w 0x51c78c85890b0a 0x16342ca89ad1797 0x36ec72b80f117ae 0xd7438f872316e6) (w 0x3c608e834d0562 0x268e0a38bab1345 0x10025b9c0370495 0x2eae7f8831b1a0e)))) (q (q (q (w 0x2eac6dd87230ee5 0x1dce38f82b101e2 0x36ec702859511e5 0x1dcc2c68bcb1756) (w 0x3c438f8a450ee2 0x3c608e834d0562 0x1e0420d86a31095 0x1ba437583910f66)) (q (w 0x348442b8a111686 0xd3650b88430c9e 0x106e46081eb21a1 0x87410d831116c1) (w 0x1dce7698c368d47 0x3d7a3d9cff11812 0xac438f87b30d46 0x4392078c0f1023a))) (q (q (w 0xc7c1fe83c7078a 0x23ce34b8e388f67 0x30da5b0c8991136 0x2eae15887b38f66) (w 0x41aa5e5c3c51131 0x29143b88bcb03de 0xdf41bb8121063e 0xff420083c704ba)) (q (w 0xc443d94bab9756 0x38e23d9c2b10802 0xf1442183c70a4a 0x3cfc4e08697142e) (w 0xca45b880c7035a 0x14961588c37063e 0x3c408e87b31755 0x26fc02588b88f67))))) (q (q (q (q (w 0x1c5a5d5c90912f6 0x30dc2d389a30db6 0x23ee47d8bf89347 0x2f2c04387211e9d) (w 0x36ec1868d33078e 0x2dc44d188fb0e92 0xc7c19480f10dfa 0x1ecc6dd82b1186e)) (q (w 0x12c45b4749823a 0x31c30d890312ea 0x3a341fd404b863e 0xca40258223061a) (w 0x36ec1588c370e92 0x3e32025c11d0f66 0x2cb44f889ef1126 0x20b402589830c9e))) (q (q (w 0x434450b88731086 0x30dc18f8bab0e92 0x4743d98dbb0562 0x87410d8dd88097) (w 0x12e3d9804b07f7 0xff420082a30a49 0x1ecc02586a31a56 0x3d7a025c0f1023a)) (q (w 0x12c08e82b107f6 0x13fc5cb404b8f66 0x237c43e884d01e3 0xb547528311150a) (w 0xff420083c71d46 0x1c7c46e82791fe2 0x3d64555411d8096 0x22841ea872111aa)))) (q (q (q (w 0x1c7c46e8279023a 0x12e02588e10096 0x4761ea82791555 0x22ca025c39f0095) (w 0x304a1fdcbf31402 0x9a432245258d2e 0x22dc832461b847e 0x227427f90a48d47)) (q (w 0x22c23a4cbd71442 0x165444789ab1fea 0x176c5ad47498e92 0x186a3d9cbd71442) (w 0x13fc45e484d8dbe 0x2e444dc48fb90f6 0x25d60ca8ade9207 0x7940ca8edf2011))) (q (q (w 0x53c804498383c2 0x89a4c1cc831306 0x260c2008da50622 0x78a4d1d0b5178a) (w 0x37ba5d5c09f033e 0x3e225e5d009048e 0x1ab635786ad097e 0x7925f9c14f1951)) (q (w 0x35225fcce5502a6 0x11a611d0eb04ba 0x2aca61bc175207e 0x16b46c78d491846) (w 0x2bb420e8421186e 0xdf476f90090652 0x79402f8c8306f2 0x2b2a559c13f03c2))))))) (q (q (q (q (q (q (w 0xd2c20e9019008e 0x3b7c8048de10662 0x79402f8eef06f2 0x2ace559813f03c2) (w 0x320c4d187210349 0x17c77788209347 0x3b0c4d181e103ca 0x7840f2805f1566)) (q (w 0x268e02582b1027e 0x28ba559c71f10a9 0x42041ff4c238166 0x23145764c37861a) (w 0x692633c05f0186 0x14bc6614c8380be 0x24c60ce893099b7 0x7824fec3df13f9))) (q (q (w 0x319c0f24d07832a 0x268a633c15303c2 0x22c4cf49a3873e 0x2cc0f34d0f913e) (w 0x16fe25b85be9a67 0x3dd26d2c0bd1df9 0xc448534dd98562 0x37be0088f109bc3)) (q (w 0x37f2702c9c11c2d 0x17cc2694dfd8bee 0x2d262f48b4889a7 0x1f270bc5f52105) (w 0x17dc7b3407d8442 0x2c4e10e8b128bef 0x3eda603c5ed180d 0x3b5c5904e458bd2)))) (q (q (q (w 0x197e30f865e9643 0x3e8a41fc621107d 0x18843524e55840a 0xdd61a783748d4b) (w 0x2c72746c2031f8d 0x17bc5504b1d9dae 0x17c62f887128bdf 0x350a389c203177d)) (q (w 0x88c7c84aa18446 0x17ee2fd8e00977f 0x18526a1c21b1c85 0x546f745eb8bd6) (w 0x17b62f68fd68c2b 0x39522f9c5f31cf5 0x3b5c3304def8c46 0x2efe1878bbe8cc3))) (q (q (w 0x30e22f4c5e91925 0xe5c70a45f58bea 0x324e27984d49873 0x3852289c4250a25) (w 0xa847a04e018626 0x39561888e149c87 0x34d60bc8d3514b1 0x17c7778edf15d9)) (q (w 0x39ee0a981e103ca 0x2262749cf3311b5 0x3ace13c909705ce 0x327a769ceef1795) (w 0x3c145a14c9f82f2 0x3bf65958e389dbf 0x3c2a788c39d1c29 0xf741fc4f3187ba))))) (q (q (q (q (w 0x3d2e21c89b49e67 0x29cc537861d1c95 0x37f2725c6971ef6 0x13d45204f4f89ea) (w 0x4c1038e309ebf 0x3d861138009001e 0x38127b3cbfd1375 0x2c343dc4f7591e6)) (q (w 0x3b2c5904f8d8486 0xbe417f8c389d97 0xfdc1cb83fc9873 0xbfc78e86251e36) (w 0x36ec3a443f785f2 0xf8c1ba813f13ca 0xc1417c839f07fa 0x1d261cf840086eb))) (q (q (w 0x42dc1fe437586ea 0xbe417f83751872 0x10041ef8f109873 0xdd461c8bbb07fe) (w 0x38521bac9a31d8a 0x2d47874c3985fe 0x3b7e76f89e09e23 0x12ec1838bbb1ea9)) (q (w 0x3a8425d4f55a156 0x3d54111830d07fe 0xdda1bac9a306ea 0x26e2750c2430dbe) (w 0x1ee27c8cbfd0e42 0x3e6e1218b0d073e 0x3c8663887211e41 0xbe41ee8f751e7d)))) (q (q (q (w 0x10041fe82d505fe 0xbfc17c8f309eeb 0x2b42798c40107fa 0x3a6c70c4ad187be) (w 0x38661fb824307fe 0x14dc6b684252065 0xc9c71286e50e42 0xff41ab832906aa)) (q (w 0xe7c200830505fe 0x1cdc5958f749c4b 0x38940d68f0b07c6 0x10041fe82ff05f2) (w 0x1c7c70c885f073e 0x38961ba89a30976 0x2bd45b18e8f1d95 0x98c4034e8f860e))) (q (q (w 0x3dd67158ecb04c7 0xb447358edd06fd 0xf7c7ba4e6b8486 0x12ec1838af51d1e) (w 0xc1c7c64e8f8e3e 0x38941cf8e8f0976 0x24d21bac9a306ea 0x10346294e259346)) (q (w 0x3cfc47981ac9dbb 0xbe417f82d51c0a 0x328e2188ca291e7 0x381674e825d0ee5) (w 0x2152479ca3511e5 0x1a5c82f84e91f86 0x193c71c8dff0d82 0x194c3288ab6946b)))))) (q (q (q (q (q (w 0x278451a8b608ca3 0xc9c50b884313ae 0x90418282d511e6 0x51c1be8725058a) (w 0x28d61ba84011c4a 0x3c2c4718ff10835 0xc7c1628a87146a 0xbe40a38f1906fa)) (q (w 0xdd4712840105fe 0x4114479441b873e 0xdd44d184bb0802 0x9e454248f38836) (w 0x268c25d4a358976 0x23ce1cf88f2950b 0x28d255bcf211181 0x100479883c705aa))) (q (q (w 0x2e7251ac78507fa 0x12ec5b28f7b0c5e 0xffc16a82f90d7a 0xe5c1ce8f0b07be) (w 0x20e44318ab7146a 0x1a5c39b8a171656 0x23cc4ec89e313be 0xd2478c441b8836)) (q (w 0xff420082a307c6 0x2c444eb434986ea 0x1b0440786ba91e7 0x193c4f789f10e12) (w 0x13645888996946b 0x162423e843109ba 0x1fc11483710d26 0xffc16782cb0556)))) (q (q (q (w 0x268c25d82f90502 0x185c39b87eb105e 0x106c70a8edf0b1a 0xe041ce839706ea) (w 0x106c38f89e10692 0xe5e10e8c448693 0xf7c1ee8c391c09 0xe7c1a483fd0802)) (q (w 0x1c7c4f2841b0e3e 0xb9c7af43498836 0xe7417f87b88837 0x1a3c1fb82ca89bb) (w 0x2c3426e8f1d0c32 0xfde54283490486 0x3c741fb86131c31 0x2a141218b0d09ba))) (q (q (w 0x163465c43498692 0x22fc84889dc87ef 0x1b3c1558b4089bb 0x411b468f8802) (w 0x80c3be87a50f16 0x18743108e808003 0xa4c19c82510002 0x296462583c30582)) (q (w 0x2df4560800184f2 0x62c3b6876f155a 0xe5e1ce8396846f 0xe5c59088831ea9) (w 0xd2454283070562 0x149c4b686e4872f 0x376c3688a75085e 0x30641b8836d15e2))))) (q (q (q (q (w 0x3dd41ce8dc30d56 0xe5c38f8e8f10be 0xc1c76b82b106ea 0x36021b6c349150a) (w 0x3e6c1b643758a66 0xd261a48a85060e 0x4420780bf09cd 0x23721b6c00b081a)) (q (w 0x1d4263439794b6 0x23f42ca8f0a80eb 0x278c2ca89aa873b 0x1e2e17f84008edf) (w 0x17447048aa90be5 0x3d2446a48838302 0x8dc56e48fd9eb2 0xc441fc496d8132))) (q (q (w 0x2aa62088edc950b 0x28567228a1514a5 0x3cb255bc2391d35 0x2847d74b41865a) (w 0x2ba60a68ae896c3 0x92a5b2c4f11bf9 0x4034160426184c2 0x7e47274c398576)) (q (w 0x2dd47194c459c4e 0x31140f24b759dde 0x7c44704d81827e 0xf5c66e8b0a9c0b) (w 0x38665eb8f9d1f26 0x25fe486897f1961 0x2082712c1471d2d 0x3b940f081e500be)))) (q (q (q (w 0x33a40f888e1027e 0x2784172906f117e 0x3a3e1a484bb12ce 0x2c2a74ec0ab03c9) (w 0x1f5c1098d870796 0x27c475b854d0faa 0x40744eb864f13de 0xe3c1c684f709f6)) (q (w 0x28845eb8857105a 0x3b7650b88731dbe 0x22fc4708ee51b01 0x259c76e81f703e2) (w 0x6ba747c3491d1e 0x2782684c5cf1a12 0x1c0c6a64e8f9d1e 0xdfc0878d389dbb))) (q (q (w 0x21cc41688f29dbf 0x3b7c11485890862 0x8440a3858d0b0a 0x278474783490b2a) (w 0x29cc34b90b291e7 0x258439b834d1656 0x29ce4a9895d11da 0x3a3e1ae834919d2)) (q (w 0x38e436084fb170d 0x193c4f789f11d6e 0x21cc4168a171086 0x2dd45e288149d6f) (w 0x3c7645c889711b6 0x3ada790c0ad16ed 0x3c7475bd0dd071e 0x3a3c0fb81f903e2)))))))) (q (q (q (q (q (q (q (w 0xd741a48a7305ca 0x28c7874a738976 0x29ce53988f29d1f 0x1cdc34b82571df9) (w 0x25844b1834d21ba 0xd364a9895d11da 0xbac663872120e1 0x17642eb84fb05de)) (q (w 0x28845fe8d1b0f86 0x3ada77eca1717ae 0x3a7275bd0dd07da 0x225c46d8f0f827e) (w 0x3bf40fc81f11d6e 0xd74539871f069a 0x20921a6c34911e6 0x237c5ba8a73978a))) (q (q (w 0x7e40f888bd1136 0x39a75bcf9103ee 0x237a77ec0a100da 0x7e40f8889b1e1e) (w 0xd344b28eb71f22 0x1ce21a6c8f30692 0x16dc5718233031a 0x20bc4088d211622)) (q (w 0x1242e78a451656 0x23bc4ad864f0e6e 0x254c4ae88ed12c2 0x7c45528f1c9d6f) (w 0xb9430181f703f2 0x166425d8eb719d2 0x10c428d8d830b36 0x51c2c2852f0b12)))) (q (q (q (w 0xd342c685950422 0x32ca75bc34911e6 0x32d423e895709d2 0x193c2e78bdd17b6) (w 0x3c3e4b0895b12c6 0x1f5c1be8d871a79 0x2c44690861d0452 0x193c4f789f10c66)) (q (w 0x173c5c849f1998e 0x3c764da89d3079e 0x7c46c08cb511b9 0x3c7432789f10c06) (w 0x1f0c4218863105a 0x166c2cc8a1710e6 0x51c2c685890862 0x3c3c1a485950422))) (q (q (w 0x360c75b871f15da 0x51c2c2852f0a36 0xd342c685950422 0x18ca4f8c34911e6) (w 0x20b437f87350cfa 0x285c43985e910c6 0x173c38f89db17ba 0x25944ea89b9079e)) (q (w 0x146c297843113e2 0x8440a385850b12 0x23cc1a6858d0b2a 0xd244b3434d8692) (w 0x23ce6ef8ddc8cfb 0x414a493c147124d 0x40544da49f1827e 0x40544c84eb791b6))))) (q (q (q (q (w 0x3c760518d269e1f 0x842798c11502d9 0x3d562c685950b0a 0x232a7afc05f16ed) (w 0x37ac5764f91a04e 0x150c3ee4aed833a 0x290a6f5c5b90b6e 0x2b8a7cdc19d0326)) (q (w 0x1d7c09a4fa38eaa 0x294c00d80f70006 0x2fec4118a3d1402 0x27209ac18b0c0e) (w 0x38925fdc4fb1f46 0x249c74b4e258ace 0x7dc0f888a09f47 0x7c44b34f919f22))) (q (q (w 0x7c44684faf91c2 0x7c446d4fb792ae 0x3c4c4ab4fc392c2 0x5b2789c96312b6) (w 0x1fda5abc17116ae 0x2727e3c8ef03e2 0x1f5c3ac906909fa 0x6c09287450e7e)) (q (w 0x3f5e02180e29f97 0x25a27f4c71f13bd 0x278c49b834919d2 0xcdc7934ff3869a) (w 0x40a462c84fb0a7e 0x307c5a483f117ae 0xf342e8906f0302 0x29144088a170f86)))) (q (q (q (w 0xf3c2e78d509e4f 0x354650b88631a36 0x172c2b58fcb1441 0x294c80990290b76) (w 0x1e1c4718a030316 0xac44d7873b08fa 0x291440887710092 0x24644c589cf137a)) (q (w 0x194c1c9456b816a 0xe4e42184ff0d82 0x1cfc23e80f70b75 0x274036875900d6) (w 0x30941388393113e 0x48400d8379063e 0x238c501818b14a6 0x132405a856b14c2))) (q (q (w 0x1247f982b106ba 0x230452288110ee2 0x262c4e789bd1e4e 0x2c2c1e483cb1232) (w 0x285c3e183f50702 0xd344b489e313b2 0x172c32843938692 0x13c470486c10b9a)) (q (w 0xf2c1e48393133e 0x273c4c589191616 0x210c40b834912d2 0x26f44f189d9142e) (w 0xcd47854393869a 0xb3c3ac827f0efe 0x2464264809d2002 0x28402482b1139e)))))) (q (q (q (q (q (w 0x329c4f6456b913e 0x172c52287ed20d2 0x194650b88171c12 0x115c53a846f01c9) (w 0x163432882110b12 0x6c2b5899f217a 0x238c5018a530242 0x227c0508bc500da)) (q (w 0xb5417882eb05de 0x26f479388c10726 0x25a44e7898b1232 0x29143b88ff30692) (w 0x3961a689e313b2 0xe4e1a6872113c9 0xd2c0e240e581ca 0x194607b8b448ad7))) (q (q (w 0x26f44c589190269 0x1254610413591c6 0x110c2db842f154e 0x16142c4851b0a4e) (w 0x21d46f685ee9843 0x4d42c68c210242 0x62c024898d13a2 0x2fea09ac9bd11c6)) (q (w 0x2c45304bfb89fe 0x329e0a48af29843 0x146c088832d13c9 0x45439d847d0b76) (w 0x62c529812100fe 0x3fcc65388e31406 0x20443b880e51082 0x26f479388c1148a)))) (q (q (q (w 0x273c4f1834912d2 0x329e1a689191316 0x16bc5ef801b0aed 0x37f44f68e090b1e) (w 0x13c485e90690872 0x24644de8ca7133e 0x39442080ed139e 0x1fb450b8817135e)) (q (w 0x278c4ec8a451002 0x16da1c9c393069a 0x29144088bd707ee 0x1fcc29085ba87ef) (w 0x13ec5fd8ae300a2 0x27922d7ca451022 0x16bc510858d1b06 0x294c00d83f70b96))) (q (q (w 0x291480a90290ee2 0x159c07689cf1316 0x4422d7c18b029a 0x14cc5a08d8302d2) (w 0x27945efc14d065a 0xd3407288410726 0x323409083f681cb 0x13ec2c98a208727)) (q (w 0x4942e58b5097f7 0x238c50190130256 0x3c9c81488c1032a 0x273c4c58919137a) (w 0x29143b8804902f2 0xbbc8234ca797f6 0x41bc62c8fcf05d6 0x66c47188c1079a))))) (q (q (q (q (w 0x5e44d78ca7033e 0xfdc0a988e285df 0x39417781790726 0xd744f1834912d2) (w 0x134a177c34d137a 0x173c17747e78fce 0x28a2177c34d137a 0x32347e78c590242)) (q (w 0x23041e688e3194f 0x66c7fac34912d2 0x5e41a682ef033e 0x40144d742ef81ca) (w 0x30941e48324a00b 0x1e9c3a2804f1556 0x4ac2e587d50fae 0x238c501900514a6))) (q (q (w 0x2fec3b888c10326 0x26bc5228f272052 0x5e44e7898b1232 0x342a501c9bd01da) (w 0xe0446083cd0ba2 0x1b925fdcd190326 0xac42d74d0b9eda 0x13245fd88e31fe6)) (q (w 0x280c2c28dd50b1a 0x25a44f1835d137a 0x210408681050692 0x16be1a680e505de) (w 0x16bc0ce81991fe9 0x5e41a682ef1082 0x2f1442040e581ca 0x230444f88e31dca)))) (q (q (q (w 0x3940fb81f903e2 0x3961a4834d12d2 0x3b6a177c9171665 0xd3629d84250aa2) (w 0x33f22d7c06919bd 0xb5458e4a038142 0x245e4b3891707ea 0x294a599cef311a1)) (q (w 0x245477988e11dee 0x4074522877113ae 0x8442ca887310b2 0x295a5fdc4bb0692) (w 0x345fd8cdf828e 0x10f422e8be897f7 0x275c2ba8573122a 0xd361a68dd49a33))) (q (q (w 0x294a76dc00d19bd 0x29143b889151f96 0x23845eb85cd0b96 0x48457782b10092) (w 0x17344c3901d1a32 0x2f5c510880110b2 0x16540248a4510e6 0x3c9e77988dc9a33)) (q (w 0x22fa68ccd190421 0xde4198834b038a 0x2c2c1fa83c70702 0xb3c02e82d512ce) (w 0xd3405a85af09c6 0x17242e884e9028e 0x34640068bd71442 0x242a198ca170f86))))))) (q (q (q (q (q (q (w 0x13a419a874f0b9a 0xb3c13f85af1e82 0x3f3c1fa82d50526 0x81420588e10e0a) (w 0x21cc41686390c6e 0x2d42cc8a170f86 0x102e1c78f7e8697 0xf243aa8747013a)) (q (w 0x6c57187d70796 0x62c5299029194e 0x25ec4df88db1d6e 0x8e4216834b1212) (w 0x14ec21884c90452 0x16244b3834d1a72 0x16642cd81470b0a 0x1dc43e183310b1a))) (q (q (w 0x1240068a45142e 0xd2468c8c210562 0xe64007433197f6 0x138c36286928697) (w 0x14ee141849f016a 0x844362c59517f9 0x3c9a4bdc3490eab 0xfdc0c58b3317b6)) (q (w 0x3d543708b989667 0xd24198897b028e 0x11f46594bfb97fa 0x3d5428d8bdd1666) (w 0xd243a784e9028e 0x1b141088bfd0b9e 0xcc438f8bfb0692 0x2ade1818ab68663)))) (q (q (q (w 0x108c21584b91751 0x245a599cc0f09be 0x3b7c79688610702 0x3d542c48529021e) (w 0x38940a68bfd0b1a 0x394198834912f6 0x5365ef8e24821f 0xd24198810f0eaa)) (q (w 0x406a198c9bb021f 0xb7466e8e190fc2 0x2f5c68d85d7198e 0x285c3e185951442) (w 0x26c44b88a451002 0x117431b452991fe 0x23fc4b8890b20e2 0xba477e88908eab))) (q (q (w 0x13a474d82290eaa 0x28e4480491785aa 0xfc41c0838f122e 0x395c2ec85d7198e) (w 0x288468d87c3105a 0xf3c50b887317ae 0x165429484bb122f 0x14a64da895b0422)) (q (w 0xb741b982b30ea9 0x331c2eb83f105ae 0x1f0c4d883cf1a36 0x1d44439882d142e) (w 0x2f5c51084ad0f0a 0x26d41a4895b06ba 0x1c0c7c987328eab 0x346c66383f119ba))))) (q (q (q (q (w 0x285c43187c3079e 0x12ec3aa897b8b36 0x23fc4d8897112b6 0x29dc36647558692) (w 0x16246ed86950a4e 0x1c0c0a387311eaa 0x3f3c431858d05aa 0xf3c50b89171a36)) (q (w 0x53455b8c2111aa 0x26d419885290eaa 0xd24087895b1366 0x15cc4d6410f81ca) (w 0x261c48a8fc08663 0x245470c4917933a 0x24544bd4a39930e 0xcc24bdc9cb130e))) (q (q (w 0x244c52b8121028e 0x291440085c70a36 0x28e2198cbd70b92 0x2d0c3fd838f08b6) (w 0x331c31d864d0c4e 0x288480e84e90662 0x215c3e180e512ce 0x12ec0878723142e)) (q (w 0x2ba466f43318692 0xcc42c685950422 0x245a198c10f0692 0xa2c60c886109be) (w 0xe3c7ba86cf0da2 0xf3c68d83f105aa 0x407451084e90f86 0x1d1a2e3ca1710ae)))) (q (q (q (w 0x27747ce868704ea 0x1c9c22d8987122a 0x2d0c38387fb071e 0x11f431d864d0c4e) (w 0x13a4663901d0b8e 0x28843e1885716fa 0x259c50b8c0b17ae 0x39408783310e46)) (q (w 0x1a5459045c78692 0xf3c68d873105aa 0x218c3e18ab71dba 0x16345748e25142e) (w 0x259c2e385950422 0xd24072810f0662 0x11ac23781728663 0x1fee1e683c28b8f))) (q (q (w 0xcc2489ce3712ad 0x11ea087c10f0e42 0x137a022c673008a 0x51c2c2433196da) (w 0xd360a3834c8ce7 0x22ea48bc5db1155 0xf3c5558279181a 0x2e7a51ccbd7122e)) (q (w 0x280c51087b309d2 0x1940cd8a390976 0xa343d247b382f2 0x28e619b8257051b) (w 0x31645858aab07e2 0x215c48b901d079e 0x66450b8bd70f86 0xd743d9882101da)))))) (q (q (q (q (q (w 0x47445547b382f2 0x40a08ec97b12c6 0x259c65282d51a7a 0x285c3e1811d0976) (w 0x844554858d02f2 0x66c1a480650b2a 0xd242ca821115d2 0x3fe41bd41038b1a)) (q (w 0x82c10388ef0fee 0x2ba40818aed124e 0x16342ca82111552 0x3941a487250f66) (w 0x1b144dd4103821e 0x47676d83490422 0x84408e853b0699 0xd240068f670b2a))) (q (q (w 0x47607281030c2e 0xf041e1838f0519 0x208c3e5875107e2 0x342430386230dd6) (w 0x259c57383cf0b9e 0xd744dd80ed02f2 0x43c1a4811d1042 0x3d540868e24851b)) (q (w 0xa342ca8211124e 0x1c8c0878349023a 0x120c4cb41038206 0xa367ec8890823b) (w 0xd36033805f0e75 0x14a229dc5c71609 0xd24108859517fa 0x173c1fb45298206)))) (q (q (q (w 0x43c0bc814707ef 0x256a2e3c7550a52 0x51c1fb86179a36 0x19416782d50692) (w 0x43c0bc8e2500be 0x3cb21fbc5c70a52 0x4346c185c79a16 0x43c29483f70216)) (q (w 0x40c390885f0206 0x3eba081c1030e3e 0x17cc468410f9de6 0x43c08143f791ba) (w 0x7c4711410f8692 0x2082294ce031ce6 0x7dc45f47259ebe 0x40c392819312ce))) (q (q (w 0xd247d7810f0692 0x8b41c847258206 0x2d0c38386370682 0x129c2b78be90caa) (w 0x173c5fb86050b6e 0x2bec439882d102e 0x285c42b901d1816 0x4ac3a187b50b2a)) (q (w 0x3bdc0c581d9024a 0x254c476895b1196 0x1243c28a3d06ba 0x165450b8857203a) (w 0xe3c5a1422d8422 0x2aac07c890b0f4a 0x407413c83c50d3e 0xe461e78a1710ae))))) (q (q (q (q (w 0x20fc11982d71c19 0x234421c85ed1e46 0x12bc1c888dd1d1e 0x17a439a86eb0dd2) (w 0x205c7418605079e 0x21cc3ff8a1710c6 0x165402487850f36 0x7c446188cd11aa)) (q (w 0x1acc1ae8211045a 0x8b61a48fc31c06 0x11f428d8cab1ba9 0x8ce2e78bf70b6e) (w 0x2bec4ad88cb0316 0x1a7c63a43919816 0x3cd41e78279078a 0x17a439a818d0dd6))) (q (q (w 0x218c74183cf0466 0x2bec3c2879b142e 0x235c46a80491816 0xe4432ac1f1119a) (w 0xd747e3822d028e 0x3bcc7e18e0301ca 0x137a1c8c3490206 0x244c0c5850b1ab2)) (q (w 0x1d56218895b1196 0xc23e818f0b75 0x23443af850b09be 0x7c446a88c30262) (w 0x10c421e84390eaa 0x16542b88573080a 0x44428d85330422 0x3b41968139022a)))) (q (q (q (w 0x302c3ff8afb0722 0x380c7c88fc310e6 0xd241ae8ef30976 0xe46392810301ca) (w 0x10e426c84831565 0x1fac03f8e6f11f2 0x5c4f8873703ca 0x23bc40a890103f2)) (q (w 0x7247af8b751f46 0x8cc4ad44058692 0x19540a380e50692 0xd747e3822d028e) (w 0x2bec701817901ca 0xd240818fc31816 0xdec130816c845b 0x42c0828101121e))) (q (q (w 0xe4420284bb045a 0x209a116c1030e4a 0x3d7c477819703ee 0x19f2119c9311de6) (w 0x40c11682331c0a 0x8b611687210692 0x9860cd81991f8d 0x9fc02186771c55)) (q (w 0x2adc5018b61166a 0xdee1a48e030612 0x108c25e86770d99 0x1dc15581bf0bc2) (w 0x8e41cc8b0907c2 0x4441bf83790a5a 0x4e408a810f065a 0x3e44184837b1f8e))))))))) (q (q (q (q (q (q (q (q (w 0x40c1a48ef31c06 0x221a087c0e5045a 0xdee82888ab03ea 0x4140c981e50156) (w 0x3bb47e343919b02 0x2fdc253890a880b 0x2bec37586e90c0a 0x302c50d8b43102e)) (q (w 0x195614585cf142e 0x254c476895b1c46 0x230c32a8e208cfb 0x19f40f888d5119a) (w 0xde411c83810732 0x4140868f5506fe 0xc247b284050216 0x5e41c88e031f86))) (q (q (w 0x8b40818349021e 0x7c44af410f81ca 0x10c7a8439191b2 0x28459a903901ce) (w 0xc240088a0300da 0x14d41968110880b 0x3f1c09c81150e4a 0x380c11680e5080a)) (q (w 0x43c11983911f22 0x3e4413083490206 0xd24081810f0466 0x263a087c9e50207) (w 0x142c7e241118702 0x238c0f882b4845b 0x24dc1a489691de6 0x43c3908103137a)))) (q (q (q (w 0x7c405a81348467 0x280c44f413591c6 0x3e1c51e827118ca 0x62c2f984831026) (w 0x401409a899f1fd2 0x26f40c585cf2082 0xf3c47181f106ba 0x394081834912d2)) (q (w 0x2104119810f0e42 0xf0209acef30206 0x1f243de83f11452 0x53482089ae8467) (w 0x3bcc47181f1021e 0x341a4810312d2 0x9047de410f826a 0x53605e88f2826b))) (q (q (w 0x3a130c06309c9 0x1bca202cf09159e 0x103c26f45358652 0x10342c04655881a) (w 0x4fc1bf467d8822 0x1b22366c2070416 0x1b3a379c6270c52 0x435446347258d62)) (q (w 0x10742068a2a8eab 0x68e10681a30d9a 0x2afa3c2c0b31a4d 0x11344538dc1041a) (w 0x229e5fc8c668f67 0x298a463c08b0835 0x1a5c4bf48cd8462 0x23ce0a88ca891b3))))) (q (q (q (q (w 0x2752487c1411d39 0x34b2466c94d119a 0x4f45b749318296 0x81c10a8d10926f) (w 0x25fe80b83c292f7 0x3ac2466c8cd1265 0x3d34331864504ba 0x29e45de832e9267)) (q (w 0x154c2af86e4931f 0x280e25084e6935f 0x79a52bc1511b5d 0x29e60a88a778172) (w 0x25323f3c7e70be5 0x2aa64a588a9162a 0x2ace6e6820d135d 0x16dc481c903136d))) (q (q (w 0x2b3e3ca8ad915f6 0x1622574c7951935 0xdfa576c031005a 0x16142c486e110c2) (w 0x237454e84d28dc3 0x1e5438f88d511a2 0x2c8c0448890953b 0x237258ac795202a)) (q (w 0x2cd646a88d117b6 0x2c563ca8b151e1d 0x2d863ca818b0b6d 0x2a6a5bac1530dc1) (w 0x2ef64b1889909e6 0x1b3c16a861717b6 0x146c2a985e10986 0x185e642866f1862)))) (q (q (q (w 0x327a5efc5132185 0x333c3e181e10a36 0xf3c83083f10282 0x2644446895703f2) (w 0x24025fdc7950b92 0x2bb40ca885517b6 0x7940f0851b0a66 0x319638f8141199e)) (q (w 0x1a543e58fd10d9d 0xf3c2da87531026 0x327453547538f2a 0x319e1e787c310c6) (w 0x31945fd4c75942e 0x2fac2f285c916ea 0x23d25fdc71f0de6 0x2fec642866f0282))) (q (q (w 0x23d638f86f317d6 0x17247f88c651e85 0x1ac436783130bca 0x1c7c2f288f513fa) (w 0x255c8308c7491eb 0x31966328bfb8f2a 0x1c964fe83170e49 0x433a5bacb7518c9)) (q (w 0x31963ca89991e8a 0x24043a9c4830ea5 0x12ec63288ef10aa 0xe043678f8105aa) (w 0x2efc38b84c3050e 0x154c36b8bf90bc2 0x3214236851b0a66 0x23d45e2872516ea)))))) (q (q (q (q (q (w 0x1c7c2e486f317d6 0x23d63ca8a570bca 0x2f142c2814b1565 0x12f42f085130aa6) (w 0x23d62f28a5711ea 0x21bc5538cd909a5 0xe4a559c7950906 0x1e544c8818b0b92)) (q (w 0x3e3c1d386e096eb 0x2dd446846e1828e 0xe4e0c5839296eb 0x31963ca83cf1936) (w 0x1e5463283931195 0x31947ee889098cb 0x1e545224c658f2a 0x319263aca97148b))) (q (q (w 0x2fac2e48b750c2e 0x1e547018bdf0de6 0x1bcc5f588f50dc2 0x291a30bc71f17be) (w 0x3a9479f817d04f2 0x27f47f8831305aa 0x291e1838aff1bf6 0xc4c7f88b5d1d49)) (q (w 0x1ac43678a4718cb 0x23d42f2861713fa 0x2ba230bc71f17be 0x2f7e4658ae9879e) (w 0x3f5264dc7950725 0x250c4de895b0712 0x5f25efcbdf1936 0xeb47118f3f0ea6)))) (q (q (q (w 0x1b5c5df87170702 0x19c4236851b0aa6 0x2fac5ba8bdf190a 0x23d438f85c90de6) (w 0x1e542e48e770c2e 0x285c1c48c668ea7 0x1e5446588c911c6 0x62c63585f296eb)) (q (w 0x7c44b14bdf8f2a 0x32760f8895a9937 0x1c7c5ba8c9b17be 0x2d844ad4b759f6e) (w 0x1e4c3c88afb18ce 0x2bfc59a80991eee 0xe0436782d50612 0x1b5c2f087170986))) (q (q (w 0x3214236851b0aa6 0x17243798beb16ea 0x1d4c7db86170e3e 0x62c3f3446d91ea) (w 0x2a7464d8c9d0daf 0x17842a985810862 0x3edc23684e9097a 0x23d438f85c90ea6)) (q (w 0x1bcc3708bea88db 0x19ca370c46d0e3e 0x1b8425e85e10aa6 0x26bc483446d88da) (w 0x3c67580c7097a 0x1c9400980091e36 0x2eec3588e2b04d6 0xc5c6348d2b1dae))))) (q (q (q (q (w 0x185c23686738e3e 0x35444ab446d8bca 0x185e3ca899b1322 0x35fc370cab3188d) (w 0xbc45de47258f2a 0x1c944b189db1132 0x256c6bf874c8e4b 0x1c944db88911372)) (q (w 0x382455988168e4b 0x2404412885509e2 0x185c3928bc514ae 0x255c0fc888c8e4b) (w 0x7e45c8889a8ea7 0x1e1c4f44791879e 0x25944778b97032a 0x1e4642188630f22))) (q (q (w 0x1f9e44881f912b5 0x1e4652b8ab30f21 0x258c47ac1f91131 0x1d4c6bf87e70f22) (w 0x26be559909e8f23 0x23bc42a84f1079e 0x2f1447c8901104a 0x24c43928a570f22)) (q (w 0x11b42f2871f0b92 0x1b863ca86e08e4b 0x1b84278839311bd 0x3f6c4dc47918f2a) (w 0x1e463ca8791153b 0x20640908cb9159d 0xf3c2788e090bde 0x26dc4b189db0316)))) (q (q (q (w 0x1c7c30b879111ba 0x237c27889ae8bdf 0x31423c8c3cf03e2 0x1e4446589af98d6) (w 0x23523c8c7950906 0x326c46e4acf993a 0x3edc567879115ff 0x1c7c2e487250bde)) (q (w 0x426452045ef88da 0x37e46bf84bb00fe 0x23e40ca8bc50f0e 0x1c963ca89991336) (w 0x106e25d807f0835 0x1e462788a731afd 0x24c452b87250e9e 0x2d82520c7950e3e))) (q (q (w 0x205c2c28aa70a36 0x1e5407786090242 0x23441c98990977b 0xc1407343938f2a) (w 0x178403f84bb098a 0x28f42a98a5315ba 0x314409088130b0a 0x13c46bf88df1ea6)) (q (w 0x1724370848309d2 0x1e542e48a9d0f2a 0x276c2788bbc8aa7 0xe4c2a988dd136e) (w 0x179438f85c91482 0x24c452b87248727 0xebc07f45538e3e 0x31a47a180ff8082))))))) (q (q (q (q (q (q (w 0x23440f7888d1fe2 0x65454445538aa6 0x2e42409c8250dc3 0x218c35f8a419922) (w 0x224254ec6971086 0x2f146fc87870836 0x2a745598901032a 0x215220dc79514ae)) (q (w 0x1e44409841b0dc2 0x106e38f893114ae 0x1b863ca89af11bd 0x1b842788ab31539) (w 0x285c54e47918906 0x1e543c889b909e2 0x31a407f8f3e8f23 0x23740f788991fe2))) (q (q (w 0xe4c2a9841b0f22 0x17bc2f2871f0b92 0xf547c340ff88da 0xe4e24187950302) (w 0x27f425e8c650cc1 0x15642f285e10ce6 0x169c8228bfa8837 0x2b9c3a9830f1e86)) (q (w 0xb542c6899112ae 0x16342e48bd688db 0x17cc4ad45538f2a 0x21743c983cf15f6) (w 0x3b0c44c45ef94b2 0x17bc4b1885503f2 0x6540c98c450976 0x7940f0807f02f2)))) (q (q (q (w 0x154c2f7c7950282 0x9a423685e50b92 0x17245f5866105aa 0x178425e842b0e3e) (w 0x1c92236c0ff0ab2 0x50476181e10326 0x21a454b86070ea6 0x1e544ab83cf2162)) (q (w 0x256c1e789028f23 0x26be3ca8a2290bb 0x31144b28ec3162d 0x1fc0c988671026) (w 0x5042f781e503c2 0x332c43445ef8906 0x26e442e84f11027 0x2cf442a485d8f2a))) (q (q (w 0x22645e28ec30282 0x21742f7896303f2 0x11b43c8858d135e 0x17942c6871f0b92) (w 0x3edc573446d81fe 0x232a2f7c99112ae 0x353c4ad89631cfe 0x208c40b87cb154e)) (q (w 0x2dd23c8c7950c0e 0xc3c2d38529208a 0x9a438f87911c06 0x19842c682d50bde) (w 0x10ac38f85c917d6 0x3fc2ac85e1097a 0x3edc30b452988da 0x185e3ca8bd68bdf))))) (q (q (q (q (w 0x237c27888131721 0x1e463ca83cf03e2 0x259446584f11a7d 0x2bfc3ca84830f22) (w 0x14a42f7885d0c2e 0x163438f85c908da 0x22c3cc446d81fe 0x120c13c801709e6)) (q (w 0x3cfc0048013001e 0x12ec7f88f4302fa 0x27f413482d5060e 0x1c7c3398beb0cc2) (w 0x15642f084bd0856 0x35fa25dc7950bca 0x64c48d87251d86 0x266c4cc814103c2))) (q (q (w 0x6dc1ff45298f2a 0x14a40a082d503c2 0x37846d081ac8a53 0x13c46bf8c691fe2) (w 0x14a43ca858d10da 0x179438f85c90976 0x198225dc46d01fe 0x1c7c20d8673148e)) (q (w 0x15642f084bd0bca 0x106e25d846d01fe 0x3d0c020831101d5 0x7bc4468c691fe2) (w 0x12f42f288d10aa6 0x14a62ac85e1098a 0x154e4dc84830dc1 0x2b642f2ca41172d)))) (q (q (q (w 0x17be40e88191656 0x1e542a984f10c0a 0x154c66689da8aa7 0x106c294858d0b92) (w 0x3fc38f846d0976 0x108420f85e081ff 0x10942f040ff81fe 0x1bc4620441b8846)) (q (w 0x12ee1898e6088db 0x2f5c7e78ad91a39 0xb02294c7951816 0x154e3ca82310f2e) (w 0x2d82330c38117a5 0x2212339c18b1502 0x325a370cda719c6 0x27c42a47258f2a))) (q (q (w 0x1e5e5e288548f23 0x2eca409c3a71e31 0x398c46f48198c56 0xec45da8e60903b) (w 0x217634b8c3c8763 0x219e4c884f11371 0x3fdc8548c691eb9 0x1e2e1d7878a90d3)) (q (w 0x293a436c48317c9 0xc2433249af8896 0x45409d816e8ccb 0x234427888de942f) (w 0x256c0fb88b29447 0x291e17283ee9483 0x2ac252bd06d12ad 0x7dc45e4a8184f2)))))) (q (q (q (q (q (w 0x295c66689651567 0x259259ec79517ae 0x417c3974a499492 0x225c11888848e5f) (w 0x25842a9893896eb 0x91467a4bb39c22 0x2ef627889da976b 0x2f4e4cc905f0d09)) (q (w 0x2f5e22982450c95 0x136426b84831779 0x10b42f04bbd8f2a 0x8c44a6442b8856) (w 0x56c0de442d93aa 0x22ec0fb89628bc3 0x2f960f888e297bf 0x2f625f5c1f11191))) (q (q (w 0x39e446e4bd98f2a 0x311e636837897f7 0xdfc1c0831f169d 0x74a5a7c2431bae) (w 0x1e540eb41d38f2a 0x15c63ca857083af 0x181a305c7950c15 0x1e540ea46078f2a)) (q (w 0x7663ca81d883ab 0x16da2dcc7950b71 0x1e542da45b78f2a 0x18263ca86088b6b) (w 0x15d2302c7950c09 0x1e542bb45758f2a 0x15ce3ca85728aef 0x13522ddc7950b75)))) (q (q (q (w 0x1e5426b44d58f2a 0x13663ca84d889af 0x2c6a591c7951645 0x1e542f34b1b8f2a) (w 0x1f363ca87cc8bcf 0x21ca50dc7951435 0x1e5460548738f2a 0x1cde3ca87369817)) (q (w 0x33e2247c795091d 0x1e546124c658f2a 0x319e3ca8cfa984b 0x33da635c7951919) (w 0x1e546434c6d8f2a 0x2a0e3ca8a82990b 0x1102643c7951a5d 0x1e5468d44418f2a))) (q (q (w 0x28863ca8a20991b 0x35f2648c7951c1d 0x1e545d74c978f2a 0x326e3ca8cb4975f) (w 0x1d3a64fc7951ce1 0x1e543cc474f8f2a 0x304e3ca8c128f33 0x3e1a62cc79518b1)) (q (w 0x1e546394ca58f2a 0x329e3ca8f8498e7 0x3f9a654c7951f69 0x1e541e24cab8f2a) (w 0x246e3ca891a878b 0x2c2a659c79519d1 0x1e544d34b0b8f2a 0x32d63ca8dac934f))))) (q (q (q (q (w 0x2e7260fc795183d 0x1e548094b9d8f2a 0x2b263ca8ac89973 0x40a2665c7951e05) (w 0x1e545554cd98f2a 0x337e3ca906e9557 0x412a15ac7950569 0x1e548014ce98f2a)) (q (w 0x268e3ca89a299d7 0x4372025c7950095 0x1e542924cf58f2a 0x33de3ca8e988a4b) (w 0x324a67cc795210d 0x1e541fd4c938f2a 0x33ee3ca90c687f7 0x2d0a684c7951c0d))) (q (q (w 0x1e5486d4b438f2a 0x30363ca8c0c9a33 0x40a1a4c7950691 0x1e5417741038f2a) (w 0x346e3ca8f1285df 0x42f2072c79501c9 0x1e544914d1d8f2a 0x2a963ca8aa49247)) (q (w 0x4052693c7951bd5 0x1e547ff4d2d8f2a 0x43e3ca810e9a5f 0x38523cac2311635) (w 0xb3c7624b1b86ae 0x34f640085749a73 0x1b925b8c32916e1 0xdc7924c47988e)))) (q (q (q (w 0x20de24188369a7f 0x32926a8c2d11d89 0xbc1264d598302 0xb2c55e82ce9afb) (w 0x120c2f889a8957b 0x360604481d68be3 0x1b0435f82990cbd 0x36be57687b29b5b)) (q (w 0x3b12651cca309ad 0x1b40df4dc19d3a 0x120c13c87989bb7 0x294c4fd8d4c8f33) (w 0xb543dc8ec49bd7 0xfcc7b883f10702 0x381639189ba8f73 0x1392703c72313b9))) (q (q (w 0x2cbc6e44e0d8146 0x26426b4b2f89c6 0x1d635580749b93 0x383e27585cd0c11) (w 0x7520e2c2ad0389 0x3a547e442ad82f6 0x94c1474e118736 0xaf407980530042)) (q (w 0x1e6c0eb81d5057e 0x1b42147c33d147a 0xe8c6864e198cde 0x2f9a11fc23f0cce) (w 0xfca686cc63054e 0xa3e3e583f5051e 0x38963e5879b203d 0x38de0f081931041)))))))) (q (q (q (q (q (q (q (w 0x2082730cc031d86 0x1812731c0a5013e 0x398444e4c7598ea 0x23840fb88bf03f2) (w 0x40e429c4e7183e2 0x4f45e288209ce7 0x22fc44e8e71026e 0x7c40fb81f911c2)) (q (w 0x39de2ca8c749ce3 0x38545648b1313ad 0x3fdc1fe82d50546 0x39dc4f283b31a92) (w 0x173c86689ba9627 0x172462a811b0a72 0x5044a789ad1626 0x18c49a8ed5027e))) (q (q (w 0x37e403f80b10166 0x39c44b3800d178a 0x4f409b88208a73 0x6d45bf8e149627) (w 0x2c4a0dac3df07ba 0x306c69545398a72 0x39dc4f24b7f862e 0x306e0738d4909d2)) (q (w 0x1e1454b84e90c09 0x26745b589dd148a 0x164c6c84785999a 0x1ccc3c287030d42) (w 0x2aac74683690e6a 0x261c4e583c718b2 0x218c7e987af066a 0x2f6428e8da31fbe)))) (q (q (q (w 0xc2c18889351c2a 0x2dfc4f08c1b060a 0x26ec0bc80590ba2 0x253c4d68bab03c6) (w 0x4fc0a08b13013e 0x14e445f81f5113a 0x14e60908e7112ce 0xe54350c2591739)) (q (w 0x10fc50882790c6e 0x105c29f854315c2 0x1f6c3fa85210832 0x250439e80030f6a) (w 0xdac1b483230642 0x26745cd89d70462 0x7642dc80990126 0x20443d78857105e))) (q (q (w 0x3f7c39b85670ee2 0x2b1c5ec8a451fa6 0x24544c3804b129e 0x5e4470812112ce) (w 0x3840af8400872b 0x10fe44e89671c26 0x46407090b51ca9 0x71a3c2c15902b6)) (q (w 0x38541ca83dd0b92 0xc2c18b831113c2 0x3d6a1cac9670f0a 0xe54070804102be) (w 0x19c4dd843f126a 0x124036805f0336 0x22744b389cd000a 0x10fe1d48e14872b))))) (q (q (q (q (w 0x27cc185831102ee 0x1e1407180e1038e 0x1bda3dac989139a 0x5dc199835b0ab6) (w 0xc4470a83a91d82 0x1e403b81b51312 0x10fa3edc8bf0362 0x1f6c1fc843f875e)) (q (w 0x9c0da87b500ee 0xe54410802d0286 0x22fc44e8967020a 0x6d621f8400804f) (w 0x41c199439580ee 0x7042ac86f706b6 0xf747608ebf0096 0x36c49a8e150232))) (q (q (w 0x10fc1ca83050622 0x22fc4c4807700f2 0x3854188902a8097 0x1e140de83df07ba) (w 0x5da025c8bf0096 0x2672199c1bf13e6 0x464534439589be 0x6d406a83111c2a)) (q (w 0xf7c2f090b48def 0x9c02586f700ee 0x7bc0f5889d117e 0x39c44b3853911c2) (w 0x29d473b89ac804f 0x3ac27484bd085e 0x17242b0816513ca 0x42d40e181bd0766)))) (q (q (q (w 0x2734185807707be 0x302470a404b9312 0x14e6025843f0232 0x5b40de8041216d) (w 0x14e6025843f0a72 0x6e42f0ca851c29 0x385237bc43f0232 0x5b402080db1e66)) (q (w 0x12c21f85390dee 0x7bc0f5889d117e 0x39c44b381e111c2 0x104871404b804e) (w 0x178229cc43f02da 0x10fc29c81b30232 0x5bc4f980ea8a73 0x14e663485388bc3))) (q (q (w 0x22fa37bc4310ae9 0x7bc0f5889d0a72 0x12c0138e7112ce 0x16342e78c748a73) (w 0x33144eb478582ea 0xb9c4218ac91bfe 0x253c4fe89e11fbe 0x3b543c2839f087e)) (q (w 0xbc0128935133a 0x227405b80b90062 0x65c73088211376 0x79402f807f0326) (w 0xafc407883e873f 0x3a342a185ed18e2 0x1e6c431847f0906 0x2aac62c85e9152e)))))) (q (q (q (q (q (w 0x3f7c5ec8c97129e 0xd241ea8a451fa6 0xa2c1858d4913ca 0x24d448a89871396) (w 0x1634666447f8ba2 0x10fc695817113c2 0x6744dd85d108fe 0x2b4731899d0202)) (q (w 0x22fc0fa889d1d3a 0x23840f2807f073e 0x259c02581790a72 0x71a013c0271ce2) (w 0x28f47e9404b81ba 0x356a23fc1d9073f 0x218c68f45398162 0xf3c7e98fdf0f96))) (q (q (w 0x1e16051904c8bdb 0x3bb23dacad91815 0x59c07547db801a 0x20fe03c880f837e) (w 0x6fa508c2711555 0x3092534c06d032a 0xb9c4fc4a8584f2 0x3ecc05a820a93f3)) (q (w 0x2dae57d85ba958f 0x25a25cdcd9f09cd 0x90c3254c1b8206 0x5440a588ee984b) (w 0xa8c15480ea98e3 0x202e40585ba98eb 0x331600780091e0d 0x1c6a2dbc1790b6d)))) (q (q (q (w 0xeb438e48e791ce 0x356e40885f29a3f 0xf0a6cfc6632049 0x25ba148c2990522) (w 0x409461f496f8cfa 0x5a72ac6631b47 0x294a730c011002a 0x345a405c18b1016)) (q (w 0x21c0ea4d179fbe 0x18dc118894e9ce3 0x39fe0028b9a9cf3 0x30fe61f84690c85) (w 0x255a74acb2b0e6d 0x2cac52e4e99a0c2 0x3ff252ec7371a2e 0x20042bb42818502))) (q (q (w 0x7642b784d89d6f 0x17c426a456f8fda 0x80410286888be3 0x3b0604c81d89d7f) (w 0x16ec0ec84d10aed 0x3b6e28586ce89a3 0xc1410887490265 0x3b7609989a31d8a)) (q (w 0x8425dbcbb70e6d 0x24b47cb4edd9dba 0x7d445881ef11a6 0x4ca496cedd111e) (w 0x24b4548805f1de6 0x22c40f788d31f4e 0x24b676e888f03ea 0x4cc56581b3197d))))) (q (q (q (q (w 0x4f40f081e5004a 0x256445888d3125a 0x223c0fc81f503de 0x50c54a488f9dba) (w 0x173c30348b1807a 0x2a562418c92925b 0x1b42565c2970e69 0x14340754cbf8cce)) (q (w 0x4540df4edd80f2 0x235444188dc9dbf 0x220e45088d111be 0x41fa5b3c34f16cd) (w 0x20e439b4eed8756 0x1a5c7ef8c169def 0xb3c6be82ca982f 0x13942488db89afb))) (q (q (w 0x18226dcca3709c6 0x17442dc4efd89fe 0x3c617880f09e07 0x291232ec2590cb9) (w 0x3c3e26a8f078fda 0x2eda789c2e31615 0xea457a4bb78906 0x3c8e24185ba9e33)) (q (w 0xb023dac7b50e69 0x2d42759c2bf1d66 0x314407b853f00a2 0x6c4088cd9175e) (w 0x31ac522877103aa 0x1d3c30b846302f6 0x129e253848a82f7 0x13c00d827516a5)))) (q (q (q (w 0x1dc463581d50786 0x2d466058aad148a 0x2d4e2c785930fad 0x1d3a452cf071149) (w 0x6047814f258bb6 0x327e0f98c9e9e07 0x10e469ecd3d1489 0x3cb619f81e09e4f)) (q (w 0x15c23dac3cf0f69 0x13f45714f3397d2 0x11ac6ca4f3589f2 0xf0a235c4e309ca) (w 0x28418e4f439956 0x22ea7a6ce9b05a6 0x3bdc3444f518baa 0x238401385f89def))) (q (q (w 0x62c4dc4f53929e 0x3d7e17282ba9eb7 0x15d42bb853f0a45 0x1cc42a686ec9ecb) (w 0x3f7c43183cf0f6a 0x277413c8b9c9edb 0x3e1651789ac9eff 0x2c9c66b83c91349)) (q (w 0x75416b82dd0042 0x9e452c8b230582 0x28f43cd8fdf0f86 0x3e124d2cfd30ea2) (w 0x3e164e68121025a 0x3802681c4b51a05 0x50c4934e01861a 0x19b6336847a924f))))))) (q (w 0x5b40b884771745 0x268e4d18ec49747 0x246a7c3c2fd018d 0x2a8c0d74f8f89e2) (w 0xaa387e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625906103345155396213894249922574),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,1982497),(34,40047374898444427758836872034806734993),(37,66498631664601462463430801),(45,66497856824778177679360139),(58,72845898136035275971076235),(62,7121258451406152687760),(98,927837191354318991),(99,1026919683100868776),(114,1117024664419754118),(119,409871548703563798),(120,1657386792460492817),(127,1094496220117393614),(129,1117019163707097209),(135,9150621008333282427014),(136,824256598410469415),(139,136904768495797),(142,8486430074260350001227),(153,14362787926),(154,8634008572235994972295),(166,7637740263871517638790),(189,247615816508531869135233343517),(190,981883686357368922),(208,119857371906203),(209,614090803557945502307043065990),(214,1080962878159519856),(215,208914994651196),(218,133053860413612),(226,71636972226331059042861204),(233,1288047087694594070),(234,1288047087694594062),(235,1288047087694561294),(236,1288046537603203086),(244,8855473044873370263623),(254,80273610948643),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(263,17780493412830554714572116175968657442),(264,14362869846),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(275,107214464712872),(278,1085487920612253835),(281,129361814882671981649723418),(283,710609925079028617415328260110),(287,8892371075659052949649),(292,8523413684433464967302),(293,1035923583082487942),(294,1035927981128999046),(295,1035927981531652230),(303,128655277023401),(304,936862535571259531),(305,8634125661978016186537),(318,2150183021712667094620374800023562),(320,1058442131310518414),(322,128654538801323),(323,128654404575370),(324,128654538793098),(326,981897978128842833),(327,71946493676246668789299004826024402958),(328,172630640795674),(330,212523165492200682788326650029407069528578917757329434),(342,1288047087694618638),(346,409863303372996639),(358,792729752825872427),(375,292764765259038737),(397,8855306451275415355536),(402,1378131176279400466),(403,101167352160403),(405,9003105606938620502163),(407,100067639189650),(408,72846193301955953345216706),(409,4624906907208693505893335041147016),(415,6715331001493094449206),(417,7707612787641750145155759992275010),(418,127243722429311588778786836),(420,16644579511),(421,8412548564159477121163),(422,8486466158036507517062),(438,932352336927637648),(441,777456570030575202079691063336),(442,8966158069548157690003),(445,105563586428961),(456,125906967576609),(457,3948017612972643139613),(458,1089985472590561358),(459,91282533240844198563004430),(462,9150548929847785488473),(463,287),(472,136903694753961),(482,58827899027503),(491,15089887047995372142626),(493,1441187618644819997),(507,856725236946700783730016108570),(509,10552519480644684996630),(513,80273610948675),(514,68915892971990466314748043),(517,11806461178465904492561),(525,14832845001),(533,15369740506),(534,8855473083357954695207),(537,297137346941367964621597106216),(541,103375480398456633684475911),(543,133053860487340),(544,846849518089030855946956030024),(554,73450914556265487358607560),(555,1035941177416278150),(556,69521130771167260737863874),(565,8412710712440176369806),(566,9187573055923462799541),(570,9187577558973266985127),(572,1049431081818857606),(575,17044175241230),(581,12175256455500821782538),(582,12175328513094859710474),(583,827043686533867342118183862342),(589,1058466322915647630),(592,1053962173263995018),(593,1053962173398212746),(595,12175256457150223441930),(600,1085473625216540847),(605,136905372475561),(616,57496048109911269118111202800784588822),(617,12322906976431257542726),(618,1504246261309063182),(619,1504246261309030414),(620,1504245711217672206),(622,11585645278052751892511),(643,1085496166949920910),(649,117112015798416),(650,131955422773392),(651,6789226075725338370219),(652,8855432564711244300430),(656,1522263958689046546),(657,1522266157712302098),(658,63779258589276),(660,4464526432741584273439),(666,8966135550450710536373),(667,981902380739747986),(668,8892118868581959327883),(669,69521130730622216217723014),(674,1117012562408628251),(677,873792346357121158),(679,981890277789138976),(681,463901001343385614),(690,9003002018649834406045),(692,1026942225236975816),(693,66497856869826268782346380),(695,8701861847966236941350088009269262),(696,1540279456911474758),(697,1540279456911474710),(698,1540279456911376406),(699,1540278906820018198),(705,8412683686993852940435),(712,122408203798455938494070850),(719,9187505488733838868674),(721,9187573052624927908041),(725,136904701452471),(727,114363102224523),(730,1558296054712647754),(731,1558330689396105298),(732,1558296054712582170),(733,1558295504352788506),(735,128657693171867),(739,5030639288877022623496438497558675),(752,4624936617769341175586257139499144),(754,114861530536284879497953360),(755,1585329197147226129),(756,7785373756),(757,106394622638975222121422880),(758,299615645351229325294250237986),(759,13024270572896614318160),(760,827014676889547573699134742542),(761,12765628834750780792858),(762,806203163278696479),(763,100949106358957323512569887),(764,10551929453568162258958),(765,355810211233259542),(770,193520221225040),(771,193520221224992),(772,193520221159456),(773,193519952724000),(775,23757373539),(776,23757406307),(778,107214665932886),(779,6174736416),(780,16242262243),(781,1040455771018895529),(789,16711983320),(797,1085496168627699915),(799,128106460790951),(804,1044962121573064870),(808,30226318708694410943070231),(810,13960339651),(814,2271889873848535090615370587144226),(815,297137347494716228791800496162),(816,14020647011079904788537),(818,1085494517279613073),(820,103916131229862),(821,1121523315305357481),(822,69823436013043914066174088),(825,3394610782212651827231),(826,1080992019110232232),(827,1117020816129196200),(828,1117024664621220008),(830,14497276099),(838,15906463915),(839,8892267498366054039708),(840,936862533691949198),(848,472903802216063014),(849,810742502202245148),(850,277331515939561726010775109666),(852,8892267487368790024334),(854,1080994218401472654),(855,131957302050988),(856,130307833176236),(866,66526561099808),(867,70428415436174596618125454),(870,7158160946752088260742),(875,32342160285472444838887455),(877,16443400371),(880,72844901894741361357668368),(886,1675405039931916340),(889,16175112400),(891,1540340479873966102),(892,75264561576132708304085172),(893,136355885252788),(896,940945655496914586780666634288),(905,247607957162471252242194317318),(914,34156102421726247030218812),(919,114856808354500722469601358),(923,424),(924,14351864145614343323654),(925,8486466158039661658246),(926,14499438098204019736582),(927,14647012050793696149510),(928,14315123789751604543522),(929,14942159955973048975366),(930,15089733908562725388294),(931,15089887040847405711394),(932,12953510064),(933,3449143),(934,4169446089803314757649),(935,6174670880),(936,3547451),(937,927847086018904097),(938,9150666051479267909830),(941,15054173526042819813421),(942,14462634693044599930886),(944,3186971),(947,810742502202146832),(948,3514653),(949,3383583),(951,1117024663345430617),(952,3514655),(953,73148498417721920294600872),(957,3318049),(958,14499591230488700059682),(959,14647165183078376472610),(960,14794739135668052885538),(961,297135835857889432578000748610),(962,7674777866107433869448),(963,96217939001483),(964,411078048925814595148352666896638757109794),(965,12953444521),(967,1040450275608092807),(968,70728027169676516144496746),(970,255032272593907155633241767950),(971,70728027219216661935603818),(972,32342123342444149682331662),(973,3547439),(975,2028399432408039214169089823227920),(978,30225137972940911122120722),(980,4427745545029807398930),(981,3187043),(982,16624574905800796888285198),(983,3547447),(984,297135834935421606908995633186),(985,69823436044572409723961478),(986,7248511041),(987,3383611),(988,792351447766887042228163149856),(989,3984978645767348936730),(991,3121467),(992,80273610948709),(997,3547457),(998,30790016974870),(999,13097638698481107927106),(1000,3187015),(1001,3285347),(1002,14942313105852063088706),(1003,15052993570294320398402),(1004,3318091),(1005,873795096478441611),(1006,262473514573395310948597170186),(1007,12212194965348715659298),(1008,3318099),(1010,3023183),(1011,981890281547448353),(1013,3481935),(1014,3514703),(1017,3187027),(1019,711649014735487006),(1020,12507189738243388162054),(1021,1414166019941048346),(1022,113812742193227),(1023,3449175),(1024,3514711),(1027,1053939081573400742),(1028,2842945),(1029,3357676757268660740110),(1030,133606837706953),(1031,544759209185919669107931881612),(1032,3514715),(1033,136903627563186),(1034,1035908187906162790),(1036,9187577558973267247304),(1037,7379494858986439647366),(1038,1080992564033462302),(1039,3023201),(1040,133050705985670),(1042,1080944184179867760),(1043,702641815480746012),(1046,3449191),(1047,3481959),(1048,1040445326933483655),(1049,2434166482744992868098160277864488),(1050,1085495067438227601),(1051,32644945142697761582735374),(1052,3481963),(1053,2974031),(1054,1085494518957662409),(1055,544759209186050283942687490193),(1056,1116972981198831736),(1058,117570471175457090184601610),(1059,7084261359569871495198),(1060,103915594293390),(1061,1657386792527913033),(1062,8966158051954092548265),(1066,1053922586415644778),(1068,3449209),(1069,10551929453568162258970),(1070,13355951674953587875887),(1071,15705358563),(1072,136355079839911),(1074,1630361895557480459),(1075,1080983771161509969),(1076,9187514482735061278822),(1078,13355951674954057736271),(1079,3383631),(1080,1058459725644046478),(1081,420),(1082,3394610777812726177814),(1083,396364600662482975),(1084,64685206127272410331078795),(1088,114363102478407),(1089,594281949061138232290790604830),(1095,14362001441),(1106,3948067152569081397327),(1107,69823399006950929938399366),(1112,100616656552071),(1122,1040449725315375251),(1123,508965587066937361),(1126,6288141257870824840332470433357874),(1132,70726329902555008782991400),(1138,136904701575337),(1139,9187564043775399035049),(1141,819735405792378934),(1143,864771402066083904),(1145,118208171483271),(1146,1053921484755968033),(1148,927821796849270862),(1149,1080949682140225564),(1150,119857371906075),(1152,981864992377716826),(1153,114856808354507317928738876),(1154,1504264403250921486),(1155,64080595611984007657504902),(1157,2454431560583041301546289728946210),(1159,118209245339793),(1161,8486466157489234174016),(1163,105563586011200),(1165,62129588273200),(1168,1067467474789310662),(1169,4464621020978478514208),(1170,8412683683694915371167),(1171,100615448510550),(1172,968391031765778567),(1173,136354006221005),(1174,193520154116128),(1175,1117020815256895700),(1176,1094493471136538771),(1177,75264524655623515695136942),(1179,13892837511),(1184,122406174417886809864421391),(1206,264949999373134787348036583455),(1207,14497112150),(1210,113810125070475),(1212,103916064104594),(1213,614090803558139176332473483398),(1215,94908720547991817959211050),(1217,73449401707052269091135626),(1223,106115087360146),(1233,12953510062),(1234,17780452848011347189829796004114980878),(1235,247607957162466750291968802847),(1239,1026938926232313991),(1267,1094495120471548102),(1268,864786795631353905),(1269,1504246261309063238),(1270,12322934004626561294410),(1271,196819561537603),(1272,824241754198818846),(1273,1026942225639678146),(1274,1414189110893363247),(1275,113812742332555),(1276,11142342353119804121105),(1277,2629919),(1278,132504104575133),(1279,11437373169657520209951),(1280,1288079523354763286),(1281,70730204160229230425260170),(1282,6420237140058287759494),(1283,9187564043225576104141),(1284,1058459725644292241),(1285,119857237680263),(1286,1026940026482163906),(1287,1585315452715278367),(1288,11476107290),(1289,1035947767907999771),(1290,4169374005818715938830),(1291,972895727549309064),(1292,6494033123002691993736),(1293,66528238829624),(1294,50033148035103),(1295,74962256293718162583183510),(1296,5906235424),(1297,1080977170870444062),(1298,1080990364070625361),(1299,1080950781651853342),(1300,100615380738099),(1301,74962256293719262832951494),(1302,972895730972352647),(1303,8523422700980246069390),(1304,8412692695292820635790),(1305,1116999922856960055),(1306,62481180615026832144998639187232489519),(1307,8412670175645416308881),(1308,30225248662412552969740306),(1309,68916594069877852527411339),(1310,3547423),(1311,11142297321521979711530),(1312,981890282352754721),(1313,1080983767806247005),(1314,428),(1315,11806425149670160793647),(1316,1080969474155085885),(1317,1121531010343166133),(1318,101167351095319),(1319,1026938926232289415),(1320,113811735699591),(1321,1288079523354763278),(1322,1288079525569355790),(1323,927847086824210465),(1324,1360145914559586318),(1325,91280319559469721832374286),(1326,36574175408367542557081632),(1327,7637848342013284106256),(1328,968374535870169230),(1329,11437526296992653131814),(1330,101167351906343),(1331,936862535705477259),(1332,8117283551094550700171),(1333,175926222979120),(1334,136355885252793),(1335,208915330334773),(1336,132506722082992),(1337,72541415948638605697663088),(1338,118211527385238),(1339,932332544376094855),(1340,968387730009702535),(1341,292760366876983322),(1342,1121528814205984944),(1343,136904768676024),(1344,1630427866859126831),(1345,59378996871197),(1346,58827227914266),(1347,14429708430),(1348,14429708442),(1349,8634058129426230091926),(1350,87421509877814),(1351,113811198828698),(1352,963850593868234838),(1353,936862535235256395),(1354,12322906976431189925902),(1355,3514721),(1356,2892097),(1357,409871550918295584),(1358,15200986373594341408848),(1359,132504104665257),(1360,75264524556531677361733805),(1361,4280054488404861517856),(1362,544997684231667760),(1363,3383643),(1364,594281947732747442711605665818),(1365,4026875930),(1366,3416379),(1367,157783945461786),(1368,1630427866859126826),(1369,1080949679992610849),(1370,106115221586076),(1371,1085468127255666827),(1372,1040449725382910154),(1373,1040445877024710791),(1374,8597218666330316988586),(1375,1040455773166624934),(1376,3481903),(1377,8486484158686758821927),(1378,25502253085),(1379,512565815771121345115649622159),(1380,463901001410535438),(1381,1711418439962599469),(1382,136903694680169),(1383,981890282486972449),(1384,106114617548957),(1385,11437526291494759424041),(1386,1040432131183337622),(1387,1117010367546597430),(1388,3416445),(1389,136905573982392),(1390,10551947481161817915423),(1391,113810125045899),(1392,262466865186225991416331452422),(1393,14315123807345938333762),(1394,10671571091),(1395,409875948964806688),(1396,9150404802557899964446),(1397,7084265876919165763648),(1398,118761685377159),(1399,788217356300238987),(1400,14430003350),(1401,932341340804694166),(1402,1085473625686343855),(1403,120410952949907),(1404,596757225045801650684908077250),(1405,3416411),(1406,11142702718605899153446),(1407,1053947876525031457),(1408,1044962120432017583),(1409,62871780463815627174445190),(1410,1035945575462789254),(1411,1040432130981970062),(1412,65894279435247594815783057),(1413,35738154827808),(1414,15503745190),(1415,12885770304),(1416,13208413754460270542886),(1417,133051578507402),(1418,8043708236827587764246),(1419,1080959577744744497),(1420,8080597228530393317516),(1421,1103514962297716904),(1422,72846340956976084891861126),(1423,14430150803),(1424,9150670557827942449320),(1425,17594266599438),(1426,16711983288),(1427,14351864145615215878150),(1428,8855414550312466382990),(1429,3481969),(1430,13577348635934461386769),(1431,73148535468849800378728590),(1432,1414189110020775962),(1433,614091105900292572028834799814),(1434,70730204155700334916419614),(1435,8892384587557446713513),(1436,8080646800016091431062),(1437,64987400504012844940984455),(1438,8855365002467409100888),(1439,65289669010057027776749704),(1440,1094492919300546707),(1441,66527433523256),(1442,30226318708694410943070226),(1443,113812742193233),(1444,190221619183645),(1445,130307833036972),(1446,16616688747293212372292601788047179791),(1447,571983612963129057768741535770),(1448,145657469730896576173971670838614411132946),(1449,15052993573043837698114),(1450,1360145914492403726),(1451,6789158506335818612870),(1452,936862532081139847),(1453,927827294809628700),(1454,7121217923956435329055),(1455,69823804979453883109982342),(1456,1558296054712647711),(1457,1085473625417785500),(1458,12322934004626561294350),(1459,136904768463029),(1460,2089335797133173826439968242941962),(1461,1878051077896093722),(1462,8892357580805304344770),(1463,113810125013127),(1464,73449032767664997121982584),(1465,1035937327380496551),(1466,8486322008206566809616),(1467,12282224782),(1468,932341341543014539),(1469,1630362445917274159),(1470,3416427),(1471,8892199921278946230412),(1472,1085481323139809415),(1473,1062978720112394410),(1474,113810125013137),(1475,299616854756740847033538379810),(1476,7416487435123968778406),(1477,977398780709625990),(1478,1080943079768596527),(1479,1396207697464320022),(1480,1711429987989159996),(1481,14698414144),(1482,12885639232),(1483,1657386792460615728),(1484,8486326530506415587462),(1485,8634058125027579117706),(1486,26391433527334),(1487,114363102093451),(1488,105563585773629),(1489,68916926097755431540801684),(1490,1085485721589465289),(1491,118211594494102),(1492,74962293209726508034818248),(1493,120407194738827),(1494,932356186828955783),(1495,1558296054712647709),(1496,1121529364297220297),(1497,569514684835354546158457708586),(1498,1040428282691068039),(1499,486447589735653418),(1500,125908511481958),(1501,12953493680),(1502,100954161428869262558674958),(1503,9187564032778806075537),(1504,7121222421509420777611),(1505,8412692696942356586638),(1506,87421711687819),(1507,8117436682278578323596),(1508,8117544790661948219532),(1509,69822624248208381566926986),(1510,932353984919879819),(1511,1094495120471548054),(1512,1058466322915647686),(1513,109416642166234889975349290),(1514,10670530575),(1515,1040455773166362759),(1516,50583642456090),(1517,481935743771099215),(1518,6107578442),(1519,1053947876390813729),(1520,127007620407462),(1521,73752592532275843088703636),(1522,1116979577060073505),(1523,1121528813870252208),(1524,2028466291749516060052333485178886),(1525,819741997962543137),(1526,2028404384168011861222356397809670),(1527,12282306695),(1528,3246987262537337356310),(1529,100615985438855),(1530,1040449725517127830),(1531,190221619118106),(1532,968374535870103697),(1533,8634058098081557733406),(1534,6107627552),(1535,936862535235395729),(1536,120407194837134),(1537,716158662482206859),(1538,1657386792527921231),(1539,1585333594590093344),(1540,106115221495953),(1541,416),(1542,5905842205),(1543,8634058125577939419334),(1544,1085496168627699916),(1545,7785513052),(1546,828744804741554311),(1547,63779258589244),(1548,1067481766359851174),(1549,9150620994039631102016),(1550,3984911086825136062496),(1551,50033148035101),(1552,7932924206644854997131),(1553,69823878766430176404488331),(1554,1040455772025577647),(1555,118761685926023),(1556,1121530463204868279),(1557,114363102478471),(1558,123616354697178089397747746),(1559,12953452601),(1560,69521204589670402503540930),(1561,116009685147786),(1562,13577312604387052888111),(1563,132506721984685),(1564,747778050492341194612722188326),(1565,9187573055923462799573),(1566,13355929156955451023407),(1567,70126220951341723503149250),(1568,1121530463808970968),(1569,936862535235461255),(1570,7084337941660231131169),(1571,604188189753717388217981264050),(1572,9150404803113427607606),(1573,11585037213480861949983),(1574,1080992019110232231),(1575,109415461452963107158966287),(1576,1558296054712582175),(1577,118211594469559),(1578,990879339733221515),(1579,136905573966008),(1580,4026941466),(1581,8006823759735298310284),(1582,869290946491195534),(1583,1040450275608510671),(1584,173180866756668),(1585,1121528814205984976),(1586,8296332496021207130562548075782162),(1587,103375627981416972908396614),(1588,106114483200145),(1589,17594266632214),(1590,1504253408134668358),(1591,579421832554398342737652990090),(1592,7932964730244871307328),(1593,544971292731113504),(1594,936852637952909448),(1595,990895282651758619),(1596,8412683685340961161351),(1597,299615645683329272013247643682),(1598,113810125045806),(1599,10603937822),(1600,17780452892580513814275791073520713762),(1601,981870491076804751),(1602,9187564043217320550432),(1603,454634856505781752285016908601761049657410),(1604,13097638680886774136866),(1605,1040449725516931207),(1606,4362469408),(1607,12953452605),(1608,4362485802),(1609,1504245711217238030),(1610,12953550905),(1611,50583642390557),(1612,1085481323206942862),(1613,62129588469840),(1614,981890277923102751),(1615,35737349365777),(1616,69521130771167260804972683),(1617,100953275899579284265820174),(1618,3394610777814605316122),(1619,508965587066945553),(1620,62129588420650),(1621,940939005888303287318314573850),(1622,936862535705018507),(1623,10671472663),(1624,279807395206457740615961870370),(1625,62126769430560),(1626,114860939916212598708338768),(1627,1657386792460812367),(1628,414381199335882783),(1629,15089733908563597942790),(1630,113260167405646),(1631,1085494517749383337),(1632,12953550897),(1633,118211594018951),(1634,68915929865478614002499726),(1635,1441218405574549536),(1636,113810125045905),(1637,3288653839),(1638,62128581705807),(1639,118761685926047),(1640,136354072559709),(1641,1049457472782540950),(1642,14020966698481915174944),(1643,117269494144196338226946082),(1644,50032946708506),(1645,1094495120403849351),(1646,122105197422654854925770786),(1647,4362469405),(1648,819754099772031030),(1649,132504104698001),(1650,1040450275608289415),(1651,8560181062990123810870),(1652,4464621008333423632416),(1653,508942496047685664),(1654,12214681654),(1655,3763581694684496027666),(1656,118761685827767),(1657,1085495067505336465),(1658,544997684231733304),(1659,544997684231733327),(1660,708167596529176720811852423200),(1661,86446239531406310368337942),(1662,1085463728873414798),(1663,1058457524674879630),(1664,68915893012521213693763723),(1665,923349533773119624),(1666,118207567044679),(1667,87421711728779),(1668,193519952330781),(1669,74962366951659658565591218),(1670,1121528813870252205),(1671,9150512881256066572303),(1672,9150666051479267508390),(1673,136355885252797),(1674,1040450275608019079),(1675,35737886392352),(1676,86446239810629487265308694),(1677,856725237389638869256136818714),(1678,62128313196576),(1679,1121530463204868277),(1680,202317723664461),(1681,1085496168560591049),(1682,118761684885527),(1683,470970237928200221631537325737655631298570),(1684,8412710713539151020189),(1685,132504104665233),(1686,50029926801430),(1687,10551893420373096783894),(1688,896308694488260742),(1689,932332544376094859),(1690,11142549551688414781467),(1691,8560329705972183711912),(1692,96768432914478),(1693,14020646993487718981692),(1694,48384350666774),(1695,109413756493959),(1696,136905574121529),(1697,8633909488645743829134),(1698,193519885656144),(1699,1121521666105114818),(1700,16711688368),(1701,136904768684225),(1702,175926222979104),(1703,175926222913568),(1704,96768164479022),(1705,1612416766616059942),(1706,1121529912375042229),(1707,972878136168595601),(1708,3394610777814605316125),(1709,15827788350986566361114),(1710,10671538203),(1711,12214550582),(1712,1085496168560664777),(1713,932356186829086859),(1714,136905573990583),(1715,1044962122311327951),(1716,1058460275534569670),(1717,118208171581587),(1718,981904030141407378),(1719,2271877479334687806636249575604240),(1720,932356186828841099),(1721,1121523865060548665),(1722,1121523865061097589),(1723,69521204585161304848138388),(1724,8486322025257252274310),(1725,1053938531213361290),(1726,8486322025807343861928),(1727,131955220938833),(1728,10551893412126692392977),(1729,1094493471136735379),(1730,1085463728604979342),(1731,123616834470152191827386402),(1732,3506207),(1733,1085494517682217105),(1734,284358893970282417376535748159319813009581750503202850),(1735,136902151209143),(1736,36272091504896278249619508),(1737,1044962122311000233),(1738,1026942225639629000),(1739,616566985978854322080776290498),(1740,1085496716772638891),(1741,1094503366003351690),(1742,936862535235526815),(1743,136905372786883),(1744,12953452713),(1745,8560329705974331457736),(1746,932341339932188702),(1747,7121294492848293650486),(1748,990895282651816076),(1749,1049465169229701254),(1750,500915584819723041118006952914951292125218),(1751,69823436044572409724002442),(1752,1085497266528559277),(1753,1414189112973713437),(1754,62871780391747587306209334),(1755,106115288629302),(1756,571997215002192502084613578894),(1757,86871888756769),(1758,7933036814230610911367),(1759,968388282986668167),(1760,87421241925678),(1761,9150670557827942441133),(1762,29922832695026112912244742),(1763,1950085030084952078),(1764,12322785372643577421855),(1765,986406526565638286),(1766,873796744135131270),(1767,38884584370724171464149310769110007942),(1768,1053938531213467790),(1769,1711431637256339501),(1770,8486470663288824971398),(1771,1040432681274695830),(1772,1080969473349263407),(1773,8117274542246028517515),(1774,7158124910807975280774),(1775,113812541137055),(1776,869293696008462448),(1777,127008760782983),(1778,972895729025728659),(1779,133057013751825),(1780,1441187618040840209),(1781,3357600186179390791694),(1782,113808983597131),(1783,4464639043075850993704),(1784,1121528813870399654),(1785,172627016982570),(1786,1049465171377447046),(1787,1035947225669755014),(1788,87421711663243),(1789,927828394320977935),(1790,12322888959833724805134),(1791,13577312602188029493265),(1792,1090003613928292529),(1793,105563720646689),(1794,16242270298),(1795,16242139242),(1796,1585329197416046624),(1797,111228776327857510518947887),(1798,936862535235281035),(1799,1585317101915709472),(1800,9187564043223428407462),(1801,1089968428347293712),(1802,133052987965608),(1803,12765628834200420605963),(1804,1121528812326690992),(1805,8412526042313250930856),(1806,11745353863),(1807,14698143891),(1808,810742502202261534),(1809,864790096045736000),(1810,1072111387911702669827462397966),(1811,7084337941660231131200),(1812,130307833077932),(1813,1085496168627437740),(1814,72844938756707060769087634),(1815,1040445325658169479),(1816,8523413693231168536710),(1817,100616455315603),(1818,1094503917571063974),(1819,8928940290337905131654),(1820,13577348635934797389872),(1821,995415378779332754),(1822,972888030498160775),(1823,65894427117316265315844242),(1824,788217356300238983),(1825,1067478468093370536),(1826,1585329197348552721),(1827,69520060742900351029821599),(1828,27381252195),(1829,63145794622822810395751611408025223202),(1830,73450730012249808406995078),(1831,788217355763310608),(1832,7932924197847889428614),(1833,968374537145409671),(1834,75264524642109967228846280),(1835,14631010397),(1836,2028466291749516073564784185065478),(1837,936845490858893454),(1838,828759649557856404),(1839,91819892392071),(1840,107212048482320),(1841,1089958530797150351),(1842,1040428282691043463),(1843,1040455770549117063),(1844,6457072074813548388382),(1845,8966158051953891205255),(1846,8892141388779454971934),(1847,932325396946477086),(1848,10551749296938616569873),(1849,599229175598904763389553295500),(1850,972888030498160785),(1851,66526628208720),(1852,108207789899353300258045999),(1853,118209849516191),(1854,8892357580805304238225),(1855,8634058125027579117703),(1856,1630362445917470767),(1857,119857371389982),(1858,1121523315976298665),(1859,981896329801457810),(1860,1121502422369714342),(1861,118761685573767),(1862,30225580708309479234822183),(1863,8671005660219421368459),(1864,851277098341736614),(1865,8486430102296889712670),(1866,369),(1867,6752183951195412414550),(1868,9150512907648506642489),(1869,96768768655499),(1870,96217938968721),(1871,15771877406),(1872,8966158076143683952815),(1873,7121294485151041167390),(1874,8892199937224012447774),(1875,9187347845151808798750),(1876,128104850071694),(1877,532372856252041408883350126726),(1878,8634058125027780444298),(1879,409871550918295581),(1880,1121528814071316649),(1881,91282754871981364071415822),(1882,87421308977206),(1883,1932092074401251350),(1884,8892199938323725557814),(1885,1080977172481056822),(1886,7121262966551994310710),(1887,199018785882147),(1888,10551893420373029634070),(1889,10671497351),(1890,1425454),(1891,1582191371073917348503010435743750),(1892,8929048386624566739079),(1893,74962293200719305290121384),(1894,4929100957977402469016370397888576),(1895,108202698242195238399959087),(1896,27381284963),(1897,8523269561548874702986),(1898,133054732566609),(1899,16175112368),(1900,15705333939),(1901,1085497266461343889),(1902,8892253978219175354504),(1903,990878240020258956),(1904,4169446096401324277792),(1905,133603548414016),(1906,100615985537171),(1907,75264635363083714307678375),(1908,601696894284332867983982583872),(1909,4746653365566915461945481910894726),(1910,1121529913448865973),(1911,101167351980179),(1912,936862535235526801),(1913,12282224794),(1914,1085481323139948679),(1915,58830449360938),(1916,58639691477383589835980938),(1917,58639654547857848767987850),(1918,1585329197415661585),(1919,7121271967152904314910),(1920,1053967119656853683),(1921,190221619118109),(1922,1117025763930808425),(1923,335),(1924,8412584591307564245134),(1925,1116991675178483832),(1926,1855545176064917552),(1927,43985767317518),(1928,8671005660219421614219),(1929,292766964282294289),(1930,13355924648408021327914),(1931,74961997935707891241967775),(1932,1085473625686319279),(1933,124806650757288),(1934,1058460275534078091),(1935,1026919682631073959),(1936,113811735699601),(1937,12765628834200420999194),(1938,5368971293),(1939,463919145969901590),(1940,136903225057464),(1941,8855148803289835233310),(1942,6715331001492758904886),(1943,1040432681274720431),(1944,828748653166485640),(1945,465522895143708307142464802077541291606022),(1946,14315123807346273828881),(1947,10604068894),(1948,9187577554575019221164),(1949,8523364137141049614495),(1950,1121521114201645228),(1951,1053941280395296874),(1952,1026919682631098536),(1953,940939013525322888380315828250),(1954,8486430115490425069607),(1955,101167352037511),(1956,119857236664347),(1957,8486484108109022879815),(1958,594269253753459172555980325003),(1959,100949475365900790123339790),(1960,1053928081825964123),(1961,10552627581337849225230),(1962,945861484931391577),(1963,1053942371987087403),(1964,86871888322587),(1965,1080983764852793371),(1966,1035926881885814886),(1967,11142342363015744405542),(1968,571997215260455925765106925736),(1969,1085495067438088337),(1970,103375627981416422011224082),(1971,133055537414176),(1972,11437373169657520111647),(1973,106115489988665),(1974,1675405039327780916),(1975,87421510344839),(1976,11806425149670160719904),(1977,1396146123604934675),(1978,74962293200719305290145964),(1979,91282533493058971835424782),(1980,11806970155047147995184),(1981,1630365194696540207),(1982,106115489980561),(1983,1089999755905720358),(1984,1085463728873529489),(1985,106115489964177),(1986,73148535414770310765076503),(1987,72846193157825370428661928),(1988,1067467472507117710),(1989,846763051944345693),(1990,1040432681274704047),(1991,62129588265008),(1992,105563720744993),(1993,1824012830908153922),(1994,13209463089325224550438),(1996,2434178864563237361124119297794082),(1997,8855153312943353757789),(1998,1837523629790265410),(1999,127005942538375),(2000,27112816739),(2002,747804643539490373091471999016),(2003,10671595667),(2004,114363102445583),(2005,1040445877024596103),(2006,96217939001489),(2008,1121528813870096557),(2011,927847086958428193),(2012,932341891634380939),(2013,8523413693231168536719),(2015,932345739992227975),(2017,1035933478015516705),(2019,7084261373319203307553),(2020,1121530463808970936),(2022,75264524655624065786445995),(2023,35738154893343),(2025,432),(2027,936859233143603340),(2031,413),(2032,321),(2033,35738154893344),(2034,4362534944),(2037,1121528812259319953),(2038,1121529912375124149),(2039,96768768655375),(2040,12953493661),(2043,136902151151773),(2045,1121528813869506649),(2048,824254950418817166),(2051,792356585258722879859044245536),(2052,7158165463545855164550),(2053,7600923328665922953231),(2055,119856431865872),(2056,123617129618057371784257570),(2062,206716307021912),(2064,1121528813870317752),(2065,8043744286519219970071),(2066,15571148995),(2070,119857371897991),(2071,8892262983769162653838),(2072,8117490716677812420753),(2074,4787193425973211725245748421566604),(2075,990909026547220620),(2077,828761847775805576),(2078,8080601732130087682126),(2081,127006680727726),(2082,133605092679861),(2084,297140974382909596262176669748),(2087,8634004053787322966044),(2088,85771571175457),(2090,136905506881717),(2091,13872496536164938293303),(2092,121510330286216),(2093,13208332681419566997542),(2094,87421510361223),(2095,1080992567254687822),(2099,1121513417552928918),(2105,936828446481719311),(2106,70728027219221609805037674),(2107,1085496168627544240),(2108,128657491050589),(2109,1396198901371297830),(2110,14942272563556993163270),(2114,1026919682966642856),(2116,8892353066758370107560),(2117,1117021358501781547),(2118,8412692695292820635663),(2119,94909827478771120194125871),(2122,71334740848004539675189385),(2123,1080992560945946667),(2124,8855364976073895190575),(2126,927828394321231905),(2127,1855545176065015868),(2129,409871548636381201),(2130,131951865233501),(2132,136902151053457),(2134,747788327321254800621033611302),(2135,1089975026022015142),(2136,114856808354500720858873916),(2138,869295894763380881),(2140,8043649714780571410522),(2146,106115221528733),(2149,8412584596254762442891),(2150,8117553796212875042955),(2153,8043591158639566192672),(2155,1040450275608486038),(2156,981897973699174427),(2159,69823878775441777262977166),(2160,1085496168560468137),(2161,1089977224239841437),(2162,8633945525139277062250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400305 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23744688cb711bd 0x3e8e59188e09f2f 0x2c927d7c0e11c05 0x14fc3ee4fb3874e) (w 0x3ef61cf8a529f6b 0x32e27e0c65512d5 0x8dc0ea4fc58b9e 0x16a461d42378316)) (q (w 0x13d426b4fcb977e 0xe6c3788fc89fa3 0x1bc46238d549fab 0x1002623c39b0652) (w 0x367c4c24d55860a 0x2a3c08281e49fb3 0xa0c5834fdb817a 0x377c0a98efb1e22))) (q (q (w 0x141a64efb817a 0x386c11c8806869b 0x3b9c52586f88473 0x1be61a483a10486) (w 0xe8437c90af1b1d 0x1bc478446f98692 0x2dc47448ee7058a 0x1d2417f82f90df2)) (q (w 0xd241d08b250dfa 0x103420784e6858b 0x139c25a84e48693 0xb1616289a28743) (w 0x92e1258b731885 0x12d66358a4d18b1 0xb144d183070e91 0x1be65288e02858b)))) (q (q (q (w 0x1b423a4c5950c0d 0x2a45c049a38ce2 0x29363148e429497 0xfe2581ce0d1605) (w 0x2152592c311075e 0x2dc670f8ec31756 0xc9a4f8c14313e1 0xc5411f43278732)) (q (w 0x1f6e00887da847f 0xe4a29cc27f0a71 0x108c4d743938baa 0x1bce3798ba8935f) (w 0x11625b9c67d1861 0x2ea665084598caa 0x3312618d025187d 0x80413e4c3f844e))) (q (q (w 0x197630f865c84fb 0x2c0a621cd9f1f95 0x2f46e74b03800a 0x11621280449943) (w 0x3632662c6231a4d 0x1bf40814d2787ce 0x26be21389ae8207 0x112083c1071bc9)) (q (w 0xc1c76240458a1e 0x60c580008a1f 0x36361d783a90011 0x29f45f38c431c51) (w 0x363e09e8e409887 0x7826e7c4b90941 0x211c4644de5832e 0x383616a8fee908f))))) (q (q (q (q (w 0x374a36cc6d90b01 0x3d2c4d04dd387a6 0xffa2f8c5f109ae 0x3e2a424c2f91092) (w 0x26862dd85b502f2 0x2a0a714c08b1135 0x3b12541c4f10d2e 0x3c1c7a74e418f0e)) (q (w 0x3a2618384009c87 0x71a333c6671b25 0x6860d381a100b2 0x364e46a8a9b1195) (w 0x3c8a773d0d911a1 0x17c0d34f238316 0x117c30e87829e97 0x1e0e4f786370c6a))) (q (q (w 0x27be003800d0181 0x264444681ef1439 0x13cc3a74a1d91a2 0x3e2e29f8b449e9f) (w 0x3e42787c4831e1d 0xbc452e4fcb8386 0x3f9e5f289689fbb 0x278a423c84711c5)) (q (w 0x3fa64a689650712 0x2aaa0bdc5d102f5 0x1dc40ea4fef9eb2 0x156e2ad86fa9fe7) (w 0x26f47fac3891a99 0x1a0c41d84d49ff3 0x237c178887c9077 0x364e6c98ffd9196)))) (q (q (q (w 0x285a7ffc13b1e61 0x2247de5003941a 0x40164ad8957110e 0x232a806c2f11615) (w 0x2644cd5005a00a 0x9146bd501391be 0x6860d081c0a02b 0x256a80bc5cf1321)) (q (w 0xc0c7c350198b9e 0x406e21c85709f0f 0x36ea563cac705a5 0xf3c60e501f9fe2) (w 0x37341418ac6983b 0x375c79782430272 0x2bac6fc88ee958f 0x18da575c4c91dca))) (q (q (w 0x1fc35c84e10862 0x13a42a98a3f0462 0x380c37c8aea9b9b 0x2bae44381f51156) (w 0x2be20f4c1e91335 0x4ca57cc55913e6 0x15ca108c211058a 0x13c44ab50258a36)) (q (w 0x940f2502792ca 0x1e2c7015029827a 0x268e18189a2a057 0x27ac2548407190d) (w 0xa0e1418f4c990f 0x181c30584ed1f39 0x3e7456582f49e9b 0xa5217ac4ed09e2)))))) (q (q (q (q (q (w 0x9845d2429588c6 0x3882130c44316da 0x2862565c2fb0602 0xf0a5d2c0a70076) (w 0x18da3dfc7350f7e 0x1c3c3724a6594ca 0x171c6c1832d1682 0xcb4299837510be)) (q (w 0x2bec65545c79b06 0x3f7c6058fef10c6 0x1f94360470f9eb2 0xfe23f2c64f1bfa) (w 0x120c26a4b418752 0x5d41a8816ea067 0x15be3b8856ea073 0x131a81fc2791555))) (q (q (w 0x62c4a1504180c6 0x29142b78b6aa08f 0x2dae04c84831816 0x1eca825c58d1259) (w 0x28b455c84e500c6 0x3e7e1d38f9ea09b 0x2aaa829c72101fd 0x227a830c181079a)) (q (w 0x1c726506383f2 0x2d6c2e8828c9c9b 0x154a146c6171442 0x3dca5adc2770122) (w 0x12fc5f34f73824e 0x2db470c506594fa 0x16842c24e19885e 0x438484450698a4e)))) (q (q (q (w 0x1f0c1af8a6aa0d7 0x9e47ef83c5173a 0x1654510506d879e 0x35e401b8e7ea0df) (w 0x28fa73fc0bd05a6 0x514477507184f2 0x31841e1507f8276 0x34ce5cf8d3298c3)) (q (w 0x3e0470e81370a95 0x13622a5ce9d1f5a 0xe647114fad8fda 0x135c22f8604a103) (w 0x1d3c3f58a97039a 0x420e2768737148a 0x421e0f0819311dd 0x422662c8e8d1555))) (q (q (w 0x11e2512ca250e9d 0xe9c7a3426d84da 0x3d1e2e78e7688f3 0x4062732c0b71cc9) (w 0x3dbc60050198e42 0xb144b34f6f832e 0x5e418f8a84a123 0x424e0a78a7706fe)) (q (w 0x1c6284dcbf31195 0x16544b483a70dde 0x1812850c2c50b1a 0x2fbc33a90a12032) (w 0x13a47ef88171c5e 0x25544af8a370a12 0xb1447782c50a16 0x428638f90909c5f))))) (q (q (q (q (w 0x38bc61584291b36 0xb1447789592122 0x3b142fa909a9b37 0x12444b18d7b12b6) (w 0xdfc6cd842f0926 0x13942238037006a 0x257c8488e2f1856 0x23bc054895912aa)) (q (w 0x37645cb4493858a 0x40643a745f592ca 0x366e27482c515d6 0xe9c38b86f50ee5) (w 0x16342ca896917de 0x257c5b68aeb1442 0x1bd627482c512aa 0x2fb23b9c1351d89))) (q (q (w 0xc7c1e28a8507a2 0xb7c0a182d906fe 0x424c465808714b2 0x64476895312ba) (w 0xb144b187371582 0x37646cd86f492a7 0x91c11e8b9d0496 0xac413c89530452)) (q (w 0x1dcc1628963110e 0x1bd685082c511de 0x1bd23b9ce950d81 0x124e16289590926) (w 0x12ac14c87df0915 0x21c147448b8c42 0xb1437c46f585c6 0x1f7e7df8ec48df3)))) (q (q (q (w 0x254e44d808711bd 0x3f0a575cb171a2d 0x2c5e5f282e5154a 0x2c5c5f2c1f111bd) (w 0x2fb61208478962f 0x3f4a6cdc4b71855 0x12f46cd46f58dea 0x1c5c2b1842e9b37)) (q (w 0x3ecc6a381731e52 0x50c005824b0742 0x91c0178bed074e 0x11e40148037047a) (w 0x35344fd8a008053 0x5ce0038ec8806f 0x36f2125c02d16b1 0x2c5278a371a06))) (q (q (w 0xe4401d80a9089e 0x50c49482c517e6 0x24a61cc903a88f3 0x46c0b785590095) (w 0x1dc15180e3146e 0x111c2d649fb9432 0x355c01c811b088f 0x27ec004823d1162)) (q (w 0x29447c883911252 0x1be4054803b08f2 0x50c01482c50016 0xabc26181c28723) (w 0x1409a42af80f6 0x16e42a08520826b 0x291457088110b76 0x130c369447999b2))))))) (q (q (q (q (q (q (w 0x16bc0354521897a 0x28c5cf849500de 0x1d3c35b87b480df 0xb9468b46d3991a) (w 0xb9452e8a208df3 0x185c38185e893f7 0x9ac6884a5d9fc6 0x25047d04b598c8a)) (q (w 0x2fb613c8a59147e 0x1eac4a085530c1d 0xb6c17087410426 0x2fb613c8f7b17da) (w 0x2c9c65d875b0e81 0x269c6f9836303b2 0x1cdc41c8751147a 0x1e6c160822f0456))) (q (q (w 0x24ec5a8475b9fa6 0x80407a8361128a 0x316463582ed066e 0xf3c6468fe31556) (w 0x6540c9884085db 0x24ee54c8d4c866f 0x20f254cc1791511 0x304421784690db2)) (q (w 0x30ec620842f0b46 0x367c76b90650b3e 0x3c6c6f844698cc6 0xe8421745a39e3e) (w 0xcae299832a8db3 0x205241ec67111cd 0x52c5fa48e7973e 0x2f1a608c6dd041a)))) (q (q (q (w 0x2cc6084bc780f6 0x304631290df0172 0x15ae19789790ad5 0x340e4128cb311dd) (w 0x2ac5e28eab03c9 0x11345dc86d89b7b 0xf741ef80128db3 0x83405b8d7a9773)) (q (w 0x4f450581dc9c5f 0x5440f2413d816e 0x282e2e7874e83bb 0x214c7b64e9589d2) (w 0x1a5c6f988539b0e 0xd9a755cfd30ea2 0xc846a68c590396 0x3f4c3d787cb0706))) (q (q (w 0x412435e41cb879e 0x1cdc5958df31d56 0x305c2a68fd30ea2 0x1a5c3da84ad079e) (w 0x3aac2328c809d57 0x246c35e8387095a 0x1f2c39b8b2b14d6 0xf3c60b854d1fa6)) (q (w 0x246442986970f6a 0x277c34b89cf1316 0x238c0908d5c9317 0xc840e5836718b2) (w 0x3f4c3d7898b0706 0x20c59341cb879e 0x1dfa1b3c1d703a6 0x183c342820114de))))) (q (q (q (q (w 0xbcc3ce87a10f56 0xa4c12c861f0c9e 0x246c64d883915b2 0xbce34b87371816) (w 0x1e8610082050d09 0x23cc5e28d6b1041 0x174c28e8bda9317 0x320638b89e48ba7)) (q (w 0x11c755c2670801 0x5b40b884771d93 0x1f341e38c9488ef 0xaf415f8e8d2112) (w 0xda264acfd30f36 0x10041e383812112 0x1ebc64a82d507fe 0x9c56e4c959fa6))) (q (q (w 0x2b8478188be95bb 0xf1c21f903f07be 0x204448a83ff0802 0x41c423c4ae1948a) (w 0x1fd4162894f05aa 0x2b844c389150006 0x4b40918f8513ae 0x1e6c03f801b011a)) (q (w 0x3f4c7de8c6b19b2 0x2674162894f004e 0x26ec47089350316 0x9a419a8e1488f3) (w 0x1b9c257871d1b22 0xf1c15181af0e6a 0x27946a483b307fa 0x16342c985950b1e)))) (q (q (q (w 0x302c5fe874f15b2 0x100238ec5cf130e 0x1c744dd4ae19c02 0x118c7da4e01804e) (w 0x2f6464b827704f2 0x154c3a7861719b2 0x231445f89d70ba2 0x78441081791f4e)) (q (w 0x24dc0a0807f0166 0xb144a789cb150e 0x26ec4d6899d004e 0x77605c81dc9e53) (w 0x24d423c8e011e51 0x185c2768f8a88f3 0x272c2e88c1f1692 0x291454b8e0f1022))) (q (q (w 0x262c76a8a0a9c03 0x32524c5c0270992 0x2d2470084cd01ee 0x6042e88c97183e) (w 0x261c013898b117e 0x2044162894f1396 0x26ea4c5c9ad148a 0x11e4522877115ba)) (q (w 0x9c38e4add926a 0x11e456e88e11316 0x433223cc9351376 0x2a2403180571ce6) (w 0x65c7b78e630186 0x387c2ed88bf1802 0x13243a785c908f2 0x9ac6794197804e)))))) (q (q (q (q (q (w 0x208238ec3170802 0x31d401d898b9c3e 0x338c5dd871d1c2a 0x3b544f08bab062e) (w 0x11e40cb84e909e2 0x117c57141978992 0x38246e485470952 0x2642788d1d120a)) (q (w 0x3fc421f8ae08e3b 0x22fc38e89e113fa 0x4a40ea82ad164e 0x2c8c3b887ed152e) (w 0x238404c8027148a 0x272c4c38915032e 0x65e49a82c5129e 0x1cdc5918839189d))) (q (q (w 0x4846f288e08e3b 0x342469e8877117e 0x1c5a56eca45152e 0xec418583fd1636) (w 0x16544f28d490766 0x10c44d68add0b1a 0x9c7d5824916be 0xb144a787230c32)) (q (w 0x2b760cb899d08f2 0x183c2ec84670f9d 0x32a42f28c9b1442 0x142c51b89e10a7a) (w 0x261c3168add09d2 0x9e401389891396 0x302c56c87371656 0x2674391893513ba)))) (q (q (q (w 0x17964e68479032e 0x48426e81e511c1 0xe0421f836918d2 0x28fc03f82d50802) (w 0x17944eb82310aa6 0x9e43cd87af0ea2 0x24d439189dd1fa6 0x10fe23c82c5129e)) (q (w 0x1c4c0f2812106d5 0x21c042808111c2 0xb6413c855300fe 0x3dfc4ee874b05be) (w 0x275c118872310e6 0x253c49a89cb130e 0x10fc44e8479058a 0x20840cf8ade8103))) (q (q (w 0x1d6a042c9371c3e 0x272c4c3891504f2 0x21447080871c0e 0x11e4162894f126a) (w 0x204316843f113a 0xdca040c197133a 0x272c6a6808587ce 0x173c702419792ce)) (q (w 0x259c0138cb285b3 0x16ea16fc9350102 0x20440c28c6b01ee 0x158c64043e7948a) (w 0x10bc4d68d770b2a 0x2cbc4108a4b1b7e 0xf9c4dd822d0922 0x13944c489cd01da))))) (q (q (q (q (w 0x278428584e308fa 0x9c68b838105be 0x10fe2c6808112ce 0x26ec24d8b7b13b9) (w 0x261c57185cd0966 0x1cdc41c89351396 0xf645b4878288f3 0x164c4f2902113ae)) (q (w 0x11e420a859b08ce 0x16342a3843f0e72 0x291454b86091442 0x138c23e8873105a) (w 0xe0416f89e10a16 0x23468b8b0b067a 0x3f4c4c3828f0126 0x259c4e58915004e))) (q (q (w 0x253a1ecc9350102 0x113422783890206 0x2044b389ad0b3a 0x1d243768c12882b) (w 0x140420c84af082a 0x2a5c01384630bfa 0x319a20ac4c9148a 0x2a5c30388010b9e)) (q (w 0x1a1a20cc027148a 0xae45b486110532 0x11344eb86370c66 0x105c2328419135a) (w 0x105430384ad0a02 0x21443f888050fea 0x250439c80031052 0x20b45228a970192)))) (q (q (q (w 0x132439b883910e6 0x139421884e308fa 0xcf416f89e10a16 0x24c0468d171616) (w 0x9c7e98987051e 0x2044b389cb122a 0x15d214cc3d9126a 0x20846df89ad024a)) (q (w 0xf9c21f89bb045a 0x2004013829901da 0x10c4271847d148a 0xb7c4f0850b09ca) (w 0xc04689a48533 0x148c24d87f513ba 0x272c4c389151376 0x2044b38027126a))) (q (q (w 0x49409585410b9e 0x200443b85750ae2 0x2a5c30384e50862 0x10ba15cc027148a) (w 0x124419ec821163e 0x110c2e789bb045a 0x181c15c89ad089e 0x2a5c0138989139a)) (q (w 0x142c27284e3148a 0xcf215cc2df13c2 0x26244e6844f0886 0x19340148e78867b) (w 0x18ec28389d7160a 0x26b42ca89e517ce 0x8b424d8491067a 0x139421884e3126a)))))))) (q (q (q (q (q (q (q (w 0x173c628422d8a16 0xae411689bb067b 0x138c23e829905aa 0x21cc4168a451022) (w 0x8b616f89e10a16 0x295214cc3c71fc5 0x8b403f8a450ee2 0x6fa15cc08112ce)) (q (w 0x5bc73a80d31a52 0xab445f43d9822a 0xae44dd83d9055b 0x2a44108989139a) (w 0x5e459181210146 0x9c116807f03aa 0x342215cca450ee2 0x3cc21ecc0270b1a))) (q (q (w 0xf1c0698fcf0702 0x22fc08a81c1037e 0x163430385c907b2 0x208409081790572) (w 0x2a40518b2303aa 0x259c013822d00fe 0x2045228a970ee2 0x9bc08d892e845b)) (q (w 0x1dc70a88b10746 0xec01780eb1252 0x4540b3882101d2 0x1f5429e842e8573) (w 0xe340b68cdd0086 0x7041e38fcf0702 0x3d4c407806d0572 0x28346a389ad13ca)))) (q (q (q (w 0x7244c489cd107e 0xa3c16a85fb0242 0x272c48a8fd3130e 0x24d404c81d502f2) (w 0x13b427584e90ee2 0x1724116899d1442 0x9c5228a970c0e 0xa6215cc08112ce)) (q (w 0xa660b881c10702 0xc403b80451c29 0x3b7407480eb085e 0x1164c489cd0076) (w 0x10bc70a86ab098d 0x3ac03180430082 0x114410806d01ce 0xa6408a811b0232))) (q (q (w 0x181c27485c90572 0x27844c489cd1442 0x17ec0908a9705be 0x3f4c4c3828f05aa) (w 0x7540bc89cb122a 0x24d4116899d0132 0x29143b88967004e 0x6ec03a42b98102)) (q (w 0x1042178e15055e 0x3ac03080630086 0x114410806d01ce 0x45408d81191cfa) (w 0x1f5a022c989139a 0x13ac1eb8b090a7a 0x3f8c3a79083078e 0xa641c085c91a52))))) (q (q (q (q (w 0x16340228e7502e2 0x27844c489cd0572 0xb542fd812105be 0x3f4c4c3828f05ba) (w 0x7540bc89cb122a 0x24d4116899d0132 0x29143b88967004e 0x267404c82ad0102)) (q (w 0x24d45228771045a 0x16542ba4045804e 0x245437a40758872 0x9c49a89cb130e) (w 0x11444e808112ce 0x8b65898e36808b 0x1144708ec3178a 0x3b0c5d5898a851f))) (q (q (w 0x2272022c04511c2 0x24d414782999e26 0xa3e0408967004e 0xab604083cf12cd) (w 0x2044b380271616 0xa3e156828e8573 0x9c49a80450531 0x116156808112ce)) (q (w 0x3c947f187690529 0x6042ed8a45181a 0x22fc02289bb0572 0x261c48a82ad051e) (w 0x2044b380271396 0x119c3828832808b 0x6543c3408184b6 0x11470e822d051f)))) (q (q (q (w 0xa661618e2a845b 0xb3c16a8c8d1c25 0x138c23e868704e2 0x114013889d015e) (w 0x1fc05e8fa2855b 0x3e344a742b9808a 0x3f8c16a83810712 0xb7e1e78045191a)) (q (w 0x20821eccfdf213d 0x238220ac1990336 0x11403f80bd03aa 0x10661e78aaa882f) (w 0x1d3c421872d0d7d 0x278427f8aab1fbe 0x11416a83071c26 0x323c555443f87ca))) (q (q (w 0x10644b3443f887e 0x86c131443f887e 0x11e61d3837884c7 0x126e28f812509a1) (w 0x259c70983071bcd 0xd1c56a44ad808a 0x134609f8dd68967 0x2e6a26ec1f7183d)) (q (w 0x3ab2280c4e700d2 0x15c6582873b00d2 0x3f8a2cec0271415 0x361c1eb8c170682) (w 0x19342c68d4a8683 0x119c7ce834112ce 0x9644c3874f1442 0x3f7c4218b971936)))))) (q (q (q (q (q (w 0x24544e5802713ba 0x23840448fd087af 0x359c11682f3133a 0x190c4d68c170862) (w 0x279478285950dfe 0x9647ce834107ae 0x2e5c45f864d08ce 0x18644ee8f251936)) (q (w 0xac44e58987122a 0x1fac7ef8843008a 0x9c3a78a210e6e 0x8b62ce89bb0e46) (w 0xb6601382d90e9d 0xe24179c0271a99 0xf5e3318fcc8683 0x1cc412b82970109))) (q (q (w 0xf3c6a68c8d0dce 0xb141cd89670e2e 0x1474d824d06ba 0x1144e58e15050e) (w 0x3f7c43187c3004e 0x2161388c0b155a 0x21414e829f0385 0x1634138843f02f2)) (q (w 0x22fc16c8eb10b92 0x8b44f08a211e4a 0x65a042c0270e9e 0x1b9c6e987310cfe) (w 0x20412b87170c6a 0xf3c6a68c8d0702 0x8a41ae82c512ce 0x275c04282cb1afa)))) (q (q (q (w 0x1f0c41689cb130e 0x302c5568fdf10c6 0xb6475889dd0b1a 0x21cc51085470bb2) (w 0x1d3c11689e1008a 0x158c0e24085804e 0x10bc20a90771c56 0x399c3318a7d1882)) (q (w 0x27345d8808520ca 0x28842e4858d1312 0x1864022822d13c2 0x26ec79288bf05b2) (w 0x216013874f0b9e 0xb7c4b38ad121c5 0x1143338027008a 0x40c0a38172832f))) (q (q (w 0x3f7c3e1834082e7 0x259c56881b4838b 0x65c0b9894f038a 0x2144f28595135a) (w 0xb6430c8f25117e 0x2884022822d13c2 0xcd463d4085804e 0x278470a86c10d7e)) (q (w 0x245418382f905fe 0x5ce16a8045130e 0x259c58590111a2d 0x261c48a8f9d02e6) (w 0x151c7ef88431396 0x166c04282d50e9e 0x5ce4f280271442 0x385436083ab1599))))) (q (q (q (q (w 0xc1c17c82ff13c2 0x16347ef8843008a 0x21416a80271442 0x353c4b3417382e6) (w 0x9c04282d502e6 0x3232042cfdf0f86 0x132c1ca4173804e 0x65e23e84e90862)) (q (w 0x13fc4ce8ef11139 0x716274804509e2 0x84c7c983430c2d 0x227417484fd09f2) (w 0xb4452680af066a 0x245411482510596 0x218c01389cb130e 0x1a544d186fd1fbe))) (q (q (w 0x5cc16a80450d9e 0x1f5a116c08509d2 0x227429e84f91976 0x105c0578e190046) (w 0x139425c88e10572 0x10c422e84df1b3a 0x261c48a822d0c6e 0x9c4c489cd1396)) (q (w 0x29143b88873105a 0x19345f389d70d9e 0x21427480450da2 0x3d9a011c17305aa) (w 0x16242c5858d0a62 0x20844708b230242 0x11405080a70156 0x1a1c4ee422d804e)))) (q (q (q (w 0x8b416782711b32 0x65c21c84cf135a 0x275c39b88390862 0x114367869517ce) (w 0x2674274817305aa 0x65e04280231daa 0x1d14149879d05e9 0x1540108dc50e72)) (q (w 0x238407681d51646 0x29c05583351042 0x3a6c16884d9149a 0x8a41288ccb0596) (w 0x13cc0cb86370c66 0x1934011899d1daa 0x2f9c36786d113ae 0x272c4c389151346))) (q (q (w 0x21cc41680270562 0x1cdc3f58fdf10c6 0x2142748a450ee2 0x86022817305aa) (w 0xd044a782df0205 0x1f0c0138045014e 0x8e01089e51fbe 0x3e4c3ea85990c2d)) (q (w 0xba427e84f90426 0x3f7c3e18cc70816 0x9041218102832f 0x8b47fa894e845b) (w 0x11416a802305a2 0x65c44e8fdf0f86 0x2140b9802113ca 0x24544c389cb004e))))))) (q (q (q (q (q (q (w 0xe0c16f88528043 0x275c12182f3129e 0x2bc16882290c6e 0x7144ce889d0862) (w 0x13c427f86b70d72 0x5cc16a802113c2 0x9c02289cb122a 0x3f7c3e18873105a)) (q (w 0x2eec5264021810a 0x268c5f386cf157a 0xb1402280238da2 0x277434b82ac804f) (w 0x267405784e319fe 0x227401389e109e2 0x13a439b8839008a 0x844b38085095a))) (q (q (w 0x13fc01189e0804f 0x12b42748045004e 0x844b382c5010a 0x338c1558e148047) (w 0x27843678ed51776 0x12b44b3899d09e2 0x9e04284e90042 0x1b44013826b1a55)) (q (w 0x267476a84f113c2 0x844b384ad09d2 0x48474e4027810a 0x165443b8d3d11c2) (w 0x2c444eb844d135a 0x10c443086d113c2 0x2bc16884e50452 0x13a4439882d008a)))) (q (q (q (w 0x259c162894f095a 0x21401189e50042 0x18fc2724173804e 0x12e4506419785a2) (w 0x18fc6d584df0f66 0xb2c15081b4838b 0x1b3c4c489cd038a 0x1b440cb80bb016a)) (q (w 0x3d4c4d68045058a 0x1b4478b819700fe 0x5cc44e84ff13c2 0x12b41628023004e) (w 0x214274802112ce 0x860228a450ee2 0x8e6a7880917ed 0x1f32013c1970da1))) (q (q (w 0x1166358fe30772 0x3b32042c71f0041 0x3e341658e6704d6 0x85a0b9c243058a) (w 0x2b520cbc2870272 0x6d6477832d0272 0x247c84880bb016a 0xbf41a541c5858a)) (q (w 0x257c060829f9d36 0x3ba2156c2c5005a 0x1b7c0b942b9858a 0xab456a83471f0e) (w 0xae40e2895f04d6 0xb1448f82432122 0x30455b829e82e7 0x257c0b98b010062))))) (q (q (q (q (w 0x247c12190910572 0x3e1a060c2c5038a 0x5ce7978f8d0652 0x424448f895f0182) (w 0x39ac47740c1858a 0x424448f82431d36 0x40cc771426b858a 0x19346ff884310de)) (q (w 0xa7e443896509ea 0x10c47e8886f1e19 0x258c16a829f1602 0x13d448f9091010a) (w 0x7144ab80c112ca 0x27bc13582c5110e 0x247c12190910572 0x3a82060c2c5038a))) (q (q (w 0x424418e861b04ca 0x3041688b070536 0x716162891f0486 0x388c4af839902e5) (w 0x2c1c14d81c50606 0x424412180c105a2 0x35ea060c2c5123e 0x99484041c580fe)) (q (w 0x2134766426b858a 0xb4414d826b1e5e 0x90c84881c5000a 0x247c060807f160e) (w 0x3cba060c2c5010a 0xc04711832904d6 0x4244162891f05f6 0x6d484841c58182)))) (q (q (q (w 0x7145da82431d36 0x306162891f0182 0x22aa0dac18b03b1 0x1c8401041c58302) (w 0x9ae34a86f283b3 0x3cba130c42504c1 0x3c1c269429f863e 0xae64988020855b)) (q (w 0xb6617881ed1919 0xb7e1e786611a99 0x360207fc0ff0041 0x82179c0891946) (w 0xc247b142f58a4e 0xd0671a8020863b 0x164c3018e5913d5 0x1fb421c8f270aee))) (q (q (w 0x2b8a1a3ca451002 0x18121a5c5cb0b9a 0x1a921cac5cd09d6 0x12821d5c2d705ba) (w 0x269a205c4e7010a 0xc8c5f6441584f2 0x10543cd88390642 0x135a20bcfd30e6e)) (q (w 0x7bc44f443f8fde 0x1b6c2c244ad91c6 0x24cc776861889a7 0x8227ac2c50cc6) (w 0x3d641fb45278de2 0x1c4c1df454791aa 0x115622a80208ac7 0x822cec6ef0041)))))) (q (q (q (q (q (w 0x3fb401045cd8c26 0x277c78789bc8bcb 0x79e05581e68bf7 0x82308cff31489) (w 0x11b42d146139c9a 0xfb45a1446d9a1a 0x210c32c84ef0d82 0x32c438044ef9fbe)) (q (w 0x361c1f7838d071e 0x26430846198fae 0x3e341948aca8c23 0x2d74710461b9e5e) (w 0x19861828d488c87 0x37aa333ca6b1195 0x7fc3d6467f80fe 0xf02352c2010406))) (q (q (w 0x1ae60c586ab879e 0x3d120c2c1850935 0x266a24dcb750116 0x14bc01046bf9c52) (w 0xca619480208a5f 0x82360c6e50041 0x1b7401046e38dc6 0x1b7e36f80208dbb)) (q (w 0x8236ac6d50041 0x14b4010452b8a56 0x14ce29980208a5b 0x82196c32d0041) (w 0x279c01046e59876 0x1bc66c180208ddf 0x82380c80d0041 0x260c0104705a08a)))) (q (q (q (w 0x1c8668580208e3f 0x8229ac5350041 0x310c010475b9faa 0x1e1e62380208f07) (w 0x821bac3750041 0x171c01047ada0a6 0xcae19580208b8f 0x823d9cc110041)) (q (w 0x2f3c01047cfa032 0x1fc683480208fdf 0x82234c4690041 0x5cc010480599b6) (w 0x11b6236802082e7 0x82404d0550041 0x169c26940218c36 0xe9c56d8813028e))) (q (q (w 0x186e13c885489a7 0x79403f805f0582 0x90c719480d83c2 0x208605e8a2e901f) (w 0x2912419c21b166d 0x23aa426c5d51ab6 0xf547a148519ca2 0x3a430c1810baa)) (q (w 0x2eda44ec30105f6 0x213445548bf8d2e 0x67c0ca895712b6 0x5045778c2302f2) (w 0x40520cfc96312be 0x221a426c8ef1c4e 0x36f4470c5cf1e9e 0x218c4aa88611156))))) (q (q (q (q (w 0x2ab452288111fbe 0x135a48ac0071816 0x162c443843109e6 0x372c29881e700fe) (w 0x213448a895b033a 0x20844ab8a450fda 0x257c4b1819f18e2 0x3d3c4ab419d810a)) (q (w 0x79e4308b94833f 0x22aa298c19515dd 0x19402d41e783ce 0x20862ca89bc80b7) (w 0xc1c74d8dab1c55 0xf5a426c005058a 0x1912161cdf10586 0x1b0c32242998532))) (q (q (w 0x2edc49f49159832 0x255c1c988aa923f 0x2edc457439392c6 0x3e422eac5d51ea2) (w 0x21ac3e583f103c6 0xe4c1e785d50e6a 0xd3c358835100b6 0x184142825f149a)) (q (w 0x1a2c150828700ca 0x16d22eac69504e2 0x1752498cbaf209e 0x29341a786af1e32) (w 0x1a2c150828504be 0x24d616a8d168bab 0x3f7c4318e570e69 0x16c2ea88b307aa)))) (q (q (q (w 0x97c526834f06a2 0xa1c35882850d2a 0x16e0ec82a10d16 0x293476583290a2d) (w 0xa1c3148ab702e6 0xa8434586af050a 0x145e16a8f7486a3 0x1756426895b14d6)) (q (w 0x163409085890421 0x20a438683690b22 0x183c32682290c7e 0x17543168299122a) (w 0x1ebc41c86850c1a 0x3f4c39b87c310ae 0x26c44db89431fbe 0xa1c138869512e2))) (q (q (w 0x2d2c25286af050a 0xd440ec868b0542 0x247c4a5429980b6 0x48471f86c08b23) (w 0x16441b28369063e 0x1c343d786e70b1a 0x340ec8fd30e12 0x3a6c114863f0c7a)) (q (w 0x9c434a864d0d86 0x10a414386af050a 0xd4434582a11696 0x16e42b829900b6) (w 0x3de45db8a6b12ad 0x38ac16a83070bab 0x9c434a87c300b6 0xa8434586af050a))))))))) (q (q (q (q (q (q (q (q (w 0x175202dcfdf0532 0x21347e987cb0a2e 0x9c434a829900b6 0x1a2c3578285050e) (w 0x2edc4b1405b8542 0x2edc4bf42999d32 0x145c7a889308a2f 0xd5c1ee86c10a36)) (q (w 0x36ac526863d0962 0x1a5474d8e2b04c6 0x14357828504e2 0xf1c150868b050e) (w 0x29144088fd30ea2 0xa6457a830703b2 0x9c434a85910712 0x1a2c15086af050a))) (q (q (w 0x98e02d838106a2 0x250c1c48e8912b5 0x16c1c0835104c6 0xa84357828503b2) (w 0x2edc4de405b8d16 0x1a5402d899f13be 0x16e0ec868b04e2 0x1d6c131c85f0f0d)) (q (w 0xe047f085d48533 0xf5c7e48f3905aa 0x293429382c30cc6 0x2d2c25f82851346) (w 0x1a2c15086af00b6 0x17521a8c69504e2 0x1f2c16a86c31a82 0x21341268fd31832)))) (q (q (q (w 0x14138869506a2 0x293414c8527050e 0x2d2c25f82851346 0x76415086af00b6) (w 0x35041f743518d16 0x30641e782d50d86 0xb0c426824d12b6 0x1f2c41c86850c1a)) (q (w 0xd444db8fd30e6e 0x268c52685270532 0x1abc00284bf00b6 0x76414382851696) (w 0xa8434582710d2a 0x140c2d7828680b7 0x16c150868b1696 0xa8634582a10d5e))) (q (q (w 0xb0e6d481a70385 0x23721a8c07f168d 0x3cb21ebc8bb03d6 0x12c65e28ec31d6a) (w 0x12fe70f8bab11d5 0x38a28bc7ff10e5 0xecc1fe459182ce 0xb422d7c1f11272)) (q (w 0x175611d83010156 0x3ad231ecbc51d69 0x1a2e0ef80e300da 0xc5c4a6891b19d9) (w 0x1812358c4e905aa 0x32ac4a546c3902e 0x2aac04288631022 0xf1c0c08fdf148a))))) (q (q (q (q (w 0x250c2ed86b107fe 0x2aa2358cec3097e 0x3a7448e8709810a 0xaac0c0815f0d9e) (w 0x10041ff8db718ea 0x3b0c25f89430bb6 0x1c22358c8a90d62 0xc5c182891d0302)) (q (w 0x250c45485db0d62 0x221225fcec3097e 0x12fe45484bf03ea 0x22a425f81eb1191) (w 0x10040b580ea897f 0x10a42b08ba282d7 0x12fc0fb89388ac3 0x3fc475e44bf9152))) (q (q (w 0x5b475a8beb1272 0x2fac49c46b1897e 0x6c475e868b0e13 0x3a403686b10232) (w 0x2faa345c4bf01c6 0xfe4475893920ba 0x1b40dc81b1022a 0x100449c46b1897e)) (q (w 0x5b475a870d97d6 0x37425f806d0d62 0x24561ee8ebc909b 0x24e45f58a691d69) (w 0x5b44f9804b122a 0x12fc49e894702ee 0x247e2588bea8097 0x46475e89319272)))) (q (q (q (w 0x1a2c42680e10096 0x294475404b897e 0x454386868b813e 0x36625f804b01b2) (w 0x17c082802d11d5 0x364199816d0e1b 0x12fc49e8947109a 0x24540de40d98096)) (q (w 0x1002426c4bf01d6 0x2fac49c884d01aa 0x36475a88eb020a 0x356025816d005a) (w 0x17c0ab87ad037d 0x3404f806d0146 0x12fc0b6802d01aa 0x3af438440d58096))) (q (q (w 0x36435880ea8e13 0x46438440d981aa 0x45434580d9097e 0x12e25f804b01aa) (w 0x3af46d385e1038d 0x24f44a383a9075e 0x3560b48163097e 0x24e406cc91f097d)) (q (w 0x12c625884be8bc3 0x17846db807701a9 0x23aa06ac04b097e 0x5bc08a81b120ba) (w 0x12fc03680d51d6a 0x1dc6db893917d6 0xf820d8c04b097e 0x18f45f545e18546)))))) (q (q (q (q (q (w 0x1c340de463d897e 0xebc75e8da701c2 0x1ac60ad84bf0752 0x12c358863d1271) (w 0x369c1ff41b18362 0x24e41d78ebd0c7b 0x3540d8903901b2 0x6fa025c4bf0096)) (q (w 0x76408a80d581fe 0x369c49c8beb0d16 0x18415740d9897e 0x46c08a842f11d6) (w 0x12fc49e8947037a 0x2e8c06c892a80c3 0x2b40b881bf01b3 0x2fac3458137022a))) (q (q (w 0x1846d38939076e 0x12fc49e89470442 0x4dc06c817080c3 0x24e45f5868b015a) (w 0x6f40df834f07ba 0x251c0308ce10232 0x24e2030c4bf127a 0x18419f8beb0c7a)) (q (w 0x10401d8043097e 0x18602580d301ae 0x12fc0308d491261 0xeda030c04b01ae) (w 0x369c49840d3869e 0x3660258041097e 0x2fac49c815f07f9 0x6c602580d90962)))) (q (q (q (w 0x16b2157cf831b6d 0x251c15781710ac2 0x12dc27142af927a 0x3fc3f8842f146e) (w 0x23242d78061055e 0x12c45f5893901b2 0x10c4a384bf1a52 0x1860d8893d0096)) (q (w 0x4640b28ebd07f1 0x36dc1fc41b1897e 0x1840e3807701b6 0x12c45f589390362) (w 0x12e25f804b01b2 0x31541338eb502d9 0x7bc46440619b42 0xff46d3806101b3))) (q (q (w 0x1860258885097e 0xf7c0e382a507fd 0x18625f80611b6e 0x1840d8c1f91271) (w 0x2212030c04b110a 0x23aa157c04b0362 0xede49b833f15be 0x22140f788c91f4e)) (q (w 0x339a258c4bf0096 0x5dc72188c71716 0xc4c1348267129a 0x6f46d383af1b42) (w 0x2a34544807f00ae 0xa3c0ca8df9123a 0x24fc0f788c9000a 0x221425f82af0962))))) (q (q (q (q (w 0x3fc2d640578096 0x5b40b790590766 0x7946f280250836 0x12c402b8eb511d6) (w 0xabc0f788c91f4e 0x12c44284bf00c2 0x3d1c68a8132804b 0x25346bf8aa51292)) (q (w 0x5a416a8eb912a2 0x12c1fe83ff0766 0x6cc08a88eb0232 0x37944a181e1004a) (w 0x22140d884bf1d6a 0x7e444240578096 0x231c67640618096 0x10046d38313129a))) (q (q (w 0x56c030893907fa 0xa3c0ca891d03c2 0x12c44284bf00ae 0x221406c893f004a) (w 0xedc46440578096 0x9408a805703de 0x9625f804b110a 0x18fc5a584b909c1)) (q (w 0xb442858f631db6 0x418c4b4404b815e 0x18613f8fb880af 0x182206cc1c512b5) (w 0x18120d8c7c9152e 0x29546d241c589ee 0xabe03f88ef1202 0xc4e00580111f8d)))) (q (q (q (w 0x3aa1dbc0152005 0x5da187c30f00ee 0x3a20dcd8d0076 0x209a258c3a9075e) (w 0x7bc00b44bf83d6 0x16b63c58e208ac3 0x29622d7c59519e9 0x23cc477463d819a)) (q (w 0x1a8a345cd6b178a 0x233a358c76703ea 0x2c0088015097e 0x1c260f588b2897f) (w 0xb944f48ec311dd 0x10d4319470d8562 0x173c3f3443588ca 0x109c3138da28c67))) (q (q (w 0x209e27486c2884f 0x213600b81f911dd 0x109a01ec03d02d9 0x91416944278c4a) (w 0xb8c64f48c7816e 0x31041a985a2922b 0xd4e18182fd2042 0xe941cd8f3d1ec1)) (q (w 0xe241f8439b884e 0x3f4c3e583ee884f 0x24761e78ba087df 0x40a48fc0851389) (w 0x7644d94931826a 0x22540fc8a9b129f 0x3b5c27482d50612 0x388c31486270d92))))))) (q (q (q (q (q (q (w 0x257e1128223043e 0x9e46528c77116d 0x27142e78eaf0906 0x76404289b30856) (w 0x88c10f8e23079e 0x142c06e8995044a 0x3b5c27482d50632 0xf8431486270d92)) (q (w 0x3b141128223043e 0x165449140dd92be 0x173c4a743198712 0xf3c06e89c907b2) (w 0x88c112821f1c46 0x41c476240dd923e 0xffc3b382d51efa 0x205c4a3860509fe))) (q (q (w 0xf1c7e9879b1fbe 0x7644d985cf07b2 0x2144e280dd058a 0x10ae1128223043e) (w 0x18ac4e88cc11c71 0x3f7c421842b0b1a 0x173c1ec83c70d2e 0x271406e81d91366)) (q (w 0x13fc54e442b810a 0x270469b8f7d112a 0x18941ec83c70856 0x26cc7ef85cf0c4e) (w 0xb1404289c503b2 0x3d72215c21f01ba 0xc1c7628d3720e2 0x10ac4e48ed705aa)))) (q (q (q (w 0x189c3128fd30f36 0x3741628223128e 0x2144e2821f044a 0x380c0518fc681bb) (w 0x165428b8572843f 0x15546b288d311c6 0x146c0908d6d0a6e 0xcc2111c1d90212)) (q (w 0x89606e82611476 0x1382111c1470445 0x2c8a130c0a3146e 0x2bec605433180fe) (w 0x155433a8c288857 0x28dc2858509073a 0x1ffc00b84e50ae6 0x2c8c43986f500fe))) (q (q (w 0x1f0410a84930a36 0x86410b840303fa 0x377228bc0dd0822 0x154484643318662) (w 0xcc476285171646 0x10440908143124e 0x3740a382230212 0x10a41a08a028663)) (q (w 0x14ac21745178a6e 0x104412583a117c2 0xb428b80dd005a 0x424198864b041a) (w 0x124c0f88c33028e 0xcc60a382230212 0xb1424e821f09cd 0x2f340df4493800a))))) (q (q (q (q (w 0x1410f8e0300da 0x6fa24ec2c51f22 0x127228bc05d00ce 0x124c71d85370aae) (w 0xdc438c810e8927 0x2c1c1698b790d8e 0x10946b6800510f2 0x4240a385370aaa)) (q (w 0xcc4033806300d2 0x22cc13c87fa80d3 0x2bec2dd895b136e 0xfec7a4876d155a) (w 0x127c0348ec50a2e 0xb1428d812108fa 0x155c71d82230926 0x4240a383310a6e))) (q (q (w 0x3b141cf8cfa80d3 0x1a46b88d6306e3 0x51c19884930242 0x982034c1090446) (w 0x764034422381ba 0x98675b8a4480d3 0x84428d83318862 0x1a6034857f0242)) (q (w 0xb401a85c109cd 0xe7e034810902ae 0x102a212d06f12d1 0x55c0168035000a) (w 0xe7c29b842900d2 0x403c304439f8212 0x6d60da8f2a8817 0x1fda249c1ef1121)))) (q (q (q (w 0x7bc0eb449d8ac2 0xe7a24fc89b12a6 0xb45cd452f8a5e 0x14bc2bf81090fee) (w 0x16d22aac085073e 0x15fc28d8e830ffa 0x14bc522881111aa 0x3cac5644557873e)) (q (w 0x1fc05a8e6f1d8a 0x236c08485550aae 0x1fda2aac0691192 0xbd41128b6d145a) (w 0x15ec08484110aaa 0x155606e839f0afe 0x30cc6d78be10db1 0x15fc2bd904d0c5a))) (q (q (w 0x1b746b345578822 0x18b4239c6d908e6 0x2d7a2dac41105ea 0x142da8da50dba) (w 0x1a408482f50aae 0x15542bf857b209a 0x3e422aac39f0822 0x3f5c2b4457b8a2e)) (q (w 0x28dc051822300da 0x2c8a2b4c0dd0822 0x35e22dac1211f52 0x1fc67d8ec50a02) (w 0x145228b230ee2 0x18b405a84728c4b 0xbd42088a370c4a 0x16d451b837101ba)))))) (q (q (q (q (q (w 0x1554042852f0242 0x10441cf857f05ea 0x22621b8c0dd00d2 0x2224449887f082e) (w 0x1dc424f81ef08e7 0x464784449f948a 0x358c28085171f72 0x3b12312c0dd016a)) (q (w 0x380c6dd8625093e 0x2142978121146e 0x15fc17a82250aaa 0xdc40128411073e) (w 0x2c0a112c0dd00d2 0x127e7018dbb0c4a 0x125402e8fd7085d 0x89424f80a30446))) (q (q (w 0x15fc17a80850a5e 0x3741b88411073e 0x15a424a85e2844b 0x2242111c4110446) (w 0x20440f7849f96c2 0x8942e48223148a 0xbd42aa852f0a36 0x88e1b8839f0afe)) (q (w 0x2e6a112c1450ac1 0x4841128b2300fe 0x214297857f0212 0x8961cf82230aaa) (w 0x28dc2aa857f0b69 0xe7c17a8411044a 0x15fc272437181ba 0xbd42088225146e)))) (q (q (q (w 0x154a2aac0dd073e 0xb442a881504f2 0x424762855500fe 0xbd41118557010a) (w 0x1a41b88025073e 0x1a40578b9a80d3 0x2142978223044a 0x1be2034c39f0afe)) (q (w 0x88e46f88cb108e 0x1282112c13f00d1 0x35e476243718b82 0x2e5c40f8e44873f) (w 0x10a424885368a5f 0xdc604283708853 0x124672b84e90e9d 0x10a4250806715bd))) (q (q (w 0x21408480690282 0x15dc09944298b82 0x146c09084310afe 0x146c09082608a6f) (w 0x8942bf81330862 0x240474a84de8aab 0x10a42aa810903b2 0x155405984e68aaf)) (q (w 0x155a2b4c0690852 0x10a40348569175a 0x16ec48044298aaa 0x76c273847d0b86) (w 0x1a4084851b02f2 0x1556042885483b7 0x76c0f1807f16aa 0x2004408879b0a6e))))) (q (q (q (q (w 0x941188a451fa6 0x53476282250852 0x9220edc0690212 0x4cc28d81210662) (w 0x5340ed881516be 0x894084820d00d2 0x139c1d083708213 0x1a408480b9006a)) (q (w 0x48419889f6806b 0x50409980350a36 0x14ba01ac22500d2 0x1684518406989fe) (w 0x225a084c0dd0afa 0x76e46d89b52146 0x232401280ef1285 0xc3402f8518844b))) (q (q (w 0xa9418581bd038e 0xff41ff815b0962 0x217c36042a581ba 0xb144c78331810a) (w 0x5dc08d86fb06e3 0x3c20083b104ce 0x3fc415283df0962 0x140ab803518be)) (q (w 0x40da152c0dd058a 0x110c1b8842f0abe 0x4406e8c5f0b02 0xa9402e849500ce) (w 0xb140028157006a 0x441998a6680bb 0x422152c0dd00e6 0x58450682a500be)))) (q (q (q (w 0x1742be815d02c6 0xb1400281570022 0x34040d0405d81ba 0x38c07084bd0622) (w 0x66c02f8073216a 0xf7c35742a581ba 0x6dc04281a1098e 0x66c152851507fa)) (q (w 0x44506807300ce 0x2c6406a41b781ba 0x3740088a0d00e6 0x5740b18161036e) (w 0x174162800502ae 0x6de0af8eaa81ab 0xff4152c0dd2195 0x6de0af81b70667))) (q (q (w 0x6dc0bb8bc10961 0x3f4a0dbc0dd01aa 0x16f407f43718f36 0x42d406281c300d6) (w 0xfe417c80710536 0x135c7a282be8537 0x29147e987ed0f36 0x11ec21884490853)) (q (w 0x1cc28a8d7f085e 0x37ec0ec80ff0386 0x2c9413482ff1d8a 0xfe416a829b001e) (w 0x35402e81570022 0x46c08c815902b6 0x3741628005036e 0x11ec218842880e7)))))))) (q (q (q (q (q (q (w 0xa6e16282d504d2 0x11ee21682b313f1 0x2b2411881b52159 0x1e6c377822503b6) (w 0x2e245228fd30ee2 0x484162824f0536 0x3b146fd82a5000a 0x19b20dacd7f0a2a)) (q (w 0x145415281b50892 0x125c142806a836b 0x135450e41db8e46 0x1ac23e8a450fda) (w 0x3b146fd80c5050a 0x16c26342259afe 0x314112849900d6 0x6d421781db0a2a))) (q (q (w 0x3741ef8011018a 0x35402e81570f16 0x1408d815902b6 0x6e40dd82a5058a) (w 0xa9460481b700e6 0x16e0db815b00e6 0x6cc2588eab02ed 0x1ae06e83df054a)) (q (w 0xff40ad80ff0341 0x35402d819b00d6 0xb14002815700ba 0x1763388a7e80b7) (w 0x12c2035c3af153d 0x16c035833313fa 0x764480405b81ba 0x3b1404c8c950316)))) (q (q (q (w 0x23e43e084030fee 0x386a039c2c511d6 0x1ca04cc0dd15a2 0x26402d8121028a) (w 0x27f46c640738752 0x374162807302ae 0x242b08b2280e7 0xc347528ec51bf6)) (q (w 0x4840398307062e 0x1ce06e83a900b6 0x55c55f87951eb9 0x3c7c78d8561010e) (w 0x3a9476287670012 0xc1c18b830d1d72 0x37409082c505aa 0xda43d78fd2818b))) (q (q (w 0x55c55f8f5d0462 0x246db8f1f1e36 0xea41c08121058a 0x19f410b40d581ba) (w 0x27f406a4177828a 0x1cc06280991d8a 0x3fa039c05b0752 0x126c6e340c58bbe)) (q (w 0x10ba06acb9d1fa6 0x37450641b581ba 0x6e606e8582836f 0x28aa0ddc0dd149d) (w 0x37400941db81ba 0x3e06e800e8027 0x365a004c0dd0011 0x3742cf422581ba))))) (q (q (q (q (w 0xa1606e89f2849f 0x351a14dc0dd1a51 0x374492430d81ba 0x100e06e8c788667) (w 0x31a217c0dd145d 0x3745e140c781ba 0x126e06e8b6c892f 0x386a25ec0dd1b29)) (q (w 0x3747a0451581ba 0x101606e84048a5f 0x30fa29bc0dd1cf9 0x374235455781ba) (w 0x157e06e908488d7 0x28da2b4c0dd1745 0x37411c457781ba 0x15f606e8f1e8473))) (q (q (w 0x2be22bfc0dd1b19 0x3746dc458381ba 0x168e06e85a28b3f 0x5ca2dac0dd1771) (w 0x374236417381ba 0x16f606e889c88db 0x106a1dbc0dd076d 0x374258441b81ba)) (q (w 0x37606e83528963 0x40fa1a9c1190379 0x14522e0c3c702f2 0x177e5dd840104be) (w 0x212414345e393fa 0x1fe42914625859e 0x3c9c130853f01f6 0x31ac02680950872)))) (q (q (q (w 0x15347cc46279646 0x305c1ec8fe31616 0x18a609785748a9b 0x2f642dc8e590996) (w 0x2044400860109da 0x3fc42d644cb948a 0x13d483545ad95a2 0x177a315c93314fa)) (q (w 0xd486b466d95a2 0x281c127867198be 0x19f61dc89fe8ceb 0x2663c58ff10131) (w 0x1b1e14d81990381 0x3792364c0bb0805 0xc0c16846dd827e 0x10242038bdc8607))) (q (q (w 0xb7a203c1d912e2 0x412c16f44098b1a 0x1bd604285c68ddf 0x1e5633882851571) (w 0x28f41fa8e0d03ad 0x6240ea47f98f96 0x8ec1814189811e 0x62c2158bf68477)) (q (w 0x23ba181c4831196 0x2d52215cbf3178a 0x18c680584d90c62 0x18c4215cee50855) (w 0x3f4c77b87ed0f36 0x19ec2648393148a 0xc0c241827912c2 0x3dcc12c8dc48c63)))))) (q (q (q (q (q (w 0x37cc34589591d9e 0x2d6c181867b0726 0x132480584831dee 0x1d443d78553012e) (w 0xa5c439882d1fa6 0x9e41188b9d176e 0xc0e4b086311272 0x132433d82790725)) (q (w 0xbc40f68d168727 0x162c221861283db 0x35ac5fc46318a66 0x14be14e852e8cf7) (w 0xc4a3fdcaaf03a5 0x7e444547fd802a 0x289c6c9481f92aa 0x113443b813290f3))) (q (q (w 0x1744433487f8862 0x278a444c6171442 0x22564b2894d1fea 0x1f0c7b88fe91fc5) (w 0x3a6437c489d9fbe 0x24439c48b39336 0x2baa45bc407012e 0x3fa41b48121170a)) (q (w 0xf94439874b085a 0x752469c94d0562 0x21144a082c100a6 0x335c66e88d30446) (w 0x23341b480f50672 0x31cc3a58ac10ee2 0x21cc39b8a45113a 0x24444e382b1085a)))) (q (q (q (w 0xf947f489e3129a 0x14cc4124223880e 0x2fd421780a30152 0x2c8c2fc81210266) (w 0x10b65228771129a 0xd9442283390e81 0x10b415b808d06d2 0x1d2c16b8b8d05ba)) (q (w 0x271c439889d18e6 0x3fa44f1894d1222 0x88e203822307ca 0xade2dc84e91525) (w 0x7fc102905b1211 0x17e62ca860a885b 0x13b40c488450695 0x291451086170ee2))) (q (q (w 0x205c496489d880e 0x11343aa48cd8ed6 0x234e5f289648eab 0x3f8a48fcf071b91) (w 0xdca492c9651492 0x1d441f983f104ae 0xd9c79a43f38f96 0xdc452c4367880e)) (q (w 0x2d345ce492793b6 0x101c39b8ac116aa 0x253e1e383be928f 0x254e1d783a90359) (w 0x77a3b2c7650529 0xcb423c495f815a 0x181c54b823292cf 0x22f452181f71eaa))))) (q (q (q (w 0x278c1628a4912ca 0x25fe042909692e3 0x64c085847912e1 0x7645728179021a) (w 0x3e6c5724479826e 0x5e44bf8aaa92e3 0x22f47ed8ec507aa 0x5c24bfcae50326)) (q (w 0x260e2c6876f0766 0x132e7ef84cb0d85 0x24442b389831112 0x22f40bc89b9138e) (w 0x1fb45de46c39336 0x162c0428a450862 0x266c0ec810d1372 0x79403f86c31356))) (w 0x64c0ec8101026e 0x25c423c894d15ca 0x47992fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60153936233631116131000414576891387918),(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(16,69822255308818909634895902),(17,3357640723524913201178),(18,12214255649),(19,72845455409661261185933454),(20,136903090692231),(26,14161666199),(27,3357600186179390791702),(30,828755250236260487),(34,2398328961400091959318),(37,596757828733772546724802691217),(43,1116998270368808993),(45,7121154867514808877195),(46,1121528812796313769),(48,932341891634405515),(52,4169446095849487859729),(53,16174817449),(55,936862535705043083),(57,596745436432401697240945713298),(58,12618117938602933084182),(62,7121258451406152687760),(64,277330306792439746886575341625),(66,235),(76,106114684674205),(96,127005874454574),(98,995413728974971037),(99,98968060395688),(105,9150449855604658192552),(106,69520835506133846121111594),(108,981890282352541723),(110,9187564043225642967215),(114,1117024664419754118),(119,409871548703563798),(120,1657386792460492817),(127,121510666363086),(129,126456119214201),(131,118761685672083),(132,977399330532155534),(135,9150621008333282427014),(136,824256598410469415),(139,136904768495797),(142,8486430074260350001227),(153,14362787926),(154,1053956124540526727),(158,981880936705785991),(166,7637740263871517638790),(181,8006823782827122892940),(185,1085494516138827951),(187,7969961808880301392010),(189,30226503095043413757911069),(190,981883686357368922),(194,856757880895007686586643243027),(196,10551947481160811274251),(203,70729318608409156213883014),(206,69823399047483876339875872),(207,7600923300078620508177),(208,66498963705984343874896018),(209,614090803557945502307043065990),(214,1080962878159519856),(215,208914994651196),(216,176477790928928),(218,116561924391106),(219,119311441690818),(220,968389382297403539),(221,118211191816327),(226,1585329197416120397),(229,9150638968851023798327),(233,1288047087694594070),(234,1288047087694594062),(235,1288047087694561294),(236,219),(237,9150666051479267770566),(238,118211392823431),(243,114860719424524625187266624),(244,8855473096552094556231),(246,508942495779119121),(254,80273610948643),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(263,17780493412830554714572116175968657442),(264,1753174),(265,14905419600110310195234),(266,873791246241448070),(267,873793445264703622),(268,873797843311214726),(271,62568995426430379329896481),(273,5030631855493097532009655514169375),(274,75264524655613069059784898),(275,107214464712872),(278,100617059360889),(281,129361814882671981649723418),(283,264949999373022193508054982670),(284,8633900484195738050732),(285,1085494515534733454),(287,1085494516071604369),(292,8523413684433464967302),(293,114363102060679),(294,1035927981128999046),(295,1121515618656944322),(303,128655277023401),(304,47834259308566),(305,9187532517478629826741),(309,9150670554527931367533),(310,128102769434758),(318,262473513392659557448776220682),(320,1058442131310518414),(321,594282250333222840224126910603),(322,121510599205058),(323,128654404575370),(324,128654538793098),(326,8043708243432174190624),(327,96217939026059),(328,172630640795674),(330,25942769225122153660669548427196984680334556897306),(332,9187564044875044675765),(333,995415927595483293),(335,1040432681274695731),(336,1941675),(338,869298643206905995),(342,481935193277063238),(343,5801308951070501670040342881190022),(346,409863303372996639),(347,856717076402198422209696505882),(348,118761685508243),(353,66498963705984343874830474),(354,1581239),(358,792729752825872427),(364,62126769299473),(367,114859759901112006355722272),(374,55010072688448971338891281),(375,292764765259038737),(377,6775032974612055878588697816588305),(378,14430150867),(385,69520318659500675223257135),(390,136903761952962),(391,8892267487368790024328),(393,878307491057909793),(396,4464621020428722692128),(397,8855306451275415355536),(398,1085495067438080145),(402,1378131176279400466),(403,12282405011),(404,12282405043),(405,1099002568322228371),(406,12282388627),(407,100067639189650),(408,134155855347890),(409,968386083359834271),(411,9150301219222755262584),(414,190221619118111),(415,6715331001493094449206),(416,129208120033446),(417,7707612787641750145155759992275010),(418,127243722429311588778786836),(419,2089335804690251615226250368565254),(420,13893132430),(421,14315123812294747291714),(422,1035945575932190859),(424,113812741693455),(425,846776246285320332),(435,5801016760042665554891028906033169),(438,932352336927637648),(440,303),(441,777456570030575202079691063336),(442,1040449725315604627),(445,105563586428961),(456,113811735502881),(457,58034195207588390975832111),(458,1585317102519705677),(459,91282533240844198563004430),(461,75264155630656302309892268),(462,9150548929847785488473),(463,8486322022506594091054),(464,113813212414094),(469,2271899778576889718031463504797730),(472,136903694753961),(475,968386080607985800),(482,58827899027503),(491,1053929184693141537),(492,62129588371516),(493,1441187618644819997),(499,409868250168680467),(503,35738154893360),(505,1072086299564976659041660256288),(507,856725236946700783730016108570),(509,10552519480644684996630),(513,968387729405624455),(514,7121253956603356496011),(515,67),(516,114859759901043836433473568),(517,12987489691780497276944),(522,264949393987779687757891518495),(523,279806791333816716014666399775),(524,4362420250),(525,7969862729138542092423),(530,9150449799522517778464),(531,11806461178467179749408),(532,569514684465960249142689521678),(533,7084373970457988309056),(534,1612415116274950179),(535,1040449725315334286),(537,297137346941367964621597106216),(538,13208332681419567013961),(541,103375480398456633684475911),(543,1945599024791339022),(544,846849518089030855946956030024),(547,74961407666921881160179847),(554,8671014676764995207368),(555,1035941177416278150),(556,8486466158589753508040),(564,1121528813870309552),(565,995414828620832910),(566,9187564043225643221160),(569,70727473618686032688177168),(570,9187577558973266985127),(571,7121271957256628469894),(572,1080970024112513136),(573,6125881981041610913950252172304401),(575,17044175241230),(581,2211005499581924213504224828604426),(582,12175328513094859710474),(583,827043686533867342118183862342),(584,119860794458144),(585,981863889644036127),(587,977399330801049742),(589,1085484072456282306),(590,5829828732011913723937),(591,104580126825650490355998736),(592,1053962173263995018),(593,1053962173398212746),(595,12175256457150223441930),(598,1116979578671136801),(600,106115288629387),(601,8523229028602338467990),(602,6789226010844420366362),(605,136905372475561),(606,121510599155912),(607,107212988186657),(613,16617216154326671093036606708982751258),(616,1040432681274695839),(617,16711868599),(618,1504246261309063182),(619,1504246261309030414),(620,1504245711217672206),(622,50033148305437),(631,36574175403863393710907425),(634,75264524655623513480536238),(640,8634058125027579355278),(643,1085496166949920910),(647,132504104607790),(649,117112015798416),(650,810744701695393960),(651,990903528989032587),(652,8855432564711244300430),(656,1085495068377850032),(657,1522266157712302098),(658,63779258589276),(659,16712114357),(660,4464526432741584273439),(661,14698586323),(662,14295916691),(663,103915929821352),(664,788217356501565579),(665,14430134419),(666,1017930627868450997),(667,1085484072456175761),(668,1085463729074856075),(669,69521130730622216217723014),(674,1117012562408628251),(675,856725237389638850569405431838),(677,1085474174569537681),(678,297139765530949006724711071776),(679,981890277789138976),(681,463901001343385614),(682,80273610948714),(683,810744151738220686),(685,136355885293748),(687,98967926169768),(688,5387097863744825597983),(689,52174227238944534280821267149520715782),(690,9003002018649834406045),(692,8154379721568582549652),(693,66497635499878090183688332),(695,1062178850905948235338357096462),(696,4746653365566915461945483857084550),(697,1540279456911474710),(698,1540279456911376406),(699,954878033860771985),(701,66498410321676530493775905),(702,98967590600871),(703,106115288629383),(705,8892375600152152965314),(712,8006823758635786682508),(718,16712114389),(719,69823546711526053099217038),(721,9187564043223227007144),(725,136904701452471),(726,869290945954422814),(727,544997684231725112),(730,869298643206906003),(731,1558330689396105298),(732,1558296054712582170),(733,1558295504352788506),(734,810745251450986635),(735,128657693171867),(736,103914251575343),(739,1053960524197716115),(742,15772475619),(745,481935193746874447),(746,1040427732532715665),(751,1053948427489370284),(752,105565801316529),(753,8892384591955493249181),(754,136903694753973),(755,1585329197147226129),(756,7785373756),(757,106394622638975222121422880),(758,299615645351229325294250237986),(759,13024270572896614318160),(760,827014676889565655717609332750),(761,12765628834750780792858),(762,911196411547415061556288290863),(763,100949106358957323512569887),(764,1585333595127021600),(765,74962034874184199735730190),(770,193520221225040),(771,193520221224992),(772,193520221159456),(773,193519952724000),(775,23757373539),(776,355810211233259546),(777,1035946125620854931),(778,107214665932886),(779,6174736416),(780,284383376665043029740690932085664414701098655478612002),(781,8633733827916961538091),(786,8633945517992921120906),(787,2089311044680244881554148635697174),(788,12617969311017995788295),(789,616566986052668330417799479470),(792,1035946125285310611),(793,981890281547472929),(797,1085496168627699915),(798,91277847348954237784825873),(799,128106460790951),(801,58337312398983898606993441),(804,1044962121573064870),(808,30226318708694410943070231),(810,13960339651),(814,277330306866150144393750085666),(815,297137347494716228791800496162),(816,136902151102609),(818,1085494517279613073),(819,11806780985167745253406),(820,103916131229862),(821,1121523315305357481),(822,1053948427489370269),(824,127008090284239),(825,3394610782212651827231),(826,9187564043225576104130),(827,1117020816129196200),(828,1117024664621220008),(829,968374535870193809),(830,93694961028352953788129307),(831,5276178668384908738591),(837,7932964730245274017856),(838,15906463915),(839,8892267498366054039708),(840,936862533691949198),(848,472903802216063014),(849,810742502202245148),(850,247723820377620494),(852,8892267487368790024334),(853,172627688046618),(854,1080994218401472654),(855,131957302050988),(856,6641602578040793202721),(860,1414180315135885343),(863,8855364976076176875535),(864,134155586912434),(866,66526561099808),(867,66196068195332123476000915),(868,968387731083411591),(870,7158160946752088260742),(873,62128581517344),(874,2007267),(875,32342160285472444838887455),(876,571993285735001815661434486886),(877,16443400371),(878,120408805466269),(879,1859763),(880,72844901894741361357668368),(881,15235440819),(882,1121528813870317781),(886,1675405039931916340),(887,940940827136052750355679158304),(888,118761685704851),(889,9150670557827942711496),(890,118211393020051),(891,1540340479873966102),(892,508942495779250208),(893,136355885252788),(896,16174932169),(898,14429905077),(900,981870486713802783),(902,58034306063719059505422383),(903,5829873747664134955068),(905,247607957162471252242194317318),(910,515045622238861879591110434838),(911,7158165463546727735434),(912,9150602993386829324466),(914,34156102421726247030218812),(919,114856808354500722469601358),(923,424),(924,14351864145614343323654),(925,8486466158039661658246),(926,14499438098204019736582),(927,14647012050793696149510),(928,14315123789751604543522),(929,14942159955973048975366),(930,15089733908562725388294),(931,15089887040847405711394),(932,1585333595462623264),(933,3449143),(934,4169446089803314757649),(935,6174670880),(936,3547451),(937,927847086018904097),(938,74962256293718162717466831),(941,1121528813870047413),(942,14462634693044599930886),(944,3186971),(946,37634782323769377006299027088927248837582017241114),(947,810742502202146832),(948,3514653),(949,3383583),(951,1117024663345430617),(952,3514655),(953,62129386946608),(957,3318049),(958,14499591230488700059682),(959,14647165183078376472610),(960,14794739135668052885538),(961,9187564044875917033617),(962,7674777866107433869448),(963,1121520566660423861),(964,411078048925814595148352666896638757109794),(965,12953444521),(967,1040450275608092807),(968,70728027169676516144496746),(970,8523391175782854901954),(971,70728027219216661935603818),(972,32342123342444149682331662),(973,3547439),(975,2028399432408039214169089823227920),(976,199018853261347),(978,30225137972940911122120722),(980,4427745545029807398930),(981,3187043),(982,14832820430),(983,3547447),(984,297135834935421606908995633186),(985,69823841881953629843873951),(986,7248511041),(987,3383611),(988,792351447766887042228163149856),(989,3984978645767348936730),(991,486439341317767194),(992,80273610948709),(997,3547457),(998,30790016974870),(999,12885663808),(1000,3187015),(1001,3285347),(1002,14942313105852063088706),(1003,15052993570294320398402),(1004,3318091),(1005,96768768565387),(1006,262473514573395310948597170186),(1007,932345739991900206),(1008,3318099),(1010,299615645461887276137289482254),(1011,981890281547448353),(1013,3481935),(1014,3514703),(1015,120411020517526),(1016,14430150806),(1017,3187027),(1019,711649014735487006),(1020,1072108970650359255324858507286),(1021,2213798457623762386966),(1022,107215269904417),(1023,3449175),(1024,3514711),(1026,120410952818823),(1027,1053939081573400742),(1028,16711876789),(1029,3357676757268660740110),(1030,747786511755557377502876131366),(1031,1040432130981879955),(1032,3514715),(1033,136903627563186),(1034,1035908187906162790),(1036,9187577558973267247304),(1037,7379494858986439647366),(1038,1080992564033462302),(1039,107215269789729),(1040,1117012560395837527),(1042,1080944184179867760),(1043,226513421828184),(1046,3449191),(1047,3481959),(1048,1040445326933483655),(1049,1085496165473321129),(1050,1085495067438227601),(1051,32644945142697761582735374),(1052,3481963),(1053,32644945174223510810738702),(1054,1121528812863619241),(1055,544759209186050283942687490193),(1056,1116972981198831736),(1058,117570471175457090184601610),(1059,9150449851754554531870),(1060,106114617548942),(1061,1657386792527913033),(1062,7084207329024163233825),(1064,7932816104309470052406),(1065,297139765567842494871593426978),(1066,1053922586415644778),(1068,3449209),(1069,10551929453568162258970),(1070,13355951674953587875887),(1071,15705358563),(1072,14021083914120836374557),(1074,1630361895557480459),(1075,1080983771161509969),(1076,9187514482735061278822),(1078,13355951674954057736271),(1079,3383631),(1080,1058459725644046478),(1081,420),(1082,3394610777812726177814),(1083,396364600662482975),(1084,72543592822071887384543262),(1087,69823103931107737904537631),(1088,114363102478407),(1089,594281949061138232290790604830),(1095,14362001441),(1098,96723216235200369814011936),(1102,2028466292051599846406918072688663),(1106,3948067152569081397327),(1107,69823399006950929938399366),(1112,100616656552071),(1113,5030631855191235327246594361122848),(1115,14351922699557398528015),(1119,508965587872505898),(1122,1040449725315375251),(1123,1040427732599824519),(1126,157786026213408),(1129,1080969474289303585),(1132,70726329902555008782991400),(1136,7084198292683890360352),(1138,136904701575337),(1139,69520909405706185534914662),(1141,819735405792378934),(1143,864771402066083904),(1145,118208171483271),(1146,1053921484755968033),(1148,927821796849270862),(1149,1080949682140225564),(1150,119857371906075),(1152,981864992377716826),(1153,114856808354507317928738876),(1154,1504264403250921486),(1155,64080595611984007657504902),(1157,2454431560583041301546289728946210),(1159,118209245339793),(1161,8486466157489234174016),(1162,35737282256913),(1163,105563586011200),(1165,62129588273200),(1166,12886179901),(1167,360331405596942367),(1168,1067467474789310662),(1169,4464621020978478514208),(1170,8855301932278463528992),(1171,8855491059269262237710),(1172,824258248148435080),(1173,136354006221005),(1174,193520154116128),(1175,1117020815256895700),(1176,8634112168222101201017),(1177,75264524655623515695136942),(1178,97311141593120),(1179,13892837511),(1181,194068164837408),(1184,122406174417886809864421391),(1187,17780452845531537844068355078585835538),(1191,172636009545770),(1193,1080970025857548400),(1199,932332544376094865),(1203,136901479809171),(1206,264949999373134787348036583455),(1207,14497112150),(1208,1080951331609247837),(1210,113810125070475),(1212,103916064104594),(1213,614090803558139176332473483398),(1215,1080977720693907568),(1232,104579020079579251822182474),(1233,1121528812326477993),(1239,14430052487),(1269,1504246261309063238),(1270,12322934004626561294410),(1271,927828394523099279),(1272,100615448510494),(1274,1414189110893363247),(1275,113812742332555),(1277,4464621016580431929376),(1278,132504104575133),(1280,1288079523354763286),(1282,6420237140058287759494),(1284,1058459725644292241),(1285,6107562016),(1287,1585315452715278367),(1288,11476107290),(1289,1035947767907999771),(1290,4169374005818715938830),(1291,972895727549309064),(1292,6494033123002691993736),(1293,66528238829624),(1294,8043708244531685752910),(1295,74962256293718162583183510),(1296,5906235424),(1297,1080977170870444062),(1298,8855473062466563047456),(1299,1080950781651853342),(1300,100615380738099),(1305,1116999922856960055),(1306,62481180615026832144998639187232489519),(1308,30225248662412552969740306),(1310,3547423),(1312,981890282352754721),(1314,428),(1315,11806425149670160793647),(1316,1080969474155085885),(1320,113811735699591),(1321,1288079523354763278),(1322,1288079525569355790),(1323,927847086824210465),(1324,1360145914559586318),(1325,91280319559469721832374286),(1326,4464526447035571208224),(1327,7637848342013284106256),(1328,968374535870169230),(1329,11437526296992653131814),(1330,108205650081569638412247110),(1333,175926222979120),(1334,136355885252793),(1335,208915330334773),(1336,132506722082992),(1337,72541415948638605697663088),(1338,118211527385238),(1339,932332544376094855),(1340,968387730009702535),(1341,292760366876983322),(1342,1121528814205984944),(1344,1630427866859126831),(1345,508965587066814493),(1346,58827227914266),(1347,14429708430),(1348,14429708442),(1349,8634058129426230091926),(1351,113811198828698),(1352,963850593868234838),(1354,12322906976431189925902),(1355,3514721),(1356,14429708315),(1357,409871550918295584),(1358,15200986373594341408848),(1360,75264524556531677361733805),(1361,4280054488404861517856),(1362,544997684231667760),(1363,3383643),(1365,4026875930),(1366,3416379),(1368,1630427866859126826),(1369,1080949679992610849),(1370,106115221586076),(1371,1085468127255666827),(1372,1040449725382910154),(1373,1040445877024710791),(1375,1040455773166624934),(1376,3481903),(1377,8486484158686758821927),(1378,25502253085),(1379,581901641568037320048244023430),(1380,463901001410535438),(1381,6641625099887354978334),(1383,981890282486972449),(1384,106114617548957),(1385,11437526291494759424041),(1386,1040432131183337622),(1387,1117010367546597430),(1388,3416445),(1389,136905573982392),(1393,14315123807345938333762),(1394,10671571091),(1395,409875948964806688),(1396,9150404802557899964446),(1398,118761685377159),(1400,14430003350),(1401,932341340804694166),(1402,1085473625686343855),(1403,120410952949907),(1405,3416411),(1406,11142702718605899153446),(1407,1053947876525031457),(1408,1044962120432017583),(1411,1040432130981970062),(1413,35738154827808),(1414,15503745190),(1415,12885770304),(1416,13208413754460270542886),(1418,8043708236827587764246),(1419,5030631862444790136849077864095777),(1422,72846340956976084891861126),(1423,14430150803),(1424,9150670557827942449320),(1425,17594266599438),(1426,106115489931409),(1427,14351864145615215878150),(1428,8855414550312466382990),(1429,3481969),(1430,13577348635934461386769),(1432,1414189110020775962),(1433,614091105900292572028834799814),(1434,70730204155700334916419614),(1436,8080646800016091431062),(1437,64987400504012844940984455),(1438,8855365002467409100888),(1439,65289669010057027776749704),(1440,106115490029744),(1441,66527433523256),(1442,30226318708694410943070226),(1445,130307833036972),(1447,571983612963129057768741535770),(1448,145657469730896576173971670838614411132946),(1449,15052993573043837698114),(1450,1360145914492403726),(1451,6789158506335818612870),(1452,9150666051479267647654),(1454,7121217923956435329055),(1455,69823804979453883109982342),(1456,1558296054712647711),(1457,1085473625417785500),(1458,12322934004626561294350),(1459,136904768463029),(1460,2089335797133173826439968242941962),(1461,32342123373969347006685210),(1463,113810125013127),(1464,1053962719999434858),(1465,8486475169637500305608),(1466,8486322008206566809616),(1467,12282224782),(1470,3416427),(1471,8892199921278946230412),(1472,1085481323139809415),(1473,1062978720112394410),(1474,113810125013137),(1475,299616854756740847033538379810),(1478,1080943079768596527),(1479,1396207697464320022),(1480,1711429987989159996),(1481,14698414144),(1482,12885639232),(1483,1657386792460615728),(1484,8486326530506415587462),(1485,8634058125027579117706),(1486,26391433527334),(1487,114363102093451),(1490,6494042138998845087879),(1491,118211594494102),(1492,8486466158589753491595),(1493,120407194738827),(1497,569514684835354546158457708586),(1498,1040428282691068039),(1501,12953493680),(1503,9187564032778806075537),(1506,87421711687819),(1507,8117490736470296862868),(1508,8117544790661948219532),(1509,69822624248208381566926986),(1512,1058466322915647686),(1513,109416642166234889975349290),(1514,10670530575),(1515,1040455773166362759),(1516,50583642456090),(1517,481935743771099215),(1518,6107578442),(1519,1053947876390813729),(1521,73752592532275843088703636),(1523,1121528813870252208),(1524,2028466291749516060052333485178886),(1527,12282306695),(1528,3246987262537337356310),(1529,100615985438855),(1530,1040449725517127830),(1531,190221619118106),(1533,8634058098081557733406),(1534,6107627552),(1535,936862535235395729),(1536,120407194837134),(1537,716158662482206859),(1538,1657386792527921231),(1539,1585333594590093344),(1540,106115221495953),(1541,416),(1542,5905842205),(1543,8634058125577939419334),(1546,828744804741554311),(1547,63779258589244),(1549,9150620994039631102016),(1550,486439341653360672),(1552,7932924206644854997131),(1554,1040455772025577647),(1555,118761685926023),(1557,114363102478471),(1558,123616354697178089397747746),(1559,12953452601),(1560,8560329705974331482318),(1562,13577312604387052888111),(1563,132506721984685),(1564,747778050492341194612722188326),(1566,13355929156955451023407),(1568,1121530463808970968),(1570,7084337941660231131169),(1572,9150404803113427607606),(1573,11585037213480861949983),(1574,1080992019110232231),(1576,1558296054712582175),(1577,118211594469559),(1579,136905573966008),(1580,4026941466),(1581,8006823759735298310284),(1582,869290946491195534),(1584,522468138336731162),(1585,1121528814205984976),(1586,8296332496021207130562548075782162),(1587,103375627981416972908396614),(1588,106114483200145),(1589,17594266632214),(1590,1504253408134668358),(1591,579421832554398342737652990090),(1598,113810125045806),(1599,10603937822),(1601,981870491076804751),(1602,9187564043217320550432),(1603,55497419007054343473973257905663180870),(1604,13097638680886774136866),(1605,1040449725516931207),(1606,4362469408),(1608,4362485802),(1609,1504245711217238030),(1611,50583642390557),(1612,1085481323206942862),(1613,62129588469840),(1614,981890277923102751),(1616,4746653365566915461932288912212102),(1619,508965587066945553),(1620,62129588420650),(1621,940939005888303287318314573850),(1622,936862535705018507),(1623,10671472663),(1625,62126769430560),(1626,114860939916212598708338768),(1627,1657386792460812367),(1628,414381199335882783),(1629,15089733908563597942790),(1630,113260167405646),(1631,1085494517749383337),(1633,118211594018951),(1634,57491484122092335728539755907505143818),(1635,1441218405574549536),(1636,113810125045905),(1638,62128581705807),(1639,118761685926047),(1640,136354072559709),(1641,1049457472782540950),(1642,14020966698481915174944),(1643,117269494144196338226946082),(1644,50032946708506),(1646,122105197422654854925770786),(1647,4362469405),(1649,132504104698001),(1650,1040450275608289415),(1652,4464621008333423632416),(1653,508942496047685664),(1654,12214681654),(1655,3763581694684496027666),(1656,118761685827767),(1657,1085495067505336465),(1658,544997684231733304),(1659,544997684231733327),(1660,708167596529176720811852423200),(1661,86446239531406310368337942),(1662,1085463728873414798),(1665,72542633384203475841572896),(1666,118207567044679),(1667,87421711728779),(1670,1121528813870252205),(1671,9150512881256066572303),(1672,9150666051479267508390),(1673,136355885252797),(1674,1040450275608019079),(1675,35737886392352),(1676,86446239810629487265308694),(1677,856725237389638869256136818714),(1678,62128313196576),(1679,1121530463204868277),(1680,202317723664461),(1681,1085496168560591049),(1682,118761684885527),(1683,34711779049106740402409148945229455849622413369378),(1685,132504104665233),(1686,50029926801430),(1687,10551893420373096783894),(1688,896308694488260742),(1689,936862532618076299),(1690,11142549551688414781467),(1692,96768432914478),(1693,14020646993487718981692),(1695,109413756493959),(1697,8633909488645743829134),(1698,193519885656144),(1700,16711688368),(1701,136904768684225),(1702,175926222979104),(1703,175926222913568),(1704,96768164479022),(1705,1612416766616059942),(1706,106115221545105),(1707,972878136168595601),(1708,3394610777814605316125),(1710,10671538203),(1711,12214550582),(1712,1085496168560664777),(1713,932356186829086859),(1716,1058460275534569670),(1717,118208171581587),(1719,2271877479334687806636249575604240),(1721,1121523865060548665),(1722,1121523865061097589),(1725,1053938531213361290),(1726,8486322025807343861928),(1727,131955220938833),(1730,1085463728604979342),(1731,123616834470152191827386402),(1732,3506207),(1733,1085494517682217105),(1735,96217939001479),(1736,36272091504896278249619508),(1741,121509928083591),(1743,136905372786883),(1744,12953452713),(1746,932341339932188702),(1747,7121294492848293650486),(1748,990895282651816076),(1749,1049465169229701254),(1750,500915584819723041118006952914951292125218),(1752,1085497266528559277),(1753,1414189112973713437),(1754,62871780391747587306209334),(1757,86871888756769),(1759,968388282986668167),(1760,87421241925678),(1761,9150670557827942441133),(1766,59489078611643519304379446552884011050),(1767,1067481769178652810),(1768,1053938531213467790),(1769,208914994782253),(1770,8486470663288824971398),(1771,1040432681274695830),(1772,1080969473349263407),(1773,8117274542246028517515),(1774,7158124910807975280774),(1775,113812541137055),(1776,869293696008462448),(1777,127008760782983),(1778,120407194837142),(1780,1441187618040840209),(1782,113808983597131),(1783,4464639043075850993704),(1784,1121528813870399654),(1785,172627016982570),(1786,1049465171377447046),(1787,1035947225669755014),(1789,927828394320977935),(1790,12322888959833724805134),(1793,105563720646689),(1796,1585329197416046624),(1797,111228776327857510518947887),(1799,1585317101915709472),(1800,9187564043223428407462),(1803,12765628834200420605963),(1806,11745353863),(1808,810742502202261534),(1809,864790096045736000),(1810,1072111387911702669827462397966),(1813,1085496168627437740),(1814,72844938756707060769087634),(1815,70730536057486475783192714),(1816,8523413693231168536710),(1817,100616455315603),(1822,972888030498160775),(1824,87421510311982),(1825,4169428079254035374094),(1826,1585329197348552721),(1827,69520060742900351029821599),(1828,27381252195),(1829,63145794622822810395751611408025223202),(1831,788217355763310608),(1832,7932924197847889428614),(1833,968374537145409671),(1834,75264524642109967228846280),(1835,14631010397),(1836,2028466291749516073564784185065478),(1837,936845490858893454),(1838,828759649557856404),(1839,91819892392071),(1840,107212048482320),(1842,1040428282691182727),(1844,6457072074813548388382),(1846,8892141388779454971934),(1848,10551749296938616569873),(1850,972888030498160785),(1851,66526628208720),(1853,118209849516191),(1855,579425459663898571157869510815),(1856,1630362445917470767),(1857,119857371389982),(1858,1121523315976298665),(1859,981896329801457810),(1861,118761685573767),(1862,30225580708309479234822183),(1863,8671005660219421368459),(1864,851277098341736614),(1865,8486430102296889712670),(1866,14026498080),(1867,6752183951195412414550),(1868,9150512907648506642489),(1869,96768768655499),(1870,96217938968721),(1871,15771877406),(1873,7121294485151041167390),(1875,9187347845151808798750),(1876,128104850071694),(1877,106115221495945),(1880,1121528814071316649),(1881,91282754871981364071415822),(1885,1080977172481056822),(1887,199018785882147),(1888,10551893420373029634070),(1889,10671497351),(1890,1425454),(1891,1582191371073917348503010435743750),(1892,7379566925376637706374),(1895,108202698242195238399959087),(1896,27381284963),(1897,8523269561548874702986),(1900,15705333939),(1901,1085497266461343889),(1903,990878240020258956),(1904,4169446096401324277792),(1906,100615985537171),(1907,981897979068268571),(1909,4746653365566915461945481910894726),(1911,101167351980179),(1912,936862535235526801),(1913,12282224794),(1914,1085481323139948679),(1915,58830449360938),(1916,58639691477383589835980938),(1917,8670902060383414247575),(1918,1585329197415661585),(1919,7121271967152904314910),(1920,1053967119656853683),(1921,190221619118109),(1925,1116991675178483832),(1928,8671005660219421614219),(1930,13355924648408021327914),(1933,124806650757288),(1934,1058460275534078091),(1936,113811735699601),(1937,12765628834200420999199),(1938,5368971293),(1939,463919145969901590),(1941,8855148803289835233310),(1943,1040432681274720431),(1944,828748653166485640),(1945,465522895143708307142464802077541291606022),(1947,10604068894),(1949,8523364137141049614495),(1950,1121521114201645228),(1951,1053941280395296874),(1954,8486430115490425069607),(1955,66526561099856),(1956,119857236664347),(1957,981871590588432527),(1958,123323420558928413895180320),(1963,1053942371987087403),(1965,1080983764852793371),(1966,1035926881885814886),(1967,11142342363015744405542),(1969,1085495067438088337),(1970,103375627981416422011224082),(1972,11437373169657520111647),(1973,106115489988665),(1975,120407194837127),(1977,1396163716931960851),(1979,91282533493058971835424782),(1981,1630365194696540207),(1982,106115489980561),(1984,1085463728873529489),(1985,106115489964177),(1988,1067467472507117710),(1990,1040432681274704047),(1991,62129588265008),(1992,105563720744993),(1993,1824012830908153922),(1994,13209463089325224550438),(1995,111230030895656837764153374),(1998,1837523629790265410),(1999,136904701304967),(2002,747804643539490373091471999016),(2003,10671595667),(2004,114363102445583),(2005,1040445877024596103),(2006,1932087675817869326),(2007,58034933307062961994530849),(2008,1121528813870096557),(2011,927847086958428193),(2013,8523413693231168536719),(2014,50029926801422),(2016,13960241230),(2017,1035933478015516705),(2018,50033617797151),(2019,7084261373319203307553),(2020,1121530463808970936),(2021,66498004475292510776819745),(2023,35738154893343),(2025,432),(2028,136904701403248),(2029,113811198828691),(2030,36574175408367542556950545),(2031,413),(2033,35738154893344),(2034,4362534944),(2035,1116998271308333089),(2036,9150666030035837517881),(2037,1121528812259319953),(2039,711654509138903082),(2040,12953493661),(2042,1441218405574565920),(2043,136902151151773),(2044,96723216136065095066640416),(2045,1121528813869506649),(2046,8855301933380122583070),(2047,968375085491708040),(2048,824254950418817166),(2050,65894058092333657894682656),(2051,792356585258722879859044245536),(2052,7158165463545855164550),(2053,7600923328665922953231),(2054,508942496047562769),(2055,119856431865872),(2057,8855364983772758269967),(2059,119860592615502),(2061,12618036865563303231567),(2062,206716307021912),(2063,869294244489199649),(2064,1121528813870317752),(2065,8043744286519219970071),(2066,1540347076943732758),(2067,1080977173152145472),(2068,10671431815),(2069,788222854126764065),(2070,119857371897991),(2071,8892262983769162653838),(2072,8117490716677812420753),(2074,4787193425973211725245748421566604),(2076,118759403733128),(2078,8080601732130087682126),(2079,58827899002906),(2080,71334740861516985543000203),(2081,127006680727726),(2083,981884777949028379),(2088,85771571175457),(2091,13872496536164938293303),(2092,121510330286216),(2094,87421510361223),(2095,1080992567254687822),(2096,50032141484061),(2098,1121528813870227632),(2099,1121513417552928918),(2102,481920897947926575),(2103,66526292607008),(2104,11142315362309238030383),(2105,936828446481719311),(2106,70728027219221609805037674),(2107,1085496168627544240),(2108,128657491050589),(2109,1396198901371297830),(2110,14942272563556993163270),(2111,968379483135492160),(2115,58034306113265254154682432),(2117,1117021358501781547),(2119,94909827478771120194125871),(2122,71334740848004539675189385),(2123,1080992560945946667),(2124,8855364976073895190575),(2126,927828394321231905),(2130,131951865233501),(2132,136902151053457),(2136,114856808354500720858873916),(2138,869295894763380881),(2140,8043649714780571410522),(2146,106115221528733),(2150,8117553796212875042955),(2153,8043591158639566192672),(2160,1085496168560468137),(2162,8633945525139277062250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400305 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249466f876509b9 0x29245598b3d1fbe 0x25c44bf847912ca 0x2b940bc8193117a) (w 0x7644dc89c71222 0x6c46a64479880e 0x28a462c41b18b9e 0x237c809847e8d87)) (q (w 0x222609c89668ecb 0x25940f888cd10b5 0x23340e94925929a 0x1cfe203873e83a7) (w 0x1d0a001c4070005 0x101c3a24743880e 0x1f5620387d48e8b 0x1f5a466c40715c5))) (q (q (w 0x101c39c47d7880e 0x1cf6203873c8e73 0xd0a4b3c40718c9 0x101c6c84343880e) (w 0x25fe2038b8692e3 0x2da24c1c4071975 0x101c4854987880e 0x83e203820e9217)) (q (w 0x3e724c4c4071f25 0x101c4a0498b880e 0x211620388449283 0x2c9a389c4070e25) (w 0x101c746498f880e 0x26762038d26932b 0x17b24d2c40720f9 0x101c5a845ed880e)))) (q (q (q (w 0x26ae2038b52934f 0x3b1a0bdc40702f5 0x101c14a49ad880e 0x26ce2038f4c852b) (w 0x105a040c4070101 0x101c2b14417880e 0xd2e203834a8ac7 0x105230cc4070c31)) (q (w 0x101c3134415880e 0x7ce0f988bc880f 0x2d446f82231d89 0x14cc17a88250f66) (w 0x189e50f842f17ea 0x369a4ddc0b51049 0x3402d49c1858a 0x20630f808080b7))) (q (q (w 0x1b82215c2c50855 0x92c6da46e1858a 0x5ee0f5817a938b 0x232c43e82e3072d) (w 0x28c75943979d8a 0x86c12649c980fe 0x24e43a688849397 0xf8a3a6c94d1296)) (q (w 0xc147be8bbb0cda 0x3a6c31f8e2a87c7 0x253477e88848c7f 0x258c7fa89de939b) (w 0x11cc43e49d19296 0xa1427044739136 0x2cb447144e19bee 0x275e46f887d11b6))))) (q (q (q (q (w 0x23747958a27172d 0x2dd24eec1ef11be 0x28c4e48f2b08f6 0x20cc5b1447b8166) (w 0x133e26785749067 0x2c42188c3111b41 0x322a4e4ccf51a0a 0x202a371c85f0dc6)) (q (w 0x35ec76249e18a36 0x279e1218e1093cb 0x36b2254c4a90e9d 0x2c2c421825b0792) (w 0x96e7ef87731a2e 0x2e74421862f0d79 0x65448e462f9fbe 0x90c0578d8493d3))) (q (q (w 0x52437a861293e7 0x29e0538d8493f3 0x21924ffc1550805 0x14c1e04487890e) (w 0xd8463543bf877e 0x10bc108486598b2 0xf4c14887349407 0x28365dd8514940f)) (q (w 0x26250fce5f0299 0x10340ed4099860e 0x1ac32141db883a 0x237a321c9fd1fe2) (w 0x1d9a514c89b03de 0x1d9e7f88ad10f16 0x25d449b8fdb0299 0x28ae70e9086829b)))) (q (q (q (w 0x1b0437d88bf1fb1 0x8841a4832f11f2 0xa1c42a8901058e 0x2140ec82490c96) (w 0x1034208820d04e2 0xa22110c2090842 0x8846128289810a 0x886104840d041a)) (q (w 0x76448085611f79 0x2bc03f8ddf0fee 0x25ac14482090692 0x272c6bd42c78412) (w 0x10860428411850e 0x22fe110828906ba 0x32343da829707e5 0xb1447785cf079e))) (q (q (w 0x1f0413888bf127a 0x1fc10489011fa6 0x1fc1108420917f 0x180c4f544218512) (w 0x9843f684190b66 0x2a4421c8f27148a 0x10841628e5111de 0x88440a82c704e2)) (q (w 0x1fc65788bf1202 0x9342888e5a84c3 0xb1418282d10132 0x107c20e84bf0626) (w 0xa2411082c70992 0x1fdc044888b0412 0xb1c10488bf04c2 0x2912044c1d900fe)))))) (q (q (q (q (q (w 0x2602130c4391f5a 0x18541308483010a 0xb144778a55119e 0x240452287710112) (w 0x2054163820903b2 0x393c46743138442 0x173c2418c511926 0xc4c04288550822)) (q (w 0x291440887ed0112 0x82414481d91202 0x54044c221058e 0x8866eb8ec48413) (w 0xd2a144c4b31bad 0x12a426a42c789f6 0xc4e52287ed09d6 0x3b121a5c315197d))) (q (q (w 0x104616a8cdd1f1a 0x256a20ccb011d89 0x1cf43ae441d8316 0x6245298a01012a) (w 0x22742cc88cc883f 0x29143b88189108a 0xbec17c8e028313 0x36ec5ae85ac85f7)) (q (w 0xffc210c30505f6 0xec81c44a98f16 0x76474144b3828a 0x23cc2e7890089ab) (w 0x14466b5900f178a 0x3bfa2d9cd551d89 0x17cc2aa475da152 0x31a4753875c9117)))) (q (q (q (w 0x22fe28d8bd88ebb 0x2aac13982770e25 0xf067e987510782 0x58c85a8ff1044d) (w 0x3024578856712de 0x159c578896f02c6 0x51402d821482c7 0x27ae422847e9397)) (q (w 0x15fc03c8a75120d 0x286407080e90962 0x68408d816502b6 0xb0c6d4805f07f2) (w 0xea40be80770386 0x58c2e790b907f2 0x56e0ec85c90622 0x1cc0d683d90aa9))) (q (q (w 0x3b12039c4010012 0x2141f18f3f04f2 0x156c36041658ce6 0x59428d85850b4e) (w 0x42e44bc8f1b00e6 0xf7c75182a50b6a 0x7641ff83c707ba 0x1ce18882c502b6)) (q (w 0x3fa0adc1451829 0x37c3638da908d6 0x5c402180d701b6 0x36e08c813b1ffe) (w 0x66c1428b9f01fd 0x1b40b881bd038e 0x56c06d821900b6 0x3cfa06dc3a90232))))) (q (q (q (q (w 0x7f43e08085082e 0x38840048013001e 0x940b180db1bc2 0x3b141858311058a) (w 0x318206dc073060a 0x2143738f3f04f2 0x173c0b2851b0d82 0x3c6c0ec817d0316)) (q (w 0xf7475185b512f2 0xc2c76280db078e 0xb141888073060a 0x1a8c0f58e2080e7) (w 0x8c483d89c881b7 0x2c947c180da81bf 0x1c3c46a416380e6 0x176c04281d907ae))) (q (q (w 0x1cc0b183c71142 0x1556185840082cb 0x395a06dc31101b5 0x2141eb83d903b2) (w 0x1cc0f588bd078e 0x11fa339c16502c6 0x38403f81d91e92 0x14dc3f8812102be)) (q (w 0x59425f8d2b1b62 0xaac1548673062e 0x1cc06d807302c6 0x36c1d48d2a81b7) (w 0x237c0f588bc82bf 0x36e5dd80da82c7 0x9420b808507ad 0x3b140af8163058a)))) (q (q (q (w 0x22d445180db060a 0x3cda06dc07303d6 0x22842ed83d507b2 0x1cc0af816301b6) (w 0x1d044c789ea80e7 0x9dc139822b045e 0x3f4c3cd82bd057e 0x10bc084867081b7)) (q (w 0x542b088ce8213 0x407a0afc00b0022 0xf4004416580e6 0x2d5a01ec1450afe) (w 0x16c24e4273a056 0x12fe0398dbb0276 0xf7c1d78b5d1d45 0x1cc13945619b76))) (q (q (w 0x99c1fc4273897e 0x6e2339c3af02da 0x4c03d83b71a62 0x12fc24e810d0ce6) (w 0x7040e38059205a 0x6e60b280731b76 0x6e42da83af1d55 0x3aaa2dac0731b76)) (q (w 0x16d424e82a50962 0x36ec0dc83df007a 0x5b2152c16500e6 0xf425f82a50ac2) (w 0x1cc6dd81b907be 0x66424e41b982ca 0x11da0cccdbb0336 0xf7c01e84bf0ac2))))))) (q (q (q (q (q (q (w 0x66e0b280731b76 0xfc0158b390369 0xf403d81b702de 0x7040e38199028a) (w 0x57c6dd81b90336 0x38f201fc16500e6 0x162203dc5a5028a 0x12fc0b7819988de)) (q (w 0x36ec14d85a500f6 0x1ee01f807302be 0x3dda0ccc5a50331 0x281405f8b8308f6) (w 0x3fc28c879500fe 0x130c2908fd30f36 0x9cc2b484bd1d8a 0x11c1d7826702e2))) (q (q (w 0x57c162826d0332 0x12fc03d803f00e6 0x15e40858330808f 0x1e545cf84df093a) (w 0x169453684bd050a 0x13140de90590766 0xfc0af816f036e 0x11c0b685611b76)) (q (w 0x1ec07f8073097e 0x190c6dd4047807e 0x366c0db8588817f 0x11c07f8145089e) (w 0x1cc0af803f00f6 0x24007849c807f 0x1ee03980be808f 0x352c1d989cb19a5)))) (q (q (q (w 0xac13641998b4e 0x5da0cdc1750b12 0x664023819b00b6 0x57c2d383b31a96) (w 0x36ec01f811502ca 0x51425f405b80e6 0x666807849e82ef 0x5d42c4846f1d91)) (q (w 0x16220cdc07302ee 0x5dc0ba819b0056 0x1bac1e883448337 0x45486280468373) (w 0x1cc6dd8165007e 0x99e4ee84728383 0x37ec32484970661 0xe140dc426d80fe))) (q (q (w 0x21cc43e80db132a 0x1e6c15e8201057e 0x7bc74f40db9fa6 0x4074133826d01b6) (w 0x9747ef884310ae 0x163425682d504d2 0x6e64c4821281b7 0x45419780db0801)) (q (w 0x940b2811b0df6 0x44c02d819b058a 0x3b140398dbb007e 0x36e03d81c10f16) (w 0x225c089c1ef13ad 0x1fb426b90988337 0x35fc6fd8a450852 0xb1403d8d15089e))))) (q (q (q (q (w 0x5a42c4843100e6 0x7060bb803f01b6 0x135c0e1903d1439 0x9766bf8dfb018a) (w 0x974338811314bd 0x1fb43d7882d01be 0x29147e988731086 0x36ec2b381b51fbe)) (q (w 0x10c451484ad02be 0x210c51a819a8227 0x1fa44378859105a 0x35fc6fd909d09ae) (w 0x44c22d84430892 0x704218849d00e2 0x46c16280250b12 0xe040bb805b095a))) (q (q (w 0x1ec51481690ac2 0xebc0238ad11d8a 0x59401f811501b6 0x3fa01fc0731b76) (w 0x3972023c0c3100a 0x4040098da1075e 0x2914408888a80b7 0x7640be85cf00e3)) (q (w 0x17c02d88f9042a 0x2bc44798a8902f2 0x1ce0a08a87015a 0x3f7c2c6882702d5) (w 0x85c57b82b91cae 0x3e0c18582a918d2 0x2bc4544805f00e6 0x1ce0a08a8711e6)))) (q (q (q (w 0x5a45e38e570c09 0x86c2c68d7f0636 0x69203dcfdf102e 0x2014003807b13fa) (w 0x1cc02380310376 0x5045b78a8900be 0x11e5438aed016e 0x15fc08f81b307f9)) (q (w 0x2a240038047007a 0x2d5a01ec1410fe2 0x1b02023c3fd0366 0x11c1d98a6d117e) (w 0x7640be86b10b9e 0x16c106820b042a 0x2a240bc8a8700be 0x50457880730fe2))) (q (q (w 0xffa023c03f007a 0x1ecc06182f91d22 0x156c39083310c82 0xae455a858b0b4e) (w 0x85c7d385330216 0x17c039803d008e 0x2bc43f88a89150e 0x206a023c03f0282)) (q (w 0x5c40b685a52052 0x2a1c5dd83fd06aa 0xea410e803f0282 0x18cc5ec403f808e) (w 0x5e4661851b0fce 0xdec0a88de503c2 0x258a023c03f014a 0x256c4438085152a)))))) (q (q (q (q (q (w 0x7e444b405b80fe 0x1304070407b92c2 0x11c0f240a581d2 0x112c59f404782a2) (w 0x1e403b81b50012 0x2bb407140db8016 0x11c01f8e030076 0x5bc08d80da81c3)) (q (w 0x380c01d84b302ea 0x11c01f80e1028a 0x36e023803f1f22 0x24a40ad80d3038d) (w 0xc3c18a80090232 0xec07585a7028a 0x3e4400581b700f2 0xfc02380db1c06))) (q (q (w 0x131c15386ae81a7 0x31406980850946 0x2a407581d9000a 0x6dc03c803b01c6) (w 0xfc7018f910016 0x380a069c04701b6 0xec02380db807e 0xb4c132855e81c3)) (q (w 0x1714161410185a2 0x130461380051f96 0x5d413280090546 0x26bc0da80a50966) (w 0x5140b7811b15da 0x34c0058f9101c2 0x314023803f1c06 0x46c2bb89af036a)))) (q (q (q (w 0x3e44070814502de 0x2c01f80471c06 0x15ac19840c581a6 0x1c69f816d0366) (w 0x99400441139f22 0x2941518113069e 0x38401884530af2 0x6dc2608285028a)) (q (w 0x34c0058e03018a 0x33da089c03f008e 0x3edc2d38fe70b1a 0x168429b88d30aee) (w 0x34c0058e03018a 0x2b3a08fc03f008e 0x191c306883b0906 0x86c03f802f0cf2))) (q (q (w 0x1a5c2f083e1014a 0x2140df8aff0232 0x3e4407084e9034e 0x3edc26085a708e2) (w 0x168429b88d30aee 0x47c7e180051c06 0x44c00380d3050a 0x11c00580c5036e)) (q (w 0x169c68981d9007e 0xb0a052c0c50b42 0x6dc26080a503b2 0x34c7c880c5050a) (w 0xfc002800b008e 0x70c08c85e0808f 0x2f7a052c06d1bb6 0x29143f684d90906))))) (q (q (q (q (w 0x295c042858b0862 0x5041bd807f015a 0xfc52081a5021a 0x7840a081e503b2) (w 0x27c0f240c58282 0xfc1bd8141018a 0x34e2c68670818b 0x2e12070c1410fe1)) (q (w 0x64c76f41138282 0x516042861a823f 0x2404064851100e1 0x300c03c811f11f2) (w 0x357408981d9008e 0x764089814101fe 0x2e9c0da4071818a 0x12ac1d5411f95e2))) (q (q (w 0x2f745358bdb148e 0xc842e783cf0f6a 0x3f4c3e187af06ca 0x20541c082311fbe) (w 0x1124237851b02ea 0xccc08f81b5036e 0x23e474e8ec515e2 0x35ac48088ef03fa)) (q (w 0x940ec8047007e 0x50460181130cf6 0x1c603880c501c2 0xfc0238d6b1099) (w 0x31403881411a0e 0x3167c08ec480e3 0xab2070c08515fd 0x3edc0ec8acf09d2)))) (q (q (q (w 0x384038803f0862 0x186208fc071007e 0x218c41c8aff0f42 0x1ba435a87c31086) (w 0x13bc04286230dd6 0x2d0c1f78fdf0e6e 0x3f9c2c683891436 0x5461e7803f0b4e)) (q (w 0xa2412185bd1d35 0x62c3dd8ec502b7 0x120c34b87251d06 0x2142998aff1f8e) (w 0x146c5678e03008e 0x3f0c0a88025007e 0x16341e788d319ee 0x162c01f85a71fce))) (q (q (w 0x12942d08e030a6e 0x3eba0a8c03f036e 0xf1c7a583ef05aa 0x940d081bf0712) (w 0x5840a3813b02ba 0x3edc7c881d902a2 0xa142d38fe7023e 0xfc03881b70982)) (q (w 0x57617a858082a3 0xfc70187fd0a6e 0x5961648ec482bf 0x237c74187251e6d) (w 0x76456783cf03e2 0x160428d815f1f6e 0xfc03887fd02a2 0x173c6664151823e)))))))) (q (q (q (q (q (q (q (w 0x14dc4b281d9159e 0x16347018fb702a2 0x57e01f80710ffa 0x2b3c0b4c5cf17b1) (w 0x54446581d9083a 0x160428d803f00e2 0x17a208fc11f02be 0x6842b283c70dce)) (q (w 0x46c07f82f5163e 0x3e44567811f0b42 0x47e03881d9007e 0x166c64d8d210fb9) (w 0x94c3d841518c9e 0xcbc3e6836b066a 0x3f9c2ce8331063e 0x2fdc3028a0702a2))) (q (q (w 0x2ab456c88430f5e 0x3f7c7e98811152e 0x1240128a451816 0x48483f81470b9e) (w 0x13a417a87f1163e 0x15dc29e8acf0992 0x10744ae88ed1f86 0x19c44b288cb03b2)) (q (w 0x142c3fe8505036e 0xfc08f80711c06 0x17fc2cd85ec82a3 0x394423864f1686) (w 0x7c446188d71fce 0x20620afcfc311a6 0x57c1e785e90dce 0xfc3388acf008e)))) (q (q (q (w 0x5ae2ce833082bf 0x57c0a8416f85ea 0x14142858509036e 0x76401f8e030ffa) (w 0x3b1208fc11f00e2 0x1a3467e4151815e 0x1a420afc0af0de6 0x47c03880db015e)) (q (w 0x57c4698b110452 0x2bc27184e50862 0x47c06d8873105a 0xfc0388fc31fce) (w 0x41e0838b9882bf 0x234c08380df0049 0x35c1c086770da2 0x45450b81710082))) (q (q (w 0x3e44023821f0276 0x21cc4168fd30f5e 0xfc7e18fe701b6 0x14cc2c240df9d8a) (w 0x40c01241078276 0x39c57f82d520e2 0x41c7e3806d1e3a 0x1e6c0af8ec501be)) (q (w 0x47c06d80471fa6 0x1c47e18fe71f22 0xedc7e340df807e 0x37c21180430f0a) (w 0x36c023803f1f22 0x40a06fc071023e 0xfc0388fe7008e 0x193453888d282bf))))) (q (q (q (q (w 0x2b24588863705aa 0x21c46b4807f0862 0x5de1188873105a 0x2bfc838907316a9) (w 0x57c012823102ee 0x3f0c7628fd30f36 0x16942d081b500f2 0x3e4408f80db0ffa)) (q (w 0x1c406f803f1fce 0x4c1ab832a82bf 0x217c02082fb0586 0x282407180e708d6) (w 0x1bc7e3815f015e 0x6d403c81d9008e 0x36c3fe85a50b42 0xfc06f8f91023e))) (q (q (w 0x1d1c3eb40db80e2 0x57e3278e0a81bf 0x234a0bbc13b0c25 0x126426386a719ee) (w 0xb541f7419b9fce 0x5e4081883f108e 0x26842dd88cb078e 0x66c57f84831e46)) (q (w 0x1ff4023858d036e 0x3f9c7e18a451022 0x66e01f8e0300da 0x3ac0718f4b0149) (w 0x162422b846f034b 0x375428d819b034f 0x76456780ff023e 0x5dc7e3806d1f6e)))) (q (q (q (w 0x380c7c8804701b6 0x3b120cdc03f00e2 0xb542de807f1592 0x4640ac80eb01c6) (w 0x146c0b441b380da 0x2dca0b4c03f159e 0x38c021816902c2 0x6cc0df81791e96)) (q (w 0x1b40cd8147004a 0x11c7018fc31f8e 0x1c401f8f91023e 0x36c0bb81d901fe) (w 0x234c373852481b7 0x10c007902f1032 0x3c743c28aff0082 0x17247018f910146))) (q (q (w 0x5840838fc682c3 0x169c02380ff1012 0x4348184107807e 0x45458f8585036a) (w 0x42540da41618276 0x71c74382a70236 0x10c2f080a5001e 0x1b43c280e70082)) (q (w 0x380c7c88fc7043e 0x18c40b040a58ffa 0x3d2c07341618276 0x1b40d08ddb0bc2) (w 0x51c0d9802482d3 0x2940368169034e 0x41c40481611f8e 0x380c7c881d9008e)))))) (q (q (q (q (q (w 0x47c2d38fc30ffa 0x29606d803f00e2 0x3fa06dc06d0349 0x6d425b81078f2a) (w 0x29458f801503b2 0x5a62d28e7482c3 0x16ec341854119dd 0x302c4088b7d0b72)) (q (w 0x120c2638695148a 0x18b40428aff0946 0x2b3c0bc80ed001a 0x1e40df88c51f6e) (w 0x159c0b481b502c2 0x47c03881d9007e 0x29458f813b002a 0x1c401f8e03022a))) (q (q (w 0x36038803f1f22 0x4ee05286710f59 0x3b120aecbe302b9 0x5a63dd81618612) (w 0x6d426386950d5a 0xd5c1a7817102ba 0xa8c57f800f0906 0x39c04280410086)) (q (w 0x5e47a583c701c6 0x47c0df857b0342 0x764567856712de 0x1b405286711f6e) (w 0x3e44023800d1f8e 0x4ec01f80711c06 0x47c0ac80da82bb 0x11c0068fc703b2)))) (q (q (q (w 0x3e440ae813b1c06 0x5d206dc071007e 0x3ae02080eb04ca 0x1784155904101cd) (w 0x11240da80eb001e 0x25bc08f80db0b12 0x3f1c03680a50ace 0x4ec7018047001a)) (q (w 0x3e440ae811b0232 0x40d206dc071007e 0x10c00781b5054e 0x3d2c07180e70082) (w 0x46408d80db1f96 0x3f1c036813b02ba 0x159c4b78f911c06 0x1c40ec8047007e))) (q (q (w 0x1642020c00d023e 0x3e447e581c71e96 0x12f408340db9c06 0x1694052811f01b6) (w 0x3f1c03687fd03b2 0x380c7c88047001a 0x36e01f80710082 0x2bfc34a82d5106d)) (q (w 0x3fc04284c7107e 0x2847a58fb71d8a 0x47c03f821f00c6 0x16940da81d9159e) (w 0x3f1c03687fd0b42 0x380c7c88047001a 0x3ae01f80710082 0x120c34a81690d5d))))) (q (q (q (q (w 0x15ec57f8179098e 0x2b3c07f80851bb6 0x3edc7018f9100da 0x39c0b382a3007e) (w 0xf1c07586d901c6 0x3f1c0da806d01b6 0x16947c88e030ffa 0xfc00680410b42)) (q (w 0x47c03881d9008e 0x282a006c0a50c5a 0x3fc4039403f89e2 0x20540a285528083) (w 0x1c603f8a86808f 0x135a023cd6b008e 0x13c468e825b08be 0x29143f68ce905ca))) (q (q (w 0x168c7fa884080e7 0x103410c8215042e 0x1f0c03988250492 0x18b4543807f1fbe) (w 0x23ac0068ec5008e 0x44c47c81fd041a 0x35ac5e280410d16 0x11e487867b11e6)) (q (w 0x3354276854912e1 0x282c5fe81af14ba 0x2b6466c83cf0b9e 0x1ce7ef87c31816) (w 0x2962c484970b15 0x19e03385c30941 0x84c30082930e69 0x25fc3ea86bb0d7a)))) (q (q (q (w 0x1aea06dc6e91a42 0x36c27d8e770e4e 0x215c1c583850e0e 0x3f7c5a18ad91086) (w 0x1e5a06dc5951816 0x2152071c1e1026e 0x3b0c07181950326 0x3eac2288c6e81c7)) (q (w 0x38c45d40eb800a 0x258c57f88f503ee 0xb43c8815681c7 0xf7c1888f3e805b) (w 0x38a07fc0e307ba 0x3cfc1d4810787fa 0x38c07f8b2500ee 0xb60168c5a8227))) (q (q (w 0x2374270887f09c9 0x5b45c2803b01ae 0xb144a58981005a 0x41d40ab402d8b7e) (w 0x42d4162841b02e2 0xb4666899881af 0x172406b858d050a 0x4644ed81bd038e)) (q (w 0x42d41fc8f3f062e 0x3fc592800d1302 0x3cfa016c11301c6 0xb406bc3a91f06) (w 0xb607180ff164a 0xd6a06bcb2501ad 0x5c479f892b0a4e 0x41406b90b50ad2))))))) (q (q (q (q (q (q (w 0x4546d481bd0216 0x3fc5928113005a 0xb6071800d1302 0x48403190252199) (w 0x30047b78de510aa 0x13fc30285c920f2 0xf7c79f806b13b6 0x2004447810707ba)) (q (w 0x3e9c0068a45152e 0x226407181ef11ba 0x35d439940d7805a 0xff487283c704d2) (w 0x16542ff89df1a92 0x2b6444780d70b1a 0x35e071800d1816 0x196c30286eb0371))) (q (q (w 0x27f44ed84ff0cb2 0x16543858b430516 0xebc1d489df1e7e 0x215c06b83810766) (w 0x22645228fdf152e 0x223c4e1890d005a 0x1f72016c00d01c6 0x150c30281c509f6)) (q (w 0x2f6464b85e9152e 0x270c4ed8ccd148a 0x1245b889b70ba2 0xf5c0fa889907aa) (w 0x1645bf802d1176 0x27c0f181e502f2 0x7d444c80e307ae 0x132a02cc02d1176)))) (q (q (q (w 0x2e140f0899902f2 0x3b0c02c8855026e 0x252c44789c3121a 0x26dc2e8800d058a) (w 0x38c0fa889916e2 0x16601688bb07ae 0x3cfc32683571a3d 0xc2c1fe89db0ee6)) (q (w 0x35248548d2b05aa 0x180c2ca89df0766 0x7d444c80590b1a 0x223c071802d1176) (w 0x76483c402d801a 0x3cfa02cc02d0c2e 0xff438b83b106ae 0x17c086885481af))) (q (q (w 0xff415180d681c7 0x38a06bc3b31a92 0x2a1c6678a8915da 0x35c4ef85951352) (w 0x2f6206bc0590b1a 0x62c071cc6b1a4a 0x16340ec89b720f2 0x35c46e802d00b2)) (q (w 0x34b4707818880b3 0x34b207fcfdf102e 0x252c0168107825a 0x26a406b88dd058a) (w 0x3b1202cc9b700b2 0x76402c40d78cc2 0x42e04a898280b3 0x14e02980551ded))))) (q (q (q (q (w 0x436092856d12cd 0x26d2089c2fd1d89 0x24b208cc8ff080e 0x13a45f8411f9276) (w 0x5160c581d28277 0x29145918801099d 0x3b4421a41579442 0x23320acce590e8a)) (q (w 0x175c2768c670fe6 0x28843ff87eb18da 0x57643987370c2e 0x3ec437285591791) (w 0x3b1203bc077177e 0x198c18e41679346 0x5b627d8a2082d3 0x5c646a82d91121))) (q (q (w 0x38c20c4c74319b9 0xa7428a40098012 0x23a40bd88a88327 0x31ac0969023128a) (w 0x22420bdcf490422 0x66e4dc88210bce 0x15320d0c1011bad 0x193c06d41a5879e)) (q (w 0x234c476895d034f 0xf3c1ec41b383e2 0x1b4a0dbc8cb1d06 0x289c3a741bb9d06) (w 0x277c27888a4837b 0x267c4de89e313b2 0x7061d384d0837f 0x65e0cb832d15a9)))) (q (q (q (w 0x25320e1c3a71f19 0x24fc454894b1506 0x252c0d2894c838b 0x74e49c894511d2) (w 0x7f67048749133d 0x3f4c10ac2d707e5 0x273a10bcc8d04f2 0x105c4db4219a03a)) (q (w 0x90c14481a08437 0x1d3c26685b88343 0x48403f81a0843b 0x29143b88c6b03aa) (w 0x7542e7821c843f 0x2bec0c58a450ee2 0x13347a342539816 0x94096847f17ee))) (q (q (w 0x3f9c6058afb0316 0x96e006888f0392 0x30416583cf1421 0xac4184825b0486) (w 0x96e0e4818b1c06 0x96c7628b6b01c1 0x94c006888f0316 0x2624208425b8392)) (q (w 0x301c66383811286 0x1f2c7e784270a52 0x3f4c64683cf152e 0x2b3c4ad89bd148a) (w 0x72412d88ff1362 0x9760908b4e84b7 0xdc35c8381053d 0x974500876d155a)))))) (q (q (q (q (q (w 0x22201bc18b079e 0xb2c5868085032e 0xc241218e9b176a 0x34e06982108113) (w 0xde15a80371d89 0x65e19289410f4d 0xdb212ec207157d 0x255a132c6550a16)) (q (w 0x3a647f1426d806e 0x96c4ab83cf04da 0x2d42808b0684db 0x3a6c196820a84e7) (w 0xfd409082d515aa 0xa1612187cb0ff2 0x4d461282730419 0x1fc4f08c5284e7))) (q (q (w 0x113455c84e508fa 0x2fd40908bf08537 0xa76274849b05ea 0x19c42c6818b0536) (w 0x3f14108429b84da 0x99214dc29b053f 0xa6c209840d184a 0xcf214dc26d0392)) (q (w 0x1fc529876d15f6 0x113455c84e508fa 0x62c338858d053a 0x19fa14ec29f04da) (w 0x25541a4893d1466 0x9b6136829b053a 0x1394114807f16a9 0xdd4139429b8c96)))) (q (q (q (w 0x148c2204273889a 0xd9c3e887f3024a 0x13e427e85d7119a 0x23fc41085f90e92) (w 0x9cc10889bd1362 0x200c41187c30ed6 0x22441c0828507e2 0x18b44f98173026a)) (q (w 0x264404283cf12e6 0xa1410b8ec4850b 0xd741e78085136e 0x9b44ad825b1362) (w 0xa162188f64842f 0xa764a183891fc9 0x9b44ad89bd042e 0x9b60e48fb6842f))) (q (q (w 0x2fda152c1f1042d 0x403f84e308fa 0x1e6c3a8881116fa 0x258c7e98a451816) (w 0x3b14152841d010a 0x3274316835d13e6 0x9b40e48e030a16 0x12a152c25b042e)) (q (w 0x142c05783090d52 0x21fc7d4847e8097 0x4b47f3818b0b2a 0x9b428582a5004a) (w 0x344478e03193a 0x85e0e4825b042e 0xf9a12dc21f1d89 0x96a136c279091a))))) (q (q (q (q (w 0x166c44e425b8c22 0xf3c3dc40ff81fe 0x16543388210854b 0xaa649182a78b1a) (w 0x25cc7e987cb0549 0x1fc08442a59372 0x3fc69642ad9f7a 0x266c12d894d01ff)) (q (w 0x278c4dc89c71222 0x3b12161c2171eb6 0x62c12d41a18342 0x2502164c99f04b7) (w 0x84c3c487d904da 0x2341c6838f0796 0x1e6c37c8ceb05ca 0x87c7e98cd91d8a))) (q (q (w 0x264c47b8ee71f7a 0x18b40e482c904b6 0x56c480421f86ba 0x339437881471122) (w 0x16347ee82111d8a 0x264468e906f13f6 0x56e10f8867137a 0x26b201fc03f0585)) (q (w 0x2d1440889991c2e 0x7b400d80850246 0x3ef46968cd9148a 0x166c2cc88f71326) (w 0x22cc74c83191246 0xfc773899f127e 0x85c161815b0392 0xfc14e89bc807f)))) (q (q (q (w 0xfe161821702b6 0xa920adc7550ce1 0x42201bc217006e 0x2b5c4914109815e) (w 0x48405d8626843f 0x163408481451652 0x88c7628671089a 0x8443b789248213)) (q (w 0xdc01f82170212 0x4b450141098316 0x3ef4696807f0242 0x269a111c951028b) (w 0x13ec09287d7185a 0x41bc6968cd90b96 0x2514474894b1972 0x62c1c4838d071e))) (q (q (w 0x96c083821e84b7 0x42411182ad0422 0x41e0428037007e 0x10ba05dc0bb1375) (w 0x4848118891015e 0x33a402281ed1d8a 0x26f44dc89430712 0x85c01f8037020e)) (q (w 0x3044b68b0e806f 0xfe4ad862d06ba 0x255c01f80ff1271 0x25a44ad895d11da) (w 0x48409d403f806e 0x8dc03f842f09ca 0x56c2c685cd12c6 0xd743168671089a))))))))) (q (q (q (q (q (q (q (q (w 0xb1c65c40458182 0x49439c895d084a 0x3ef46968093011a 0x23b406080450422) (w 0xdc4b2841d12b6 0x24e2022c03f042e 0x256c01f8045028a 0x19a41a94037806e)) (q (w 0x2c1c2de806500da 0xfe12182d11af6 0xfa022c1f1006d 0x183c436406d815e) (w 0x25404787451056 0x258c68d84830ade 0x20445be8185010a 0x29146058a3d1002))) (q (q (w 0x23b431689571fa6 0x85c4b2841d12b6 0xdc006888f008a 0x15cc28f819681ff) (w 0x2a1481f81cf0672 0x18b41ae80c10002 0x1d443cd800d111e 0x652288011fa6)) (q (w 0x181408d85c90a2d 0xe8427485770942 0x21fc03f84e509ce 0x4012812d08fe) (w 0x25547c88e030b2a 0x205c4b1895b11da 0x7246058b7d1fbe 0x3fc042800d111e)))) (q (q (q (w 0xdc022841d12d2 0x13ac2ec86088003 0x1fb42c682f2806f 0x3f4c5228a21147a) (w 0x260c01b89aa808b 0x3f7c6358095102e 0x319a07fcb2302ae 0x33743f9898908ba)) (q (w 0xe3440085d719ae 0x3f3c6c48c8d0a52 0x41e2ca83cf20de 0x3fa084c3811a2d) (w 0x309476240ff825a 0x1d240fe89e28237 0x1162798044824b 0x4ee30f86211809))) (q (q (w 0x301c3eb85991365 0x374c3a34145806e 0x764000415b92e2 0x2260448ec48003) (w 0x24420c2c12903ad 0x31aa0ebc1ff1ebe 0x1d12085cb230216 0x7b608581290246)) (q (w 0x278a0fec3bd06d5 0x392a10bc9df1ef6 0xf3c10a421f87a6 0x271c84b8223991a) (w 0x2bc2cf425b9fa6 0x3fa41c481ca84db 0x17441e68d58853b 0xab68378210854b))))) (q (q (q (q (w 0x40a161c2cd1d89 0x26c43a042c793fe 0x752164c18b131e 0x1a7c34242cb811e) (w 0x24c476242cd84ea 0xb66425898a85a7 0x9d613a82970d09 0xdf214bc49b09c9)) (q (w 0xca408042f9845a 0x5541208e5306fa 0xbf61c084b482ab 0x28e209ac1351d89) (w 0xf0c6a68d4f01ea 0x1dac55687c30d72 0xc2e0c583cf0eda 0x40c0a280190e89))) (q (q (w 0xbf617e8fe28623 0xb5408181070fbd 0x6247624107991a 0x51c08182f90032) (w 0x32347f18381071a 0x60c4de88ff1362 0xbf41e7818b030e 0xc420c4c001079e)) (q (w 0x23fc0c18187102e 0x60e0c58fdf1362 0x26c40c181071dcd 0x7240c589bd11fe) (w 0x62410883cf05fa 0x163407141078002 0x3fe2071c5cf17fa 0x250a0c1d0470316)))) (q (q (q (w 0x13c00d89ad083e 0x40fc432820301ea 0x31ac62c8aab03aa 0xf3c6a6818305da) (w 0x274452287710ace 0x41c0428fdf0f86 0xbe67e289428313 0x624108818310b6)) (q (w 0x3f7c52287c30ee2 0x1cc2083c1d9020e 0x216a0c1c6230c42 0x204410e41898cfa) (w 0x8764ab8fbd148a 0x173c0778ded10e9 0x16643288bd885fb 0x153c2e78fc50b36))) (q (q (w 0x256c66c8d2d12ba 0x764083841d12d2 0x3c9c2cb8be8820f 0x9840e78095011e) (w 0xc46006888f0b76 0x10e42f9848318da 0x41a18cc00d111e 0x5646fe431d83e2)) (q (w 0x3c9c24281cf0256 0x20443f6842d0632 0x147c439882d148a 0x406c188800d111e) (w 0x344478595072a 0x20444008fdf102e 0xe4460d412b948a 0x173c15b8e7682b3)))))) (q (q (q (q (q (w 0x11fc43b807f0862 0x3edc0ac8939025a 0x107452288110256 0x25844ae88ed12b6) (w 0x25a42ca81c90002 0x41c006888f063a 0x1574497826e8257 0xc541d1823d1aae)) (q (w 0xc3c4948e231162 0x306c27490270076 0x4840e780251bfa 0x291479388770fda) (w 0x16540e48e0312c2 0x244c4ab888f12d2 0x7240008f91001a 0x2d5211ec107063a))) (q (q (w 0x258c762807f0462 0x142c5e88ef109ca 0x21dc3cd84310366 0x72470189611fa6) (w 0x3444789690b2a 0x8f40ac89390256 0x618e8001020e 0x1c52083c83d08d9)) (q (w 0x3952095c527075a 0x168c1da8fc90daa 0x348c08385a70256 0x404286631a1a) (w 0x33e4179840a8257 0x1f243b5886f152e 0x3741fa8ec50f86 0xe040e4846905aa)))) (q (q (q (w 0x1b546184159a042 0x13a43318c4102b2 0x353a0acc0010256 0x208c83287cb05aa) (w 0x16346b08a0f036a 0x4ac274851302b2 0x4ae00080851b3e 0x168c29381090e29)) (q (w 0x34345f3834b05aa 0x42609580010cc6 0x1c543c183811269 0x4ac08485370b3a) (w 0x43318d9f010a 0x1ce0c580728213 0x1cc4cd90170da5 0x4ae04a818480e7))) (q (q (w 0x2140acc1a5136d 0x26c447f80010dfa 0x1ce08480731372 0x4264d18bbf0a29) (w 0x47e284d30421 0x6ce2698000830b 0xb7c3eb85fd0219 0x16342c9858f006e)) (q (w 0x1f0c40b88630fda 0x10e47ef8a4502ba 0x26440d982110232 0x6144da88ff1362) (w 0x35ca086c00100e6 0x326c60b8d4d0c9a 0x40042ab4185879e 0xa8436741b38502))))) (q (q (q (q (w 0x4668118118847b 0x9be14f818b01c5 0x174164828b02f9 0xe1c1c185a71012) (w 0xf3c6a6838110ca 0x4ac7ef87c311fe 0x1764c88a450ee2 0x250c02e81190421)) (q (w 0x26e202ec26f1322 0x9bc47f89b102b2 0x437e808500ba 0x1760ec810d00e6) (w 0x218c3e184090c2d 0x1b9c56d40739fbe 0x814654890c821b 0x11543c141198402))) (q (q (w 0x4ae33183090cca 0x5664cc8861115d 0x816305892d10cd 0x22447be90a92171) (w 0x3b14137ca0107f6 0x1dc458a8d190192 0xecc2aa4281948a 0x3c8c0be80450332)) (q (w 0x179433585850a36 0x1160908a451022 0x146c4c885cf16c1 0x1642d38585008a) (w 0x20441408121010a 0x4b41404045948a 0x512022c0450422 0x23fc7ef810b102e)))) (q (q (q (w 0x26f44c88d2d1362 0xb2a085c0451a5a 0x26c40a281ed1306 0x205c12989bd11fe) (w 0x4a452287711fbe 0x264477380e2828b 0x42c02281c9028a 0x20840ab89908217)) (q (w 0x42c108812d1a5a 0x94c49f4045808a 0x76416280451286 0x1d9c63483e2808b) (w 0x516106825c8217 0x21fc59183511441 0x6662d3867082af 0xff2129c12d0422))) (q (q (w 0xbe212ec3b31382 0xa0610881d9058a 0x3b144188d630289 0x14cc405823708fa) (w 0x250c4a5807f0a36 0x764042842f17ea 0x18b40908281089a 0x8de162893d008a)) (q (w 0x31ac140c1d9208d 0x315a11bc2c5046e 0x16540ab429f8b3a 0x8dc0968045058a) (w 0x4b40ec8d2d137a 0x3b1215bc2370422 0x24043648de31502 0x14cc23e80631f7a))))))) (q (q (q (q (q (q (w 0x2fd402c8ab900fe 0x48404284e9085e 0x302c0ab8a2116fa 0x16340ec8237058a) (w 0x18e02282b70ce2 0x3afc77b87451c91 0xade6058b7d04f2 0x212485a8cfb1d89)) (q (w 0x19ac0c5817d0766 0x1dc40ab858d0bca 0x31ac522807f1e92 0xb14108812d1646) (w 0x7640318237008a 0x11602280630332 0x76a031c0991e91 0x2ab40ac41998826))) (q (q (w 0x19d20accad915f6 0x296401641db9b3e 0x100417f8420846f 0xacc4a783f88593) (w 0x42e45a042b385aa 0x86a165c18b02fa 0x62c7ad86a51362 0x34447812d039a)) (q (w 0x188425589aa8437 0x183c2738e8110fe 0x1d1415b882908fa 0x2a1410183231282) (w 0x1fc6058b7d0c5a 0x4b423f808d0126 0xb1410d802485bf 0x34447802505be)))) (q (q (q (w 0xb41628ec503b2 0x124a16fc085008a 0xf1c38742f38316 0x42c3848e570952) (w 0x1140f7802d0392 0x2140ec82df05f3 0x4644c9841685bf 0x72410d87651d82)) (q (w 0x223c5228771025a 0x9401681d9001a 0x3b1416f8045058a 0x76417c421b810a) (w 0x86e042821b05bf 0x11f43fa828509cd 0x80c19182b70006 0x2a1403f8093011a))) (q (q (w 0x2914400812d08fe 0xb2c1458712850b 0xc5c20a8251045e 0x1a9411b8b551362) (w 0x62c0c38f4905e6 0x1e6c016812d039a 0x94006888f1fa6 0x224c4d542cb858a)) (q (w 0x138c273850b10fe 0xadc3a2847d0902 0x23404382030646 0x2a14142807f0126) (w 0x21e096862d08fe 0x21c1798d8b0595 0x94006888f03b2 0xb4762821b058a))))) (q (q (q (q (w 0x183c13a4087808a 0x1e7441582f7050b 0x944117898f1306 0x8dc5aa81ef0597) (w 0xb409681cd0d4a 0x302c5be8fd30f36 0x338a179c00d111e 0x11fc81f8dfb078e)) (q (w 0xf94016808705e6 0x94096862d0392 0x114006888f058a 0x214762821b0d66) (w 0x11404282de808b 0x3b6c4908c0e808b 0x26fc20b40878a16 0xb8416d87128437))) (q (q (w 0xbce10d89d485bf 0xbe613c85530d4a 0x8c416a8f6b06d1 0xf1c1798309a0e2) (w 0x734542903f0406 0x1e6c439874b05f2 0xbce16280251fa6 0xbe67e280e30421)) (q (w 0xb140ec90471286 0x23fc4d884168623 0x18d218ac18b1eb6 0x86c16f861f0c3a) (w 0x2e741018873105a 0x38c4dc421b84f2 0xd8c046821b05bf 0x2a140ea82110252)))) (q (q (q (w 0x1dc418a885b18d6 0x1640228311148a 0xbca10dc1d91d8a 0x344478025025a) (w 0x1141628ec50436 0x129c343421b80b2 0x240c3a78e090776 0x218c40b87e31316)) (q (w 0x26c46058b7d1fbe 0x2c442a242f38d2e 0x2c8c041801f04de 0xbcc4c18129046a) (w 0x3d6c47f86971096 0x62c0c381d91426 0x3f7c421821b00b2 0x21cc4168a450ee2))) (q (q (w 0x26d200fc0450622 0x3bf404e408381c6 0x1d143ac898b1c12 0x13c343409d8e7e) (w 0x212c4d8809d00a2 0x210c40b869701c6 0x7546058b7d1fbe 0x16408c8a450ee2)) (q (w 0x31ac09481230562 0x8440ec808305be 0x1dc410d801f10b6 0x7e0228311148a) (w 0x3fc4568878b1eb9 0xecc164404f9172 0x2b444a940838392 0x230204ec2c902c6)))))) (q (q (q (q (q (w 0xe0404e85af0216 0x13c0e482c90106 0x3444781ef03d6 0x214022821b003e) (w 0x13e2cd816c803f 0x73411881fd0aa5 0x20e006888f025a 0x27600681a7111d)) (q (w 0x18e00f81d900c5 0x2bd474587111641 0x1b2c1e38dab1d52 0xb4413882a11556) (w 0x754108807f059e 0x29146358771025a 0x18c0228307058a 0xb141404063803e))) (q (q (w 0x38c04c817a8217 0x42c16281d91286 0x9a031c01f00c6 0x26d2013c50b015e) (w 0x48e0e881d90aa6 0x62c09181d919f5 0x114522877104f2 0x354c58e41299d8a)) (q (w 0x100c16a87f10862 0x84403f8b9d014a 0xd8c44b888d0242 0x39c4635885b03aa) (w 0x9e40948a850c22 0x21cc4168a450ee2 0x3b9a094cec5008a 0x1dc469781c903b2)))) (q (q (q (w 0x9e40c58123148a 0x1a5438e4163808a 0x48c0b1850b1db6 0xc5c02282790316) (w 0x18dc21880a48247 0x96407189b51322 0x7643ce829305ee 0x1fc0468845173a)) (q (w 0x80c1b181210422 0x40fc635885b03aa 0x3240918a850c22 0x21cc3b8882d0252) (w 0x11435983e5148a 0x42c052cec504f2 0xce40cb81d48217 0x40fc635877101ea))) (q (q (w 0x42c07aca45150a 0x18c76280a511d2 0x21400f82c500b2 0x2964fe8f5c80c7) (w 0x35f2085c3d112e1 0xffc5dd825f0326 0x72416283070592 0x183c1664123808a)) (q (w 0xaf41658b548253 0xf940e680830d4a 0x9e4012888f025a 0x3f4c3cd88730e96) (w 0xb140068c0b16fa 0x265c23e8c9882c7 0x23418482b7112e 0xc8c1e3807f0126))))) (q (q (q (q (w 0x2a1481f847f1d82 0x1dc43a5879b02c6 0x3b1452288731fa6 0x7c35980590246) (w 0x34447812d008a 0x18c0f782c5004a 0x154482401f810a 0x2642022c08f03aa)) (q (w 0x1cf43ab406382b2 0x23e00d808d8136 0x7c0bc8cc91d3d 0x2bc18286248127) (w 0x134079808e8137 0x3cc617836881e7 0x8c4838855305aa 0x23f42d68ec504f2))) (q (q (w 0x1ebc3cd88db03b2 0x230c26480c91fa6 0x332400f809311ba 0xe04159412382f2) (w 0x5667e987510f9a 0x16c474086b70e9d 0xa4c17b82b70c1e 0x26944fa88290f46)) (q (w 0x2d54128822f06c6 0x13241f280f314b6 0x2df47e987510f36 0x7c46e88c31816) (w 0x3b140c7818d0c5a 0x1c4c414828481e7 0x9441178159134a 0x3f4c3cd8a5b16aa)))) (q (q (q (w 0x230c46b8c0b16fa 0x566762818f003e 0x1524257846312e1 0x282c2f487350e06) (w 0xee41908e83125a 0x234117836b06d2 0x16b476280f302b2 0x235447e818d031e)) (q (w 0x2374091862d03b2 0x1ebc5228a970126 0x3247ef88631fa6 0x5e466488c30992) (w 0x7c74f4093803e 0x1a54315881c81e7 0xd3c2024123858a 0x2bc04d8f7d04be))) (q (q (w 0x2bf204dcec50b66 0x2d52057c27906c6 0x1f5c03f87470456 0x13a4231853f09c6) (w 0x282c1e98bd908fa 0xc847418bf7125a 0x235466c8a85207e 0x204400f88d71186)) (q (w 0x3f4c3cd8a45152e 0x32220acc09b00b2 0x1a1c30e860f0522 0x23411580511dee) (w 0xb5452c8b9d003a 0xc8c1e383ff0612 0x2a1481f82030642 0x5645c2812104f2)))))))) (q (q (q (q (q (w 0x132400f81d90136 0x3f4c3a887af0f36 0x24c0648c0b16fa 0x1d3a00ec08500b2) (w 0x1d240694093819e 0x34e5228a970c2e 0x2f47ed8a1f1ba1 0xc1c3364159951e)) (q (w 0x3a0c43081bd1142 0x1d4452288111d8a 0x23547ef88631fa6 0x154a0b1c059003e) (w 0x33e13c9071019e 0x236c069810711c5 0x6f42c684e9019e 0x58c741892d1416))) (q (q (w 0x235443e808500b2 0x1e6c5228a97003e 0x41e0ec801d1fa6 0x25d449b8fa71201) (w 0x5b61d9831a82c7 0x1dbc2ca8e45113d 0x58c72b417b97fa 0x5620b1c9bd0e92)) (q (w 0x1965478e7f00ca 0x1c6118807116a9 0x13a415c88e71511 0x26d44968a0b0b1a) (w 0x291454b81dd00e2 0x3b1402c8fd30f36 0x227a038c2c500ca 0x41c42a98cd10126)))) (q (q (q (w 0x9e47e9879b0d8a 0x27642ca892c8127 0x1c410881630126 0x3b1402c8a45152e) (w 0x292038c2c500ca 0x163445c84bb0bca 0x173c4968861144a 0xe0483d4093936a)) (q (w 0xb5403f840103ca 0x24c118907116aa 0xb140328ec500e2 0x1e6c5228a971022) (w 0x218c7e987510f5e 0x2e7a038c0591fbe 0x2a3c0ac89750922 0x162c0a58144814b))) (q (q (w 0x2d7c3d9855113ee 0xb14338844d03ba 0x2a5c0bd819a828b 0x1f4480414b948a) (w 0x25d44fe8abb02fa 0x34c8378e5709d2 0x3e9c4204163937a 0x8442ca908f12ea)) (q (w 0x78c2e083fe82f7 0x2d545ce807f05aa 0x64e13c8fd30f36 0x24b40bdc93702f5) (w 0x8440a590e102c6 0x2a5c0528ec5028a 0x1c47e98751148a 0x740ec8107010a))))) (q (q (q (q (w 0xec42c685e6828b 0x52e448816d1372 0x16341d988e50635 0x291454b814b17fa) (w 0x198c61b85a28297 0x2940a584f50976 0x41c0428071028a 0x283200ec01d03b2)) (q (w 0x2f418388490476 0x2e144e28cc880e3 0x173c50589cd09d2 0x2a5c4a1801f1192) (w 0x1a2052c2c5148a 0x34d4148410785aa 0xae4428414584ea 0xb1400f88c903ba))) (q (q (w 0x2b5c25d825c8297 0x163445489750296 0x1d444318bfd10c2 0x29147e98fdf1022) (w 0x250c0428059014a 0x764162801f1192 0x4ec643401d803a 0x163c2788e090872)) (q (w 0x282c48040a58b26 0x395c2888d6b09e6 0x2ac62e413ba02e 0x33442ca82048297) (w 0xc1c7324125824a 0x30dc08b85a282c7 0x100208bc4bb0cc6 0x5b616283071c8e)))) (q (w 0x5b45dd852f07fd 0xc1c2ef416d860e 0x35616a80d4832f 0x13c47618bab1049) (w 0x19b9afe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644571167),(1,1805962143481282566),(4,571996610354788217590283305126),(6,1761313),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(14,113812474175520),(15,1581087),(16,69822255308818909634895902),(17,3357640723524913201178),(18,12214255649),(19,8892262988718240293009),(20,136903090692231),(22,15704342561),(26,14161666199),(27,193519348719648),(30,968380034837635207),(31,70730683667472810146668686),(32,968380033428332689),(34,100955857984381888701390859),(35,118208171581585),(37,72846414640353094015361169),(39,66528037380128),(41,58830448975883),(43,1116998270368808993),(44,15705055338),(45,100953349583007976342020160),(46,927847080716927007),(48,932341891634405515),(49,15385638519647163875406),(50,70730646931628243549544607),(51,1053958324973297819),(52,4169446095849487859729),(53,16174817449),(54,70730683775563600458129553),(55,936862535705043083),(56,8892371088854333382815),(57,136895372206112),(58,12618117938602933084182),(59,75264524642092372290936977),(61,1035933477075992609),(62,7121258451406152687760),(64,4132543599405718667321),(65,93695551297136765450838043),(66,235),(67,72846414689906435355443345),(68,1085494516071407662),(70,193128923104871765245213884422),(71,193128923104894284342929514506),(73,4237620762788923189125161873250135524581883936),(76,132504104591517),(77,1053956125211369518),(78,36574175471428931785343009),(82,500954136914040568625366261630482141274144),(83,1085463728604979335),(87,747774121335623779011663355927),(93,8855369496720516964464),(95,1085473623672750113),(96,127005874454574),(98,1085460979356147758),(99,98968060395688),(103,91277847448051572065820689),(105,1040445321496985632),(106,69520835506151994505420842),(107,136902150856750),(108,981890282352541723),(109,299615645498839314926544371745),(110,9187564043225642967215),(111,247613398103517349159771635746),(112,105563720335393),(113,968323949811458074),(114,1117024664419754118),(117,70730683825116388485349511),(119,409871548703563798),(120,1657386792460492817),(121,15772164254),(122,32340758134739167386787866),(127,30226355579649164243632159),(128,833264898855452814),(129,126456119214201),(131,6530656367681053392913),(132,5050916742488944647762671949963409),(133,4427745545031283966013),(134,136903627571317),(135,9150621008333282427014),(136,824256598410469415),(137,132503030833198),(139,136905372786881),(140,15704399907),(141,1040455772025577518),(142,8486430074260350001227),(143,409875948964872224),(145,616564870247831885156495237150),(146,106394622792131698473230368),(148,1630497685847719981),(149,75264524642103369621954705),(153,14362787926),(154,1053956124540198958),(157,539806844492004792758541459488),(158,981880936705785991),(162,7343009794146341848752673775804461),(165,869290946491310225),(166,113811198828701),(168,113809185431598),(170,968374536943812743),(171,571990866776021933899389329430),(172,1053956124003524746),(173,556765093046609211562896196529504838287394),(174,30226466300663598353530912),(175,911186135677844757717288017967),(176,132503030603822),(177,8892371081156543897735),(178,792727004046802990),(179,1121528812326428718),(180,9187564043225038971025),(181,1121522765348356274),(182,8892366577556916600991),(183,1121522765482598578),(184,8043492064050910281793),(185,1085494516138827951),(187,126458267287699),(189,6369290704536314253491861336039471),(190,981883686357368922),(193,25502195772),(194,792356888744416792031225454624),(196,767609265763046435616196919327),(201,869282146437947430),(203,1085496166010183852),(204,136355549864131),(205,72543629778610979477266511),(206,69823399047483876339875872),(207,7600923300078620508177),(208,1040432129304018990),(209,614090803557945502307043065990),(210,36271944034539673672237088),(214,1080962878159519856),(215,208914994651196),(216,409871550918361120),(217,8670793972343089799310),(218,116561924391106),(219,8043645194134822412318),(220,30226576909051202770370594),(221,8043492047005258350622),(223,614090803668837668371406192727),(224,1121523313090617503),(225,1121523313090625711),(226,72544183180945835818401824),(229,9150638968851023798327),(233,72544183117895438619295776),(235,11142914320168420458531),(236,219),(237,1121528813870309583),(238,118211392823431),(243,114860719424524625187266624),(244,8855473096552094556231),(246,123615579888876152573648906),(249,8855139778499468075025),(258,12987588811662685831200),(259,873790146729820294),(260,107213860454534),(261,873796743799586950),(262,124804368777350),(263,2170470387006001383196273712422946),(264,1753174),(265,14905419600110310195234),(266,8782530966036288790872029934207008),(267,109416937341177061731745839),(268,206724829847640),(270,510089328019528947773993115674),(271,63145794622822810395751611408964771874),(272,1040432681274490926),(273,130869909614862015819759648),(274,75264524655613069059784898),(275,107214464712872),(278,100617059360889),(281,129361814882671981649723418),(283,11142887289224807325710),(284,8633900484195738050732),(286,132505111232683),(287,1085494516071604369),(292,8523413684433464967302),(293,114363102060679),(294,1035927981128999046),(295,1121515618656944322),(297,9187518994024424005655),(301,72544182757543142570188832),(304,463918595677175822),(305,9187532517478629826741),(306,1085481322737418398),(307,911196413097004634481961066529),(309,9150670554527931367533),(310,69823546711526053099462801),(313,70730683825120790692946095),(318,262473513392659557448776220682),(320,100059182260251),(321,594282250333222840224126910603),(323,128654404575370),(324,1040432131384664214),(326,8043708243432174190624),(327,96217939026059),(330,3166841946426044148029137236295895989476368410),(331,8892285520461749043342),(332,9187564044875044675765),(333,747785607533317614725862613039),(334,614090803668666511784893947959),(335,16711852216),(336,1941675),(338,409868252383363101),(339,127007485534297),(340,69823103579789032274984992),(342,117655864999968),(343,5801308951070501670040342881190022),(346,409863303372996639),(348,118761685508243),(353,792724803412148267),(354,1581239),(355,8486470661638013960313),(356,869295894897606689),(358,199018786078765),(361,8634112168222100758574),(364,123324010913296564483817565),(374,55010072688448971338891281),(375,292764765259038737),(378,14430150867),(380,50029926801434),(381,797233352923136033),(382,7637591607692767780886),(385,69520318659500675223257135),(388,6288294751253353455229048109522966),(389,710607809052898828601344122903),(390,136903761952962),(391,8892267487368790024328),(393,43435876941838),(403,12282405011),(404,12282405043),(406,12282388627),(411,9150301219222755262584),(415,6715331001493094449206),(416,129208120033446),(417,940870701616424578266083983432),(419,2089335804690251615226250368565254),(420,13893132430),(422,1035945575932190859),(440,303),(441,777456570030575202079691063336),(445,105563586428961),(456,113811735502881),(457,58034195207588390975832111),(458,1585317102519705677),(459,747786512973150579356504145934),(461,75264155630656302309892268),(462,9150548929847785488473),(463,8486322022506594091054),(472,136903694753961),(479,172627352502283),(480,30225359347378395227045894),(482,58827899027503),(492,62129588371516),(493,1441187618644819997),(503,35738154893360),(505,1072086299564976659041660256288),(507,856725236946700783730016108570),(516,114859759901043836433473568),(523,34156102457735250490703903),(524,1044962120432017454),(526,981890276178255899),(533,824246153520488512),(534,1612415116274950179),(537,297137346941367964621597106216),(541,103375480398456633684475911),(543,1945599024791339022),(547,74961407666921881160179847),(556,8486466158589753508040),(564,1121528813870309552),(570,9187577558973266985127),(572,131952066846832),(575,17044175241230),(579,1630361895557521419),(581,2211005499581924213504224828604426),(583,827043686533867342118183862342),(589,1085484072456282306),(596,869298093920862241),(605,136905372475561),(618,10603962398),(622,50033148305437),(640,8634058125027579355278),(643,1085496166949920910),(647,132504104607790),(658,63779258589276),(661,14698586323),(662,14295916691),(663,103915929821352),(664,788217356501565579),(666,1017930627868450997),(667,1085484072456175761),(668,1085463729074856075),(669,69521130730622216217723014),(675,856725237389638850569405431838),(677,1085474174569537681),(679,981890277789138976),(681,463901001343385614),(683,810744151738220686),(689,6368924221690398223423438432845830),(690,9003002018649834406045),(696,4746653365566915461945483857084550),(698,1540279456911376406),(699,954878033860771985),(702,98967590600871),(705,8892375600152152965314),(718,16712114389),(721,9187564043223227007144),(725,136904701452471),(726,869290945954422814),(727,544997684231725112),(729,106115221299246),(731,1558330689396105298),(734,810745251450986635),(739,1053960524197716115),(745,481935193746874447),(746,1040427732532715665),(753,8892384591955493249181),(756,7785373756),(757,106394622638975222121422880),(758,36574175457913735997825058),(759,13024270572896614318160),(760,827014676889565655717609332750),(761,12765628834750780792858),(762,911196411547415061556288290863),(763,100949106358957323512569887),(765,74962034874184199735730190),(770,193520221225040),(771,193520221224992),(772,193520221159456),(775,23757373539),(778,107214665932886),(779,6174736416),(788,12617969311017995788295),(791,34156139364758386114945066),(797,1085496168627699915),(798,91277847348954237784825873),(799,596757828438624641545449865355),(810,13960339651),(814,277330306866150144393750085666),(815,297137347494716228791800496162),(819,11806780985167745253406),(822,1053948427489370269),(829,968374535870193809),(839,8892267498366054039708),(848,472903802216063014),(853,172627688046618),(860,1414180315135885343),(863,8855364976076176875535),(865,824241199207882778),(870,7158160946752088260742),(873,62128581517344),(875,32342160285472444838887455),(877,16443400371),(878,120408805466269),(879,1859763),(880,8892199930625599651856),(881,8634098661821265633415),(882,1121528813870317781),(886,1675405039931916340),(887,940940827136052750355679158304),(888,118761685704851),(890,118211393020051),(891,1540340479873966102),(892,508942495779250208),(896,16174932169),(898,14429905077),(902,58034306063719059505422383),(905,30225174861921610354475014),(911,7158165463546727735434),(919,114856808354500722469601358),(923,424),(925,8486466158039661658246),(928,14315123789751604543522),(929,1823976541990764550),(931,15089887040847405711394),(932,1585333595462623264),(934,594281948101799446365155541024),(935,6174670880),(936,3547451),(937,927847086018904097),(941,1121528813870047413),(942,9187347830307395084318),(944,3186971),(948,3514653),(951,1117024663345430617),(953,62129386946608),(957,3318049),(958,14499591230488700059682),(959,14647165183078376472610),(960,14794739135668052885538),(963,1121520566660423861),(964,411078048925814595148352666896638757109794),(967,1040450275608092807),(972,32342123342444149682331662),(973,3547439),(975,2028399432408039214169089823227920),(978,30225137972940911122120722),(980,4427745545029807398930),(981,3187043),(983,3547447),(986,7248511041),(987,3383611),(991,486439341317767194),(992,80273610948709),(997,3547457),(998,30790016974870),(999,12885663808),(1001,3285347),(1002,1824012830304206920),(1003,1837523629186318408),(1005,96768768565387),(1008,3318099),(1010,299615645461887276137289482254),(1013,3481935),(1014,3514703),(1015,120411020517526),(1016,14430150806),(1019,711649014735487006),(1020,1072108970650359255324858507286),(1021,2213798457623762386966),(1022,107215269904417),(1023,3449175),(1024,3514711),(1027,1053939081573400742),(1030,747786511755557377502876131366),(1031,1040432130981879955),(1032,3514715),(1033,136903627563186),(1034,1035908187906162790),(1039,107215269789729),(1040,1117012560395837527),(1042,1080944184179867760),(1046,3449191),(1047,3481959),(1049,8892384591955493200028),(1050,1085495067438227601),(1052,3481963),(1056,1116972981198831736),(1059,9150449851754554531870),(1060,106114617548942),(1061,1657386792527913033),(1062,7084207329024163233825),(1064,7932816104309470052406),(1065,297139765567842494871593426978),(1066,1053922586415644778),(1070,13355951674953587875887),(1071,15705358563),(1072,14021083914120836374557),(1074,2213866024262623813658),(1075,1080983771161509969),(1076,9187514482735061278822),(1081,420),(1083,396364600662482975),(1084,72543592822071887384543262),(1087,69823103931107737904537631),(1088,114363102478407),(1089,594281949061138232290790604830),(1092,16711606419),(1095,14362001441),(1098,96723216235200369814011936),(1106,3948067152569081397327),(1107,69823399006950929938399366),(1115,14351922699557398528015),(1123,1040427732599824519),(1129,1080969474289303585),(1132,70726329902555008782991400),(1136,7084198292683890360352),(1138,136904701575337),(1141,819735405792378934),(1143,864771402066083904),(1149,1080949682140225564),(1152,981864992377716826),(1153,114856808354507317928738876),(1154,1504264403250921486),(1157,299613227610234533879222730786),(1159,118209245339793),(1161,8486466157489234174016),(1162,35737282256913),(1163,105563586011200),(1165,62129588273200),(1166,12886179901),(1167,360331405596942367),(1171,8855491059269262237710),(1172,824258248148435080),(1174,193520154116128),(1177,75264524655623515695136942),(1179,13892837511),(1184,14942074387581001416719),(1187,17780452845531537844068355078585835538),(1199,932332544376094865),(1208,4427745545031283966004),(1210,113810125070475),(1213,614090803558139176332473483398),(1219,255045873156951779398740230154),(1220,222657816272968),(1230,4237277715955412646778460527673687015415996450),(1237,1837523629521952844),(1238,193132550029904561722414415878),(1256,96723216208178772049739808),(1266,1053933581800390702),(1267,9187564043223428407471),(1268,864778550032556093),(1270,12322934004626561294410),(1271,927828394523099279),(1272,100615448510494),(1274,1414189110893363247),(1276,1035946124077424787),(1278,132504104575133),(1285,6107562016),(1290,4169374005818715938830),(1293,66528238829624),(1296,5906235424),(1297,1080977170870444062),(1299,1080950781651853342),(1301,58034896418086661211111488),(1305,1116999922856960055),(1310,3547423),(1314,428),(1320,113811735699591),(1321,1288079523354763278),(1324,1360145914559586318),(1326,4464526447035571208224),(1328,968374535870169230),(1329,11437526296992653131814),(1330,108205650081569638412247110),(1335,208915330334773),(1337,72541415948638605697663088),(1339,932332544376094855),(1340,968387730009702535),(1341,292760366876983322),(1342,1121528814205984944),(1346,58827227914266),(1347,14429708430),(1348,14429708442),(1349,8634058129426230091926),(1355,3514721),(1356,14429708315),(1357,409871550918295584),(1358,15200986373594341408848),(1360,75264524556531677361733805),(1361,4280054488404861517856),(1362,544997684231667760),(1363,3383643),(1365,4026875930),(1366,3416379),(1368,1630427866859126826),(1369,1080949679992610849),(1371,1085468127255666827),(1372,1040449725382910154),(1373,1040445877024710791),(1376,3481903),(1377,8486484158686758821927),(1378,25502253085),(1379,581901641568037320048244023430),(1381,6641625099887354978334),(1383,981890282486972449),(1384,106114617548957),(1385,11437526291494759424041),(1386,1040432131183337622),(1387,1117010367546597430),(1388,3416445),(1395,409875948964806688),(1396,9150404802557899964446),(1398,118761685377159),(1401,932341340804694166),(1405,3416411),(1407,1053947876525031457),(1411,1040432130981970062),(1413,35738154827808),(1414,15503745190),(1415,12885770304),(1419,5030631862444790136849077864095777),(1429,3481969),(1430,13577348635934461386769),(1432,1414189110020775962),(1433,614091105900292572028834799814),(1434,70730204155700334916419614),(1437,64987400504012844940984455),(1441,66527433523256),(1442,30226318708694410943070226),(1445,130307833036972),(1450,1360145914492403726),(1452,9150666051479267647654),(1456,1558296054712647711),(1458,12322934004626561294350),(1459,136904768463029),(1466,8486322008206566809616),(1467,12282224782),(1470,3416427),(1472,1085481323139809415),(1474,113810125013137),(1478,1080943079768596527),(1479,1396207697464320022),(1480,1711429987989159996),(1481,14698414144),(1482,12885639232),(1483,1657386792460615728),(1484,8486326530506415587462),(1485,8634058125027579117706),(1486,26391433527334),(1487,114363102093451),(1490,6494042138998845087879),(1492,8486466158589753491595),(1497,569514684835354546158457708586),(1501,12953493680),(1503,9187564032778806075537),(1506,87421711687819),(1509,69822624248208381566926986),(1513,109416642166234889975349290),(1514,10670530575),(1515,1040455773166362759),(1516,50583642456090),(1517,481935743771099215),(1523,1121528813870252208),(1527,12282306695),(1529,100615985438855),(1531,190221619118106),(1533,8634058098081557733406),(1534,6107627552),(1535,936862535235395729),(1536,120407194837134),(1537,716158662482206859),(1539,1585333594590093344),(1541,416),(1542,5905842205),(1547,63779258589244),(1549,9150620994039631102016),(1550,486439341653360672),(1552,7932924206644854997131),(1557,114363102478471),(1562,13577312604387052888111),(1564,747778050492341194612722188326),(1566,13355929156955451023407),(1570,7084337941660231131169),(1572,9150404803113427607606),(1573,11585037213480861949983),(1574,1080992019110232231),(1576,1558296054712582175),(1580,4026941466),(1585,1121528814205984976),(1587,103375627981416972908396614),(1598,113810125045806),(1599,10603937822),(1601,981870491076804751),(1602,9187564043217320550432),(1606,4362469408),(1608,4362485802),(1613,62129588469840),(1616,4746653365566915461932288912212102),(1619,508965587066945553),(1620,62129588420650),(1621,940939005888303287318314573850),(1622,936862535705018507),(1625,62126769430560),(1626,114860939916212598708338768),(1627,1657386792460812367),(1630,113260167405646),(1634,57491484122092335728539755907505143818),(1636,113810125045905),(1638,62128581705807),(1640,136354072559709),(1643,117269494144196338226946082),(1646,122105197422654854925770786),(1647,4362469405),(1649,132504104698001),(1653,508942496047685664),(1654,12214681654),(1656,118761685827767),(1657,1085495067505336465),(1665,72542633384203475841572896),(1670,1121528813870252205),(1671,9150512881256066572303),(1672,9150666051479267508390),(1678,62128313196576),(1689,936862532618076299),(1692,96768432914478),(1693,14020646993487718981692),(1697,8633909488645743829134),(1698,193519885656144),(1700,16711688368),(1702,175926222979104),(1703,175926222913568),(1704,96768164479022),(1705,1612416766616059942),(1711,12214550582),(1712,1085496168560664777),(1716,1058460275534569670),(1719,2271877479334687806636249575604240),(1726,8486322025807343861928),(1727,131955220938833),(1731,123616834470152191827386402),(1735,96217939001479),(1743,136905372786883),(1744,12953452713),(1746,932341339932188702),(1753,1414189112973713437),(1759,968388282986668167),(1760,87421241925678),(1761,9150670557827942441133),(1766,59489078611643519304379446552884011050),(1767,1067481769178652810),(1768,1053938531213467790),(1769,208914994782253),(1770,8486470663288824971398),(1772,1080969473349263407),(1774,7158124910807975280774),(1775,113812541137055),(1776,869293696008462448),(1778,120407194837142),(1780,1441187618040840209),(1783,4464639043075850993704),(1784,1121528813870399654),(1785,172627016982570),(1786,1049465171377447046),(1789,927828394320977935),(1793,105563720646689),(1796,1585329197416046624),(1806,11745353863),(1808,810742502202261534),(1810,1072111387911702669827462397966),(1813,1085496168627437740),(1814,72844938756707060769087634),(1815,70730536057486475783192714),(1816,8523413693231168536710),(1817,100616455315603),(1824,87421510311982),(1825,4169428079254035374094),(1826,1585329197348552721),(1829,63145794622822810395751611408025223202),(1832,7932924197847889428614),(1835,14631010397),(1840,107212048482320),(1844,6457072074813548388382),(1846,8892141388779454971934),(1851,66526628208720),(1853,118209849516191),(1855,579425459663898571157869510815),(1856,1630362445917470767),(1857,119857371389982),(1858,1121523315976298665),(1863,8671005660219421368459),(1865,8486430102296889712670),(1866,14026498080),(1867,6752183951195412414550),(1869,96768768655499),(1871,15771877406),(1873,7121294485151041167390),(1880,1121528814071316649),(1885,1080977172481056822),(1887,199018785882147),(1890,1425454),(1895,108202698242195238399959087),(1897,8523269561548874702986),(1900,15705333939),(1901,1085497266461343889),(1904,4169446096401324277792),(1906,100615985537171),(1909,4746653365566915461945481910894726),(1911,101167351980179),(1913,12282224794),(1914,1085481323139948679),(1915,58830449360938),(1916,58639691477383589835980938),(1917,8670902060383414247575),(1920,1053967119656853683),(1921,190221619118109),(1925,1116991675178483832),(1928,8671005660219421614219),(1930,13355924648408021327914),(1933,124806650757288),(1936,113811735699601),(1938,5368971293),(1939,463919145969901590),(1943,1040432681274720431),(1944,828748653166485640),(1945,465522895143708307142464802077541291606022),(1947,10604068894),(1949,8523364137141049614495),(1950,1121521114201645228),(1954,8486430115490425069607),(1955,66526561099856),(1963,1053942371987087403),(1965,1080983764852793371),(1967,11142342363015744405542),(1969,1085495067438088337),(1972,11437373169657520111647),(1977,1396163716931960851),(1979,91282533493058971835424782),(1982,106115489980561),(1988,1067467472507117710),(1991,62129588265008),(1992,105563720744993),(1994,13209463089325224550438),(1995,111230030895656837764153374),(1999,136904701304967),(2002,747804643539490373091471999016),(2003,10671595667),(2011,927847086958428193),(2013,8523413693231168536719),(2014,50029926801422),(2016,13960241230),(2017,1035933478015516705),(2018,50033617797151),(2019,7084261373319203307553),(2020,1121530463808970936),(2025,432),(2028,136904701403248),(2031,413),(2033,35738154893344),(2034,4362534944),(2035,1116998271308333089),(2037,1121528812259319953),(2039,711654509138903082),(2040,12953493661),(2042,1441218405574565920),(2043,136902151151773),(2045,1121528813869506649),(2046,8855301933380122583070),(2048,824254950418817166),(2050,65894058092333657894682656),(2051,792356585258722879859044245536),(2052,7158165463545855164550),(2053,7600923328665922953231),(2054,508942496047562769),(2059,119860592615502),(2061,12618036865563303231567),(2064,1121528813870317752),(2067,1080977173152145472),(2079,58827899002906),(2081,127006680727726),(2083,981884777949028379),(2088,85771571175457),(2091,13872496536164938293303),(2094,87421510361223),(2095,1080992567254687822),(2096,50032141484061),(2098,1121528813870227632),(2099,1121513417552928918),(2102,481920897947926575),(2103,66526292607008),(2104,11142315362309238030383),(2107,1085496168627544240),(2108,128657491050589),(2117,1117021358501781547),(2119,94909827478771120194125871),(2123,1080992560945946667),(2130,131951865233501),(2132,136902151053457),(2136,114856808354500720858873916),(2153,8043591158639566192672),(2160,1085496168560468137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400305 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26245378dd30425 0x382434b865b0dfe 0x238c7cb8d1d180e 0x235c46188d111be) (w 0x218c4218a45152e 0x1046bf41a79fbe 0x302c4c880631416 0x654576813a837b)) (q (w 0x163472b8a89150e 0x291454b8d1d1c12 0x120c54c8bf68277 0x8440de813b1372) (w 0x69c4088a97024a 0x49602c801f148a 0xf1c43e810707fd 0x3a0c4418ee10eba))) (q (q (w 0x7c46888df11aa 0x13dc085410780b2 0x1cbc10885930b1e 0x6f45fe8a0b2162) (w 0x218c4cd8991202e 0x218445e410b9fbe 0x395c3a78e0910ce 0x1d445228a971022)) (q (w 0x4ee7ef88631fa6 0x352416a8f8f1bc1 0xec47c781ac834f 0x69c6bf8a210b1a) (w 0x35241fe82d50546 0x42c09d8ff70766 0x49408386fd00b2 0x21400e810783b2)))) (q (q (q (w 0x49611881928217 0x4ee1628f450325 0x2d143ae874911c5 0x13cc29f818d10fa) (w 0x151c59a83f708c6 0x23547418a0b17fa 0x204454b803703b2 0x7c46b88d1148a)) (q (w 0x26400780c2834f 0x1ac5438ff1007a 0x2a1a01ec9fd0082 0x163415c8a891906) (w 0x69c01e8e570c2e 0x3fc41ce90d2807b 0x2302020c9fd00d6 0x218c2ca882110c2))) (q (q (w 0x3f7c30b88110ea2 0x395c1088a451fa6 0xf602c803d0082 0x1066d988691171) (w 0x64c1188ac30126 0x2a5c762875110c6 0x5b47e98fdf1022 0xf425d8117148a)) (q (w 0x16408581a703b2 0x1ae00e82c5010a 0x3822049cbfd02b9 0x7644a185cf0bde) (w 0xb1449f894d1d76 0x42a4624409980b2 0x5e444286e103c2 0x21845fb84f31152))))) (q (q (q (q (w 0x250c2418bfd1416 0x20443a8886303b2 0x24fc5228fd31fbe 0x26402c801f1192) (w 0xb14035801d010a 0xf6410f8342803b 0x24b424084fb1b9a 0x7644b98a0b0b9e)) (q (w 0x20b45be86970d0e 0x2a5c3cd884310c6 0x3f4c7ef88731816 0x25dc478840f148a) (w 0x26146ef8ec504f2 0x233c0428059020e 0x25f2035c01d003e 0x16413c85532086))) (q (q (w 0x139c762807f010a 0x103c20682c51bbe 0x26600e801f119e 0x22b44fe8ff7044d) (w 0x25cc01e88610976 0x20443a8886303b2 0x1645228fd31fbe 0x740358099010a)) (q (w 0x1ae34b8ac4807b 0x176c1ea8d3b1819 0x395a04ccfdf10c6 0x291454b86070e46) (w 0x42e4308c7e820f 0x57643d88611121 0x22f20d3c3051d89 0x26e44128861051e)))) (q (q (q (w 0x8344bd41ad88f2 0x7361208ec4837b 0x3b120e8c2451d89 0xac406140b7816e) (w 0x7561218ec48187 0x3b120f0c2ff1d89 0x2ac76240b18162 0x2d605a8ec48157)) (q (w 0x3b1205ec0bd1d89 0xc0476240a18142 0x7f613f8ec483d7 0x3b1210dc2b11731) (w 0x370c76242279bba 0x90615882488477 0x3b12121cddf1d89 0x39b476242459c3a))) (q (q (w 0x9466a18ec48493 0x3b1212ece2d1d89 0x3694762425f9d36 0x9d65798ec484df) (w 0x3b1213fcef91d89 0x32847624285960e 0xa4e79d8ec48523 0x3b12151d0011d89)) (q (w 0xac445342b395a2 0xb2e6108ec4856f 0x3b12167cf111d89 0xac449942d1956e) (w 0xbce7be8ec485bf 0x3b1217bce851d89 0x155c76242ff97ae 0xc163ed8ec48603)))))) (q (q (q (q (q (w 0x3b12183c5391d89 0x35f4762431195aa 0xc664878ec4862b 0x3b1211cc2391d89) (w 0x3cbc762431b9092 0xc966c78ec4863b 0x3b12195cefb1d89 0x39a4762432f958e)) (q (w 0xa0e1418ec48663 0x3b12199cba51d89 0x39fc76243359596 0xd0e2a58ec4867b) (w 0x3b1209ec13d1d89 0xa3c76243459c5e 0x5ce0b98ec4851f 0x3b12010c0211d89))) (q (q (w 0x374762422d845a 0xd2e2ea8ec481bb 0x3b121a7c5bd1d89 0xabc762406180c2) (w 0x6760ce8ec4855f 0x3b121a8c8c71d89 0x311476243538a62 0xd5e2f18ec486ab)) (q (w 0x3b121adcdd11d89 0x16b47624367900e 0xdb63368ec486d7 0x3b121bac7f91d89) (w 0xac41cb4385901e 0xe7631f8ec4872f 0x3b121d0c9e71d89 0x5a476241c18382)))) (q (q (q (w 0xe8e5158ec482d3 0x3b12080c1011d89 0xbec76243a98952 0x29e0538ec485f7) (w 0x3b12144c2891d89 0x70c762414d829a 0x65e0cb8ec48387 0x992038c0711d89)) (q (w 0xac482142658562 0x48e15881228757 0x3b12013c0271d89 0x6cc76240bb8176) (w 0x4260848ec48367 0x3b120a5c14b1d89 0x4ac762415982b2 0x1960328ec48257))) (q (q (w 0x3b12139c2731d89 0x12c76242b18592 0x58e0b18ec48097 0x3b120b6c16d1d89) (w 0x1b4762426d84da 0x5560aa8ec480db 0x3b1201fc03f1d89 0x4410441ad835a)) (q (w 0x3444742098016 0x235c461809c8593 0x34406682be875f 0xed633781b48763) (w 0xf446d83af11bd 0x2fa1d7c01f11c6 0xaac11d409b8136 0x37d205fc1970752))))) (q (q (q (q (w 0x20d4015c0e90056 0x32c43e850b010e 0x41c45aa82d500fe 0x236c006809b0462) (w 0x2147e9879b11ba 0x7641d7803d003e 0x13b40488f32810f 0x2294130843b017e)) (q (w 0x23447498483072a 0xebc0ec88d5010e 0x235c46188e30b2a 0x3f7c40b88dd11b6) (w 0x29143f688730ffe 0x7c042803d0592 0x2fe1d982b0810f 0xf1c028808f0611))) (q (q (w 0x3a0c34b8b910d0e 0x2d547b982e703b2 0x2fc118827920e2 0x237446d88c30992) (w 0x1ebc3cd8fdf10c6 0x2146058b7d1fa6 0x237c043803d0592 0xf1c2b140bf803e)) (q (w 0xb5416d82e107f2 0xac413c9071012e 0x2d944f680510766 0x235c46f80bf11a2) (w 0x1d443cd88dd11b6 0xb2452287ed1fa6 0x21c00f8085007a 0x2ea46e784e2817f)))) (q (q (q (w 0x141c2858edb03b2 0xb54065807f10fa 0x26c118907116aa 0x1e6c46e88db001a) (w 0xf400f80851fa6 0x41dc1fc409b817e 0x41c476782d50c9a 0x26c46883b30562)) (q (w 0x1e6c4168087017e 0x21446e8fd310e6 0xf4164801f11b6 0x26e2788f46810f) (w 0x395c7d38f471201 0x7d446040bf9cee 0x1960ec806481d3 0xaae0d380ab1a71))) (q (q (w 0x143c0b683571065 0x94429782aa82db 0x2ac17985b31776 0x2744dc4251834e) (w 0x35fc7a388ff136a 0x6fc2ca821904a2 0x1940ec8fdf10ae 0x2140b682c9058a)) (q (w 0x6b20dfc03d010e 0x91416a8251972e 0xac66bf82ab9a92 0x1640b681bf01ae) (w 0x1d447ef88631086 0x7646058afb1fa6 0x214162808700ca 0x35c092808681af))))))) (q (q (q (q (q (q (w 0x40fa0b6c08500b2 0x275448489d9043e 0x3f7c431884302da 0x16406b8c0b16fa) (w 0x92c6fa41bf810a 0x6fc28588351666 0x346648b8502f2 0x7640428087007a)) (q (w 0x276404d89b4837f 0xf4164816d13aa 0x1a7c6f7409b83b2 0x30f42f4822b1e2a) (w 0x27644da819304f2 0x26c67183c7024a 0x2df404381bf0276 0x16406b81d91816))) (q (q (w 0x3347bb409b810a 0x26d444b8f4701a2 0x1e6c04d812513b2 0xb2416281d91fa6) (w 0x16406b8087007a 0x1044da409b810a 0x3f4c3a881d9024a 0x21402c80d70136)) (q (w 0x3546a44041810e 0x2052066c2c504f2 0x24dc45c8fa712ea 0x64c0928b7503ea) (w 0xb1404d8041019a 0x16406b8087007a 0xc6c2be4041810a 0x69c055814b1776)))) (q (q (q (w 0xdac45040878696 0x218c0ec88d510c2 0x2bec7e987511fbe 0x21402c801f1816) (w 0x395c2748a9c8137 0x144ba8b9f035a 0x218c63e815900e2 0x2bec7e987511fbe)) (q (w 0x16404d81d91816 0x4a038c041010a 0x7841a881bd00fa 0x21c159836d050e) (w 0x2fc074407d8332 0x35fc03e815d027a 0x3f4c3a88fdf10c6 0x7641648c0b15f6))) (q (q (w 0x21402c809b010e 0x1f60388041007a 0x1fc27980bf0bf5 0x58c18d806302ba) (w 0x1f40cb850f06ae 0x3f4c3a88fdf10c6 0x7641648c0b15f6 0x21402c809b010e)) (q (w 0x1f6038803d0082 0xb5428784f304a1 0x3904182806302ba 0x1c403e8005051e) (w 0x3f7c431884300b2 0x302c57d8fd30ea2 0x21404d808703b2 0x13a415540718082))))) (q (q (q (q (w 0xac463e8159173e 0x2bec0ec8071022e 0x302c42188630ea2 0x26c0438fdf1fa6) (w 0x1c6020808500b2 0x1f654281ab0789 0x1cb424584f31ced 0x183c740868900a6)) (q (w 0x1d043bc87ab03f6 0x2a141e28ad30efe 0x37cc6058b7d0f5e 0x9e41648fd30ea2) (w 0x15d42748880810f 0x2bc23e8e770a8e 0x3c0c2e8807d078e 0x16413c88a11fde))) (q (q (w 0x21cc3ff8fd30f36 0xb242ca8c0b15f6 0xf4c5c8407d91aa 0x8bc1d8409b9c96) (w 0x84c3bc874303f6 0x63c0c683d30efe 0x1e6c54283c515a6 0x3f4c3a88df30f5e)) (q (w 0xe045a140af84f2 0xc5c67983f90c9a 0x346068863c819b 0x438475180cd10fa) (w 0x3d1c274809b11be 0x76446a807d1d06 0x10431688e30b2a 0x218c42180591186)))) (q (q (q (w 0x2df47e9879b1fbe 0x7c07980711816 0x99a03ec03d0592 0x183445082df0eba) (w 0xb140918e81158a 0x3f7c431884300b2 0x3cc0388c0b16fa 0x10403e803d003e)) (q (w 0x41407581bc80fb 0x33245c280ad0756 0x24dc0de40cd858a 0xb141d589751f4e) (w 0x356038804100fa 0x51478a8713010d 0x3a045e984870c42 0x3f4c3a8879b042e))) (q (q (w 0x21e13c8c0b16fa 0x344432282691b41 0xf9406a80870c1a 0x8a4020862d003e) (w 0x64c115822f03fe 0xf403e808500b2 0x15d2043c1a900e2 0x904057843106c6)) (q (w 0x3c2c0be8f1b017e 0xb141f28ff1126e 0x64c0ff88730ffe 0x215c10c89750352) (w 0x7c0bd82c91fbe 0x1647e98751001a 0x10487081d900e2 0x1f404389fd010a)))))) (q (q (q (q (q (w 0x3c6c004401f807a 0x27f400f8ff10013 0x104006808721c2 0x21402c81930452) (w 0x7e01e807100fa 0x21e6648b9f0199 0x2be0ae81f511f5 0x33342f981811179)) (q (w 0x2bc043806310ce 0x1f42ca8e7709d2 0x2bec7ef88630082 0x3f4c3a8908f1816) (w 0xf4164808500b2 0x76400f8e5700e2 0x338c18b868e8083 0x39dc27480d102ba))) (q (q (w 0x7c8478e570082 0x1e6c3a88afb03b2 0x3f7c7e98c0b10c6 0x1c404280590592) (w 0x2f5481f401f807a 0xff416a83c714b2 0x3f4c3cd83b31a92 0x1f40428059003e)) (q (w 0x4a4109401f80e2 0x20a479b869714de 0x196432d88631312 0x1cdc06d8fdf1072) (w 0x230c31688d1199a 0x238c2ca88df11ae 0x9400e403d8592 0x76162801f127a)))) (q (q (q (w 0x25ca00fc79918fd 0xd54113404183b2 0x9148288fa700b3 0xc644ac40638686) (w 0x153c7228595110e 0x2592038cb9312b6 0x23b44ae8961013a 0x7642a7407d803a)) (q (w 0x77c03f8552810f 0x7ea04ec179077a 0x1df465a877709f2 0xf54394872b1216) (w 0x4bc04e83c107a6 0x195c37486eb0242 0x2d0c50d836906ca 0x218c40b82310b2a))) (q (q (w 0xb247e987af1fbe 0x1cac4858706815f 0xec473b8d450bb2 0xf543be877703f6) (w 0x205c164859507a6 0x3f4c3cd8fdf10ae 0x824062881e817f 0x2741e0406380c6)) (q (w 0xda4090812f013b 0x3f4c3d7823114c6 0x3161c483ef05ba 0x11943f08f4718cd) (w 0x242432e8cdd08c2 0x1ba437582d7018a 0x286c1f788010c3e 0xe242ca8a451686))))) (q (q (q (q (w 0x3e9c1bd40c5879e 0xba427e81b8819b 0x3566468a210c2e 0x26f444f80ab1801) (w 0x30345fe80d51182 0x27206ac9cf1232 0xd94090812f05ba 0x3f4c3d7836907de)) (q (w 0xe8c09b88ee813b 0x91441240d7848a 0x3a60bc895e81b7 0x3ae65982b51371) (w 0x3ce8138a0b12b5 0x1444d680190e75 0x314423f851f08fa 0x173c096841d16c2))) (q (q (w 0xb2400688ed1196 0x2b3c2648a451022 0x7470181510192 0x256c20e80e2822f) (w 0x26604c819081c7 0x1f0c2e7840917f9 0x1bba091cfdf10c6 0x1edc54b87c310c6)) (q (w 0xed438d41258f7a 0x9a09bc30d053e 0x3fc465402782c2 0x87207fc8ed12ae) (w 0x232c4ad841d0b9e 0x67c443413b803a 0x4f66f28dc1122e 0x5161228fa71029)))) (q (q (q (w 0x4bc0c880030ec5 0x1f3462c83bf024e 0x35a093cfd30ea2 0x52e45580d7851e) (w 0x26720aec34306f5 0x3f8c43185930b1e 0x3f7c5fe8a0b191a 0xb9435e4163879e)) (q (w 0x5ee00e887882db 0x168a0bec5cf1909 0xc3481088e5075a 0x117c247418d9b3e) (w 0x7b20c7c7e30fae 0x1fb47e98a3d008a 0x5444434045948a 0x256c07782fd09fe))) (q (q (w 0xb6470440ef92ca 0x232c4b18697008a 0x23b44b0896512ae 0x64e7ef8843102e) (w 0x33605580cd06a9 0x17d20cbc20103ad 0x6664b2888709fe 0x1bb20d3c77b03f5)) (q (w 0x149430b81a98a92 0x4845c7835a8357 0x6e60908074835b 0x33403281e512ae) (w 0xd744b089691196 0xb2400e8001010a 0x3f9c42385ae837b 0x36a0dfc2c911b6)))))))) (q (q (q (q (q (q (q (w 0x6fc46f40db851e 0x24140ec8bfa837f 0x11e406d41d780fe 0x78600e805c81b7) (w 0x1c64b480711195 0x3f7c3e1829d1a99 0x7b600e808506ba 0x1f0c40b889500e2)) (q (w 0x74000835d1fbe 0x2e4c153854e80e3 0x1a1c23e8dcc83eb 0x193c34b8c9b02be) (w 0x210c0f6896112d2 0x21cc4168fd30f36 0x9e444a8c0b16fa 0x747ef87c313a2))) (q (q (w 0x57e038835d010a 0x26e4b487cf0135 0x18b404d829d0df1 0x22544e8811902be) (w 0x1f0c421886316fa 0xd740388fdf1816 0x78a038c01d010a 0x57e06681e5035a)) (q (w 0xd740de81bf053a 0x29144008fd30f5e 0x21400e800100e2 0x232c035814a835b) (w 0x218c016800112ca 0x6da0a5c01d1fbe 0x395c2f641ed83b2 0x19640f6814d03b2)))) (q (q (q (w 0xb242ca90570432 0x4647ef8857005a 0x4038814b0396 0x234a0e5c085003a) (w 0x7dc0e588bd029a 0x21400e80710296 0x21400e815e8397 0xa740e5803d02bf)) (q (w 0x3f4c3d781ad0296 0x74000808506ba 0x1f44b4403d80e2 0x41b203ec071003a) (w 0x3144f1414b85ca 0xd740df807d0296 0xf4038802d0592 0x1f600e8001010a))) (q (q (w 0x26e476809b12c9 0x2df403e862d0296 0x3f7c42188631816 0x74042802d007a) (w 0x118431440c580e2 0x37bc32e80530e86 0xb7481f8cdd0646 0x324482b870b05ae)) (q (w 0x1dbc83683cf1be6 0x3406289c713c6 0x291440082790592 0xd7414e875110ae) (w 0x1f4316809b032e 0x210c4318c0b16fa 0x1e6c038802d1fbe 0xf400e80851fa6))))) (q (q (q (q (w 0x740ec80e2807b 0x4b40ec80ee80e3 0x7240c980710266 0x74042895d06ba) (w 0x26e1ae806480fb 0x31600e88cb010a 0x1f406281d901e5 0x94c077407d803a)) (q (w 0x76403e803d003a 0x175c23387d680fb 0x382465b8037008a 0x23b403e89571a3a) (w 0x205c4b1896512ba 0x740428fdf1086 0x1f606b88ca808b 0x218c03588ab008a))) (q (q (w 0x2144b189651fbe 0xf4c3cf4045803a 0x246c1ec865307a2 0x31630185ff1936) (w 0x21dc48981d9022d 0x23b40e481ef018a 0xb244b1896512ba 0x25840428045001a)) (q (w 0x1ac455807d003a 0x2144b18fdf10c6 0x159203ec01d12ca 0x16742ee85a90a56) (w 0x164c43f40c584da 0x12041e884e712e2 0xf64292851d08fa 0x10742e78b6117ee)))) (q (q (q (w 0x1bf40a880c5159e 0x20441648955007a 0x218c03588ab148a 0x2144b1835d1fbe) (w 0x724701807d12ca 0x197a071c045003a 0x164c1ec83d107a6 0x10ca077c2c90bfe)) (q (w 0x3bc43b86050bb2 0x3e3c65b8d4504b2 0x1bf40718957204e 0x258c4b288ed007a) (w 0x3f7c42188170592 0x18b400e8085008a 0x74410340e380fa 0x78c0f289e5020a))) (q (q (w 0x38c46580cd051e 0x218c03588ab00fa 0x25944aa80451fbe 0x11600e808512c6) (w 0x1e044c4884f0355 0x37cc17082db0426 0x210c3a8862f1096 0x25847ef8fd31952)) (q (w 0x2574476803d0dfa 0x11413c89650d2e 0x1f600e808512c6 0x1f4c42787cf0355) (w 0x32a43a8860f1be6 0x1f431682791fa6 0x258c4b2803d0dfa 0x1f6022801d010a)))))) (q (q (q (q (q (w 0xb8416d81a70425 0x69c41440e38c5e 0x37cc06480e30c1e 0x218c3a8819900d6) (w 0x3f4c20b8ca91086 0x11413c807d1fbe 0x25744b289630d2e 0x116042801d11da)) (q (w 0x274c11a84370c6d 0x9f42b188d90d6a 0xbac42981a50bae 0x3f4c3a881190da6) (w 0x60c6468873105a 0xe1c1c18863079e 0x1f67ef87c31a9a 0x1f4071c1d91eb5))) (q (q (w 0xf3c6a68865030e 0x1f0c022803d0dfa 0x3e52077c0851fbe 0x1ad441589d306be) (w 0x214c6c381a5077e 0x3f4c3a8811900fa 0x60c6468873105a 0x35341c18863079e)) (q (w 0x237a03ecfdf0f86 0x1bf4022807d0136 0x26e0778085007a 0xc644dc8d7f1415) (w 0x163c0ad410583b2 0x24c08bc9ab0b26 0xdc08281330872 0x276c46f809b1336)))) (q (q (q (w 0xe1c03e891113aa 0xf3c6a681830706 0x1f0c40b886301de 0x1bf4042835d1fbe) (w 0x417a03ec045007a 0x226451080c5031e 0x1adc4c090791176 0x176c2eb85cf0bb2)) (q (w 0x40344298d87034a 0x323437e81190da6 0x218c0c18a450fda 0x219204dc3cf1fbe) (w 0x1141e78fe301c6 0x7644308902818b 0x237c0a688bd214a 0x1d447ef8863018a))) (q (q (w 0x276c52288111fa6 0xf3c7f183830136 0x214022803d00fa 0x28840cd8204818b) (w 0x11e40828133022e 0x266c0f0803711be 0x26c48889db018a 0x218c1c183870306)) (q (w 0xd747ef8fe3102e 0x1f401e86fd010a 0x3b8203ec045079e 0x78c46f409b89aa) (w 0x1f46598044818b 0x251c03f80c481c7 0xc8c1af81790582 0x40fc7f1879b0642))))) (q (q (q (q (w 0x271c4888fd31922 0x38c4ed9097079e 0x1f6042807d008a 0xfb44298321024d) (w 0xf6430085cf1236 0x7dc0f881190d2e 0x3f7c43183cf0306 0x36c46940c58592)) (q (w 0x38e01680c51566 0x484077c22f06d1 0x20940248c030ac6 0x234c0bc847920ba) (w 0x2e3416b82dd1566 0x31481f818307da 0xb413c83cf20da 0x1d443d78fdf10c6))) (q (q (w 0x1bf402280e31fa6 0x1f4042801d007a 0x11606b81e6807b 0x7ca03ec8cb12c6) (w 0x3ba062c89b01b6 0xd6c13a40db825e 0xac5ff40e3817a 0x6d2015cf630a16)) (q (w 0x2b401540ef888a 0x2d52082c0470057 0x7644de4117916e 0xc8c1af81168233) (w 0x1e6c58583c519ae 0x51208bc3831fa6 0x44c5504127851e 0x59c11e8314828b)))) (q (q (q (w 0x10c46a9863a8297 0x53624d829709c6 0x1c40998fc51729 0x1c61ae801d1196) (w 0xd7400e800115d1 0x1cc4086845882b7 0x140c36786950972 0x218c086c1370846)) (q (w 0x7402e83811fbe 0xf3c64682d5007a 0x1047ef87c31a9a 0xf3c6a688650316) (w 0x1c40ad8fdf0f86 0x61e0918c7e8083 0x106038815b0082 0x1d447ef88630089))) (q (q (w 0x10452288111fa6 0x11600e808512c6 0x213c0d485e90231 0x35444f82e90f02) (w 0x24641c183870686 0x3fd46468d4d131a 0x1f0c01e83cf0306 0x104038cfdf10c6)) (q (w 0x405c03940d5808a 0x1fc0bb85f100e7 0x9341b38d5104ba 0x29143f6810d064a) (w 0x35341c0886303b2 0x52c2748fdf0f86 0x9c455581790412 0xf406a8eb1062a))))))) (q (q (q (q (q (q (w 0xd7464682d50082 0x11602283cf010a 0x255c4558105110d 0x282c1818db3019e) (w 0x1d4401e81d912b6 0x258483882d50082 0x1e6c022801d12c6 0x4ca067c0851fa6)) (q (w 0x33444de804702c6 0x3fd48038919211e 0xd740ec83cf0306 0x1d447ef88630f86) (w 0x11406ac0851fa6 0x432082c0cf0082 0x48c04c410d9302 0x335c5aa8761009a))) (q (q (w 0xf14101832306be 0x3f4c3cd810d207e 0xb5443183cf0306 0x35341c18381191a) (w 0x26da04ccfdf0f86 0x45c039410d8246 0x26408683c50406 0xf3c0c18d4d03b2)) (q (w 0x218c3e1803d020a 0x72402280851fbe 0x232020c0cf0082 0xd8403a8575087a) (w 0x32c81f83c5009a 0x154c7b9838b017e 0x8c405785951be6 0x25a4465827920e2)))) (q (q (q (w 0x1ebc3cd8001037a 0x29144008fd30ea2 0x104042802d0592 0x744b0895d11da) (w 0x1ce0ec8ace808b 0x3c9c2ff86030dae 0x9c0968fb71226 0x341ae8e031196)) (q (w 0x1d64b0802d0592 0x256c0bc85f312ad 0x7640f180650f9e 0x20441ae8075019a) (w 0x104042802d148a 0xa7a032c03d003a 0x2ecc7b4814d0702 0x3f4c3d7835d1196))) (q (q (w 0x25541648873105a 0x25842a9807f0462 0x255c1818b9480eb 0x32c44380750056) (w 0x9e4838855305aa 0x744b0804500ca 0x347e9879b007a 0x1160208085005a)) (q (w 0xe24519834300ad 0x8c404e406582be 0x1e45a540758592 0x1b3c03f8f8901ce) (w 0x229424184e904c2 0x5847db81d9159e 0x3e447018fc30096 0xe7a025c02d0592))))) (q (q (q (q (w 0xd6c01983c304e2 0x78c0f283e902f2 0x7402580cd02be 0x1d443d7803d06ba) (w 0x11402080851fa6 0xda445b808e8067 0xc8c66b8083009a 0x154c81f83ed0406)) (q (w 0x41b46488df30462 0x3f0c06483cf0306 0x1ebc7ef88631c06 0x12e13c8fd30ea2) (w 0x14c77b811d0321 0x225c30781f70056 0x335c03a87ab0ec2 0xfb417182030646))) (q (q (w 0x32446f9903f05aa 0x7241e7818320da 0x11401982790096 0x218c01e801d005a) (w 0x2147e987511fbe 0x1f2019c041001a 0x3f4c3a888630002 0x747ef8a451022)) (q (w 0x1c40ad4041810a 0x740fa40458082 0x3ec2f9404b8066 0x16642ca8bdb168a) (w 0x7644ad854f0b9e 0x12c4ab8037180e 0x29144088fdf102e 0x27444b4801d12ba)))) (q (q (q (w 0x21400e8fdf0f86 0x354022404b86ba 0x38aa022c04b02b6 0x1c2c3758d6f0516) (w 0x415c2ca864d04b2 0x3f7c42b86b303f2 0x235c33382d50592 0xd7442388e31186)) (q (w 0x3f7c3e1801d0002 0x1040228085007a 0xf400e80648097 0x3f4c3d780410096) (w 0x1a845a14041808a 0x1dfa025c38b0456 0x1dd43bc87ab0252 0x4bc22e8574809b))) (q (q (w 0x158c37482130faa 0x39dc399869f0d3a 0x176c5988ac502fe 0x20047ef886307aa) (w 0x3f4c3a88df3148a 0x19613c85950096 0x7ec06887cf1ced 0x1654025804d00ca)) (q (w 0x2df43cd80330c5a 0x23b402282c91816 0x37cc4b4800112ba 0x1d44020896304f2) (w 0x12e00e80851fa6 0x183c02980db0ac5 0x80c3a3882b009b 0xb5c16e903f0306)))))) (q (q (q (q (q (w 0x41b41e78c911be6 0xcc316838904f2 0x1d443d78fdf10c6 0x12c02082c91fa6) (w 0x14e0228085005a 0xb7481f87ab0099 0x37cc66b83ed05ae 0x2464845906d079e)) (q (w 0x18b40168053139e 0x3f4c3a887af0066 0x10402282c9010a 0x3fec39840418096) (w 0x29f427486951442 0x1167ef886317ce 0x11406e858d010d 0x7640b09004808b))) (q (q (w 0x1040ed8469033a 0x12e00e803d0066 0x55c1c0858d2041 0x232c07f812d0312) (w 0x2474025813301ae 0xcc020835d008a 0x3f4c3d78a3d12ba 0x4aa022c01d007a)) (q (w 0x35c701404b82d2 0x114006804b06f6 0x104019803d003a 0x18144d582c8808b) (w 0x1d1c2b1872d0e9e 0xaec028822b045e 0x29f427482d514b2 0x3bdc34a869d18c6)))) (q (q (q (w 0x18346f982cd1d02 0x2df402282df04f2 0x302c40b879b0ea2 0x25744b18fdf1fa6) (w 0xf41ae801d11da 0x1160208033010a 0x1367ef87c31a9a 0x6d483282d51919)) (q (w 0x40847e48d610b3a 0x3f64042804d0702 0xcc01e86b30082 0xa3c031404d808a) (w 0x34025837b1c06 0xf4019801d009a 0x41b2025c0450082 0x3a0434a8a7d05aa))) (q (q (w 0x1340168c0b16fa 0xd7402582df0c1a 0x1040198085007a 0x16a43724033808a) (w 0xf63598fd90936 0x10610682071be1 0x7446f81bb1195 0x250c2e786d2808b)) (q (w 0xcc00e8939129a 0x232416988e28097 0x13600e80010066 0x392025c1d90095) (w 0x12e042804b026a 0xaa451383810041 0x764139821120de 0x232446f88e31196))))) (q (q (q (q (w 0x74000804b010a 0x2ff44a140218066 0x1464a882a703b2 0x682029c0330096) (w 0x8405e8053027e 0x107417c40218096 0x26e2025c01d12b6 0x1fc0a88fbd02e2)) (q (w 0x276c83c86d280a7 0x1ae407e8b6080cb 0x6c3a88aa7135a 0x294c435886304f6) (w 0xbb41858b910f7e 0x250c82382fd0b9e 0x2144a581d90d2e 0x25344a288e90992))) (q (q (w 0x7449c83cf1192 0x2a6c6af401b8066 0x54444282f109fe 0x7449c894d0036) (w 0x18411c401b8066 0x313436d871880e3 0x51c2d3837d0b0a 0x256a03ac813074e)) (q (w 0x1a64b1888700d2 0x1f64db80f11121 0x2e4425584631989 0x2b9c54d8aa3183a) (w 0x1f42e7818b0046 0x1f1c5538ad91656 0x353c1e787c30f8a 0x124264801d00d2)))) (q (q (q (w 0x1a0460e404982f6 0x3d6c2e7802314f6 0x1244b289db1372 0xb541a7817b003a) (w 0xd242e3822700e2 0x217c01481d90f0e 0x8e00d8021010a 0x218c0d283cf0305)) (q (w 0x302c5be8ebf1fbe 0x1247e289b88093 0x114025821100ca 0x764011873b08fa) (w 0x6c01486fd010a 0x285400b401b8042 0x54403f80bb1202 0x14c0254017816a))) (q (q (w 0x6c0a881d902f6 0xbac1f9886a8037 0x1a5c2e78c1d0e6a 0xcf46768271079e) (w 0x25340ec80851286 0xcc00e8939128a 0x2a2c03a40238036 0x11604281d902a6)) (q (w 0xa441a6813f04e9 0xa40ec8085008a 0x6e010801b0046 0x7444284ff0e99) (w 0x74a011c033129a 0x84042801d0dfa 0x1b7c17b40458066 0xe9c18e8329018e))))))))) (q (q (q (q (q (q (q (q (w 0x21414289e503fa 0x8400d804503aa 0x4841ba8fd28093 0xcb418e83110702) (w 0x1240a8817b002e 0x7540ec80c10052 0x70400d80450042 0x5e010801b008a)) (q (w 0xcc012839101c9 0xc9c0d9401b802e 0xe447018fc702a2 0x11619581e48043) (w 0xb3c0108049819a 0x5c012800d003a 0xd3472040218066 0x2e6a029c00d02b2))) (q (q (w 0xbec0308d390ae2 0xa8c0ec87870602 0x14c42f8e0302a2 0x3400e80210036) (w 0xcc00b80250722 0x6cc1cc832e8037 0x2c341c88e0302a2 0x3e42010c04903aa)) (q (w 0x940108e0300da 0x31f2024c01d0066 0x124066806186b6 0x9400d81d50042) (w 0x5e019801d002e 0x2e6a00dc0bd0089 0x1b7c18e40219dd6 0x18605e8060808b)))) (q (q (q (w 0x9c442828105d9 0x252c00e8939002e 0xe72013c0850066 0x8ec646828705aa) (w 0x196019801d1272 0x7449c81231285 0x2f428082a100ca 0x9c46481d9067a)) (q (w 0x9e00b80850066 0x2ff2032c17d1abd 0x5f40198951054e 0x24e401381d91286) (w 0x9e00b8033003a 0x1c2034c0850099 0x5c168800f0226 0x842e38226801f))) (q (q (w 0x32ac3fd40218692 0x62c2e78afb15b2 0x24043b6830b079e 0x9bc15787c111de) (w 0x1b6019801d10aa 0x4a038c52d02d5 0x1c424d814502ce 0x76414c8015065a)) (q (w 0x840368071810a 0x2140ec8299001e 0x9c00b80690052 0xd429a81b480d3) (w 0x1cec13a84950e02 0x840078705069a 0x21409a885f03b2 0x1a412180bd002e))))) (q (q (q (q (w 0x27c41884021804e 0x3a01ac7f7065a 0x4d40b980350732 0x5c00e8001010a) (w 0x38a01ac021004e 0x7540428035027e 0x343201ac0270042 0x3cf420c810109b6)) (q (w 0xd433183a11be2 0x9c01081d502e6 0xe440814021802e 0x6e00d802791c6) (w 0x9400d80530099 0x7400080330042 0x18401080490037 0x9400d808503aa))) (q (q (w 0x3f1a00dc0330042 0x3c0ac804900e2 0xa404281d90532 0x5c01080250036) (w 0x221a007c033003a 0x25a459680e517e6 0x5e00e896512c2 0x6e0a4832d0435)) (q (w 0x94010ccb31299 0x3c00e80331272 0x5d429e8446806b 0x50c59d87d70072) (w 0x394513804f0076 0x8a452c869900fe 0x210c3cd816d0e8e 0xf2c1c0838f173a)))) (q (q (q (w 0x3f4c3278aa50792 0x33ac37c82791fbe 0x237446588db05ca 0x237c47188c311ae) (w 0x214007801d0002 0x32cc4ed4039806a 0x1be40888f5e8093 0x3f7c4218016809b)) (q (w 0x5e01a8039001e 0x96a027c0e50069 0x9e4542831f009a 0x1240198fd30f36) (w 0x53c53b8179029e 0x3c01c8017009e 0x13a00bc035010a 0xd400b802714a2))) (q (q (w 0x3a0a00bc01d0002 0xb1c10887490e46 0x23245228a9711c6 0xd600e80010066) (w 0xd40548de910f9 0x40c7ef87c31196 0xcc46488e3001e 0x1a1a01ac01d0002)) (q (w 0xe6615847d04d6 0x2e04108906f09d2 0x40c6058b7d058e 0xcc46488e3002e) (w 0x3c01a88dd04f2 0xe5a024c01d0002 0xd4024807f0152 0x238c7e9879b0206)))))) (q (q (q (q (q (w 0x400780331192 0xcfc0ef4035803a 0xa5430340498066 0xf6c2e8818109ba) (w 0x2a5c3b483cd19be 0x1367ef87c3148a 0x22a40248c4917f9 0x23a400e8939009a)) (q (w 0xd43918943128a 0x3a4803404f8066 0x12445483cd207e 0x1f0c019801d1272) (w 0x4ca024c00f1fbe 0x139421885750282 0x20046248a2109d2 0x124029c121148a))) (q (q (w 0xcc01a804f1296 0xafc13b89868093 0xf241e580ed057a 0x221480388eb05c6) (w 0x12403f80ad0166 0x3f7c7e987c30f36 0x251400e8939006a 0x12600780331292)) (q (w 0x11c64682d50055 0x1866f48884809f 0x36fc0278ad7020d 0x3f7c3e180610a16) (w 0x161c03384e6809f 0x4cc2c68a79089e 0x2544029906f1442 0xe427485030172)))) (q (q (q (w 0x3bd40278f571296 0x24e4605804916fa 0x5c0078033003a 0x7460d4017806a) (w 0x1344604039802e 0x273c48c89bd066e 0x764024c103021e 0x227c17182bc809b)) (q (w 0x13401a404fa116 0x5a01cc039002e 0x5e01a803914a2 0x9400e8001004d) (w 0x2302013c033002e 0x40c0fb88411dca 0xd340f140359836 0x9c52880350166))) (q (q (w 0x7400b800d004a 0x474f40178066 0x11f45584027803a 0x9e42268ab90536) (w 0xe3c16e8666806b 0x1ed419d869f0f4a 0x76446a8e830bd2 0xf3c648903f01f2)) (q (w 0x9e446588d711c6 0x9c46e8fdf0f86 0x740008033001e 0x13640882328073) (w 0x14600b803300a1 0x1bda029d07901a5 0x2cc69984e50242 0x18477286cc80c3))))) (q (q (q (q (w 0x195455d80350422 0x1e6c5be8e5709d2 0x302c0698a211002 0xa9c0298a451fa6) (w 0x14400b8085001e 0x3f4a01ac1d90072 0x25a484580518446 0xcc00e8035139e)) (q (w 0xdea01ac085001e 0x142c7e040539e42 0x25d442681a30d9a 0x294426480531dca) (w 0x5c01c8035004a 0xf0a00bc033003a 0x250c82385cf024a 0x7449c81d9079e))) (q (q (w 0x3c7ab8017004a 0xcc4648033010a 0x15dc6b481b4806b 0x45483380430a76) (w 0x3a3c7e381391e62 0x1ff47c8800d0052 0x3d201cc3a71c06 0x744768963083a)) (q (w 0x3ac021c00f0066 0x84a030c00f03b2 0x2d5415d894105c2 0x2140304067930e) (w 0x232c65988de80c3 0x186007801d00c2 0x15dc272806f01dd 0x147c03340698022)))) (q (q (q (w 0x2fdc2e7848917b2 0xf3c1e9895d12ca 0x312c81f82030672 0x1e6c0ec8acf0316) (w 0x302c7e98aad15f6 0x2bfc13c82c91f86 0x1844448fc680cf 0x7401a80170052)) (q (w 0x28c14f806880db 0x1841d38e0300da 0x19c00e8035002e 0x184042800f003a) (w 0x23740db88de80c3 0x184042801d03b2 0xbd41b7858480c3 0x93c2ce871702de))) (q (q (w 0x60c10a4067844a 0x2b6413c83cf191a 0x1a66058fd3021a 0x2140ec80330086) (w 0x138a021c017001e 0x61c00b406d8c76 0x10e021801d1196 0x1bc5df80131f8d)) (q (w 0x76409b829f0532 0xe9c13280290072 0x4e7018feb0a16 0xd6403c8b67038d) (w 0x3f242c1818d0b46 0x198c68685ab2042 0xe9c2858feb0026 0xd400e8f911c06))))))) (q (q (q (q (q (q (w 0x5c030800f04ca 0x10ac45540138086 0x740108938806b 0x662010c00f0066) (w 0x25944b1806b006a 0xd6009800f003a 0x340a01cc9e91de5 0xe46754043803a)) (q (w 0xd401480430026 0x5c7ef884310c6 0x214010801d001e 0x22f45e28b8c8073) (w 0x26e484b9061191a 0x210c43180350072 0x10c0ec80131fbe 0x21400b80210052))) (q (q (w 0xe9c7774035801e 0x5c0098021006a 0xb8c01588848043 0x32b2015cc8d05aa) (w 0xc7c0b782250936 0x250c2e7812513ea 0x252c49e80b303b2 0xdca01ac1db079e)) (q (w 0x173c12b82d7024a 0x16344a1811f15ce 0xd447582b903b2 0xd61e7894503ba) (w 0x3d5c01a80650055 0xcc00e8939010a 0x5c0108013001e 0x19c2818d328057)))) (q (q (q (w 0x54c37a861510a2 0x2ea201ac0290ace 0x1a44ad88ef1d2a 0x2140078033006a) (w 0xa400981d90e02 0x7401080170056 0xa4009800f0036 0x1b2007c0170056)) (q (w 0x367c020401b807a 0xd4059801a806b 0xac00980850052 0x5c010800f0cc6) (w 0x15f401e8d0c8037 0x6c7778e33074a 0x840ec8299001e 0x21400b802b0026))) (q (q (w 0x25d4790884c801f 0x9452880531dca 0xcc00e8013001e 0x1740ec804a801f) (w 0x26a009c01d001e 0x234446f88dd079e 0x21400e80131196 0x11c0e24013801e)) (q (w 0x4c00780330046 0x405c36e8cbc802f 0x29409388b88037 0x1d3c00d8a0b1e4a) (w 0x3f7c42188171442 0x32f200dca450fda 0x1b4c05590171802 0x4c00784f11afe))))) (q (q (q (q (w 0x8e09f8dc08043 0x3ca014ce25087d 0x7449c813f027a 0xae009800f0066) (w 0x55200bc085002d 0xe60728035816e 0x6845ac80b10689 0x2140ea83850526)) (q (w 0x288201cc1530072 0xac3f780210b1a 0xf6009801702a6 0x395c1a980351ca1) (w 0xac01e80210e9e 0x4c00b89f902a6 0x146c2db82ca806b 0x54c2b38dd51d2e))) (q (q (w 0x2dc0588e96807b 0x54c01a83850342 0x5e0098567002e 0x41bc4a288e90349) (w 0xcc75d80851296 0x5c108802b001e 0xdfc1948100806b 0x7340a780b704fe)) (q (w 0x10600280070016 0x10e01a801301ca 0x68418886df1f75 0x3c021813f03aa) (w 0x10e01a80170026 0x288400d858d0309 0xac7ef80210f86 0xd4021800f0422)))) (q (q (q (w 0x82a00dc013002e 0x68418880b70162 0x7f479e80448043 0x38c41a280b1050a) (w 0x2c340428021029e 0x10c00d81d5070a 0x4c0078017006a 0x1bc43c782b6802f)) (q (w 0x402c3cc401b8b1a 0x255c1c9842b1bb2 0xcc00e8939001e 0x3c8138017161e) (w 0x745ca8013003a 0x35fa00bc0171966 0xe4108906f0046 0x5c4a6800f13c6))) (q (q (w 0xf2015c0130066 0x205c13f8aa7000a 0x173c0d886090702 0x5e40268f02806b) (w 0x2ac33d8a61117a 0x120c1e780351afe 0x26140a981d91372 0x299201ac99b08f2)) (q (w 0x353401b83a70102 0x20bc3e588170b1e 0x1cdc7e98fdf0126 0xd410881e9027e) (w 0x744b289c713aa 0xcc4a680131336 0x2144ed800f0056 0x3b6418e4035802e)))))) (q (q (q (q (q (w 0x2c414281fd0736 0x53c0a988251c62 0x21401a81d50042 0x11e44c2800f0056) (w 0xcc00b894d0026 0x1afc7128fd28057 0x253400e89651bb2 0x5c015800f0066)) (q (w 0x22f45f98a72806b 0x276c84b8483054a 0xd40ec89b9010a 0x266c23c801d12ca) (w 0xcc00b894d001e 0x253409f802b0026 0x4e0098033002e 0xf340c086c307b5))) (q (q (w 0x59200bc89110f6 0x8b419981b3050e 0x1c0028331066a 0x940a1803b1252) (w 0x288c0728b170066 0xcc0128f911c06 0x238c00788cb0026 0xfa003c01d0002)) (q (w 0xcc01288d103ae 0x7400087370fd6 0xfba015c013001e 0x196c3c4838d0792) (w 0x30d413c87730d36 0x2cac560802b05ca 0x288c74f8aff0e6e 0x4c47180331f22)))) (q (q (q (w 0x234446588d71186 0x18b4007801d0002 0x329c46e4007800e 0x1c7fe887d004e) (w 0x74000800f11a2 0x9e5f980e4800f 0xcc0098025000e 0x33438687e48057)) (q (w 0x3bcc5bb819500fe 0x15c03d8d7f1dca 0x3c00e875306f6 0xcc00980250592) (w 0x1b32015c0070056 0x2d5201acee5178a 0x8a4042802d06e2 0x1fc02f86cd1c66))) (q (q (w 0x2fcc0118ef316ee 0xcc0098025000e 0xd045608236806f 0x91c0188dd90e6e) (w 0x2ddc426802100fe 0x3b947798195027e 0x4c012801d06f6 0xdc01580070066)) (q (w 0x401388de800f 0xcc0098025003a 0x9c0fc889a804f 0x9e009801d12ca) (w 0x2094015c09f16ed 0x249a01bc47917e6 0x209412380310682 0x37647798b7700be))))) (q (q (q (q (w 0x9c01b80c50d7e 0x1c4b288df08f2 0x94007801d0002 0x1ca003c0330026) (w 0x2d940e78095068e 0x10b43f5895d1196 0x3c7db8737105e 0x9e164801d1f86)) (q (w 0xc60a181cd06f9 0xca4648834f0585 0x11d40508377063e 0x3f1c1e78c170dce) (w 0x21457f83a70062 0x740098033004a 0x4e41968378806f 0x941d38027006e))) (q (q (w 0x9e00380330026 0x3edc4659027123d 0xde00e8013001e 0xc7c1e789f501c1) (w 0x302c55683a706ee 0x1a4c34a8c348073 0x9c413c860d15fe 0x3edc21c8c390c72)) (q (w 0xf6164801d001e 0x11f401e82290071 0x20bc013803713da 0x1cdc5958ac10fd6) (w 0x747db8fc30872 0xcc00980250592 0x380a013c00f000e 0xe60098037803a)))) (q (q (q (w 0x82c00482831e01 0x38c417d81eb0272 0x70c110831d0062 0x9c006800f03aa) (w 0x741d3803911a6 0x1c0198013004a 0xddc36f8e308013 0x3e7c1d3800f001a)) (q (w 0x9401c88d3004e 0x4c00e80070066 0x2df442e8072801b 0x341148c390f26) (w 0x3edc0428aff04f2 0x744698009001e 0x17c80440098026 0xe9c7798b771dde))) (q (q (w 0xe9c38f400d97e6 0x341bd8ef3032a 0x360198025003a 0x1e00980070012) (w 0x1c009801d0ff9 0x2c0d180e48013 0x1c00480150022 0x9e0098033004a)) (q (w 0x30c721811b12f9 0xb247308b7700fe 0x44206800b0826 0x2ab4355403992d6) (w 0x8a418f82bf0f26 0xdf41bc817900fe 0x8c7798b770e1a 0x5400883a7027e)))))))) (q (q (q (q (w 0x2401c802712aa 0xcc0128985001e 0x1e0038013003a 0x842004c22d014d) (w 0x13a429b906f0fe2 0x2fbc7104013800e 0x50c4948013061e 0x238c00381030076)) (q (w 0xcc00e80011192 0x235c01980508027 0x9e400e80011196 0x23240098f370112) (w 0x1c019801d0002 0x1c1457681008027 0x41bc2c682110062 0x232411681031442))) (q (q (w 0x7400088e30066 0x21f400788d109e6 0x8e00e80010026 0xf2c2cd859901bd) (w 0x2c2c510838d071e 0x230c47182ef0626 0x234427982e311ae 0x232c007887d1bf6)) (q (w 0x4c011801d0002 0x82c37182fe8047 0x9244f78e9f04be 0x51c14481a10622) (w 0x23240ea8007001e 0x238c27982ad0066 0x4c43e800f11a2 0x8e011801d0002)))) (q (q (q (w 0x2344279801f1e6d 0x8c171800f1bf6 0x4009887d1196 0x240814013803a) (w 0x21408588dc8013 0x302c5568afb15b2 0x1a00fc01d0002 0x7c45040238112)) (q (w 0x4e00e80010026 0x238c00380091c05 0xcc00e80011192 0x8c70140098026) (w 0x7400088c90012 0x2aaa004c0130066 0xaf413083eb00aa 0x1d7c00182770122))) (q (w 0x1e6c80d80f70262 0x29147e98f271002 0x165400c82c90066 0xcc46488e30206) (w 0x3c46888cb1186 0x236c00480130592 0x1c01d0002 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16644571167),(1,136354878472350),(3,240),(4,136352462258222),(6,136902218080289),(7,207),(9,136352462258208),(11,6490910870339775268602371857711120),(13,8523364136589682483247),(14,193),(16,69822624243691587196043310),(18,12214255649),(20,30409132963114783496673342188215861262),(21,100615985438859),(22,15704342561),(25,55),(26,7158160946752826515590),(27,10604380193),(32,100615985356846),(36,614087780763781119816852054048),(39,747790745762910603865374449678),(44,480378769548791265721774882849),(45,100953349583007976342020160),(46,927847080716927007),(49,72844864897653923660546081),(52,75264266329057618714550304),(57,105563720204321),(59,75264524642092372290936977),(66,235),(108,981890282352541723),(129,126456119214201),(132,5050916742488944647762671949717550),(141,1040455772025577518),(145,136895305097248),(155,1121528812058198200),(157,981897979068153888),(174,72844938833260557180977185),(176,132503030603822),(195,1121483172996186142),(207,7600923300078620508177),(215,208914994651196),(220,12618253056488432656463),(236,219),(240,113254059999263),(263,2170470387006001383196273712422946),(264,1753174),(269,8486326530504804843567),(284,8633900484195738026030),(287,1085494516071604369),(305,9187532517478629826741),(319,58639691477374792870477870),(326,8043708243432174190624),(327,87421711638574),(332,9187564044875044675765),(335,16711852216),(356,704545),(387,1085462628623540270),(450,1040432129908039726),(482,58827899027503),(533,824246153520488512),(679,981890277789138976),(721,9187564043223227007144),(745,481935193746874447),(757,106394622638975222121422880),(763,100949106358957323512569887),(779,6174736416),(870,7158160946752088260742),(911,7158165463546727735434),(923,424),(929,1823976541990764550),(941,1121528813870047413),(964,411078048925814595148352666896638757109794),(973,3547439),(978,30225137972940911122120722),(980,4427745545029807398930),(999,12885663808),(1013,3481935),(1022,107215269904417),(1024,3514711),(1030,747786511755557377502876131366),(1032,3514715),(1136,7084198292683890360352),(1162,35737282256913),(1163,105563586011200),(1166,12886179901),(1293,66528238829624),(1314,428),(1324,1360145914559586318),(1326,4464526447035571208224),(1346,58827227914266),(1383,981890282486972449),(1407,1053947876525031457),(1441,66527433523256),(1467,12282224782),(1486,26391433527334),(1509,69822624248208381566926986),(1529,100615985438855),(1531,190221619118106),(1606,4362469408),(1608,4362485802),(1656,118761685827767),(1671,9150512881256066572303),(1702,175926222979104),(1853,118209849516191),(1897,8523269561548874702986),(1906,100615985537171),(1911,101167351980179),(1913,12282224794),(1947,10604068894),(1992,105563720744993),(2002,747804643539490373091471999016),(2011,927847086958428193),(2017,1035933478015516705),(2025,432),(2031,413),(2033,35738154893344),(2034,4362534944),(2079,58827899002906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2400305 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3e416b82dd0f49 0xf1481f820f0676 0x1e2412a8b9c8033 0x641e583c907d6) (w 0x3f4c3cd8a1b1686 0x3e43a1401984f2 0x40fc04880970f1a 0xe3c52c8fa5078a)) (q (w 0x9e400c83ed07d2 0x238c01985951e6e 0xb2446588d71186 0x23447e9879b0c5a) (w 0x4c007801d0002 0x4ea000c0030012 0x782001c00f03b2 0x232a001c003001e))) (q (q (w 0xc000801d030e 0x76413181088007 0x1ca004c161010a 0x17dc0428aff0906) (w 0x3f0c39b87eb0012 0xa7c0078fb70592 0x741d381370a1a 0xdc0038033004a)) (q (w 0x168a009c0010006 0x663ad8077047e 0x2b3c0d785d30f51 0x40fc1e280f903b2) (w 0xf3c431808515fe 0x2400988cb1fbe 0x4dc14f850d0032 0xdc7c88fb7074e)))) (q (q (q (w 0x1bf400182c9004a 0x3c019801d0002 0x24544574001800e 0x343c0274003911a) (w 0x26007801d12d2 0x22c17184f30051 0x4fc67880170862 0x3f7c3e185950422)) (q (w 0x3c14680030b1a 0x3b9414780588007 0xcc0128041003a 0x740ae40138002) (w 0x4e0098001000e 0x250c2e783cf14b9 0xcc00e893903b2 0x79200bc03312a2))) (q (q (w 0x25a40818bf300b6 0x1fac0ec801d12ae 0x3c00080170e6e 0x7e1c08fe48033) (w 0x40a980191cf6 0xc0044023802e 0x122001cfd30f36 0x6e400c400997e6)) (q (w 0x744ab896912c2 0x8440078a451002 0xe0438f40198046 0x76402480051fca) (w 0x1600c8001002e 0x76400280090bd5 0x400b8fdf102e 0x640118211001e))))) (q (q (q (q (w 0x45f98034800b 0x245c2ca86168013 0x8200cc01d12d2 0x140008385027e) (w 0x23844ad4021802e 0x8e007801d12ae 0x3bcc0ca801f1da5 0x40ec80090046)) (q (w 0x842004c017000a 0x742a780190036 0x7640008017000a 0xa00cc0210012) (w 0x3bbc5e580850056 0x7448e8fe30702 0x400b80050012 0xe00c802103b2))) (q (q (w 0xc7c0428a850059 0x654366802f06fe 0x4fc7798b7702f2 0xcc01280011dca) (w 0xb2002c0030026 0x5e4042891d207e 0x7400980051de6 0xcc00180250002)) (q (w 0x7449c81230007 0xcc0ec8943004a 0x2fdc21580d8800b 0x29140cf8811110e) (w 0x7644ad84830f9e 0x14000808512c6 0x3400e800f12ae 0x9fa004c0030002)))) (q (q (q (w 0xe0411c8eef060e 0x346468d4d05aa 0x2140ec82990012 0x1f0c00380050002) (w 0x1a2002c0031fbe 0x2400680850066 0x4002800303b2 0x1ff402e88ce8003)) (q (w 0x400e8955001e 0xcc09f893c8007 0x18c09140058002 0x7644b9801d12aa) (w 0x263400380110006 0x449e800b0206 0x9e464840078066 0x86c042831f1302))) (q (q (w 0x744aa8005000e 0x449e800b0006 0x21440640058066 0x8a47e9879b027e) (w 0xc002811b0c96 0x54206800b0826 0x8033127a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h29 h31 h48 h55 h57 h59 h62 h76 h80 h112 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400305 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z836 1) 18),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u48 Z2450 48)⟩,⟨⟨Z303,Z3899,Z303,Z303⟩,Z1053,Z1860,Z2710⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2034,Z3086⟩,⟨⟨(R u29 Z628 29),Z4094,(R u29 Z628 29),(R u29 Z628 29)⟩,Z1394,(R (R Z2217 u111 111) u123 123),Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z910 82),(R u98 Z1732 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z329,Z3940,Z329,Z329⟩,(R u82 Z1109 82),Z1903,(R u62 Z2767 62)⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,(R u29 Z1236 29),(R Z2088 u57 57),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z667 u93 93),Z4114,(R Z667 u93 93),(R Z667 u93 93)⟩,Z1427,(R u76 Z2253 76),Z3547⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3823,(R u76 Z184 76),(R u76 Z184 76)⟩,Z960,Z1769,Z2636⟩,⟨⟨Z348,Z3959,Z348,Z348⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1944 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u76 Z545 76),Z4039,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u18 Z1303 18),(R u34 Z2122 34),Z3323⟩,⟨⟨(R Z720 u80 80),Z4142,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u125 Z2319 125),Z3613⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),(R u34 Z1802 34),Z2673⟩,⟨⟨(R Z400 u80 80),(R Z3978 u57 57),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1189,(R Z2006 u111 111),(R u125 Z2957 125)⟩,⟨⟨(R u76 Z600 76),Z4073,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1344,(R u98 Z2161 98),Z3441⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z4162 u57 57),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R (R Z1548 u93 93) u126 126),(R (R Z2376 u112 112) u126 126),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z309,Z3904,Z309,Z309⟩,(R Z1075 u93 93),Z1872,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4005,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,Z2044,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z633,(R Z4098 u57 57),Z633,Z633⟩,Z1401,(R (R Z2221 u111 111) u123 123),Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z333,Z3944,Z333,Z333⟩,(R u82 Z1119 82),(R u34 Z1910 34),Z2783⟩,⟨⟨Z529,Z4024,Z529,Z529⟩,Z1265,Z2094,(R u62 Z3195 62)⟩,⟨⟨Z671,Z4119,Z671,Z671⟩,(R u76 Z1432 76),(R u76 Z2265 76),Z3561⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,Z964,Z1780,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,(R Z1176 u95 95),Z1958,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z550,Z4044,Z550,Z550⟩,(R u82 Z1319 82),(R u34 Z2131 34),Z3331⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,(R u29 Z1501 29),Z2329,Z3618⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R u98 Z1826 98),Z2681⟩,⟨⟨(R Z404 u80 80),Z3983,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1196,Z2011,(R u62 Z2977 62)⟩,⟨⟨(R u76 Z607 76),Z4077,(R u76 Z607 76),(R u76 Z607 76)⟩,(R (R Z1366 u31 31) u59 59),Z2172,Z3456⟩,⟨Z779,Z1618,(R u63 (R u48 Z2385 48) 63),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z894 18),(R u98 (R u65 Z1694 65) 98),(R Z2513 u57 57)⟩,⟨⟨Z316,Z3908,Z316,Z316⟩,(R u18 Z1083 18),Z1880,(R u125 Z2746 125)⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,Z1225,(R Z2058 u112 112),Z3117⟩,⟨⟨Z640,Z4104,Z640,Z640⟩,(R Z1415 u12 12),Z2226,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,Z935,Z1746,Z2610⟩,⟨⟨Z340,Z3950,Z340,Z340⟩,Z1129,(R u34 Z1918 34),(R Z2804 u126 126)⟩,⟨⟨(R Z533 u12 12),Z4029,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1286 u93 93),Z2103,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z702,Z4125,Z702,Z702⟩,Z1438,Z2285,Z3582⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3848,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z971 18),Z1791,Z2653⟩,⟨⟨Z373,Z3969,Z373,Z373⟩,(R (R Z1180 u95 95) u119 119),Z1971,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u82 Z1328 82),(R u98 Z2145 98),Z3339⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,(R u62 (R u29 Z1507 29) 62),(R u48 Z2333 48),Z3633⟩⟩,⟨⟨⟨Z281,Z3882,Z281,Z281⟩,Z1023,(R u98 Z1836 98),Z2691⟩,⟨⟨(R u1 Z414 1),Z3990,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,(R u48 Z2019 48),Z2995⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4083,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,Z1375,(R Z2191 u59 59),Z3465⟩,⟨(R u48 Z787 48),(R (R Z1629 u31 31) u64 64),(R u63 Z2394 63),Z3689⟩⟩⟩,⟨⟨⟨⟨Z88,Z3759,Z88,Z88⟩,(R u82 Z903 82),(R u34 Z1723 34),Z2539⟩,⟨⟨Z320,Z3913,Z320,Z320⟩,(R u18 Z1094 18),Z1888,Z2756⟩,⟨⟨(R u76 Z497 76),Z4013,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1229,(R Z2063 u112 112),(R Z3121 u123 123)⟩,⟨⟨Z651,Z4109,Z651,Z651⟩,(R u76 Z1423 76),(R u48 Z2235 48),Z3542⟩⟩,⟨⟨⟨Z139,Z3806,Z139,Z139⟩,Z948,Z1763,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z344,Z3955,Z344,Z344⟩,Z1141,(R u98 Z1937 98),Z2878⟩,⟨⟨(R u76 Z541 76),Z4035,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u18 Z1293 18),Z2114,Z3317⟩,⟨⟨Z714,Z4129,Z714,Z714⟩,(R u29 Z1453 29),(R Z2300 u61 61),Z3591⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z983 18),Z1796,Z2664⟩,⟨⟨Z389,Z3974,Z389,Z389⟩,Z1185,(R Z1984 u55 55),Z2946⟩,⟨⟨(R u76 Z593 76),Z4068,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u82 Z1334 82),(R u98 Z2154 98),Z3385⟩,⟨⟨(R Z750 u31 31),Z4156,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u62 Z1515 62),(R u62 (R u48 Z2343 48) 62),Z3642⟩⟩,⟨⟨⟨Z288,Z3886,Z288,Z288⟩,(R u29 Z1038 29),(R u98 Z1841 98),Z2699⟩,⟨⟨(R u1 Z423 1),Z3994,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R u48 Z2026 48),(R Z3016 u126 126)⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,(R (R Z1390 u95 95) u123 123),Z2198,Z3471⟩,⟨(R u48 Z797 48),(R (R Z1653 u80 80) u95 95),(R u63 Z2401 63),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3724,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),Z1659,(R u48 Z2453 48)⟩,⟨⟨Z305,Z3900,Z305,Z305⟩,Z1065,Z1866,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2040,Z3087⟩,⟨⟨(R u29 Z630 29),Z4095,(R u29 Z630 29),(R u29 Z630 29)⟩,Z1395,(R Z2218 u111 111),Z3493⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z912 82),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z330,Z3941,Z330,Z330⟩,(R u82 Z1113 82),Z1904,(R u62 Z2768 62)⟩,⟨⟨Z524,Z4021,Z524,Z524⟩,(R u29 Z1247 29),(R Z2089 u57 57),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z668 u93 93),Z4116,(R Z668 u93 93),(R Z668 u93 93)⟩,(R u76 Z1428 76),Z2257,Z3550⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3826,(R u76 Z185 76),(R u76 Z185 76)⟩,Z961,Z1777,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z349,Z3961,Z349,Z349⟩,Z1156,(R u98 Z1948 98),Z2898⟩,⟨⟨(R u76 Z546 76),Z4040,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u18 Z1306 18),(R u34 Z2125 34),Z3325⟩,⟨⟨(R Z721 u80 80),Z4143,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2320,Z3614⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),(R u34 Z1810 34),Z2678⟩,⟨⟨(R Z401 u80 80),Z3979,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1190,(R (R Z2008 u111 111) u119 119),Z2958⟩,⟨⟨(R u76 Z601 76),Z4074,(R u76 Z601 76),(R u76 Z601 76)⟩,Z1355,(R u98 Z2163 98),Z3446⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z4163,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,(R (R Z1551 u93 93) u126 126),(R Z2377 u112 112),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z310,Z3905,Z310,Z310⟩,Z1076,Z1874,(R u125 Z2735 125)⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,Z2047,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u29 Z634 29),Z4099,(R u29 Z634 29),(R u29 Z634 29)⟩,Z1403,(R (R Z2222 u111 111) u123 123),Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z334,Z3946,Z334,Z334⟩,(R u82 Z1120 82),(R u34 Z1911 34),Z2795⟩,⟨⟨Z530,Z4026,Z530,Z530⟩,Z1271,Z2096,(R u62 Z3196 62)⟩,⟨⟨Z674,Z4120,Z674,Z674⟩,Z1433,(R u76 Z2269 76),Z3566⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,Z966,Z1781,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z361,Z3966,Z361,Z361⟩,(R (R Z1177 u95 95) u119 119),Z1959,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z551,Z4045,Z551,Z551⟩,(R u82 Z1322 82),(R u34 Z2132 34),Z3333⟩,⟨⟨Z725,(R Z4147 u57 57),Z725,Z725⟩,(R u29 Z1502 29),(R u48 Z2330 48),Z3619⟩⟩,⟨⟨⟨Z244,Z3879,Z244,Z244⟩,(R u82 Z1011 82),(R u98 Z1827 98),Z2682⟩,⟨⟨(R Z405 u80 80),Z3984,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1197,(R u48 Z2013 48),(R u62 Z2978 62)⟩,⟨⟨(R u76 Z611 76),Z4080,(R u76 Z611 76),(R u76 Z611 76)⟩,(R (R Z1367 u31 31) u59 59),Z2174,Z3460⟩,⟨(R u48 Z781 48),Z1620,(R u63 (R u48 Z2388 48) 63),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1695 65) 98),Z2525⟩,⟨⟨Z317,Z3910,Z317,Z317⟩,(R u18 Z1087 18),Z1881,(R Z2749 u119 119)⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1226,(R Z2059 u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z645,Z4106,Z645,Z645⟩,(R Z1418 u12 12),(R u48 Z2228 48),Z3538⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1751,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z341,Z3951,Z341,Z341⟩,Z1130,(R u34 Z1922 34),Z2859⟩,⟨⟨(R Z534 u12 12),Z4030,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1287 u93 93),Z2106,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z703,Z4126,Z703,Z703⟩,(R u76 Z1439 76),Z2294,Z3585⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3849,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z972 18),Z1792,Z2654⟩,⟨⟨Z380,Z3970,Z380,Z380⟩,(R (R Z1181 u95 95) u119 119),(R Z1979 u55 55),(R Z2911 u128 128)⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,(R u82 Z1329 82),(R u98 Z2148 98),Z3341⟩,⟨⟨(R Z747 u31 31),Z4153,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u62 (R u29 Z1509 29) 62),(R u62 Z2335 62),Z3637⟩⟩,⟨⟨⟨Z282,Z3883,Z282,Z282⟩,(R u29 Z1025 29),(R u98 Z1837 98),Z2692⟩,⟨⟨(R u1 Z417 1),Z3991,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1203,(R u48 Z2020 48),Z3001⟩,⟨⟨(R u76 Z615 76),Z4084,(R u76 Z615 76),(R u76 Z615 76)⟩,Z1381,(R Z2193 u59 59),Z3467⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),(R u63 Z2396 63),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),Z2541⟩,⟨⟨Z322,Z3914,Z322,Z322⟩,(R u82 Z1103 82),Z1892,Z2757⟩,⟨⟨(R u76 Z498 76),Z4014,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1231,Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z653,Z4110,Z653,Z653⟩,Z1424,(R u48 Z2240 48),Z3543⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3808,(R u76 Z172 76),(R u76 Z172 76)⟩,Z950,Z1764,Z2623⟩,⟨⟨Z345,Z3956,Z345,Z345⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1938 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4036,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u18 Z1297 18),Z2115,Z3318⟩,⟨⟨Z716,(R Z4130 u57 57),Z716,Z716⟩,(R u29 Z1455 29),(R Z2302 u61 61),Z3594⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z985 18),Z1799,Z2665⟩,⟨⟨Z391,Z3975,Z391,Z391⟩,Z1186,Z1991,Z2948⟩,⟨⟨(R u76 Z594 76),Z4069,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1337,(R u98 Z2157 98),Z3422⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,(R u62 Z1516 62),(R u62 (R u48 Z2345 48) 62),Z3644⟩⟩,⟨⟨⟨Z293,Z3896,Z293,Z293⟩,(R u29 Z1043 29),Z1850,Z2700⟩,⟨⟨(R u1 Z424 1),Z3995,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R u48 Z2028 48),(R Z3017 u126 126)⟩,⟨⟨(R u29 Z621 29),Z4091,(R u29 Z621 29),(R u29 Z621 29)⟩,(R Z1391 u123 123),Z2200,Z3473⟩,⟨(R Z798 u12 12),(R (R Z1654 u95 95) u128 128),(R u63 Z2402 63),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z306,Z3901,Z306,Z306⟩,(R Z1071 u93 93),Z1867,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4003,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2041,Z3091⟩,⟨⟨Z631,Z4096,Z631,Z631⟩,Z1398,(R (R Z2219 u111 111) u123 123),Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z914 82),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z331,Z3942,Z331,Z331⟩,(R u82 Z1114 82),Z1905,Z2776⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,(R Z1259 u57 57),Z2091,(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨⟨(R Z669 u93 93),Z4117,(R Z669 u93 93),(R Z669 u93 93)⟩,Z1429,(R u76 Z2258 76),Z3553⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,Z962,Z1778,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z350,Z3962,Z350,Z350⟩,Z1161,(R u98 Z1949 98),Z2901⟩,⟨⟨(R u76 Z547 76),Z4042,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1311,(R u34 Z2126 34),Z3327⟩,⟨⟨Z722,Z4144,Z722,Z722⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u125 Z2321 125),Z3615⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R u34 Z1811 34),Z2679⟩,⟨⟨Z402,Z3981,Z402,Z402⟩,Z1191,(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨(R u76 Z605 76),Z4075,(R u76 Z605 76),(R u76 Z605 76)⟩,(R (R Z1363 u31 31) u59 59),Z2166,Z3451⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z4165 u57 57),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z1606,(R (R Z2378 u112 112) u126 126),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1689 65) 98),Z2488⟩,⟨⟨Z314,Z3906,Z314,Z314⟩,(R u18 Z1077 18),Z1875,Z2736⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2053,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u29 Z637 29),Z4100,(R u29 Z637 29),(R u29 Z637 29)⟩,Z1407,Z2223,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,(R u98 Z1742 98),Z2594⟩,⟨⟨Z335,Z3948,Z335,Z335⟩,(R u82 Z1121 82),(R u34 Z1916 34),(R Z2800 u126 126)⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,Z1277,Z2100,(R u62 Z3197 62)⟩,⟨⟨Z694,(R Z4121 u57 57),Z694,Z694⟩,(R u76 Z1436 76),(R Z2270 u112 112),Z3575⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3832,(R u1 Z205 1),(R u1 Z205 1)⟩,Z967,Z1789,Z2647⟩,⟨⟨Z362,Z3967,Z362,Z362⟩,(R Z1178 u119 119),Z1962,(R Z2908 u119 119)⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,(R u82 Z1323 82),(R u34 Z2134 34),Z3335⟩,⟨⟨Z726,(R Z4148 u57 57),Z726,Z726⟩,(R u29 Z1503 29),(R u48 Z2331 48),Z3620⟩⟩,⟨⟨⟨Z275,Z3880,Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1828 98),Z2683⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1199,(R u48 Z2016 48),(R Z2989 u57 57)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4081,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1369,Z2179,Z3462⟩,⟨Z785,Z1623,(R u63 (R u48 Z2390 48) 63),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z901 82),(R u34 Z1719 34),Z2537⟩,⟨⟨Z318,Z3911,Z318,Z318⟩,(R u18 Z1088 18),Z1882,Z2753⟩,⟨⟨(R u76 Z486 76),(R Z4011 u57 57),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1227,(R Z2061 u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z646,Z4107,Z646,Z646⟩,(R Z1420 u12 12),(R u48 Z2229 48),Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,Z937,Z1754,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z342,Z3953,Z342,Z342⟩,Z1132,(R u98 Z1932 98),Z2872⟩,⟨⟨(R Z536 u12 12),(R Z4031 u57 57),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1288,Z2109,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,(R u76 Z1440 76),(R Z2297 u61 61),Z3586⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z974 18),Z1794,Z2655⟩,⟨⟨Z382,Z3971,Z382,Z382⟩,Z1182,(R Z1982 u55 55),(R u125 Z2943 125)⟩,⟨⟨Z558,Z4066,Z558,Z558⟩,(R u82 Z1331 82),(R u98 Z2151 98),Z3382⟩,⟨⟨(R Z748 u31 31),Z4154,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u62 (R u29 Z1510 29) 62),(R u62 Z2339 62),Z3639⟩⟩,⟨⟨⟨Z283,Z3884,Z283,Z283⟩,(R u29 Z1032 29),(R u98 Z1839 98),Z2696⟩,⟨⟨(R u1 Z420 1),Z3992,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,Z2021,Z3007⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4088,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,(R Z1388 u95 95),(R Z2195 u59 59),Z3469⟩,⟨(R u48 Z792 48),(R (R Z1631 u31 31) u64 64),(R u63 Z2398 63),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z907 82),(R u98 Z1730 98),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z323,(R Z3915 u57 57),Z323,Z323⟩,(R u82 Z1107 82),Z1893,(R u62 Z2761 62)⟩,⟨⟨(R u76 Z501 76),Z4017,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1234,Z2065,(R Z3123 u128 128)⟩,⟨⟨Z657,(R Z4111 u57 57),Z657,Z657⟩,Z1425,(R Z2247 u12 12),Z3545⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3813,(R u76 Z175 76),(R u76 Z175 76)⟩,Z951,Z1766,Z2624⟩,⟨⟨Z346,Z3957,Z346,Z346⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1942 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u76 Z543 76),Z4037,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u18 Z1299 18),Z2117,Z3319⟩,⟨⟨(R Z718 u80 80),Z4131,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u29 Z1464 29),(R u125 Z2310 125),Z3595⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u34 Z1800 34),Z2670⟩,⟨⟨Z395,Z3976,Z395,Z395⟩,Z1187,Z1997,(R u125 Z2955 125)⟩,⟨⟨(R u76 Z595 76),Z4071,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1341,(R u98 Z2158 98),Z3424⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R Z4159 u57 57),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,Z1538,Z2362,Z3661⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3897,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1046,Z1852,Z2706⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,(R u48 Z2029 48),Z3071⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,(R (R Z1392 u95 95) u123 123),Z2205,Z3488⟩,⟨Z830,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u48 Z2446 48),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z308,Z3903,Z308,Z308⟩,(R Z1074 u93 93),Z1868,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4004,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2043,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u29 Z632 29),(R Z4097 u57 57),(R u29 Z632 29),(R u29 Z632 29)⟩,Z1399,(R Z2220 u123 123),Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z332,Z3943,Z332,Z332⟩,(R u82 Z1115 82),(R u34 Z1906 34),Z2782⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,Z1264,Z2093,(R u62 Z3194 62)⟩,⟨⟨(R Z670 u93 93),Z4118,(R Z670 u93 93),(R Z670 u93 93)⟩,(R u76 Z1430 76),(R u76 Z2259 76),Z3560⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3829,(R Z190 u66 66),(R Z190 u66 66)⟩,Z963,Z1779,(R Z2644 u123 123)⟩,⟨⟨Z351,Z3963,Z351,Z351⟩,Z1167,Z1955,Z2904⟩,⟨⟨(R u76 Z548 76),Z4043,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u82 Z1316 82),(R u34 Z2128 34),Z3328⟩,⟨⟨(R Z723 u80 80),Z4145,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1500,(R Z2324 u111 111),Z3617⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R u34 Z1813 34),Z2680⟩,⟨⟨(R Z403 u80 80),Z3982,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1192,(R (R Z2010 u111 111) u119 119),Z2965⟩,⟨⟨(R u76 Z606 76),(R Z4076 u57 57),(R u76 Z606 76),(R u76 Z606 76)⟩,(R (R Z1364 u31 31) u59 59),Z2170,Z3452⟩,⟨(R (R Z776 u95 95) u111 111),Z1617,(R (R Z2379 u112 112) u126 126),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z891 18),(R u98 (R u65 Z1692 65) 98),(R Z2512 u57 57)⟩,⟨⟨Z315,Z3907,Z315,Z315⟩,(R u18 Z1081 18),Z1877,(R u125 Z2744 125)⟩,⟨⟨(R u65 Z452 65),Z4008,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2056,Z3113⟩,⟨⟨(R u29 Z638 29),Z4103,(R u29 Z638 29),(R u29 Z638 29)⟩,Z1412,(R u48 Z2224 48),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,Z934,(R u98 (R Z1745 u66 66) 98),Z2598⟩,⟨⟨Z336,Z3949,Z336,Z336⟩,Z1126,(R u34 Z1917 34),(R Z2801 u126 126)⟩,⟨⟨Z532,Z4028,Z532,Z532⟩,(R Z1282 u93 93),Z2102,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z695,Z4122,Z695,Z695⟩,(R u76 Z1437 76),Z2281,Z3579⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,Z969,Z1790,Z2652⟩,⟨⟨Z363,Z3968,Z363,Z363⟩,(R (R Z1179 u95 95) u119 119),Z1965,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z555,(R Z4047 u57 57),Z555,Z555⟩,(R u82 Z1325 82),(R u34 Z2137 34),Z3337⟩,⟨⟨Z729,Z4149,Z729,Z729⟩,(R u62 (R u29 Z1504 29) 62),(R u62 (R u48 Z2332 48) 62),Z3632⟩⟩,⟨⟨⟨Z277,Z3881,Z277,Z277⟩,Z1021,(R u98 Z1829 98),Z2690⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,Z2017,Z2994⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4082,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1370,Z2185,Z3464⟩,⟨(R u48 Z786 48),(R (R Z1628 u31 31) u64 64),(R u63 (R u48 Z2392 48) 63),Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3758,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z902 82),(R u34 Z1720 34),Z2538⟩,⟨⟨Z319,Z3912,Z319,Z319⟩,(R u18 Z1089 18),Z1887,(R u62 Z2755 62)⟩,⟨⟨Z491,(R Z4012 u57 57),Z491,Z491⟩,Z1228,(R Z2062 u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z648,Z4108,Z648,Z648⟩,Z1421,Z2231,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,(R u65 Z130 65),(R u65 Z130 65)⟩,Z941,Z1756,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z343,Z3954,Z343,Z343⟩,Z1135,(R u98 Z1936 98),Z2875⟩,⟨⟨(R u76 Z539 76),Z4032,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u18 Z1290 18),Z2112,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z707,Z4128,Z707,Z707⟩,Z1442,(R Z2299 u61 61),Z3589⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z981 18),Z1795,Z2656⟩,⟨⟨Z385,Z3973,Z385,Z385⟩,Z1184,(R Z1983 u55 55),(R u125 Z2944 125)⟩,⟨⟨Z564,Z4067,Z564,Z564⟩,(R u82 Z1332 82),(R u98 Z2152 98),Z3384⟩,⟨⟨(R Z749 u31 31),(R Z4155 u57 57),(R Z749 u31 31),(R Z749 u31 31)⟩,(R u62 Z1513 62),(R u62 (R u48 Z2341 48) 62),Z3641⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,(R u29 Z1037 29),(R u98 Z1840 98),Z2697⟩,⟨⟨(R u1 Z421 1),Z3993,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1208,(R u48 Z2025 48),(R Z3012 u126 126)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4089,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,(R (R Z1389 u95 95) u123 123),(R Z2196 u59 59),Z3470⟩,⟨(R u48 Z793 48),Z1643,(R u63 Z2399 63),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z909 82),(R u98 Z1731 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z328,Z3916,Z328,Z328⟩,(R u82 Z1108 82),Z1894,(R u62 Z2762 62)⟩,⟨⟨(R Z510 u66 66),Z4019,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,Z2077,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z659,Z4112,Z659,Z659⟩,(R u76 Z1426 76),Z2252,Z3546⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3816,(R u76 Z176 76),(R u76 Z176 76)⟩,Z952,Z1768,Z2630⟩,⟨⟨Z347,(R Z3958 u57 57),Z347,Z347⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1943 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u76 Z544 76),Z4038,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u18 Z1302 18),(R u34 Z2119 34),Z3321⟩,⟨⟨(R Z719 u80 80),Z4141,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2311,Z3596⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),(R u34 Z1801 34),Z2671⟩,⟨⟨Z398,Z3977,Z398,Z398⟩,Z1188,(R (R Z2005 u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨(R u76 Z599 76),Z4072,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1343,(R u98 Z2160 98),Z3427⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4160,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1540,Z2364,Z3665⟩⟩,⟨⟨⟨Z300,Z3898,Z300,Z300⟩,Z1052,Z1854,Z2707⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u48 Z2031 48),Z3085⟩,⟨⟨(R u29 Z626 29),Z4093,(R u29 Z626 29),(R u29 Z626 29)⟩,(R (R Z1393 u95 95) u123 123),Z2211,Z3489⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u48 Z2448 48),Z3719⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
