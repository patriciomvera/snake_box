import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2360721 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622771) (lf 7583965233) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 1679561) (lf 3506497) (lf 7674638256168252850312)) (node (lf 87971601793166) (lf 132505178579089) (lf 136349911810076) (lf 87971601793166)) (node (lf 15637881001) (lf 123160135106764) (lf 15637881001) (lf 15637881001))) (node (node (lf 13356032135) (lf 101167352135846) (lf 136905641074869) (lf 13356032135)) (node (lf 1237015) (lf 14564270279) (lf 3490135) (lf 1237015)) (node (lf 35736342732817) (lf 14832836821) (lf 123157516910646) (lf 35736342732817)) (node (lf 15906250925) (lf 1884387) (lf 15906250925) (lf 15906250925))) (node (node (lf 13624500363) (lf 136902151184567) (lf 3350935) (lf 13624500363)) (node (lf 963870386419851410) (lf 14832738507) (lf 3359079) (lf 963870386419851410)) (node (lf 864779649745649808) (lf 118211594469526) (lf 131956428636256) (lf 864779649745649808)) (node (lf 96768768655502) (lf 66527500754985) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11745239183) (lf 103915929829532) (lf 3309863) (lf 11745239183)) (node (lf 1286173) (lf 13557612686) (lf 3416479) (lf 1286173)) (node (lf 100617059360903) (lf 1008925627905638600) (lf 100617059360903) (lf 100617059360903)) (node (lf 132504104607919) (lf 15906463915) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 9799024774) (lf 12685090997) (lf 132506990739632) (lf 9799024774)) (node (lf 10134659219) (lf 1630279) (lf 3195205) (lf 10134659219)) (node (lf 2214846493) (lf 8855446076609772716176) (lf 117658348077086) (lf 2214846493)) (node (lf 11745468587) (lf 1843297) (lf 11745468587) (lf 11745468587))) (node (node (lf 5033287691) (lf 1515577) (lf 66528305946681) (lf 5033287691)) (node (lf 30238650327059) (lf 15638077641) (lf 3440987) (lf 30238650327059)) (node (lf 6509830161) (lf 9003002018649834406036) (lf 1490998) (lf 6509830161)) (node (lf 8707709976289488486540) (lf 13208337187768711561254) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 918828891648401546) (lf 1116994424628740264) (lf 3211529) (lf 918828891648401546)) (node (lf 10330573028833030733832) (lf 15906513101) (lf 3424627) (lf 10330573028833030733832)) (node (lf 368681) (lf 66526963769431) (lf 136354877866086) (lf 368681)) (node (lf 35737416622121) (lf 136904835915977) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 96217938911367) (lf 1441187618644951072) (lf 3359031) (lf 96217938911367)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 95667175669776) (lf 8117288054694580748428)) (node (lf 819750800968704134) (lf 1117015867454554312) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106114751733905) (lf 1663147) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 1499191) (lf 7852417075) (lf 9597689991)) (node (lf 14161207443) (lf 13490512007) (lf 3342661) (lf 14161207443)) (node (lf 2214846481) (lf 14228807826) (lf 136350046027806) (lf 2214846481)) (node (lf 3288703019) (lf 1585320401054597152) (lf 3288703019) (lf 3288703019))) (node (node (lf 9597722763) (lf 8120639543) (lf 136905574121688) (lf 9597722763)) (node (lf 118208171532435) (lf 15638012041) (lf 3318163) (lf 118208171532435)) (node (lf 106113677910173) (lf 1540279456911376406) (lf 136352327729216) (lf 106113677910173)) (node (lf 3154468903) (lf 127008828350631) (lf 3154468903) (lf 3154468903))) (node (node (lf 25840603766799) (lf 172627352436762) (lf 3359007) (lf 25840603766799)) (node (lf 237595) (lf 15906480269) (lf 3252619) (lf 237595)) (node (lf 1482925) (lf 8120967257) (lf 2031736) (lf 1482925)) (node (lf 35737416605713) (lf 1117024664621465768) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 6420178585566483398790) (lf 106115288670369) (lf 3522871) (lf 6420178585566483398790)) (node (lf 8117414157133615890572) (lf 14027432081) (lf 126453501706256) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 190221015138330) (lf 11879653543) (lf 11879653543)) (node (lf 7084346957107568115856) (lf 132507057627309) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 11208351879) (lf 101717107957911) (lf 203416228479026) (lf 11208351879)) (node (lf 1220629) (lf 15503777927) (lf 3244369) (lf 1220629)) (node (lf 53330676293663) (lf 14564368595) (lf 131953073193006) (lf 53330676293663)) (node (lf 11611234445) (lf 123709823778976) (lf 11611234445) (lf 11611234445))) (node (node (lf 11476787339) (lf 8120705081) (lf 3162371) (lf 11476787339)) (node (lf 118209782210711) (lf 13758980235) (lf 3514795) (lf 118209782210711)) (node (lf 106113677893777) (lf 118211661586583) (lf 131955757547606) (lf 106113677893777)) (node (lf 97318524510351) (lf 127558852591782) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 87420906365063) (lf 4362575917) (lf 3522847) (lf 87420906365063)) (node (lf 86871888846994) (lf 13960298694) (lf 3506553) (lf 86871888846994)) (node (lf 100617059377319) (lf 136904298930391) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030849709) (lf 1941731) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 114910844690577) (lf 106115489988768) (lf 3522875) (lf 114910844690577)) (node (lf 1288047087694561294) (lf 15101206673) (lf 105563585773596) (lf 1288047087694561294)) (node (lf 12416589993) (lf 6510321693) (lf 12416589993) (lf 12416589993)) (node (lf 450611) (lf 843823) (lf 450611) (lf 450611))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 132507057660081) (lf 1138823)) (node (lf 7674638256168252833928) (lf 1745097) (lf 3522881) (lf 7674638256168252833928)) (node (lf 87971601760398) (lf 132506252353737) (lf 1277980) (lf 87971601760398)) (node (lf 15637749897) (lf 123160135106716) (lf 15637749897) (lf 15637749897))) (node (node (lf 7305658333200028598407) (lf 101167352135830) (lf 16645005492) (lf 7305658333200028598407)) (node (lf 3691241495) (lf 15638012103) (lf 3539287) (lf 3691241495)) (node (lf 53328528777233) (lf 16443449557) (lf 126456051843126) (lf 53328528777233)) (node (lf 12684992653) (lf 1892455) (lf 12684992653) (lf 12684992653))) (node (node (lf 95117487743115) (lf 136901614297257) (lf 3449251) (lf 95117487743115)) (node (lf 963870385950048390) (lf 15906480331) (lf 3285391) (lf 963870385950048390)) (node (lf 1008894837821505680) (lf 1777753) (lf 136354475212896) (lf 1008894837821505680)) (node (lf 96218677297294) (lf 136905372803303) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 96217938911371) (lf 1581121) (lf 3244331) (lf 96217938911371)) (node (lf 121506840682651) (lf 1712209) (lf 3383707) (lf 121506840682651)) (node (lf 127005875364007) (lf 1117015867454570708) (lf 127005875364007) (lf 127005875364007)) (node (lf 132503030849681) (lf 1859787) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 12416622741) (lf 132506990543024) (lf 1543626759)) (node (lf 10403094675) (lf 1468229558448218118) (lf 3227973) (lf 10403094675)) (node (lf 18144022470673) (lf 1728595) (lf 123155906297886) (lf 18144022470673)) (node (lf 11611234443) (lf 53332555800657) (lf 11611234443) (lf 11611234443))) (node (node (lf 2885902347) (lf 35737953558569) (lf 1693419988130267224) (lf 2885902347)) (node (lf 30238650327047) (lf 14027399305) (lf 3490139) (lf 30238650327047)) (node (lf 6510092321) (lf 1761367) (lf 123158187999296) (lf 6510092321)) (node (lf 1433647) (lf 128108608643271) (lf 1433647) (lf 1433647))) (node (node (lf 918828892453707914) (lf 1116998273120764072) (lf 3277077) (lf 918828892453707914)) (node (lf 1269787) (lf 14027432077) (lf 3506547) (lf 1269787)) (node (lf 160532187676712) (lf 6510288983) (lf 1884262) (lf 160532187676712)) (node (lf 35737416622097) (lf 136904835915945) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 10671480967) (lf 106115557171377) (lf 3408183) (lf 10671480967)) (node (lf 8117414157133615939732) (lf 12396716465226405969936) (lf 105562780467216) (lf 8117414157133615939732)) (node (lf 1035923583082487942) (lf 190221686292554) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132504104607913) (lf 129757540335786) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 1396146674501828646) (lf 6644457523) (lf 11208302727)) (node (lf 12013756563) (lf 127008023060679) (lf 3162439) (lf 12013756563)) (node (lf 4362346527) (lf 14363025554) (lf 1294366) (lf 4362346527)) (node (lf 4094009387) (lf 123709622460577) (lf 4094009387) (lf 4094009387))) (node (node (lf 10403029131) (lf 4362543157) (lf 136905574121656) (lf 10403029131)) (node (lf 118209782145171) (lf 1663051) (lf 3375457) (lf 118209782145171)) (node (lf 123705863954589) (lf 1540278906820018198) (lf 1572928) (lf 123705863954589)) (node (lf 3154468879) (lf 127558852821190) (lf 3154468879) (lf 3154468879))) (node (node (lf 87420906365067) (lf 172626681348122) (lf 3408159) (lf 87420906365067)) (node (lf 253979) (lf 8707854109071898132620) (lf 3375481) (lf 253979)) (node (lf 12081004712) (lf 123709622509781) (lf 12081004712) (lf 12081004712)) (node (lf 62126769446929) (lf 1080992019110232232) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 97317584773263) (lf 869298094524989600) (lf 3359035) (lf 97317584773263)) (node (lf 1302559) (lf 15101206729) (lf 131951059927056) (lf 1302559)) (node (lf 12416524455) (lf 1810525) (lf 12416524455) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 131957301805228) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 13355835527) (lf 101717107859607) (lf 8121131093) (lf 13355835527)) (node (lf 10182981059645553156114) (lf 1035945575462789254) (lf 3359063) (lf 10182981059645553156114)) (node (lf 2214830097) (lf 14832804051) (lf 1425454) (lf 2214830097)) (node (lf 15906218155) (lf 123709555343520) (lf 15906218155) (lf 15906218155))) (node (node (lf 13624270987) (lf 106115288719541) (lf 3187075) (lf 13624270987)) (node (lf 118209782145159) (lf 1663115) (lf 3539297) (lf 118209782145159)) (node (lf 123705863938193) (lf 118761685926086) (lf 136353804124246) (lf 123705863938193)) (node (lf 97318524477583) (lf 127008761233574) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 9731956871) (lf 4362575901) (lf 3178789) (lf 9731956871)) (node (lf 86871888846986) (lf 114362766901390) (lf 3539321) (lf 86871888846986)) (node (lf 127005338443943) (lf 136903762043081) (lf 127005338443943) (lf 127005338443943)) (node (lf 106114751783081) (lf 15906660555) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 6493974569610265067656) (lf 106115221553312) (lf 3350935) (lf 6493974569610265067656)) (node (lf 1288046537603203086) (lf 16174948497) (lf 123155772080156) (lf 1288046537603203086)) (node (lf 11879653513) (lf 12839366271999003951132) (lf 11879653513) (lf 11879653513)) (node (lf 100617462112403) (lf 1974385) (lf 100617462112403) (lf 100617462112403))))) (node (node (node (node (lf 1204359) (lf 12148170901) (lf 132506789224625) (lf 1204359)) (node (lf 1204243) (lf 1745101) (lf 3547567) (lf 1204243)) (node (lf 87421510402190) (lf 132505178546321) (lf 100066161770526) (lf 87421510402190)) (node (lf 1400875) (lf 123160135041180) (lf 1400875) (lf 1400875))) (node (node (lf 9740205152083120300038) (lf 101167352037526) (lf 16443408564) (lf 9740205152083120300038)) (node (lf 5838725143) (lf 13490512009) (lf 3359067) (lf 5838725143)) (node (lf 53330676293661) (lf 14564368533) (lf 131953610063926) (lf 53330676293661)) (node (lf 15906349229) (lf 7047274595) (lf 15906349229) (lf 15906349229))) (node (node (lf 112709673787531) (lf 136902151184565) (lf 3514795) (lf 112709673787531)) (node (lf 963870386419851398) (lf 13758980237) (lf 3359091) (lf 963870386419851398)) (node (lf 1008911880453079184) (lf 5973401685) (lf 1835104) (lf 1008911880453079184)) (node (lf 1450033) (lf 132506789404873) (lf 1450033) (lf 1450033))) (node (node (lf 10671480971) (lf 1441187618913452064) (lf 3309867) (lf 10671480971)) (node (lf 103914386186381) (lf 53331750395921) (lf 85771570872336) (lf 103914386186381)) (node (lf 127005338427527) (lf 1117012018962530504) (lf 127005338427527) (lf 127005338427527)) (node (lf 106114751766673) (lf 1859755) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 132506722107568) (lf 2617434119)) (node (lf 10403111059) (lf 14430052551) (lf 3260741) (lf 10403111059)) (node (lf 35736342749213) (lf 712787) (lf 126454441230366) (lf 35736342749213)) (node (lf 11745452171) (lf 1585320401323098144) (lf 11745452171) (lf 11745452171))) (node (node (lf 5033385995) (lf 4362543159) (lf 1693419988130136120) (lf 5033385995)) (node (lf 47832447049751) (lf 15638143177) (lf 3539291) (lf 47832447049751)) (node (lf 53330676293649) (lf 1540279456911474758) (lf 126456722931776) (lf 53330676293649)) (node (lf 26941189316623) (lf 128108608643239) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 1171471) (lf 172627352502314) (lf 3424537) (lf 1171471)) (node (lf 2080612379) (lf 15906611405) (lf 3539315) (lf 2080612379)) (node (lf 1417385) (lf 5973401673) (lf 136355548954736) (lf 1417385)) (node (lf 62126769446959) (lf 136905372803273) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11745222791) (lf 106115557171361) (lf 3424567) (lf 11745222791)) (node (lf 8117414157133615939724) (lf 15101206733) (lf 117657408552976) (lf 8117414157133615939724)) (node (lf 1035927981128999046) (lf 190221686292506) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132503030800529) (lf 16175177933) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 1396146674501828630) (lf 203417436569650) (lf 13355786375)) (node (lf 14161240211) (lf 15503909063) (lf 3342663) (lf 14161240211)) (node (lf 6509830175) (lf 7852433491) (lf 105564793733166) (lf 6509830175)) (node (lf 11879686315) (lf 123709823844560) (lf 11879686315) (lf 11879686315))) (node (node (lf 13624254603) (lf 4362543145) (lf 136905573990584) (lf 13624254603)) (node (lf 100615985488007) (lf 181424519471114) (lf 3440993) (lf 100615985488007)) (node (lf 106113677910161) (lf 119311441748119) (lf 123159664394326) (lf 106113677910161)) (node (lf 3154436111) (lf 127558852821158) (lf 3154436111) (lf 3154436111))) (node (node (lf 96216999387275) (lf 1548349) (lf 3440927) (lf 96216999387275)) (node (lf 87421711769747) (lf 14027415751) (lf 3424633) (lf 87421711769747)) (node (lf 1368103) (lf 136903762043093) (lf 1368103) (lf 1368103)) (node (lf 106114751783085) (lf 1117020816129196200) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 114910844559501) (lf 106115490054320) (lf 3391803) (lf 114910844559501)) (node (lf 1288047087694594070) (lf 16174948553) (lf 1179664) (lf 1288047087694594070)) (node (lf 11342766217) (lf 6510321749) (lf 11342766217) (lf 11342766217)) (node (lf 8855301943827363070096) (lf 925799) (lf 8855301943827363070096) (lf 8855301943827363070096)))) (node (node (node (lf 11208417415) (lf 100617327796375) (lf 8121131061) (lf 11208417415)) (node (lf 99516339626131) (lf 5973286983) (lf 3408215) (lf 99516339626131)) (node (lf 4362346525) (lf 16443416787) (lf 105565330604086) (lf 4362346525)) (node (lf 12685025453) (lf 1859683) (lf 12685025453) (lf 12685025453))) (node (node (lf 11476885643) (lf 136901614297269) (lf 3293443) (lf 11476885643)) (node (lf 819742003734659206) (lf 6241755211) (lf 3162467) (lf 819742003734659206)) (node (lf 123708011454621) (lf 118761685926038) (lf 1753174) (lf 123708011454621)) (node (lf 96768768688294) (lf 1908841) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 96217938927759) (lf 106115557138589) (lf 3227941) (lf 96217938927759)) (node (lf 85772310036618) (lf 13960298638) (lf 3187075) (lf 85772310036618)) (node (lf 100616656707719) (lf 136904298930389) (lf 100616656707719) (lf 100616656707719)) (node (lf 132503030849705) (lf 1941707) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 630857) (lf 3375425) (lf 7674566190327676371080)) (node (lf 88521357582479) (lf 132506252353741) (lf 126454307012636) (lf 88521357582479)) (node (lf 15637815465) (lf 123709890928797) (lf 15637815465) (lf 15637815465)) (node (lf 12081062034) (lf 7584161873) (lf 12081062034) (lf 12081062034))))) (node (node (node (node (lf 1204363) (lf 16443154611) (lf 132506990739664) (lf 1204363)) (node (lf 1812127763) (lf 14228750536) (lf 3178821) (lf 1812127763)) (node (lf 1318945) (lf 132506252353681) (lf 105563719991326) (lf 1318945)) (node (lf 1342097980676988938) (lf 121510263619740) (lf 1342097980676988938) (lf 1342097980676988938))) (node (node (lf 109962438189190) (lf 100617260679318) (lf 2039929) (lf 109962438189190)) (node (lf 5838921751) (lf 14564335817) (lf 3391835) (lf 5838921751)) (node (lf 4362346513) (lf 16443482325) (lf 136351656640566) (lf 4362346513)) (node (lf 15906218125) (lf 7047274535) (lf 15906218125) (lf 15906218125))) (node (node (lf 112711552966797) (lf 136902151184553) (lf 3547567) (lf 112711552966797)) (node (lf 10330573028833030750228) (lf 14832771277) (lf 3391859) (lf 10330573028833030750228)) (node (lf 1008911880453062800) (lf 53332287348809) (lf 131956831289446) (lf 1008911880453062800)) (node (lf 35737416622125) (lf 132506789404841) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 11745222795) (lf 1441187618913386528) (lf 3326251) (lf 11745222795)) (node (lf 6936696433977169445004) (lf 53331750363153) (lf 86871082516496) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 1117015867454570696) (lf 127005875298439) (lf 127005875298439)) (node (lf 132504104607917) (lf 15235375275) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 4764917767) (lf 16443220149) (lf 1085497268139327664) (lf 4764917767)) (node (lf 12013723795) (lf 15503794375) (lf 3293509) (lf 12013723795)) (node (lf 53328528793629) (lf 118211795902611) (lf 131951999451166) (lf 53328528793629)) (node (lf 95669055742090) (lf 1585320401323032608) (lf 95669055742090) (lf 95669055742090))) (node (node (lf 5033517067) (lf 66524816023607) (lf 1693419987324829752) (lf 5033517067)) (node (lf 100615985488019) (lf 14564270217) (lf 3244381) (lf 100615985488019)) (node (lf 88521357631633) (lf 1540279456911474710) (lf 131954281152576) (lf 88521357631633)) (node (lf 3288719399) (lf 128108608413863) (lf 3288719399) (lf 3288719399))) (node (node (lf 17043571204107) (lf 172627352502298) (lf 3522841) (lf 17043571204107)) (node (lf 2080612379) (lf 14832738445) (lf 3342709) (lf 2080612379)) (node (lf 1482921) (lf 8120901719) (lf 1966192) (lf 1482921)) (node (lf 62125695688721) (lf 136905372803241) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 11745353871) (lf 106115557105825) (lf 3506487) (lf 11745353871)) (node (lf 8117414155484147122316) (lf 16174948557) (lf 123154966773776) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 190221686226970) (lf 3825541159) (lf 3825541159)) (node (lf 132504104607889) (lf 16175177901) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 10134610055) (lf 1396146124410372118) (lf 203417436438578) (lf 10134610055)) (node (lf 14161436819) (lf 14430036103) (lf 3342667) (lf 14161436819)) (node (lf 35736342749201) (lf 6241853525) (lf 126455514972206) (lf 35736342749201)) (node (lf 12684992683) (lf 123709823844512) (lf 12684992683) (lf 12684992683))) (node (node (lf 10403045515) (lf 66524816023593) (lf 136904768684216) (lf 10403045515)) (node (lf 118208171532423) (lf 1679563) (lf 3490145) (lf 118208171532423)) (node (lf 123708011454623) (lf 119311441649815) (lf 126458199326806) (lf 123708011454623)) (node (lf 97318524510375) (lf 1044962122311188646) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 9731956875) (lf 4362575925) (lf 3490079) (lf 9731956875)) (node (lf 87421711769739) (lf 14027382927) (lf 3449251) (lf 87421711769739)) (node (lf 10847144907794660253702) (lf 123709622509769) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97318524526737) (lf 1117024664621220008) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 114910844559497) (lf 106115490054304) (lf 3506491) (lf 114910844559497)) (node (lf 1288047087694594062) (lf 16175079633) (lf 86871887822876) (lf 1288047087694594062)) (node (lf 15637749927) (lf 6510321741) (lf 15637749927) (lf 15637749927)) (node (lf 1466419) (lf 925743) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13355901063) (lf 828762948696850582) (lf 1675405039931916340) (lf 13355901063)) (node (lf 116560313360530) (lf 14027399367) (lf 3424599) (lf 116560313360530)) (node (lf 6509830173) (lf 14295916693) (lf 117659958689846) (lf 6509830173)) (node (lf 11879686285) (lf 23757373539) (lf 11879686285) (lf 11879686285))) (node (node (lf 13624369291) (lf 106115288719529) (lf 3326211) (lf 13624369291)) (node (lf 963857191810515078) (lf 14027432139) (lf 3309923) (lf 963857191810515078)) (node (lf 123708011454609) (lf 118761685827734) (lf 126458870415456) (lf 123708011454609)) (node (lf 96768768688270) (lf 66527500755017) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 10671497359) (lf 106115557073053) (lf 3326245) (lf 10671497359)) (node (lf 86871821664394) (lf 13960265870) (lf 3219847) (lf 86871821664394)) (node (lf 127005875314855) (lf 136904298930377) (lf 127005875314855) (lf 127005875314855)) (node (lf 106114751783057) (lf 1941675) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674638256168252850316) (lf 178126521466952) (lf 3440961) (lf 7674638256168252850316)) (node (lf 87971601793174) (lf 123709085556881) (lf 131951865233436) (lf 87971601793174)) (node (lf 12416524425) (lf 123709890863261) (lf 12416524425) (lf 12416524425)) (node (lf 4094107701) (lf 7584161841) (lf 4094107701) (lf 4094107701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x73e0e781d30a29 0x73c27481cd09d5 0x13a61538286839f 0x14562a383f70a2d) (w 0x14541fa83f90a31 0x130627184c08a2b 0x11f4228c4e308a1 0x154e06980f48a2f)) (q (w 0x184178c2f105b9 0x120e22384828aab 0x155e2a483510a7d 0x115c13484450901) (w 0x156e26b84d48ab3 0xa9c1b4455d88fe 0x135426b84b48abf 0x1586216839109ab))) (q (q (w 0x134a2b1c4510965 0x138c239456589c6 0x15962b2846888e7 0xb7a2b3c17707ad) (w 0xafc2744569802e 0x11622b6c2df0ad7 0x3540804459888e 0x15c606980f68adf)) (q (w 0x15b417041198232 0x13b414a84f08adb 0x15ce17c82de89db 0x84a2bac0b90209) (w 0xebc1ea4577845e 0xbbc14345798546 0x11cc23e457b853e 0x15fe09b81028afb)))) (q (q (q (w 0x122a2b5c3190ad5 0x160613f84af09a2 0x145e133851701f1 0x4022c1c2f70735) (w 0x12e425b458580de 0x9ea240c481096f 0xc0c1cd458783d6 0x110e221846c8b13)) (q (w 0x1292236c563071d 0x162e25984a589c6 0x114c23ac4e108e9 0x9fc22084908b1b) (w 0xa5416c458f88be 0x164e0b181bc8b23 0x3622cac48104cd 0xa1a06cc0db000e))) (q (q (w 0x138c23440db85da 0x165e222846e88d3 0x115424fc4d7093d 0x126e271849a8b33) (w 0x9e22cdc44308a9 0x58c113459d83aa 0x147c1a485268b3f 0x126c25945218a42)) (q (w 0x111622284568b43 0x54a22bc0650201 0x1bc0df45a383aa 0x169e0ed851a8b4b) (w 0x153a243c48704fd 0x110422f45a987ee 0x76c2d144418296 0x168e032800888bf))))) (q (q (q (q (w 0x9d22d5c06f0209 0x138425345ad83c2 0x153a2d8c49d0b5f 0x153a2d9c54b0786) (w 0xf1c1dc45b585ee 0xb041cc45b782b6 0x16e603782ed05ba 0x1c22ddc1e704f1)) (q (w 0x16f616f82d90076 0xe6416c82c1050d 0x170610182208b7f 0x117a2dfc2ed0b7d) (w 0x70a2e0c1630b82 0x96c28145c382c6 0x171e2ac80f88b8b 0xa1c2bd83f1080d))) (q (q (w 0x1726187833c8af7 0x102c20482a907a9 0x173610381fc8b97 0x173e15382ad0819) (w 0xb8415382bf0611 0xb241f945d185be 0xa0c14283088593 0x175614c82de8ba7)) (q (w 0x175e0a681510491 0x13222ecc1cb04d1 0x138c26244c989ae 0x131c270846a898b) (w 0x176e104826089c7 0x2dc2eec0b10011 0x116c26e84388bbf 0x10b22f0c14b0002)))) (q (q (q (w 0x138426345e386a2 0x10ec21c8000898f 0x10ee14f829a8873 0x10ba2f2c01f05bd) (w 0x10ec16e45658aca 0x98413a443b85c2 0x53c2f4c1eb0bcf 0xbd414345eb829a)) (q (w 0x111e22384788bdb 0x40a23cc2310bc5 0x8bc13445e380d6 0x135626a842e8bdf) (w 0x17c60aa81850385 0x4022f9c22f0a0d 0x6fa2fac03d0072 0x6fa2fbc197033a))) (q (q (w 0x7e412745f982e2 0x17f611f82748bf7 0xe522ffc3c5080d 0xef41db460185ee) (w 0x14640e584f28c07 0x88a28cc1ab039a 0x8c4298460583ee 0xa341a982868c0f)) (q (w 0xcfa304c341067a 0xcfa305c357051a 0xc6418d839505aa 0xb563058609050e) (w 0xd02304c29505c1 0xa1a306c01d0042 0x1bc16e460f8642 0x184e14682d88c23)))))) (q (q (q (q (q (w 0xcfa30ac15103e9 0x5f41ea456b8ad6 0xa1a30bc4070816 0xd0230cc35306ae) (w 0xd7c143461b852e 0x18760a6824a86bf 0x109230fc619067d 0x8362188437041a)) (q (w 0x10c421a818107a5 0x188e0c681c28c43 0xb8206dc2f301b5 0xbdc16c462580de) (w 0x88c0b9816a8c4f 0x82413c4629844e 0xc0c143462b84f6 0x18b602981008607))) (q (q (w 0x15fe080808d0afd 0xe5a2c7c58f0295 0x30a317c399054e 0x16541c646318122) (w 0xe0c14283848b2b 0xe1617483908707 0x3d2319c599065d 0xec41d04635814a)) (q (w 0x138627084528763 0x18de09f82ff0731 0xcf231cc58d04a1 0xcdc194463b86b2) (w 0x7ac20443298672 0x5415280268c7b 0xf0c206401582fe 0x129e27084a6854b)))) (q (q (q (w 0x10bc0e283bd0819 0xd7a270c23904d2 0xbf4181435f86ba 0xc0e2b1839085fb) (w 0x44013456381ee 0xd02008c08300fe 0x17e40e1463f852a 0xb7c00c85bc8bf3)) (q (w 0xfc01b82dc8c83 0xdb42c5838c8c87 0x10fc23d84968b17 0xb7a322c001056a) (w 0x165c250464780be 0x165e2cd82148943 0x166407c459b81ea 0xc0c07a4649865e))) (q (q (w 0x57c1e383b48c97 0x192e052864a8c9b 0x11c2248c49104fd 0xb8c16c4471890a) (w 0xb7400d82d88c9f 0x194e00f82e08ca3 0x194232ac18104f5 0x11c410b465785ee)) (q (w 0xb64328829a8cb3 0x8400f82248ca3 0x88c00e816a8cb7 0x2b407a465d8442) (w 0x19860bc82248cbf 0x88a331c49f065d 0x57c1da46658122 0x122e245827e8ccf))))) (q (q (q (q (w 0xeea334c2990775 0x10c22b3c3b30ace 0x6416f466b8786 0x194615b86508cdb) (w 0xcf2337c17707a5 0x123c13f467186d2 0x12ae25c84aa891f 0x9d225cc0ad0429)) (q (w 0xc841cd467384aa 0xb8c1c846758732 0x19e614a833a8cef 0x10d233dc3c3080d) (w 0x18c311467d8482 0x170613585c08cff 0x154a2dfc2810b7d 0x10f400046818222))) (q (q (w 0x621f8000887b 0x52a21fc45b0295 0x122413f414b88ba 0x9fe246827e88b7) (w 0x113a226c4d70899 0x137425e444f890a 0x121626e849288bb 0x52a22dc4df08b5)) (q (w 0x1344245414b89a2 0x9fe261827e8913 0x123a21ec4b10879 0x11ec233448b8962) (w 0x623d800088cf 0x99223dc1770af1 0xb34205425b84b6 0xefc1e0858e891b)))) (q (q (q (w 0x124e2388214891f 0x18fa258c25f04f1 0x4ec1cc44bd8616 0x10ba17fc37f05fe) (w 0xef4261c2690aba 0x13462058407038a 0x18d226bc00501b9 0xd3c33144dd819e)) (q (w 0x8a433944df88aa 0x15e60b882208abb 0x163e1b685b1065d 0x198e186834f014a) (w 0x914339c24702a5 0x1a16253836c8d07 0x137a343c3ef0815 0x29c19744df814a))) (q (q (w 0x1a2e00c80088d13 0x40a346c03b0011 0x6740f9405980b2 0x27a347c27b04ee) (w 0x1a4607880ed0116 0xda2349c01b0681 0x4ac1324695850a 0xcec04883108d2f)) (q (w 0x7bc13c4699867e 0x4e40f7827a8d37 0x994240838c8d3b 0xeec15183b48d3f) (w 0x1a5614086948d43 0xe62351c0930445 0xd4c1cb46a585fa 0xa7c34c46a58d4a))))))) (q (q (q (q (q (q (w 0xa4c34c429f8506 0x118c0c342938506 0x90413a414b8296 0xecc010816888c7) (w 0x8040fe46a7876a 0x59c354c227044a 0xf3414346ab816a 0xd6c1aa82868d5b)) (q (w 0x1ac601e818e8d5f 0x13a2359c3270419 0x832274c321058e 0x101a35ac283079a) (w 0x83c21246b787da 0x7c60ca81f08d73 0x1aee1e9814f0849 0x2f235bc2fd0d6d))) (q (q (w 0x4bc08046bd8006 0xfb414346bf80be 0x1b0e14a83b28d83 0xa2a362c05f0201) (w 0x4322849504fa 0xdb4007802d010e 0xb6197832d06d6 0x10d213ec0b10b91)) (q (w 0x15a419f436b8842 0x15c1704495852e 0x16c02b80088ad3 0x1a261a586888c8b) (w 0x164424a868d05bd 0x3c1454495852a 0xcfa007c32f065a 0x19e414a84950122)))) (q (q (q (w 0xb6186802c8517 0x1256141828d0d31 0x9a2346c03905b9 0x10521ffc42f07fe) (w 0x2cc31f46058c0a 0x1b2612082768d8f 0xb72365c2c10c1d 0xadc17846cd8576)) (q (w 0x1644161840685e3 0xb62161c2ef0786 0xbbc2f646cf856e 0x184e17a86128bdb) (w 0x1032328c2810ca1 0xfc08046d182f2 0x9e236ac2e10da7 0x79c20586d7834a))) (q (q (w 0x18f61e3863c8db3 0x12cc24d84a50059 0xa64170402d871a 0x1b760b386688db7) (w 0x1b7e0b382990771 0x18fa370c3190621 0x159a371c095011a 0xb7a372c3b3055a)) (q (w 0xc3419742918522 0x1ba6186832c8dcf 0x1926052830d0c91 0x189a375c0af01fd) (w 0xb3420346ed8512 0xf0c1d946ef850e 0x1bce176835e8de3 0x1ae237ac247086d))))) (q (q (q (q (w 0x1ae621a8277064e 0x10cc37bc3230849 0x1bee02f81028df3 0xda237ec2c50091) (w 0x3441b643698632 0x7404880088dff 0x1c0e14b833e8e03 0x1a7a382c2390a4d)) (q (w 0x10fa383c3510472 0xa1a0e3c1c70392 0xe540e4c37f06fa 0x95c11982648e13) (w 0x155615b85548467 0x6fa385c6cf0d5d 0xfa40df470d83c6 0x1c4620181be8e1f))) (q (q (w 0xb82389c1d9037d 0x5b40e1471580ce 0x1c660c687178bf2 0xd7a38dc0210385) (w 0x70235bc35d0d6e 0xf7c205471d83c6 0x1c8603782de8e3f 0x16c61b885b10659)) (q (w 0xd8e1b1828306cd 0x12c21b3c2f90731 0x97413b44b183ca 0x1c9603081c08e47) (w 0x97c393c25d02a5 0x3b404580f08e53 0x60c15880108117 0x5dc0b640838106)))) (q (q (q (w 0xac609a827a8307 0x122395c15b0379 0x1cb607480eb0346 0x140ea81e500e1) (w 0x33c07b472f800e 0xa5c02d82de819f 0x10c635984308e63 0x83610686bb0c41)) (q (w 0xcfa310c2f505b1 0xcfa359c33b0e02 0x23c00446bb8dc2 0x1cce0f081468dc3) (w 0x18942b5c56b05bd 0x174239ac2970c36 0x58c1124737852a 0x1bc05b87348e73))) (q (q (w 0x1b5603286d48e6b 0xecc1dd817702d1 0x17861e085e082ef 0x1cee05886e301fd) (w 0xa5c30d8319067d 0x150417d84ee8e7b 0x3fa0e6c1cd0396 0xa541dd473f8162)) (q (w 0x5de14a81768e83 0x53c0b981fd0445 0x10ca3a1c6a902d6 0x7e420b4745840e) (w 0x1d1e0fc8212882f 0xa54304856b0c7d 0x1d2614a83b88ad7 0x1d2e3a180190d51)))))) (q (q (q (q (q (w 0x1d3605a80af0011 0x89411080b50dc1 0x5340b885e68e9f 0x88405a816b029e) (w 0xbd414d45e78446 0xe6c1be80da8ea3 0x1d5603585d48ea7 0x1b023abc6cb0731)) (q (w 0xa8c14d47598b9e 0x1d6e150829a8547 0x101a3aec0d70201 0x2b4197475f879a) (w 0xe6c07183868ec3 0xdc34540e3872a 0x162a345c1bf037a 0x24c113458b861a))) (q (q (w 0x1d960c481c28ec7 0x1cfa3b3c3790a05 0xe0c169473f81aa 0xa14188867085a7) (w 0x123c2a543838502 0xb3c0244671883a 0xe1a3b4c0e701d6 0x15123b5c2810506)) (q (w 0x1dac317476d8ece 0x5c00e81c08c5f 0xfaa3b8c6e10edf 0xab433747738742) (w 0x10da3bac433086a 0x109419182830cde 0xf0c20444258eea 0x1dde1e786d08cdf)))) (q (q (q (w 0x50a17ec2fd0729 0x102c1cac2f705f6 0x1dee15683d68ef3 0x223bec11f09ed) (w 0x18416e477f8576 0x41c13d478185f2 0x1e1612082208f07 0x1ace00180210d65)) (q (w 0x10da3c3c2a907ad 0xd2c2a147898482 0xd4429a478b869e 0x2bc3b186ea8f1b) (w 0x81c04b81fc8ec7 0xf4c20281be8f1f 0x1e3429d47918552 0x81c110453b8f16))) (q (q (w 0xe601c81bc8f17 0x8843c6c08f03f9 0xe40e04793844a 0x1e560f381528073) (w 0xc8c3ac479783d6 0xb7a3acc4370866 0x125a151c2a30f22 0xd4c06d446788ce)) (q (w 0x18641cd43538732 0x147e052851e892f 0x1d7a01ac0350df9 0x62438942f585ea) (w 0xa7e153829e8dfb 0x1aaa2dfc2850b7d 0x106c33846ab800a 0x30400280c48ce3))))) (q (q (q (q (w 0x3161ad84948183 0xa8a24ac12b0e0d 0x5c34942a38bf2 0x1a4e0b086a88bf3) (w 0x1da2383c01d0205 0x1c12e809d01aa 0x135e00184d68e27 0x1d7e01083af0305)) (q (w 0x54a3b4c23b04e9 0xd7c33e47998476 0xbf63b582fc8f37 0x1d4630887510c49) (w 0x1e4c0fe800502d5 0x88a3cfc2030f3b 0xb5c1dd47a18406 0x58c0ac85ca85af))) (q (q (w 0x1e9600b82248f47 0x1dd23d3c0d50dd5 0x47c27c47a982c6 0x1a2e01e868a8f57) (w 0xed61da86a107ad 0x1a8605786a30dd5 0x1c8a3aec0630eb9 0x58400447ad8262)) (q (w 0x83c219474f8e9e 0x1ec603380088f5f 0x1b42f247b380da 0x10cc10382228f6b) (w 0x58405a821e8f6f 0x1a8e05786a28f73 0x1eee00182bb0875 0x1d3c3a686a30b55)))) (q (q (q (w 0x1ef637385348d47 0x50a3dfc5d306c1 0x6240de47c180c2 0x1f161aa867c8f87) (w 0x18622fec1eb0bf9 0x7c05f47c786fe 0x1b6e03686da8f93 0x2fa3e5c02105bd)) (q (w 0xcdc05f47cd86b2 0xd04150860e8f9f 0xd3c373433d867a 0x180e14486028c1f) (w 0x10da3d2c0190f49 0x88a154c2a9054e 0xbdc20647d18166 0x1f5637c87888fa7))) (q (q (w 0x10da395c1db0e55 0xf2c37bc4330dee 0x91c21947d7848e 0x1f6e0fc82148fb3) (w 0x10cc3ec824502a5 0x1f760fd82208fb3 0x1f7e0aa81850379 0x3c407580330091)) (q (w 0x34406984f68fc3 0x147e051851e8fc7 0x1f96088811509dd 0x61a3f3c2fb0819) (w 0x1fa6126824f0056 0x1b3a20bc30d082d 0x73c29747eb8756 0x54430e41cf8a32)))))))) (q (q (q (q (q (q (q (w 0x36c03582908a33 0x26e04d80c88523 0x1a5a064c1370201 0x594334461d8472) (w 0x55e00681568cd3 0x1752284c51f0a11 0x174080405b80b6 0x1a5e0c681be8bab)) (q (w 0x7023f6c067037d 0x18b23f7c06d02c2 0xf0c21947f181ae 0x1fd617c839a8fe7) (w 0x3ea3fbc25f02a5 0x1eb23fcc2510b1a 0x2ac21c47fb848a 0x80c10085ac8157))) (q (q (w 0x1ff600c81828873 0x3c218ac315083d 0x1f7c1264325864a 0x11cc2fd441f8e8e) (w 0x15943a347df88fa 0xa1a2b2c155077a 0x1ffe20585cf059a 0x15c2400c083081d)) (q (w 0x7bc3f3480388b2 0x2a605480aa900b 0x9da055c1e70d0d 0xfdc29c4687848a) (w 0x175e2eb85da900f 0x36c404c35f0735 0xd7a06dc37d06fe 0x202e1cc839b06fe)))) (q (q (q (w 0x1062406c45d073d 0x133c1cf8415062a 0xc5621f844108ba 0x1ffa1b3c13f06cd) (w 0xfc435644158642 0x154a1f8c40b081a 0xe43b844cf8142 0xe60b187390442)) (q (w 0x1ab63ba82070849 0x199a3b8c7a30379 0xc1420646678302 0x8241104305878a) (w 0x10c430047758406 0x1e4a3d1c3c30d6e 0x1d6420447ff82b2 0x9ec0f487288eb3))) (q (q (w 0x78432e41e984ee 0x17ba394c2410786 0x1b40e145ef8396 0x1f9e1e387e6901f) (w 0x6b4408c1c10a35 0x6b60e2804d02aa 0x165e05685970cbd 0x204e0d2819d0cdd)) (q (w 0x10cc19082ad06c1 0x75c0df4815886a 0x1c161168704902f 0x146a303c22d0c0d) (w 0xa2437448198b86 0x20760d882529037 0x57c3c9481f842e 0x208e1e184369043))))) (q (q (q (q (w 0x37a32cc6590945 0x1f9a412c003000a 0x4b427241ed83da 0xd2421747e7824a) (w 0xc3420c4827845e 0x694204482983f2 0x6560ca81529057 0x11b61bc846d019d)) (q (w 0x1df2416c5710a25 0x4a4272477d822a 0x2ac0a9482f823e 0xe441fb82e30a9e) (w 0x1542055c4510966 0x34c31a483186a2 0x20d61a5853c9067 0x154a41bc1e502a5))) (q (q (w 0x45427340ab8156 0x8fc2c348398252 0x20ee09484f48b0f 0x1e4a41ec11f09fd) (w 0x10841b0483f8eea 0x4e40f282729083 0x211609c869a9087 0x211e25d84591065)) (q (w 0x212627a80510c91 0x211c1c6876d0d3a 0x211e1a581150712 0x16a4423823b0155) (w 0x2ae052834b022a 0x211e37385990aa5 0x212e0a788210741 0x1934426c3f90a95)))) (q (q (q (w 0x193611f884b0b52 0xd6c1e940ab8156 0x212e120867d0866 0x97c13a819f01dd) (w 0x210e12f8842833f 0x9d2427c3af0681 0x9da428c1e71056 0x210e42181390e4e)) (q (w 0xcfa258c1390961 0x560138015055e 0xabe05980bb0011 0x50c429c25d0ed1) (w 0x7ce0a8868f03e6 0xf0c16186af0f11 0x27c163819e90ab 0xc242e9814302a6))) (q (q (w 0x15c01b868f03e6 0x2415d85910c12 0x14f43e880c510aa 0x6ac32e80ab0712) (w 0x15c304409f8482 0x1e1400e809e833f 0x1e409c82d2813f 0xf8c1ec81f3008a)) (q (w 0xeec3f980090d5e 0x16f2022c67d0482 0x11442581ef080a 0x6ac29e80bb066e) (w 0x19f412084330712 0x80c10384630d92 0x27c047821d03fa 0x20c418140458156)))))) (q (q (q (q (q (w 0x164402682e301f2 0x2415d809f8c12 0x2ec05981ab0cba 0x2ac05080450a7a) (w 0xf8c04f42d3822a 0x15ec0a9409f8e82 0x16f4146832907aa 0xe3404c82e306e6)) (q (w 0x113425980c70722 0x154c050845508a2 0x26605081150356 0x172c1ea83dd0c25) (w 0x20c404c81ef100a 0x108c0508115013e 0x26404f85148133 0xb4c114823b0436))) (q (q (w 0x4540d5853d0176 0x26602280a10156 0xa3419486c10c2d 0xe441b982e30b7a) (w 0xfe42ab40c7871a 0x27c22884b3018e 0xe240d581ef0aa6 0xb7204fc0a1022a)) (q (w 0x7cc03c80730efe 0x6ac29e80bb013e 0x81c02280ab0712 0x1dd413b8769040a) (w 0x86404781fd043a 0xf0c3ea40458132 0x1ce12082030f3e 0x1d0c20280210c81)))) (q (q (q (w 0x81c0fd87b70fe6 0x118c0f381ef02a6 0x88c11281ab00e6 0xc441a040738482) (w 0x19f41d7853d06aa 0x89410381fb0f6e 0x14f204cc2410446 0x7f41d780970682)) (q (w 0x1cc35680990faa 0x1ce1208223044a 0x26612087b70fa9 0x27e31f82950d75) (w 0x31e11181fb0a7a 0x7f429e80970c7d 0x17b2063c223018e 0x84320853d0e7a))) (q (q (w 0x2ac0d580c702d6 0xd02063c045044a 0x14f4428809708f6 0x9d4101815303fa) (w 0x2ac03980c703de 0x31e0228223044a 0x79c1f7863f0b95 0x1aa4113809702a6)) (q (w 0x1cc063823b0a7a 0x17b20f9c0ab008a 0xa54320833f0632 0x1cf418841fd8c7e) (w 0x7f40b580050c1a 0xec1f541fd8356 0x102413683ad00f6 0x10c0c583ef0352))))) (q (q (q (q (w 0xd0201dc1ef02a6 0xc0423d8287061e 0x54c1f7840b0812 0xc1400a803b0012) (w 0x560f7823b02ce 0x172c01dc3ef02a5 0x7f40f780150087 0x114039853d03e6)) (q (w 0x56063823b0156 0xc641f1855f0b21 0x18fc14a833f0dca 0x1140398389100e) (w 0x6ac28a80150156 0xaec2b44015802a 0x1b941498566808b 0x1f2c3a14073852a))) (q (q (w 0x2082055c6a90e96 0x193400a40c7829e 0x62e0d58514802b 0xcfa0d4c23f018d) (w 0x1f1418841f3852a 0x144a0fec0970f1e 0xf0c3c44015802a 0xa4e21287928433)) (q (w 0x1972169c02102d5 0x5342f443038f3a 0x1eb43fb8276861f 0xf6437843298262) (w 0xd8415482a10bfe 0x1fcc04c83230172 0x14f2154c2190786 0x109629d8423805a)))) (q (q (q (w 0x54154876d0746 0x25c18842a98712 0xa5431f833f0632 0xaa419fc0b90446) (w 0x540d48329105e 0xd2c29c42a9909a 0x113606b84568653 0x145222bc5f5031d)) (q (w 0x6ac098868f018e 0x213a23dc2a9002a 0x88c112809903fa 0x1db421140998172) (w 0x5404c88350712 0x26623d83a3105e 0x520fec02d100d 0x14ec0fe433f867e))) (q (q (w 0xe8c3b68099067e 0x11ec41782a90712 0x26615481ab0a2a 0x162154c0530da5) (w 0x1fc4004433f816a 0x26409a87a7067e 0xaa41f54423802a 0xd84142800907e6)) (q (w 0x10cc05c83c9075a 0x83c3d085e7086a 0x98422b82030eea 0x1b2413d81e503de) (w 0xd8609a86a1067e 0x14ec0fe83f71079 0x2e41d183890eda 0x98410187a10bce))))))) (q (q (q (q (q (q (w 0x9dc13d81e503de 0x2642118361026a 0x2660d58389002a 0x15aa0f2c1310899) (w 0x20ac13c41fd80ca 0x1b8c004436183ce 0x5ac3b143ad806e 0xaac01343f3800a)) (q (w 0x1542155c07b00fe 0xe243b6838f09aa 0x102417183bd1062 0x8a40a983ef0816) (w 0x41c11f82410476 0x54098809904e2 0x8ec02144238b52 0x115e12f85ba8087))) (q (q (w 0x11ee11f823b02a6 0x10bc1de836102a5 0xe3425a855b0aa2 0x8ec1c4853b0eda) (w 0x9044178423047e 0x40a26ac0990452 0xeb605c80ff075a 0xeb404c847b09a9)) (q (w 0x157e00a84230d56 0x159e3d3844d0011 0x11ea2afc55f0b51 0x11ee26a80990846) (w 0x2e41f9874b0205 0xfcc23d851487e7 0x540d584230abe 0x1bea1f9c099047e)))) (q (q (q (w 0x541f98135015e 0xcc41b82aa8847 0x108c00480530202 0x8fc1f98135067e) (w 0x5604c80150476 0x1fc204cc1ab039d 0x8f43db41cf825e 0xfce0a88712867f)) (q (w 0x1ca2211c14f0fad 0x8243d0447b879e 0x157e12087d489ab 0x15fa148c2830521) (w 0x4c41f94569826e 0x43e087846c87e7 0x103e16682c7081d 0x1aea174c2e909e9))) (q (q (w 0x139200dc5f90036 0xfd429f446d86f2 0x15fe1fb85408af7 0x15122ddc3f90a7d) (w 0x15122f3c015026e 0x212428945e9802a 0x19041f183ba8beb 0x17d21ddc2f70c4e)) (q (w 0x4fc2a8853d069e 0x179e2f381070bd2 0x153c1e186b70431 0x17a42f383f7109a) (w 0x17d600a857e8bcf 0x222fcc0c70d1d 0x19d41b241cf839e 0x178a306c39b06cb))))) (q (q (q (q (w 0x3442814613816a 0x9e411d879481a3 0x16a4320c58704ee 0x161c0a9464d8bce) (w 0x1a862f3827b033a 0x1ade31782f70c19 0x16a432686a10f5a 0xd92350c5e90bce)) (q (w 0x9ac2c182f70b9e 0x19342f385e90b52 0xc941cb426b8d42 0x444272432586fa) (w 0xd9c34084f286cb 0x198c251837308b2 0x14e405280d30c1e 0x15fc1fb854d0a1e))) (q (q (w 0x13fa1bec26b002a 0xd9229cc50f0212 0x179c32043658212 0x6cc128464186fa) (w 0x128c22c844701f6 0x14ec05287bd01a6 0x1c9a326c5350a16 0x95432686b708ae)) (q (w 0x161c13580150c82 0x157a135c37d0bce 0x9820bec14f02fa 0x16fc3cd437d9086) (w 0x1dd432e8433075e 0x1a3c1be8203041e 0x1b240ce81ab0bea 0x179c120827b02fa)))) (q (q (q (w 0x11ec219437d84d6 0xebe1208203041e 0xebc2af83c30605 0x1b2413d817d06fa) (w 0x179c0d5826b0482 0x9ae07e80be82fb 0x153a181c17d0b4d 0x12cc3de839105d2)) (q (w 0xba622a8451093e 0xba617480f90a25 0x93423b84451059 0xba4050821f03ee) (w 0x152210fc53b04aa 0x87a174c54d07ea 0x61413081390262 0x5640e081bd009a))) (q (q (w 0x5340a781070a36 0x98209cc23f04ea 0x53c0be8139027a 0x8fc1818275029a) (w 0x5662bd85408273 0x152a10fc1630769 0x9aa181c54f07ea 0x54c39c87a50fba)) (q (w 0x170c0de81d504e2 0xc0c0b183b507ca 0x4e609c817d0a36 0x10a135c163107d) (w 0x17f428d85ad03c2 0x102a021c17d0272 0x54c0cd83e505ae 0x78411d81bd0382)))))) (q (q (q (q (q (w 0x10c28d85ad02c6 0x10e09c817d0bfa 0x5f428d83e10ea1 0x1ee40be851b0b4a) (w 0x10ea0cdc17d0a36 0x50c03081bf07c2 0x66c0a1872502c2 0x172c0d282610872)) (q (w 0x17ac0be851b04de 0x66e09c804304da 0x97412f87ff02a5 0x5f428d826b0336) (w 0xbf20cdc04304da 0x9be1ea82830b9e 0x17ac16bc395081a 0x784021826d04d6))) (q (q (w 0x66c09e81370a36 0x9da021c17d0272 0x76c0a985c10476 0x66e181813983aa) (w 0x9840cb85930605 0x9ae0cd862b04f2 0x9ec12f823f02a5 0x9ac0cd862b04f2)) (q (w 0x66e021817d0a36 0x153a135c0670f75 0x18ac0a9426d87ea 0x161c28d81e105fb) (w 0x6940cb877086fb 0xdf40f382790a36 0x10e0be80430336 0x13ea0bec25f0b39)))) (q (q (q (w 0x6e416e419b8212 0x53c3ff41b98ee6 0x97c0ea8274875f 0xf861fb851a876b) (w 0x8843d280670dc1 0x170c0de82710e72 0xf840b1821f07ca 0x11ee2a783030352)) (q (w 0x1f443bf819f055d 0x9840b3820309aa 0x9ec0ce85f9107e 0x11ec181804304ee) (w 0x67e35583ac833b 0xee42df821b0c3d 0x18bc1eb4261852a 0x541fb854104c2))) (q (q (w 0x10c0ce823f0a36 0x176a0cec47b0606 0x9ec13c81bd032e 0x11ec0ce81630272) (w 0x4f42bf419d8606 0xeb628d8015033a 0x1e9c07f80d70011 0xe0a1ebc6ab0172)) (q (w 0xee439783090436 0x1e1c14f827904c2 0x54c30482d904be 0x8ec14a807307c6) (w 0xeb41eb81a90bf2 0x86e0218303033a 0x86c258879903d1 0xeb40ce83030352))))) (q (q (q (q (w 0x8fc0ed8038833b 0x1ce403382ae83b7 0x170c0de813904e2 0x58c0ed821f07ca) (w 0x4e60ce83030086 0x146a0cec5e90a35 0x8ec39141db909a 0x86e09b819c83d3)) (q (w 0x4fc130c2950775 0x76c021821b033a 0x69c2ed413f8272 0xc1c13d80110816) (w 0x98434d81ef060a 0x4fc0cf81a9033a 0x4609c804303b6 0x4422b81e902a5))) (q (q (w 0x4e40ed813f0352 0x53c11f830e8023 0x1bc1ef81be827f 0x1f040df419d83c2) (w 0x4fc2e5819d07be 0xb5c09c801103c2 0x78409f85cb033a 0xeba0cec1390022)) (q (w 0x214c0a9419f847e 0x67c2e5819d07de 0x67609c801103c2 0x172c0ce86d706f9) (w 0x440f081ab033e 0xf943a0419d8272 0x7840ce8163037a 0x4602181390022)))) (q (q (q (w 0x139a021c5790cb9 0x4e61b284f70236 0xaaa02ac0550d2d 0x141a0ccc1bf0332) (w 0x13aa0cec1150256 0xfd429741298252 0x4bc375419f8a5a 0xb740d082c8834f)) (q (w 0xaec03381bf0ee6 0x171434f41a9831a 0x2411480d50ece 0x2e403786a3020a) (w 0x89c04b86a883d3 0x8fe02b86cc8437 0x986083862d0251 0x19da14fc0d70f55))) (q (q (w 0xa2425282df0966 0x10ec15985b106e2 0x120c2ad83fe85af 0x130a187c4bb096a) (w 0xc3c1c8840107fa 0xa7e095829e861f 0x17821b2c0af0b55 0xdbc217800b0052)) (q (w 0x12942ad81190aa6 0x12d412c825708b2 0xe3424a84bb0966 0xea21b7c23901a6) (w 0xa2412983710826 0xb7416f81850566 0x7140d682e3037e 0x130425b82690722))))))))) (q (q (q (q (q (q (q (q (w 0x13642418447094a 0x13421784db09a6 0x1074227809a835b 0xbac1c885610976) (w 0x112c000804f004a 0x9fc24884990892 0xf041df848908b6 0x4642a9800b035a)) (q (w 0xdd41bb823901a6 0x104346400186de 0x960a280ea8017 0x19c16e871107d5) (w 0xe840ed818d0576 0xacc327409b8606 0x16bc25983710722 0x1342b8845308a2))) (q (q (w 0xa2428980d305ae 0x13416b4119861a 0x1164289882d01a6 0xd9408c86e90946) (w 0x26c0ed83490012 0x18120d6c53d061a 0x10ac21683a50452 0x144c1b7853284ff)) (q (w 0xbae2a5808506ca 0x604283fb0001 0x8e412c8671085d 0xacc1b88411049e) (w 0x110411b842e86fb 0x99a11bc41d0ce2 0x124411b825903a2 0xb7403084f505ce)))) (q (q (q (w 0xe4413f82e306fa 0x131c2ad847d0966 0x115422884750b5e 0x144c069800108a6) (w 0xddc2a5853306ca 0x44175837506f2 0x26c00483030166 0x6b61a881ad03b6)) (q (w 0x14b20e8c3f90a35 0x25c332423787f2 0x9fe2f682d8812f 0x128a175c7670b15) (w 0xb5c196804d1006 0x354289830d0232 0x2429e80cb05d6 0x19c208cc1ad0136))) (q (q (w 0x10b4217837704b2 0x156c23e836f0c3a 0x384000845508a2 0x88c06c85130452) (w 0x152c1fc851b03d2 0x24c04283030a66 0x26c004808d0232 0x61a881ad0022)) (q (w 0x1bac004812b04c1 0x4008819d020e 0x26e14f8008810b 0x494096805f09c9) (w 0x23406a8103046e 0x4400081070136 0x440ce80850a36 0xbec11f409b8002))))) (q (q (q (q (w 0x13e409184ea81b3 0x354081805d0fce 0x41c14f8009011a 0x40088085033a) (w 0x2162a880018136 0x40a04dc13301b9 0xc4430d40e18266 0x6a08cc0050e7a)) (q (w 0x1c240a0401b800a 0x19603286cc8247 0x1862063c667018d 0x29c2844125856e) (w 0x16605b8058825b 0x6b608e812709c9 0x7a613d85d704f1 0x147211fc06b0209))) (q (q (w 0x43427242618c0e 0x34c1b6410d822e 0xa7e2a984a7022f 0xb5e41c87e50a15) (w 0x42627c81090a0d 0xbae095812709dd 0x103420583cf0075 0xc46163848c8077)) (q (w 0xb3616382cd0c2d 0x18aa1b2c6550811 0xb3c041436d83de 0x44c2854083858e) (w 0xc120cec19d0a56 0x4a4295430583c6 0x1f8c127412985d6 0x44c08e84f686df)))) (q (q (q (w 0x63415741098212 0x13dc09084e686f3 0xe0e1e7840686fb 0x1bd2086c10d06f9) (w 0x91c37c837d879e 0x14121d0c14f079e 0xfc2096c51f025a 0x44427543a583ce)) (q (w 0xeb62cc83328753 0x5b21dcc79f0cb9 0x1ff40df40198032 0x5c00d43bb837a) (w 0xefe24083908037 0xf0611e878b0869 0x172202bc05705bd 0x2ec38140b38166))) (q (q (w 0xf7e0bc83ae87af 0xfc611e878b0fe5 0xff633d81a10549 0x19ba1dfc3bf0bb1) (w 0x10541cc43ff87de 0x1026390851a8803 0xe5a208c7890021 0x1c34544138ea6)) (q (w 0x10761868370882b 0x54a215c4a706e1 0x19ec328442d8dfa 0x112617a85ed050e) (w 0x112e1a6858106f5 0x982227c1c30a35 0x7e410b42618e0a 0x34c215857088b7)))))) (q (q (q (q (q (w 0x1405a86a888f7 0xad423381868903 0xdc40c9802f057a 0x12ac129824f022e) (w 0x106426684cb088e 0x62440b402f81a6 0x61e0898634822f 0x103215ac2fb0815)) (q (w 0x8243d743c7878e 0x6fc00c81bc88cf 0x1f6c21484168033 0x12b423880ad0ec2) (w 0xc3425484c9093e 0x11f426984e0837f 0x5e60bc8194882f 0xe42214c27904ee))) (q (q (w 0x1684373448d8696 0x121a24ac34b0722 0x1b2a24cc2e505ce 0xa8616e82df0542) (w 0x137a253c2550ff1 0x45429544a9861a 0x12de25087da8957 0xf43c843318662)) (q (w 0x9aa01ec06f0c86 0x8f4351803d0aea 0xb8201ec14f00de 0xa9c18444c187d2) (w 0xc2615683d2854f 0xf4e1498433029e 0x14fa224c3ed0891 0x1742261c50d022a)))) (q (q (q (w 0x15021c9c2df0726 0x1f3421a43298652 0x132e19b829a8993 0x33e28180cf0a25) (w 0xdba26cc1630c45 0x13ec28584dd0b1a 0xdb416b436f8a6a 0x77c13d436d820e)) (q (w 0x1614046810289bb 0x1364135408d80de 0x9ae03780b90e9a 0x10cc3ad83230ad9) (w 0xc037803d0822 0x136600882410d46 0x4d40ef84150b09 0x137e3e78392882b))) (q (q (w 0x104410680c50545 0x58c0dd81df09be 0x1ab2106c011003a 0x90411282230e72) (w 0x83c14944e18022 0xe413a883f0f52 0x136213ac0110482 0x1d6c2b644d98172)) (q (w 0x832208c2a30822 0x1b2426c84110fa2 0x6ec149820f0842 0x8740b187a9036e) (w 0x6ee0088241003a 0x137c00581370f7d 0xe4c00f82950012 0x5c3d8400b8386))))) (q (q (q (q (w 0x10cc1e982ad0016 0x23c36483c1040e 0x6ec3c2883f0f26 0x9d40ef80110482) (w 0xafc16f400b89c2 0x16a428d41bb85c2 0xd9c15087f4841b 0x7c2b6427585f2)) (q (w 0x19f4264835d0f4a 0x23c00882410b9a 0xd7609a86fa8527 0xb7a005c00b0419) (w 0xd9e24080fd0996 0x8ee11d877504ed 0x8ee11d879504f5 0x10141b382930b75))) (q (q (w 0x8ec3c6877508c6 0x1fcc33e8433079a 0x1e14112808f0b9a 0x2c00880150482) (w 0x1fcc20280aa802b 0x8740fd8207067e 0xcdc2de408f8482 0x17b40048065017e)) (q (w 0x1c41ee82dc8157 0x19ec0558007015e 0x8643f984210bda 0x23c1118043003a) (w 0x1972021c24103de 0x118c101820f0fe6 0xee2021c2410086 0x90423181531026)))) (q (q (q (w 0x5400880430f2a 0x19b200ac00b0a36 0x42021c16b05a6 0x2c00a808f8742) (w 0x2ae1208010802b 0xe540a1806105bd 0xf3401e867d0996 0x83c12e81610446)) (q (w 0x16b43ba843908ce 0x784055803904f6 0x16943bc40118022 0x54c1da8197034a) (w 0x2ac13d85ad0022 0x9ba008c08f03c2 0x102c3e983ed0f36 0x4fc0a9820f05ee))) (q (q (w 0xbdc09e840b034a 0x16b413d80390022 0x2c00a81e10156 0x461a4838c8017) (w 0x10a00ac0570b79 0x42c275403d82ba 0x15e08684f90a0e 0xb32047c0d5034d)) (q (w 0xc00a40ab8502 0x2be0a68198802b 0x2fe17c805f05b9 0x2ba000c4270001) (w 0xf0c3ac40af83ae 0x4362f985048217 0x9e209fc13d072d 0x20020a1c1d50bee))))))) (q (q (q (q (q (q (w 0x1bfa0aec1a3034a 0x1df40cd416b861a 0x154423c8528832f 0x62400c41998a8a) (w 0x5c60b886608033 0x153a086c10d0a21 0x1d5c3fa419b882e 0x68e31782f9017e)) (q (w 0x69619084e90ddd 0x14420d3c3ed0705 0xbe424b41d78472 0x6e428d41fb85fe) (w 0x80e1ac85828373 0x105a107c68501e9 0x7ac1e34219869e 0x1f6c2ae85fa843b))) (q (q (w 0x1154221845308ea 0x8ee14284488447 0xea2120c11d09f5 0xaec38a426f8226) (w 0x41c309819c8527 0x34c1b842cd8016 0x2d411f42d3861a 0xc86005853285ff)) (q (w 0xcde28681870a6d 0xf441ea82ad0b05 0xd9e3f7851a855b 0x202c06d86f3072d) (w 0x5843b2815281b7 0x16541b7437180da 0xdc21c1c76d0b8a 0x1b40b081c107be)))) (q (q (q (w 0x8f43a2822086e3 0x39a1c9c16106e2 0xc2203ac07900ea 0xb6c1f383c10dba) (w 0x203c00581f500ea 0x1dd40a7806d0382 0x8f411082050cb6 0x2054012407582c2)) (q (w 0x1d9400580750e3a 0x88410282070eea 0x1d3c0368161104a 0xc0028371047a) (w 0xe0c41a836e804b 0xc841c980250b8a 0x1d3c16681c1038a 0x8f411081f7000a))) (q (q (w 0x1b4001816106e2 0x143c0698186804b 0x1e61e186de80eb 0x61e287864b0a81) (w 0x7d600182af0231 0x143c19480d3030d 0x146c1fb85b2830f 0x6241e0815283ef)) (q (w 0x1b7c1e58167101e 0x1b7c1d186f303ee 0xfdc0c3853c83ef 0x7dc012819d0a36) (w 0x59c240800b05c6 0xf820c3c07903ea 0x18ca0fbc1f5004a 0x143c03a830d014a))))) (q (q (q (q (w 0x120419081f70652 0x1e40fa853d02ce 0xd7c091867480f3 0x1e4367805b050e) (w 0x1b7c1e48481030e 0x16e00581670532 0x195c170806d0a29 0x107419982b30512)) (q (w 0x114c2d7853d061a 0x29402d8455093e 0x1434940798a7a 0x3d405081d102cf) (w 0xc840698079066e 0xfa4329407980b6 0x1b40b0880f02ce 0x7d64198512830f))) (q (q (w 0xfe402d80790a19 0x42203cc1870a36 0x1e40c3c10701b6 0xd641eb40798016) (w 0x184c04d82fe83ef 0x7dc002800300f2 0x14602884f480f3 0x1aa204dc0170bc9)) (q (w 0x1402d82430086 0x10e04d8079004a 0x26c021803d0449 0xf603c802500b6) (w 0xf41eb82970e15 0xbbc35783d6807b 0x940ed403d807a 0xf602d8079007a)))) (q (q (q (w 0x1744011807705bd 0x941eb80bb052e 0x1e403681610382 0x16c01e8515007a) (w 0x960a786148047 0x4c0ba800102d9 0xf602f856a8027 0x10da021c1bb050d)) (q (w 0x10a02dc3cf0da2 0x8040ca4043852a 0x6dc3a7822702e2 0x41409884d680ef) (w 0xd0203cc0b70206 0x4ec0fd40fd81fa 0x4ee1ed83b6820b 0x1e20b8c6870851))) (q (q (w 0xd441df407980d6 0x160a0bac12b0472 0xaa405f41b78802 0x70438e873283ef) (w 0x816150839a83f7 0x167a00cc14d0031 0x1d7c16f414d8402 0x100c16442018382)) (q (w 0x18441d883eb0342 0x80420641a18c4a 0x81e14786208403 0xa2a110c2ed0d9d) (w 0x111c20f422585ee 0x70a113c1f908e2 0x354004428b8982 0xddc24340d781ae)))))) (q (q (q (q (q (w 0xfe4291429786ea 0xe14236838c8533 0xb2617b81b68553 0xb720f4c00b03d1) (w 0x88c07a42db85ee 0x15a406e80c88447 0xb760f782b48193 0x41c255817d032d)) (q (w 0x1d4297417d81e6 0x3c416587e080eb 0x139a104c20b0412 0x1f0a176c1270226) (w 0x64413342ff83b2 0xc26037856a8323 0x1c62085c1e10215 0x1692031c00300c6))) (q (q (w 0x1bc30480090082 0x11f423487da8083 0x27604e80ee8653 0x22e04580df01d9) (w 0x18d206fc059039d 0x41c20941cf8952 0x4f41a9813e8667 0xdfc1798496827f)) (q (w 0x4f609e813f0392 0x146a09fc0470d21 0x55c10941d983b2 0x1df42854157842a) (w 0xc1428d4197832e 0x37e39f80de8427 0x14aa10ac12b0481 0xac210ac2150f56)))) (q (q (q (w 0xd7203dc07b02fe 0xc342c7417f8bbe 0x1d1c27188288483 0x1b9c0fc86588563) (w 0x70a179c3430a52 0x1a22034c06902ca 0x8bc1324305861a 0xd062e28532866f)) (q (w 0xb8205dc0bb02cd 0x1a621a8c0910c8a 0x171428b4353866a 0x3a43b6838f0a56) (w 0x1144259800b028a 0x15321b7c2e301f2 0x171c11482390992 0xb641b786270a5e))) (q (q (w 0x146c00580a107ee 0x14ac08784f886df 0xf5c048836e821f 0x1342898351066a) (w 0xd4c18d831d063e 0xc7601880370e2a 0x15e08380e900ad 0x7340e5846d071d)) (q (w 0x51417180e9021e 0x264259862705b2 0x15c07c831d08a2 0x1c5401b80310a36) (w 0x144c1a8800b0142 0xd4c18d831f009a 0xcd41eb80910012 0x34c215403185c2))))) (q (q (q (q (w 0x1dfc01840378aa6 0xc6048833507ae 0xc402bc0910625 0xc419c87c88063) (w 0x26606080318122 0xb8415980a1006d 0xb5c2898339002e 0x2640488031017a)) (q (w 0x1d0428a40c18616 0xb841f183e9101e 0x2f439882fb002e 0x1c0401880910182) (w 0x30402280990672 0x2f2022c0990672 0x2f604880170062 0xa2c28a83e30e81))) (q (q (w 0x2f416f82e105ee 0x11404c83390e02 0xc604880310d7a 0xc4a022c3e90c49) (w 0x26601880910172 0x1dfa05ec26b0a35 0xc40488057016e 0x7c19c863080af)) (q (w 0x5c2d140998132 0x15c04c809105c2 0x14ec21740178062 0xb2c168840a8063) (w 0x15e07580ef04e2 0x1ae2048c3ed0b95 0xc440558797048a 0x2ae12e81708133)))) (q (q (q (w 0x2ac0a9825f027d 0x1fec04540ab850a 0xafc1d2815304ba 0x2ac3b982c50572) (w 0x2641f6828506fa 0x3b40f086b08117 0x53c0a8825d0122 0x185c15f87730596)) (q (w 0x172a048c3ed0502 0x22c048879706ca 0x54a045c3ed0132 0x1a42048c3ed0c7a) (w 0x79c12f80470622 0x11e04582850122 0x102c13983010411 0x24612e81510622))) (q (q (w 0x544163820904ed 0xfaa04cc1ef04ba 0xcc01a818f0fd6 0x1c8c105805701e2) (w 0x26420381ef04ba 0x11c048815103c2 0xfaa01ac3ed0116 0x39c36783ab0d62)) (q (w 0x9dc12e81510416 0x101c01a82cf0582 0x97404881e10132 0xd61f6808b008e) (w 0x11e33c801703e5 0x10618480b10081 0xb0c02bc6af008d 0x42c1ff86828117)))))))) (q (q (q (q (q (q (q (w 0xd64023409183c2 0x2ae11086188133 0x1642058c1dd0381 0x56c05840c1824a) (w 0x39e2ac80f68163 0x3a61c0831b0679 0x3d2075c0d30445 0x44428340ed8c72)) (q (w 0x3b2077c2ed09d6 0x18dc30c40ed81a6 0x3de08e825a81e3 0x18a207cc7dd0f25) (w 0xca412d410b8356 0xcbc1a2844a821f 0xa7c01b849f057a 0xc3403a80a508aa))) (q (q (w 0x54410440758a1e 0x2b41d6865e8223 0x4fe0b183f0824b 0x914299812b04d1) (w 0x1ddc25181530906 0xc8c3f986e90452 0x1e8c2a283fd0686 0xa1c14482a5038a)) (q (w 0x10840a94145851e 0xa1c0a2866b00b6 0xb6202dc3fd051e 0x19ec02d83b307b6) (w 0x16e1d1854f0b66 0x16d40a2c2050731 0x11442678512829f 0x7040e2826908fa)))) (q (q (q (w 0x5840368167016a 0x8c11c855082a3 0x3ba0a8c32102a2 0x2d400581510ae6) (w 0x1b60368167003e 0xae126802b049d 0x14f205ac7df04cd 0x2a20a8c0a10ad6)) (q (w 0x604124404f809e 0x78413d862b081a 0x113438380088153 0x41c417806f011a) (w 0xd7400e800882cf 0x13e4046841502e3 0x47e095811f020e 0x14cc046844d02e1))) (q (q (w 0x4ac0838167023e 0x7040ef8532823f 0x7c022416780ba 0x23422680090206) (w 0x20bc083806f0386 0x116095811f02ce 0xbf208fc1df0e49 0x1840b2815b015e)) (q (w 0xec05440af83be 0xfd428782fb0c56 0x77c08f80af0986 0x1140ce82d70016) (w 0xee08a8389020e 0x7b41f7836d02a5 0x143c26181ef056a 0xfe41fb819d05ae))))) (q (q (q (q (w 0x7b412440458a36 0x1a7431586730016 0xfdc2a781ef08ae 0x39403f40a98a36) (w 0x211402f86bf05f6 0x2a6054851503de 0xbc403f815d0095 0xbec0f7869b01b2)) (q (w 0x41c054883d00be 0xec022851b07ee 0x22025c389022a 0xbec06c87550ade) (w 0x854297852d00be 0xfdc09581070096 0xec022851b07f2 0xee41d8389022a))) (q (q (w 0x8c4022c0a30b35 0x53439c404b83f2 0x15dc2f882528153 0x17ec2be8336815f) (w 0x39626e851a81b3 0x7942ef85e30011 0x15208ac1070e7e 0x7bc2bf405583be)) (q (w 0x47c03d82aa823f 0x40401980550a36 0x46c277805900a6 0x41c01d811509f6) (w 0x13ec08d84ef02fe 0x322019c03b022a 0x7dc019810500be 0x125a029c033020e)))) (q (q (q (w 0xbdc14a80558d9e 0x15202cc4ff09fa 0x46c27984ed05ee 0xfdc1fc813d00b2) (w 0xab202ac1070656 0x69436581eb0b22 0x1a940db835706b2 0xca02cc2f70b06)) (q (w 0x22029c05300aa 0x11c03c808d0352 0x146c019810700b2 0x16e430c405580a6) (w 0x146c019810700aa 0xd643fa403380a6 0x41c08281df03d2 0x14c09e813880a7))) (q (q (w 0x14e01d85450066 0x15608384b105f9 0x5cc1fc87490a7d 0xec02a87830302) (w 0x15608280530a36 0x1540f781050afd 0x156029851b0076 0xf8203dc0f1072d)) (q (w 0x20c207405380a6 0x14e40f78307092e 0x1540cb807b00a6 0xb5a029c033020e) (w 0xcc0298139027a 0x2dc08385e28067 0x13ac08d84f880a7 0x4140774055835a)))))) (q (q (q (q (q (w 0x14c019807b8212 0x14e0298033033a 0x1ee019807b0339 0x20e0e081790385) (w 0x37a05bc0330429 0x9a05bc0b7020e 0x9e03e807f02f6 0x1f601980b70251)) (q (w 0x22019c03300a9 0x1134083873f00a6 0x9a019c033020e 0x41c1ab8619058a) (w 0x17c05f839b00a6 0xcc03e82f9020e 0x5c19d402780f6 0x146a00bc60b051a))) (q (q (w 0x78c28d403380c2 0x15609780de80a7 0xcc203dc08d0a35 0xb8c1c582df0512) (w 0x60c37a816c80fb 0xdea03fc00b0d66 0x1104257823501ee 0x11f424884890466)) (q (w 0x154c14f8451057a 0x3b205bc0a5006e 0x114412c847d0322 0x14ac0ce8553016e) (w 0x12fa052c50b014a 0x2c29440b78916 0x1fcc4208822817f 0x2c0ea80188193)))) (q (q (q (w 0x31e063821e8033 0xc340698297041d 0x14f42908347015a 0x3b6056845a81bf) (w 0x1444086830f0a1d 0x2b442340f18a0e 0x2a4041873881ef 0x7e4022408382c6)) (q (w 0x426025851c820b 0x30617b80c10449 0xb8c24f881b05b1 0x11ec2b184550566) (w 0x43618680d30ae2 0x158a08ac34901ed 0x14617182fb00a2 0xbfc15780a902a5))) (q (q (w 0xa540b185b70526 0x2418586c68153 0xacc026801b08f6 0x1442c882df002a) (w 0x34c07980a90a36 0x15140238343052a 0x73c29e40158182 0x154406980150037)) (q (w 0x2a60268150802b 0x154408dc04b0a51 0x159200ac01501a6 0x11c3a086c30686) (w 0x14cc0898014823f 0x20c1bc85c2802b 0xe40128792825f 0x1841f385c2804b))))) (q (q (q (q (w 0x4ba01cc781018e 0x133c04140c780c2 0x39c23e804d08a2 0x14f2097c0d304d2) (w 0x4f61a18349008e 0x74c277814d861e 0x8a40124151825e 0x211a012c16302a2)) (q (w 0x20c29e80a1069e 0x146c0128061018e 0x542a8854f07ee 0x74c11c812e804b) (w 0x146c01c855109ea 0x54012854f07ee 0x15c40278552804b 0x10fc18a84cd08b2))) (q (q (w 0x2a4073404f83f2 0x13c11585970b36 0x74c05a825904ae 0x13e0fc80d30746) (w 0x3dc017880d01bd 0x7e42a1853d061a 0x8bc29440a98a4e 0x7e41308044818f)) (q (w 0x2aa06fc52701a6 0x37a055c047052a 0x41429440c7818e 0x44c01280d3018e) (w 0x34c1908108804b 0x37e0128320818f 0xacc0ce878101dd 0x6fc1fb841d0a36)))) (q (q (q (w 0x9c29e80df0a52 0x34c298852f018e 0x5600a80f3004a 0x96294822f023d) (w 0x31e0b180f90011 0x2ba05dc0bb0001 0xc3a057c46908e6 0x2ec00d40df8aae)) (q (w 0xfe428d811b01a6 0x154400a854b01a6 0xadc16a401b8a8a 0x13429e80a105b6) (w 0x114441681f50aa6 0x5c38440bb81e6 0x8640cd853d0686 0x5e17b83fb0176))) (q (q (w 0x6140a7870d0281 0x11cc0678251009a 0x8e4132847d08a2 0x5c1a08503019a) (w 0x3cc2a583f90a36 0x6c1fd8551002a 0x5e29980150606 0x4c295401b8226)) (q (w 0x78c38e81b70102 0x9bc17d851b00c2 0x14c4296819f07f2 0x5400b81070036) (w 0x5e1ad86b48027 0x10a00dc243075d 0x211a021c04706aa 0x3cc0058521025a))))))) (q (q (q (q (q (q (w 0x4542a640818712 0x3dc1a480a88177 0x14f404080bb07ee 0x1532054c3890016) (w 0xba05dc0d30096 0x33e1fb863f0616 0x18242c88061054d 0x11142a940e7808e)) (q (w 0x55410b846f01df 0xf9c395877b0e92 0x33c050869501ce 0x7e405d83f70a36) (w 0x11c0398529073a 0xe241d1800b0152 0x206040853c8153 0x2041c4853b01ed))) (q (q (w 0xf6c16e40818a7a 0x1c0bb807104fe 0x18fc04f81190632 0xa54023800b0ad6) (w 0x166c1188550800f 0x3cc00380a101a6 0x2a4005852903f2 0xda431f40078102)) (q (w 0x3aa038c0470b9e 0x1c0f080710142 0x20429480a90712 0x6cc12940078016) (w 0x2c05d852480e3 0x1512040c51b07ee 0xa7c1a183730c02 0x2fc056830d01ee)))) (q (q (q (w 0x150a040c0070102 0x14f405580d30096 0x1c05f80810097 0xaf418b80b68103) (w 0xdc14f829d073e 0xc3407b8125005e 0x7e4017c0ad01a6 0x6ac1d1804b0153)) (q (w 0x1e00380bf0102 0x7e40d5802f0a79 0x15140698562805f 0xd0c367804d05c6) (w 0xa5402b80c50086 0xe8c05f802f008e 0x2fa017c007041a 0x8340d583a30152))) (q (q (w 0x1c01780990a7a 0x131c4148528805f 0x14f4096855308a6 0xe7404580f30016) (w 0xf0c00580910d4e 0x1e003802f0742 0x41c13d81df05ad 0x12e425086e6805f)) (q (w 0x3cc01782290a76 0x7e4013853d015a 0x834003800b0a52 0x9140be81528097) (w 0x98c025802f048e 0x12e106800701e6 0x52a040c06104e9 0xa40b781ff0326))))) (q (q (q (q (w 0x1f6c2fd825305a6 0x11c422385af01f6 0x1b9c251849d08b2 0x14f4056834305e6) (w 0x34c29481f9004e 0xa419981388053 0x8340d5804b0102 0x1c005810701e6)) (q (w 0x11d403880fa8053 0x12e237846b088a 0x6c40da84a704e5 0x12c3ed80ed0452) (w 0x9c29e80ad020e 0x34c005852903f2 0x1c014851b03de 0x1c43f2800680e3))) (q (q (w 0xef4018850080e3 0x54c1b0881304be 0x93406681850e56 0x11ac26d84750bf6) (w 0x8a412a87db044e 0x78401782790c56 0x41c07981f900e2 0x14f40058529015a)) (q (w 0xbe0148007004e 0xd0c1b980d30481 0x41c17b85830732 0x14a4013853d015a) (w 0xa400380318016 0x7bc1644007805e 0xb8438d87168053 0x1c60038302805f)))) (q (q (q (w 0x20617d80610401 0x1c40f080a30445 0x2a6005852901a6 0x114c10b84751039) (w 0x34c05180f50096 0xa64054851b03f2 0x1c00580a90a36 0x78404082d68097)) (q (w 0x130a051c00b01e6 0x3cc051851b07f2 0x1e0258071000e 0x7843e9871f0775) (w 0x28e0e882f70016 0x1c40258031000d 0x18ac0b98152800f 0x77c0e0811701ca))) (q (q (w 0x22018c1ab00c2 0x144a025c08d00c6 0x4443d64061800e 0x174c0dd845f0702) (w 0x3743da801f0ede 0xc4031804b0206 0x14542c2806f011a 0xf8c30440718016)) (q (w 0xf94334407380e6 0x2c03980c300d2 0x1a60378103011a 0x19fc15d818d0341) (w 0x54c31587fb01ba 0x2340a180690846 0x1a6106858500de 0x1dbc081407180e2)))))) (q (q (q (q (q (w 0x2c037804b03c2 0xbf2039c07103b6 0x1bc0f081430162 0x1b5439d8008811b) (w 0xd439640a9852a 0x1b1407f83630112 0x1d9c226800901aa 0xd629d802d06e6)) (q (w 0x16c0a984210bd9 0xf0c11d83610fb2 0xe8c1fd80350846 0x184054853d0152) (w 0x18403880730a8a 0x11c4223881e806b 0x224256841c8113 0xb8406582b303f2))) (q (q (w 0x7c29e80a10202 0xd403c85e300d6 0x1c4039808d0a36 0xd6005852900c2) (w 0x1c61a180470aad 0xfd42a58737008d 0x12cc252816a80e7 0x1cc29e853b0552)) (q (w 0x1d9c1fb851b00de 0x10a039c54f0a06 0xd2c0164043818a 0x1bc2a580430a7a) (w 0x1d9c1fb83f50a36 0x4c409a80730a9e 0x1ce2a2803500c2 0x8c421783a70e8d)))) (q (q (q (w 0x12ec238854b0aa2 0xe32044c4b50ab6 0x4c441880890ece 0x7ea054c03500c2) (w 0x1fc058c1db00de 0x1cc1a188350262 0x1fe054803500c2 0xe8403c816d0161)) (q (w 0x18409880730016 0xc12054c0a9006a 0x1d9c1c684b30936 0x4c403f80a90a7a) (w 0x10203fc03500c2 0xc2c07e404183c2 0xe741f184190c12 0x12cc262804102ee))) (q (q (w 0x1c403c8767071a 0xe8c098800b052a 0x1d9c1d181f9084a 0x18401a813100fe) (w 0x3240a9404180e6 0x81c337827103ce 0x22c35383e307b2 0x1041e180910846)) (q (w 0x1cc03f80350016 0x135c2c240358a8a 0x97419240418096 0x1dbc22f8049050e) (w 0x16e402082910bc6 0xc4025801900c6 0x6628a81370016 0x1ac0a983f30011))))) (q (q (q (q (w 0x194415081eb070e 0x1b6403286750732 0xbdc02c85830592 0x722014c1370052) (w 0xc635287c70b12 0x1e00380a30a19 0x16617b823b1011 0x1e00381370406)) (q (w 0x5a2034c13700d1 0x63428d406b8356 0x1ce0c4851a80e3 0x146a03cc1610a35) (w 0x6f428d407f82ca 0x28e0b1851a8123 0x146a02ec05d0a35 0x1bc28d406780ce))) (q (q (w 0x2a633f851a80df 0x1d0a058c5550a35 0x1cd428d40b78356 0x30e3c0851a8177) (w 0x146a062c7b30a35 0xa8c28d40c98b56 0x33e407851a819b 0x7c206ac70f0a35)) (q (w 0x10b428d40e58356 0x3ae2ea851a81cf 0x146a076c5850a35 0x1dc28d40f38fda) (w 0x3d63ae851a80ef 0x146a07bc1a10a35 0xa4c28d40f98612 0x18e031851a81f7)))) (q (q (q (w 0x146a07ec13f0a35 0x1b428d41018b72 0x236046851a80db 0x146a040c0810a35) (w 0x20c28d401b8036 0x31e063851a8107 0x146a025c04b0a35 0xbc28d41058db6)) (q (w 0xe601c851a805f 0x146a057c0af0a35 0x10428d4109825e 0x446013853c8083) (w 0x7400f84c1089d 0xd401d8544803b 0xd61ce8828803f 0x6400fc01f017d))) (q (q (w 0x64034801e8033 0xa400f401980c2 0x4ea014c0610032 0xf1410385ff051e) (w 0x1d5410e806b0c1a 0x2c05582f7011a 0x64014801f026e 0x1e8c003400b80c2)) (q (w 0x1e00f80190016 0x2e00380130a25 0x151a00cc007033d 0x8bc0ac826d01be) (w 0xa60958158803f 0x18605080cb0191 0x62034c007046d 0xa400c401f803e)))))))))) (q (q (q (w 0x14ca00cc2e9003e 0xb94247401f800e 0x13d420d8391085e 0x134c02a81991062) (w 0xd0412c82570966 0x32406580d9015e 0x8bc10880070bbe 0x362014c1f900de)) (q (w 0x140c2e2810f00c2 0x1f40084055845e 0x14ec04480a7091a 0x1bc11780290a7a) (w 0x2c031801f0a96 0x462a2884d0422 0x8432340298076 0x3ac40880d705f6))) (w 0xbac10a805300ba 0x14fc1fc852b020e 0x2c00380110052 0x8c5510032)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035928528602734689),(3,193),(5,2031774),(7,103375185313602399407587400),(8,136354878718007),(9,16644571167),(10,136354945564703),(11,136905372655817),(13,136901479964718),(14,83022658461742),(15,64),(17,16711606407),(18,8523413693779313369153),(19,1761313),(21,172627352502283),(22,3763572690784044638240),(23,8486412101098090381358),(24,1085491219684130973),(25,9731956782),(26,203424885563447),(27,369335853522346006),(28,74962256293717610679377966),(29,794657),(30,1040449722094108817),(32,8486322017010176983086),(33,136904701567118),(34,2066283061724913590298),(35,15503917271),(37,8486322017010176802862),(39,571964570093691050751491825681),(40,596750268888692849783288881178),(41,132503030603822),(42,48060557258803799805771808),(43,136904701567180),(44,1121528813467648160),(45,9187518994584179703895),(46,87420906364974),(49,1035927980524789806),(50,13959946379),(51,9597706286),(52,15435563055),(54,123707340152878),(55,10671480878),(56,11476754478),(57,11611234350),(58,594269253125999617384846196764),(59,453139555655469755976649883694),(60,100616522227758),(61,87971601735726),(63,127004801294382),(64,1085467577566765102),(65,1040432129304018990),(66,1117019163707097185),(69,136905372786903),(71,824246153520504977),(72,96768433111086),(75,116010826260627),(76,136904701649111),(77,13959880839),(78,66497856869814173953056908),(79,127008022642834),(81,127005875298350),(82,554655171868795386046033051720),(84,91270136553518),(85,15503990999),(88,13758505006),(89,972895731307700371),(90,2398346975799675191322),(91,8486326515111373619247),(93,118208171401262),(94,100615985487918),(96,132506655138007),(97,123708615303214),(98,9799065646),(99,8523224524999825080366),(100,87421510402094),(102,70428415458689844096581678),(103,93469629538350),(104,1277979),(106,111612242542638),(108,4464404832802530656282),(109,136904298463389),(112,1013397337870090382),(113,8302007727251003113627),(114,7084346955458032042031),(115,1085466477518241838),(116,1008927826995937430),(118,87971601793070),(119,235847391895574),(120,5030631850959625915637973905571870),(121,96768432889902),(122,720663362090917934),(123,7453281836382400274478),(124,1040449722094108718),(125,13288693806),(126,9187564043223428407342),(128,1013422626838929454),(130,127007150104622),(132,571983608904422013840878993439),(133,8486326530504804843567),(134,3579064714897765163022),(135,2398328961400091942934),(136,704545),(145,557138307347426673832609693840),(148,123158188392481),(158,127001713975385),(162,123709018079374),(166,69819930703770761120120864),(171,767611684168065468537604784168),(186,4464548958986394001425),(195,1121520015159574561),(197,16108011567),(202,98967926169768),(206,123158188507169),(209,1013397887760171153),(211,1121528812326723753),(214,85771571175457),(220,8707899145067970306094),(227,1747432393037717551),(235,1116979573369020446),(236,132503030833198),(254,1040449722094108811),(265,1085494517279367214),(266,123158188490785),(268,124528251687765581784162336),(269,116010759012502),(285,136905372647629),(287,87421510402183),(301,1441187618644819997),(304,136352328237113),(318,972895731307503763),(344,441400595996663846),(356,132506252083360),(358,123157584338977),(362,1013428127350218902),(365,132506252296334),(374,86871082803233),(378,136905372827849),(385,1966310),(386,188022998622263),(400,1499200),(411,11806461178467179749408),(415,1121523862846480534),(416,12886179901),(431,136904298930380),(435,100617126207534),(437,1121515068766748853),(511,1121528813869990061),(516,114362498146350),(536,136904768725208),(541,1035945575596540038),(542,222652312666118),(552,3383583),(558,3187043),(564,3383607),(569,3383611),(577,3547457),(578,3187015),(585,1950089428668399638),(586,436896997979717654),(588,1747449987371507729),(589,3383639),(603,188570002710550),(606,127008022642771),(610,3383667),(616,596758433233301074223644999712),(618,103916131229846),(619,10470252679),(652,136352328261805),(669,136354475982937),(685,3449209),(691,824246703410618502),(698,968374535870169230),(699,11437526296992653131814),(717,16926990841650492131721238),(724,1966127),(733,126458870366255),(750,968361341193633926),(751,118208171532426),(758,16174973137),(759,96718529974000387191210001),(765,172627352543258),(768,132506252443864),(769,1040455769877454919),(774,9150598488137800417440),(775,188024609234966),(777,100616052662407),(797,1121520016703504534),(799,127008023134358),(803,114362498146449),(804,396364598112149518),(853,127005875232903),(855,136903762043084),(858,136905372664009),(871,13960323270),(884,188022394642502),(886,132506252296263),(891,136904768422068),(900,1013428677374443677),(931,170428060852262),(941,1035947225669755014),(943,128106460790951),(949,14832705692),(950,15033663581),(953,129757808771242),(977,136905372786913),(1005,170428060852246),(1009,10604478491),(1012,11585897383967259476012),(1028,1121520016233693344),(1032,96768164479022),(1036,1040432130646196270),(1043,113643491624268673533354039),(1046,157240766234638),(1050,14362091609),(1062,1884207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360721,get4 s2360721 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360721 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x66164805305d9 0x4cc070801d0095 0x760c5806f0422 0x8617b806f0289) (w 0xc0c00f80550266 0xa642680110016 0x44108801d0081 0x760058029020e)) (q (w 0x74010c1070041 0x76008800b0052 0x1a400e40418316 0x761fc801c8097) (w 0x51402f812709e1 0x2c025801d05ee 0x440208029020e 0x4cc06d40118aa2))) (q (q (w 0xa6003819c803b 0xba020c1a30359 0xbe15d806700e2 0xbbc15b81b90815) (w 0x8b4022404b87da 0x1c299851301a6 0x29c249404583f2 0x15618284a3045a)) (q (w 0x1c030c5330a8a 0x9f4143406983f2 0x2ec00b86af0012 0x1a6034853c80d7) (w 0x844031804b00d6 0x213402280110606 0x4a40298080808b 0x16ec01d804480a7)))) (q (q (q (w 0x844181804500a6 0x2b4077403b800e 0x1f8c2fd851308ee 0x14f4050863a808b) (w 0x8a40fc80450b36 0x34c193831b086a 0x144c38482870682 0x41c1af86010d6a)) (q (w 0xec17b804b1012 0x11600380110606 0x14e04d84d7047d 0x1dac029806b0535) (w 0xbc022801d0812 0xd7c30082f70422 0xc0c01d80110096 0x9c02c4011909a))) (q (q (w 0x3c4285402f820e 0x2ec2ee80f88077 0xa541a180fb0076 0x541088069008e) (w 0x4201dc0070022 0x144a022c03b0156 0x560038011002a 0x41403f83e9019d)) (q (w 0x183a029c07b0012 0x3d40294059896e 0x29c02c40638266 0x1404053810e80b3) (w 0x14cc116806300b2 0xec0038011002a 0x3ca01dc0450a7a 0xfc03880a901ee))))) (q (q (q (q (w 0x4400a80ed00a6 0x1fa201dc03b020e 0x118423281570292 0x84c306403f887a) (w 0x9c08382ed060e 0xa5407d85de804f 0x7e402a404581f2 0x116022853d0a8a)) (q (w 0xac0068087007d 0x11a423987470fb6 0x3619b80d908fa 0x7c00a80450021) (w 0x14f402c85508057 0x844099803104c2 0x14cc117800c8063 0x7e400883a30682))) (q (q (w 0xec00a802b0062 0xac0108551000e 0x16a4006c03b002a 0x209c0aa86028043) (w 0x156c2bb832d006a 0x11fc234849b098a 0x6bc158402b88fa 0x95c0e3845d073e)) (q (w 0xc34015833704d2 0xae11781f90746 0x19420c85df0979 0x5d423e82e3098a) (w 0xbec32340318bde 0xe742a2803109ea 0x7e41088295004a 0x151429d802a804b)))) (q (q (q (w 0x5400880250a7a 0x7c0108551001a 0x14f41178058801b 0x3400f80110156) (w 0x164088400d8aa2 0x342a88533045e 0xc3401b400d800e 0x14f200ac513015a)) (q (w 0x340fc805700c2 0x13d2010c011000e 0x144c299854f009e 0x342138011000e) (w 0x1a2012c0210162 0x34012806f0086 0x1c05881290022 0x1a2010c5a90042))) (q (q (w 0x44010800d0116 0x9606184f48043 0x144c00a804f0566 0x26429e84270a9e) (w 0x7c008800d0042 0x74c06a8024802b 0x153c06880b5038a 0x1bc00e83410a66)) (q (w 0x340108007002a 0x1c0c340158b52 0x2a43af8430804b 0xd7c06e839701f6) (w 0x40403d80ed003a 0x13fc09084f28057 0xac00e83f70346 0x5408380250a66)))))) (q (q (q (q (q (w 0x8440068021000e 0x8400680110f46 0x4602e8128801b 0x1e41b38077019d) (w 0x532001c003000a 0x1444283850b03ae 0xc0c00380130a1e 0x560068528800b)) (q (w 0x54010c0bd0105 0x16181800500de 0x1c40ca823d018d 0x28c00d88191022) (w 0x2440e281088057 0xc84051815300e6 0x31c114823d0a26 0x6c011802b00ce))) (q (q (w 0xc60028303002a 0x1bc00a80230055 0x1600283030062 0x44018c0bd0205) (w 0x41c0038011833a 0x1600680050a52 0xc201ac1070021 0x74c03a403180de)) (q (w 0x1c12d826909ea 0x11f4228882c806f 0x19c0638229006e 0x2c015804d0066) (w 0x14f403683210712 0xc0c00a80050156 0x8603780208057 0xae00a83030056)))) (q (q (q (w 0xc40c3803905d9 0xc840838005000e 0xc0c006802b0a52 0x1abc1b58286800b) (w 0x2cc143402b802e 0xa1a00bc0170d5e 0xbd421984370646 0x10ec1f483dd019a)) (q (w 0x8c073823d0056 0x5c062402b8096 0x43201bc015000a 0xdc29e85130696) (w 0x6c015804d0096 0xe600280150016 0x19241a683450149 0x142c01b853d061a))) (q (q (w 0x13402580070072 0x54005801b0056 0x1ad40914037800a 0xdc17b835f1012) (w 0x12c00d802b0066 0x5400280070016 0x5404285448067 0x5401980bd0006)) (q (w 0xa6c14180e28007 0x102415b82d50eb6 0xc17b806d05b6 0x5400280bd0192) (w 0xaa001c03300de 0xcc03780030036 0x2a001c015000a 0x8600180150042))))) (q (q (q (q (w 0x6c0a981d907fd 0xc002802101fa 0x42854003802a 0x14442838019059a) (w 0x14a400281070062 0x1c009800d0006 0xd401880268003 0x1c0008321020e)) (q (w 0x340018529000a 0x41c01780108003 0x14a40008005000e 0x2da000c00d0006) (w 0x2e42ba810b0126 0x1642680008007 0x272008c5a90001 0x1464125804909aa))) (q (q (w 0x3fc36780e9028e 0x25c04a85ed02be 0x7f401e809f0436 0x11c05c863f0632) (w 0x2c0028007052a 0xbec0ba84f48027 0x3a00cc00105c6 0x126423e84850936)) (q (w 0x8e40ba826905ce 0x2404784f50396 0xdd43b6801900ca 0xe8c000802d061a) (w 0x4c29e800b0d56 0x5400f8005027a 0x262a885450022 0x126c1ee86ed0dd1)))) (q (q (q (w 0x8e41a7821909a2 0xbdc060853d0a66 0x1400480070022 0x184c2b340098aa2) (w 0x184c2b38214801f 0x4741904013820e 0x2c083800f0a06 0x2600680090a52)) (q (w 0x34c41a805100b5 0x14f41fd80010a8a 0x22c11d80090116 0x144c0048011000a) (w 0x243d180048017 0xa4005c0110016 0x2e004800b004a 0x69c20580e50ee5))) (q (q (w 0x5c15b83ed05de 0x2e400180b700be 0x8c00080070116 0x1bda001c0090016) (w 0x120c19f82690452 0x13d425d80a10396 0xb8c17d8391092a 0xf0c1fd883500b6)) (q (w 0x400f80050476 0x4400a80030a7a 0x143d185450012 0x102000c0110012) (w 0x4c1908107003a 0x2c000800d0a52 0x70012 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h76 h95 h97 h103 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u29 := (R (R (R Z4064 u62 62) u93 93) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u57 := (R (R (R Z4166 u62 62) u121 121) u126 126)
  have good : Claims4 f s2360721 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1316 82),(R u55 Z2869 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,(R u98 Z1735 98),Z3618,Z404⟩,⟨(R (R Z774 u95 95) u111 111),Z2053,Z3959,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),(R (R Z2376 u109 109) u126 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1389 u95 95) u123 123),Z3007,(R u65 Z130 65)⟩,⟨Z512,(R u98 Z1827 98),Z3722,Z512⟩,⟨Z791,(R u98 Z2154 98),Z4041,Z791⟩,⟨(R u82 Z1115 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1427,Z3328,(R u65 Z239 65)⟩,⟨(R Z561 u76 76),(R u98 Z1936 98),Z3784,(R Z561 u76 76)⟩,⟨(R Z824 u76 76),(R (R Z2222 u111 111) u123 123),Z4137,(R Z824 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2656,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1551 u93 93) u126 126),Z3505,(R u103 Z336 103)⟩,⟨Z671,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3875,Z671⟩,⟨Z960,(R Z2271 u76 76),Z960,Z960⟩,⟨Z1217,(R u117 Z2736 117),Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1325 82),(R (R Z2907 u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z434 65),Z1746,Z3633,(R u65 Z434 65)⟩,⟨(R u12 Z778 12),Z2063,Z3970,(R u12 Z778 12)⟩,⟨(R u117 Z1053 117),Z2435,(R u117 Z1053 117),(R u117 Z1053 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1394,Z3087,(R u1 Z207 1)⟩,⟨Z524,(R u98 Z1837 98),Z3737,Z524⟩,⟨(R u12 Z795 12),Z2166,(R (R Z4049 u62 62) u126 126),(R u12 Z795 12)⟩,⟨Z1126,(R Z2618 u59 59),Z1126,Z1126⟩⟩,⟨⟨(R Z296 u66 66),(R Z1444 u76 76),Z3352,(R Z296 u66 66)⟩,⟨(R u12 Z591 12),(R u98 Z1943 98),Z3837,(R u12 Z591 12)⟩,⟨(R u18 Z890 18),Z2229,Z4156,(R u18 Z890 18)⟩,⟨Z1187,Z2681,Z1187,Z1187⟩⟩,⟨⟨Z343,(R (R Z1631 u31 31) u64 64),Z3572,Z343⟩,⟨Z719,Z2031,Z3900,Z719⟩,⟨(R Z964 u81 81),(R Z2275 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1225,(R u125 (R u117 Z2746 117) 125),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1341,(R u57 Z2922 57),(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u103 Z1779 103),Z3641,(R u65 Z447 65)⟩,⟨(R u12 Z782 12),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3979,(R u12 Z782 12)⟩,⟨(R u18 Z1077 18),(R (R Z2460 u47 47) u64 64),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u12 Z1404 12),(R (R Z3118 u123 123) u128 128),(R u65 Z221 65)⟩,⟨Z551,(R u98 Z1841 98),Z3756,Z551⟩,⟨Z806,(R (R Z2195 u47 47) u59 59),Z4077,Z806⟩,⟨(R u55 Z1142 55),Z2636,(R u55 Z1142 55),(R u55 Z1142 55)⟩⟩,⟨⟨Z308,(R (R (R u29 Z1471 29) u31 31) u61 61),Z3460,Z308⟩,⟨(R u45 (R u29 Z628 29) 45),(R u98 Z1950 98),Z3854,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u82 Z910 82),(R u12 Z2242 12),(R (R Z4167 u62 62) u126 126),(R u82 Z910 82)⟩,⟨Z1196,(R Z2695 u114 114),Z1196,Z1196⟩⟩,⟨⟨Z347,Z1649,Z3579,Z347⟩,⟨Z723,(R u103 Z2041 103),Z3912,Z723⟩,⟨(R u82 Z997 82),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1229,Z2795,Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1370,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z126 65)⟩,⟨Z459,(R u103 Z1791 103),Z3691,Z459⟩,⟨Z787,(R u98 Z2145 98),Z4030,Z787⟩,⟨(R u82 Z1108 82),(R (R Z2485 u111 111) u128 128),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u12 Z1413 12),Z3317,(R u65 Z232 65)⟩,⟨Z557,(R u117 Z1888 117),Z3763,Z557⟩,⟨Z817,Z2211,Z4120,Z817⟩,⟨Z1158,(R (R Z2645 u119 119) u123 123),Z1158,Z1158⟩⟩,⟨⟨Z331,(R u29 Z1502 29),Z3467,Z331⟩,⟨(R (R Z667 u93 93) u109 109),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3863,(R (R Z667 u93 93) u109 109)⟩,⟨Z948,Z2255,Z948,Z948⟩,⟨Z1212,(R u125 (R u117 Z2731 117) 125),Z1212,Z1212⟩⟩,⟨⟨Z399,(R (R Z1656 u95 95) u128 128),Z3596,Z399⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z2046 103),Z3946,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R u45 Z2333 45),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u63 (R u55 Z2824 55) 63),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),Z2901,(R u65 Z24 65)⟩,⟨Z405,(R u98 Z1736 98),Z3619,Z405⟩,⟨(R (R Z775 u95 95) u111 111),Z2054,(R (R Z3960 u62 62) u126 126),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R (R Z2378 u109 109) u126 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨Z139,(R (R Z1390 u95 95) u123 123),(R (R (R Z3013 u114 114) u121 121) u126 126),Z139⟩,⟨(R u12 Z518 12),(R u98 Z1828 98),Z3724,(R u12 Z518 12)⟩,⟨Z792,(R u98 Z2157 98),Z4044,Z792⟩,⟨(R u82 Z1119 82),Z2594,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z276,Z1429,Z3333,Z276⟩,⟨(R Z562 u76 76),(R u98 Z1937 98),Z3823,(R Z562 u76 76)⟩,⟨(R Z825 u76 76),Z2223,Z4139,(R Z825 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2678,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1606,Z3521,Z340⟩,⟨Z701,Z2011,Z3881,Z701⟩,⟨Z961,(R Z2272 u76 76),Z961,Z961⟩,⟨Z1218,(R u125 (R u117 Z2743 117) 125),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1328 82),(R (R Z2909 u119 119) u128 128),(R u1 Z99 1)⟩,⟨(R u65 Z437 65),(R (R Z1769 u33 33) u39 39),Z3635,(R u65 Z437 65)⟩,⟨Z779,Z2064,Z3972,Z779⟩,⟨(R u117 Z1059 117),Z2446,(R u117 Z1059 117),(R u117 Z1059 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1399,(R (R Z3092 u59 59) u64 64),(R u1 Z211 1)⟩,⟨Z529,(R u98 Z1838 98),Z3739,Z529⟩,⟨(R u12 Z796 12),Z2170,Z4070,(R u12 Z796 12)⟩,⟨Z1129,Z2623,Z1129,Z1129⟩⟩,⟨⟨(R Z298 u66 66),(R Z1446 u76 76),Z3417,(R Z298 u66 66)⟩,⟨Z618,(R u98 Z1944 98),Z3840,Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u12 Z2230 12),(R (R Z4157 u62 62) u126 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,Z2682,Z1190,Z1190⟩⟩,⟨⟨(R u103 Z344 103),Z1643,Z3574,(R u103 Z344 103)⟩,⟨Z720,(R Z2034 u39 39),Z3903,Z720⟩,⟨(R Z966 u81 81),(R (R (R u45 Z2297 45) u47 47) u61 61),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1226,(R (R u117 Z2749 117) u119 119),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1363 u31 31) u59 59),(R u57 Z2932 57),(R u65 Z117 65)⟩,⟨(R u65 Z449 65),Z1780,Z3642,(R u65 Z449 65)⟩,⟨(R u12 Z783 12),(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3980 u62 62) u126 126),(R u12 Z783 12)⟩,⟨(R u18 Z1081 18),Z2479,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u12 Z1406 12),(R (R Z3119 u123 123) u128 128),(R u65 Z225 65)⟩,⟨Z554,Z1852,Z3758,Z554⟩,⟨Z807,(R (R Z2196 u47 47) u59 59),(R (R Z4078 u62 62) u126 126),Z807⟩,⟨(R u55 Z1145 55),(R (R Z2641 u119 119) u123 123),(R u55 Z1145 55),(R u55 Z1145 55)⟩⟩,⟨⟨Z328,(R (R (R u29 Z1473 29) u31 31) u61 61),Z3462,Z328⟩,⟨(R u45 (R u29 Z634 29) 45),Z1955,Z3858,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2250,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,(R Z2696 u114 114),Z1202,Z1202⟩⟩,⟨⟨Z387,(R Z1653 u95 95),Z3589,Z387⟩,⟨Z724,(R u103 Z2042 103),Z3914,Z724⟩,⟨(R u82 Z998 82),Z2329,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1231,(R (R Z2805 u114 114) u126 126),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1375,(R u57 Z2968 57),(R u65 Z127 65)⟩,⟨(R Z484 u2 2),(R Z1796 u97 97),Z3716,(R Z484 u2 2)⟩,⟨(R u12 Z788 12),(R u98 Z2148 98),(R (R Z4033 u62 62) u126 126),(R u12 Z788 12)⟩,⟨(R u82 Z1109 82),(R (R Z2486 u111 111) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1421,Z3318,(R u65 Z233 65)⟩,⟨Z558,(R u117 (R u103 Z1894 103) 117),Z3764,Z558⟩,⟨Z818,(R (R Z2217 u111 111) u123 123),Z4122,Z818⟩,⟨Z1161,(R (R Z2646 u119 119) u123 123),Z1161,Z1161⟩⟩,⟨⟨(R u103 Z333 103),(R u29 Z1503 29),Z3488,(R u103 Z333 103)⟩,⟨(R (R Z668 u93 93) u109 109),(R (R u103 Z2007 103) u119 119),Z3864,(R (R Z668 u93 93) u109 109)⟩,⟨Z950,Z2257,Z950,Z950⟩,⟨Z1213,(R u117 Z2732 117),Z1213,Z1213⟩⟩,⟨⟨Z400,(R (R Z1657 u95 95) u128 128),Z3613,Z400⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z2047 103),Z3952,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),(R Z2355 u62 62),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1264,Z2859,Z1264,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1322 82),Z2904,(R u65 Z25 65)⟩,⟨Z406,(R u98 Z1739 98),Z3620,Z406⟩,⟨(R (R Z776 u95 95) u111 111),Z2056,Z3964,(R (R Z776 u95 95) u111 111)⟩,⟨Z1023,(R (R Z2379 u109 109) u126 126),Z1023,Z1023⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1392 u95 95) u123 123),(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z164 u2 2)⟩,⟨(R u12 Z519 12),(R u98 Z1829 98),Z3733,(R u12 Z519 12)⟩,⟨Z793,(R u98 Z2158 98),Z4046,Z793⟩,⟨(R u82 Z1120 82),(R u55 Z2595 55),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z277,Z1433,Z3337,Z277⟩,⟨(R Z563 u76 76),(R u98 Z1938 98),Z3833,(R Z563 u76 76)⟩,⟨(R Z828 u76 76),(R u12 Z2227 12),(R (R Z4140 u62 62) u126 126),(R Z828 u76 76)⟩,⟨Z1182,Z2679,Z1182,Z1182⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z1629 u31 31) u64 64),Z3524,(R u103 Z341 103)⟩,⟨Z705,Z2026,Z3896,Z705⟩,⟨Z962,(R Z2273 u76 76),Z962,Z962⟩,⟨Z1222,(R u125 (R u117 Z2744 117) 125),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),(R (R Z2910 u119 119) u128 128),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R u103 Z1777 103),Z3637,(R u65 Z443 65)⟩,⟨Z780,(R u57 (R u45 Z2076 45) 57),Z3975,Z780⟩,⟨(R u117 Z1065 117),(R (R Z2458 u47 47) u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z212 1),(R u12 Z1400 12),(R (R Z3094 u59 59) u64 64),(R u1 Z212 1)⟩,⟨Z531,(R u98 Z1839 98),Z3741,Z531⟩,⟨Z797,(R (R Z2191 u47 47) u59 59),Z4073,Z797⟩,⟨Z1135,Z2624,Z1135,Z1135⟩⟩,⟨⟨Z300,(R (R (R u29 Z1469 29) u31 31) u61 61),Z3434,Z300⟩,⟨(R u29 Z621 29),(R u98 Z1948 98),Z3841,(R u29 Z621 29)⟩,⟨(R u82 Z906 82),(R u12 Z2232 12),Z4163,(R u82 Z906 82)⟩,⟨Z1191,Z2690,Z1191,Z1191⟩⟩,⟨⟨(R u103 Z345 103),Z1644,Z3575,(R u103 Z345 103)⟩,⟨Z721,(R u103 Z2039 103),Z3907,Z721⟩,⟨(R Z967 u81 81),(R (R (R u45 Z2299 45) u47 47) u61 61),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1227,(R u117 Z2782 117),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1364 u31 31) u59 59),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z118 65)⟩,⟨(R u65 Z450 65),(R u103 Z1789 103),Z3651,(R u65 Z450 65)⟩,⟨(R u12 Z784 12),(R u34 Z2125 34),Z4019,(R u12 Z784 12)⟩,⟨(R u82 Z1103 82),(R (R Z2482 u111 111) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u12 Z1411 12),(R (R Z3120 u123 123) u128 128),(R u65 Z227 65)⟩,⟨Z555,(R (R (R Z1875 u33 33) u39 39) u53 53),Z3760,Z555⟩,⟨Z811,Z2200,Z4115,Z811⟩,⟨(R u55 Z1148 55),(R (R Z2642 u119 119) u123 123),(R u55 Z1148 55),(R u55 Z1148 55)⟩⟩,⟨⟨Z329,Z1500,Z3463,Z329⟩,⟨Z645,(R u103 Z1985 103),Z3860,Z645⟩,⟨Z917,Z2252,Z917,Z917⟩,⟨Z1210,(R Z2697 u114 114),Z1210,Z1210⟩⟩,⟨⟨Z395,(R (R Z1654 u95 95) u128 128),Z3591,Z395⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z2043 103),(R (R Z3917 u62 62) u126 126),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z999 82),(R u45 Z2330 45),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1234,(R u63 (R u55 Z2811 55) 63),Z1234,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1381,(R u57 Z2969 57),(R u65 Z128 65)⟩,⟨Z491,(R u34 Z1801 34),Z3718,Z491⟩,⟨(R u12 Z789 12),(R u98 Z2151 98),Z4035,(R u12 Z789 12)⟩,⟨(R u82 Z1113 82),Z2488,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1424,Z3325,(R u65 Z237 65)⟩,⟨(R Z559 u76 76),(R u34 Z1910 34),Z3765,(R Z559 u76 76)⟩,⟨Z819,(R (R Z2219 u111 111) u123 123),(R (R Z4123 u62 62) u126 126),Z819⟩,⟨(R (R Z1177 u95 95) u119 119),Z2647,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z334,Z1538,Z3491,Z334⟩,⟨(R (R Z669 u93 93) u109 109),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3866,(R (R Z669 u93 93) u109 109)⟩,⟨Z951,Z2261,Z951,Z951⟩,⟨Z1215,(R u125 (R u117 Z2734 117) 125),Z1215,Z1215⟩⟩,⟨⟨Z401,(R u34 Z1719 34),Z3614,Z401⟩,⟨Z755,Z2051,Z3955,Z755⟩,⟨(R u82 Z1009 82),Z2368,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u55 Z2865 55),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),(R (R Z2906 u119 119) u128 128),(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3632,(R u1 Z417 1)⟩,⟨Z777,Z2057,Z3966,Z777⟩,⟨(R (R Z1046 u17 17) u53 53),(R (R Z2380 u109 109) u126 126),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1393 u95 95) u123 123),Z3071,(R (R Z191 u66 66) u76 76)⟩,⟨(R u12 Z522 12),(R u98 Z1836 98),Z3735,(R u12 Z522 12)⟩,⟨(R u12 Z794 12),(R u98 Z2160 98),Z4048,(R u12 Z794 12)⟩,⟨(R u82 Z1121 82),(R u55 Z2601 55),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z293,Z1438,Z3339,Z293⟩,⟨(R u12 Z588 12),(R u98 Z1942 98),Z3835,(R u12 Z588 12)⟩,⟨(R Z829 u76 76),Z2228,Z4154,(R Z829 u76 76)⟩,⟨Z1184,Z2680,Z1184,Z1184⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1630 u31 31) u64 64),Z3525,(R u103 Z342 103)⟩,⟨Z718,Z2029,Z3897,Z718⟩,⟨Z963,(R Z2274 u76 76),Z963,Z963⟩,⟨Z1223,(R u117 Z2745 117),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1332 82),(R Z2911 u128 128),(R u1 Z103 1)⟩,⟨(R u65 Z446 65),(R u103 Z1778 103),Z3639,(R u65 Z446 65)⟩,⟨Z781,Z2094,Z3977,Z781⟩,⟨(R (R Z1070 u81 81) u93 93),(R (R Z2459 u47 47) u64 64),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z213 1),Z1401,(R (R Z3096 u59 59) u64 64),(R u1 Z213 1)⟩,⟨Z550,(R u98 Z1840 98),Z3745,Z550⟩,⟨Z805,(R (R Z2193 u47 47) u59 59),Z4075,Z805⟩,⟨(R u55 Z1136 55),Z2630,(R u55 Z1136 55),(R u55 Z1136 55)⟩⟩,⟨⟨Z302,(R (R (R u29 Z1470 29) u31 31) u61 61),Z3439,Z302⟩,⟨(R u45 Z622 45),(R u98 Z1949 98),Z3849,(R u45 Z622 45)⟩,⟨(R u82 Z907 82),(R u12 Z2233 12),(R (R Z4164 u62 62) u126 126),(R u82 Z907 82)⟩,⟨Z1192,Z2691,Z1192,Z1192⟩⟩,⟨⟨(R u103 Z346 103),Z1646,Z3578,(R u103 Z346 103)⟩,⟨Z722,(R u103 Z2040 103),Z3909,Z722⟩,⟨(R u18 Z972 18),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1228,(R u117 Z2783 117),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1367 u31 31) u59 59),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z125 65)⟩,⟨(R u65 Z452 65),(R u103 Z1790 103),Z3670,(R u65 Z452 65)⟩,⟨Z785,(R u34 Z2128 34),Z4028,Z785⟩,⟨(R u82 Z1107 82),(R (R Z2484 u111 111) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1412,(R (R Z3122 u123 123) u128 128),(R u65 Z231 65)⟩,⟨Z556,(R u117 (R u103 Z1881 103) 117),Z3762,Z556⟩,⟨Z813,Z2205,Z4118,Z813⟩,⟨Z1156,(R Z2643 u119 119),Z1156,Z1156⟩⟩,⟨⟨(R u103 Z330 103),(R u29 Z1501 29),Z3465,(R u103 Z330 103)⟩,⟨Z646,(R u103 Z1991 103),Z3861,Z646⟩,⟨(R Z940 u17 17),Z2254,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1211,(R Z2699 u114 114),Z1211,Z1211⟩⟩,⟨⟨Z398,(R (R Z1655 u95 95) u128 128),Z3595,Z398⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z2045 103),Z3940,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),(R u45 Z2331 45),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1235,(R u63 (R u55 Z2815 55) 63),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1388 u95 95),(R (R Z2991 u50 50) u62 62),(R u65 Z129 65)⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1826 98),Z3719,(R (R Z509 u66 66) u76 76)⟩,⟨(R u12 Z790 12),(R u98 Z2152 98),Z4039,(R u12 Z790 12)⟩,⟨(R u82 Z1114 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1425,Z3327,(R u65 Z238 65)⟩,⟨(R Z560 u76 76),(R u98 Z1932 98),Z3773,(R Z560 u76 76)⟩,⟨Z823,(R (R Z2221 u111 111) u123 123),Z4135,Z823⟩,⟨(R (R Z1179 u95 95) u119 119),Z2655,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z335 103),Z1540,Z3496,(R u103 Z335 103)⟩,⟨(R (R Z670 u93 93) u109 109),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3868,(R (R Z670 u93 93) u109 109)⟩,⟨Z952,Z2266,Z952,Z952⟩,⟨Z1216,(R u125 (R u117 Z2735 117) 125),Z1216,Z1216⟩⟩,⟨⟨Z403,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3616,Z403⟩,⟨(R (R Z773 u95 95) u111 111),Z2052,Z3957,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),Z2370,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),(R u55 Z2866 55),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
