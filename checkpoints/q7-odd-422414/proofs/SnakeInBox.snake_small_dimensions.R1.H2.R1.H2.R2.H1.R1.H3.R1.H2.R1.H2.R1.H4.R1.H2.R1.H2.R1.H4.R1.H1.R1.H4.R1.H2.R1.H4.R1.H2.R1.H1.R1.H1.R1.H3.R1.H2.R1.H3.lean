import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2538984 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524493969) (lf 119311441748119) (lf 3391851)) (node (lf 14161240211) (lf 101717040857256) (lf 1892455) (lf 117658348077086)) (node (lf 17044242358287) (lf 113812943986823) (lf 134156727763122) (lf 17044242358287)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 3309867) (lf 15637749897))) (node (node (lf 13355901063) (lf 102816619602099) (lf 12765570287955625001034) (lf 3375481)) (node (lf 118209782210711) (lf 102816351084699) (lf 7047274537) (lf 126456320278586)) (node (lf 270367) (lf 15638012103) (lf 206715971371064) (lf 270367)) (node (lf 129205167055019) (lf 663569) (lf 3350935) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 12839352759550854397980) (lf 95667175669776)) (node (lf 50031738707979) (lf 12685107357) (lf 129758144512202) (lf 50031738707979)) (node (lf 56628540153895) (lf 120410416455883) (lf 3285391) (lf 56628540153895)) (node (lf 11611234445) (lf 120410953392339) (lf 3244363) (lf 11611234445))) (node (node (lf 936845489248239752) (lf 11437260579116744491030) (lf 6241853521) (lf 1785946)) (node (lf 120409073868947) (lf 1679561) (lf 202317388120112) (lf 120409073868947)) (node (lf 819750800968704134) (lf 7315497035) (lf 3490077) (lf 819750800968704134)) (node (lf 96768768688294) (lf 7852499029) (lf 3473755) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 97318323159184) (lf 118761685926038) (lf 3285391)) (node (lf 1237015) (lf 1531963) (lf 1612345848116068390) (lf 133051511095326)) (node (lf 86441664369572064459407374) (lf 118211393151111) (lf 7852679221) (lf 86441664369572064459407374)) (node (lf 58827026571307) (lf 114363102478534) (lf 3277107) (lf 58827026571307))) (node (node (lf 1138699) (lf 102816619585683) (lf 121510733439131) (lf 3219847)) (node (lf 963870386419851410) (lf 103366643761306) (lf 15638003880) (lf 126457662455886)) (node (lf 88521357631633) (lf 15638143177) (lf 2007229) (lf 88521357631633)) (node (lf 1053937981860438154) (lf 114912791167120) (lf 3522881) (lf 1053937981860438154))) (node (node (lf 25840603750411) (lf 12148170901) (lf 14832803997) (lf 117657408552976)) (node (lf 102815008792731) (lf 516127) (lf 1941613) (lf 102815008792731)) (node (lf 10846928735012546469894) (lf 120410282221707) (lf 3449251) (lf 10846928735012546469894)) (node (lf 15906250925) (lf 133605092909203) (lf 3490127) (lf 15906250925))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 1585318752055656528) (lf 86871887822876)) (node (lf 8043618171440365453450) (lf 1630279) (lf 64329148424243) (lf 8043618171440365453450)) (node (lf 3825541159) (lf 5436448781) (lf 3490079) (lf 3825541159)) (node (lf 1450033) (lf 14832836821) (lf 3375457) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 32439150206995) (lf 5973401685) (lf 3482023)) (node (lf 47830836371463) (lf 32439015923739) (lf 127558852821158) (lf 113261912113206)) (node (lf 10738720922) (lf 1035945575462789254) (lf 16443662517) (lf 10738720922)) (node (lf 58827026554891) (lf 13893189830) (lf 3408183) (lf 58827026554891))) (node (node (lf 2885902347) (lf 837769598330101906) (lf 120960977551514) (lf 3408255)) (node (lf 32437673631771) (lf 4094124077) (lf 1630362445917470794) (lf 128657222615126)) (node (lf 160532187676712) (lf 50033081294923) (lf 16443482301) (lf 160532187676712)) (node (lf 4094009387) (lf 63227757764691) (lf 3227973) (lf 4094009387))) (node (node (lf 43432789794823) (lf 16443220149) (lf 778327) (lf 133050571571216)) (node (lf 102814874558603) (lf 4228243487) (lf 15906726093) (lf 102814874558603)) (node (lf 96218610196615) (lf 129206509461643) (lf 3383707) (lf 96218610196615)) (node (lf 34637770711055) (lf 1089990970819895442) (lf 3359063) (lf 34637770711055))) (node (node (lf 5570256915) (lf 100617260679318) (lf 1859683) (lf 117658213859356)) (node (lf 121506840682651) (lf 47834057990151) (lf 1666395641519685682) (lf 121506840682651)) (node (lf 11879653543) (lf 15906480331) (lf 3227941) (lf 11879653543)) (node (lf 3288719401) (lf 48934106587207) (lf 3539297) (lf 3288719401)))) (node (node (node (lf 10134560903) (lf 63225610002451) (lf 729161) (lf 3424627)) (node (lf 118208171532435) (lf 11584834533905444192282) (lf 1908841) (lf 128655075131446)) (node (lf 2214846493) (lf 5973352521) (lf 7852466233) (lf 2214846493)) (node (lf 129204361732267) (lf 663631) (lf 3359035) (lf 129204361732267))) (node (node (lf 11476885643) (lf 7852171315) (lf 6241869901) (lf 3539327)) (node (lf 50029859659795) (lf 4094009373) (lf 130307900334283) (lf 128658296356966)) (node (lf 12081004712) (lf 58829174300683) (lf 3187075) (lf 12081004712)) (node (lf 7315267629) (lf 63228026183699) (lf 3211591) (lf 7315267629))) (node (node (lf 114910844559501) (lf 30239992635415) (lf 6376087631) (lf 1490998)) (node (lf 120407194820755) (lf 1441185969646010400) (lf 7315726385) (lf 120407194820755)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 3490065) (lf 100617059360903)) (node (lf 11142112669538808283150) (lf 7852433491) (lf 3539287) (lf 11142112669538808283150))) (node (node (lf 10403111059) (lf 466999) (lf 133606435250403) (lf 95668115193886)) (node (lf 8117414155484147122316) (lf 12027736546106405347334) (lf 134706483585203) (lf 8117414155484147122316)) (node (lf 11879653513) (lf 15906480269) (lf 3162407) (lf 11879653513)) (node (lf 401453) (lf 12617996333166656897046) (lf 3359079) (lf 401453))))) (node (node (node (node (lf 1138823) (lf 97318457409704) (lf 118211661586583) (lf 3457387)) (node (lf 14161436819) (lf 12416630964) (lf 57731273482279) (lf 119857371365406)) (node (lf 86441664369572614550798358) (lf 127008023060679) (lf 133605831098546) (lf 86441664369572614550798358)) (node (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 3359023) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 133602945179827) (lf 12765570287955625000986) (lf 3424633)) (node (lf 118209782145159) (lf 846779546229620890) (lf 128108608430249) (lf 128655343566906)) (node (lf 2214830097) (lf 13490512009) (lf 206715166064696) (lf 2214830097)) (node (lf 129204361715851) (lf 114912858316945) (lf 3375425) (lf 129204361715851))) (node (node (lf 17043571204107) (lf 93091568025198314593337364) (lf 14832853205) (lf 100065222246416)) (node (lf 85232590957988797898440714) (lf 516155) (lf 129758144512170) (lf 85232590957988797898440714)) (node (lf 30239724199943) (lf 129206509478091) (lf 3293443) (lf 30239724199943)) (node (lf 15906218155) (lf 133605092925651) (lf 3342667) (lf 15906218155))) (node (node (lf 936845490254913676) (lf 101717107957911) (lf 6241853473) (lf 1884262)) (node (lf 120409073868939) (lf 1745097) (lf 202317387923504) (lf 120409073868939)) (node (lf 1035923583082487942) (lf 5167996941) (lf 3359007) (lf 1035923583082487942)) (node (lf 11812593834) (lf 14564368595) (lf 3490139) (lf 11812593834)))) (node (node (node (lf 1105927) (lf 1466419) (lf 118761685827734) (lf 3375473)) (node (lf 30238650327059) (lf 33539064487979) (lf 1612345298024710182) (lf 100067235512366)) (node (lf 88521357615255) (lf 127007486173319) (lf 7852433461) (lf 88521357615255)) (node (lf 58827831877675) (lf 114363102478534) (lf 3309875) (lf 58827831877675))) (node (node (lf 1812062219) (lf 133603213631667) (lf 120410684874907) (lf 3416479)) (node (lf 963870385950048390) (lf 102816283967642) (lf 1925227) (lf 128656685744206)) (node (lf 10805821596) (lf 15638012041) (lf 1941725) (lf 10805821596)) (node (lf 1053944578930204810) (lf 114912656949392) (lf 3547567) (lf 1053944578930204810))) (node (node (lf 43432789794827) (lf 16443154611) (lf 14832738461) (lf 119856431841296)) (node (lf 120407194837147) (lf 4228341791) (lf 7315742797) (lf 120407194837147)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 3482023) (lf 10847144907794660253702)) (node (lf 1433647) (lf 133605361344659) (lf 3539279) (lf 1433647))) (node (node (lf 3422740499) (lf 101167352135846) (lf 1585318752055656480) (lf 100066027552796)) (node (lf 1286173) (lf 47834058006599) (lf 63228563054643) (lf 1286173)) (node (lf 3825606697) (lf 7315628109) (lf 3522847) (lf 3825606697)) (node (lf 3288719405) (lf 16443449557) (lf 3440993) (lf 3288719405)))) (node (node (node (lf 2617434119) (lf 63225878454323) (lf 5973401673) (lf 3506545)) (node (lf 47832447049751) (lf 94902964506261946789871642) (lf 1044962122311188646) (lf 117659958689846)) (node (lf 10738720918) (lf 1646665) (lf 134706416484532) (lf 10738720918)) (node (lf 58827831861259) (lf 1712209) (lf 3424567) (lf 58827831861259))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 120410617757850) (lf 3441023)) (node (lf 50029859676187) (lf 4094124061) (lf 1630362445917470762) (lf 126458467762266)) (node (lf 1417385) (lf 58829174317131) (lf 134156258083004) (lf 1417385)) (node (lf 7315234859) (lf 63228026216531) (lf 3293509) (lf 7315234859))) (node (node (lf 43433863667727) (lf 1499191) (lf 778319) (lf 1277980)) (node (lf 120407060603019) (lf 4094107697) (lf 15906726061) (lf 120407060603019)) (node (lf 127005338443943) (lf 129207314768011) (lf 3162383) (lf 127005338443943)) (node (lf 11142112670088899674150) (lf 1744981) (lf 3408215) (lf 11142112670088899674150))) (node (node (lf 5570453523) (lf 1515577) (lf 63229100089443) (lf 119857237147676)) (node (lf 121506572230797) (lf 56630151012359) (lf 1666395090623021106) (lf 121506572230797)) (node (lf 12416524455) (lf 14832771277) (lf 3260709) (lf 12416524455)) (node (lf 3288719377) (lf 48934106587159) (lf 3162467) (lf 3288719377)))) (node (node (node (lf 11208302727) (lf 63225878437907) (lf 14564360392) (lf 3309941)) (node (lf 118209782145171) (lf 103916399648939) (lf 860263) (lf 113262180548666)) (node (lf 2214846493) (lf 7047094345) (lf 7047159865) (lf 2214846493)) (node (lf 102815948431499) (lf 5436465169) (lf 3391803) (lf 102815948431499))) (node (node (lf 13624369291) (lf 4094107701) (lf 6241869853) (lf 1179664)) (node (lf 32437673615371) (lf 11658617006051033448476) (lf 130307900334251) (lf 133056342933606)) (node (lf 1368103) (lf 58829979607051) (lf 3195139) (lf 1368103)) (node (lf 7315365933) (lf 12470404365078758055954) (lf 3342663) (lf 7315365933))) (node (node (lf 114910844690577) (lf 11437260579666835947558) (lf 6376087583) (lf 1523770)) (node (lf 102815008776331) (lf 1441185969645944864) (lf 7315529777) (lf 102815008776331)) (node (lf 127005875364007) (lf 1679437) (lf 3162391) (lf 127005875364007)) (node (lf 97318524510375) (lf 6241853525) (lf 3359067) (lf 97318524510375))) (node (node (lf 12013723795) (lf 3825655849) (lf 15705358563) (lf 100066161770526)) (node (lf 8117414157133615890572) (lf 12027736550504451858438) (lf 133605898215603) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 3211559) (lf 15637815465)) (node (lf 401449) (lf 12617996333166656798742) (lf 3424615) (lf 401449))))) (node (node (node (node (lf 1204359) (lf 97318457409680) (lf 118761685926086) (lf 3244397)) (node (lf 46732801122323) (lf 12416630952) (lf 1612345848116297798) (lf 126454441230366)) (node (lf 86441664369572614550798350) (lf 118210990497927) (lf 2007157) (lf 86441664369572614550798350)) (node (lf 1400875) (lf 12322848423588720590862) (lf 3457327) (lf 1400875))) (node (node (lf 891803995751907463) (lf 102816485367955) (lf 12765570287955624935450) (lf 3449251)) (node (lf 819742003734659206) (lf 103366643826858) (lf 15638249672) (lf 117661569302606)) (node (lf 270365) (lf 14564335817) (lf 2007277) (lf 270365)) (node (lf 129205167022219) (lf 114912858284177) (lf 3440961) (lf 129205167022219))) (node (node (lf 25840603766799) (lf 12416622771) (lf 14832853197) (lf 102264245534736)) (node (lf 87421711769747) (lf 516151) (lf 129758144315562) (lf 87421711769747)) (node (lf 56628540203047) (lf 113813212455051) (lf 3326211) (lf 56628540203047)) (node (lf 12685025453) (lf 133604958691475) (lf 3359055) (lf 12685025453))) (node (node (lf 936845490254913672) (lf 101717107859607) (lf 6241787937) (lf 1917034)) (node (lf 6862900449933387776138) (lf 1745101) (lf 202317119488048) (lf 6862900449933387776138)) (node (lf 1035927981128999046) (lf 6241787981) (lf 3440927) (lf 1035927981128999046)) (node (lf 11812593830) (lf 14832804051) (lf 3244381) (lf 11812593830)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 118211594469526) (lf 3441009)) (node (lf 47830836371475) (lf 33539064487963) (lf 127008828350631) (lf 119858445107246)) (node (lf 87971601793174) (lf 127008023044231) (lf 1675403390463148084) (lf 87971601793174)) (node (lf 32438747488267) (lf 13960339658) (lf 3391797) (lf 32438747488267))) (node (node (lf 2885804043) (lf 133602945163411) (lf 120960977617098) (lf 3359103)) (node (lf 963870386419851398) (lf 1548349) (lf 59930565173323) (lf 119861129461846)) (node (lf 10805821584) (lf 8560262142083443769480) (lf 1941693) (lf 10805821584)) (node (lf 1417261) (lf 1728595) (lf 3178821) (lf 1417261))) (node (node (lf 43433863536651) (lf 12685090997) (lf 995415378645057692) (lf 126453501706256)) (node (lf 102814874558611) (lf 4228309039) (lf 7315742765) (lf 102814874558611)) (node (lf 10847144912192706764806) (lf 129207314800843) (lf 3514795) (lf 10847144912192706764806)) (node (lf 26941189316623) (lf 981902380739747986) (lf 3162451) (lf 26941189316623))) (node (node (lf 5570224147) (lf 101167352135830) (lf 1585318752055590944) (lf 102265050841116)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 1666395641519816786) (lf 85837127663781805736280084)) (node (lf 3825541129) (lf 14027432139) (lf 3178789) (lf 3825541129)) (node (lf 3288719405) (lf 16443482325) (lf 3490145) (lf 3288719405)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 729175) (lf 3539313)) (node (lf 10256777044238822162438) (lf 11584834534455804051482) (lf 127558852591782) (lf 119858981978166)) (node (lf 10671571094) (lf 5436416071) (lf 7852597337) (lf 10671571094)) (node (lf 10994520702001000833034) (lf 5436465229) (lf 3506487) (lf 10994520702001000833034))) (node (node (lf 11476770955) (lf 1089973376486105234) (lf 1810525) (lf 3473791)) (node (lf 50031738724379) (lf 33539064504349) (lf 1630362445917274154) (lf 128657491050586)) (node (lf 1482921) (lf 58829979639883) (lf 25636356158) (lf 1482921)) (node (lf 4094042157) (lf 50033618214931) (lf 3342661) (lf 4094042157))) (node (node (lf 81605370723237347941498886) (lf 31339772796951) (lf 778271) (lf 1294366)) (node (lf 120409073885339) (lf 4094042145) (lf 130307833036972) (lf 120409073885339)) (node (lf 100616656707719) (lf 981897982156300426) (lf 3211535) (lf 100616656707719)) (node (lf 11142112670088899674126) (lf 5973385299) (lf 3424599) (lf 11142112670088899674126))) (node (node (lf 12013707411) (lf 3825655861) (lf 194620672491619) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 134706483716307) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 15906513101) (lf 3309861) (lf 15637749927)) (node (lf 401455) (lf 12617996333166656897094) (lf 3309923) (lf 401455)))) (node (node (node (lf 13355786375) (lf 11289668611578937106450) (lf 1794139) (lf 3342709)) (node (lf 100615985488007) (lf 103916399648923) (lf 7047274569) (lf 117660227125306)) (node (lf 2214846481) (lf 14027399367) (lf 206715971502168) (lf 2214846481)) (node (lf 129205167038635) (lf 663629) (lf 3522875) (lf 129205167038635))) (node (node (lf 13624500363) (lf 3825639445) (lf 6241820701) (lf 85771570872336)) (node (lf 50029859659787) (lf 12685107381) (lf 130307900137643) (lf 50029859659787)) (node (lf 30239724216359) (lf 12175256455500821782538) (lf 3227907) (lf 30239724216359)) (node (lf 11879686315) (lf 12470512451469814947858) (lf 3162443) (lf 11879686315))) (node (node (lf 792721505079361672) (lf 11437260579666835947542) (lf 6376054863) (lf 1687630)) (node (lf 120407194820747) (lf 1441185969377509408) (lf 7047094321) (lf 120407194820747)) (node (lf 127005338427527) (lf 5436448843) (lf 3277079) (lf 127005338427527)) (node (lf 96768768688294) (lf 7852466261) (lf 3391835) (lf 96768768688294))) (node (node (lf 14161207443) (lf 466997) (lf 16242229475) (lf 102265185058846)) (node (lf 1302559) (lf 118211393167559) (lf 134156727894226) (lf 1302559)) (node (lf 12416524425) (lf 1695823) (lf 3309863) (lf 12416524425)) (node (lf 401425) (lf 12617996332616565440534) (lf 3457383) (lf 401425))))) (node (node (node (node (lf 1204363) (lf 97318457376912) (lf 972895731106496662) (lf 3342701)) (node (lf 116560313360530) (lf 12416614568) (lf 1612345848116297766) (lf 128653464518686)) (node (lf 86441664369572614550765582) (lf 127008023109831) (lf 7852679253) (lf 86441664369572614550765582)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 3522863) (lf 32438747504683))) (node (node (lf 109962438189190) (lf 133603213615283) (lf 12765570287405265141786) (lf 3187075)) (node (lf 963857191810515078) (lf 103366643826842) (lf 15638249640) (lf 119860592590926)) (node (lf 270353) (lf 15638077641) (lf 2007261) (lf 270353)) (node (lf 837765199746654346) (lf 114912791199888) (lf 3506497) (lf 837765199746654346))) (node (node (lf 43433863553039) (lf 12685058227) (lf 14832853149) (lf 113259361976336)) (node (lf 87421711769739) (lf 516143) (lf 129207784521898) (lf 87421711769739)) (node (lf 56628003266567) (lf 129207314784459) (lf 3350935) (lf 56628003266567)) (node (lf 11879686285) (lf 133605361377491) (lf 3457359) (lf 11879686285))) (node (node (lf 1204243) (lf 100617327796375) (lf 5973352481) (lf 1982578)) (node (lf 8043492070650799079562) (lf 14228750536) (lf 1990771) (lf 8043492070650799079562)) (node (lf 3288670247) (lf 7315529805) (lf 3473695) (lf 3288670247)) (node (lf 11745444006) (lf 16443416787) (lf 3318163) (lf 11745444006)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 1777753) (lf 3457393)) (node (lf 30238650327047) (lf 33539064422427) (lf 127558852821190) (lf 102266795671606)) (node (lf 87971601793174) (lf 1035941177416278150) (lf 16443662549) (lf 87971601793174)) (node (lf 58827831894059) (lf 13960339654) (lf 3359031) (lf 58827831894059))) (node (node (lf 5033287691) (lf 133603213598867) (lf 120960977617050) (lf 3383707)) (node (lf 1269787) (lf 4094124085) (lf 58830516477995) (lf 126458199326806)) (node (lf 10805805200) (lf 1663051) (lf 1810621) (lf 10805805200)) (node (lf 3288703019) (lf 50033618231379) (lf 3195205) (lf 3288703019))) (node (node (lf 25840603750407) (lf 16443187381) (lf 778331) (lf 128652524994576)) (node (lf 120407060603027) (lf 4228309023) (lf 1639370194860736556) (lf 120407060603027)) (node (lf 100617059377319) (lf 120410416439435) (lf 3547567) (lf 100617059377319)) (node (lf 25841409253391) (lf 1089988771796639890) (lf 3293523) (lf 25841409253391))) (node (node (lf 3422773267) (lf 101167352037526) (lf 1585318751787155488) (lf 113260167282716)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 1666395641519816754) (lf 85837127663781805736280076)) (node (lf 7046897705) (lf 14832738507) (lf 3195173) (lf 7046897705)) (node (lf 3288719401) (lf 1761367) (lf 3514795) (lf 3288719401)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 729173) (lf 3391859)) (node (lf 100615985488019) (lf 11584834534455803985946) (lf 127008761233574) (lf 126456051843126)) (node (lf 1318945) (lf 5973286983) (lf 7852597305) (lf 1318945)) (node (lf 102816082665643) (lf 5436465225) (lf 3522871) (lf 102816082665643))) (node (node (lf 13624254603) (lf 4094074931) (lf 6241869909) (lf 3506559)) (node (lf 32437673615379) (lf 4094074909) (lf 1630361895557480490) (lf 133055537627226)) (node (lf 1482925) (lf 50033081278475) (lf 3162371) (lf 1482925)) (node (lf 3288702989) (lf 63227757748243) (lf 3162439) (lf 3288702989))) (node (node (lf 82209907429036952849055752) (lf 31339772698647) (lf 6376087639) (lf 1425454)) (node (lf 102815008776339) (lf 1441185969646010416) (lf 7315726417) (lf 102815008776339)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 3244303) (lf 127005875314855)) (node (lf 11142112670088899641358) (lf 6241820755) (lf 3490135) (lf 11142112670088899641358))) (node (node (lf 14161191059) (lf 3825655849) (lf 194621209362531) (lf 128653330300956)) (node (lf 8117414157133615939724) (lf 12027664488512367419398) (lf 134706483716275) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 15906611405) (lf 3326245) (lf 12416589993)) (node (lf 3288719377) (lf 103366625961301253300994070) (lf 3342691) (lf 3288719377)))) (node (node (node (lf 11208417415) (lf 11289920815357093109778) (lf 51133398212635) (lf 3252619)) (node (lf 118208171532423) (lf 103916399583387) (lf 7047274569) (lf 119859250413626)) (node (lf 2214846481) (lf 14564270279) (lf 206715971502136) (lf 2214846481)) (node (lf 102816082649227) (lf 663625) (lf 3277117) (lf 102816082649227))) (node (node (lf 112710479126669) (lf 7852204085) (lf 6241755165) (lf 86871082516496)) (node (lf 50031738740763) (lf 12685107373) (lf 129207851638955) (lf 50031738740763)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 3260675) (lf 56628003282983)) (node (lf 12684992683) (lf 12470512453668838203410) (lf 3195211) (lf 12684992683))) (node (node (lf 936836693155217544) (lf 11437260579666835849238) (lf 6376054815) (lf 1753174)) (node (lf 120409073901723) (lf 178126521466952) (lf 202317388120144) (lf 120409073901723)) (node (lf 127005875298439) (lf 6241755211) (lf 3244315) (lf 127005875298439)) (node (lf 96768768688294) (lf 5973385237) (lf 3440987) (lf 96768768688294))) (node (node (lf 12013756563) (lf 466985) (lf 16242262243) (lf 113260301500446)) (node (lf 18144022421519) (lf 127007486189767) (lf 134156727894194) (lf 18144022421519)) (node (lf 15637881001) (lf 44535523106831) (lf 3244331) (lf 15637881001)) (node (lf 97318524526737) (lf 119311441748167) (lf 3539303) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1af60fe81f50c81 0xe6435fc4530701 0x1b0e19282e68d83 0x1b161c8838f0686) (w 0xe32363c3930719 0x17e2364c391063a 0x18bc2b146cb8c5e 0x3e41d1812e8d9b)) (q (w 0x294043838d0222 0x1b3e0038039006a 0x168a368c49b0cc5 0x121433146d38c5e) (w 0x139430585510bf2 0x1b561c683930d7a 0x28404c86cf0011 0x1b5e03c82a68d9f))) (q (q (w 0x1b5436cc3a30719 0xd0c26084710da2 0x16a62a785a88dab 0x9e40fe85ff05ba) (w 0x18ec24281210592 0x126c33186550cb2 0x2404d86d90cc6 0x102436786d50346)) (q (w 0x1314260847109ea 0xbf418482e70686 0x149c29282e9060e 0x103c288850f0a52) (w 0x1b5605782a68bff 0x169436dc6250c45 0x7f416e851f0dbb 0x18ec09082c904f2)))) (q (q (q (w 0x1b7e24d86550cb2 0x139431186250c19 0x198c1d286de8dc3 0x28c04f8497071e) (w 0xd0c00482e7003e 0xf2427a84c106a2 0x103c2ff84050816 0x17fe28785250a0a)) (q (w 0x13d420283250835 0x143c29284c10712 0x1b8e23c848e8dbf 0x160a372c327071d) (w 0xb1434545838c5e 0x18942f546e7858e 0x148423786230dd3 0x48422a846e8dd7))) (q (q (w 0x126c0fe84e48ddb 0x183437686850c7e 0x126c28e460d8bd6 0x1acc05f86a08ddf) (w 0x40c05782a70dde 0x1bb42f485510ac6 0x195409084550592 0xe9430685490c46)) (q (w 0x6404f832d0726 0x24362840b0112 0x14a428283c909f2 0x1b94247834d0bfe) (w 0xd44287834305ce 0x1b14202432d8dbe 0xcb6287832d0ac7 0x14d2362c6cd0bd1))))) (q (q (q (q (w 0x15a42a686378c6e 0x18b429a46df820e 0x13d42b146ed8aa2 0x198a196c50f065a) (w 0x18342a486230dde 0x1b3c1c683930746 0x17a22b1c41b0812 0x18bc316460d8c5e)) (q (w 0x1b3e29a85e90c47 0x1b2c31046f188de 0x1bce24d86ef090a 0x18fa2ccc62f0b31) (w 0x14142b146f58742 0x131418483070a52 0xb9c1a185270a4a 0x152c2fe456385fa))) (q (q (w 0x58a245c48b0bfb 0x9b40b981390332 0x13d42b146f784e2 0xbf417383430982) (w 0x143c29285ff065a 0x1b94247432d8a22 0x188c31044f585fe 0x17fe37785638a6a)) (q (w 0x10b2196c32d0cbd 0xc9c2544623869a 0x1be60ba84a88dcb 0x1b0a196c32d0cc9) (w 0x1bf61c786fb86da 0x18b437fc62f0c15 0x1c0e1d282e68e03 0x123413847058746)))) (q (q (q (w 0xc42383c22d0a06 0x11e4384c3910d92 0x1c2e00183510982 0x1a5c09382790dd5) (w 0x105422886f30c9a 0x13dc1c983a304e2 0xd0c260838d08e2 0xc04011802105ce)) (q (w 0x143c28282e90616 0x14941f7870b0012 0x15ae2a7856a8dd7 0xe441c783430e05) (w 0x181630f86048e07 0x1c2e09884cf0ae2 0xb7c26786050b61 0x15662f785588c0b))) (q (q (w 0x564386c1a103cd 0xe8437086ee8e1f 0x1414370c49b03fa 0x182a388c663082a) (w 0x8ac15247138b06 0x191432181a10e2b 0xb1c16182c50c82 0x18842a8862d0a6a)) (q (w 0x114420a849b0a3a 0x14a428287110c9a 0x199419686eb0e06 0x13d425445518a1e) (w 0x11e4247849702ea 0xcb433286eb0aa2 0x19060fa82dc8aa3 0x13041a184f505cd)))))) (q (q (q (q (q (w 0x13d6292850f08f2 0x198a2b1c5630a41 0x14142ff46eb89ea 0x1bae22886eb082a) (w 0x159e2c286110acd 0x1c0e11780d7054d 0x1c4633c81a10cf9 0x1a3c11680970ded)) (q (w 0xb0c16287110e06 0x13d437582c70592 0x13d600285110a52 0xba432283a5071d) (w 0x1a8420a86f30dc2 0x198c16185fe8dc3 0x592375c451082a 0x5960f181e702e2))) (q (q (w 0x141437085050dd5 0xa9429284c308e2 0x13dc1a182e70a52 0x13d426184c508f2) (w 0x1494196850f0aa2 0x364217432d8cca 0x13de05f810489eb 0x9aa2a8c6fd0721)) (q (w 0x1b860ab849502fe 0x1bc2375c18f03a9 0x197a379c69d082a 0x146c27246f7882a) (w 0x182c16e846f0dfb 0x1252388c5a30bd2 0x8bc004471782ba 0x1c6e05081148e33)))) (q (q (q (w 0x17e238ec27904b5 0x159c08245f98dfe 0x1b5615686d48dff 0x4c22ccc5990b45) (w 0x1bea2a0c5410ae6 0x56c248457387c6 0x1c7e0cf80088df7 0xb6a390c2c1054d)) (q (w 0x17bc2f647238586 0x171a393c5a70e4b 0x17bc2e445c78c22 0x15262a485928b93) (w 0x164e06680d10011 0x166a2edc62f0bb5 0x151c2da459b8c56 0xe22394c57705be))) (q (q (w 0x18cc29a472b860e 0x11141a084308c67 0x1cbe1e384048e5b 0x22398c54b0b09) (w 0x1cd606c873381ba 0x15a412f854d0b29 0x1cde31285d48b2b 0x18bc2e847398aca)) (q (w 0x1cee2a485648ba3 0x14d42c286110c69 0x161a39ec1d70b0b 0x56c13845878a9e) (w 0x1d0622282e68e7f 0x15a2349c4150d25 0x17b423645698a9a 0x16b416f454d8a9a))))) (q (q (q (q (w 0x4c42a385768e87 0xb7c11e85b50a8f 0x15de162867a847b 0xe422b7c56f0261) (w 0x1d1e21987458806 0x1d2615380390549 0x4523a5c72705b5 0x114434e474d81be)) (q (w 0x36c06b80088e9f 0x1d4e0d081de8ea3 0x13123aac0db0229 0x1fc00447578342) (w 0x1d6e11586668eb3 0x19723aec4730cc5 0x8a4004475f88a6 0x1d8e23c84c28ec3))) (q (q (w 0x171206cc0d9021d 0x18be2f485c58c5e 0x174c2eec62b0bb9 0x1d9e1a7842c8ecb) (w 0x1aca3b4c15b03cd 0x1aee35d876b8766 0x14d416d86d30c59 0x1a8415986748da7)) (q (w 0xb2416386788edb 0x1dbe24d84888cf3 0x78a3b8c4730d0d 0x159c0834773833e) (w 0x183a2b3c2d103ae 0xb941d5454b8a96 0xc2c1c7460f85c6 0xa1409a82828eeb)))) (q (q (q (w 0xaa403f82328507 0x189430c4285854a 0x1dde1b683588c33 0x10bc219836f06ad) (w 0x1dee11482a68ef3 0x1df634a81450d65 0x16423bfc4550ca9 0x148a2c8c6170c56)) (q (w 0x27c39947818c42 0x91412682a68e67 0x44404f87508f07 0x6f409c47858226) (w 0x65c0bb81388f0f 0x6a23c4c1e503ce 0x1e2e15382ab037e 0x15b43c6c6270a6d))) (q (q (w 0x6443c7c1310002 0x114432f41898312 0x185e31586168f23 0xb6a3c9c18f03b1) (w 0x14dc00047958b46 0x25c00445378a72 0x841c74539813a 0x7940de81aa8f2f)) (q (w 0x166414b479983ce 0x1e6e22786608b33 0x101a3cec2470465 0x1e4004440785d2) (w 0x153e2a7859c8f3f 0x167601c803b098d 0xb723d0c34d0721 0x32409747a384f2))))))) (q (q (q (q (q (q (w 0x1d0622187408f4b 0xfac28947a7885a 0xaf415f81388f53 0x1eb6070842e8f57) (w 0x78a301c6110c05 0x78a308c1bf038a 0x92c28947af82e2 0x1ece10b82948f63)) (q (w 0x8ca300c62b0c01 0x1c4c0ea47b58496 0x173631385cc8e27 0x189c2de47b78b5a) (w 0x1ee60f481e48b7b 0x1034204831f061d 0x17ee31285fa8f77 0xe42312c23504d9))) (q (q (w 0x8c20647bd860e 0xfa417347bf803e 0x1f0e09b82088f83 0x10322b9c5730815) (w 0x4cc14347c58612 0x81c09982048f8f 0x81e01d838c840b 0x138a3e4c1a303cd)) (q (w 0x5cc0b147138e26 0x9c43e6c26d0f97 0x43c685ac8f9f 0x8543c745ad85be) (w 0x11c427f420d841a 0x1f4611582708f1b 0xaaa3e9c27304d5 0x1ca409847d58456)))) (q (q (q (w 0x1f5e03e80aa8e53 0x11ba3a5c74b08d5 0x17bc30947d98742 0x1f6e0b981388c27) (w 0xe223eec3c70811 0xc7c2044389869a 0x11432147df881a 0x28c004468b8d16)) (q (w 0x1b1423547e18136 0xdbc21747e38206 0x8ac28147e58866 0x1fa6246847c8fcf) (w 0x18c2367c6cf08d5 0x14d421087eb8bba 0xcc419b85ac8fdb 0xc9c18e84948663))) (q (q (w 0x10b401d83568fdf 0x13e428947f1885e 0x37c15344f98496 0x12dc14884f28fe7) (w 0x7419180268523 0x2fc1658102804f 0xed41d785ac8647 0xcd405984248feb)) (q (w 0x1b16362846e8fef 0x1fe616580b10205 0x14023fdc3070819 0x1ebc0f347fd865a) (w 0x15142d085c28f5f 0x13023ffc001067e 0x184c2f6480189a2 0x184e11584fe8bdb))))) (q (q (q (q (w 0x972065c0cb0221 0x1ba4235473b8e76 0x1b1408145d58baa 0x1ba61cc84de8d8b) (w 0x11ba401c1a50fa9 0x18c429a4805872e 0x69e0e181a68c63 0x163a2dac5b505bd)) (q (w 0x1834234458f8c1a 0x17bc2eb460d8c5a 0x18b62a786388baf 0x442403c5350532) (w 0x16ac2cb4809822e 0x14d412e86390b2f 0x101401084088b57 0x20362cb82609017))) (q (q (w 0xc3e405830f0809 0x7c0b1480f881e 0x1432408c26b04da 0x24c0814813847e) (w 0x1c063808534902b 0x9ba40bc49b0909 0x84138481982ee 0x207612281389037)) (q (w 0xb7a40fc1570921 0xc2c24b45b18b62 0x123c37c84969043 0xa6605f82988df3) (w 0x1092411c3430719 0x106c2044825817e 0x16ce2d982de904f 0x14d20dcc1b90c09)))) (q (q (q (w 0xebc198460d8c1a 0x1edc16f43af876a 0x178e2f785e28f6f 0x14d2414c0e30865) (w 0x6f440e462d8c5a 0x20ae049825c903b 0xd52416c5390225 0x20be26184c1007a)) (q (w 0x108a316c62d0529 0x223f5c5350fd6 0xe4c237483180f6 0x20d618384049067) (w 0x1c72191c45b0645 0xb3c40a471d858a 0x1b1622a86c4902b 0x22a1c5430001))) (q (q (w 0x14ec00045458a8a 0x14f629e80008a77 0x4c2000c53f0001 0x15c4098453f8ada) (w 0x4c62ba81308adb 0xb7a121c58d0485 0x18e429a42df8b5e 0x14d631a85348ae3)) (q (w 0x1582121c62b0485 0x189c2f945618bde 0x163631385b68aeb 0x156a2a9c6270aa5) (w 0x189c2bc455b8c4e 0x16be31485be8af3 0x15ba29dc6290a75 0x18a416f456f8c52)))))) (q (q (q (q (q (w 0x14f630f853c85bf 0x16c22b6c61f0ad9 0x182400045b18c3e 0x16de2f385ce8003) (w 0x16ca2a1c5e70a85 0x16842a245b38bce 0x13e61f384f88a8b 0x1bca2d0c45f1029)) (q (w 0xacc16c45bf8e9e 0x179e01c81a88b9f 0x17be002807d0f9d 0x162a2f9c6ed0b45) (w 0xd041c6458b8a86 0x13fc1f385028c13 0x24404685448c3f 0x18a606d80088c4f))) (q (q (w 0x442315c15f0011 0x20c1e64635818e 0x1bce2f982dc8c73 0x1b7616e86dd0a45) (w 0x10ba3a7c20b0f19 0xc34206478d875a 0x18dc2b48102902b 0x17ce2f982d8906f)) (q (w 0x20e62a285bb05f1 0xef22f7c0830bdd 0xcd43f643bd8f6e 0x1fb600882fa8f6f) (w 0xb9a306c3990c19 0x106a41dc4490896 0x1f41e8483d85ca 0xe0241fc40b080a)))) (q (q (q (w 0xe1a3f6c3830fda 0x210617883fb001a 0x148a421c4790981 0xf0c27e48139026) (w 0x204c28e48458a1e 0x211e28884fe9027 0x21261b2835f0701 0x22425c37106ad)) (q (w 0x1794220484d80fa 0x1cc1dd44418b62 0x2052039c4ef09da 0xdac0dc45e58146) (w 0x126c26f84e5102b 0xdac1af84b0909f 0x214e181840490a3 0xc8624b83210921))) (q (q (w 0x21562808531054d 0x20ba42bc0d5054d 0x20be23c884306de 0xaa242cc30d0815) (w 0x20f23cec2ab0f3a 0x82c12e483d85c2 0x21762d182dc90b7 0x69442fc0d10551)) (q (w 0xb8c181883e90c3 0xd5e1ab8430907f 0x9aa431c24d0fb5 0x27c20548658456) (w 0x13c2182c009060a 0x153431b48678436 0x9bc12282348a9b 0x2740af886984e2))))) (q (q (q (q (w 0xfa41b986c290d7 0x21b6067842e8d87 0x22400c3471001 0x1864276486f81c2) (w 0x126424748718c66 0x1dee3bd800890e7 0x25243ac22904e1 0x4e22aec0010aba)) (q (w 0xf2c28148778442 0x21ee1b982e690f3 0x13fa43ec22b054d 0x29231cc4fd0c72) (w 0x4a4088487f8006 0x220e183848e9103 0xb9a442c3e30c45 0xc241c743438686))) (q (q (w 0x1d0c2de833e910f 0x222612882a68b7b 0xfe41fa801505f1 0xbe61a8838c802b) (w 0x14ca442c3e91109 0x16e417b488b89f2 0x223624382df002e 0x11322dcc2df0b71)) (q (w 0x7ec2a3488f85c6 0x504243489183f2 0x24c08341418942 0x38407180088943) (w 0xf2404d84089127 0x225e1e48408912b 0x44244cc307071d 0xc8a44dc3910076)))) (q (q (q (w 0x8bc155489d8126 0x8762c4821c913f 0x186a2c4c20b09e5 0xc6c242461b8b66) (w 0x228e18583909143 0x2082452c193096d 0xf2c43648a782be 0x57c185849490db)) (q (w 0x22ae1f183d09153 0x22b604080790ff5 0x22be24783290df1 0x151a1bac37505cd) (w 0x137416e48b184fa 0x1b6c2d1846f0a46 0x18dc31986ed0e4a 0x17b62f684e489bb))) (q (q (w 0xfe2459c3a10fb2 0xecc1fa48b58766 0x22e638c82a6916f 0x101245dc097021d) (w 0xa5a45ec3c705fa 0x2d421148bf8a9e 0x230e00f884c9183 0x6840f2815d08f5)) (q (w 0x231e04f8114918b 0x19aa464c3090815 0x8f2465c43b0582 0x5ac0db836907be) (w 0xaaa076c0ef01da 0x11e426340ef8342 0xc24215839082d7 0xf8c2a841b78f8a)))))))) (q (q (q (q (q (q (q (w 0x8f63e283090816 0x1ca21b4c1a50555 0x7bc29f43df882e 0x12fc0f348cd83d6) (w 0x7ac0f78130919f 0x7be12382aa83d7 0x35415442478552 0xfac1f184fc91a3)) (q (w 0x23560d082a891a7 0x1ffa469c47911a5 0x139c3f448d7805e 0x10c4040842c8fd3) (w 0x236e0a9849091b3 0x1d96213876507e9 0x131c261837106a9 0x237e317838291bb))) (q (q (w 0xa9a30dc61b1025 0xb2431b4813845e 0x18c0bc802691c3 0x126c36e402780be) (w 0x54c0ef46dd83ea 0xaa403f82a491c7 0x2cc22d810491cb 0x23a617f82e691cf)) (q (w 0x19a2475c13b03cd 0x1d0421741238246 0x15b62b685c091db 0x170620288c30815) (w 0x102a2ccc5990e45 0xf9443d47239156 0x8c243dc4330862 0x23be28184fd0496)))) (q (q (q (w 0x1dde1c88777071d 0xe3a478c0390f31 0x1ccc08845738ae6 0x26406c47338226) (w 0x23ce1e3850281b3 0xf1c27e824b0a05 0x23d60d8878e8497 0xf1c12582310a05)) (q (w 0x23de0cf879c8497 0x21ea47cc15b04dd 0x5d40b0431d863a 0x44a0b0c48f092e) (w 0xf8c205448f813e 0x130243dc3090f8a 0x43a0d3c4c7034e 0xca424a48fb8132))) (q (q (w 0x23fe183849691fb 0xc761c8831d0719 0x582480c30305cd 0x3643994161860e) (w 0x3663bf879b0f22 0x1892399c3ad09e5 0x21a40b1813502e6 0x1dfc39a866082c7)) (q (w 0x4fc3c74625889e 0x6dc3cd413f828e 0x3643bf810b0c4a 0x51e2dc82f681b3) (w 0x1d1a0dbc3730755 0x74a2dcc0d9069e 0x16e43cd46258b0e 0x1dfc04c809f0012))))) (q (q (q (q (w 0x1d1e10b825a8b73 0x1dfc06c85b90229 0x1ef42b987fa81b3 0xffc2a84573860e) (w 0x3643af43e387c6 0xc0e181840a81b3 0x197a1ffc72d05cd 0x125a06cc45101b2)) (q (w 0x1c05544518042 0xf9421845b98006 0xd3c3afc829079e 0x9ac04e88308eff) (w 0xf941e7479184de 0x20a603e85008f37 0x18fa35bc4730d6d 0x191a023c04700a6))) (q (q (w 0x11e023867f008a 0x7621cdc39b09c9 0x51439e41d98b0a 0xe6446f846e8b0b) (w 0x19fc058866e8e7b 0xe8431d48df8d36 0x24161cc83829207 0xe1424481d10dd9)) (q (w 0x74617785c50d96 0x12260ca85430b01 0x15da2c0c0df0555 0xf941e845778592) (w 0x65c09c44298852 0x241e23c84968d97 0xa92484c4790921 0x5cc0ef490b849a)))) (q (q (q (w 0x23c40f3490d82ee 0x243e15f828491e3 0x9c2488c3e50799 0x134c261491380fe) (w 0xaa20ccc19909a7 0x242a48ac1970c22 0xb0c32d490b848a 0x24660f28656922f)) (q (w 0xe0248dc43b0cd9 0x31447d4381866a 0x24761e487ba91f7 0xa8a3c2c785122d) (w 0x24341408245049a 0x2840858009033e 0x42e3c28917013e 0xa063df80230e45))) (q (q (w 0x1c8e13882a103cd 0x36c141800902b2 0x42e48b810b022a 0x35c3c2c0990229) (w 0x9c2085c9170216 0x35c08a491f82b2 0x248e16386569243 0x37c154410b8216)) (q (w 0xb941e88826924b 0xcd4332482785c2 0x1e1e0bb8786924f 0x1a5a2eac5d51169) (w 0xb1432c492988e6 0x24b615e82a49257 0x1f6a497c2cf0ca9 0x32408847db8f06)))))) (q (q (q (q (q (w 0x23760d088dc9263 0x792499c90d0271 0x5440f2493582ba 0x24e600f81e4926f) (w 0xe9e1d382e10751 0x13821d4c39908d9 0x24f60fa893b8936 0x14fa468c2c111a1)) (q (w 0xec072493f8b1a 0x250e19a84249283 0x12ca4a2c3290951 0xc7c3714947831e) (w 0xd341c646e38652 0x11cc24585349293 0x252e04d80088917 0x9bc135807b0469))) (q (q (w 0x5ec0ba81e4846b 0x253e3a8871a929b 0x254617083590d91 0x20c24a9c7510229) (w 0x255615382a9033e 0x255e09081270c7d 0x25662da80490a89 0x2092214c0810851)) (q (w 0x115c45a482588b6 0x247e051891e916b 0x13da3fbc4590fed 0x117c25044f788b6) (w 0x128622a88e088bf 0x2102435c00510d5 0x115c3b2484188ba 0x1b7616386dc8ecb)))) (q (q (q (w 0x2a605480050159 0x22da056c2cb09ed 0xb3c22f42cb88ae 0x117e229890488af) (w 0x1cf21d4c4530751 0x1c47b44f788a6 0x1836229860c8e7b 0x7423dbc4590f6d)) (q (w 0xacc36941d188ba 0x70e0e184d488bb 0x155e29e855700a9 0x39245bc15910d1) (w 0x10ba470c003000a 0x6ec39448f7886a 0x256e2398486920b 0x7924aec34d0639))) (q (q (w 0x31445d495f8276 0x25c116827092c3 0xc464a8831092c7 0xf438449658eee) (w 0x25a601c81e292cf 0xc8624883210951 0x1e463c881590011 0x1c224b5c49b0d71)) (q (w 0xc724b6c00306a2 0x25c606e896f869e 0x2439a80970229 0x25ce19a84b68e6b) (w 0x39a1f3c3e70811 0x1e4052497580f2 0x25e6066800892ef 0x29a168c2d10ca9))))) (q (q (q (q (w 0x15042cf497b8042 0xaa401d80e68a83 0x126c28f40e791ca 0x25f60d081e28b3f) (w 0x202a4bfc3c709f9 0x3542184981878e 0x2616010826e9307 0x8ac432801f04d9)) (q (w 0x55443b826c930f 0x22442da4989803e 0x263649c80089317 0x1024206831f0f81) (w 0x252e48f894a8f83 0x10ca4c7c6110549 0x26c1364991865e 0x26560ad826a9327))) (q (q (w 0x97247bc3ad11ed 0x242c4994997842e 0x266615e82a69267 0x1a42444c8890c25) (w 0x19ca4cdc6a9028a 0x24c32c499d8162 0x267605f899c933f 0x1a624d0c0930cbd)) (q (w 0x1d1a4d1c68f031e 0x2fc33447478586 0x268432c40b5816a 0x189631285709343) (w 0xf1c3f287c1085d 0x2696049825e8fcb 0x75c0e9802d11e9 0x18b6161862c934f)))) (q (q (q (w 0x1c7424385050e9d 0x1b6c2a485fb0a3e 0x26a611388468e9f 0x1c52269c19d09a5) (w 0x7d416d49ab833a 0x26be04e8114935b 0x9b24c4c98904dd 0x20a24d8c22d1052)) (q (w 0x8fc09848299062 0xb2432a423f82d2 0x1a640a286b89367 0x80a375c1d70dd6) (w 0x5e410149b582ee 0x1bca031c06300be 0x8ac280417984f2 0x20c03d84088407))) (q (q (w 0x1f1e09b87c68de7 0x195a07bc43501ed 0x11434049b78f5e 0x1876448861c9373) (w 0x26ee0ff82010271 0x20124dec353098d 0x139c11a48058832 0x20860ae8820937f)) (q (w 0x5324e0c15b03c9 0x270e0e981d5001e 0x56c190817b1381 0x4c0a546fb8df6) (w 0x12444a68320938b 0x263e0cf898e938f 0x270e29f85791385 0x272629f85790295))))))) (q (q (q (q (q (q (w 0x792302c36b0c09 0xd3c46149cb82b2 0x273e05d8536939b 0x17ca45fc8bf0ae1) (w 0xe6a2f9c4550242 0x187c1e6439b83fa 0x23c29b461f8a06 0x7860c281e093a3)) (q (w 0x262a4e9c3bd0845 0xb0c376498b873a 0x275e21d88c093ab 0x1eca2bcc5790a7d) (w 0x6dc1c647b38586 0x2dc4e741b78d92 0x27424ecc53f139f 0x106423449d18116))) (q (q (w 0xeee2db83ba93b7 0x4c423a850909dd 0x1242a145f58bea 0x277e09889dd809e) (w 0x278626380390639 0x1c2a4f1c47309e5 0x5fc40f49e584fe 0x148c1ee850c903f)) (q (w 0x180425b43dd8a3e 0x7aa286c4730c62 0x9e433541eb93ba 0x87e2c5821e93cf) (w 0x30a2c5c19f10bd 0x2462061c53d0abe 0x14f60f4813b039a 0x1682037c06f043d)))) (q (q (q (w 0xaea10fc0930e76 0x150611b82bb8a82 0x191a2afc2750a7d 0x1f8a323c3a10732) (w 0x7fc0f1473b8166 0x9e432c47e3832e 0x26864d0865490bf 0x27a6100814f03c9)) (q (w 0x108a4f5c1f50da5 0x13921f9c5e307e6 0xd7c3ff47018e02 0xd7402789588fff) (w 0x109447383b907aa 0x177418c856b0846 0x18c42a685710d9e 0x20da4acc0b30876))) (q (q (w 0xfce367863707e6 0x190a39dc43b0e75 0x12f442549ed84f2 0x17b41d444bd807a) (w 0x1c9c32045ed8732 0x10f42da47278752 0x105c3a1443f887e 0xfce05f83f29097)) (q (w 0x8d24f7c0bf106d 0xac4098423582ae 0x27c62d9827d04fe 0x22c621f88b105b1) (w 0x1a524f9c4610845 0x16b24fac6ad0126 0xd7421249f78172 0x10e4318854d0bba))))) (q (q (q (q (w 0x27ee0ce84c293f3 0x27f609c88771331 0x5e24ffc0bf0d1d 0x2242d54a0183ea) (w 0x18ac23d4a038416 0x276e1cb89da8c57 0x1172502c2790d21 0x21cc3744a07824a)) (q (w 0xec42d6487385d2 0xa660c782989413 0x109a3fbc43b0fed 0x19b2505c0bd0676) (w 0x256a506c6a30fee 0x167c3504a0f828a 0x46c08f863c9423 0x284c091863e9427))) (q (q (w 0x1fe608d87f88247 0x1c4e0c284c90e25 0x194a509c1210ca9 0x197250ac6550236) (w 0x197250bc46d0732 0xf8430d4a198c1a 0x103401187ba9437 0x14c46f4a1d84de)) (q (w 0x1bc250fc1070206 0x1fe43294a218732 0x22bc2054a238cb6 0xb461688a1e944b) (w 0x289227bc05309ed 0x1b941c74a1f860e 0x20fc4e6872a944b 0x22bc37c86e5106a)))) (q (q (q (w 0x1b9619083071106 0x17bc434802302c5 0x8d609a82348df3 0x1e0241fc3070815) (w 0x1cec33747818dda 0x19ba4e6c3990d4e 0x1e02513c6a70876 0x246c34f47818936)) (q (w 0x1ea41f385129237 0xe741cf8a1a87cf 0x1bc436785ff0c42 0x17a2289c49b0dda) (w 0x7461cc846f03a2 0x22ca380c49b0e01 0x11cc33247a983ee 0x55c0bd84909437))) (q (q (w 0x1bfe37f81d48923 0x44a514c6350011 0x25845144a2b813a 0x72c35e49619456) (w 0xa5616182949453 0xa4a14bc2c3052d 0x11641c042938586 0x275e22789d68703)) (q (w 0x282a22ac4550ff1 0x4a431a445b88b6 0x1b5e03d86d68ff3 0x2012444c2211111) (w 0x14414480588a6 0x87e167821e9053 0x28022c2c2cd0b09 0xb0c4034a01859a)))))) (q (q (q (q (q (w 0x1bae16186ea900f 0x1cea0bcc2c502f1 0xb0c45f473b889e 0x175622785d4917f) (w 0x256222ec2c308b9 0x11e427e444f889e 0x269616789a492b3 0x19024cbc2c3132d)) (q (w 0x114c4ed4641858e 0x20ae167882a88a7 0xa6222cc4591285 0xb242f942998586) (w 0x1c9e16387268be7 0x113a39dc11b0e75 0xb941ab411b8236 0xb963bc83cf07ca))) (q (q (w 0x28406f8281129d 0x192c21d863c8503 0xf3e24d88b286af 0x6a2227c13b04d1) (w 0x53c3a9463d837a 0x22ce0ad83208ea7 0x87234ec4150d39 0x22cc32b40018002)) (q (w 0x250e4e08656843b 0x1b922ddc5bb05ed 0x220c47f8a1f02ea 0x1b961e3842c82eb) (w 0x1aca429c85305cd 0xf3c31f49db9276 0xba409d876e879f 0x2411489929417)))) (q (q (q (w 0x28b608f87d8943f 0x1f42517c03d03c5 0xe3a518c22b0f9a 0x26c3e743118622) (w 0xd3446c4a338452 0x9c40418868946b 0x1f363e68874946f 0x184c30f85310861)) (q (w 0xa9c155847b007a 0xafc4fe4a399006 0x10ec2ea4a3b8552 0x4bc4dd81dc8bab) (w 0x44416082bd04ce 0x1d5406d89550556 0x25c4904a3d833e 0xb2432a8a3d0012))) (q (q (w 0x53c48688649243 0x1c5415e82bf0272 0x2484491490d833e 0x8ac51c4921922e) (w 0x1d041d2838a9473 0xd3c21984310806 0xe7c02789f68717 0x1b7c41b85070872)) (q (w 0xe962ff86cf0de2 0x66e51d819b13f9 0x198c24d87a90c75 0x19743bf86608f53) (w 0x1c33381d10baa 0x1c51c41d18cbe 0x126c0e886528bab 0x1dfe1a786a883a3))))) (q (q (q (q (w 0x1fe42ea81d10cc5 0x45404480a10f52 0x1b3408341d18cae 0xe6402987110bab) (w 0xe9433349f783ea 0x1c8432943a58cc2 0x19841d2873b0456 0x19544fb865d0716)) (q (w 0x1ea433180890052 0x14ca1d2c007014e 0x10d4156893d0992 0x1b3c369860b0a0a) (w 0x27f60fa86ed0bfe 0xab415481850c49 0x9cc137813b13d6 0xe9433181f50dba))) (q (q (w 0x746490865703a2 0x10441189cd0cfd 0x1f409587ad00c6 0xe4c21a8089012e) (w 0xa1c0be806480c7 0x454134812b136a 0x4ec1c9839900c6 0x160c39281d308de)) (q (w 0xb6c3a585a30b4e 0x61415682c10f52 0xaac4cc82a7033a 0x74400482290f16) (w 0x18e490865703ea 0x1954329873b0cc1 0x198408d866682fb 0x28c408dc6550ca6)))) (q (q (q (w 0x38c0be8089033b 0x5f632b80db01a2 0x38406680d70339 0x18c0be800900f2) (w 0x1212031c9210cae 0x13c239839d028e 0x1b7c33287110bf6 0xb0443086ed0c66)) (q (w 0x27dc0fa811b0cce 0xab44f5417d8caa 0x10540be822b054e 0x2840448419082e) (w 0x1142ea417d8dee 0x7d4481863b0e22 0x19741c5817c833b 0x28432a819d13ee))) (q (q (w 0x1e520bec0890dee 0x46c38a86cd055a 0x34407180390206 0x28432a817d015e) (w 0x5f637b81f50112 0xf9415481c30a65 0x46c1e882c110c2 0xbf41ff41d1904e)) (q (w 0xe142e28710874b 0xe9432e839900a6 0x45432a81d10782 0x102c174840903ea) (w 0x46a0e8c40f0dee 0x74406d80d101c6 0x28c420487cf09f2 0x1b44519800902fa))))))))) (q (q (q (q (q (q (q (q (w 0x18c20786f70cc6 0x194a031c9210cae 0x45c0928a131262 0x344334406380c6) (w 0x1db44f5411b81b6 0x1bdc3d487f913fa 0x18c49086570142 0x1a144f786b282fb)) (q (w 0x27bc32a41d18d42 0x19721c2c65b0cc2 0x19540ce838b13ee 0x5f405383850112) (w 0x1c03189210cae 0x1bb4388417d8112 0xe164fe8656833b 0xeb438885e313e5))) (q (q (w 0x102405f86ed0c6e 0x196c37b86610caa 0x195c0fa8385081e 0x9f448243858cc6) (w 0x24f41ce838b84fe 0x168c30587110c82 0xffe0fa86ed13d6 0xe120cec1f50339)) (q (w 0x18c0be8921022a 0x102c1e386f8870b 0x103c20a865f0812 0x1d2a2e2c65713fa) (w 0x175621a84470eda 0xcbc1a784f70d51 0x13de0fa85d50862 0xe9435483990339)))) (q (q (q (w 0x197c204840b0782 0x1a1427b840f082a 0x5f408a83850b8a 0x18e03189210cae) (w 0x5f608b81111425 0x22ec509406380c6 0x144c28385fe833b 0x1c041cf83ff082e)) (q (w 0xd340d3438583ea 0x198c1c28656834f 0x67400443859242 0x18e0318385022e) (w 0x118426f84ad109d 0x105c24d84270846 0x102432f419d8832 0x194a1ffc40f082a))) (q (q (w 0x12b60928a13018e 0x44a27bc063070a 0x19542e2c79f022e 0x18c1c2812109ee) (w 0x144c1c786a880c7 0xe4c1fd88b505d2 0x18dc3788a210bae 0x19843c683f8870b)) (q (w 0x1b3c1c285d7086a 0x22437b865f0c6e 0xe1649081150e36 0x67c27bc7af0271) (w 0x288451386ce8bab 0x19c421d83a88cd3 0x10fa368c6a50d5a 0xafc2ea46dd9122))))) (q (q (q (q (w 0x17560cf82a9057a 0xe7c21b85530e85 0x1bc436787d900aa 0x154e37685e91442) (w 0x7a43b78a070ce9 0xba40f381e30276 0x246c1c6838f007a 0x1b3c31985fb0cd2)) (q (w 0x24ea334c6f10726 0x22442a386d30376 0x9fc13e83e10b6a 0x1bb430587810bfe) (w 0x154c00681d08df3 0x1a8434286b3015a 0x1b3c1ce839f0df2 0x154e31b85690de2))) (q (q (w 0x1c060448a230ca9 0x195432d83230cc1 0x18741ee43238112 0x147c16c82dd0482) (w 0x21a413784e704e6 0xf7624d876f0276 0x1ac44882af0529 0x16d423085370e22)) (q (w 0x344fc84230e86 0x1acc0e880ad017e 0xba41ee86a10d0a 0xc8c1ff840b075a) (w 0x105420b84190cbe 0xa40038553081e 0x15a437686210b46 0x15c42a786370bc6)))) (q (q (q (w 0x10c20e8c6330bf6 0xe7c21a86f90efe 0x288437886cf073a 0x199c23982908647) (w 0xd4c1d683c70cca 0x20dc218842f065e 0x1c0432a865b088e 0x180431b85690112)) (q (w 0xf72148c6310c2e 0x1c148840b05d2 0x17ec37686210b46 0x105432f840f0c66) (w 0x72c0e883230cc6 0x68c4de41d18baa 0x24841c281d08523 0x17ec1ee41d180c6))) (q (q (w 0x1bb431985a30c42 0x102c17486630647 0x103c20a865f0142 0x36c06380dd0cd2) (w 0xe7c37c4385800e 0xf7637886cf073a 0x108e04488370ca9 0x1ad22a9c7090da1)) (q (w 0x67438687d10d6e 0xba43b788170276 0x154c204840b075a 0xf7420784150846) (w 0x17a430585e30bf6 0x67637686370c66 0xe4c1cc82070d51 0x19d4359843b0a9a)))))) (q (q (q (q (q (w 0x2bc06880e3033a 0xba4191419d8076 0x105432f84230816 0x67433183dd081e) (w 0x1c0318921070a 0x287a031c1d1015e 0x1dec15682d904e6 0x168c1ee84150cbe)) (q (w 0xe7c458419d8dda 0x1bc436785a303f2 0x198a0e8c6ed0da6 0x282c51b419d833a) (w 0x26c44a83ff0816 0x103c20a865f0012 0xc8e31985fb07ba 0x198a04ac55b0129))) (q (q (w 0x18c490819d0646 0x68411482aa833b 0xe3c2f48832870b 0x1d9421382e90bb6) (w 0x252211c709065e 0x239c41b8743001a 0x1ab4338868113f2 0x106420486370ad2)) (q (w 0xf742078415082e 0x1054367409584a6 0x103c36743dd8d5e 0x19d421d83dd0812) (w 0x33406b80950d66 0x1e403380af01c2 0x248403180090102 0x12ac3fe4095833a)))) (q (q (q (w 0x1aa421183110d76 0x1acc3788a210726 0x1e41ff807f015e 0x1abc0ce80090102) (w 0x248403180950646 0x281c0fd81d08623 0xc4406786750eda 0x24040807907fe)) (q (w 0x18c19186a1033a 0x137204ac0951242 0xffc04a899304e6 0x2403f80790102) (w 0x18e0ce80631242 0x10ba04ac1210cfd 0x48434240cf888e 0x7460be8062833b))) (q (q (w 0x1712188c1250ca5 0x74603181d1095a 0x284a191c9791429 0x151a031c06303a2) (w 0x8b443c41d18562 0x108e01e838c87bb 0x278a256c2290f99 0xe1400445538766)) (q (w 0x156e3db8664870b 0x1d7a2e2c08d0f1d 0x24943bd803d000e 0x176e48a81388bab) (w 0x140a30ec03b0e11 0x18ea334c07f0102 0x3441914127824e 0x9cc2274323942a))))) (q (q (q (q (w 0x175638d85d4889f 0x1e62357c3b71411 0x8c20546b782b2 0x21ec1e887c48d77) (w 0x79c32b43d1800a 0x1c071875e8da3 0xd261a4842c8df3 0x195a380c1e30cad)) (q (w 0xd243f8473b91d6 0x13860fa84e08693 0x1d2e23f83510f79 0x195a11ac81f0469) (w 0xd3c37c475f8342 0x26604c88968df3 0x13d23b2c7750011 0xbf41c744f58796))) (q (q (w 0x1940e380408edb 0x2404397404180be 0x1cbe0cf816480cb 0x1e8203bc077010d) (w 0x1da432b477f8616 0x1e5609086828f1b 0x76606c814503b1 0x195a3d4c0d913a9)) (q (w 0x1fe418247cd923e 0x1f3e1cc86a6860b 0xb0c3db88c10ced 0x28447747f181b2) (w 0x1fc2413c0990812 0x36416186310bba 0x156e21a855a8fe3 0x285a419c65d0cc2)))) (q (q (q (w 0x36416186370e4a 0x101417486c090f3 0x18dc3f885c9075a 0x199406c83350586) (w 0x21ee09286728fe3 0x1fc632e88790fe2 0x225635389d70cdd 0x156a3f8c4350fe1)) (q (w 0x112c2248853075a 0x1fc433082c30cba 0xeb416188328ab7 0xa242ad847b104e) (w 0x1fc621a88788ab7 0x15322adc55b1426 0x165408148278732 0x14ac417459581b2))) (q (q (w 0xddc422844c9067 0x223a417c82f08f2 0xe6433f42e185c2 0x1ba40dc84e490a7) (w 0xe64306849b082e 0x230444a867508a6 0x18dc2f4860b0bc6 0x21ec06c82c30dda)) (q (w 0xeb41f2844d06b6 0x10d441982e1061e 0x6e62ad87f10956 0x20ec04c8305024d) (w 0x1fc450987f10372 0x10d42078a188133 0xb7204cc0990586 0x26432d41b990be))))))) (q (q (q (q (q (q (w 0x1f4435d8a308133 0x114e16389ac860b 0x21622adc2270d95 0x162c45c460d9272) (w 0xaa42ad82a68d77 0x101e1d684068ab7 0x1b2e0af80a30fa1 0x1c5443e803912f1)) (q (w 0x162c4bc86ba8fe3 0x20ce18687168d77 0x125e186815d092d 0x17b243cc6cb0fe1) (w 0x324463488f83ea 0x225e0f481e2912b 0xdbe1bb836f0ead 0xc3e1f283e9061d))) (q (q (w 0x80a1bbc2790e9d 0x1f821f2c3e507da 0x36431943e98346 0x165c044885a87db) (w 0xeb42b887c10a06 0x18ce06c84350f6e 0x105c2ee808b13a5 0x18c441b89f90632)) (q (w 0x1d3e06c854d0d9e 0x223e0c0d91401 0x216e0f48773126a 0xea42f885a905ba) (w 0x1f0432b852f0e06 0x43a458c279086a 0x116405788551406 0x1edc1d686310bba)))) (q (q (q (w 0x19da087c0d9086a 0x45c0878855824a 0x1532458c2791162 0x216a45cc399024a) (w 0x16a416e852f0e06 0x11b439385f10d1a 0x22c43398399024a 0x197406c843504f2)) (q (w 0x2cc3a741258132 0x1a36353866f0cfe 0x1a3450a80d9104d 0x10d41f78125142a) (w 0x203a092c65909ce 0x3643db86cf075a 0x43e13c810e8d1b 0xf7a346c68d0cc9))) (q (q (w 0xb6429182b70832 0x7e40fd85a90db6 0xea42f685f10bd6 0x19cc359849b04f2) (w 0x43c42a43df8d1a 0xf7c43d8a15022e 0x2114226835b05c2 0x264092865d08f6)) (q (w 0x22e4335410f886a 0x36421a865d021e 0xddc2d2410f9256 0x126c348899b0c82) (w 0x1c9a092ca050d52 0x49421a835b84f2 0x1a5c24d888e86ef 0xb72092c12506ee))))) (q (q (q (q (w 0x10d40924377912e 0x11341b786570622 0x43c41782e1061e 0x18cc330410f8132) (w 0x197423d82790cca 0x45c4988a12861f 0x17c10443df8132 0x79c0de80f101e6)) (q (w 0x128c195860d0ab6 0x57441987ef0652 0xd6c32e405f8d76 0x10d441d805f0cae) (w 0x43c04c86590582 0x43c225830f00bf 0x1a543db8698837b 0x13f41d6865d037a))) (q (q (w 0x17c293843508f6 0x1d5c0928656837b 0x17c0de886106aa 0x264160844b086a) (w 0x43c1ef852b021e 0x14ac1aa875680bf 0x496160844b0b16 0x1b9c2bb88950d75)) (q (w 0x26408782c100be 0x43e06c86ec80bf 0x1c520dec0d90fd5 0x22187c87d0072) (w 0x80c23d83c90d96 0x14bc29387490c26 0xca602f80990456 0x106c18280a300c5)))) (q (q (q (w 0xafc4d5435581b2 0x11341b78354857f 0xca41f282e1105e 0x1a12170c05f0132) (w 0x11c51486ff079e 0x6c207805d12ae 0x195c3e88305136a 0x28c4c381850cf2)) (q (w 0x2bc06480f101e6 0x21e443e87f10e2a 0xafc17082c1024a 0x36402f83290132) (w 0x11e4a582708037 0x41a02ec0d90205 0x3641fa405f81b2 0x3c606c846e8133))) (q (q (w 0x412079c0d908d5 0x364084410381b2 0x41e06c8424820b 0x11b2084c0d90841) (w 0x364234412581b2 0xc1606c83fa85c3 0xfe2194c0d907f9 0x364213435581b2)) (q (w 0xdbe06c83f686b7 0xe0a1e7c0d90e21 0x3641c3438381b2 0xf7e06c86de870f) (w 0x1b3a1f2c0d90acd 0x3643ec43f581b2 0xfe606c85aa87ef 0x15c21fdc0d90ac5)))))) (q (q (q (q (q (w 0x36431843fd81b2 0x108606c86368837 0x1fb2212c0d90a69 0x364403442781b2) (w 0x113606c88368897 0x52234c0d91091 0x364378401581b2 0x11b606c848a88d7)) (q (w 0x1172237c0d910e1 0x3642a6445d81b2 0x128e06c85fe8917 0x5e2291c0d90c59) (w 0x364369417981b2 0x143606c850c8a57 0xfca29ac0d90c49 0x3642c243f381b2))) (q (q (w 0x158e06c89f88a9b 0x281a2b3c0d9117d 0x3644f5457181b2 0x144e06c85128aef) (w 0xb422c2c0d90f01 0x36403142d181b2 0x162e06c8a2080c7 0x27ba26ec0d909b9)) (q (w 0x36451645a581b2 0x16ae2eb830481b3 0xca22f6c0231309 0x26e432445f18e72) (w 0x68407384c68bff 0x32e09480ca8c1b 0xb6c22981e91285 0x4941b584e28c4b)))) (q (q (q (w 0x18b61ce85e90c16 0x492318c0a31191 0x29a319c3950872 0x3c2053c003000e) (w 0x1c42d646378bd2 0x5a40e9407187ae 0x4c0b488f487af 0x75c0ea80690062)) (q (w 0x15ac2c3805f0206 0x18bc092405f8476 0x142f787ba80d3 0x133e0c784ce8b5b) (w 0xb6a1ebc3d71385 0x17e2d482dd00be 0x4c413a82af05ad 0x50c0c3818d0a86))) (q (q (w 0x161c0eb81d5027a 0x3ea0a1c2c50b52 0x15ac1fe405980b2 0xda2082c10501f7) (w 0x1ec4299418781b6 0xda6163857685af 0xe222a1c18f0895 0x24b21c4c325063e)) (q (w 0x10c22bbc13910ee 0x1e415545ef81be 0x5643b042298452 0x13da317c26f04da) (w 0x218a27bc19f122a 0x1f5443e826d037e 0xeaa324c22b0fa2 0xa04137467980b6))))) (q (q (q (q (w 0xa0604f80d7130e 0xb2a346c3b30379 0xecc1ad46cb8bae 0x172c2b581028d9f) (w 0x6ac00189668da7 0x1b7e0ef86568357 0x195a373ca1b0cc5 0x1b4c1c146ed8e1a)) (q (w 0x1bc6087885c8da7 0x1a3a0cdc0db0335 0x1bae37586a10a9a 0x168a37fc3b30651) (w 0x492381c2d9021e 0x6841bb4711886a 0x1ce62a584248e4f 0x1094378854b0df9))) (q (q (w 0x1bf62eb83288a97 0x14e23a4c1f50de1 0xd34219474f81b6 0x1e0630184248eaf) (w 0xe341c7834111d1 0xe8409247b18e0a 0x1f661cc80f08f6f 0x10823f5c15d03cd)) (q (w 0x179c15247ed8b92 0xcd41ad45e7854e 0x1a64403c3b30fe3 0x1a22407c6950d22) (w 0x19fc3418687100e 0xd761ae833c900f 0xb4006818b0f1d 0x15a42268103052e)))) (q (q (q (w 0xb0c20d859b0842 0x104420985b48317 0x166e2d584208823 0x1fd404c45ab85de) (w 0x10b44a0842e904f 0x26cc08c85ce905f 0x11ec3f3411981fa 0x684432815b1186)) (q (w 0x26cc20d4837833e 0x1e063c084b69093 0xff242ac9b30de1 0x85c225480d901a) (w 0x74e0fa81d290b7 0xefa42ec2af1121 0xefe182832907aa 0x9dc15889d90205))) (q (q (w 0x14ac2b5808f04ea 0xf561fe83df0de2 0x274414a82af0a7d 0x273c2af48618202) (w 0x834430844d07f2 0x131a2afc3fd0a9e 0x157a430c3510346 0xac413b804b00a2)) (q (w 0x168c16d82dd07aa 0xd344f043d5821e 0x21c61a686c890c7 0x6840f181710e19) (w 0x1f4e43b87d290f3 0xf9202cc05b00b1 0x7d448c43e5808a 0x1774424487b83d2)))))))) (q (q (q (q (q (q (q (w 0x22562268654911f 0x1cdc1fa88f706a9 0xbbc37f489787da 0x1840e081a88dff) (w 0x70639c84e480c3 0x108239cc19f03cd 0x1d2c47f48b1858e 0x22e60d084c28e97)) (q (w 0x1692056c0fb0159 0x16a432045a58586 0x22fe0ff86569177 0x41607e892f0209) (w 0x8223b9c7731319 0x9c2460c2a30c22 0x68c3b448c98542 0x68e050853912da))) (q (q (w 0x23023acc7590e7d 0x67c39c87af04ce 0x1c3aa877301b6 0x248c32a892b0a72) (w 0x187239cc2c30cb6 0x1e9448b47738006 0x195439c81150226 0xe43b4861c8e73)) (q (w 0x108c02d81e48c3b 0x444031876902b6 0x27405085390c3a 0x25a402d82068c3b) (w 0x5644a9865a8f4b 0x244c00448c18586 0x6ac1a680e891cf 0x239c00281e71192)))) (q (q (q (w 0x239c18481151182 0x1d620d5c1151182 0xe341c781ab0eea 0x1e9409481ff00b6) (w 0x6ae30e81150226 0x18740d588c103c9 0x24ac49186550e72 0x56c32b41ab8cba)) (q (w 0x6ac07e89b283ff 0xe441b6838e8357 0x108c10382aa86db 0x26c43ed82708c3b) (w 0x1f540df822b1052 0x1ce6101808110fa 0x45c001882d12ad 0x8c01087d08eb3))) (q (q (w 0x12543f784a88f4b 0x14a443e46e18dc2 0x11ec3f384ff0856 0x20b6001822b06b2) (w 0x1c5415582c112e9 0x20b43d0861f097e 0xe3c1b683910dc2 0x8ac00f80a3013a)) (q (w 0x1b863d280050006 0x12fc48582bf0271 0x8ac1388155130e 0x21f419684fe90fb) (w 0xdb41c8882d0956 0x8ac370827102be 0x1e242f346e18f4a 0x13fc28885290f8e))))) (q (q (q (q (w 0x1b8432e45118456 0x8a40df86d68bcf 0x1f1e36b80088dc3 0xdbc2ec85a90c49) (w 0x10542948203075a 0x11ec3de865f055a 0x219418780890a22 0x80c40480a68407)) (q (w 0xba4288847b0f7a 0xa7c0d2803d0722 0x80a053c30f10ca 0x7d427184c9098a) (w 0x22ec30a82e90076 0x8ac15581e70cae 0xe4450a886504e6 0xaac06880db0076))) (q (q (w 0x8ac30e8393014e 0x25a40fa8656814f 0xdbe16d820383d2 0x10ec09245118b46) (w 0x1a0c1b785a70e4a 0x1444366805d0236 0xe4c18782ad142a 0x38c06d80d1015e)) (q (w 0x176044822b0c3a 0x1c2423d84030fcd 0x222409c411b8722 0xe4408d8157091a) (w 0x1f5440181bf007a 0x17618780a700ba 0x29e3ea81bf0fb5 0x46e115852909fd)))) (q (q (q (w 0x123409c898f0f95 0x29c01d83910236 0x9c41368173049a 0x176115830f00ba) (w 0x2439c824f050d 0x9c4136817300ba 0x12fc38440a78456 0x20dc0ab81a9037f)) (q (w 0x4e411487e110ca 0x2439c82510dc2 0x17405387c70236 0x6a423c81be849b) (w 0x94412682650f12 0x2439c82290dc2 0x29c3e3811b0fc2 0x6ac2f3865d00ba))) (q (q (w 0x29e14f81e280bb 0x135408dc137121d 0x105407941378386 0x70e20a80f0837f) (w 0x8a617183c111d9 0x452126c0df135d 0xb0442b42518dae 0x1236003882886df)) (q (w 0x12b226ac30f0f8d 0x1d9c1a444ad800a 0x1446001894e8693 0x74a2e7c2c30b9d) (w 0x1d444d941d3858e 0x15c616185708bb3 0x1652168c0fd05a1 0xb0c1f942cf859e)))))) (q (q (q (q (q (w 0x165606d85d487e7 0x133a27bc0db09ed 0xb2402f44cf8366 0x76616681d880bf) (w 0x60a164c09b0b59 0x2241aa45ad8032 0x24d40bd8a248bab 0x19ea2f3c30b0e2e)) (q (w 0x14bc153461584f2 0xac007806e8a5f 0x16844d2882b056e 0x15ac2cb82d908ae) (w 0x1b0c395406f8b52 0x18761a4800888af 0xe32361c705110d 0xd6a1bac6c906ea))) (q (q (w 0x2bc07b46e1924e 0x238a07bc35b0212 0x195a084c8db02f6 0x2fc34d47098fc6) (w 0x1fc238bc67f0d4e 0x8bc281472b817e 0x5c440c45038792 0x3ee07d81028e73)) (q (w 0x1a3a3b3c9b30a55 0x7f431f47c784f2 0x1d4c0bb88648c7f 0xbbc04c4177829e) (w 0x1f2e0948a2a8ea7 0x1e6e218879b0865 0xd4c204879f085d 0xd4e37283c71016)))) (q (q (q (w 0x19523cfc6bd0a55 0x1f56139826d0142 0x197a076c31901d9 0xc6620784151302) (w 0x1a62306c60d0cad 0x11cc40b47a38f46 0x2d433647db85de 0x2d64ce869f0166)) (q (w 0x159a405c2b30cdd 0x27fc34a4819831e 0x20ae4a686569053 0x1252416c97d0cad) (w 0x20de0ab886502fe 0x138a42bc8790cad 0x1f6c359487d83ea 0x1212444c6b50d5a))) (q (q (w 0x1448e488d911a 0x5bc0b484869177 0x8b403c873e82df 0x121e23c8668845b) (w 0x1a8240fc81f0641 0x1a62460c6a308e6 0x105423548db9252 0x22141c482e691c7)) (q (w 0x22162e483868713 0x1c4e2608713098d 0x1b8e46986e305cd 0x234e08b8a2b1425) (w 0x239e1d980bf06b5 0x1e0c06a81230de1 0x7940f482730f12 0xa84010826891d3))))) (q (q (q (q (w 0xdf402e879b0722 0x198a134c15903ce 0xe4c272896b0a1a 0x43c30589890f2e) (w 0x79c0cb81850356 0x11fc45381e503d2 0x5641be805d0e1e 0x23a4134832f0cce)) (q (w 0x1740ac824d0356 0x15b419e426986fa 0x19d21b0c3610376 0x12cc23983d70572) (w 0x14d4017816906c2 0x180c1fe858703aa 0x5a611d81ab084a 0xcf4326836300ad))) (q (q (w 0x170c0b7816d06ba 0x13cc1db85450312 0x12bc0c882a50416 0x10942fe8169030a) (w 0x1bc411d841b0c2e 0x15e0d5852b055a 0x19440b4c04500bd 0xff402b816d8d12)) (q (w 0x162202bc1230356 0x6140c482a5076e 0x17f4239850d02de 0x5be20d8617084a) (w 0xff40b781690d09 0x14ac15686f10476 0x6240b7864c8313 0x8ec32f83fd02da)))) (q (q (q (w 0x15c29582ad0de2 0x35406f865f0246 0x5b202bc1ab083a 0x6b42ff83d702de) (w 0xaa40c281a903aa 0x1bc4295823b055a 0xff42c3865704a6 0x1e6c4d7832f12ae)) (q (w 0x1564005825300ae 0x195c23f88a71162 0xdf402e81ab04d2 0x15e134865703ea) (w 0x474091c1f302d1 0xff402b864f0d0e 0x6ac1348657049a 0x21c41d5405786fa))) (q (q (w 0xe343bf847d1002 0xdf402e8057069a 0x8446484c680af 0x1e843cd847d0046) (w 0xdf402e834d0efe 0x6ac46988e282d3 0x5b61c9865f06fa 0x1820b7c01d071d)) (q (w 0xab40f282a90c7a 0x9cc378870303d2 0x8c00e802104de 0x3541be81ab071e) (w 0x234c02b816d02d2 0x18240958040803b 0x5b400e816f049a 0xc02b80050006))))))) (q (q (q (q (q (q (w 0x28a40e0401d800a 0x195c3ba84990726 0x22a4453847f0e1e 0x1061be805d0356) (w 0x15e020817f094d 0x611c806b0001 0x17b41c783270949 0x21f202bc04100ae)) (q (w 0x11f443b89fb0992 0x182c32b838f0726 0xdf402e81ab021e 0xdb41ac870f1022) (w 0xc2f68391003a 0x16b44c440418082 0x814020813302aa 0xdb41ac870f00ae))) (q (q (w 0xc2f68391003a 0x1ddc110881a8083 0xc0ac870f0f12 0x28a43ac86f080af) (w 0x15c32b837d0356 0x10600e804104e6 0xe2a02bc6bd0de1 0xda449e84dd073e)) (q (w 0xfd41b28661086e 0x6ac087860b08d6 0x1bdc469801d06fa 0x1dd200ec6570cc6) (w 0x1bc200ec01d02da 0x7a43f188d30fa6 0x740ac89e903ca 0x761be81ab0082)))) (q (q (q (w 0x22da020c12307f9 0x28c11e4061800a 0x4ae00186b68247 0x1f12099c9cb0cad) (w 0x1f432441698146 0x8ac3f3861f0102 0x1f403c875682db 0x5fe001872e82df)) (q (w 0x6260f481f50e01 0xaa209ac1350f85 0x1d8c0b5852d0076 0xb1c2a5846a82d7) (w 0x7c228419183ea 0x6b60ae89c68353 0x57e0af881f04dd 0x60619581810951))) (q (q (w 0x7ce1e487070819 0x8ae0ac87230229 0x7ba063c0c70219 0x4364aa84f7033e) (w 0x31a0f7c36d05cd 0xc1c0f740c78252 0x20720f7c8350786 0x8e63c882710e72)) (q (w 0x1762126c5391365 0x8e2134c27102b2 0x23ec004423983b6 0xd76247832b8ff2) (w 0x69a1b1c3931291 0x111c4c141a790c6 0x1134036835a8717 0xeae21085e30172))))) (q (q (q (q (w 0xcbc21a80690705 0x10b2034c433085e 0x1b3419785e90e22 0x1a405781030da6) (w 0x3b62b080ec80d3 0x1c321dbc3670e15 0x91439f4433803e 0xe4401e877688a3)) (q (w 0x5640ad8062894b 0x5be0b78008894f 0x5c60bd81710929 0x24ca0bdc15d0e19) (w 0xa341fc41c5838a 0x14ca257c44d0e06 0x7141524559855a 0x7160ad81df132a))) (q (q (w 0xe020efc7990cad 0x36c08643818fda 0x15722b0c09f021b 0x241c333455d8436) (w 0x119c1d786be8adb 0xbbc2d583290826 0xca621085d70b92 0xebe21b84390e85)) (q (w 0x224161800b0651 0x314089865b0012 0xc4431a81110192 0x123a194c1171426) (w 0xca432f832b022e 0x45c0938a130622 0x284c1ae83108653 0x31a195c117024e)))) (q (q (q (w 0xb542b340c78b72 0x1340c680c10286 0x10e41ca82e0809b 0x134498865a8183) (w 0x1e62026ca13022e 0x44c004801f120e 0x195c08880c9018a 0xfc406087f5009a)) (q (w 0x45c17482eb05e2 0xecc33383b51426 0x11940158106809b 0x30619b86bf070e) (w 0xe542338841104d 0x25620a1c6bf072e 0xcd433288430a4a 0x1340608143065e))) (q (q (w 0x17242eb85e3018e 0xff408784210bd2 0x284c18886591256 0xca433183ad024e) (w 0xcac32f83b30cce 0x44c2ea865e809b 0x6f42eb846306ba 0x284c4b0892b0842)) (q (w 0x1340be80af022e 0x49c509831112c2 0xfc013404d822e 0xb9a013c3a306da) (w 0x213a01fc7050eda 0x241c182866305da 0x41c255866708c6 0xcbc1ac83d30d9e)))))) (q (q (q (q (q (w 0x1e5c1c883930e0a 0x22420e8117004e 0x197c004801f0042 0xd7408980af018a) (w 0x175c2f187f91102 0x197408784210c16 0xc444b0892b009a 0x9e08b81271426)) (q (w 0xc4401380cb0cc1 0x199a013c1271426 0x59432b404d91e6 0xfdc1ab80f28183) (w 0xad41098294818b 0x16c44508380818f 0x654244857f05e6 0xfb42fd83350f02))) (q (q (w 0x91c43c85da8197 0x227c33340f38342 0x50e45d8666824f 0x19a427f85291025) (w 0x18fc42a417d845e 0x14c07d418d8c2a 0x270411189ba81f7 0x205c3504195932a)) (q (w 0x85c0e7880c837b 0x199a109c2cd10b6 0x88c3334295878e 0x89e11386668447) (w 0x199a15ac4ff0ccd 0x140433342cd89fa 0xbae23c866685c3 0x11fa178c7190ccd)))) (q (q (q (w 0x13ec33342f389ce 0x8ce27382328623 0x199a194c50f0ccd 0xf0c333432b865a) (w 0xcde1e28666865b 0x199a1abc3cb0ccd 0x8bc33343598792 0xe8e273847c845f)) (q (w 0x199a1dac8030ccd 0x1ff433343c38fa2 0xf1e4228666878b 0x21aa1e4c8430ccd) (w 0x18e433343cb89ce 0xfde45e866687e3 0x199a231c86d0ccd 0x139c0b1424b8496))) (q (q (w 0x1196273886882c7 0x10a2233c4e70e79 0x204c333442989ce 0x11f64c0866688f3) (w 0x199a23fc97f0ccd 0x184c333448f930e 0x13f638a866689f7 0x199a27fc8650ccd)) (q (w 0x23bc3334501908e 0x14963f286668a1f 0x199a2b3c9a90ccd 0x139c0ba448d891a) (w 0xf9e27383e682eb 0x199a2bfc9590ccd 0x139c51b43dd87ba 0xf4627383d08b13))))) (q (q (q (q (w 0x16522d6c90d0ccd 0x139c11a459589ce 0x16c627386f8846b 0x199a2eac6690ccd) (w 0x1aec333401b8036 0x176e37286668bb3 0x199a187c30f0ccd 0xafc333455b8ab6)) (q (w 0x1960328666857f 0xb9227ac4f50ccd 0x139c14242e589ce 0xb5e27382d6850b) (w 0x199a2f6c4e70f69 0x139c40345ff9212 0x4de27381368c13 0x199a02ec05d0ccd))) (q (q (w 0x139c3ce44d589aa 0x187e27388aa8c27 0x199a31ac4e70e95 0x139c08d46398f4a) (w 0x18f641b86668237 0x199a1a9c3530ccd 0x140c33343198632 0x5de0bb86668a07)) (q (w 0x199a0b5c16b0ccd 0x7cc3334487890e 0x18fe371866683e7 0x199a030c4e700c1) (w 0x1f7433341ef83de 0x8b6116866689cf 0x199a0b6c16d0ccd 0x5f4333464992c6)))) (q (q (q (w 0x6560ca866682fb 0xac414981af05b5 0x9dc13a82550a7e 0x74a13ac54f0b52) (w 0x9de34f86b5031e 0x4e2149c09f0455 0x78c23d81970ace 0x1eac152465192fa)) (q (w 0x45c16283f48ccf 0x44c20782930cb2 0xc01185c1013e 0x4e40e485328cd3) (w 0x199c14e822709f2 0x19a421a865103b6 0x5442e087bf0c3e 0x14001815d0046))) (q (q (w 0x5e20edc8c701be 0x19640ed81e503d2 0xa4c04f8113022e 0x76e23989728227) (w 0xaa2149c61f0f7d 0x18a214ec4790e3e 0x2223cc0d70226 0xa543bc41138226)) (q (w 0x11e43c281128c53 0x44c2b087548227 0x1ef451780088227 0x158642f86f088f3) (w 0x1946044873f13e9 0x19a6351846d0d41 0x195a33ac49b12b5 0x9de09d815b04ee)))))))))) (q (q (q (q (q (q (w 0x1a8c3508a0f0d1d 0x1ade1cf898a8d13 0x11ac1fa82af086e 0x1a6a35dc6f10e06) (w 0x85c2a146bd8b16 0x22d439b83ec8d9b 0x1b8e01786ce8da7 0xebc29b80bd0206)) (q (w 0x24423583f5062a 0x178c2b486d3011a 0x118c30e46e58842 0x1c1e282851e8df3) (w 0x96a2a6c0450a99 0x19ea12dc25d138a 0x1c2e3478695015a 0x23f22c2c4150b09))) (q (q (w 0x84c082431f863e 0x4f40f881d68427 0x4f607f89d10a7e 0x1342ea807b0a49) (w 0xf84237407b8496 0xbb424241d78762 0xecc00a424b8636 0x8ca00ac3af0b1a)) (q (w 0xa9c07a824900ea 0x1cfc150876881eb 0xbb606d84668467 0x2218dc70d05e5) (w 0x6b4004417b82f6 0x56c18d86fa88df 0x5ec179846e8637 0x3bc418811482f7)))) (q (q (q (w 0x1406b89c705e6 0x195c18d82ed02f6 0x35c3d5825081df 0x3bc0a9815d0012) (w 0x3be32b831b05da 0x14ca0bdc27905b1 0x4ac0314251886a 0x9e420a84dc85db)) (q (w 0x18605180608637 0xf42237c6b70915 0x7dc2a643d18146 0x11602283de8a9b) (w 0x255c31d837d0356 0x7ba386c0890caa 0x3da0f7c6350fde 0xeb41ad80b5025a))) (q (q (w 0xab41518661111e 0x3dc4ab876681ef 0x7a40f38267006e 0xd3c01e803b03c6) (w 0x1f420086310012 0xe44197870d0cae 0x5d403140f78caa 0xcb417984010c62)) (q (w 0xd4407b838f0e0a 0x100431880090722 0x1bdc1aa40f780fa 0x6ac32f83ed0e6e) (w 0x3dc1d6808906fa 0x4b637e842081ef 0x1f407b840312f5 0x78e0fb83e481ef))))) (q (q (q (q (w 0x292054c0f70151 0xcb407b807d0d86 0x47c0f141f78152 0x1694341864b0efa) (w 0x78e32a89570cb6 0xa0c0c184d30271 0x99e0f18567040a 0x81414181830ccd)) (q (w 0x99c0f184bf0622 0x640fb80890cae 0xc9c1c8801f0ada 0xcb4201836d05ce) (w 0x1f407b80a5110e 0xcac15a40198152 0x79425581350462 0xe4400f81f7119e))) (q (q (w 0x6421980a90806 0x6603e80f7014a 0x217c2d289970cf5 0x7e04484330cb6) (w 0x195c0c1c85f0e91 0x6ac1fe8597003e 0x3dc052866106fa 0x1e84509801900fa)) (q (w 0x2a200cc0a90806 0x19d4327401f8e8a 0x5141f685fb0a9a 0x193408f8044814b) (w 0x255c34583de808b 0x22432b8045014a 0x12c40d98488808b 0x1eda052c1cb096e)))) (q (q (q (w 0x193c0618545087e 0x13cc10c8217014a 0xfb430c810f0bd2 0xac373841b0c02) (w 0x2c4ab83df089a 0x6ac17988ff0112 0x11432c800906fa 0x1f41d6837d0356)) (q (w 0xb9c189832f083a 0x230c47f83c10682 0x64179801f069e 0x116054829501ee) (w 0x100c0228705071d 0x19f2022c0a90782 0x12dc10b81850c26 0x1dc430c860109e6))) (q (q (w 0x1a1c34283ed0836 0x230c47f80450cf6 0x7c197842b069e 0xdf40d5829505e6) (w 0x2a407b807d075a 0x1f443f401f8032 0x100c3bb404581ee 0x2a40228019003e)) (q (w 0x7e174812c8033 0x226a022c35b0cc1 0x28432f40a58806 0x6ac47180a98032) (w 0x30e013839306fa 0xe3a07bc5d10c6d 0x2a41d68089003e 0x7e061837d0356)))))) (q (q (q (w 0x1e5c1aa839301ed 0x22432f80ab0dee 0x2a600f807d075a 0x2ae00c809f1099) (w 0xdf40d581830181 0x30600c809f003e 0xc9c23c86790221 0x492061c88302c2)) (q (w 0x9e421a825f0b1e 0x196403b861101f2 0x44409a8209025e 0xdf40d584790f5e) (w 0x158203bc32d0726 0xfc03b86571452 0x4ec06182f3065a 0x6ac060889903de))) (q (q (w 0x7c03e808906fa 0x640558401013e 0xec1a28037007a 0xde05480ab06a2) (w 0x7c01084030fad 0x1bda01bc0370722 0x11201fc019013e 0x174c2ee8111015e)) (q (w 0xeb4044803f06aa 0x27c01b865f022e 0x44201fc32f0032 0x841c8803f0856) (w 0xdc08b8019109a 0x7f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35363220289262872636243974),(10,6936868841488946826899891111444552),(12,116012369559703),(13,995415378846400626),(14,963884132261617799),(15,116012369764503),(19,33),(27,116012369502240),(31,116012369502346),(32,279249017567961105),(35,7932924208295196278922),(38,1017933926738837618),(43,783705504160874528),(44,66498631664601462463430801),(46,102816619053134),(47,15975096566455256473614),(48,7932937721842857205875),(49,15436537990),(50,69823546729544850863652978),(52,542281208764361198688587210766),(55,71946777681973695237281626077134053405),(56,28110587807869520008265734),(57,916177787583101432530488442964),(61,8338914727845095194738),(74,113260301500449),(76,1540279456911474758),(82,64987548262618518038700171),(83,851283145722814619),(86,3357586677029776121870),(90,8043618172539943247899),(98,12987489698381862469664),(99,11585073224685896048666),(101,9774940821433947097956886708803946875298016018442),(103,120410617389210),(108,193519952322577),(115,65893947393870761792094364),(118,71281717476027459592656562891572617242),(119,1040434328931033134),(120,193519952724000),(121,129205167055002),(122,544750443698991235197847158899),(125,2914864812663677116442),(129,10551816850933027127310),(130,247715023680618510),(131,1558296054712582170),(132,1040455770481967273),(133,118209916428351),(134,6899870500923471126662),(135,3383358),(137,118210050777247),(140,1441184320109928477),(141,842273197487636595),(145,118211393020039),(146,193520221159456),(147,842266599142613106),(149,1053944579668435079),(150,391858252256100374),(152,222104838832168),(153,100617126207534),(154,12148154512),(155,8744810645413869043827),(158,50179614486465122696923941129662160906),(159,31131758528153741401669642),(160,1612345298024587305),(161,8486470661086043594866),(163,25995004526041467670028294),(175,1040455771018674311),(177,569508639874179046496250413171),(178,1035927981598785670),(180,968389382498607239),(181,8671010148973158686834),(182,8338910223695779127410),(183,8670956116771471442054),(184,127006882013353),(186,1040455773166624883),(187,8670811988390866919538),(188,3691380768),(189,1441185969646002208),(190,124257364500594),(191,1035930730847658123),(192,1908873),(193,100059719262240),(195,1058448728715944075),(196,1392689),(197,2170366398229017461856369264246802),(198,819742003263963166),(200,5369094176),(202,8523224525002308198514),(204,129207784300717),(205,842273746907816075),(206,126454441230369),(209,8670902060383414247575),(211,8670987648569691291822),(212,127008760848519),(213,639039),(214,127008761045127),(219,121509928059024),(220,1441251940477829152),(222,13208904686951492796474),(223,193520221216800),(224,57179973861424),(225,193519885615136),(226,8523238035801391882410),(232,1842005786659029032),(233,166029410254886),(235,4243192540849809039422),(236,463901001343385614),(237,109412029908202684592807978),(239,1053944578527281198),(240,96768768655403),(245,1918682085888138297359),(249,8523364136589078978674),(255,127005875298350),(257,10403012657),(259,114363102093451),(262,17833685210871661313736710),(265,34758794277445106609111062),(270,1040455771018821678),(271,26296202859679909463449626),(273,100617462112370),(275,102816485367922),(276,120410953392282),(277,6899906538517120073863),(278,8523220017003292156018),(279,102816350888050),(281,8523238035801190391958),(282,8523413677836462268531),(284,453139555803097756709925568650),(286,118211392749703),(287,1819518574713471015),(289,126034796609696959604080660),(291,102816485294234),(293,13208332681419567013961),(294,100615448510527),(296,134156257820765),(301,6288274916705013683695291581448232),(308,56524034377051842955886655),(314,8783244018592185925225348939857943),(315,747786514412194790885234630746),(320,64986662715332832934453383),(322,6936818044912748806259),(328,1058470171944280203),(329,65894464024291018871464051),(330,120410953375858),(331,1414163272302936090),(332,94904624852840169098043423),(334,6936818041062712983666),(346,134155586650226),(349,2250764014361208225820),(351,1058448729051603058),(356,8486470661088258408595),(357,12618090910408166268998),(358,134155586912370),(359,16926990787607296603275286),(360,708163969013839053447290413078),(363,8707854111269780349043),(367,216059672625224),(368,134154512908402),(370,579422134970316159343226077299),(373,129208120270962),(374,1053968769125638319),(376,842271545871089778),(377,15705333875),(380,129206576603275),(385,1040450275608436886),(386,1540279456911376406),(391,846779546564911218),(392,124808731189362),(396,120405583872089),(397,47832917008416),(398,120410416431258),(399,127008157278374),(400,127008760987814),(401,842260002139848737),(404,16443416690),(405,134704066871402),(408,27506161805062804009533446),(411,117112149532786),(417,1058462474557808840),(420,1053963273782313099),(425,8670960626972531286130),(426,1540279456911474710),(427,120410684416114),(428,118211661160562),(429,1558295504352788506),(430,968361891486474385),(432,269898132273184108093777444874),(433,129207314800721),(436,4026916896),(439,120409074057373),(442,130306356666570),(443,11806704430571552440352),(448,3948013103325702045758),(449,1504246261309063182),(450,71031291808897980798419078),(451,1504245711217672206),(452,1058466323519627468),(453,120410080764061),(461,202317119479825),(465,15436898419),(466,8080642294766793973914),(467,14027440272),(468,193520221151264),(469,3357640721874572009491),(471,213311497658440),(474,8670811988389457387634),(475,4021867634162894471208),(477,14942268070955837972498),(478,34457559077345613054541842),(479,846853145309220564801958363154),(481,842273746773524594),(482,945869733147590762),(483,124259244089458),(484,1062978720179503218),(485,8523233532200489115763),(487,1855527031102898208),(488,8043748803868984664179),(490,23878572599396683990958111),(491,50180425800181940729301195231133532202),(494,1017933924591100018),(495,279240771163570190),(497,119311441748175),(499,1103500118286581875),(500,8670938089180433309847),(502,3440702),(504,9003029041347177382002),(505,3394610784961363705887),(506,50583440965664),(507,8080646800015688802418),(508,279253966913945622),(509,63777580499000),(510,3539006),(511,14094090329),(515,972895727079022663),(520,224306345467980),(525,3407934),(528,3506238),(529,114363102224523),(530,3473470),(531,827042477460455760500823244872),(532,121510196109427),(543,224306613780509),(544,3431499767861029175324),(549,32438948806682),(550,279240771163602966),(551,824256598410469415),(552,8523229028602338467990),(553,175925887361056),(554,1288061931101593622),(555,8523391176882903441610),(556,12765628834750780792858),(557,12765628834200420605963),(558,32438814507037),(559,183623744045070),(561,990912325082046578),(562,6863013045421294633075),(563,6899902034917157068915),(564,1504253408134668358),(565,48383880839200),(566,4243233078742872473638),(567,3394579246019607142432),(574,986407080079450226),(575,1099002568590942322),(579,1058472916428152946),(580,17531121683048928624328710),(581,50582904094752),(582,134150553231474),(583,842274297670066290),(584,1040455771018895529),(587,1040455773166362759),(592,3506207),(593,63778587344958),(594,1053962173465280683),(595,12282355879),(598,8486344547653704138899),(599,18740527172059267785285654),(606,130305953980587),(615,13429720619805338624043),(617,129207784399021),(618,6936818045460558168178),(622,48382672830496),(624,202317388120111),(627,986407080079573106),(634,990912325216264306),(635,842272098110136459),(636,16443400371),(637,1099002566443196530),(638,846779546565165170),(639,842274297670320242),(640,124256962101362),(641,1017931725836279922),(646,4243233078743140909098),(647,8338874179505261527154),(648,968376736504078475),(649,513466988275154976),(657,32989308665882),(658,986406526230118514),(661,34088887386144),(663,121508585685146),(666,279249568330498086),(667,213856219643910),(668,100615985488010),(669,216055242899462),(670,3288653839),(671,213308745809960),(672,2250764013811452411932),(673,481917599077490714),(674,224851335921670),(675,224853617901608),(676,3449143),(677,400864351462228000),(679,3547451),(680,119311240388806),(681,111829881547431942942285874),(683,23575750664013640577925126),(684,134156258082877),(685,6936818041063652671602),(686,284752203117718200870749945862),(687,10302713765686417444850766893100908550),(688,100059719270432),(689,409869901449396250),(691,124257364779122),(692,3514655),(693,3547423),(695,216057524879400),(696,3959816221),(697,127008023109782),(698,3187043),(699,842273747176341672),(700,162181455118376),(703,1099007517198532722),(704,986391134678106271),(705,3383599),(706,56630687809592),(707,3547439),(708,7785363769252576936051),(709,48383813730336),(710,3187015),(712,3039543),(713,102814874558598),(714,542274563620424977696712343667),(715,3547447),(716,18740564079054366466899994),(717,396364600662540310),(718,129207784136843),(719,206715971493944),(720,10551929453568162258970),(722,409860003831472150),(724,3547457),(725,3800425643785434152982),(726,842273747377414258),(727,3219787),(728,8080637788417044865139),(729,222656742391880),(730,224306009833544),(731,3318099),(732,117659959222411),(733,15052930516600733884422),(734,32039633624114613744893962),(735,7896044177063005339680),(736,972895730300936330),(738,215417284494804797527227973638),(739,3481935),(740,3514703),(742,3187027),(743,1441184320109936669),(746,124255217016946),(747,3514711),(748,6936818041062914310258),(749,990912328974811250),(750,3416411),(753,3514715),(754,1040449725516931207),(755,127007485976711),(758,1103481976277581939),(759,990912328102273183),(760,1292580927314640918),(761,4026990623),(762,1000367381624130189909299658792),(764,3023207),(765,3449191),(766,3481959),(767,1058473471284396146),(768,3416427),(769,3481963),(770,4021867640762111950892),(772,7018293144695921463842028973703194),(774,581900130816564151433211117614),(775,14295900304),(776,12685009069),(778,100066161795102),(779,3416435),(780,3449203),(781,113643233369846693596069960),(782,8634067138824708964486),(783,981904029939548275),(785,1058466873409683663),(786,11806956639297510801440),(787,1842020078430904330),(788,70730241089747271422132338),(789,8634098644228005576842),(790,226504563097632),(791,6899911046515867697290),(793,1585317101915709472),(796,896319142465953906),(798,8523287577596651708530),(799,1058472920589369458),(800,175925618925600),(803,13825605713),(804,824250001945419890),(808,571994192503022884788084400151),(820,579425458482892557694504747046),(826,1612351895698726950),(836,7261682063565781206096727329161263),(838,4243165518152533000218),(841,117659958714422),(846,117660227149882),(855,34759827421229969580310534),(859,46184924610609),(861,3357703772271167340576),(862,7600896276281699024928),(863,1504246261309063238),(864,183623744045126),(866,26599319789814406535397398),(867,13893189713),(868,13893189833),(869,15827824379233628250182),(870,4243233054552609906714),(871,12765664862997775466522),(872,11409866798),(873,4243161012903638188054),(874,102816283074587),(875,103366643605651),(876,113813212446865),(877,3449209),(878,418874351254118429),(879,96768433111086),(880,12766200791353097052186),(881,104576326557677773400432651),(882,284753715345052505217809252383),(884,202317388120143),(885,747786514375157185341655736334),(886,129205166981166),(887,206715971493976),(888,34088618950688),(889,118761685672083),(890,86871082934302),(891,1753177),(892,70730278001252016575266930),(893,127008761110703),(895,103367400792108542871592982),(896,11812552750),(897,34088887451680),(898,116562259992721),(899,206724628545592),(900,102815948218414),(901,539798078894364325772527927310),(905,581900130225781883587889848334),(907,8043708259925788049435),(909,118209782210714),(910,170427993702438),(911,842269349062525062),(912,102816283861146),(914,3514721),(915,96722736381154319212675104),(916,3099395317540793450536),(917,104576031409769848825667615),(918,120410416455834),(920,3481903),(921,1666447868322136114),(922,986388934379520134),(923,3449175),(925,11408883751),(927,1040432131183337622),(928,14832853192),(929,213310893555784),(931,11437499272096421175334),(932,34088618942496),(934,120409073901718),(935,842273746303803543),(936,102815008776326),(937,12618036865563303231567),(938,102815008735371),(939,1058466323049865370),(941,102816619585650),(942,126451555590243),(943,129205167022126),(944,842273747645841542),(946,1040445877024604298),(948,127005875364010),(949,8486484121853924925523),(951,196819494158374),(952,8633787858466026315806),(953,1035945575932190859),(954,127007553347719),(955,1053962173465280650),(956,8634062630277010899082),(957,6936818045460759527558),(960,481939041164967978),(961,102816753819802),(963,101716906614955),(965,8633918497494601515146),(966,127005875322926),(967,1918659564040838266886),(969,91277847263391892178780174),(970,119857371365409),(972,1053944579131490442),(975,783705504160907296),(976,129207314800838),(977,96722699465110240505495584),(979,120410617757896),(980,3383355),(981,12685107368),(982,990912328639144083),(984,1040451924674601105),(985,11585073225236054728730),(988,11745411121),(989,8486470663288824971398),(990,127008023109834),(992,3691372576),(995,102266795671609),(996,129204361674891),(997,824246153520488583),(998,968374537145081902),(999,119860592590929),(1002,968374537144442910),(1004,193519952715808),(1005,13208386729563971575887),(1007,118211594494102),(1008,118209782145162),(1012,124807925784691),(1013,127005338452103),(1016,12765628834200420999194),(1017,986391685037965471),(1019,12765628834200219279389),(1021,1040449725517127830),(1023,32039965665507386935296006),(1026,193519348686880),(1028,10671570977),(1029,927827290380279867),(1031,7018293144695921571928420030791706),(1034,4021867640762111950897),(1035,196819494387782),(1036,481918149437284378),(1040,1040455772629491847),(1041,129206576603341),(1042,12765561280205473407007),(1044,8043618185727237677083),(1045,15637749806),(1046,129205167063086),(1047,66499000698567076326113426),(1048,98416425255046),(1049,1044962121572802695),(1050,1040450275608510671),(1052,30830486416546749686562822),(1053,14832697501),(1054,1777869),(1055,1040450275608486038),(1060,3408030),(1061,213311229100104),(1063,111225086578211405045563464),(1064,1630361895557636173),(1065,113260301525022),(1067,129205167005742),(1068,1040450275608019079),(1069,517946396431958042),(1070,224854222004273),(1071,1491001),(1072,1058470171138973835),(1073,1058470171944542347),(1075,13651113095329265180691),(1079,986391133134340230),(1080,129207314800841),(1081,13577844094016214917191),(1082,842273746773524627),(1083,842273747646120104),(1085,1359921),(1086,202317387923503),(1090,1932087675817869326),(1092,886435798775263908915116195919),(1093,1062970472500002995),(1094,7261360160768925175141195976376392),(1096,27447951409),(1097,120409073868934),(1098,711602828132696086),(1099,66194370617440249982484502),(1102,86441553801713007995387935),(1105,127007486197895),(1106,13355924648406880313355),(1107,1040455772629557383),(1110,1040449725315375251),(1111,127008761389254),(1112,3506223),(1113,1040455771018879144),(1116,1062978719843836079),(1119,97318390079534),(1120,8634112156672665083962),(1122,8375664079363223412871),(1125,6973711533054328791094),(1126,213308745850927),(1128,120409073991837),(1129,12282028065),(1130,1058449279075868826),(1131,32039412254177976394047494),(1132,120960977551507),(1133,8634112154473641828406),(1134,71032730812578761746538634),(1135,7600896314770914394139),(1136,837756402579759239),(1137,47834125025312),(1138,103366643761299),(1139,104576326557677776622018591),(1142,120410617741466),(1144,1053944579131490459),(1148,1040432681274695830),(1160,995415378779332754),(1162,102816082665626),(1163,1523775),(1164,11812519982),(1167,968374537145409671),(1169,1425471),(1173,1491007),(1178,127005405601927),(1179,96768768680071),(1180,96768768532615),(1181,202317388111920),(1182,202317388111919),(1183,179773641162792),(1185,127005875372078),(1186,15638143144),(1187,13355929156955920621615),(1188,129207314809039),(1192,1053962173465305226),(1193,102815008735366),(1194,6936818041062713122950),(1195,10604380193),(1198,129207314800794),(1199,11812593703),(1202,70730646931632093517660294),(1204,96768768565387),(1206,1058472370632253579),(1207,120410416038027),(1208,120410416078987),(1209,13355924648408021327914),(1210,8043492070650799120522),(1211,819742004003135622),(1224,120410617364555),(1226,1040432681274720431),(1227,11437499272096421175318),(1228,102816485359770),(1231,100061396852759),(1232,117659959279639),(1233,8633913996085943459883),(1235,50179614501320403205255507223513284614),(1239,100615985512583),(1241,1294399),(1243,11409891374),(1245,98967926202513),(1247,6863017558368784269427),(1248,127005875372207),(1249,50180425800181033961131493015947657256),(1251,127008761045158),(1252,30829527068746484547903494),(1255,1751932692720738310),(1256,1751930493697449994),(1260,17833574498879822037737478),(1261,13577839586018541125680),(1262,1823983689688825871),(1263,15717769847113483886411791),(1266,4021867631414451011628),(1267,100066027577372),(1270,100065222270992),(1272,3099395317541397553209),(1274,8043744286519219970071),(1282,113261912113209),(1286,856725236208822013031818412063),(1288,13872987473606244515896),(1289,1294369),(1290,10604478497),(1294,69521167673662056447795350),(1301,100616052662407),(1306,1058466873409659027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538984,get4 s2538984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c00f80a50b71 0x6600c803f006e 0x20fa00fc2570de1 0x1c1a01bc8350032) (w 0xbac0d3403f8932 0x1de1848550808b 0x159c26981090271 0xda03ec2eb0342)) (q (w 0x1ee416e409f88ae 0x21bc1c240a58b52 0xd0a054c1590522 0xd6400440ab85fe) (w 0x12c05e81028183 0x30e094835c817b 0x3de1f584490a65 0x4760fe811d0de1))) (q (q (w 0x47e242840709e5 0x392092c3950249 0x1982072c43111b2 0x1c41aa4129817e) (w 0x586100865680e3 0x10ec0d0c2d508dd 0x6ce0fc81fb0576 0xc0a01fc03f0569)) (q (w 0x3020f1c2e70c7e 0x30641e840910b2 0xfd4235843b0f9d 0xf241a580c083df) (w 0xbac1e381e309a2 0x22bc188840c8183 0x1d220f1c859061a 0x2242b941f7940a)))) (q (q (q (w 0x2e400888388403 0x113409684130056 0x4b61d986d307be 0x127c24283170a39) (w 0x1d6c4ca8922840b 0xb1c4d980ef122e 0x44c32b4209922e 0x26cc08989228463)) (q (w 0x1d543174113922e 0x9344d989171246 0x26cc48b819b049b 0x1f6a0a7c923029e) (w 0x18ec332839b0bf2 0x197c33181ab0936 0x67c3e481dd1376 0x13fc1358221049a))) (q (q (w 0x44c1048917029e 0x1d3c48b41139246 0x1d4448b414f9366 0xb400041dd9366) (w 0x25cc2a9838709da 0xb14161833508e6 0x18641d981ab05de 0x17842ef85c70c06)) (q (w 0x19940d583350d9e 0x23740ee800b015e 0x37c06d84810746 0x6ac1be89171366) (w 0x174c2ee86e08003 0x2bc1d980010dfe 0x36c24083a311ba 0xdf448b89b301be))))) (q (q (q (q (w 0x245c06f86610356 0x1d6c13440019366 0x195c48b814f0002 0x8cc3314001858e) (w 0x7744d98917013a 0x42c32f80011246 0x26ca000c1131366 0x21d2085c001135e)) (q (w 0x2448b89b3012e 0x248c48b819f0216 0x98c3aa8760812f 0x25c08989b30556) (w 0x60858001122e 0x9944d9810b12a5 0x24ac48b81130002 0xff204bc4210003))) (q (q (w 0x27441d7410b8002 0xfd42b48397017a 0x44e000842108d6 0x11841d783170701) (w 0x2bc079414f8002 0xc1c45741ab8b42 0x188c1b9894883bb 0x139c0a1847b0712)) (q (w 0x20403f8079009a 0x8862ec86568413 0x14d2119c15b0f31 0x1094398879303d6) (w 0x56c32441eb8002 0x97e2808286849b 0x752131c0010b7d 0x416e41d58002)))) (q (q (q (w 0x99e00082da84cb 0x972081c0010205 0x416c425d8002 0x9ae00083ce84d3) (w 0xf7a130c00104c1 0x41fa42838002 0xa8e00083f88523 0x43a15ac0010d89)) (q (w 0x41fd410f8002 0xb1600083ec8587 0x1092163c0010835 0x422642d58002) (w 0xb6e000846a85b3 0x122a16ec00108d9 0x425142ff8002 0xc2600089a68607))) (q (q (w 0x1432189c0010a55 0x429a432d8002 0xd0e00085628683 0x270a1a2c0010a25) (w 0x42c5434b8002 0xd7600084dc86b3 0xdda0dcc0010371 0x4346436d8002)) (q (w 0xdde00083d686e7 0x1bc21c2c0010c49 0x42af43878002 0xe6e000854a8713) (w 0xf521d9c0010b55 0x43c043c18002 0xf3e00087268793 0x166a1eac001112d)))))) (q (q (q (q (q (w 0x403743d78002 0xf7e000879e80df 0x2b21f2c0010e05 0x43d140ad8002) (w 0x106000804087d7 0x15a1f6c0010e91 0x40e040578002 0xfd600087128383)) (q (w 0xeaa034c00100d1 0x42cc43ab8002 0x3ee00080fa87f3 0x9d21fdc0011129) (w 0x406542758002 0xff600084ae8197 0x238a1c0c0010701 0x42b044018002))) (q (q (w 0xc6e000831a8807 0x16120bdc00102f5 0x438544078002 0x106e00086bc8827) (w 0x4f2210c0010cd1 0x412d413d8002 0x109600086e484b7 0x1aea0ebc00103ad)) (q (w 0x400f442b8002 0x29600080a4803f 0x47205ec0010179 0x40d0411d8002) (w 0x6ce00081b28343 0x7da0f7c00103dd 0x40c141f78002 0x6000812c8307)))) (q (q (q (w 0x2d2096c6d507c9 0x26c0f940b581fa 0x8ae04e822a83e7 0xc3a0b5c1a502d5) (w 0xc086430f8b2a 0x10ce20a8098821b 0xeb41a7839105d2 0xa5416287370cbe)) (q (w 0x99c14781d48893 0x16a42c3810303ab 0xa3e458810b0ad2 0x1e9a226c34f0d91) (w 0x1126224844d069e 0x18a0b1c01902c5 0x16c40718431013e 0x1136224834f0006))) (q (q (w 0xbf41c783250809 0x10b217ec4290e82 0xc3de82fd02c6 0x1134224834f000e) (w 0x146c04c400792de 0x6242eb83ed0382 0x25c41c98a15012e 0x197c06980390cae)) (q (w 0x10b41c882e9075a 0x81c4b7834f000e 0x1b243a0400792de 0x194a003c34f000e) (w 0x4ec431842108ba 0x1da40f381e90746 0xe40698969142a 0x1c1c8831d05d2))))) (q (q (q (q (w 0xd3c2248971089a 0xc01c8164800f 0xc74003834f0f7a 0x10541eb4163869e) (w 0x374174865f1342 0xd3c0b18391000e 0x24c2f885a082c7 0xd3c0b1831c82cb)) (q (w 0x626349809882c7 0xe8c1ba84430bb5 0xd3c43184c512da 0xb6201cc96f0072) (w 0x374057807b1342 0x25bc071803908f6 0x132c19e42fd800e 0x15144a383c90b86))) (q (q (w 0x236c34c89a30d1e 0xb1c3008093011a 0x1a3c1598296863b 0x34c05789a30cd6) (w 0x25bc071810b0a9e 0x58c32b8039000e 0x12742dd82dc852f 0x1a8434481450a8a)) (q (w 0x22c33283258d9a 0x40c006831d052e 0xb1416c85690bf6 0x10741be82fd012e) (w 0x58c32b80af0052 0x1c4b780e30072 0xbd400683be852f 0x197c29f820d0b9a)))) (q (q (q (w 0x8540da85d703e2 0x7641a0807b046e 0x1b342258819012e 0x1a1433e818f028a) (w 0x11ec20e867b0d0e 0x11ec03d877283b3 0x1c4b780e30072 0x24c109865a83e3)) (q (w 0x2bc0ec86590cbe 0xa400381630cae 0x38c01c81f101ba 0x864130420d92de) (w 0x1a8c0278145064a 0x165c10981050d42 0x51616285fb0216 0x19dc0f680c70279))) (q (q (w 0x3fc19286eb0d46 0xfbc0a2808b011e 0x161c2a785fb041a 0x19640f8810b058a) (w 0xdf401c81d9052e 0x58c32b80070052 0x37407180d3015e 0x34c50a403992de)) (q (w 0x1952063c96f01ba 0x622069c96f01ba 0xeb40b280970bae 0xba436480af0f4e) (w 0x197c06980c70722 0x1c1a780390f7a 0x24c16c400792de 0x1c51a80088073))))))) (q (q (q (q (q (q (w 0x34e1bf8304818f 0x1ea06ec295085d 0x135413640ff8a06 0x97209ec75b091e) (w 0x51613c852109d2 0x90a0b1c3391149 0x9f428580850422 0x14ec16f856f055e)) (q (w 0xb62042c1490af6 0x1a20a4c52304aa 0x221404b40698732 0x114447c416585de) (w 0x17cc07683128313 0x3b6250829105fe 0x40a0ecc02f0aad 0x7c29e8257025a))) (q (q (w 0xbfa00fc0970ad2 0x17241ca838306be 0x14dc1d7412d812e 0x1afc1c18011062e) (w 0x2e605e80b9083e 0x2f44e8884b0225 0xb8205ec0970ad2 0x195a0f6c24f048a)) (q (w 0x187c20641f18bce 0x1e1c0f3420d8816 0x103c01b41e583ca 0x8463ef82e683cf) (w 0x84e0fa805f0215 0x85620583e30819 0x17a42d286330179 0x120c23a4219821e)))) (q (q (q (w 0x10e415d80730e8e 0x16dc2d985f7087e 0xb72039c1310a8e 0xf22007c00f0022) (w 0x195a018c0310066 0x9cc1f24197832e 0x91648a86568487 0x195a12ac2b106ed)) (q (w 0x6ac32b41ad835a 0x95e1b686568357 0x25c14185d701a5 0x3cc32b40d385b6) (w 0x1cdc0a2835481e7 0x195a0a2c6db0a92 0x1094365407d80fa 0xd9403842978942))) (q (q (w 0x175c18a80110056 0xf5c16c82830522 0x195a008c2db012e 0xc5400a402b879e) (w 0xa4416d85d70596 0xcc0b24015812e 0x1d4c357804b0206 0x1cdc2e38469072e)) (q (w 0xa4416d80910ad6 0xecc08582c505aa 0x235c081407185de 0x178c2b483430d9e) (w 0x2ec0824165812e 0x52c2bd853b0096 0x85c4cb826104f6 0x22ca05dc10b0b2e))))) (q (q (q (q (w 0x10541ac4105846a 0x9ee30a835c8297 0x19f434d869d00e1 0x189c20840718cbe) (w 0xaee00a80010686 0x25c15d85e308b5 0xb761ac86a88597 0x1ae435080bf0595)) (q (w 0xb2e34286b30ed6 0x19d216fc2970d69 0x16cc2038303047e 0xb7c23981d70496) (w 0xb6c1b282c50bf6 0x5435941d78522 0x92e1cf82da847f 0x20a415d86e30159))) (q (q (w 0xbbe04b85e30d1e 0x197c17780930001 0xbbe2d0880e8003 0x23e217ac1e904cd) (w 0xd1434b42fd83ca 0xc162bc825a8607 0x6260ad818905f9 0x62217ec0fb0cad)) (q (w 0x2f218bc2d90112 0x1c94319868f100a 0xeac29b40bd812e 0x24c060865e863b) (w 0x1ffc36743258112 0x15cc32f8373011a 0x178c0448049009e 0x2fc04b85a5015a)))) (q (q (q (w 0x197c34e82968673 0x79e0f3865e867b 0x1fea100c2010b49 0x9fc3c743418fc2) (w 0xc1c2528768869f 0x195c05c8316860f 0x64417f85690b92 0x1a6c1cc8359012e)) (q (w 0x2fc18b40b98d3e 0x1cfa17ec0bf05fa 0xbf432e43558112 0x6241f4876885fb) (w 0x95613e825486bf 0x2e605c82fd0cc1 0xf94151820f0365 0x1f1c20b8179017a))) (q (q (w 0x83e20d869b0d1e 0x44e10c84190225 0x1ba428a88670661 0xeb41c086c10c0a) (w 0x7e4205840905d2 0x185c02880890cbe 0x105c1cd85c90c16 0xbfc200840f0832)) (q (w 0x43c42480ad0b4a 0x3f41cc8359012e 0x198405c820f0cba 0x7f41d0826a841f) (w 0x103c01b869c8433 0x270409a89be85fb 0x47432b827302b6 0x1f82020c6450082)))))) (q (q (q (q (q (w 0xcc62b987bd06a2 0xac41b6c18f06ed 0x114c0fa833904fa 0x16a42c386570c82) (w 0xdf4240810b062e 0x197a19cc0bf04a6 0xdd62078415006e 0xce4107437f86ba)) (q (w 0x146400843398cb6 0x13bc044865f070e 0xa340c4835f10f6 0x41418b847105e6) (w 0xf4c055401182b6 0xe3c1c687290d6a 0x18b41c9839f031e 0x7d40c8827f06ee))) (q (q (w 0xabc008865707da 0x161c30b83850562 0x42c08788490b52 0x94c107848101fa) (w 0xd72008c3390cb6 0x103c10080ab8f8e 0xdf42408001006e 0x2aa000c011041e)) (q (w 0x79c1ae420185fa 0x434a831b04f2 0x60908011041e 0x16d2008c1130b49) (w 0xbac37d411390ba 0x6ca146c657041f 0xf941518417046e 0x1a3c1ac80bd02f2)))) (q (q (q (w 0x1cac33243398f8e 0x197c0608409075a 0xe641ac840f0802 0x25c2f185a50112) (w 0xce600080b90672 0x178c355845b0aad 0x34192808b077a 0x16941a18097023a)) (q (w 0x106420b869b015a 0x7dc502831b06ba 0x3f419c87170d22 0x11a219cc0010172) (w 0xacc205844105d2 0x106420b865f0112 0xff41f285c9081e 0x25c1ac831b05fe))) (q (q (w 0x1f3c1c0c2790d3e 0x2e419c86a70d2a 0x7760ee80368173 0x10dc1d785bd0639) (w 0x13c024839d073e 0x195c10981910522 0x12ac1be82fd041e 0x197c046834e863b)) (q (w 0x13c02480890182 0x2b42d2823b0562 0x83c32b83ed06d2 0x6c425940c1863a) (w 0x15d42a384d708ee 0x1d0c2da861b070a 0x10dc2d486210c02 0x9f413f839d073e))))) (q (q (q (q (w 0xa44085810f1092 0xbf4351835d05b6 0x171432f42fd8902 0x9fc15880890ae6) (w 0x13c02485a504fa 0xfb41b481f5051e 0xbf405f83170cae 0x2e400080fd0182)) (q (w 0x80405c40c18cc2 0x30442f42fd8182 0xce6349835c863b 0x82c2ff86db007d) (w 0x227410f813b0aca 0xbac19c8325059e 0x77418e865f017e 0x2e400082eb05fa))) (q (q (w 0x217c1ae40018182 0x62a01bc037081e 0xe7c04685b503a2 0x10042d28343086e) (w 0x9f413f869907e6 0x169201fc0bf04f2 0x197c01f83390126 0x406080b9006e)) (q (w 0x15cc4fa400185fa 0x1a5413c83fd0112 0x2e406080010d3e 0x164412d40018242) (w 0x195a01bc57d0bea 0xd640c8869d06be 0xeea05cc69b0732 0x13c412e803700da)))) (q (q (q (w 0x1ba428a8073046e 0x185c0fc81fb0c0a 0x106420b860b0b2e 0xbfc200817907ca) (w 0x2ac087810b1092 0x1f1c34783990f82 0x107424080fd0172 0xde34d84ab0002)) (q (w 0x11a4028893f05f5 0x4641578441025a 0x1814374851b07ca 0x182c2e481f903f6) (w 0x106420b839b0b46 0xbfc3d480970802 0x1074240839906b2 0xde01b80010956))) (q (q (w 0xb64036850710cd 0x151c4e785370b6a 0x12415886170a7e 0x9fc1ce839f009e) (w 0x84c1b4884904fa 0x1b607e83ed0322 0x64201bc0370cb9 0x41432b40738732)) (q (w 0xabc0fd83048173 0x172c22f40bf8562 0x7d41fa805f065e 0x34e20a80d28183) (w 0x195c02983990181 0x30601b82eb041e 0x7ec02580510711 0x4b61e0828303f2)))))))) (q (q (q (q (q (q (q (w 0x1ec32f899f01a5 0xdc17580010182 0x1fc3ab40378cba 0x56c39f858908ca) (w 0x1fc2f3816e80ff 0x1b1c0c8407f800e 0xdc03f8657069a 0x24c0a2407f8002)) (q (w 0x3043d4868e8183 0x10540df85e90bd6 0xd3421a809f0cbe 0x27c45180c6813f) (w 0x401b807f069a 0xd5c243875680ff 0xbac0d388210012 0x401b800700fe))) (q (q (w 0x1fe1398386806f 0x2ea04fc27907f9 0xda028c0b700a2 0xbfa01bc0fd1426) (w 0x3b205bc69b0732 0xea433788df1016 0x2dc07e87a90bd2 0x14433540bb886a)) (q (w 0xb6414182d10cde 0x15a4205808908aa 0x111c05d4051812e 0x1e6205dc1210002) (w 0x1a6a063c769007a 0x195c03680d380e6 0xdc1798105028b 0x10fc15b889082df)))) (q (q (q (w 0x39410184308317 0x14417486c1065e 0x25c2e4848101fa 0x11a2028c359081e) (w 0x1102072c36b10e6 0xf6c20e805101d6 0x43c1ac85e90752 0x1054135865f01ca)) (q (w 0x20141d483590732 0x182c2f482f30002 0xdc04b85c9021e 0x99410b80be80a3) (w 0x281434881f70be6 0x152408785a300a2 0x5ea028c481058a 0x14432d40bf817e))) (q (q (w 0x3f450980bb02de 0x17c15c89de80a3 0x15f40a6405f8626 0xc4c02789dd0612) (w 0x1c119404f851e 0x1ec41e984408177 0x18b41cf806700be 0x10413181bf0012)) (q (w 0x43c2f4865f083a 0x7d41b4827f0476 0x1c45383ed0216 0x195c02881750002) (w 0x10601b82f3020a 0x110417483b10131 0x18b41c9839f071e 0x17a420081bf082a))))) (q (q (q (q (w 0x39604b85d7021e 0x7d41b480410566 0x420e81050cae 0xbcc02881750cbe) (w 0x15c40724041806e 0x10743d883d30d6e 0x86413e86430802 0xb1420a80c10672)) (q (w 0x197c0208201021e 0xdc179800102ea 0x10607e8a1300a2 0x14600382950681) (w 0x2c415981490231 0x192060c10f0b46 0x11143a08443063e 0x7cc2f280090692))) (q (q (w 0xc441aa4065852a 0x10d4057842f07aa 0x197c20a8291062e 0x1960ad86fb00ca) (w 0xfe2034c05300d1 0x237c405818f03ea 0x1a607e80690d56 0x1a414a84470df1)) (q (w 0xfb2034c2950bca 0x63c0fa836904aa 0x52c08586ab0b0e 0x19432b80690cbe) (w 0x94c01b80010902 0x3f4509865b0082 0x1a6049809e80cb 0x224273840f06b9)))) (q (q (q (w 0x27e32c827907fa 0x27c32f80690cb1 0x1a602080010cb6 0xf52032c12100ca) (w 0x19b204fc2d9015e 0x195c004805f08c6 0x9f416988f90eea 0xd741c2827304fe)) (q (w 0x10041c9810b000e 0xa4421a810f0b46 0x105404f808d0112 0x13a02fc0510cbe) (w 0xd740fa827f04fa 0x195c027c10b0b0e 0x27c046805f0176 0x1204028865f082a))) (q (q (w 0x1941298001006e 0x1a407e8a130082 0x14c10940018242 0x7544e788cc806f) (w 0x283434d40418206 0x4433940518d3e 0x1443d980c11016 0x153c04b85e3016a)) (q (w 0x6bc2a040518216 0x5ec0ed81410546 0x1a8446080bd02f2 0x1a7c34d86a30f8e) (w 0x17ec08785a304a6 0x3f44248601058a 0x14602880eb0002 0x151c2d9843f0249)))))) (q (q (q (q (q (w 0x195a029c2b70262 0x48c031405f83c2 0x10dc40a839a80cb 0x1f6437488050732) (w 0x182c2f4869b016e 0x14240d94069821e 0x5e40bd8a11082e 0x2d634787c70156)) (q (w 0x1884034833d00ca 0x1a7c24d810f0b46 0x1a625580010d42 0x100420a82970f9d) (w 0x18403140bb8cbe 0x195c05d865900c3 0x216a05ec00100da 0x4c0b389d903c2))) (q (q (w 0xff415782b10276 0x9e40bd871d03d2 0x85c0c1865702f2 0x43c2d180bd04a6) (w 0x59205ec2c50a92 0x15c422040c1811a 0x141c19786b711ce 0x1bbc1c6839f04fa)) (q (w 0xe4c1b2823f06ba 0x197c2008415037e 0x18842f4806307a2 0xdf404b85e3021e) (w 0x13a4102888c820b 0xd6c225843709d6 0x1884017802d104a 0x17ec04b85e3021e)))) (q (q (q (w 0x16bc19f4119858a 0x155c02a83ab0aaa 0xabc15889e480ab 0x1541b483ed127a) (w 0x86400680c10232 0x126c05685a50686 0x182c34b86951052 0x17a02ac001021e)) (q (w 0x2764081885b039a 0xac409d801302ce 0x1c740f483fd055e 0x85c0bc827902f6) (w 0x43c2d1810500aa 0xb142a480970ad2 0x12ac05e837d0002 0x52c32f401380d2))) (q (q (w 0x18402fc65d00ab 0x23c15789c880d3 0x5ec38e81f903f6 0x1a5c10b8179025a) (w 0x15243d485a30d52 0x105c42740ad858a 0xe641ac83a9100a 0x68435b884e8183)) (q (w 0xd7415784170832 0x1a44502817902f6 0x195c03480ad0182 0x17a42d184ab00da) (w 0x432d87a90c16 0x197c1c9840080d3 0x69c03081059292 0x2bc4ae41198746))))) (q (q (q (q (w 0x137a092c69710b6 0x464092849b06c6 0x130426384c9030a 0x1ea43058069069a) (w 0x400983a30cb6 0x2ec03081448027 0x14434740698002 0x14603480bd0026)) (q (w 0x75a034c33d0d3d 0x11cc0348947099a 0x197c16586f705be 0x18c09583d10cae) (w 0x4c07e88490c02 0x1a6028837d0002 0x18842d180b50d3d 0xeac2ab40b5821e))) (q (q (w 0x1ddc1c88029065e 0x1572014c37d0396 0xfb414c8049007e 0x3c17480290cae) (w 0x236c20985a5102e 0x3f434c86970d2a 0x42c2a782c50bf6 0x14403480b50432)) (q (w 0x3e0008013021e 0x216c08181930aad 0x23c045866513b2 0x9740fc81fb055e) (w 0x5e413c87c102f6 0x2d410c800f042e 0x168c028837d00d2 0x152404b8569021e)))) (q (q (q (w 0x3e0008013058a 0x1c401fc0610cad 0x1102028c6a101a6 0xb7437780eb0a0e) (w 0x10544708365073e 0x197c17281bf0802 0x144036865700c2 0x3f40318003000a)) (q (w 0x4c08786210bd2 0x146007841d0002 0x105c0fc80530881 0x21440bc817b0282) (w 0x2dc347841b100a 0x1a8c35088c10d36 0x17ec08785e90b46 0x5c0424053858a))) (q (q (w 0x58c42881f903f6 0xe641d481c1102e 0x1a4446d8675100a 0x180408785e90d32) (w 0x18616285fb0936 0x103c3328473023d 0x1a61ae865f0112 0x85c13c831b04ba)) (q (w 0x14c056849b00c2 0x17ec2a480510306 0x212430082c50c32 0x1074000801301fa) (w 0xd841e44051801e 0x9f413f8049039e 0x84c49e867506d2 0x1a8c35088c107da))))))) (q (q (q (q (q (q (w 0xb142fd810f0c16 0xdb435c40538002 0x133c10d844a80c3 0x14fc30389cf0a6e) (w 0x124030893d0a8e 0xac4147862d04fe 0xda40fa83ed055e 0x2c095865700a6)) (q (w 0x43c305825300c6 0x1074000810b0b0e 0x24fc17b405386fa 0x106400b81f90482) (w 0x5e40bd831b1422 0x2ac0de86750282 0x1a84460868f0f8e 0x43c31085a30d46))) (q (q (w 0x2fa030c2c50bf6 0x85c0bc82790f82 0x152408785a30d2e 0x21440a3406d858a) (w 0x100417f83d30832 0xdf41c9870505b6 0x205c1748017071e 0x1a6432188db0cea)) (q (w 0x86407e88490c02 0xb142fd806d021e 0x1a41fe40178002 0x5c10b82790636) (w 0x14c030806d0936 0x18642fd805106fa 0x3c0008013058a 0x4e0038008801f)))) (q (q (q (w 0xeda00bc13f03d5 0xb4c49d84e50376 0x14624d827d04fe 0x1441f640538cc6) (w 0x4a432d406186d2 0x103c1fb866e80d3 0x23b421a82910752 0x17a414a80dd019e)) (q (w 0x129c137406d821e 0x10432b830300e3 0xf84161827304fa 0xeb404c83150882) (w 0x4040498091085e 0xf5421a83650112 0x197c20a8401037e 0x168c058841d00da))) (q (q (w 0x175c2b4810f0bd2 0x196c0858587012e 0x40078069015e 0x1a605180628083) (w 0x247c137822303c9 0x9d2036c0a302b2 0x42c08e804313a2 0x1ac00b404385b2)) (q (w 0x150c02482af0562 0x1aac081818f1032 0xb6407d85690d52 0x1fc43484017812e) (w 0x18a035c6950d32 0x144354408580da 0x168c07d84530c82 0x195a047c10f0c16))))) (q (q (q (q (w 0x129c0f24085810a 0x88c138407180e2 0x1c632b84a700e2 0xb6404484ab011e) (w 0x24400b80708123 0x3c00082d90112 0x1aca00bc0410cb6 0x17a406086970022)) (q (w 0x44a008c10f0c16 0xf941c384170832 0x1a9c50283450686 0x1962008c0110d52) (w 0xe02038c65f0b42 0x25c2f1872b0732 0x7ec22d83888123 0x5ec0da80910d4e))) (q (q (w 0x143c1d6806b02f2 0x178c08785a30286 0x15a4081800d0112 0x12ac23d82d9012e) (w 0x25c2b4801100e2 0x196c0078001002e 0x156429140118082 0xb84166820b0972)) (q (w 0x26417383ad0652 0xe341c782e90602 0x70c21a83931046 0x19432f8415037e) (w 0x25c2eb810f0bd2 0x22411e401780c6 0x13a032c06305b2 0x197c0468415068a)))) (q (q (q (w 0x5c176865700ca 0x196c00882d904a6 0x5e0208001001e 0xabc158827f13bd) (w 0xc0a027c36907da 0xb42254065882a 0x22c02182590aae 0x854174876f0cb2)) (q (w 0x34044837d0396 0xb6404b85690206 0x195a021c2c50bf6 0x268433180430306) (w 0x3f4008801705b2 0x4632d80410002 0x195a00bc1690011 0x1eec255806d011e))) (q (q (w 0x10e16c8089052a 0x141450e82730585 0x103c021847b08fe 0xb64044829509ce) (w 0x8243d3803b002e 0x22414a85250fbe 0xd1416e401785b2 0x10ca021c0630632)) (q (w 0x1e843d382e9075a 0x25c2eb834d10e2 0x4ac32b406b8cbe 0x4ac027865680db) (w 0x1ac23d83dd0026 0x5c32f808d0086 0x25c16c85690206 0x10400780010cb6)))))) (q (q (q (q (q (w 0x3dc10840138022 0xab441783470972 0x5ec23d87410f4e 0x149427387df0412) (w 0x268414a865900f6 0x168c007801101fa 0x4c16c8089021e 0xd4a000c0410002)) (q (w 0x1f641d4840f086a 0x4642f83e4801f 0x50a000c1210001 0x11f430e40138136) (w 0xea40078435081e 0x27a007c29506b2 0x1a4c1814017882a 0x10e20c824a8083))) (q (q (w 0xb142a4895f04c1 0x40c019845e809f 0x6fc0f340338096 0x12e04b87250522) (w 0xe4c21a84f50ec9 0x53c2c6842680d7 0xeb44c883c880e3 0x1ee162861909e6)) (q (w 0x195a047c1590cad 0x54432b409182ba 0x26e0cf86568133 0x195a04fc1530cad) (w 0x231432b40a38c22 0x2b623386568157 0x195a058c8dd0cad 0x24e432b40b592aa)))) (q (q (q (w 0x2ee49b8656816f 0x195a05ec1cb0959 0x72c3c540bf8ab6 0x3ae24b865681a7) (w 0x195a07bc9350cad 0x11c32b40fb9066 0x4060e582c8808f 0x195a089c8d50cad)) (q (w 0x22e432b411989ee 0x4860cc8656823b 0x195a092c8610cad 0x29c32b41298fd6) (w 0x4ae0d18656814f 0x195a096c1cb07bd 0x5dc32b41098212 0x15e0e580568263))) (q (q (w 0x195a09fc2390cad 0x43432b414182fe 0x50e1168656821b 0x195a0a2c22b0cad) (w 0x16b432b4147838a 0x52e0ca86568293 0x195a0a6c9c70cad 0x194432b414f8e3e)) (q (w 0x54e14e865682a3 0x195a0acc8f10cad 0x2a432b40a5814a 0x56e12686568153) (w 0x1120aec1e50cad 0x13c32b40458396 0xa60148656809f 0x195a063c0c70cad))))) (q (q (q (q (w 0xc1c32b41638312 0x59e000865482cb 0x9ea0b4c2ad0625 0x105400a416f882a) (w 0x1aac06086b882ef 0x5fe087860b0bd2 0x10d426d81690a65 0xc401684590706)) (q (w 0xf641dc85050196 0x178c2e484f309de 0x76c1628619012e 0x12c426584cd0992) (w 0xc61638601066a 0x197a061c0c30c75 0x194c06180cb8636 0x9e40bc85cf03fa))) (q (q (w 0x59c32d810f0b46 0x4fc36840c3804e 0xc002808f0266 0x59c32c812b00c6) (w 0x30c32c41338186 0x4fc0368062827f 0x4ac0b1406d8266 0x4ae0368167027e)) (q (w 0x2e40ba885f0671 0x1b4061812b05e6 0x4ae14686588173 0x19ec0ff800703bd) (w 0x9cc0a541338186 0x197c200837f0dea 0x4ac33d813302ca 0x30c000806d0172)))) (q (q (q (w 0x169c39280f08267 0x21c07c82ad04ce 0x4bc0db81350c1e 0x7a437b839300b6) (w 0x28401a84230222 0x77c0ac80c71232 0x7fc0ad81630f1a 0x2e40958133027e)) (q (w 0xd601380c300da 0x14202dc8d300c5 0xda41f6810f0c16 0x4b2000c0010d0a) (w 0x4fa028c05700a6 0x8f4082405380c6 0x4fc0298001013a 0x14202bc0350956))) (q (q (w 0x1402b80e90f96 0x43c30581150006 0x12ac0008053013a 0x6013813f006a) (w 0x43c30580610d71 0xfb422781d28007 0x63c2a1820b00a3 0xc08585870cb6)) (q (w 0x27408a80af013a 0x401a816700a6 0x609f805b027e 0x13840e08367099d) (w 0x181c23a84ef0a2e 0xd2c2a3828b0bee 0x9fc30585870c32 0x42c16282af0562))))))))) (q (q (q (q (q (q (q (q (w 0x7d41b483ed021e 0xfb42c382548007 0x14e0fa810b06d2 0xd406184ab0005) (w 0xe32d80010902 0xcdc004859d0229 0xcac2bf83f10032 0xbac02288a703ba)) (q (w 0x59c00084ab006a 0x1cd2001c13f0006 0x1c00081670796 0x5413b4045827e) (w 0xc84085865f0b0e 0x8d4240837d03ba 0x11409f800305e6 0xb6a022c00106ea))) (q (q (w 0x114003804b00d6 0x116000837502ce 0x27c2029c18f00a5 0x10c2158369086e) (w 0x14c16d83650d6a 0xd4061865b0096 0xdd402280030902 0x58a000c0270002)) (q (w 0x1972001c03f0142 0xc02a80358002 0xd2001c167027e 0xe001803580e6) (w 0x21201fc43d0e51 0xc09f80a102c6 0xd4000805f02ce 0xe0b9825e8003)))) (q (q (q (w 0xd6264839310f9 0xf52000c0270001 0xa2400040458dee 0x168c42f802a8097) (w 0x234450a8001021e 0xc4a029c0010ebe 0x29c06a81e9142a 0x1d7c15282ab055a)) (q (w 0x58432340578002 0x15c305887709c6 0xd3400081e9021e 0x131c09084c90dbe) (w 0x1d7c1d1811d0152 0x1eaa02bc00100a6 0x14c02b84fd0262 0x2029c0010ebe))) (q (q (w 0x4dc299405781e6 0x111c067872d09f2 0x406a82c106de 0x101400c840a80b7) (w 0xb5c21a8291081e 0x217c1f282ad054e 0x660008229074a 0x6fa008c2ad0021)) (q (w 0x20c3d6805f886a 0x17c29940618002 0xa9c32f80610bda 0x4dc00c80110002) (w 0x408785e90e5a 0x660f484028023 0xcb202fc23d016e 0x1a64046821903b2))))) (q (q (q (q (w 0x168408182d90d2e 0x2c02f865f02de 0x4405780e10012 0x6141be809b021e) (w 0x4029810b0ad6 0x20140c583a88023 0x17e354817902f6 0x111c06784bd1115)) (q (w 0x354160838b06de 0x14bc21840618002 0xf2403d832f0416 0x11cc02f406b8002) (w 0x17a42d1806b11b6 0x7c16c406b821e 0x7e00086910cfe 0x7c1cc887b0381))) (q (q (w 0x17f424d86750276 0x17c34b401f85aa 0x1ac05782a1003e 0x61408785e90b46) (w 0x5fc00080610ca6 0x182008c0530022 0x14c0088a1500b6 0x1a6439d86748023)) (q (w 0x168c12b82790d2e 0x285416a85fd021e 0x9f436e826a803f 0x7a02dc10f0086) (w 0x4029801111a2 0x17e11280008023 0x2030c2270001 0x694000406b857a)))) (q (q (q (w 0x1ee3af800080db 0x2042c2f10001 0x384000408781c6 0x29e06a8000811b) (w 0x2054c0df0001 0xa8400040b981b6 0x31e06880008187 0x2064c0c90001)) (q (w 0x33400040cf81ae 0x3461528000819b 0x206ac2a90001 0xb0400040d7854e) (w 0x37e155800081b7 0x2070c75b0001 0x26c00040e3832e 0x3a611780008137))) (q (q (w 0x2078c29b0001 0x1d4400040f3853e 0x4861da8000820b 0x2095c3c30001) (w 0x232c00040ab8156 0x49e0938000825b 0x2097c8e50001 0x12c24440ad815a)) (q (w 0x2c605880008267 0x209fc6ed0001 0x1e0c000414b848a 0x2d605a800082b3) (w 0x20b1c4fb0001 0x13f400040e781ce 0x59e27f800082cb 0x20b4c9990001)))))) (q (q (q (q (q (w 0x1eac00041739126 0x62e38480008313 0x20c7c5930001 0xc8c00040bd817a) (w 0x64e3bd80008323 0x20cac2210001 0x34c00040bf817e 0x65e142800081a7)) (q (w 0x20ccc60d0001 0x61c00041138226 0x46608c8000830f 0x20cfc5ef0001) (w 0x66c00041a18502 0x47608e80008337 0x20d1c82d0001 0x1b5c00041a590ae))) (q (q (w 0xae0158000834f 0x209bc1370001 0x12c037405d80ba 0x6ce3f9800080df) (w 0x20dac6390001 0x18f4000411b8236 0x6f62818000836f 0x2098c1310001)) (q (w 0x504000416b82d6 0x43608680008283 0x20a2c1450001 0x74000416d82da) (w 0x7062888000803b 0x20bec17d0001 0x91c0004147828e 0x71615f80008387)))) (q (q (q (w 0x20a4c1490001 0xc3c00041cb8b02 0x53e0a78000839b 0x207ac0f50001) (w 0x8c4000415382a6 0x3be0778000839f 0x203ec07d0001 0x1d3400041d18ec2)) (q (w 0x6ae0d5800083ab 0x20ebc5770001 0x1c84000413d827a 0xc602580308003) (w 0xc4a025c9b70271 0x6be09981af0362 0x52e0e1814b0095 0x4ca0d8c5a1015e))) (q (q (w 0x149c06e402d805a 0x24c00b40dd88fe 0x37432f8041002f 0x197c2d0804081bb) (w 0x37405780c3009a 0x1954085856b08f6 0x18a2020c0530022 0x5ba06ec04d0186)) (q (w 0x5e32f8659002e 0x11f205dc1610175 0x1341e3808500ee 0x6c40324007800e) (w 0x197c085856b02de 0x44029847b000e 0x28142cf40078082 0x17a4310800f0d52))))) (q (q (q (q (w 0x3fc23f8505021e 0x44029801708f6 0x72003c027000e 0x46031800f8246) (w 0xeb4105875d09e5 0x26c17287790f9a 0xb1430c8063000a 0x9c404483fa802f)) (q (w 0x5fc00b80af0186 0x15200bc063011e 0x11ec00b805d01ba 0x1c02980110136) (w 0x18c04786d0802f 0x1e5098007002e 0x47200bc093009d 0x1061d181130a5a))) (q (q (w 0x35c156885f04d1 0x312026c10b0b52 0xdc41bc86d901f2 0xa4421a8533026e) (w 0xf9c207810f0bd2 0x17c41880750de6 0x104056804d01e2 0x2b44b2814f000e)) (q (w 0x1dda026c0070082 0x14e48c804f8046 0x2b402980270099 0x13600c80070082) (w 0x285406d883b01e9 0x2b44a8804d022e 0x7a026c0070082 0x10402680d501b6)))) (q (q (q (w 0xe6402d83a8803f 0x36c13489e7140a 0x17a408585a9055a 0x5c0b74041821e) (w 0x1eec00bc65f0cb2 0x82c0a780b50106 0x13600f804101ae 0x246401182930b81)) (q (w 0x82c0268017000a 0x7c056804101ae 0x1e5200bc019000e 0x199404a819d03b6) (w 0xb543018185002e 0x2b41d1801f0162 0x28540204017800e 0x7c00b80d501b6))) (q (q (w 0x4b405980ec802f 0x5ec32a86950cd6 0x42c2d482ad01b6 0x2ec4f680a48033) (w 0x2fc10c80990216 0x1c087801902a6 0xffa00bc027002e 0x63c0a789750102)) (q (w 0x5e41ae81e900a6 0x7e03d814104f2 0x205c00682e90051 0x1a5446d810305b2) (w 0x42c2b5867b0d2e 0x86400f82d50bfa 0x1c03d810f015e 0x8f40a7401f802e))))))) (q (q (q (q (q (q (w 0x24c1814029837a 0x224014865f082a 0x195403d847b05b2 0x9c00f8017015e) (w 0xe3c21a8058803f 0x9244ed8023020e 0x7a43688009026a 0x664068812f032e)) (q (w 0x6430585e30346 0x13240a0810f012e 0xe8c263832f0986 0x13c0044029815e) (w 0x50400c812f0da2 0x7c00b80070052 0xe4c1cd82da8053 0x2143688023071e))) (q (q (w 0x640d180d103d2 0x7c01480070282 0x21402786d08047 0x8c00c804181a2) (w 0x7c0a080070052 0x1414128401f804e 0x136426d851f05fe 0x9e4264810f0c42)) (q (w 0x1674058402382f2 0x1360bc867a8053 0x281413c80c10d2d 0x42c2d484ab0056) (w 0x7c087860b0bd2 0x155c19987428057 0xd74017841713a2 0x8c13c808b096a)))) (q (q (q (w 0x86402182d50c06 0xb2017c00d021e 0x5e4045802f03f2 0xb640818659001a) (w 0x137a016c10b0ad6 0x1a1442980230936 0x5fc00c802d0cf6 0xac00f810f0c16)) (q (w 0x9c0038017015e 0x7bc1ac866e802f 0x3440d281888033 0x5c007812503a2) (w 0x15a00fc3a300f6 0x1c1d1801f0052 0x4c40c48164803f 0x7e00b807b003e))) (q (q (w 0x47a011c011002d 0x1a43e6840f0416 0x22241ac84730936 0xb542fe86a70d66) (w 0xae03182c50c32 0xa5a016c0690419 0x6ba017c6a5082a 0xcd40ed80330756)) (q (w 0x205c174802d005e 0x1724085856b08e6 0xb5430185fd012e 0x16031800b000a) (w 0xea41cc841500e1 0x1435482dd066a 0x25c2e485e90086 0x1f32002c02b021e))))) (q (q (q (q (w 0x1f6c01886810416 0x14342867f0ee2 0xb542fe817f0056 0x5c003802700c6) (w 0x22002c023003e 0xdf43e680130292 0x1402e80e102da 0x5c003801f08f6)) (q (w 0x2240548044800b 0x73c054865f022a 0x140548809000a 0x2e21d8372800f) (w 0x140e780cb0cb1 0x5e21d84588027 0x18a009c0270025 0x5c338401f935e))) (q (q (w 0x5e35886ad0d4a 0xe64353800b0cdd 0x25c2f180170802 0x274047812b027e) (w 0x32405c80cf0012 0x440e7801f015e 0x1e0098005000e 0x45c51581050221)) (q (w 0x160028013000e 0x5a2003c53903a9 0x29c50a400b80c2 0x53c05d81388023) (w 0x3416c401381c6 0x3604b85690206 0x5e04f82f51231 0x16a400b81690271)))) (q (q (q (w 0xab400280e30216 0x27c0a6401781ae 0x20ac254401f8272 0xc2c1c78493064e) (w 0x6b40a740238122 0x60008a148057 0x5a016c1e901ed 0x7a000c0df0002)) (q (w 0x40d6814f00be 0x1ec179800501c6 0xc340b880b6802f 0x100432f401f83c6) (w 0x7c4ab802f8c8e 0x3a405f81f10026 0x3c400b808500c2 0x52c00080050136))) (q (q (w 0x1a5434980148003 0xdf4240865f0072 0x4e32a82f302ea 0x8c0a7808d015e) (w 0x14000807b05e6 0x5e016804c802b 0xbcc002808d0055 0x7ba00fc07b0002)) (q (w 0x2043298409081e 0x53c03c80cd0047 0xbcc000800501d6 0xae00f807b002a) (w 0xac32f82ef0c11 0x25c2b485e3003e 0x1ec00080af002a 0x3642ab4015804e)))))) (q (q (q (q (q (w 0x54419d81030d26 0xf242b487250126 0x5bc04b800d05b2 0x11c432f837d078a) (w 0x23445685d50102 0x2bc0f8814f00ce 0x5400080c3030a 0x20ac4a2400d800a)) (q (w 0x1ba00fc47d01f6 0x1964085816f04f2 0x194c0a7801f0cbe 0x1400080a7011a) (w 0x224012401f802a 0xc340c0801705b2 0x8a00bc09101f6 0x5c0a7819500f2))) (q (q (w 0x3400080f3015e 0x3600f8015000a 0x197c32c803902dd 0x9c00080af001a) (w 0x46c035804a801b 0x1fa41c84015801a 0x540cc80e70da2 0x140948173031e)) (q (w 0x200ac00d0002 0x34002812902e6 0x185c399840c802f 0x7e16c88490112) (w 0x7c32f81ab0cb1 0x1fa404b8569009a 0x3440f4820b027e 0x11c405781890346)))) (q (q (q (w 0x540d280170052 0x2200ac001001a 0x140468087035a 0x5e00a82f30002) (w 0x405780150026 0x1f3c1cd4013800a 0x178c50287f703de 0x31c3298257012e)) (q (w 0x1ac1f5812f0012 0x1c04084813903d2 0x2bc177865f01d6 0x25c2f1856905e6) (w 0x46c002810b0b52 0x7c30a8256803f 0x16a400b800d0002 0x4e00a80130216))) (q (q (w 0x1400ac1290321 0x4e009800d0002 0x5e030806b01a1 0xad200fc18b0096) (w 0xe4c32f84151342 0x2bc01d82070f7a 0x14a41704023831a 0x21400480410102)) (q (w 0x4a40b9801f0046 0x14009807d001a 0x34380401f8002 0x22fc00b81388047) (w 0x4c006802302c2 0xca44bb8210802f 0x6c1bd853309f2 0x7240e3802f074e))))) (q (q (q (q (w 0x4e405180e701a2 0x8c09a86d1013e 0x5cc0c7801f002e 0x340098001000a) (w 0x54002800d0252 0x600680050002 0x3610e84911285 0x340ff813f05e5)) (q (w 0x572006c0050002 0x4e0ff816702b2 0xb8c1e68011070d 0x6dc24a81ed0952) (w 0x240da815d10f6 0x26c02380130286 0x3840b3814704e6 0x1400081ff001a))) (q (q (w 0x2ac01081708003 0x452006c1ad022a 0x53c0a98529091a 0x38c0778139001a) (w 0x2006c001000a 0x22008c00501de 0x4a400881270232 0x360008005001a)) (q (w 0x1400680ef0015 0x9c0dc400b8002 0x2ac08785a303d2 0x140048129035a) (w 0x400580b9019e 0x51408680088017 0x7fc008815b0256 0x600280010016)))) (q (q (q (w 0xdc32e40058306 0x3632a800b8002 0xfa008c2130001 0x10c31681bf0572) (w 0x1c9408780e504fe 0x9b2009c23b012e 0x5600481d1034e 0x1b417c80350989)) (q (w 0x9cc156801506a2 0x182c00083ed06d2 0x14198801d021e 0x6ec43e4017801a) (w 0x61421183770726 0xaea00dc23b03ea 0x5400d80d5015e 0x7d413982ad0026))) (q (q (w 0x94c32f83ed06d2 0x161c087860b06fa 0x4400080490216 0x12041798175114e) (w 0x46002800d002e 0x61400481a700a1 0x41b482ad01a2 0x44031401383a2)) (q (w 0x14006800f000a 0x4a006ca130caa 0xda42c382ad039a 0x1400680010216) (w 0x1a9c0bb86a4801f 0x1c6c031848100e6 0x3c002800d0002 0xda41568192801f)))))))) (q (q (q (q (w 0x108c06a40118002 0x4437b82db0726 0x41b482ad0e36 0x26bc0068005001e) (w 0x682007c005001a 0x1bdc00c401180fe 0x2400081f50022 0x32400280b9019e)) (q (w 0x46006800f0152 0x2400883d10039 0x3c05c80a9019e 0x36013800d000a) (w 0x5f400481a902bd 0x3e00682eb02d6 0x2e32a8a130015 0x4600080270305))) (q (q (w 0x66c0ab824302cd 0x14c40b1847b001a 0x48401e82ad033e 0x1c0e581b3004e) (w 0x44070800b0152 0x6140e94007801a 0x5542d181d70b06 0x2409586410276)) (q (w 0x405087d50202 0x714070818701fa 0x14ca004c00f001a 0x93c0f684bb1222) (w 0x55414381d70312 0x18c095826d017a 0x3c004816d0a72 0x2c0008187038a)))) (q (q (w 0x1c006801101c2 0x33c31580028013 0x284069812b04da 0x38400580010382) (w 0x622001c00d0022 0x9cc0b3813d02ae 0xc0b6847b07da 0x3400880010012)) (w 0x12000c027000e 0x4006837d00ba 0x4e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h12 h55 h56 h59 h61 h71 h76 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have good : Claims4 f s2538984 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1214,Z2200,Z3803⟩,⟨(R u65 Z450 65),(R (R Z1441 u76 76) u96 96),Z2594,Z3970⟩,⟨Z735,Z1779,(R (R Z2961 u123 123) u125 125),Z735⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),Z3524,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1262,(R Z2297 u61 61),Z3858⟩,⟨Z557,Z1490,(R u60 Z2656 60),Z4059⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1828 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1064,(R u56 (R u48 Z2031 48) 56),Z3613,Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),(R Z2354 u62 62),Z3900⟩,⟨Z638,(R u126 Z1536 126),(R (R Z2747 u119 119) u125 125),Z638⟩,⟨Z926,Z1880,Z3324,Z926⟩,⟨(R u82 Z1108 82),Z2091,Z3665,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z402 u71 71),(R Z1367 u59 59),(R u48 Z2446 48),(R (R Z3930 u12 12) u76 76)⟩,⟨Z663,(R u98 Z1735 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z663⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),Z3456,(R Z964 u81 81)⟩,⟨(R (R Z1178 u71 71) u119 119),(R u34 Z2134 34),Z3738,(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1234 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3823⟩,⟨Z512,Z1447,(R (R Z2619 u55 55) u59 59),Z3978⟩,⟨Z750,Z1790,(R u60 Z2969 60),Z750⟩,⟨Z1027,(R (R Z2005 u111 111) u119 119),Z3559,Z1027⟩⟩,⟨⟨Z194,Z1273,Z2309,Z3868⟩,⟨(R Z561 u76 76),(R (R Z1497 u95 95) u125 125),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4108⟩,⟨Z805,(R u98 Z1839 98),(R u128 (R u126 Z3216 126) 128),Z805⟩,⟨(R Z1072 u81 81),(R (R Z2062 u112 112) u120 120),Z3619,(R Z1072 u81 81)⟩⟩,⟨⟨Z314,(R u82 Z1322 82),(R u126 Z2374 126),Z3907⟩,⟨Z647,(R u63 (R u32 Z1563 32) 63),Z2753,Z647⟩,⟨(R Z938 u17 17),Z1887,Z3333,(R Z938 u17 17)⟩,⟨(R u82 Z1115 82),Z2106,Z3686,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1388 u95 95),(R (R u48 Z2456 48) u64 64),Z3940⟩,⟨Z669,Z1746,Z2922,Z669⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),Z3465,(R u18 Z972 18)⟩,⟨Z1182,(R u98 Z2154 98),Z3758,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1241,(R u48 Z2224 48),Z3830⟩,⟨Z530,Z1464,(R (R Z2642 u119 119) u123 123),Z4038⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z1796 u97 97),(R u126 Z2998 126),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1039,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3574,Z1039⟩⟩,⟨⟨(R u1 Z211 1),(R Z1282 u81 81),(R (R Z2326 u111 111) u125 125),Z3882⟩,⟨Z621,(R u32 Z1502 32),(R (R Z2721 u55 55) u61 61),Z4119⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,(R u126 Z3222 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),Z2067,Z3635,(R u18 Z1081 18)⟩⟩,⟨⟨Z318,(R u82 Z1332 82),(R u63 (R u48 Z2388 48) 63),Z3915⟩,⟨Z652,(R u63 Z1573 63),(R u126 Z2787 126),Z652⟩,⟨Z949,Z1894,Z3341,Z949⟩,⟨Z1146,(R Z2115 u97 97),Z3716,Z1146⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2488,Z3950⟩,⟨Z701,Z1764,(R (R Z2935 u59 59) u61 61),Z701⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3491,(R u82 Z997 82)⟩,⟨(R u56 Z1189 56),Z2172,Z3764,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1251,(R u60 (R u48 Z2240 48) 60),Z3837⟩,⟨Z551,(R Z1473 u61 61),Z2647,Z4045⟩,⟨(R u32 Z780 32),(R u34 Z1810 34),(R u60 Z3087 60),(R u32 Z780 32)⟩,⟨Z1053,(R u56 (R u48 Z2019 48) 56),Z3589,Z1053⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R u48 Z2331 48),Z3886⟩,⟨Z631,(R u32 Z1514 32),Z2732,Z4153⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,Z3318,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1089 18),Z2083,Z3644,(R u18 Z1089 18)⟩⟩,⟨⟨Z395,Z1355,(R u63 Z2396 63),(R (R Z3923 u12 12) u76 76)⟩,⟨Z657,(R (R u32 Z1629 32) u64 64),(R u56 Z2872 56),Z657⟩,⟨Z960,(R Z1903 u97 97),Z3397,Z960⟩,⟨(R Z1155 u55 55),(R u34 Z2125 34),Z3724,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z443 65),(R u60 (R u32 Z1401 32) 60),Z2525,Z3963⟩,⟨Z722,(R Z1769 u33 33),Z2948,Z722⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z3498,(R u82 Z1008 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2193 u59 59),Z3784,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1230 u96 96) u120 120),Z2211,Z3806⟩,⟨(R u65 Z452 65),(R (R (R Z1443 u76 76) u96 96) u124 124),Z2598,Z3971⟩,⟨Z747,Z1780,(R (R Z2964 u123 123) u125 125),Z747⟩,⟨Z1021,(R Z1982 u55 55),Z3536,Z1021⟩⟩,⟨⟨(R u65 Z130 65),Z1265,(R Z2299 u61 61),Z3860⟩,⟨Z558,(R Z1494 u95 95),Z2683,Z4060⟩,⟨(R u48 Z792 48),(R u98 Z1829 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u48 Z792 48)⟩,⟨Z1065,Z2041,Z3614,Z1065⟩⟩,⟨⟨Z302,Z1311,(R u126 Z2361 126),Z3901⟩,⟨Z643,(R u63 (R u32 Z1557 32) 63),(R (R Z2748 u119 119) u125 125),Z643⟩,⟨Z934,Z1881,Z3325,Z934⟩,⟨(R u82 Z1109 82),Z2093,Z3670,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z403 u71 71),Z1370,(R u48 Z2448 48),(R (R Z3934 u12 12) u76 76)⟩,⟨Z664,(R u98 Z1736 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z664⟩,⟨(R Z966 u81 81),(R u34 Z1912 34),Z3460,(R Z966 u81 81)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3739,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R (R Z2221 u111 111) u123 123),Z3826⟩,⟨Z524,Z1452,(R (R Z2620 u55 55) u59 59),Z4017⟩,⟨Z751,Z1791,(R u60 Z2981 60),Z751⟩,⟨Z1032,(R (R Z2006 u71 71) u111 111),Z3560,Z1032⟩⟩,⟨⟨(R u1 Z205 1),Z1274,Z2320,Z3875⟩,⟨(R Z562 u76 76),(R (R Z1499 u95 95) u125 125),Z2700,Z4109⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u98 Z1841 98),(R u128 (R u126 Z3217 126) 128),(R (R (R Z826 u76 76) u96 96) u112 112)⟩,⟨(R Z1074 u81 81),(R (R Z2063 u112 112) u120 120),Z3620,(R Z1074 u81 81)⟩⟩,⟨⟨Z315,(R u82 Z1323 82),(R u126 Z2375 126),Z3908⟩,⟨Z648,(R u63 Z1569 63),(R u56 Z2756 56),Z648⟩,⟨(R Z940 u17 17),Z1888,Z3335,(R Z940 u17 17)⟩,⟨Z1129,Z2109,Z3688,Z1129⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R u48 Z2458 48) u64 64),Z3944⟩,⟨Z671,Z1751,Z2932,Z671⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3467,(R u18 Z981 18)⟩,⟨(R u32 Z1184 32),(R u98 Z2157 98),Z3760,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1242,(R u48 Z2228 48),Z3831⟩,⟨Z531,Z1468,(R Z2643 u119 119),Z4039⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1799,(R (R Z3015 u114 114) u124 124),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨Z1043,Z2011,Z3575,Z1043⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),(R (R Z2328 u111 111) u125 125),Z3883⟩,⟨Z622,(R u32 Z1503 32),(R (R Z2722 u55 55) u61 61),Z4127⟩,⟨(R u82 Z906 82),Z1855,(R u126 (R Z3228 u125 125) 126),(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),Z2076,Z3639,(R u18 Z1083 18)⟩⟩,⟨⟨Z320,Z1341,(R u63 (R u48 Z2390 48) 63),(R (R Z3918 u12 12) u76 76)⟩,⟨Z653,(R u32 Z1617 32),(R u126 Z2788 126),Z653⟩,⟨Z950,Z1898,Z3382,Z950⟩,⟨(R Z1151 u55 55),Z2117,Z3718,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z426 1),Z1394,Z2499,Z3951⟩,⟨Z706,Z1765,(R (R Z2938 u59 59) u61 61),Z706⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3493,(R u82 Z998 82)⟩,⟨(R u32 Z1190 32),Z2174,Z3765,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1254,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3848⟩,⟨Z554,Z1478,(R u60 (R u56 Z2652 56) 60),Z4053⟩,⟨(R u48 Z781 48),(R u34 Z1811 34),(R u60 Z3091 60),(R u48 Z781 48)⟩,⟨Z1057,(R u56 Z2021 56),Z3591,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),(R u48 Z2333 48),(R (R Z3895 u12 12) u76 76)⟩,⟨Z632,(R Z1525 u62 62),Z2733,Z4155⟩,⟨Z917,Z1872,Z3319,Z917⟩,⟨(R u18 Z1094 18),(R Z2086 u33 33),Z3651,(R u18 Z1094 18)⟩⟩,⟨⟨Z399,(R Z1363 u59 59),(R u63 Z2398 63),(R (R Z3924 u12 12) u76 76)⟩,⟨Z658,(R (R u32 Z1630 32) u64 64),(R u56 Z2875 56),Z658⟩,⟨Z961,Z1905,Z3422,Z961⟩,⟨Z1156,(R u34 Z2128 34),Z3733,Z1156⟩⟩,⟨⟨(R u65 Z446 65),(R u60 Z1403 60),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3964⟩,⟨Z723,(R Z1770 u33 33),Z2958,Z723⟩,⟨(R u82 Z1009 82),Z1955,Z3500,(R u82 Z1009 82)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2195 u59 59),Z3787,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1232 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3813⟩,⟨Z469,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z2615 u55 55) u59 59),Z3975⟩,⟨Z748,Z1781,Z2965,Z748⟩,⟨Z1023,(R Z1983 u55 55),Z3540,Z1023⟩⟩,⟨⟨(R Z139 u71 71),Z1267,(R Z2300 u61 61),Z3861⟩,⟨(R Z559 u76 76),(R (R Z1495 u95 95) u125 125),(R (R (R Z2694 u114 114) u120 120) u124 124),Z4103⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1836 98),(R u128 (R u126 Z3214 126) 128),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1069,Z2044,Z3616,Z1069⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R u126 Z2363 126),Z3902⟩,⟨Z645,(R u63 (R u32 Z1560 32) 63),(R (R Z2750 u119 119) u125 125),Z645⟩,⟨Z935,Z1882,Z3327,Z935⟩,⟨(R u82 Z1113 82),Z2100,Z3680,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z404 u71 71),Z1375,(R u48 Z2450 48),(R (R Z3935 u12 12) u76 76)⟩,⟨Z665,(R u98 Z1739 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z665⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z3463,(R Z967 u81 81)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3745,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,(R (R Z2222 u111 111) u123 123),Z3828⟩,⟨Z525,Z1453,Z2636,Z4024⟩,⟨(R (R Z772 u71 71) u111 111),Z1792,(R (R Z2990 u50 50) u62 62),(R (R Z772 u71 71) u111 111)⟩,⟨Z1037,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3564,Z1037⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R (R Z2323 u111 111) u125 125),Z3880⟩,⟨(R Z563 u76 76),Z1500,Z2706,Z4114⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1850,(R u128 (R u126 Z3218 126) 128),(R (R (R Z828 u76 76) u96 96) u112 112)⟩,⟨Z1076,Z2064,Z3632,Z1076⟩⟩,⟨⟨Z316,(R u82 Z1325 82),(R Z2377 u112 112),Z3912⟩,⟨Z650,(R u63 Z1571 63),(R u56 Z2757 56),Z650⟩,⟨(R Z941 u17 17),Z1892,Z3337,(R Z941 u17 17)⟩,⟨Z1135,(R Z2112 u97 97),Z3697,Z1135⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R (R u48 Z2459 48) u64 64),Z3945⟩,⟨Z694,Z1754,(R (R Z2933 u59 59) u61 61),Z694⟩,⟨(R u18 Z984 18),(R u98 Z1932 98),Z3488,(R u18 Z984 18)⟩,⟨(R u56 Z1186 56),(R u98 Z2160 98),Z3762,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,(R u60 (R u48 Z2229 48) 60),Z3832⟩,⟨(R Z536 u12 12),(R Z1470 u61 61),(R (R Z2645 u119 119) u123 123),Z4040⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1800 34),(R u60 Z3085 60),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R Z1044 u17 17),(R u48 Z2013 48),Z3578,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1286 u81 81),Z2329,Z3884⟩,⟨Z628,Z1506,(R (R Z2724 u55 55) u61 61),Z4128⟩,⟨(R u82 Z907 82),Z1866,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),Z2077,Z3641,(R u18 Z1087 18)⟩⟩,⟨⟨Z323,Z1344,(R u63 (R u48 Z2392 48) 63),(R (R Z3919 u12 12) u76 76)⟩,⟨Z654,(R u32 Z1620 32),(R (R Z2802 u114 114) u120 120),Z654⟩,⟨Z951,(R Z1900 u97 97),Z3384,Z951⟩,⟨(R Z1153 u55 55),(R u34 Z2119 34),Z3719,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1395 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3955⟩,⟨Z720,Z1766,Z2946,Z720⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z3495,(R u82 Z1000 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2191 u59 59),Z3773,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1256 u17 17),Z2276,Z3849⟩,⟨Z555,Z1479,(R u56 Z2653 56),Z4054⟩,⟨(R u32 Z785 32),(R u98 Z1826 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u32 Z785 32)⟩,⟨Z1058,(R u56 (R u48 Z2025 48) 56),Z3596,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1302 18),(R u48 Z2342 48),Z3896⟩,⟨Z633,(R u126 Z1533 126),Z2736,Z633⟩,⟨Z922,(R Z1874 u33 33),Z3321,Z922⟩,⟨(R u82 Z1103 82),(R Z2088 u33 33),Z3661,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z400 u71 71),(R Z1364 u59 59),(R u63 Z2399 63),(R (R Z3928 u12 12) u76 76)⟩,⟨Z659,(R (R u32 Z1631 32) u64 64),(R u56 Z2878 56),Z659⟩,⟨Z962,(R u34 Z1906 34),Z3427,Z962⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 Z2131 34),Z3735,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z447 65),(R u60 (R u32 Z1407 32) 60),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3965⟩,⟨Z724,Z1777,(R (R Z2959 u123 123) u125 125),Z724⟩,⟨(R u82 Z1010 82),Z1958,Z3505,(R u82 Z1010 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2196 u59 59),Z3789,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1233 u96 96) u120 120),(R Z2218 u111 111),Z3817⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z2616 u55 55) u59 59),Z3976⟩,⟨Z749,Z1789,(R u60 Z2968 60),Z749⟩,⟨Z1025,(R Z1984 u55 55),Z3543,Z1025⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1268,(R Z2302 u61 61),Z3866⟩,⟨(R Z560 u76 76),(R (R Z1496 u95 95) u125 125),(R (R (R Z2695 u114 114) u120 120) u124 124),Z4104⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1837 98),(R u128 (R u126 Z3215 126) 128),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1070 u81 81),(R (R Z2061 u112 112) u120 120),Z3618,(R Z1070 u81 81)⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R u126 Z2365 126),Z3906⟩,⟨Z646,(R u63 (R u32 Z1562 32) 63),(R (R Z2752 u119 119) u125 125),Z646⟩,⟨Z936,Z1886,Z3328,Z936⟩,⟨(R u82 Z1114 82),Z2102,Z3684,(R u82 Z1114 82)⟩⟩,⟨⟨Z406,Z1381,(R u48 Z2453 48),(R (R Z3937 u12 12) u76 76)⟩,⟨Z666,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2912,Z666⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3464,(R u18 Z971 18)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2151 98),Z3756,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,Z2223,Z3829⟩,⟨Z529,Z1455,(R (R Z2641 u119 119) u123 123),Z4034⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1795 u97 97),(R u126 Z2997 126),(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3572,Z1038⟩⟩,⟨⟨(R u1 Z207 1),Z1280,(R (R Z2325 u111 111) u125 125),Z3881⟩,⟨Z618,(R u32 Z1501 32),Z2719,Z4118⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1852,(R u128 (R u126 Z3219 126) 128),(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨(R u18 Z1077 18),Z2065,Z3633,(R u18 Z1077 18)⟩⟩,⟨⟨Z317,(R u82 Z1329 82),(R u63 (R u48 Z2385 48) 63),Z3913⟩,⟨Z651,(R u63 Z1572 63),(R (R Z2778 u50 50) u62 62),Z651⟩,⟨Z948,Z1893,Z3339,Z948⟩,⟨Z1141,(R Z2114 u97 97),Z3704,Z1141⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R (R u48 Z2460 48) u64 64),Z3949⟩,⟨Z695,Z1763,(R (R Z2934 u59 59) u61 61),Z695⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3489,(R u18 Z985 18)⟩,⟨(R u32 Z1187 32),Z2170,Z3763,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,(R u60 (R u48 Z2235 48) 60),Z3835⟩,⟨Z550,(R Z1471 u61 61),(R (R Z2646 u119 119) u123 123),Z4044⟩,⟨Z777,(R u34 Z1801 34),(R u60 Z3086 60),Z777⟩,⟨Z1051,(R u48 Z2016 48),Z3579,Z1051⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),(R u48 Z2330 48),Z3885⟩,⟨Z630,(R u32 Z1512 32),(R (R Z2726 u55 55) u61 61),Z4130⟩,⟨(R u82 Z910 82),Z1867,Z3317,(R u82 Z910 82)⟩,⟨(R u18 Z1088 18),Z2080,Z3642,(R u18 Z1088 18)⟩⟩,⟨⟨Z379,Z1349,(R u63 Z2394 63),(R (R Z3922 u12 12) u76 76)⟩,⟨Z656,(R (R u32 Z1628 32) u64 64),(R u56 Z2871 56),Z656⟩,⟨Z952,(R Z1901 u97 97),Z3385,Z952⟩,⟨(R Z1154 u55 55),(R u34 Z2122 34),Z3722,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1399 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3956⟩,⟨Z721,(R Z1768 u33 33),Z2947,Z721⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z3496,(R u82 Z1007 82)⟩,⟨(R u56 Z1192 56),Z2192,Z3774,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1260 u17 17),Z2285,Z3854⟩,⟨Z556,Z1481,(R u60 Z2655 60),Z4055⟩,⟨(R u48 Z786 48),(R u98 Z1827 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u48 Z786 48)⟩,⟨Z1063,(R u56 (R u48 Z2028 48) 56),Z3602,Z1063⟩⟩,⟨⟨Z288,(R u18 Z1303 18),(R u48 Z2344 48),Z3897⟩,⟨Z634,(R u126 Z1535 126),Z2745,Z634⟩,⟨Z924,(R Z1875 u33 33),Z3323,Z924⟩,⟨(R u82 Z1107 82),(R Z2089 u33 33),Z3663,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1366 u59 59),(R u63 Z2401 63),(R (R Z3929 u12 12) u76 76)⟩,⟨Z660,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z660⟩,⟨Z963,(R u34 Z1910 34),Z3445,Z963⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),Z3737,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),(R u60 (R u32 Z1412 32) 60),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3969⟩,⟨Z729,Z1778,(R (R Z2960 u123 123) u125 125),Z729⟩,⟨(R u82 Z1011 82),Z1965,Z3521,(R u82 Z1011 82)⟩,⟨Z1211,Z2198,Z3792,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
