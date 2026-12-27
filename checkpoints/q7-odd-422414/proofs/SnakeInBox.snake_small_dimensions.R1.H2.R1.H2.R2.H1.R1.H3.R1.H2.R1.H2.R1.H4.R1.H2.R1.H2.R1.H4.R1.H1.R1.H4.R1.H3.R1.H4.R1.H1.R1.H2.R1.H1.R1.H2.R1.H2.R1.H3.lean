import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 100066027552796) (lf 141838208024582) (lf 141838208024582)) (lf 12684992683) (lf 50033618214931) (lf 68727597867123)) (node (node (lf 3422740499) (lf 133055537627226) (lf 3422740499) (lf 3422740499)) (lf 30239992635415) (lf 51133398278219) (lf 3227907)) (node (lf 32437673615379) (lf 1679561) (lf 6375989279) (lf 3293509)) (node (lf 6509830169) (lf 1053955576194228362) (lf 1630362445917470762) (lf 3309933))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 401453) (lf 981902380739747986) (lf 139104933028053)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 11511308763640348606488) (lf 120410617757850) (lf 3391773)) (node (lf 120407060603019) (lf 113812943986823) (lf 1859683) (lf 3244369)) (node (lf 3691307015) (lf 14027432077) (lf 68727060930637) (lf 3342709))) (node (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (lf 63225610002451) (lf 16443482325) (lf 16712106216)) (node (lf 118207768879251) (lf 846779546229620890) (lf 105181121531399715324264476) (lf 3309863)) (node (lf 121508719730843) (lf 7047094345) (lf 128108608643271) (lf 3473755)) (node (lf 401449) (lf 113813078204559) (lf 1135039063399170220) (lf 3506559))) (node (node (node (lf 5301723147) (lf 131955220676686) (lf 5301723147) (lf 5301723147)) (lf 4094074931) (lf 118211594469526) (lf 1139544861982818492)) (node (lf 7896026205551489900678) (lf 139100905906333) (lf 139103053652125) (lf 3522871)) (node (lf 10805829787) (lf 58829979607051) (lf 136905372803303) (lf 3309923)) (node (lf 58827831861259) (lf 123709085573325) (lf 1990771) (lf 2064508)))) (node (node (node (node (lf 9799024774) (lf 123155772080156) (lf 9799024774) (lf 9799024774)) (lf 15906250925) (lf 12470512453668838203410) (lf 68727329415221)) (node (node (lf 5570453523) (lf 128657893703776) (lf 5570453523) (lf 5570453523)) (lf 100617327796375) (lf 12765570287955625001034) (lf 3350935)) (node (lf 50031738740763) (lf 1630279) (lf 53332555735073) (lf 3293511)) (node (lf 123705863938201) (lf 6241755211) (lf 130307900137643) (lf 3408241))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 1744981) (lf 1117027414004367540)) (node (node (lf 47830836387863) (lf 138554572243056) (lf 47830836387863) (lf 47830836387863)) (lf 33539064422427) (lf 68725987057755) (lf 3440927)) (node (lf 120409073901723) (lf 127008023109831) (lf 194621209395299) (lf 3277139)) (node (lf 10847144912192706764806) (lf 8707854109071898132620) (lf 13429788193594314162220) (lf 3449251))) (node (node (node (lf 13624270987) (lf 123157785346106) (lf 13624270987) (lf 13624270987)) (lf 11289920815357093109778) (lf 48934106587159) (lf 68727329235005)) (node (lf 118207768879239) (lf 4094124061) (lf 123709890977949) (lf 3359023)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 127558852821158) (lf 3195229)) (node (lf 15637749927) (lf 114363102445710) (lf 13577380161132188991568) (lf 1294366))) (node (node (node (lf 5301854223) (lf 119861129461846) (lf 5301854223) (lf 5301854223)) (lf 958517) (lf 66526963769431) (lf 8658067569)) (node (lf 88520954929301) (lf 1135011022429847708) (lf 9298167940976811278492) (lf 3506491)) (node (lf 10671579287) (lf 120410416455883) (lf 136904835915945) (lf 3457383)) (node (lf 129204227498123) (lf 132506252353743) (lf 1666395641519816754) (lf 102264782405656)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 3288686607) (lf 133605361361107) (lf 13724936101522781667380)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 450601) (lf 121510733439179) (lf 3547567)) (node (lf 85232590831888008332066826) (lf 56630687948871) (lf 106390194929471084095471648) (lf 3293515)) (node (lf 160532187676712) (lf 5436448781) (lf 1062978719843958954) (lf 3539313))) (node (node (node (lf 1006739467) (lf 113261912113206) (lf 1006739467) (lf 1006739467)) (lf 16107577512) (lf 6241853525) (lf 66528306077785)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 68725718605853) (lf 3178789)) (node (lf 8043618172539944263826) (lf 963883583378350214) (lf 16242262243) (lf 3424599)) (node (lf 127005875298439) (lf 44535523106831) (lf 139104127639757) (lf 3391869))) (node (node (node (lf 7453250302387237781643) (lf 133053390143546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213631667) (lf 12617996333166656897046) (lf 14020102025498287898684)) (node (lf 100615985488007) (lf 68723570860061) (lf 121510733389981) (lf 3522863)) (node (lf 18144022454287) (lf 1044949476249747592) (lf 66528037642343) (lf 3375457)) (node (lf 1044931881915957384) (lf 62127843434573) (lf 13577380161131920359472) (lf 1753174))) (node (node (node (lf 86871016292486) (lf 131955757547606) (lf 86871016292486) (lf 86871016292486)) (lf 16443154611) (lf 66526963769429) (lf 8658034785)) (node (lf 87971199107208) (lf 12483739806) (lf 6510338135) (lf 3408193)) (node (lf 18144022470681) (lf 120410282221707) (lf 1080992019110232232) (lf 3309929)) (node (lf 3288703019) (lf 1080978823360118984) (lf 134706483716275) (lf 123155503644696)))) (node (node (node (node (lf 10134560903) (lf 102265185058846) (lf 10134560903) (lf 10134560903)) (lf 166029477363726) (lf 120410953375891) (lf 136905641320629)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 991285) (lf 990912328639266970) (lf 3162395)) (node (lf 120407194837147) (lf 12027664488512367419398) (lf 123709823778976) (lf 3457359)) (node (lf 12081004712) (lf 15906480331) (lf 62129722712141) (lf 3178869))) (node (node (node (lf 2885902347) (lf 126456051843126) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 7852433429) (lf 13872528070710125199448)) (node (lf 47832446984199) (lf 12685107371) (lf 53332555702301) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 5436416071) (lf 1612345848116297798) (lf 3211609)) (node (lf 1384489) (lf 12322848423588720590862) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 119860592590926) (lf 112161730035853) (lf 112161730035853)) (lf 1089971177462849682) (lf 14430126278) (lf 139104597409980)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 139103322218701) (lf 3326259)) (node (lf 10551960966121102983182) (lf 58829979623499) (lf 66528037642281) (lf 3514795)) (node (lf 58827831877675) (lf 62128917192781) (lf 132506990739632) (lf 1917034))) (node (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 66526963769369) (lf 1056865)) (node (lf 17044376608779) (lf 1441222253529661472) (lf 6376087631) (lf 3547567)) (node (lf 53328528793625) (lf 129206509461643) (lf 59930565173323) (lf 3457387)) (node (lf 3288702989) (lf 63227757764691) (lf 134156727894194) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 63227757748243) (lf 66528306159701)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 51133398278171) (lf 3260675)) (node (lf 50029859659795) (lf 1745097) (lf 1843297) (lf 3342661)) (node (lf 88521357631641) (lf 1053962173263995018) (lf 1630362445917274154) (lf 3342701))) (node (node (node (lf 13355835527) (lf 126454441230366) (lf 13355835527) (lf 13355835527)) (lf 7583703085) (lf 1089988771796639890) (lf 139104933028021)) (node (node (lf 17044108140563) (lf 138554169589866) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 1810525) (lf 3490077)) (node (lf 120409073885339) (lf 127008023060679) (lf 63229100089443) (lf 3260753)) (node (lf 6912663591) (lf 15906611405) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 13624254603) (lf 113262180548666) (lf 13624254603) (lf 13624254603)) (lf 63225878437907) (lf 16443416725) (lf 2040040)) (node (lf 87421443301511) (lf 1548349) (lf 123709890978005) (lf 3162411)) (node (lf 121506840682645) (lf 7047159881) (lf 128108608413863) (lf 3490139)) (node (lf 7046832169) (lf 114363102478534) (lf 1974385) (lf 3539327))) (node (node (node (lf 2080497671) (lf 133054732320846) (lf 2080497671) (lf 2080497671)) (lf 7852171315) (lf 53332287348821) (lf 1056863)) (node (lf 7896026205551422750854) (lf 851282596235411612) (lf 9298167940976811344076) (lf 3211577)) (node (lf 88521357582479) (lf 12175256455500821782538) (lf 132506789404873) (lf 3342691)) (node (lf 10994736881380184383498) (lf 132505178595533) (lf 64329148424243) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 120410953392339) (lf 68727597867093)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 12282290327) (lf 12765570287955625000986) (lf 3449251)) (node (lf 50031738707987) (lf 47834058006599) (lf 53332287299617) (lf 3342663)) (node (lf 88521290514584) (lf 7315497035) (lf 129758144512202) (lf 3457393))) (node (node (node (lf 110511187370119) (lf 136350046027806) (lf 110511187370119) (lf 110511187370119)) (lf 7583703081) (lf 5973385299) (lf 1135041812513849524)) (node (node (lf 47832447000599) (lf 136355683172466) (lf 47832447000599) (lf 47832447000599)) (lf 32439015923739) (lf 53332555816989) (lf 3473695)) (node (lf 120409073868947) (lf 118211393151111) (lf 133606435250403) (lf 3293523)) (node (lf 100616656707719) (lf 1695823) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 48934106488855) (lf 14020102025498824900700)) (node (lf 118209782161559) (lf 8389107771) (lf 139103053766869) (lf 3440943)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 127558852591782) (lf 3244381)) (node (lf 11879653513) (lf 113813011087502) (lf 13577380161132188991536) (lf 1490998))) (node (node (node (lf 9961593097067773902854) (lf 123159664394326) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 7852236853) (lf 53332287348761) (lf 8658067553)) (node (lf 720660063086346376) (lf 1532087) (lf 9298154428528259072156) (lf 3522875)) (node (lf 10671546511) (lf 129206509478091) (lf 136905372803273) (lf 3506535)) (node (lf 129205167022219) (lf 132506252353741) (lf 1666395641519685682) (lf 113259898847256)))) (node (node (node (node (lf 2617434119) (lf 136349911810076) (lf 2617434119) (lf 2617434119)) (lf 3288653839) (lf 120410819158163) (lf 13724936103172250435636)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 450585) (lf 121510733439131) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 47834057990151) (lf 106390194929471083827036192) (lf 3342667)) (node (lf 1417385) (lf 7315628109) (lf 129207784521898) (lf 3359091))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 7852466261) (lf 8121131113)) (node (lf 30238650327047) (lf 1414163272302936090) (lf 68725987057749) (lf 3195173)) (node (lf 8043618172539944263818) (lf 1035941177416278150) (lf 1892455) (lf 3490135)) (node (lf 100066833784966) (lf 43435743043599) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 95118293049483) (lf 136351925076026) (lf 95118293049483) (lf 95118293049483)) (lf 133602945163411) (lf 12617996333166656798742) (lf 139104664527069)) (node (lf 118208171532423) (lf 8389107765) (lf 139103053766813) (lf 3162419)) (node (lf 18144022421519) (lf 1663051) (lf 62129454243913) (lf 3408225)) (node (lf 1400875) (lf 53331750412361) (lf 132507057856721) (lf 1785946))) (node (node (node (lf 113259295359110) (lf 133055269191766) (lf 113259295359110) (lf 113259295359110)) (lf 12685058197) (lf 53332287332377) (lf 1056889)) (node (lf 87971199090824) (lf 499761) (lf 6510338127) (lf 3473729)) (node (lf 2214846493) (lf 129206375243915) (lf 1117020816129196200) (lf 3342697)) (node (lf 4094009387) (lf 1080987069898653896) (lf 134706483585203) (lf 126454038577176)))) (node (node (node (node (lf 11208302727) (lf 113260301500446) (lf 11208302727) (lf 11208302727)) (lf 166029477330958) (lf 133605092909203) (lf 139104664576213)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 335897) (lf 120960977617050) (lf 3244315)) (node (lf 102814874558611) (lf 12027736546106405347334) (lf 15101296800) (lf 3490127)) (node (lf 1368103) (lf 13758980237) (lf 62129722712109) (lf 3228021))) (node (node (node (lf 5033385995) (lf 128655075131446) (lf 5033385995) (lf 5033385995)) (lf 63225475784723) (lf 14832804051) (lf 16712106216)) (node (lf 84023517546404981246148614) (lf 12550824107) (lf 68725987057693) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 5973286983) (lf 1612345848116297766) (lf 3293529)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (lf 1089973376486105234) (lf 14430126230) (lf 139104597278908)) (node (lf 7895918115861830975622) (lf 139100906021037) (lf 123709890863261) (lf 3408183)) (node (lf 10551960966121102950414) (lf 58829979639883) (lf 13282160193960348811304) (lf 3539297)) (node (lf 3959775243) (lf 62128917192777) (lf 132506990543024) (lf 1966192))) (node (node (node (lf 1543675923) (lf 126458467762266) (lf 1543675923) (lf 1543675923)) (lf 3691405351) (lf 103972048106303450790821912) (lf 3162371)) (node (lf 32437673631771) (lf 630857) (lf 6376087583) (lf 3178821)) (node (lf 6509830175) (lf 129207314768011) (lf 59930564976683) (lf 3506539)) (node (lf 7315267629) (lf 63228026200147) (lf 134156727763122) (lf 136349643374616))))) (node (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 63228026183699) (lf 66528306159669)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 12282388647) (lf 51133398212635) (lf 3293443)) (node (lf 32437673615371) (lf 1745101) (lf 53332555800657) (lf 3162439)) (node (lf 123705863954589) (lf 1679437) (lf 1630361895557480490) (lf 3285391))) (node (node (node (lf 11208417415) (lf 128653464518686) (lf 11208417415) (lf 11208417415)) (lf 401449) (lf 1089990970819895442) (lf 139104664330421)) (node (node (lf 17044108140551) (lf 133057014022256) (lf 17044108140551) (lf 17044108140551)) (lf 33539064487979) (lf 53332555817045) (lf 3359007)) (node (lf 120407194820755) (lf 118210990497927) (lf 194620672491619) (lf 3342673)) (node (lf 6912532487) (lf 14832738445) (lf 13429734148749316948012) (lf 3375481))) (node (node (node (lf 10403045515) (lf 117660227125306) (lf 10403045515) (lf 10403045515)) (lf 11289668611578937106450) (lf 1761367) (lf 2072701)) (node (lf 118208171548823) (lf 4094124085) (lf 123709890977997) (lf 3309867)) (node (lf 121508719763613) (lf 14027399367) (lf 127008828350631) (lf 3539291)) (node (lf 860201) (lf 936862535504150670) (lf 62129722695729) (lf 1245208))) (node (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 499765) (lf 66526426882133) (lf 25636634718)) (node (lf 1253401) (lf 1135011022429913260) (lf 8265136760400524181660) (lf 3359035)) (node (lf 10805829783) (lf 12175328513094859710474) (lf 132506789404841) (lf 3359079)) (node (lf 102815948431499) (lf 123709085573321) (lf 63228563054643) (lf 86871619387416)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 133605092925651) (lf 68727597867061)) (node (node (lf 14161191059) (lf 133055940280416) (lf 14161191059) (lf 14161191059)) (lf 100617260679318) (lf 12765570287955624935450) (lf 3482023)) (node (lf 50031738707979) (lf 56630151028807) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 123156108132508) (lf 6241787981) (lf 129758144512170) (lf 3482023))) (node (node (node (lf 109962438189190) (lf 138549069316126) (lf 109962438189190) (lf 109962438189190)) (lf 11879678120) (lf 6241820755) (lf 1135043461982617780)) (node (node (lf 30238650327059) (lf 138554706460786) (lf 30238650327059) (lf 30238650327059)) (lf 11584825526706189451290) (lf 68725718605909) (lf 3490079)) (node (lf 120409073868939) (lf 127007486173319) (lf 15705358563) (lf 3342675)) (node (lf 127005875314855) (lf 44535523139655) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 13624369291) (lf 128655343566906) (lf 13624369291) (lf 13624369291)) (lf 133603213615283) (lf 47834326425623) (lf 14020102025498824900668)) (node (lf 118208171532435) (lf 68723570860085) (lf 121510733455517) (lf 3457327)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 127008761233574) (lf 3342685)) (node (lf 15637815465) (lf 1712209) (lf 13577312604388730732592) (lf 1523770))) (node (node (node (lf 113810124955787) (lf 126458199326806) (lf 113810124955787) (lf 113810124955787)) (lf 12685058227) (lf 66526426882121) (lf 1056893)) (node (lf 87971199107220) (lf 1532063) (lf 9298167940976408625308) (lf 3350935)) (node (lf 720663361889681550) (lf 113813212455051) (lf 136905372803241) (lf 3178857)) (node (lf 102266125508746) (lf 132506252353737) (lf 1666395090623021106) (lf 117657945423896)))) (node (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (lf 2886000655) (lf 133604958691475) (lf 139104933028083)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 991287) (lf 120410684874907) (lf 3211535)) (node (lf 87421711769747) (lf 56630151012359) (lf 123709890896033) (lf 3359055)) (node (lf 1482921) (lf 14027432139) (lf 1941613) (lf 3391859))) (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 5973385237) (lf 8121131097)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 53332555767837) (lf 3227941)) (node (lf 8043618172539877081226) (lf 1035945575462789254) (lf 57731273482279) (lf 3539287)) (node (lf 126455112851590) (lf 12322848423588720623686) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 112711552835723) (lf 138550948364346) (lf 112711552835723) (lf 112711552835723)) (lf 133603213598867) (lf 12617996332616565440534) (lf 139104127525053)) (node (lf 118209782210711) (lf 8389107757) (lf 139103322218709) (lf 3277107)) (node (lf 17044242358287) (lf 50033081294923) (lf 62129454243881) (lf 3440993)) (node (lf 3959791659) (lf 62127843434569) (lf 132507057660081) (lf 1835104))) (node (node (node (lf 113260302033034) (lf 136353804124246) (lf 113260302033034) (lf 113260302033034)) (lf 16443220149) (lf 66526963769417) (lf 8657969249)) (node (lf 1269787) (lf 499745) (lf 6510338079) (lf 3506497)) (node (lf 53328528793629) (lf 129207314800843) (lf 1117024664621220008) (lf 3359083)) (node (lf 7315234859) (lf 1728595) (lf 133605898215603) (lf 128653061865496)))) (node (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 166029074677774) (lf 133605361344659) (lf 139104664576181)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 991273) (lf 120960977551514) (lf 3293467)) (node (lf 120407060603027) (lf 118211393167559) (lf 123709823778976) (lf 3539279)) (node (lf 3691323431) (lf 14832771277) (lf 68726792478797) (lf 3277173))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 16443416787) (lf 16712106216)) (node (lf 87421443301523) (lf 12550824091) (lf 105180088500219139439820828) (lf 3162407)) (node (lf 88521223397525) (lf 7047028807) (lf 1612345848116068390) (lf 3359067)) (node (lf 335911) (lf 114912858300615) (lf 1080994218401956012) (lf 3441023))) (node (node (node (lf 2080497675) (lf 126457662455886) (lf 2080497675) (lf 2080497675)) (lf 1482805) (lf 118211594469526) (lf 139104060407996)) (node (lf 7896026205551489900690) (lf 139100906021021) (lf 139103322218653) (lf 3424567)) (node (lf 10551960965571011592206) (lf 50033081278475) (lf 13282196222757367775272) (lf 3162467)) (node (lf 7181131819) (lf 12396644407632502292552) (lf 132506722107568) (lf 1982578))) (node (node (node (lf 5570207763) (lf 128657491050586) (lf 5570207763) (lf 5570207763)) (lf 3691405335) (lf 103972048137830297449857048) (lf 3187075)) (node (lf 50029859676187) (lf 696393) (lf 6376054863) (lf 3195205)) (node (lf 2214830105) (lf 1053962173398221003) (lf 58830516477995) (lf 3178861)) (node (lf 7315365933) (lf 63227623530515) (lf 133605831098546) (lf 138548666662936))))) (node (node (node (node (node (lf 1204363) (lf 119857237147676) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 12470512451469814947858) (lf 68727329415253)) (node (node (lf 5570256915) (lf 126458870415456) (lf 5570256915) (lf 5570256915)) (lf 12282388631) (lf 50033349713947) (lf 3326211)) (node (lf 50029859659787) (lf 14228750536) (lf 53332555800609) (lf 3211591)) (node (lf 123705863954585) (lf 5436448843) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 13355901063) (lf 131951999451166) (lf 13355901063) (lf 13355901063)) (lf 925745) (lf 1089990970954113170) (lf 1135043461982863540)) (node (node (lf 30238650343447) (lf 136355548954736) (lf 30238650343447) (lf 30238650343447)) (lf 33539064487963) (lf 53332555817037) (lf 3408159)) (node (lf 120407194820747) (lf 127007083520135) (lf 194621209362531) (lf 3162451)) (node (lf 56628540137479) (lf 15906480269) (lf 13429788191944845393964) (lf 3424633))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 11289920813158069854226) (lf 48934106587207) (lf 68727329366109)) (node (lf 100615582834823) (lf 4094124077) (lf 139103322218715) (lf 3326251)) (node (lf 121508719730837) (lf 15638012103) (lf 127558852821190) (lf 3178845)) (node (lf 11879653543) (lf 114363102478478) (lf 62129722499121) (lf 1277980))) (node (node (node (lf 5301723143) (lf 138552290541646) (lf 5301723143) (lf 5301723143)) (lf 434197) (lf 53332287348809) (lf 8658067577)) (node (lf 5972893719) (lf 1135011022429913244) (lf 9298167940976811344028) (lf 3391803)) (node (lf 10805829775) (lf 12175328519691929477130) (lf 136904835915977) (lf 3424615)) (node (lf 129205167038635) (lf 132505178595529) (lf 1666395641519816786) (lf 100065759117336)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 3288686631) (lf 118211795902611) (lf 13724918087124272185396)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 450613) (lf 12765570287405265141786) (lf 3514795)) (node (lf 85231410240267290920763402) (lf 56630687899719) (lf 106390194929471084095537184) (lf 3244363)) (node (lf 368681) (lf 7315529805) (lf 129758144315562) (lf 3506545))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 16107577516) (lf 7852433491) (lf 2039929)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (lf 1414163272303001642) (lf 68725718605901) (lf 3522847)) (node (lf 6862900449933387776138) (lf 127008023044231) (lf 16242229475) (lf 3359063)) (node (lf 127004935774343) (lf 44535523139599) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 133602810945683) (lf 12617996333166656897094) (lf 14020102025498824769596)) (node (lf 118209782145171) (lf 68723570860077) (lf 139103053766861) (lf 3506479)) (node (lf 1302559) (lf 15638012041) (lf 1908841) (lf 3318163)) (node (lf 15637749897) (lf 53331750412365) (lf 13577380161132188794928) (lf 1687630))) (node (node (node (lf 113810124955783) (lf 128657222615126) (lf 113810124955783) (lf 113810124955783)) (lf 12148170901) (lf 66526426882073) (lf 8658034801)) (node (lf 84122707067016) (lf 1499295) (lf 6510338139) (lf 3375425)) (node (lf 1318945) (lf 129207314784459) (lf 132506789159081) (lf 3211625)) (node (lf 1417261) (lf 1008921229322191048) (lf 134706483716307) (lf 119856968712216)))) (node (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 166029477363750) (lf 133605361377491) (lf 136905641320661)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 434201) (lf 120960977617098) (lf 3211543)) (node (lf 87421711769739) (lf 56630687883271) (lf 15101296848) (lf 3408207)) (node (lf 1482925) (lf 14832738507) (lf 68727060930667) (lf 3424627))) (node (node (node (lf 5033287691) (lf 123157516910646) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 7852499029) (lf 8121032793)) (node (lf 47832447049751) (lf 12685107379) (lf 68725987057741) (lf 3260709)) (node (lf 1286173) (lf 1646665) (lf 57731273252903) (lf 3178841)) (node (lf 126456052375686) (lf 12322848423588720623630) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 112161729912970) (lf 117661569302606) (lf 112161729912970) (lf 112161729912970)) (lf 837769598330101906) (lf 118211661586583) (lf 139104597410012)) (node (lf 118209782145159) (lf 8389107741) (lf 123709890928797) (lf 3309875)) (node (lf 10551960966121102983190) (lf 58829174317131) (lf 66527500755017) (lf 3490145)) (node (lf 7181017131) (lf 62128917192783) (lf 132506990739664) (lf 1884262))) (node (node (node (lf 113260302033030) (lf 138552827412566) (lf 113260302033030) (lf 113260302033030)) (lf 16443154581) (lf 53332287234073) (lf 1056881)) (node (lf 17044376608787) (lf 401441) (lf 6376087639) (lf 3522881)) (node (lf 2214846489) (lf 120410416439435) (lf 1925227) (lf 3391851)) (node (lf 4094042157) (lf 50033618231379) (lf 134156727894226) (lf 131951596797976)))) (node (node (node (node (lf 10134610055) (lf 119857371365406) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 1089990970954121427) (lf 134706483601589)) (node (node (lf 954862087519248530) (lf 133056611369066) (lf 954862087519248530) (lf 954862087519248530)) (lf 991257) (lf 990912328639266970) (lf 3326235)) (node (lf 102814874558603) (lf 127007486189767) (lf 15101198496) (lf 3211601)) (node (lf 6912548903) (lf 15906513101) (lf 68726792478765) (lf 3309941))) (node (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (lf 63225878470707) (lf 14295916693) (lf 2040052)) (node (lf 100615582834835) (lf 12550758555) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 121506840682651) (lf 5973352521) (lf 1612345298024710182) (lf 3391835)) (node (lf 7046766631) (lf 114912858267791) (lf 1135037413930401964) (lf 3473791))) (node (node (node (lf 43432789794827) (lf 128656685744206) (lf 43432789794827) (lf 43432789794827)) (lf 434227) (lf 14430027926) (lf 1139544861982818492)) (node (lf 7896026202252887867526) (lf 139100905971869) (lf 139103053717661) (lf 3473719)) (node (lf 88521357615255) (lf 58829174300683) (lf 13282196226605859799080) (lf 3260771)) (node (lf 7181000715) (lf 12396716465226540220488) (lf 1085497268139327664) (lf 2031736))) (node (node (node (lf 1812127763) (lf 131956025983066) (lf 1812127763) (lf 1812127763)) (lf 3691307031) (lf 1794139) (lf 3195139)) (node (lf 50031738724379) (lf 178126521466952) (lf 6376054815) (lf 3227973)) (node (lf 6509830173) (lf 981897982156300426) (lf 1630362445917470794) (lf 3244397)) (node (lf 11879686315) (lf 63228026216531) (lf 2007157) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22c61eb84f30769 0xf1a459c3cd078d 0x1d9245ac3cb068a 0x1ee435247658f72) (w 0x1b2a45cc6ef116f 0x14fc10b87670f52 0x1b2e44c883f0346 0x22ee4438551111d)) (q (w 0x1fda45ec7b90ddd 0x22fe453888b08f2 0x5ec460c10902ad 0x220c415885309de) (w 0x231602380709187 0x1aa237bc6910ded 0x1e9a463c7670f52 0x42442448c98f52))) (q (q (w 0x233629585469197 0x1b22467c41b0011 0x1ea43aa48d18f72 0x13d428947a78f4e) (w 0x154431c48d382f6 0x235e00f800891ab 0x199246cc8b70ea1 0x1d4246dc6930f6e)) (q (w 0x1ee43db48dd8f72 0x2386332875111bf 0x1ee437248e38a26 0x1da634687688dcb) (w 0x89c36548e58a7e 0x237c3d246cb914e 0x1b2246fc8d50cca 0xdd424b46c9917a)))) (q (q (q (w 0x23a61a5857491cf 0xf22475c1c90ae9 0x1ee43c348ed803e 0xdb418348ef8f6e) (w 0x23ce34886ae91e3 0x1ad447ac7a30efd 0x23d437f48f78b4e 0x85a47ac2ff0b4e)) (q (w 0x23443c348f98346 0x23f63e0866491f7 0x1abc33286910f85 0x1b343c686aa8d5f) (w 0x2406164880e91ff 0x5ec481c10902b1 0x241e0ee8218920b 0x1742484c17b0fa9))) (q (q (w 0x1e1c289890b8c6e 0x954004490d8ea2 0x1ac43d586d2921f 0x117a369c191048e) (w 0xf8c1834911868a 0x562489c3450666 0x80c32c491591fe 0x1b9437749178402)) (q (w 0x246e2d585d69233 0x1d2c48ec7a30dfd 0x56a25ec4bd05fe 0x1d4a45cc2f91172) (w 0x147a3a9c7b10f66 0x15ac31d491f87d2 0x248e34987ae9243 0x1bd4492c7590ead))))) (q (q (q (q (w 0x1c62494c511124f 0xfb428f47198f1a 0x1c6e3ac871a9257 0x1a2c36e492d8d9e) (w 0x1a9649186a48d17 0x1bc236ec8d90a21 0x207a491c7b10f66 0x484004492f89ee)) (q (w 0x47c0044931823a 0x1ee439e411b8236 0x1ba249ac7511267 0x1ecc37349378d1e) (w 0x1d0a49cc6a70dcf 0xb744484937926e 0x19b4448493b9092 0x46c4988846927b))) (q (q (w 0x24a649482f89263 0x1aec17f86890e05 0x25061f28306927f 0x147c4a1c4d909aa) (w 0xca41e149458a36 0x25062628940928f 0x19924a4c4190011 0x135418347bd8f7a)) (q (w 0xda424e494b89b2 0x105c22c494d899e 0x13e427e8868929f 0x254e34686cc92a3) (w 0x224aac6f30436 0x13f4435495780da 0x23443d7495989e6 0x4cc003813092b7)))) (q (q (q (w 0x4ce1f083068263 0x257641684ff10ed 0x257e09281270011 0x1cc24b0c2330561) (w 0x258e35487318f52 0x1e42397c7b90e5d 0x1efa4b2c5d10d22 0x1b3633286cd0f1a)) (q (w 0x1a4436849678436 0x20cc14a887492d3 0x25b6267830692d7 0x20dc4198469107d) (w 0x25c6397875092df 0x1ab24b9c7b30f61 0x7240cc49758d1e 0x25e614a888e92ef))) (q (q (w 0x1eb4359497b906e 0x1442359c1910dc6 0x1b3a371c68f0eae 0x1a3e356821b0d1e) (w 0x1aea356c6fb05fd 0x1c0c344c1910d12 0x127235dc2ff04ce 0x185431f46cf86ee)) (q (w 0x86c468875092fb 0x249e49382f892ff 0x6424c0c41908b5 0xddc00448f791ee) (w 0x261630a85f89307 0xbe24c3c52b0b19 0x494004495592aa 0x1c563dc87149313)))))) (q (q (q (q (q (w 0x1ecc39f498b8ea2 0x263e339882a931b 0x252c18383eb0a2d 0xf224c8c6210ad6) (w 0x185431d49938652 0x265e38c86aa932b 0x26663358667111d 0x266e3378675111d)) (q (w 0x267633c8673111d 0xf241e1804900e1 0x24be497881c933f 0x24bc27f84fb10d1) (w 0x26861bb8496925f 0x268e16582c91029 0x199417c88bd0f6d 0x202a4d2c2d7117b))) (q (q (w 0x21424d3c84b0592 0x220a4d4c8110592 0x14f24d5c82b09f6 0x140443249ad8aa2) (w 0x13fc43a49af9056 0x1acc15049b19056 0x1ace29188248543 0x148c44449b39052)) (q (w 0x9be137809e936b 0x26de40480fd10f1 0x26e610d88ff02b5 0x116a4ddc9130bb9) (w 0x7242ee49bd881e 0xd2c2b949bf838e 0x202a4e0c5db0bb2 0x270e425882301f6)))) (q (q (q (w 0x56a3e0c7590f81 0x19c445346af8d5e 0x1e2a4cdc99b1116 0x163c29849c58d1a) (w 0x12c443c49c7809a 0x163a4e4c8091122 0x17024e5c2010416 0xc141f949cd873e)) (q (w 0x1ee43ba49cf8606 0x274619683c88eeb 0x274e16881dd0565 0xe0a3cbc7a90f2d) (w 0x1ee43c949d5872a 0x17641cf85be8f27 0x15cc2ee47b98bba 0x276627787d293af))) (q (q (w 0x276e41a81a310f5 0x1eba4eec4f50f91 0x102c18349df8eea 0x27764ee87d493c3) (w 0xf224abc06f12ad 0x7fc0cc49e3879a 0x279e3d5867a93cb 0x27a60c880010d62)) (q (w 0x20aa4f5c1d703be 0x1ecc3ca49ed8c02 0x27be0ee821c8f2b 0x26264c4804500e1) (w 0x20b24f8c2951141 0x1b2417c49ed93da 0x19ec00046c98432 0xd1419a467b8cfa))))) (q (q (q (q (w 0x27ce01383c88cfb 0xf1a4fac6010bd5 0x1fea33ec3cb0cfa 0xaca4fbc293052a) (w 0x77442949199232 0x20dc279883093f3 0x27f61f3830693f7 0x1baa4ffc08f0011)) (q (w 0xa4c3f646918d22 0x28060d1853e8dd7 0x164a501c4f30f9d 0xf2a502c04b009a) (w 0x1242c94a0786ea 0x13c442b4a09808e 0x16ac2c64a0b90b6 0x1a3634686f2941b))) (q (q (w 0x195a507c9d90fa9 0x1a343c54a118bfe 0x1e2e2d586568d1b 0x179a509c1c70369) (w 0x132c4b64a158c62 0x1f5250bc49712db 0x282a50cc7cf09e6 0x1064250495992b2)) (q (w 0x16545084a0b8256 0x1e343bc4a118bce 0x197413a86568ef3 0x195c13a86288f1b) (w 0x8fc1584a1b8cba 0x1dde3d98776943b 0x108a50fc26d04ad 0xf9c1e44a21887a)))) (q (q (q (w 0x17562ea85bc9447 0x289606180bd0011 0x1972513c5230b09 0x1a441574a298b2a) (w 0x23ee47d82189457 0x1972516c21f0bb9 0x1eac3934a2f8882 0x1c32518c6fb0e4f)) (q (w 0x1804433470d8f56 0x250626189409467 0x145a51ac51b0a3e 0xdd42504a3787d2) (w 0x28ee27b87d29473 0x194251ec2270fb5 0x18b42fc4a3f8b2e 0x290e04b80089483))) (q (q (w 0x1282522c31d08bd 0x165c2e74a47882e 0x1d9e3d487669493 0xc1a3d4c3290795) (w 0x13141834a4b863a 0x293e18e83c2949b 0x175c2ed81cd0ae5 0x294619584608ae7)) (q (w 0xc1a529c1850a39 0x117c1ca8a55868a 0x10ec1834a578a2e 0x27aa52dc91114b3) (w 0x130c5264a5d862e 0x8c40c9822e949b 0xe7452c845a845f 0x1162118c31d093a))))))) (q (q (q (q (q (q (w 0x28442bf4a5f877a 0x298e0b2851a94c3 0x16f2532c54f0c85 0x299e32b865b0416) (w 0x173a099c3e50265 0x256c32848fb91f6 0x198c0ee85970432 0x29a61f483c292b7)) (q (w 0x2962368c9650da1 0x1f4a4b2c3e507c2 0x1942535c7cf09f2 0x1bea349c6930f5e) (w 0x279e17f800113ce 0x29b611a823d13d1 0xc1a537c2750c59 0xe7428d4a7187da))) (q (q (w 0x13dc42b4a738a3e 0x1f3a42bc95110b2 0x24fc0c8495189fa 0x25464a887d0927f) (w 0x13a2493c9270a1d 0xf2a273c4e7060a 0x1d643c744e9809a 0x29de20b845a94eb)) (q (w 0x126c53cc4410bed 0x840044a7b8822 0x29fe1ba83c294fb 0x2a0606780d70011) (w 0x2a0e25083970935 0x2a1627f80a902ad 0x1a9a543c2510bf9 0x23842874a898f66)))) (q (q (q (w 0x2a2e4c687ba91c3 0x12a4546c6650912 0x279a547c4ef0cd6 0x152a548c35506ba) (w 0xe02549c34b068a 0x2a5624d8497009a 0x2a5e13885f30c51 0xc1418183f10a2d)) (q (w 0x2a6e1d185be9533 0x2a762c282ab0bd9 0x1a4e24486930e79 0x1cf62a785ff0c71) (w 0x177254fc5970afd 0x25c42894aa18ac2 0x2a2439f497188a6 0xbfc48e87208e7f))) (q (q (w 0xfdc4f343dd87ba 0xfac538491d8802 0xd6c07e848c94e3 0x175c1048a9a9513) (w 0x1d6447e4a9b8bba 0x23642894aa38e86 0x2a9e07d8156954b 0x267a554c32908c1)) (q (w 0xf1a555c3c90042 0x1c4a556c04d008a 0x41b286870dda 0x2ac62d8858a955f) (w 0x29d43ab4ab386d6 0x29d611585ca8eaf 0x2ad62a983db0b91 0x55a53ac55914e9))))) (q (q (q (q (w 0xf5c2e44aa5954a 0x2ae62b28548956f 0xf4c2894abb835a 0x2afe23c850e957b) (w 0x1f0633287c10e65 0x1eec3324ac188a6 0x2b1610181ec9587 0x2382563c4bb11c1)) (q (w 0x1ecc3dd4ac98952 0x1eee33287b18f62 0x1c0c17f4acb8c96 0x2b363d7864c8e07) (w 0x6642e081af1571 0x2b3e03683ca9573 0x2b462e082030b25 0x1ede3db88dd0a19))) (q (q (w 0x1942399c7590e65 0x2b023d8c6650f62 0x1c0f648dd816e 0x1f0a569c2571583) (w 0x199415a8ad58d22 0x2b661bc800895af 0x116a370c6f90dc1 0x238237cc459004e)) (q (w 0x8c1e14adb8302 0x7c1e54add878e 0xac256fca510656 0xfa456e4ae185a2) (w 0x2b960cb85c095c7 0x1162573c6e10505 0xcd2574c6f90666 0x173a575c3c315ba)))) (q (q (q (w 0x2dc0ab4aed87ae 0xe8c1cf851695df 0x23be477866495e3 0xbfc3ae87ab0df5) (w 0x2bce2a885388df7 0x1d563aa873108a1 0x190a57ac3530b25 0x6b42a44af78ad2)) (q (w 0x92c2fc4af98ad2 0xc1984afb8c32 0x1bfc17f4afd86fe 0x152401483308dff) (w 0x1532580c54715ff 0x23ac2a64b03865a 0x158431d48eb8a8e 0x2c1e01083c8960b))) (q (q (w 0xad2584c6150cad 0xc2422e4b0b8212 0x2c361b58aea88bb 0x125a587c3070266) (w 0x15c2588c36f098a 0x17fc3274b138392 0x2c5e084848c962b 0xbfa58cc03706cd)) (q (w 0x14842fb47018e02 0x17f4138862c9637 0x7ec47a4b1d8bee 0x1e9e3d3863891eb) (w 0x157a58fc79f0c1d 0x6fe29c853f037e 0x6623dbc7b70cc9 0xfdc5484b218ada)))))) (q (q (q (q (q (w 0x28c417f4b238802 0x1d0e3ac87429463 0x1992592c12d0941 0xc1bf4ad595aa) (w 0x2ca618283f0964f 0xdfa265c4cb0cad 0x2cae2c6858b009e 0x195a56acad50561)) (q (w 0x122a596c61b09aa 0x239a545c6651516 0x252c32b4b2f8986 0x2cce18888b09663) (w 0x116259ac0910011 0x2cd422d4b378652 0x2cee2b085d69673 0x2352045c08b04dd))) (q (q (w 0x19e4469426f8cde 0x235606089bc91a7 0x2412460c4fb1181 0x135c54c490589ea) (w 0x25c627889709533 0x2b22493c679124d 0x13d45524ac989de 0x269633689a4954b)) (q (w 0x2486c6731219 0x1a1c00046858d0a 0x19fe33f80008d0f 0x2340c6810001) (w 0x1ac40c840018d06 0x1ac635a81908d07 0x64235ac6b70321 0x1bf417f41918d72)))) (q (q (q (w 0x1ade3e1866485ff 0x1a82332c7bf0cc9 0x1d6435146a18f66 0x1ae63d5875c8d47) (w 0x1a6237ec7ab0e09 0x1eac35e46998f56 0x1b0e3d586c28d7b 0x19fa382c7ad0e91)) (q (w 0x1eb417f467f8f5a 0x1d263d1879a85ff 0x1ac2340c7a30d01 0x1e8c37f46b18f46) (w 0x1d663c2875e8dff 0x2391c7850e45 0x1e1435a40018f0a 0x1a763a7869c8d6b))) (q (q (w 0x1c42384c74f0e11 0x1d3c39547118e9e 0x1cee3a7873a8e57 0x1c02342c74f0d09) (w 0x1bb434f47018e9e 0x1b1e37686c68d3f 0x1a1a36cc6ed0db1 0x10f454b46878dda)) (q (w 0x17561cf85d48ddb 0x271a3a7c4ff15dd 0x19ac564475d8096 0x1e1627f88dc8ebf) (w 0x1e6e23684650e01 0x123c22a81550775 0x19944c687310e32 0x1c5a3d1cac30f7a))))) (q (q (q (q (w 0x64c4eb47ab931a 0x15cc3d6c5bf0412 0x1efe07f8ae08f67 0x25cc2e582f30c99) (w 0x1f0e3328ac3138a 0x24fa46ec3a30bb5 0x23bc2e749c7867e 0x2a5e34685ce93af)) (q (w 0x1272564c6850dad 0xda45754ae186e2 0x2cf62da857295df 0x17f253cc43b14f1) (w 0x66259fc5f9087a 0x1241c14b418b6e 0x16fa5a1c3c90786 0x2d162eb85dd0412))) (q (q (w 0x2d45a3c0af0d0d 0x1a225a5c15b1693 0x185c5824b4d85aa 0xc4c18589e6969f) (w 0x1a96352865096a3 0x2d4e165868d05f1 0x108258dc3f51635 0x14842fe4b558132)) (q (w 0x2d66343876296af 0x1cb254bca9705f1 0xfd42fd4b5b8d0e 0x2d7e14e86d296bb) (w 0x2d5a5b0c29d13d1 0x1ec25abc23307ea 0x158454d47b18b2e 0x275e2cb89d69537)))) (q (q (q (w 0x19742b282050459 0x2d8e2da85d70bb6 0x105c5b2c395092d 0x11825b3c4c50a2e) (w 0x25d40ab4b69865e 0x25cc3274b6b91fa 0x2dbe2028a9096db 0x1a4a5b8c7af0c9d)) (q (w 0x192a349c59706b6 0x25cc24485e70af2 0x2dd638c83ba96e7 0x193c3df85e30915) (w 0x178e2f1864e8f7f 0x196a5bbc2330bd5 0x80c2e04b79887a 0x2df6568858a96f7))) (q (q (w 0x11425bfc0a108bd 0xc2c5484b818156 0x1c043b84b838626 0x2e1e2d58b2a970b) (w 0x2e262d287010f01 0x1dbc2ad4b8b83fa 0x2e3e56e8008971b 0x24fa5c8c495155a)) (q (w 0x17225c9c5a30b42 0x165c2e44b9591de 0x1a1c385831a972f 0x2e6e3108a669733) (w 0x195a5cec0f50939 0xdd45be4b9f8c42 0x2e861fa845a96fb 0x1efe25880ff0f7d)))))))) (q (q (q (q (q (q (q (w 0x2e8e07e84b10915 0x286a5d2c2750cb9 0xe5c2c54ba7873e 0x15fc0fa85a89753) (w 0x2eb651884069757 0x2a325d7c35b0911 0xf5c3db4a8d86b6 0x156e0e2855a8f6f)) (q (w 0x116a5d8c6870e15 0x13841834bb3818a 0x2ede32e8bb589be 0x15ca5dcc6890f05) (w 0x165c3254bbb879a 0xc241fa8458977b 0x2f064588489177f 0x117c22c80930849))) (q (q (w 0x16963bf85a49787 0xc8c5e2c5630a8d 0x2f2629085e8978f 0x151a5c6c2ff1719) (w 0x14ac5e34bcb8646 0xd1c1a285d6979b 0x176c1a585d8979f 0x2f4e062845e97a3)) (q (w 0xeea5eac52b1639 0x2f5e1898453001a 0x18425ecc52b0b15 0x10342fb461184d2) (w 0x184431c4bdb8c36 0x2f76065845e8c23 0xed25efc61d0bf1 0x10225f0c38d0712)))) (q (q (q (w 0x2f8e22784530106 0x18e25f2c3990701 0x24c004455b8ab6 0x2fa608e800897cf) (w 0x1d2e37f874b097d 0x2fae2d6836f0b15 0x2c661dc8b190769 0xc1a5b4c0d716d1)) (q (w 0xe4c47a4bed978e 0x2fbe2a885c90ba2 0x2fc61c983890afd 0x11625f9c6890ee5) (w 0x1d4c2874bf58646 0x29e458e4bf78c9e 0x2fee017867a97f3 0x291a5dec6011779))) (q (q (w 0xdec24e4bfd8242 0x3006138819897ff 0x300e2a683470a91 0x2caa3aac7550a1d) (w 0x30162958bd9072e 0x1162603c32f08bd 0x1b740ab4c09979e 0x30262d58c088dbb)) (q (w 0x22605c5ef0cb1 0x2caa606c0c90182 0x25c2114c0b9816 0xdbc5888c0f893a) (w 0x22f2608c305098a 0x2d45484c138596 0x305e188844e982b 0x193a60cc3f5089d))))) (q (q (q (q (w 0xa745c94c1b8c6a 0x1944327860d0c16 0xf442d085c8983b 0xc0c1a28bc2983f) (w 0xc0c1918bc29843 0xc042b18b449847 0x309e0508ba0984b 0x1272614c3f50bd5)) (q (w 0xe0424e4c2b86a6 0x2a542118007012e 0xb6416d8198985b 0x30c600f8be6985f) (w 0x30ce26884cd060d 0x162c2c983a316f5 0x30d62ff863c96f7 0x117a61bc0d3180d))) (q (q (w 0x1c343564c3981a6 0xc9422f4c3b9632 0x30fe12185ea987b 0x1572371c6e311f9) (w 0x1d4c3284c41970a 0x1d4e25d82d10a22 0x2982621c0290365 0x126c24e83f506a6)) (q (w 0x1524621854694c3 0x3116191845e9887 0x1152623c36f060d 0x162a624c403015e) (w 0x159c2a34c4b8b5a 0x2f2e2b38bca989b 0x1432627c0d7180d 0x2a92628c4b308c6)))) (q (q (q (w 0x15843214aa58152 0x31562b5864298a7 0x175a62bca5915d1 0x303c24b4c598b5a) (w 0x16cc4e5865c981f 0x317608e849a98b7 0x27a262fc2cb05f1 0x8cc1464c618486)) (q (w 0x2ac61b78ab098c7 0x1942632c34b0c85 0x1a1c3894c678b8e 0x2c6402f806518d3) (w 0x2c661888c490772 0x31ae3de87970bcd 0x14f2636c3f51765 0x1140044c6f8a9e))) (q (q (w 0x31ce170865c98e3 0x15b43214c758b66 0x31e60ff822c98ef 0x31ee1ca83970a2d) (w 0x18aa5a9cb530ba1 0x1642315c571032a 0x29c448d459186a6 0xfee1fd8b6e98fb)) (q (w 0x31625b7c3ff182d 0x1f045b74c1794e2 0x316630c863e8f83 0x2c2263fcaf71885) (w 0x82c32d4c8192da 0x1c544998bc09907 0x2f062ca86588e2b 0x32161d18399092d)))))) (q (q (q (q (q (w 0x2e5a643c39d060d 0x16ec0cc4b9787ae 0x31a663483669913 0x2c22645c5b70cb1) (w 0x17e2646c3070b6a 0x2f2a5aac5f716aa 0x1ae43414c8f8a56 0x1efe16887be9923)) (q (w 0x303a649c3290a8d 0xdac1834c9586d2 0xcac476845e992f 0x3266310863e91db) (w 0x326e0cc81ef0d11 0xd9264ec43d060d 0xc1a64fc6ad0e1a 0x10f44734ca18c42))) (q (q (w 0x11ac5c04ca38882 0x2e6e5cd83069703 0xc1a64ac3051929 0x327a5cfc96d173e) (w 0x3e45a54c9f8076 0x30cc24e40f982b2 0x182411b85e8994b 0x113c00a831a994f)) (q (w 0xc745e14ca988a2 0x11c1e34cab8606 0x32be1bc8593195b 0x312a658c31f0785) (w 0x25c5c84c4b86d6 0x2e461ba88e7093a 0x1c1a659c6010c9d 0xc0c2724cb585fe)))) (q (q (q (w 0x8a41158688996f 0x32ee05b815a9973 0x2265ec25f0da5 0x33060958cbf825a) (w 0x14e2661c353078d 0x1c0458f4cc58612 0x331e5d0848a963f 0x33261358433163d)) (q (w 0x332e20d80cf08b5 0x1034666c6170bed 0x1944664864a999f 0x107409584a09993) (w 0x33461cc85d68257 0x27f2669c36b0785 0x15ac5a249fd87c6 0x335e18383e719ab))) (q (q (w 0x116a66cc3e7149d 0xc045864cdb8836 0x337620885f6961b 0x2d0a66fc0b71181) (w 0x338e1808ce1863a 0x2d123d6c3990f59 0x1eb42b94cd199a2 0x339655680088f5b)) (q (w 0x912673c39714b1 0x328431f4ce98daa 0x33b6380879e99d7 0x2d12677c7570a25) (w 0xc241b485390a9e 0x1612678c3c9078e 0x6c45814cf383c2 0x317620e8c5c9607))))) (q (q (q (q (w 0x33d60d8832d0a95 0xca422f8093166d 0x1e9e3d3851299ef 0x33e618285b51435) (w 0xc1a626c31f1899 0x15a431e4cfb873e 0x1d5e3ab85d099fb 0x114267fc3210791)) (q (w 0xffc2274d0187fe 0x24de49b82b29a07 0x105c682c31d08b1 0x91436c87029a0f) (w 0x188c31f4d0984c6 0x343634882b29a17 0x2e4a687c4c7146d 0x15a688c60d0c16))) (q (q (w 0x3fc24540578736 0x345629588ea9a27 0x2f9a316cae50c59 0xcac22f4ae5804a) (w 0x1a0c36181e29a2f 0x200425d88409a33 0x31b6636848a9a37 0x7e41c884350d75)) (q (w 0x7e609d81390382 0x249a21ac41d0941 0x128235dc2d70976 0xf0620c84610782) (w 0x1f9a230c29f107d 0x20fc4b78479018a 0x14ac2c949278a06 0x347e16b88409a3b)))) (q (q (q (w 0xf2a690c2d10ca1 0x1256528832b092a 0x348e08081050d0d 0x349616982690c9d) (w 0x349e11082250d05 0x34a6165891918bd 0x1a12525ca4b08bd 0xc1a695c103020e)) (q (w 0x642696c4db09ae 0x2002697c221044a 0x347e26d84d91a3e 0x2aba698c26d0cb5) (w 0x25c24b4d33806e 0x33b43084d35893a 0x34de33c88fc99db 0x2b465ec852b15a1))) (q (q (w 0x34e612686190bf1 0x2a7a69dc6310c95 0x8142ed4b1b9636 0x3f427d81589a7b) (w 0x350618f83069a7f 0x23c6384d43929a 0x351603883c698e3 0x14ea6a3c96d0935)) (q (w 0x18ac31f4d498ece 0x181c49f462b8c86 0x35361f383c29a97 0x116a6a7c6b10e1d) (w 0x2b9422f4d5193fe 0x1b4410d4d5388b2 0x246648c82f88da3 0x128424e843b190d))))))) (q (q (q (q (q (q (w 0x35561388256990f 0xf226abc5fd0bee 0x80c0cc49d593aa 0x356e2cf864c9ab3) (w 0x17f26aec4170bf9 0x357e20b85f704e2 0x17f26b0c1f313d1 0x357e20b8d5f04ae)) (q (w 0x151c2a681c90365 0x2d665ac85289ac7 0x162a6b2c1810fdd 0x2862562c593158a) (w 0x1f424abc9dd12ae 0x1f542788957019a 0xca42a64d6793ba 0x4941e087d09ad3))) (q (q (w 0x1f542788a0f12ae 0xf066b389dd1432 0x117c00ec01d01e1 0x12544fd82930fd6) (w 0xbbc3ea84f30012 0xf04507816d024e 0x9dc04f495793ba 0x1bac076863f0886)) (q (w 0x283c0b6811912d6 0xbbc3ea84f11066 0x255e1e0895713ba 0x30c3ea84f10dd5) (w 0xd14643496b93ba 0x359e1e583c713f7 0x20ca6b5c377024e 0x35ac00480d112d6)))) (q (q (q (w 0x13c450789dd12b2 0x3464ab83c10faa 0x280c0698d6b0011 0x34450787d50782) (w 0xc1a068c95713ba 0x1bac41949578646 0xbbc0b680cd017a 0x27741e080d1024a)) (q (w 0x3463ea84f1141e 0x2762092c3291ac5 0xf063ea89dd12be 0x1bae0d2819f13d1) (w 0x18f24acc5230bcd 0x276231ec25b04e2 0x27740af83c1092a 0x163a1e0c7d501a2))) (q (q (w 0xf2a24ac3530b2a 0x241bb83c70462 0x8c622d84191a2e 0x17aa4b5c6c30d05) (w 0x115c1e549d98f2a 0x280e1e083770942 0x283a6b5c969042d 0x33406980091406)) (q (w 0x1a540354a0393ba 0x8c4507406b8cfe 0x117a118c3c11406 0xd1c22f43c18652) (w 0x8c61188a188d2b 0x280e01080230a99 0xc1a507c695060d 0x2444670494d929a))))) (q (q (q (q (w 0x268c3e64a198602 0x27740b3823099c3 0x34627887d101a2 0x2c94211843b0939) (w 0x34606887d48463 0x108a4eec3cd1985 0x68c4434d6d8876 0x288e1908a229adf)) (q (w 0x35c618384111a8d 0xf9c5a283470791 0x147c26b81329ae7 0xe5c1e34d758a36) (w 0x35e618f894a9aef 0x21f26bdc51b01a1 0xd1c19a4d7d8a46 0x19fc35f81a89aff))) (q (q (w 0x360e29185e89b03 0x164a6c2c56b0bad 0x1f226c3c58d0732 0x362e3e78d8980d2) (w 0x1aba6c6c0a70d5d 0x35bc41b4d8f80d2 0x364605b84509adf 0x364e1b784c50939)) (q (w 0x210c40d80fb1009 0x209c07d880e9b2b 0x3ec4044d97909e 0x366e25d850e9b33) (w 0x17326cec5af0b19 0x19dc45445cd844e 0x4fc2754d9f8cda 0xeda09fc5170a3e)))) (q (q (q (w 0xc441dd4da187ae 0x172a6d1c861112a 0x19d455b4da5844e 0x28ae51586b6956f) (w 0x10ec2124da78596 0x14a26d5c4931b53 0x300c1984dad8d72 0x36c6295854c9b5f)) (q (w 0x15326d9c52b0a91 0x10ec2104db58612 0x28be51786289b6f 0x124c641cc830cad) (w 0x16cc2c64db98dda 0x189e51786269b77 0x28be25484ab1029 0x36f640984790fc5))) (q (q (w 0x36fe44184790fdd 0x17626e0ca710bb9 0x1d8c2934dc38b56 0xd6c1da4dc58d12) (w 0x372618483ba9b8f 0x12241848b750e81 0x372e207830696eb 0x22126e6c35b0fb1)) (q (w 0x28be51788070976 0x13aa519ca3310c5 0x19626e7c51b14e6 0x148c41c4dd18c2a) (w 0x37561d185bc9ba7 0x13aa5aec5ff16b9 0x27226ebc3010606 0x375c28d49c9945e)))))) (q (q (q (q (q (w 0x37662cb8824945f 0x375632c8dd50cb5 0x376e22d86f901b1 0xe744a5896d09c9) (w 0x271a6eec441176a 0x7dc0e08265071a 0x172c326864b0b92 0x48424e49c78cd2)) (q (w 0xf3428f4ddf86f6 0xb8432c4de182de 0x379618283ee9bc7 0x145a6f3c3d70a21) (w 0x15442e54de994f2 0x26fa6f6c2271bd7 0x15bc2a48547068a 0x37c62f8852e9bdf))) (q (q (w 0x30961818a711849 0x2e962d58ba50f15 0x377632c8ddd0cb9 0x4ba6f9c5610bb1) (w 0x19e456d4df5809a 0x37de538851695b7 0x12326fcc5ab0cb1 0x141994dfb86b6)) (q (w 0x2e526fec4251786 0x196a5cac6690b2e 0x7742c04dff85be 0x380e254881e9c03) (w 0x38160c985751885 0x86a703c37b0011 0x158c183492d925a 0xbac0f64e098b5a)))) (q (q (q (w 0x38362b383069c17 0x117a707c04d0269 0xdd41e34e118516 0xb9c0cb82e89c27) (w 0x224433888ae85cf 0x19e449e42e99332 0x148c4728664927b 0x11a423787f091cb)) (q (w 0x1fec235888e9333 0x11e43f649999332 0x26412d486b90d6 0x2ca270ac2710be6) (w 0x21ac43a4b298606 0xd6c451486b9332 0x11641a38ae890eb 0xd966a783649c2f))) (q (q (w 0x362a70cc0cb1039 0xa1c6aa4e1b87d2 0x103422d85f70122 0xc046b94d55967e) (w 0x1ee62b687b89ae7 0x387622c83470c85 0x2062620c30b1881 0x1f2270fc2eb05de)) (q (w 0xf5c4184e219212 0x132428d4e23907a 0x389e03488309c4b 0x38a6381805d0d0d) (w 0x196c312c625060d 0x38ae0cb89cd073e 0x24a6164817f1251 0x36aa2eac2090ba9))))) (q (q (q (q (w 0x10c02b4dab812e 0x132e30d84ca80af 0x2c5a62fc66d18bd 0x19a45244b1789f6) (w 0x32ce3338cb29493 0x364251fc669147d 0x13dc6804d9189fe 0x2a2627c8a889a03)) (q (w 0x31425d1c4fb1745 0x13ec4814c5189e2 0x2dbe27c8b6e9207 0x32ea624c4ff1891) (w 0x13d469b4cbb89fe 0x379e33a8de69a6f 0x2e5a6f6c66f1bd9 0x13e43e04b978cea))) (q (q (w 0x1aee0bf86ba8f83 0x31023dcc1930f71 0x19bc46f4c418622 0x2f5e27e8bd691bf) (w 0x1eda577c30115dd 0x19a45a947b78cea 0x34963368d2496a7 0x1e9a716c6751b49)) (q (w 0x13fc5a547a78ce2 0x1e8e28087a29697 0x2c623e1c6670f85 0xc03b4b198a02) (w 0x14070407580ea 0x19d455a407781ba 0x3863358c5081bb 0x2e0255ac669183d)))) (q (q (q (w 0x13dc68144f189e2 0x2e062798da089ef 0x2ef260fc4f31bcd 0x19b46944bbd8cde) (w 0x1ede27987b698a3 0x1d4a546c4f91519 0x19b460947538cd6 0x340e3368da69827)) (q (w 0x22f25f7c66f17dd 0x2cfc5204d298592 0xc002812e9483 0x368614d8682825f) (w 0x2bfa6d3c4a30935 0x24fa57fc8cd0a56 0x148c29d4de783fa 0x38c61ba8d669c5f))) (q (q (w 0x14a2719c3110a79 0xe541bf4e358ec6 0x219c188889a9c6f 0x38ee199845e9c73) (w 0x38f62a48c030ae9 0x38fe44d8551115d 0x39066b8896d15c1 0x2e42721c0370d09)) (q (w 0x13c0f64e45879a 0x1572723c58d0b16 0xc3c48e4e4997e6 0x16346c385c09c97) (w 0x225c2a888aa9c9b 0x393e171865a9157 0x19f26d7cdaf0a99 0x1282728c00306f2))))))))) (q (q (q (q (q (q (q (q (w 0x1612729c5310bea 0x10f422d4e5586b6 0x386670c87e49caf 0x322e2db86271915) (w 0x396645486011149 0x1be272dc4170bed 0x48c24e4e5d882e 0x39861bd8b249cbf)) (q (w 0x1c0a731cb150c7d 0x7c6384e659972 0x399e313865898e3 0x39a63768dab0cb5) (w 0x369a735c3530941 0x1eec6594da787ea 0x2d743274e6d8cce 0x1d0c3d78b5d8916))) (q (q (w 0x206a737c8fd11b6 0x236c5b84e718622 0x12c0278a4696e3 0x39d667b80089ce7) (w 0x39de22c84910785 0x39e642e81a31061 0x1f2c73dc1a30fad 0x39fe07d88069cfb)) (q (w 0x310a740c1591206 0x7743ec4e838ac2 0x2e165c2855e9d0b 0x3a1e42d835b10f1) (w 0x146a73fc1091cfd 0x296437c4e899296 0x2dc05387ec94b3 0x3a3633886e29d17)))) (q (q (q (w 0x1ffa747c67111c5 0x206a748c0ff0212 0x2112749c4f909f6 0x3a563f488190152) (w 0x3a2c3f380a91065 0x68c05387f29d17 0x3a664c68a889d2f 0x34fa74dc1790fa9)) (q (w 0x35ac35b468f8d1e 0x20fc0d188989ad7 0x10b41c689e69d3b 0x253a74fc339010e) (w 0xd144a74ea1868e 0x241bb8e169d47 0x253c2fd85410122 0xc1c2208a791cba))) (q (q (w 0x2a0c53b8a471d42 0x1992752c4170936 0xd46b04ea78cd2 0x2f7a754c21b042e) (w 0x79c6dd4eab849a 0x3ab611382f89b77 0x1702757c23d0505 0x9a40c84eb1874e)) (q (w 0x1a442d4eb3837a 0x3ade03489b89d6b 0x224a75cc5ff0c7d 0x86c483883b0346) (w 0x19dc33988a69d77 0x94612885fa9d7b 0xee275fc09108b5 0x61c28f4ec18622))))) (q (q (q (q (w 0x24de49b848c9d87 0x2d32762c4b30e01 0x32e43d04b4d85a6 0x3b2601a81e29d8f) (w 0x1c0a633cc670dc5 0x183a765c4b70966 0x86a307c2691d8e 0x2af2763c2171d92)) (q (w 0x12dc7624abd88ea 0x18043068dc49d8b 0x39260e28e489b8b 0x85c10c800f0351) (w 0x3b360f781989d93 0x2eb269dcd3b0a19 0x18cc3264ecf810e 0x16c7094ed18b96))) (q (q (w 0x1a0c35e8ec89da7 0x330e02d8cc29d93 0x2e4a76ac7790b01 0x2b9276bc47108ea) (w 0xdd456e4ed986ee 0x2e260fd8b889db7 0x19ea203c42b080d 0xdd45714edd820a)) (q (w 0x169635885a495c7 0x343435b4edf896e 0x3b865778cd69a1b 0x16b4771c36b0b1d) (w 0x16b41b7858e9dcb 0x3ba62618cd69dcf 0x3b0a775c4a3146d 0x2cfc2104eed87d2)))) (q (q (q (w 0x15ec2464eef8bfa 0x26345ae4ef18ca2 0xf845774b5d92e6 0xacc49c815c9de7) (w 0x3bde059867a9deb 0x279a77cc34f0059 0x10e403d800d067e 0x144432783910062)) (q (w 0x4e40ac81570a1e 0x25d449287af0276 0xac437486e50d46 0x13d416880fb0976) (w 0x2eb424540318cd6 0x4ee2b28dc280f7 0xe461a7834d0bb9 0x2a2221cc3d91cc9))) (q (q (w 0x2f444b64dc38e7e 0x3bf609985169df7 0x184a77fc4ab1a25 0x17fc614442f885e) (w 0x30a630a865a8c27 0x1b8a780c6530c75 0xcf42af4f038956 0xa0a782c53b0a7e)) (q (w 0x3b72783c21d02aa 0x3c263418edd8202 0x143277bc0ad1ded 0x7745154f0b88ea) (w 0x17a421785ec9457 0x1ae43d08525085f 0xa3c786c6830d12 0x149430285e89e1f)))))) (q (q (q (q (q (w 0x1a12302c7610322 0x85a788c06300ba 0x26412b4f1383aa 0x3c5e30d865a9e2b) (w 0x173c2e583410ab9 0x176a0fbc1f703fa 0x3a2c40e455d8b56 0x3c667888190903b)) (q (w 0x2d7278dc4c70a35 0x348a78ec4a90212 0x14ac6d74f1f80ca 0x28240258d669b5f) (w 0x3b146974f218b26 0x4244b08f1c9e47 0xbfc39c847a9e3b 0x1ce630b8cdc88f7))) (q (q (w 0x33760ff82090b1d 0x32f2792c1dd055d 0x3c9e15982af010a 0x23da05fc0bf0011) (w 0x92c5ef4f29853a 0x16a2796c52b1e57 0xe2c2d44bb99772 0x3cc61a983c49e5f)) (q (w 0x1a2412187a1085d 0x1ddc2c24f338dd6 0x3c1279ac5231586 0x3ce63448f378ee6) (w 0xe4c79dc1fb0b49 0x3cfe1138c129e7b 0x1a3662f868d1bd9 0x34ba7a0c0691205)))) (q (q (q (w 0xbcc6f54f439e22 0x330c2c14f458ce6 0x3d1e14a88009987 0x220a124cac90491) (w 0x642564c8af0952 0x1a6c0894f499a56 0xe3c3284f4b8d02 0x3d361478d2f0e02)) (q (w 0x3d3e0ad88ff0439 0x1024089869f0e59 0x2141244113810e 0x1a7e05b87ca8493) (w 0x532396c4a90fa5 0x12a43274f518082 0x3d561478d2e9ea7 0x28027abc2d71009))) (q (q (w 0xa3c3414f598622 0x2db62ff8b6c9eb7 0x37ca2f9c5f30c7d 0x25c27aec20b040a) (w 0x3d7e185846707a6 0x1f1a7b0c2d70f8d 0x1d3c3e54f6381fa 0x3d9e23487de9ecb)) (q (w 0x1f3c7b4c3d70fb5 0x3db60318d2a9ed7 0x22f2126c24d0fb9 0x12a45b84f6f843e) (w 0x389e713881696e3 0x11864fb84610fcd 0x111474580ab0fc9 0x3dce034815a9ee3))))) (q (q (q (q (w 0x89c45e4f758152 0x3b8e2d88ee29eef 0x3de63a184490915 0x162a7bdc0b71079) (w 0x23bc2e84f7d992e 0x3dfe1c48aae91df 0x259a7c0c6790fa9 0x18c71449678346)) (q (w 0x101421583871c53 0x23cc245848d1a7e 0x1adc470898d067e 0x3f42558ac30dc6) (w 0x2ec33f86969f07 0x1a5e14a87de8177 0x238447e8f7916d5 0x1ccc24184509ef3))) (q (q (w 0x120e47e88e116d6 0x3e160d1831111c9 0x1f7c7c3c2950f95 0x13c2c48be49f13) (w 0x2bb61138aec97cb 0x1d5e1eb8757183d 0x20b2396c72d0fc1 0xb5c4544e039c06)) (q (w 0x3f443f4f8b901e 0x19ec3be4f8d901e 0x12e425a87029f1f 0x12e623886ac896b) (w 0x3de27c8c29d1699 0x4245b54f798212 0x68c4968ec09f27 0x3e561198ad4925b)))) (q (q (q (w 0x3e5e42c80ff1009 0x2f8a7ccc1cd0459 0x8444814f9b8672 0x23f46098d0d12ea) (w 0x349a7cec1090596 0x8441594f9f9dba 0x1bd637a86e905f2 0x21a643480b71069)) (q (w 0x2e2a7d0c10313cd 0x2e2e325864f071e 0x12327d1c33b0635 0x1b8c4c68fa5870e) (w 0x3dba7d3c4a71586 0x2d347654f6f8586 0x204c16b88ae9f53 0xc00281349f57))) (q (q (w 0x3ebe08487cc9f5b 0xc1a7d8c109105d 0x27e44504fb398aa 0x327e1c38c9e93f3) (w 0x1f327dac5650bb9 0x3bdc6934fb79e82 0x34ac0578b6a9f73 0x6a27ddc0631e22)) (q (w 0x34ba35ecd270d7a 0x19b47ce4fbd84ba 0x3dde33b8f769f3b 0x36d27dfc1d50431) (w 0x8fc56a4db58a42 0x1a0434d810e9f83 0x1a6e0bf87c6821f 0x3c2a05fc0c7017d))))))) (q (q (q (q (q (q (w 0xfec2454f0b87a6 0x68c71943fb891a 0x28a651485829c67 0x21827e1c0350d09) (w 0x204a7e2c85f0b2e 0xa544324f479e8e 0x134c32e4fc79062 0x119c1e988e29f93)) (q (w 0x8fc1ff85ec9f97 0x19e40bf8d289f9b 0x228c254887c9a53 0x42c08686849f9f) (w 0x3f4e0d781989fa3 0x3df618385b11ef9 0x127a7eac05b0789 0xfe44f3449f87ea))) (q (q (w 0x1a1c7d387029faf 0x174031815302aa 0x114472584529fb3 0x3f6e2ab86109c97) (w 0x1a1c252879f0e06 0x2bc3af88e11f76 0x18c02e8e4b02a6 0x1cc446d87a508d2)) (q (w 0x5447d24e4b8f7a 0x392c25388e10a1a 0x236c5618751131a 0x774585415188d2) (w 0x392e2558a889617 0x3e960838361091d 0x200a0e6c1cd13c9 0x38ba725c84d1c96)))) (q (q (q (w 0x2dbc4494fbb8346 0x2e43424fdd90be 0x3f8674287cc9fbf 0x38f27f1c1750f8d) (w 0x3ec4e94fe58366 0x214c45788131056 0x210c483885e9fcf 0x3f8e7f187c89fd3)) (q (w 0x3fae42781dd1139 0x3fb642a89031059 0x3fbe42180691031 0x1f1a7f8c175154d) (w 0x165447d4ff381f6 0x6043f248fb83a6 0x3d043f24ff582f6 0x3fde3f587ef0fd2))) (q (q (w 0x120e23580a90905 0x21927fcc3111129 0x214a7fdc7eb08f2 0x11e44574ffd88f2) (w 0x3ff43f44fff8ffa 0x400625d88129ffb 0x400e40284bb10cd 0x40163fe846b10ed)) (q (w 0x34fa800d001115d 0x401e40a886700d2 0x14447fd83d7117d 0x219a45fc5030a1e) (w 0x3f1432850099f8a 0x32d418d500b90ce 0x363c6ca8b6a996b 0x33b621b8ceca01b))))) (q (q (q (q (w 0x3942807c5ab1c8d 0x17d45bd4a099412 0x238a808c49d0942 0x3fb4442501387ae) (w 0x215408488849fdb 0x3ff47f88dbca02b 0x40661ce84e2a02f 0x1f4a80dc1090fa5)) (q (w 0x407e0ab901d9f5e 0x12627f3cfe71141 0xc440950218242 0x228a018c853115e) (w 0x251a811c85503ba 0x23a459b8c231db2 0x38f41948c9311d6 0x87401c815891d7))) (q (q (w 0x23f435b897512d2 0x10f45e14ed980ba 0x164a812c329166e 0xc0c50d502783d6) (w 0x42442c50298ae6 0x56c0ab80691fde 0x16ec21e8a94a057 0x16ee32d865d0c52)) (q (w 0x18a2816c27104b5 0x2aac6b446299cae 0x88e11181909caf 0x1e941ec83db19d9) (w 0x236c74788e111be 0x3f44234ced8aa2 0x1f42818c803205f 0xa40da503388a2)))) (q (q (q (w 0x23be2a888eea06b 0x40de4258a2b1125 0x40e61238f110dad 0x40ee55388c1100d) (w 0x2b2a530c52314c1 0x34d45c7503d8b2e 0x245648a8218971f 0x21c281fc9fd078d)) (q (w 0x21fa820c7f708d6 0x11ac4225043947e 0x11ac3e850458fd2 0x180446f50478f8a) (w 0x3ac61068eb0a093 0x3b027b8c2791ee1 0x13e46e34ec189fa 0x3bfe2778efe9b8f))) (q (q (w 0x3e927f8c4f51fe1 0x140475b4fa589f6 0x2af62798abc9d6f 0x3c2a6f5c66f1bd5) (w 0x65c6454f0b8ce2 0x3dd627e8f749917 0x1b72494c6791251 0x63c0fb44f589ea)) (q (w 0x7de3358b70831f 0x3e1236ec5011b1d 0x13fc07c4b7189fa 0x34ee3388d3a81f3) (w 0x3c72678ce1319e1 0x19dc60e4d8f89de 0x3c762778f82983b 0x2af27c1c52b0bed)))))) (q (q (q (q (q (w 0x13cc7854abd8ce2 0x3c2e3358f5289e7 0x1d5a6fdc4f91bf5 0x19dc57647578cea) (w 0x275e33489d695db 0xfea0fbc4ef03ed 0x19ac6c743fb89f2 0x13e60ba8f1c89df)) (q (w 0x37926c7c66d1e99 0x10f432b4de58606 0x3d362cb88889e3b 0x2dce4c6879516e5) (w 0x208a7a9c46f0f89 0x3d4c3ef4e719ce2 0x125c1298df49ea7 0x20527c2c5fd0936))) (q (q (w 0x5c43e3504b81fe 0x82c72641718f8a 0x202c07f887aa09b 0x21142348848a09f) (w 0x41462cb87e0908b 0xb2674c00119d1 0x3f8c3ea402d8722 0x212456388028723)) (q (w 0x11a43ea505390aa 0x22442348876a0ab 0x2dfe1848b7e90ef 0x202282bc553127d) (w 0xc44474dbd9b7a 0x271e5c989c68063 0x35a41e081c911d5 0x105c24b48eb9926)))) (q (q (q (w 0x416607d82b09927 0xc1a82dc969120d 0x2fd41834c45988a 0x41761fa8ae897eb) (w 0x362a82fc5230fb1 0x264e02d8e1b1326 0x395e19483e91cad 0x3e12830cc25060d)) (q (w 0x2b5a7c2c41717f2 0x1541d4506383ba 0x5c60b887c880ab 0xc625e0cbc11bd5) (w 0x11a44454bb19762 0x214a438c8a710e2 0x12ac4414845908a 0x3a4473f881ea0cb))) (q (q (w 0x41a607f8dfaa0cf 0x213c425904910a1 0x33c4c0506b90aa 0x41be1778ff4a0db) (w 0x1f8451e8c130f99 0xa7c3fb507185d6 0x41be8379070a0e7 0x13b414384410bf5)) (q (w 0x4124416507188b6 0x22f2824c8231052 0x3b2c7628b4d1a5e 0x379c2e5507591c2) (w 0x9941ec8637053a 0x1c0a83bcf77121a 0x15642d08e6d169a 0x17442e788ab1c7e))))) (q (q (q (q (w 0x141e283850b044e 0x64446f86030e01 0x22b41ec83db058e 0x3cfc7478f771136) (w 0x5ec17790489157 0xbbc41348ab9156 0x18e42ab907502f6 0x22ac45488951cb2)) (q (w 0x1e94835829d0532 0x41da455c2eb11b6 0x11d423888db0f0e 0x1e1c2838e3f844e) (w 0x141e23a847111b6 0xbe465982391e45 0x209c16585eb02f6 0x22a44278e59114a))) (q (q (w 0x116c1fa82ef0a0e 0x11a423a87d10196 0x1bbc3d787951156 0xbac83788db1586) (w 0x22ae1ba8d348a0f 0x39661ba8b7b1a69 0x37ac2e883db1a21 0x236c3c3855111be)) (q (w 0x89c3eb829d0fc2 0x41ae0908ca4a093 0x1f5a824d0490fb5 0x38fc113850b11de) (w 0x18d40fb450ba092 0x21fc42782cb11df 0x116c20b850b1152 0x412423487d10196)))) (q (q (q (w 0x141e83782eb0a0e 0x142e6f685950cbd 0x202c43d84f9112d 0xc744a644f99046) (w 0x17fc251850a8cbf 0x236c46f88e10f0e 0x3e4c43d450b8586 0x3dda4a6c84b1046)) (q (w 0x128c3aa450b8a16 0x1d56250849d07ea 0x379a677ccef0ba1 0x37b41ec829d0532) (w 0x236c7bb8787121a 0x142c2388475044e 0x3882283c5070fae 0x2436281850b85de))) (q (q (w 0x332c00445078a0e 0x2b126f3c4690fa2 0x116c3e84e3f86ea 0x27fc521904988d2) (w 0x141e28387da93ff 0x28406590170fc9 0x3ff44608dbe9487 0x405e05080cb0fca)) (q (w 0x38660508b6b1c31 0x206a837c40d0bf5 0x134c24d507782f6 0x41ee4888332a0f3) (w 0x3f0a83ec17b1045 0x5647e1c191001a 0x25d414c829d03e2 0x23f45b58d291a1a)))))))) (q (q (q (q (q (q (q (w 0x141c3ef507f8592 0x10ac12f8e648a0f 0x23847d38ad507b6 0x34a407f8f031dfe) (w 0x23f43a182c90956 0xb2c2548c669ccb 0x319e46d87af1826 0x204a781c2c70d11)) (q (w 0x10742fe508189a6 0x1d0c663508384a6 0xdd433e4cc791fa 0x421e0508cc6a10b) (w 0x1eac6e3508996d6 0x422e16282468f57 0x38ea846cfd91205 0x279a71dc4250606))) (q (q (w 0x13dc05a80af061e 0x13c656508f9a02 0xa742ab9074995b 0x232430082990c72) (w 0x2b3c41650918f7a 0x423c1848e3906a6 0x3f3c44d84f71e6a 0x1ccc0179023115a)) (q (w 0x2b3e25384a511fa 0x20a4849c1511205 0x2dbc847881aa12b 0x21747a08822a11f) (w 0x2d0c847884b212f 0x214284cc4f70612 0x33e484c8897212a 0x129c1e68acf05de)))) (q (q (q (w 0x238474784a3094a 0xbc3e884690ebe 0xbac47e873312ea 0x12146864acf8a0e) (w 0x38042c28bb903fa 0x226c14c829d0a46 0x215481188ad1f9e 0x129c3af8ac30eee)) (q (w 0x4243f24fcf91c2 0x32c14f8e190fd2 0x109284ac44501aa 0x380422d85951e3a) (w 0x1c41288191366 0x31ac31985389e3b 0x116c22f83f50612 0x1ef43b3884d0a46))) (q (q (w 0xd4c1e383328c67 0xfd4212848f0606 0x240c02d845b08be 0xbbc78e86330212) (w 0x1d0c4ba8007212a 0x128c561877711fa 0x3f3c74783cd11c2 0x2532319c5070b86)) (q (w 0x109284cc0a101aa 0xacc22d82c316f2 0xbbc4118b798212 0x212c44981dd2132) (w 0x2de44145099800e 0x214444f82ef03ba 0x3f3c84c90950c66 0x141c2e188e10946))))) (q (q (q (q (w 0x18ce35b8691000e 0x3a3244fc0d5202d 0x1ecc5bcc3cd0e5a 0x1bac0818158a133) (w 0xa6431b853d0426 0xbc78e88bd0442 0x1ef43b388fd12ea 0x117c1848ac30eee)) (q (w 0x208c121908c9e3b 0x40dc4258897129a 0x426432d82c31e3a 0x10ec1778303060a) (w 0x227c8248425087a 0x18cc23c847108ea 0x1c47e8975159e 0x403a319c2eb0a0e))) (q (q (w 0x22b4408889798ea 0x38e444b84f89023 0x32bc40884f7211e 0x12ac25383cd05de) (w 0x3a3c39984a3094a 0xbc47e875f11c2 0x13e63e884690a5e 0x4254408ce3b08b5)) (q (w 0x1c74783cd195e 0x2de465748978a5e 0x109421e843b0f16 0x11e444f90491022) (w 0x141c47e8975112e 0x18cc27c852f000e 0x1f9227cc50705d6 0xa7c3f44633853e)))) (q (q (q (w 0x32c3198f93112f 0x1d7c3f046338142 0x24745eb83de929b 0xce424082ff0e3e) (w 0x1c7e3e8845308a2 0x2b3e41681511fd9 0x2de61ad8fef0775 0x1ab25ebd0931049)) (q (w 0x2bc33d87991fb6 0x20b23ccce1f016a 0x28a271dc8a31616 0x28ac56b82c3090a) (w 0x2f5c514c4a303ba 0x23f44ba87991c76 0x2b0c3bb86b70d22 0x12943de88c90ebe))) (q (q (w 0xbbc23488e1094e 0x224c58588228f33 0x3bbc11987991096 0x1294253871f05de) (w 0x1ccc34888e11d1e 0x23f435b84690e36 0xbc00385c30fa2 0x22f25ebc52d0bc2)) (q (w 0x1c0c3808d2f1f22 0xd6614c8a8f06b2 0xc1a514c2331451 0xd6c6e44b3d967a) (w 0x28644218fef08be 0x37264268855167a 0x284c1468a290fb1 0x253459e86950bba)))))) (q (q (q (q (q (w 0x3a3c31983cd1b92 0x1c6c283875f11c2 0x28a6561877711fa 0x2cf450c8b791085) (w 0x2134489835910aa 0x2de618488fd0e36 0x3fb47c980811fb1 0x23f44ba8e3b105a)) (q (w 0x209271dc6b70d22 0x12a41ac8cc70212 0x206c50c8b3c86b3 0x331c54683cd0212) (w 0x28643e74f918dc6 0x14146e38913167a 0xc2447e871b1f22 0x38ec50cc7d908be))) (q (q (w 0x117c1fa8b7906b2 0x11c423a889f2092 0xbbc6aa8a2908f2 0x2f5c29688fd12ea) (w 0xd6628382eb09f2 0x2f5e4fe8ce31679 0x2e2a671c56f0331 0x1ebc25486e30c6a)) (q (w 0x3e4623a847111b6 0x1d7c28385770b86 0xbbc5674fd986b2 0x3f667ec87e0959f) (w 0xf343c5873d1235 0x238474788c90946 0x244c656473d8f7a 0x2f3c19983790b1e)))) (q (q (q (w 0x227c824845f081a 0x25d423484790fa2 0x3f642d588fd0e7a 0xbac27c83590a0e) (w 0x2f3c4898b3c86b3 0x31ac19c8d0889f3 0x1ccc1ff84f70bda 0x23263de879711fa)) (q (w 0x1fa406788d51b91 0xf34464829f0fa2 0x144c3af84a5094e 0x236c3a882790a1e) (w 0x148c03c88fd0e36 0x2de2684c84b109a 0x2354824845f07ea 0x11d44228ffd202e))) (q (q (w 0xbbc684847908e2 0x141c281800910a2 0x206a684c8fd12ea 0x2dbc7ee908f1f4a) (w 0x3d044314b6f87fe 0x20a25b7cb6f1052 0xc2402d84f71206 0x2cf26e4cb430cfa)) (q (w 0x425a7ecc7e511aa 0x1f446e48b6f96de 0x1774509828c9b93 0x2642078b3d0d2a) (w 0x18cc6a2881108b6 0xbbc67c83831b92 0x128c25284a7079a 0x170c7e7850f0a26))))) (q (q (q (q (w 0x25d446d87510a0e 0x342447e87430e66 0x2dca509c2eb06b2 0x424414882513da) (w 0x2b0c71d84a9198e 0x4247ec800893db 0x3f663718cc7079a 0x33e4183840f0011)) (q (w 0x3ba207cfd90946 0x10947fb808d811a 0x117c1818cab0692 0xfd417789ed081e) (w 0x11d43e8889f2092 0x284c234847908e2 0x141c47e89751a12 0x226a207c2eb06b2))) (q (q (w 0x5445a549ed959e 0xc4429b881b1db2 0x1dbc2ad88fd12ea 0xc2417f87031686) (w 0x113c18083370c72 0x17e41fa8b3d0bfe 0x2412985fd167e 0x170c3e882ef13da)) (q (w 0x25d42f0852d0a0e 0x12942538513079a 0x1ccc3af87510a1e 0x103c46d87a511fa) (w 0x116a0a8c2eb06b2 0x5441778633119e 0x379c175840f06b2 0x3efa0a8c40f06b2)))) (q (q (q (w 0x1c04697868900b6 0xa6414e83c90e06 0x13dc18483391c72 0x129c1e688ad10aa) (w 0x1d7c3998969094a 0x23f435b88e111c6 0x80464542ff88d2 0x20b22add00f141a)) (q (w 0x2a3c24788550212 0xfd41778ac506a6 0x25d43a1889f2092 0x156c17f87d111fa) (w 0x156c4a684790a5e 0x54417583590a5e 0x25d44f642ff8a0e 0x1cf423488fd0ebe))) (q (q (w 0x141c3e885e108d2 0x332c17f815105d6 0x5461ac82ff0012 0x213403c85231191) (w 0xbfe425800910a2 0xf0c18083990ae5 0xf8c59e43599686 0xc4442c476f860a)) (q (w 0x153c6bf85390786 0xd4c2ca887b0bae 0x7742918f350b02 0x21f43b38777079a) (w 0x1cf43de8ac311c6 0x211c43d9091110a 0x1f4a464c4691102 0x11d4791415182a2))))))) (q (q (q (q (q (q (w 0x424460982991cda 0xf3481449ed8596 0x165447088e30946 0x2b0c3bb81dd0b02) (w 0x22142ad887d0a46 0x141c297884713da 0xd8a509c88110f6 0x1ab4408870d0756)) (q (w 0x11e42388475113e 0x25d4004802f1426 0x16142c0838b11fa 0x7742918ac30eee) (w 0x27b4442855b10fa 0x141c297887b1102 0x18a432b470d908e 0x33c47084a30f1a))) (q (q (w 0x117c46a84f88f1b 0x1c34067878d1b7e 0x77429185810b2a 0x27b4442855b10fa) (w 0x21ec2838ac30eee 0x13e6440852f108e 0x34bc83a872b1f35 0x304c2598299044a)) (q (w 0x1ccc23488e311c2 0x3b14327470d91fa 0x304c14c8d2f0c6a 0x11d446d87af0596) (w 0x1e3605789e88e57 0x284e5068201201d 0x3bea567c60117ed 0xc0c3d646558caa)))) (q (q (q (w 0x1eb647183cd0846 0x1ff43f989ed0ff1 0x2fde065829f0fd2 0x102c5fb8a0f1689) (w 0x54400383710f5a 0xbac47183cd0a0e 0x408c79a88a28f5b 0xa647914a0fa122)) (q (w 0x212c44d8c5f17ef 0x214438688ac9bcf 0x113c19c8de7141e 0x1bbc47188e10fa2) (w 0x252446d88fd0e66 0x12741fa83530f5a 0x11fc47084a30936 0x218a3d6c15105d6))) (q (q (w 0xce46f383112122 0xfd41ba844f1c72 0x1ccc251849b093a 0x23f447088e30dde) (w 0x381a4a4c7d111b6 0x283e24d849d0832 0x252450784a311c1 0x1eb60a882eb0f5a)) (q (w 0x212c42889591099 0x252631a864f0596 0x31ac22f86311989 0x228c3fe85230196) (w 0x128c4a4889b115a 0x1ebc250849d07ea 0x1ef43cb876711b6 0x148c4f6884c8c63))))) (q (q (q (q (w 0x1cac42849ed8bce 0x1cac4f68de68e57 0x1bbc23a86351292 0x1ef43cb88db0f5e) (w 0x408c51388a29293 0x3ff24f6c89b115a 0x128c0658e6d0596 0x25241fa849b2092)) (q (w 0x18c41a989ed0e56 0x1f4423c8ac30eee 0x381c250463188d2 0x1cae23487d120da) (w 0x1f843d786350c95 0x162c24e85950946 0x18c4004837b11b6 0x1eb423487d120da))) (q (q (w 0x18c60a882eb0a5e 0x1fcc3fc8a610fe9 0x28406590328f5b 0x283e4df81b493db) (w 0x96c513c2711a61 0x283c146809914c3 0xfd414f87ad13da 0x238c25183cd0936)) (q (w 0x23f4399815111c2 0x2b0c3bb87bd0f2e 0x141c318852f0ab6 0x134c521409985d6) (w 0x1f4423c849b2092 0x9dc31449ed88d2 0xbe4161865b01de 0x117c4dd8349043e)))) (q (q (q (w 0x1eb418380cb0d2a 0x2ddc146462999f2 0x1a544b647ad8c6a 0x1eb44d44b778bba) (w 0x283c5bb821f05f2 0x134c3718a43079a 0xfd420586290946 0x11e43e882ef13da)) (q (w 0x1e5c3bb809908d2 0x1ef456186ef12ea 0x141c2ad88db11fa 0x54431882eb0a5e) (w 0x18a61a480ee8133 0x18c63e883111bcd 0x260c71c870d1085 0x1ccc22783390c62))) (q (q (w 0x23f447088e30dde 0x1f44234847f11b6 0xfd420e841705d6 0x2642f0849b093a) (w 0x133458e470d82a2 0x1cac06a8a430a5a 0x25d43e8841708b6 0x238447e846908f2)) (q (w 0x128c0a8809905d6 0x87c62f470d8e1a 0x22f42b78a2c8e57 0x196c2db82c30332) (w 0x283c14686ed0cae 0x1f4422880a11c82 0xfd420b88fd0e66 0x242968f2b0936)))))) (q (q (q (q (q (w 0x11a4471873d079a 0x126c20e84170fa2 0x141c0a880990e1a 0x116c06a89ec8adf) (w 0x25d423487d1082e 0x15bc25188fd11c2 0x54404c870d05d6 0x15be4fe83c28133)) (q (w 0x11e4824889f0fa1 0x4244442470d88d2 0x1cf67e7887b1102 0x109418183052131) (w 0x25d439e870d012e 0x141c2e182eb11fa 0x2b1c406473d8132 0x268c68681dd2046))) (q (q (w 0x4843d6c50320a6 0x4743d6488181ea 0x330407a88810012 0x408c4d18d0c8f5b) (w 0x41241fa894910aa 0x11a423c80f51c32 0x41b400481270242 0x33043d684690fa2)) (q (w 0x26239ec0990e7a 0x1cf639e852f140a 0x238c1e68a0f0519 0x252604780950f5b) (w 0x26439e80090a0e 0x1cf604c873d13fe 0x423c247835b10b9 0x20424d4c3ff1fba)))) (q (q (q (w 0x11470783c70c66 0x238c1e68099026a 0xbac27c82eb05de 0x26a46e488508c67) (w 0x1f4c2528cf90cfa 0xf341c686330fa2 0x25d439987430946 0x141c47e88e111c6)) (q (w 0xbc707873d01ea 0xbac1778135008a 0x3c743eb46338132 0x10f432d84f90586) (w 0x38648248dab084a 0x1f4423c873d01ea 0x18cc177813508d2 0xbfa09ac2eb0132))) (q (q (w 0x10b41c1874b1b92 0xcd42278301066e 0x1ccc4ba87d10612 0xe341e688fd0e86) (w 0x34242528b6e85ff 0x1d0c39989750fa2 0xbfc1ac838d11fa 0x1c098813711c2)) (q (w 0xf3439e82790c8a 0x23c04b904911c6 0xbac1778099026a 0x1f4428388c90a0e) (w 0x103c27c413185d6 0x14bc2ad813105d6 0x4c617585070e7a 0xb8c3808fbd1179))))) (q (q (q (q (w 0x196c19c85b70586 0x2884214844f0cae 0x48424b8c0f07ea 0x128c3e88009009a) (w 0x238c1c688fd0e66 0x4c4283809911c2 0x2644a482eb0e7a 0x11433e41358a0e)) (q (w 0xa7c70c42ff809a 0xb0c734828c866b 0x283c2ee821f117a 0x3d419a840f8d2a) (w 0x2a542058307088a 0x41b467c895f19ca 0x238447184a3079a 0x1cf409881350132))) (q (q (w 0x103c18341358a0e 0x124c2058cf91226 0x257c70c845b08be 0x4d423484790fa2) (w 0x4c4283809901ea 0x1cf4175855b0e7a 0x224a098c5070a5e 0x1c7c3cc884b20c6)) (q (w 0x24777802f0466 0x3e9c29685e10b86 0x199438c873101ea 0x1f4c47084a511c6) (w 0x4d63e884690f7a 0xcd604a80970bf9 0x264283852d026a 0x28a209ac2eb0262)))) (q (q (q (w 0x1f4c4a68bdb05de 0x14b409a813105d6 0x13e671d8854881f 0xbbc27c8a1916f1) (w 0x1034663845f0952 0x23cc386889f07ea 0x26407a85070d6e 0xbac09887d3026a)) (q (w 0x103c23a847108f2 0x4d465f8098826b 0x11a44408008881f 0x1bb46dc8e4e89f3) (w 0x1bb625184968c67 0x114405086330519 0x134090849707ea 0xf342518a0f0012))) (q (q (w 0x1ef447188e10e62 0x13e42968f2b08d2 0x4c409a840f0fa2 0x36f2207c5070132) (w 0x87c4708ffd1a52 0x3a8475185df0196 0x128c4b6865308b6 0x13409084971f0a)) (q (w 0x396c4af8a870012 0x141c281840f082e 0x4c42968135066a 0x18c460c41358132) (w 0x128c80184971f96 0x1adc47087310dee 0x39443e884690f7a 0x105c8388496881f)))))))))) (q (q (q (q (q (q (w 0x163c2d585ad081e 0x134022804b0242 0x26428182eb0012 0x54409881350a0e) (w 0x25c82487ac8263 0x141c0988095011e 0x6043e2408f8132 0x20946fd881a812b)) (q (w 0x23a04bc81f1c06 0x29e4271408f921a 0x4c604787de8133 0x13ba09ac4031fad) (w 0x29da0a8c6e70596 0x13fc3e8440f819e 0x177e6418e4e89f3 0xbbc27cc4f90f91))) (q (q (w 0x18ce51a80d08c63 0xc1c3158af11bb9 0x1f4238fc0d11bee 0x13fc437473d9476) (w 0x140442c4799904a 0x14ba3d6ce93103e 0xdd45038ac5065a 0x35c68b48518006)) (q (w 0x2172440c63110df 0x1f3a44fc8230a02 0x2204464c7c90a02 0x209c28088609103) (w 0x22061778880921b 0x176c2c78cdd03d9 0x1f2427d87d29293 0x221427d882c929b)))) (q (q (q (w 0x256e4d1895a9353 0x3bf24f6c9a31e49 0x27fe06889a10822 0x132402d895b12b9) (w 0x27fc33e84a3098e 0x2411380d106ee 0x1f4427f8e1f104e 0x14b484188810f32)) (q (w 0x256e44080088f33 0x1e664a882ef0f31 0xdd40048c710869 0x1a3441144359102) (w 0x26c427f8e1f104e 0x18ec3e88a3d02de 0x257453f8d7f0c66 0x34426388811282))) (q (q (w 0x163c2f7859500da 0x282402384a1093a 0x2204842843505fe 0x1c221ac79906ea) (w 0x1e64440908505de 0x64c0da828c8c67 0x17d4263868d8b82 0x11c250849d0b1e)) (q (w 0x10d431982ff1412 0x34484283751de6 0x348221ac7991102 0x2542319cc5f1246) (w 0xa1c22d4435886a 0x26c620b85fd0f33 0x27fe416850110cd 0x163c2fd8e1d0c59))))) (q (q (q (q (w 0x131c2618307050e 0x241bd8e73092e 0x14b45888ccb08b6 0x34421a84171362) (w 0x13ec41344359102 0x4cc1e1462d90fe 0x286630d906e9363 0x1f92514c0490791)) (q (w 0x26c2516c7ef09f6 0x28a4068840d08ae 0x344206813308ae 0x290e30b863e9363) (w 0x145a21ac4351299 0x2b1e0688a879296 0x116a588c4fb108d 0x2dde0998b6f881a))) (q (q (w 0x2de6129841b0bf9 0x8c221ac2ef0869 0x116a118c007025a 0x256260cca451b96) (w 0x1d943c98af3177e 0x125a3b2c5230f5e 0x2efe2058a5f94be 0x256e27c906d12b5)) (q (w 0x13ee43e84fb1049 0xf1a4adc95b1299 0x127420580450266 0x34426383771342) (w 0x65c10585ba98e3 0x2a542058a1b0b7a 0x2e9a2ddc0d1098e 0x131c28b85bb060a)))) (q (q (q (w 0x4840c545bb81a2 0xd2c5cd8371093a 0x16ec28b851b0c86 0x31c406884c70196) (w 0x16ee21a84f912b6 0x16ec28b907b08bd 0x220406884c718e2 0x2ab22ddc95b09f2)) (q (w 0x127420580d10266 0x256c1bb84f91342 0x4cc52783068b7b 0x2ef250dc4f901a2) (w 0xddc50d47658eca 0x16f426184c512b6 0xdc424b45bd81a2 0x218e280886286e3))) (q (q (w 0x1dd454f89b30a46 0x198c2cb85c90f0e 0x2094280885e9367 0x218e43188288a03) (w 0x125c3c983f512b1 0x26cc2e483530f0e 0x165c33185510c02 0x2ba22e4c8630a02)) (q (w 0x319431587938816 0x145c1e685c9135e 0x27fc486889f01a2 0x16f421a85bb09f2) (w 0x1d9630087648b93 0x1a5428f80cb0315 0xc1c264864318ca 0x26bc06884c3098a)))))) (q (q (q (q (q (w 0x218c2e484a30eca 0x16ec4ff8501086a 0x16f427c889f121a 0x32bc1f08b7c8317) (w 0x10d429780d118e2 0x13e40c5895b1192 0x49c367418b929a 0xc141cc8c0e886b)) (q (w 0x62e177818a8a03 0x13fc70f86330ffd 0x165410f895d0fa2 0x5bc25184c70992) (w 0x28dc1818bcf1b82 0x29a45758d7f123e 0x2204331800906ee 0x24bc0c580d107d2))) (q (q (w 0x62c68780d089ff 0x1c46b945bb925e 0x2bbc51b84c3060e 0x172649780d107d2) (w 0x22042e480712109 0x62c2dd84ff000e 0x26c400444ff925e 0xc7465580cf08b2)) (q (w 0x3441f48ac7148a 0x16ee44084ff0316 0x17261758b111c3d 0xc742b983a30f65) (w 0x110431f435986b2 0x16c10f86c88c67 0x31ec57883c70bb6 0x7741ac863319ae)))) (q (q (q (w 0x28dc1f4866309f6 0x1724165891f02de 0x13fc2de85bb1352 0x2b621acc0d10316) (w 0x13ee5228cd9019e 0x116c065829f1459 0x15cc2d683070876 0x28dc1f489ab09f6)) (q (w 0x62c27f85bd1102 0x267a27dc35901a2 0x23141e345bb863a 0x16ec1838c7b1dca) (w 0x28dc1ac84fb0c66 0x62c06883e91102 0x25441acc2ef09fe 0x13fe0938ae089f7))) (q (q (w 0xa322ddc51701a1 0x32c22f86290116 0x26bc507829f0f8a 0x1314183818b18aa) (w 0x132444084fb0986 0xd643d680d10b76 0x1e4c538408b85de 0xfb427d83590f5a)) (q (w 0x16f6068818b0116 0xccc2de80d508bd 0xd6427d808b07da 0x22e44080d10316) (w 0x39d20c5c2270435 0xca41acc3c90092 0x18c40458881128e 0xdc454a44fb9192))))) (q (q (q (w 0x13ee17784fa86e3 0x13ec06883e91191 0x18a620581328b7b 0x13ec099840b166d) (w 0x2d4a318c08b01a2 0x89c0b7854b0a9e 0x117c28d85c90516 0xca4318862d1352)) (q (w 0x232404585bd079a 0xa2e27c80d109f6 0x33dc59b89411b51 0x172627d80d10116) (w 0x3442e48941125d 0x23222e4c8c909f6 0xb0c54b46318c62 0x195c32d82270b2a))) (w 0x18b44a2902502de 0xf3404586630c62 0xa2c27d88c90b7a 0xa2e27c80d10b92)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,896304297045835911),(22,1085464278494945414),(24,5111781306086415285293226949607455),(42,71334740861516989502693515),(43,13624508557),(53,2877827193384122531846),(58,13825720463),(59,963870386419859607),(61,470969739224293079701220480315445999779858),(69,15436537951),(70,950343644082233480),(71,614087779472288341232139903070),(74,10201341985),(75,7018337715373481954044633355108378),(76,76171292771278136769462476),(93,25993897478173524536410118),(95,100615582834826),(104,1835103),(110,13577312604388663763017),(112,12987070831177098764368),(124,123623216985036756825120782),(135,17530531315172179787726854),(137,282277532887434866873424109578),(141,102814874558598),(146,8523413693780991590534),(149,1094495119531794579),(151,837756402579759239),(152,74961887142613322904117342),(153,123709286916303),(154,34759827421229969580310534),(157,9335137998015349260457),(159,76170628652456088264343707),(168,126039482375448200147853343),(184,86871888822305),(197,166033839407118),(199,911232676960712175905661231149),(200,222104838832168),(223,891425031574052344718489616454),(230,128105185681579),(251,563013731606028348),(252,47189460052425859839010428491902722074),(273,1819516375354712104),(279,1966257),(280,8929210537655118815371),(292,34456525915544701768908806),(294,102816485367922),(296,1099011913835569335),(311,13872496542763753201752),(325,133053189177439),(336,4427461800660425834520),(371,138551150198940),(372,138555109933185),(383,8486466158036507517062),(410,133605830647955),(428,69823399119559065517736070),(434,262466865186226001313681178634),(440,8634067138824709456011),(456,123155906789409),(480,127008023109782),(494,3542153209056389070920),(509,856689267197407851383156326406),(515,12470512453119216607250),(519,1094495120404177043),(535,921139219441970303187357696050),(538,990912328437588107),(540,34155733450810477590773809),(558,118211594076231),(560,16644489368),(573,36271058496239748084465688),(577,316941969976580766386052390937),(586,129204025663563),(591,990912328102002771),(602,1837521980522823709),(604,14315218390085811142728),(606,29017651170518961222123548),(613,1139544312226996437),(627,1135030266232520860),(628,932353984919879819),(631,8458542304514273450104985848602655),(632,12618009843415447429145),(633,12987052816778924777545),(634,316941969902744220258676195350),(635,12618090910408166268998),(636,14362591327),(637,13960142943),(639,990912328303370379),(640,8929291605748087439565),(643,74962256289190917616443486),(645,15033884705),(685,76473708765689471985008826),(686,1139543212648169648),(695,1085484072322023622),(697,9150670557827942711496),(712,1062978719843696715),(722,33853944816841031007174696),(733,14765654111),(742,1657386792527921232),(746,130307833077937),(751,9335151500564874297500),(753,940873120095320660024565923891),(761,136905506840755),(770,8195009592078595304595239553302568),(775,4427745561526441508913),(776,7627107077052457967525339046019156),(777,1666466566462398514),(786,1139545409590984885),(787,9150688575525389566132),(788,8302021239699354034383),(789,76171514204273412018962632),(793,16711917781),(798,9187568547373012902034),(810,9335137990317962666160),(815,76472638732920062094139546),(818,28455207006),(829,213856219643910),(830,8486466158039661658246),(831,216055242899462),(832,218254266155014),(833,213308745809960),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,5111761502976419162642285142917254),(839,27504833454818269948256270),(840,3547451),(841,21270183513565901537836806884918157372),(842,128107534688406),(843,2031671),(844,3186971),(845,10469777441),(846,3318043),(847,100061396852759),(848,3416349),(849,3514653),(850,10589007627788311298108),(854,213310893555784),(855,4722789838828884639758),(856,218256548134952),(857,8633787858466026315806),(858,220455571390504),(859,28992077918),(860,3187043),(861,4612122919274195320861),(862,30829600882747125929402374),(865,3186987),(867,3350827),(868,4722636725238385344526),(869,614090803521047489116298068010),(870,20335034462),(871,990912328437547147),(872,38689795660247136882442254),(873,34456378341592113233592338),(876,3350835),(878,576504185160458262),(880,3547447),(881,4722803383716721328160),(882,3383611),(883,3416379),(885,3800263490556664102922),(886,120410617757789),(890,129359785335496606721720335),(891,3547457),(892,14430126215),(893,195168951697480),(894,3187015),(895,218258695880776),(896,222656742391880),(897,224306009833544),(898,3219805),(900,3318087),(902,47524931426697780667544829889757257760),(904,3318091),(906,8377167514680766094460943858262090),(908,3481935),(909,3514703),(911,5050919223809632209727559885619295),(913,3285329),(915,3187027),(917,1441249195926708256),(918,138553095626845),(919,3383639),(920,3449175),(921,3514711),(924,1121529913046425813),(925,3318105),(926,14631485535),(927,2842911),(929,3514715),(932,3252597),(933,37480131907821365445066780),(935,10551929453568162258970),(937,309517654397566396361548759069),(938,36391713812676230963383885471431262230),(939,34155991763780352463994912),(940,3285347),(942,1090000867430719627),(943,563003285842886688),(947,3449191),(948,3481959),(951,76473708761179823164465352),(954,3383659),(955,3416427),(956,3481963),(962,4722762847470307696671),(965,1139544862318485724),(966,215417284494804797527227973638),(969,8486488680436583743688),(970,3416435),(971,3449203),(972,118211594346675),(973,1824024375511933004),(977,316940156329556390618482655263),(979,299616552193190518950048956448),(980,1040449725315760270),(981,12802522322347705884742),(984,38690238422652149052440636),(987,508960090381549647),(988,9298280541963685331113),(989,25569525854),(990,28186771550),(991,63145348290971402350547985950191345693),(992,38689869442725882091987023),(993,37783396497502685851615326),(1032,599232500292500697545736077446),(1038,7896026205551489368087),(1058,9150593984536695742522),(1064,73148683042801838890008711),(1067,119861130412127),(1076,8043744286519219970071),(1077,1117015867252736089),(1079,118211393020039),(1080,9150666047630171045977),(1082,9298212923638247186507),(1083,9298167937122211668057),(1099,102264782921786),(1109,1058466873409659027),(1112,12322934001327489499206),(1113,113813010628689),(1114,113813011112078),(1115,3383583),(1116,316941062027643773381307973646),(1117,9150621011627119288416),(1118,576512433376854048),(1119,58491062446391488167112047417361137696),(1120,10551947470165694996502),(1121,708176663915671796788658708502),(1123,2941215),(1124,13825720415),(1125,8264979067335235330075),(1126,1094503917638443206),(1127,1094492921112117382),(1128,3383599),(1129,1585320401054597151),(1130,118211795427475),(1131,83022926962826),(1132,2892063),(1133,27717009502),(1134,1085489020191482032),(1135,4464634545523806421080),(1136,4722803383716721393696),(1137,4722803383716452892704),(1138,38689869460746878073749542),(1139,1058466873409683663),(1140,1117024664621293736),(1141,74962330121229603585056975),(1142,118211460325511),(1143,4612231007314721316924),(1144,954876934080757899),(1145,3547423),(1146,37480722275689318188646449),(1147,37480722275684918531293224),(1148,1360143716006101034),(1149,71635164175162867347488782),(1150,28723642462),(1151,2482463),(1152,1080949679992578107),(1153,10551947470165694996494),(1154,10551974509357457203214),(1155,1360145915297792014),(1156,15032655903),(1157,111225898316026437010325552),(1159,1094477525801844870),(1160,118211527385238),(1161,8892366588004559020166),(1162,28411527837543640338743310),(1163,139104596893867),(1164,38687840102695747849551898),(1165,1139543212648366288),(1166,27506272503542194532073478),(1167,132506252337312),(1168,136905574195401),(1169,3121473),(1170,3514721),(1171,74960116147105199498666038),(1172,29319919527915765025341469),(1173,132506252288160),(1174,255044061059643080644877484046),(1176,707150362641645626),(1177,3383643),(1178,2892123),(1179,232760536037143348928926007322),(1180,2580767),(1181,8264992611671437213754),(1182,16913268865),(1183,3099395317540793450536),(1184,1013431426891784399),(1185,1139534415615631567),(1186,139103322103968),(1187,1040449725382910154),(1188,72846488553444473883279498),(1189,139103322218696),(1190,14631026783),(1191,133605361377478),(1192,14362984543),(1193,3481903),(1194,4722636725238116909070),(1195,1040449725651321031),(1199,120407194820742),(1200,1414228693312036890),(1201,2810143),(1202,1013431426354913487),(1203,4722830405312002261006),(1204,3547439),(1205,164380478373928),(1206,139103053766856),(1207,9150593984536427307062),(1208,316941969755201819257287737366),(1209,3416445),(1210,3514655),(1211,128105185640615),(1212,136354475016247),(1213,136354475720800),(1214,16980582643),(1215,194067023839246),(1216,120410952876179),(1217,986402131471908998),(1218,1139547611231699122),(1219,1094504467595583658),(1220,986373540142989446),(1221,2892111),(1222,3416411),(1223,136350046101534),(1224,9335174032310597918945),(1225,8892371098751414288399),(1226,139104933011688),(1227,2744607),(1228,1117015863091470423),(1229,136355549806721),(1230,16644833409),(1231,936862535235387526),(1232,990912328639307915),(1233,138548934582331),(1234,563001633689305117),(1235,1035930179346415677),(1238,13208413754460270542886),(1242,8634085096041432768608),(1243,8265123215508995563547),(1244,28411527819529241829228558),(1245,72846340956976084891861126),(1246,118211795402899),(1247,132505111175335),(1248,9150670557827942449320),(1249,8486340030308973068315),(1250,3481969),(1251,517290344743221007296047717385400513626152),(1252,1135030266030686301),(1253,129206173802669),(1254,1135039063399211180),(1255,131956429463761),(1256,1040445877024571527),(1257,11585118287070851473434),(1258,70730204160228680669446282),(1259,4612194984015461744688),(1260,1878064824006098994),(1261,1035947773277192231),(1262,113808983597131),(1263,3121515),(1264,986406530055766216),(1265,113812742193233),(1266,98967926169768),(1267,3099395317538511470598),(1268,1918659564040838266886),(1269,3947837442596651810822),(1270,11585690271164783878194),(1271,1360145915297710094),(1272,136355146186807),(1273,936862532081139847),(1274,13651153631026661179442),(1275,16644243511),(1276,1117021362931564587),(1277,986403230916862106),(1278,132505379938511),(1280,1612345298024710199),(1281,127008760782983),(1282,129207784136843),(1283,1058466322848465038),(1284,8671005666816961405067),(1285,986406529451647123),(1286,1139543212648317098),(1288,111834973357709642949214290),(1289,9335137998015013822650),(1290,111830102944390724457275474),(1291,1139531116342493384),(1292,1139544310817661106),(1294,11585073225236054728730),(1295,851282596369686674),(1296,1103514963975757970),(1297,1085481323139809415),(1298,87421443301514),(1299,139102986346675),(1300,936862535571259531),(1301,4722848419710847377458),(1303,9298172442926029996188),(1304,186372858675272),(1305,9298248997517256466510),(1306,123709756661920),(1307,132506252443855),(1308,1058466323049865370),(1309,14630510679),(1310,1966129),(1311,14020088508102268911676),(1312,9298276039463032750258),(1313,16712098005),(1314,118211393167510),(1315,1094495120404332698),(1316,13577366650333239574576),(1317,968390482010407062),(1318,123709890977992),(1319,968388282987135177),(1320,968389382498336903),(1321,1013430876397363357),(1322,116562259968199),(1323,8302025743299048464534),(1324,995413728840712327),(1325,8154429270512010625174),(1326,264950301456979708518854885394),(1327,8117553798962191409359),(1328,9335142493365619548306),(1329,123709823377559),(1330,2039913),(1331,9335151511563212128460),(1333,14631419999),(1334,17833685210871661313736710),(1335,1135043461982617789),(1336,132506252378321),(1337,15101173920),(1338,13577380165530571079721),(1339,133605361377430),(1340,133605831188693),(1341,1094498968963555482),(1342,91819019985034),(1343,1058466322915647686),(1344,118209782145162),(1345,120410617782426),(1346,10551929440923711389721),(1347,139103322112200),(1348,104576031414278396255133725),(1349,4722789871818260496410),(1350,4722848418613416312911),(1351,563003285842837578),(1352,27506161805062804009533446),(1353,127007620407462),(1354,8634067138824709456076),(1356,1080987619922919581),(1357,76171514199766513923891408),(1358,7505387856700126030729720984199195),(1359,13356005721448725102666),(1360,1121528813870252208),(1361,23287824478),(1362,2596388616234613303334810356498457),(1363,86441664356061815668711446),(1364,1040449725517127830),(1365,936862535235461278),(1366,114363102093451),(1367,32039412254177976394006534),(1368,1139539913509396685),(1369,1139539913509298381),(1370,13577366650333038239821),(1371,13577312604388730871887),(1372,623993417178057513059625566343),(1373,1085494518957400233),(1374,12987052816778052313120),(1375,871548477747684348347361263641),(1376,102266125508755),(1377,27918336094),(1378,1058470170803519626),(1380,9298276025712023183453),(1381,4722929496601989464156),(1382,15200693646216236204092),(1383,21270183533375360128731592733323919392),(1384,76171292834334579537576138),(1385,6863008549520195027115),(1386,4722789854223926706202),(1387,4722789853673566847002),(1388,1058459725509836934),(1389,436900847076179993),(1390,114363102478471),(1391,968389382498762887),(1393,8892389113150192607367),(1394,116009685147786),(1395,1950088878576943126),(1396,1035946125889749192),(1398,1657386792527863887),(1399,8486488679886492393677),(1400,15906644173),(1401,13208413754460270772294),(1402,129207784259659),(1403,16711999657),(1404,1121523315976364201),(1405,1121529913046130869),(1406,65894353303314524758671559),(1407,73450914556265487358607560),(1408,8560329705974331457736),(1409,1040455772629557383),(1410,136905574195431),(1411,936862535235461255),(1412,1139547611231781084),(1413,11585037213481465954335),(1414,8671005660219488985293),(1415,71032878418060948539039944),(1417,1080992019110232231),(1418,14020628948305098539068),(1419,12765561280205473407007),(1420,465561775549407417097021457150760446427167),(1421,896342341883292443312474710090),(1422,9298276039463033012434),(1423,36272091640008665385730100),(1424,1121528814004240556),(1425,27506272503543844001349638),(1426,986403780672577675),(1427,981897982156300423),(1428,131955691233486),(1429,8707921672962785788108),(1430,1139544312227045589),(1431,8670983144970466771151),(1432,1139544861982859464),(1433,100949475365906288218857546),(1434,98416425255046),(1435,127008023134415),(1436,968389380619190406),(1437,1121528814205984976),(1438,76473708761179823500034248),(1439,133605831123122),(1440,1139543212782157992),(1441,8634058125577939419334),(1442,9298244509318241714380),(1443,15089828482505968271366),(1444,1842020078430904330),(1445,123623216985036756824997898),(1446,224858516987944),(1447,1121529914053157077),(1448,26297235985448724523532298),(1450,9003105606939157643476),(1451,133597307232307),(1452,4206335084793312657414),(1453,186368428949510),(1454,69290938346567771454956415572857290778),(1455,36574212144214308915871762),(1456,4464346277208798609414),(1457,9335137995815588069581),(1458,990912328639324365),(1459,1094498419207758029),(1460,1040449725516931207),(1461,4722789838828884672534),(1462,15385688009759605358652),(1463,133605092925590),(1464,38689869460746877604061239),(1465,69288605738238080202272175032671887442),(1466,492728548786953075409384194062),(1467,8966131047950527881366),(1468,1094498968694874259),(1469,9298240006267967611082),(1470,76171182131347190535807180),(1471,14428987415),(1472,12322934001327489499150),(1473,27506272508047443628711954),(1474,36271907132035531643879464),(1475,76473450479738995181469900),(1476,33853944816845430664527921),(1477,63140926257732844179407098236942032968),(1478,33853797224878442478633000),(1479,8117553795113699328138),(1480,1058466873409667279),(1481,37783101318056363772248104),(1482,4612194984016132948048),(1483,111225787599529900205940815),(1484,30830486416546749686562822),(1485,76473745650166570851860680),(1486,120960977551387),(1487,9335174027361318961352),(1488,14429634643),(1489,12765709898993713274909),(1490,1139543212648267957),(1492,1062978719844114637),(1493,7383693401798483610300883088785451),(1494,34457559077345613054541842),(1495,104576031423286146071412815),(1496,25994783138088232987738118),(1497,118211594150041),(1498,139103053611165),(1499,1139540461520126109),(1500,37480832969660159670714408),(1501,9150670557827942645841),(1502,114852565094406983399596124),(1503,8117553798962392735951),(1504,911200342474988358849300062256),(1505,1089990971021230278),(1506,1085494518957547718),(1507,1085494518957662409),(1508,1666456664482406450),(1509,1121523315976626377),(1510,8966203116541158547657),(1511,132506990485703),(1512,132506990485680),(1513,118210788843673),(1514,76171477315286115515269330),(1515,5132063720829772909830683879964879),(1516,1094504467595583690),(1517,1139544311555875029),(1518,118210789040281),(1519,1139544311555596466),(1520,12322848430735546228806),(1521,6937420966373282454330931436748870),(1522,130305953980587),(1523,116008611299462),(1524,986374640459923590),(1525,1085496717980950733),(1526,8892371099301170544844),(1527,61147003124512628533347499552801423432),(1528,1630361895557636173),(1529,198465338834984),(1530,1040449725651370188),(1531,4612231007314855395377),(1532,9298276039463033086162),(1533,213864339881990),(1534,8966104026352293486731),(1535,1058466873409224843),(1536,134702188298408),(1537,127008761258150),(1538,73450951463264434129682638),(1539,127008022642823),(1540,9335137998014275797193),(1541,5132051339918259620950751416254652),(1542,118207768879242),(1543,8929215044004330766538),(1544,8929282601297611768013),(1545,563001634427633696),(1546,1845914700889494800027447644577810),(1547,8892389116998885998797),(1548,968387733029568659),(1549,114852675792889121291837500),(1550,114852565094405882478395452),(1551,12987016787981905813536),(1552,1089990971021205705),(1553,1089998118048161993),(1554,9298244509318174744777),(1555,14429085719),(1556,1139547611231649980),(1557,120960977158219),(1558,599233709292125307270466224332),(1559,139100906021032),(1560,116008611340426),(1561,121510733349021),(1562,16712007797),(1563,127008022716551),(1564,118210788843655),(1565,55497418992198156086805039802011418694),(1566,118210990096519),(1567,13651113095329265180691),(1568,297137346941367964621597106216),(1569,1044962122311057576),(1570,1040449725651320982),(1571,1058466323184050376),(1572,12618090908207934595091),(1573,1085496717980852429),(1574,1121523315976560841),(1575,127008022913159),(1576,4611951757196500664346),(1577,16712081639),(1578,16712081609),(1579,8486497687635368706248),(1580,16712097973),(1581,1139539913106604205),(1582,1094495670428213395),(1583,1441220604195110944),(1584,284744042610167870445854998534),(1585,100616455241779),(1586,16711819465),(1587,316950433158321369041252868128),(1588,32039854976035745423245318),(1589,4722888963654916227154),(1590,856719492815041154414180786202),(1591,1612416766616059942),(1593,1139540462862180509),(1594,1139539913106366621),(1595,16712081577),(1596,11879669928),(1597,15101173963),(1598,9335137998015416770772),(1599,1121523866068074678),(1600,9335174031210750632136),(1601,139104597278893),(1602,130306826453197),(1603,986403230916870298),(1604,1139541011611418792),(1605,9335169527061702738093),(1606,76473745663681218024734920),(1607,9187573052624927908041),(1608,195166803951656),(1609,1094495670428688586),(1610,8929215044004330725581),(1611,1058462474557808840),(1612,16980582613),(1613,1842071214915747880),(1614,134704336044232),(1615,32039633637626512138633243),(1616,1139547611365736648),(1617,1103511116020621519),(1618,986399382491603098),(1619,13651153627726985224245),(1620,6937391252185562137352696987500616),(1621,1089990971021189321),(1622,114363102224523),(1623,1058470171206344843),(1624,1040445877025063113),(1625,14020088512500852293692),(1626,30830707804499984368852998),(1627,8265136760399987286172),(1628,224857711607857),(1629,10551929453568162258958),(1630,4206100871226155401234),(1633,109415461452963107158966287),(1634,1612398074985767010),(1636,63140926257734053179022696360545189960),(1637,133605092679827),(1638,1121529913046376658),(1639,1121529913046393045),(1640,9298244509318241714379),(1641,1058460275534569670),(1642,76171514199766512380248265),(1643,76171514199766512648708300),(1644,1085485721589465289),(1645,133605092409491),(1646,129206173704365),(1647,86441553801713007995387935),(1648,138550948626493),(1649,1085495616791281836),(1651,121510196502728),(1652,17531416866987303042629638),(1653,139104932692168),(1654,21270163250965454835942610633312895008),(1655,2596428235151942711924782415609888),(1656,7261726632732959085979889155498082),(1657,13355924648406880313355),(1658,1044962121035997319),(1660,9335169527061703000269),(1661,130306356682952),(1662,136905574113449),(1663,936862535436583047),(1664,12618090910408166268950),(1665,563001634427650090),(1666,118211594543305),(1667,1094495120404373705),(1669,16980582581),(1670,4722789854223926640666),(1671,1139543211977171151),(1672,37783396502006285545832488),(1673,104575551798932480008347677),(1674,74962367014719950362837190),(1675,118211392749703),(1676,32038674276311596202786826),(1677,9297978754050212732982),(1678,1094503917571096746),(1679,8302030241399103266870),(1681,1842004685268148230),(1682,208915598639157),(1683,26038665265),(1684,436900844861259805),(1685,1824007878944710662),(1686,123709890822301),(1687,27112407089),(1689,32039412254177976394047494),(1690,120960977551507),(1691,28723388447),(1692,1121529913046163637),(1693,63145469517485573163278127267844948048),(1694,1085497266528559277),(1695,10551947455322220896270),(1696,1040448076048335047),(1697,76473081472792229632860314),(1698,7674777890847317901446),(1699,1139531116342476954),(1700,1896072624640639014),(1701,309520375144662246738926862376),(1702,1085481323207401670),(1703,181972664418344),(1704,968389379008577670),(1705,118210788909194),(1706,1094498968695120058),(1707,8966135548799832473746),(1708,130304208887976),(1709,114852675792886373519163437),(1710,1094498968963571890),(1711,73450582456316567458594962),(1712,18438037404183536125165574),(1713,1040455772025569414),(1714,981868288160776225),(1715,986402131404865678),(1716,1040455773166624934),(1717,576512432571498534),(1718,1089992620221554834),(1719,1035951071812124711),(1720,9335146996416699236506),(1722,123708950970525),(1723,995409880751382670),(1724,9335092956520846581959),(1725,14765260895),(1726,8634058074443668545626),(1727,1049465171377447046),(1728,30829600828698431366184966),(1729,13651113095330943262770),(1730,1121528814205796553),(1731,129207784546474),(1732,10603847695),(1733,13825720335),(1734,38689094463269564758302734),(1735,7707625162205849375140690755248177),(1736,12617969311018801094687),(1737,1058469622188712090),(1738,7600896314770914394139),(1739,8855274911783164182555),(1740,8264843959344266731547),(1741,871548477895258300936769241117),(1742,1085496717980573866),(1743,16913399937),(1744,213308745809945),(1745,6774919088359350094984720541106190),(1746,1657395039200706664),(1747,120406858768467),(1749,133055739748507),(1750,213862662881379),(1751,73450914551752541345202310),(1752,1094503917571063974),(1753,1094503917638443174),(1754,127004733890631),(1755,995415378779332754),(1757,1139539913509134509),(1759,9150566928848098377817),(1760,1085495068646342832),(1761,86744375574962615928217629),(1762,37783396502000237560561704),(1763,12322906976431257542726),(1766,128648968003659),(1767,9298172442926768193692),(1768,1139547611231781052),(1769,8486321992267675230262),(1770,9335151511563211866284),(1771,1135028616763613340),(1772,8633787863964255625246),(1773,7933045807683017572498),(1774,1139540462124204220),(1775,1058466873409249419),(1776,15100157985),(1777,1139544861982433437),(1778,123159598211278),(1780,1094498969366208720),(1781,13577348635934797389872),(1782,1657391190910009447),(1783,1085494518957547689),(1784,134705611301043),(1785,1121528814205984944),(1786,7490215850328657715346),(1787,132506252443860),(1788,1139544862318485692),(1789,12765628834750780792858),(1790,599232500292500700848365093064),(1791,1139544860908757149),(1792,1630362445917470779),(1793,9298140884736309698590),(1794,74962256293718161576345773),(1796,8892398125847945208020),(1797,100616858067082),(1798,1121524415823773900),(1800,118210789040295),(1801,1058466322915647630),(1802,134704335896755),(1803,1049465171444646094),(1805,1085491219281461263),(1806,136903627784393),(1807,12281397278),(1808,15033679905),(1809,8855364996965891448886),(1810,123709756276893),(1811,927841589400092687),(1812,3099395317539383951375),(1813,72544293924475519219761333),(1814,1657386792527921249),(1815,13208386729564038815782),(1816,1058466322848104590),(1817,13208337187767973437495),(1818,224308023345251),(1819,981899631557959818),(1820,9298194954321929101383),(1822,9150666051479267508390),(1823,8670987648569691291786),(1824,9335146996416430424203),(1825,1823999081979174918),(1826,1058466873409658961),(1827,1062978719843827884),(1828,4427691511731091570732),(1829,7018293135022669957784852675117087),(1830,9298240006267967209642),(1832,8671005660219421343883),(1833,8634098664021563957402),(1834,13355924648408021327914),(1835,72846304045480686862852254),(1836,76171182131347190535807123),(1837,1099011914909573335),(1838,133605361377415),(1839,990912328102273181),(1840,1058466323049701515),(1841,14020646962703608021052),(1842,316946805790553202344725839901),(1843,9335169527061367193780),(1845,120410617364555),(1846,4612231017210527318076),(1847,4929066279031579845472555744329754),(1848,8486430102296889712670),(1851,8154447287109476278470),(1852,1035941176207327271),(1853,15435489319),(1854,15436529703),(1855,981870484633411611),(1856,708167594684214036332414230542),(1857,9187564043226314096808),(1858,15703957547),(1859,8265123242997524987979),(1860,139103322046624),(1861,963870386016215063),(1862,4464548966684787605536),(1863,4464548966684519170080),(1864,711654509138894875),(1866,7896044219949998620695),(1867,8486186851288941322263),(1868,126034464712438064106168349),(1869,123147517157401),(1870,1117019163639873575),(1871,28110587830386968389304326),(1873,1094495120404390089),(1874,1094502817254269082),(1875,233104854622302),(1876,747734221765796387574675292166),(1877,1139544311555645621),(1878,1441222257086529568),(1879,11437247068317056942099),(1880,138554573168781),(1881,222109200908327),(1882,1008919572671356943),(1883,2914801757321091604502),(1884,2039925),(1885,91282533493058972573630478),(1886,16644964481),(1887,118211594313875),(1888,12322888959833724805134),(1889,123709018071193),(1890,1824026575072108616),(1891,91284894117785883143143462),(1892,747746613329252432615513079848),(1893,1837537373954220104),(1894,12080971821),(1895,34457559077345613054541851),(1896,7708226811946787259666526789664816),(1897,1058466322915647503),(1898,1914089222441812010),(1899,309521583996843517607345029160),(1900,4722789842127486705675),(1901,1058466322915647623),(1902,1751932692720738310),(1903,2535578531972398459317549885915176),(1904,41875732783973988844894913459260096719),(1905,1139539912234213546),(1906,1085496716705767594),(1907,1085496717511073962),(1908,5111783787106199787650937825910988),(1909,132506252337245),(1910,1085491219147251865),(1911,8966135553199758000274),(1912,517286689427102108695301729244003095109658),(1913,8486515704233438339277),(1914,232750863449850680044907839502),(1915,1751930493697449994),(1916,128104380047494),(1918,123709823811791),(1919,12765583798204147130397),(1920,1139547610829095133),(1921,1842005786659029032),(1922,891425031574052344718489354278),(1923,767614100285683726121861111835),(1924,17833574498879822037737478),(1925,14020088509750865256508),(1926,61479310120983581885907971940762877992),(1927,61479310120983581885907973590030319656),(1928,222653185146895),(1929,1360119526280503334),(1930,950361788171845811),(1931,1139544311153205436),(1932,1918659564041710747663),(1933,139103322202272),(1935,15089792469102649106447),(1936,8670987648569691422859),(1938,1414189110893436978),(1939,777460801270952860481057275944),(1940,37481165011069980727738412),(1942,9335147005214604058805),(1943,13429788193594314154028),(1944,936862535235256395),(1945,4125806661722910735585412702219999988033052682),(1946,38689869460746878073782314),(1947,1010267275345448851108805279782),(1948,7261399777570449922909246547361830),(1949,33853944816841031007215656),(1950,33853944816850376856051752),(1951,563012082136997920),(1952,10551947481162623221791),(1953,234214120738668559),(1954,13577348635934797389885),(1955,136351656935452),(1956,27504981055796855435386886),(1957,27202970889757340920266758),(1958,8634085101539662078048),(1959,28411306458600357314609166),(1960,66497856824778177679360139),(1961,136349643120727),(1962,27112431665),(1963,927827293534535741),(1964,13208332681419566997559),(1965,213308947136552),(1966,1121528813870096557),(1967,38689205287875036433350678),(1968,10470006845),(1969,85768014127131),(1970,10552357313124948500506),(1971,136345952133207),(1972,131947905556559),(1973,131955220553809),(1974,1824007878944710671),(1975,851277644942786592),(1976,711652309847171095),(1977,10551960991959693385750),(1978,10551929466762301792281),(1979,62128715694112),(1980,2596388618048186549767325564010527),(1981,8855256872091256086551),(1982,9335110971468507898056),(1983,32039965665507386935296006),(1984,1835137),(1985,1099011915513651410),(1987,1491065),(1988,2031798),(1989,1135039057962598461),(1990,8855419025868774957083),(1991,200662080110598),(1992,21270183533374453766421786986810122272),(1993,38689094625413994817773590),(1994,6604510890821396422682),(1995,8043708243427744768027),(1996,15637815468),(1998,4612109406824099479583),(1999,2176950014818465832966),(2000,225330477396380492665574211590),(2001,12027736552154121953286),(2002,12765628834200420605963),(2003,38689205319406831163146266),(2004,4612122918723365871656),(2005,1135043456009175101),(2006,981886983952621703),(2007,102260688543771),(2008,6863008500583537827867),(2009,136905372631244),(2010,1085494517749383337),(2011,10552375329725635362847),(2012,2029376062228789387274),(2013,13208386729564038815799),(2016,38689869402176441069002778),(2017,15717659162145441464860687),(2018,8855491110951476633678),(2019,136353267761230),(2020,1139540462795194525),(2022,111829881506892948957519927),(2024,1824007880823758854),(2025,1040430481513177223),(2026,936862535504150543),(2031,14942254543110431457290),(2032,15704997931),(2033,86871888371745),(2034,74962256293718160368271494),(2035,777502516148493539412584661112),(2036,91282533384974781815062542),(2037,1080992565912535083),(2038,708177872841491411418101317646),(2039,927843788423381007),(2040,10551974491763392094230),(2041,85765866643483),(2042,86871619936289),(2044,8855473044873370263623),(2045,9150512885652569923662),(2047,9298275989428407902297),(2048,9298275991627162722397),(2049,9298086840441269624910),(2050,9298122867041077305433),(2051,708177872398634426966338699295),(2052,9298240005716868702286),(2053,7707939643711617773674649356976188),(2054,4178636939805184104236677517795350),(2055,9335137998015013798060),(2056,623995230898868868974619549850),(2057,38689795628729638756933664),(2058,9298140900131283918875),(2060,9298167940976811344081),(2061,119850727104539),(2062,119859249930267),(2063,86446239720583333241151510),(2064,8117553796212875042955),(2065,1135035761441079339),(2067,1058470170803527819),(2069,5801308950768048777618012655312918),(2070,1103514962096447634),(2071,8043618117555973234715),(2072,8043618171433854951451),(2074,126457193234599),(2076,34456378341592112360996879),(2077,708167594684214036332414230550),(2078,38690238436166247341867100),(2079,1085484072322023566),(2080,8855401009271242760281),(2081,940906973449409311594649436220),(2082,7896044216647773003834),(2083,117657945514073),(2085,9297861642867312123931),(2086,76171182140359338062487722),(2087,8486484144393913065499),(2088,138546049294443),(2090,123153423212631),(2091,279806186981668449480836743208),(2092,11584825526706189361181),(2093,1950117466483326990),(2094,1035946125621264467),(2095,128650578813027),(2096,76171219020334487509303500),(2098,9150566911255912357917),(2099,981871590654828571),(2100,104576031414278396255363101),(2101,986399382491603083),(2102,120410953146515),(2105,131951596871792),(2107,927828391167115297),(2108,1139531116342124698),(2110,1035914782559707169),(2111,21270102344309475373566860628106362898),(2112,9335169515515353694236),(2113,1094498968963309715),(2115,64984485594158136400494615),(2116,532352905987343453393254604826),(2117,92487031332919954129707026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c099840d166d 0xa2c06884fb1192 0x2a52045c2ef09f2 0x74c2c7428b96ca) (w 0x16f66a8849a89f7 0x18a44648a5f0b75 0x16ee46480d10b76 0x13e2118c3770461)) (q (w 0x20722ddc94d0b76 0x297c14545c99ee2 0x18a606884170a2e 0xd444df801b0365) (w 0x39da1a8c5630a96 0x130c4648307063a 0x18b606885bb098a 0x2324318c94101a1))) (q (q (w 0x13e627c862d0b76 0x25322ddc5670c85 0x339c5bd44f989f2 0x13e2316ca79163a) (w 0x57c24d466382c2 0x2a523b2c4f908b6 0x11823d6c3050822 0x22c06884f9030e)) (q (w 0x5f60be87c68f67 0x20f240ec06d02d9 0x33466d4863852a 0x227e00484f91103) (w 0x3062462c08b08c1 0x117a464c4f9019a 0x243627c832302ca 0x2ffa497c1650d29)))) (q (q (q (w 0xb5c51f494d824e 0x59e0b38e1292b3 0x253a4adc1a713d1 0x13f4418495d92ae) (w 0x1fb2419c08b1066 0x30e227ec7eb09fa 0x1f2a3f6c4f90656 0xa4c41949a98526)) (q (w 0x26a64d487c49357 0x34404584f9030e 0x213c4ac8854935f 0x1ee24d8c803109a) (w 0x3a0c2b08549038e 0x3444d7851e8f73 0x26ce61b84f8935f 0x3444dfc1870a35))) (q (q (w 0x103457449ff89f2 0x32645384a0f969e 0x231250dc0d1135e 0x25945d94a2d81ca) (w 0x34427c8a2d0f8a 0x11824b2ca6b135e 0x1f44045896513fe 0x34b428d49659476)) (q (w 0x18cc531845a945b 0x4cc31f843d09f2 0x26bc535896501a2 0x297e1c183ca92cb) (w 0xa2a39ec9650e79 0x146a4b2ca710816 0xd1422c4a69949a 0xd145e98460952f))))) (q (q (q (q (w 0x13e404580d1149a 0x1ecc6bd873d135e 0x18c631889ae8f67 0xf941f08bbf060d) (w 0x18c631889af01a2 0x3444d78c651499 0x31ec62983f0958f 0x2ba422d815f0932)) (q (w 0x2b1c28d8631135e 0x220afc0d109f2 0xc1c20c84f909fe 0x102c538862b1366) (w 0x18a44d78c6502be 0x3443d9873d158e 0x34453184f882bf 0x126639e87b3158e))) (q (q (w 0x244d985710c85 0x195c13a82e30326 0xe7c27f81291bba 0x244452b8b9b093a) (w 0xa2c59484190932 0x146c0c2815f1436 0x3443d98631158e 0x254439e89af09f2)) (q (w 0x57e04589a88253 0x210413ac2930ff9 0x126652687ac8517 0x34439e89411af5) (w 0x57c0c38129135e 0x29aa094c4f901a2 0x355a0afc8c5158e 0x227a27fcae90a56)))) (q (q (q (w 0x4a4649837b1cba 0x18a60af8a6b12a2 0x24343318d93060d 0x18ae205812901a2) (w 0x18ac173840b0e3d 0x146c63281850eca 0xb9e06889af09f2 0x18a417384fd1356)) (q (w 0xbb40af8a6b118a 0x290c099415f89f2 0x3440af88c505cf 0x7a44e64629935e) (w 0x14bc56285930b16 0x59422f8329077a 0x26bc1f4812909f2 0x1f44314815f01a2))) (q (q (w 0x14bc5bd462b9476 0x10ec0048b3706f2 0x4cc464851b0fda 0x3441f483e10252) (w 0x57c3158631935e 0x18ae51d87d10c52 0x24037832d140d 0x14bc52684351a6a)) (q (w 0x18a4315837516fa 0xfa41f0812909f2 0x26bc068815f07ca 0x2eca094c4f905da) (w 0x26bc538851b0876 0x57e06884f9030e 0x24442068a73060d 0x3440c389af1766)))))) (q (q (q (q (q (w 0xf8627c8857018a 0x308421aca7307e1 0x26bc42b815f07c2 0x34427c8129030e) (w 0xf864ff812882bf 0x3141f089111499 0x4a44d784f901a2 0x18c20afc15f12a2)) (q (w 0x61c3e880c516ee 0x3440af84f90252 0x250428d43e1935e 0x61c0af83e11476) (w 0x26bc27c80d10252 0x57e1cf858a8253 0xf86419829309f9 0x1d9424e840b14ad))) (q (q (w 0x13e46bd816102ca 0xf840688129098e 0x61c78d416194d6 0x34427c8a6b02c2) (w 0x250c06841618252 0xf860b08129135e 0x27fc0998c9908c1 0x584094808b07c2)) (q (w 0x1f12045c9af01a2 0x1eac6fd40d182fa 0x4a64238843109a 0x58633786671151) (w 0x228c4338dfb1109 0xf86825888482fb 0x21f21bec39706f9 0x5f424584f9a086)))) (q (q (q (w 0x13f60458973131a 0x8e011801f08bd 0x18a63338669114d 0x4a2315c1730f8d) (w 0x2064423880301fa 0x22c7c987d28253 0x206c54688248c63 0x4242454663903e)) (q (w 0x230439f866f8116 0xcca38fc0a107ea 0x2a343ec473d8046 0x1eae6f290188ecb) (w 0x20823d9c1092111 0x1fb67fa87f11d36 0x20ec449806912cd 0x216a419c08b104a))) (q (q (w 0x5ec4444857a0ee 0x231604086d2913f 0x13f60508ba109f9 0x24da464c17b103d) (w 0x243604580ff05a2 0x160c6fd82a9147d 0x236c3bc87430f5e 0x165c3348ea711fa)) (q (w 0x6043fa49438116 0x13e616584f892a3 0x24aa4d4c08b11c1 0x39ba4d5cd2d030a) (w 0x13aa4d7c08b1f2a 0x301429583a314f2 0x77448687c69367 0x128c3e987d906b6))))) (q (q (q (q (w 0x268c49b49ff8f9e 0x22141f0902306b6 0x1f3c25189ff1146 0xf864d5808b0546) (w 0x163c2ed856d18f1 0x2bc41cb8c170ae6 0x10ec6e784eb0a2a 0x375c28ac9b315d2)) (q (w 0x3bd21f0c3e11356 0x116c57480a11326 0x1ba43a18d1307ea 0x217c16889d303ba) (w 0x216440d88051f2e 0x2b0a4c9c08b10ce 0x263448688130cce 0x3a441ad8dfb03ba))) (q (q (w 0x199c4d7490d8116 0x243440688a105a2 0x274c3ff490d9d22 0x23cc34887d91e82) (w 0x2ba41fa848b0e8a 0x29c46e78a9b02de 0x264c748890d141e 0x22c1f084a31bae)) (q (w 0x18fa486c7e10fa6 0x268e2c589938bde 0x14566eb85151219 0x2d72486c1090f91) (w 0x1a9c37389d392c2 0x19b43e481091e82 0x128c3e9808b0596 0x1f84696892b02de)))) (q (q (q (w 0xf8628a83e10f9e 0x1456180830309c5 0x3c942c28b570911 0x24cc372835b03ba) (w 0x3e224ffc08b0eea 0x193c2ff8a1b8c7e 0x128c3ec89ff0f5e 0xf8417782cb127a)) (q (w 0x2c124ffc7d30f9e 0xfd454646198c32 0x25604a87d49477 0x3e6249bc35b126d) (w 0x163c2ed85d703fe 0x10ec67384e30746 0x220427f4a578a2a 0x138c1ce8a5689ff))) (q (q (w 0xa8c17784ff0876 0x13fe4ff83e10a2a 0x219c4ffca3b15d1 0x13fe27f87e094af) (w 0x37ea535c72b0bb5 0x25cc60d4ac78e7e 0x2b860458ac311c2 0x22c0d186cd0439)) (q (w 0x2bae46488788d9b 0x301429583a30131 0x1a444b085fa8133 0x138c3da843b0882) (w 0x128c2ca83a30ca2 0x1bc437289d28f6b 0x176c10f8c5f0dde 0x1eac3e481090f6a))))))) (q (q (q (q (q (q (w 0x13fc04582cb0946 0x13fc71083e1127a 0x23721f0c7d307c2 0x14845fc44ff873a) (w 0x2a6c5a790188f6b 0xe741d1857291bb 0x13fa4e9c4e312c3 0x1f82588c39719ba)) (q (w 0xb2c80543e187c2 0x1f641ad8942969f 0x2b0c4b98b4f0fb6 0x22c25183e10c52) (w 0x1a4e04586929287 0x2d3e69683371839 0x128c4a187bb09f1 0x13e604583e10c52))) (q (q (w 0x250e16880ff135d 0x20125a9c66f0cc5 0x2b0c4a18973169e 0x219404582cb0946) (w 0x218a5a7c62910c2 0x26bc084882705de 0xf8431484a30596 0x14f44ad880096af)) (q (w 0x168c306830d05de 0x1544086810b1d22 0x26bc328864f183a 0x26cc165829d1016) (w 0x128c4a184f9169e 0x1ef43b38ac312e6 0x22c5ab83e10c52 0x34b419b8b928217)))) (q (q (q (w 0x193c306860b053a 0x2b0c4b984a30ca2 0xf8431482cb0116 0x42e3ef810b16ae) (w 0x182e22f873d02d9 0x209c83980c50306 0x250e2798d108e7b 0x69c4d6495b910e)) (q (w 0x13cc1868fd1106e 0xd944ad8d110322 0xbbc57483f50912 0x16842d1860d021a) (w 0x250c410430d8116 0xa74084830d1036 0x193c07a81090e7a 0x25cc4c689af0ca2))) (q (q (w 0x1d9c47e89251586 0x18a4165808b0f7a 0x1fec062860a861b 0x5bc0c080f51056) (w 0x2b0c63389af02a2 0x223c453808b0596 0x139c28a8099061a 0xf8431484a30216)) (q (w 0x42e3e984f90aee 0x135c26d8e0d0c75 0x18fc1658b1482a3 0x2b0c4b984a30303) (w 0x151a085c10b0116 0x2fd42b383230bde 0x2c7a0a8c1511a5a 0x42a186c43307a6))))) (q (q (q (q (w 0x1b9c277410b8cda 0x17da1f0c6a706cb 0x209a277c63b0a82 0x13bc22c44f99bb2) (w 0x1c5604587148c17 0x22ba085c10b0fc1 0x3d34445416182c2 0x250e0f6858e8e7b)) (q (w 0x21fa4adcbaf1049 0x2a7a4d7c85907ae 0x3d044104b1586b6 0x28ec58e4b4f90f2) (w 0x1faa51dc8a30a5a 0x20325abc865053e 0x2d760458a8d1a26 0x220422d80d51aad))) (q (q (w 0x2b0c4c68b5c9103 0x2d963e98b5d8116 0x14b44408ba787ea 0x2ebc5d38bf4975f) (w 0x1f3a5d3c2a30f9e 0x2f4a5b2c3f516ca 0x2e9a5d7cec3068a 0x137426a84d90946)) (q (w 0x38441a84ba78216 0xd462b183230a96 0x3e5c40d90870c61 0x40ea318c08b10b2) (w 0xfd4412845b0142 0x26347488b5d1bf6 0x22c47e89751586 0x18c631887d3177f)))) (q (q (q (w 0x147c1a28b6508b1 0x128c5d3863102de 0x18c608584dd1296 0x24da5b2c67310c9) (w 0x22844fc80ff0592 0x22c15186731026 0x2e9e3398882926f 0x24de26e84a3126d)) (q (w 0x1c7e34a871f1c2d 0x18c45b28937174d 0x1d0c77f46318216 0x2ecc15983f50dd2) (w 0x217c5ab82c903ba 0x216c42c8f97100a 0x24de04588da8dd3 0x2d744038d2910f1))) (q (q (w 0x87c2308bb307ea 0x22c251899d09fe 0x10ec5d9846096cb 0x1ba41778b6509ca) (w 0x228455f87f48dd3 0x23f454689251112 0x36fc4704abf8116 0x2afc5b2c08b10f2)) (q (w 0xc8c5e98095133a 0x2fd41fa87cf176a 0x1ba426f84e10946 0x3fa255fc10b0c62) (w 0xc944dd805b043e 0x3145e9869502da 0x1faa4ddc2a30306 0x26ec56dcffb15b6)))))) (q (q (q (q (q (w 0x26344b4848b01ea 0x21645da8ac30d6e 0x137c4ce84a310b6 0x254444449bb8116) (w 0x1d96251876492a3 0x220c5fcc2951069 0x26ec177876517ff 0x2afc296888107ea)) (q (w 0x2674151810b0dd2 0x5fc73246e98c62 0x216c42c880510c2 0x20224ddc08b133a) (w 0x249445f888920d2 0x22c56188fd131a 0xfd45ae4abf933a 0x26ec4ce8abf1766))) (q (q (w 0xf5c1138928957f 0x2afc403887910fe 0x2022494c08b1376 0x3fc184880f1162) (w 0x1c6c1fa8dfb08b2 0x2b0c47e8b5d131a 0x2542458c08b06b6 0x2d7445883f51766)) (q (w 0x201c0bf88789163 0x26744dd89291162 0x216477f88049163 0x128c458492990b6) (w 0x2b6a458c6e90c62 0x216c5da832317a6 0x25424ddc08b0946 0x2ed460f832317a6)))) (q (q (q (w 0x2a344928889113a 0x267404584a311fa 0x138426f8bf507ea 0x35945b249519376) (w 0x21e45da832317a6 0x18c44ce84a312a2 0x1ba608588b10dd2 0x18c44ce87650f9d)) (q (w 0x1ba4296888107ea 0x4222374c7d30546 0x3a444ce881b10ae 0x2a2441047658116) (w 0x3f8c4c688891012 0x26740458bbf1586 0x18c43e984a30eca 0x2c5c41047658dd2))) (q (q (w 0x2ed2440c8891d0e 0x2442fe435186a2 0x230a458c45b1aae 0x116c45880a10e1a) (w 0xd442968b5307ea 0x220437188e1079a 0x2b0c47e898d12ea 0x18c44ce82a30946)) (q (w 0x22c08587650dd2 0x116c06588b086a3 0x38841a8470d87ea 0xd463e986e90c62) (w 0x2fd4065852d1161 0x22fc5a983f508b6 0x23f44c689251102 0x254604582a31586))))) (q (q (q (q (w 0x256e045866f12b5 0x137c27084a312a1 0x2a8c4ad49518216 0x26742518bf507ea) (w 0x256e04584df09c2 0x22045a9870d1fe9 0x22c1518ac3131a 0x254442b895b0a5a)) (q (w 0x18c44ce810b0946 0x1c361a887650dd2 0x21fc46483d71d19 0x1c3442c888310f2) (w 0x128c31886e906a2 0x3e4c3e443518116 0x20456a46318142 0x22c164907f16d6))) (q (q (w 0x3e5c6368b568dd3 0x24bc63e470d8116 0xbbc23047659256 0x136426a8307175e) (w 0xa545af48818216 0x344c133807d1193 0x1a844c681f10272 0x2b0c56a8d0d117a)) (q (w 0x223c40480ff0592 0x22c2f084a31102 0x13543b2894a80fb 0x42c03e899d1d7a) (w 0x18c422d407d86a2 0x2b0c4c6848b07ea 0x128c318c08b1d22 0x158c38f488180fa)))) (q (q (q (w 0x263c26a8c7d1296 0x1f4440899d1d7a 0x1f61a8810b0946 0x25ea38fc5ab17a1) (w 0x220608584dd05de 0x24be0508ba10cdd 0x267444087b31041 0x42c251807d09ba)) (q (w 0x2f6c272407d8116 0x1ece602852b0746 0x7c409c82671191 0x343445e86a10102) (w 0xb245618b6b15aa 0x3ddc43f41398116 0xb2426a894b0eca 0x22c08584dd100e))) (q (q (w 0x207c73f813884cf 0x2e9c26e880704ce 0x128c03e888310f2 0x1f61a8810b0bc2) (w 0x344c60f8b3d101d 0x23f44c689250e1a 0x10ec272839d1586 0x26742518ae907ea)) (q (w 0x32da09cc08b0a06 0x4e45ff42678602 0xd443d9826705de 0x4e603e85030216) (w 0x201c40f8e7f0dd1 0x128c09c86311106 0x4e603e8503133a 0x302438f8f6f1815)))))))) (q (q (q (q (q (q (q (w 0x1b8c7b5808b0b56 0x1384281899d0946 0x1f41a88bb50116 0x209a03ec10b0272) (w 0x1a0a09cc81b07ae 0x35c61e46318532 0x258421d84e48dd3 0x99a386c94b15d2)) (q (w 0x16ac602870d1256 0xd2c1a288cc8e1b 0x1d963d9851f1296 0x22c4048aa31a25) (w 0x128c57483f51296 0x1d0c68987c69103 0xd1422c83f511fa 0x99c045816f0a3e))) (q (q (w 0x42c25187651102 0x220603e816f06a2 0x42c44084dd0fa9 0x3af426e870c9103) (w 0x22043e948c9933a 0xd4403e816f1192 0x23d42e848818216 0x1edc2a88471156e)) (q (w 0x203c40584f307ae 0x1d0c68989291026 0x236c47e87510f0e 0x201a279c08b0a06) (w 0xe1427987b782fe 0x2ba41fa843b09ca 0x128c386876504ce 0x5bc46485770c8a)))) (q (q (q (w 0x140c085835100fa 0x3cc04a44f39102 0x51c17081990396 0x302438f8c0b05be) (w 0x140c0b785ab060e 0x2520a3c4df09c2 0x31423041cb9766 0x163c0f6804702da)) (q (w 0x12240a082e106a6 0x128c0e583f51816 0xa8c270850302de 0x218c45341418116) (w 0x16543e78aed0397 0x1d0c46d87870282 0x5bc46482ef11fa 0x1f444084f3028e))) (q (q (w 0x388404583510216 0x1f4c03e88810a06 0x358a03ec10b12fa 0xc8c601845f004a) (w 0x3024183410b8a56 0x25820a0c5ab1816 0x22f20a3c2670f66 0x19cc45743518116)) (q (w 0x3a6456144f38cda 0x347c14a8faa8e1b 0x13fc10f876586a2 0x5bc3e684f305d6) (w 0x139c03e84eb1b9e 0x220617687cc90c7 0x81c2ec48bd81b2 0x1d40288059041a))))) (q (q (q (q (w 0x2ecc09482bd0576 0x2d1414383cd117a 0x2cd404883090a82 0x17ec22d845915d2) (w 0x10ec2208a7914b2 0x1f42518863060a 0x2c5202cc37d1bae 0xfd43ba8b1d0a42)) (q (w 0xb5c4d886930f5e 0x213442a8803109e 0x401a03ac4f31086 0x2054451882d1b86) (w 0x2a34406412990ce 0x3d5c433420d900a 0x228c386882c90c7 0x1d9245ec08b05ae))) (q (q (w 0x13ac51e82eb09e6 0x139c02c807d00ea 0x13f45b540758946 0x203227ec08b1586) (w 0x3e3407e88150f62 0x13f604587c909fa 0x209441387bb12b1 0x1d960458173105a)) (q (w 0x2a343bb85ff1635 0x1ec61ad8ac3207a 0x2054402880d101e 0x1d9604584f30eca) (w 0x139c03a816f1b9d 0x2c544ef895880eb 0x213442a8803109e 0x22f47a347bb9086)))) (q (q (q (w 0x13cc17684fd10c6 0x1d945d980d089fb 0x14843dd825109fa 0x1d421d844114f2) (w 0x16603e84a300b2 0x1f3203ac96118ad 0x10ec574425180fa 0x61c175846089fb)) (q (w 0x28f427d82188ecb 0x13cc35b89691b16 0x1d9404583a3072e 0x94403a84e709d6) (w 0x375c02c89b309fa 0x139c4d984fd1b9e 0x1663e980591bae 0x8323b2c08b0f61))) (q (q (w 0x198c561898d1746 0x18a40b0420d8116 0x228c544882c82c3 0x398a314c867102a) (w 0xb5c24489330f5e 0x2154401835b0cda 0x22c4238843109a 0x1eee52b88a28f63)) (q (w 0x2ba41fa82ed041a 0x2ba41fa87b10fa6 0x1f45078a711536 0x375c27380590946) (w 0x1ec633687e0841b 0x83245ec66d1109 0x2e8c40d420d8f62 0x2e8c41248c9900a)))))) (q (q (q (q (q (w 0x1224464835b101a 0x34fc40d48c98116 0x373424448f5900a 0xb5c17c86ef1266) (w 0x1a9447a49298116 0x1a963368fc510c6 0xbe43058b6d0de1 0x1f1c49482d707ea)) (q (w 0x19b451e8d8b0d4a 0x1f425188810252 0x182e02c816f041a 0x2564352c9231d59) (w 0x21f443f88bd05ae 0x128c3058885100e 0x2b0a305c16f041a 0x1eea45ec08b0cda))) (q (q (w 0x263445e88a90cee 0x5bc44081291192 0x182c3e98ae907ea 0x8346eb807d0946) (w 0x2184334864a8253 0x4a46e7420d9f8a 0x4a627380591486 0x339c27583a31345)) (q (w 0x4a44d98ae909fa 0x418202ccdd700b2 0x2202094c4d709b6 0x3afc6ed44e780fa) (w 0x22c37188208c17 0x2eb40818dfa9103 0x11c423a8743079e 0x1d7c69b86e3151a)))) (q (q (q (w 0x1f243ec87df0116 0x22f622287d50f9e 0x198c04b84711d9d 0x22f43f040979056) (w 0x2a6c2f082ed127a 0x128c3e681290f56 0x5623d5c05900fa 0x116a45ec08b158e)) (q (w 0xa5441b48f58876 0x25e4c680969253 0xf3c1e988e11586 0x1172440c08b1102) (w 0xd6c54683bb07ea 0x3e44450445d8116 0x1b7438c80a108ba 0x22c03488e10cca))) (q (q (w 0x117c1fa8b7492a3 0x25a4acc08b08b6 0x1b8c5618475079e 0x25e045882b11c2) (w 0x237442382eb17fd 0x16403e87ab0252 0x20ac14a88168f57 0x38824adc17b11bb)) (q (w 0x4a43e6896185da 0x4a602c87ab00fa 0x1eae4218a8d1099 0x227a4c7ca8d1111) (w 0x1a545a2489f951a 0x22c27986af0142 0x24ac3318d8b02de 0x136c6968a711356))))) (q (q (q (q (w 0x29e458e83f500b2 0x128c09484f30a5a 0x263c4a88a3a9347 0xfd427986631f8e) (w 0xbac176852d163a 0x215c44f866292a3 0x1eac4d1895105da 0x128c2798b1d07ea)) (q (w 0x14b453c85c300fa 0x29c466a489f8252 0x9224a8c4db1a5a 0x14fc3668f070022) (w 0xfd454785790af6 0xcfc6648d2515d2 0x25cc345876712a6 0x199484488e10dc6))) (q (q (w 0x39e476c8ac30f7a 0x217c42e881b1062 0x22c49e885b10ce 0x15ee82e898e8af3) (w 0x20cc4c7c03b1f71 0x2a3c24586dd1076 0x34941fa8663151a 0x26344b987bb15d2)) (q (w 0x15e42bd808b1586 0x128c49e862f0bc2 0x138c1c2851500fa 0x29e402c889f12a2) (w 0x388427381290a5a 0x29e402c889f12a2 0xbac27381290a5a 0x1faa094c7d304a2)))) (q (q (q (w 0x22c40d88311b1a 0x192c53a8dc489cf 0x27143bc87af162a 0x122416a87411266) (w 0x22c2cb835b0d26 0x135c26d8bf48af3 0x1ebc69d8b968af7 0x1dec3ba89250f0e)) (q (w 0x1a4e04583d70b2e 0x212434987b51629 0x214c2bc83f50af6 0x210c4268855109e) (w 0x15e627985330946 0x1a4e45082951075 0x13cc2518fc7151a 0x15ee2bd82eb07ea))) (q (q (w 0x111436e88811041 0x1d94445477b8bc2 0x22723dac8911112 0x1a438c83d708ba) (w 0x25c33286e30142 0x3f1c3da895b0ef6 0x1784251844505da 0x4a42bc857b09e6)) (q (w 0xbac045807d00b2 0x1f402c81290af2 0x11761eb889c812f 0x54626b84db02a1) (w 0x15e62fe86f9121d 0x25c22c85410c85 0xee41ad845c8af7 0x224222ec08b0776))))))) (q (q (q (q (q (q (w 0x264c2bd473d8e7a 0x1c543c3457b812e 0xd6c11383d71492 0x213442a884f1092) (w 0x17fc10647159086 0x38b43c4863f12e6 0x21847e286430a9e 0x1a963528a3e841b)) (q (w 0x128c433820d10b5 0x89c3ab420d82a2 0x15e646785788eaf 0x16c22e87190cc9) (w 0x15e40cc81e500a2 0x358c57b83090236 0x34e41d2893d0faa 0x128c0a88715041a))) (q (q (w 0x354c2a6411b8116 0xbac08d8003065e 0x46e25181510e2a 0x138a0f2caf90331) (w 0x5442bd8a790236 0xdf402c807d012e 0x1f1204bc7d30252 0x128c3d5411b814e)) (q (w 0x37b442e420d82c2 0x219c4328fc510c2 0x20cc113889c86fb 0x1e1c1be8a8d074b) (w 0x58425182eb11b6 0x2c741fa820d05da 0x4a404b852d14f2 0x20d2106c08b00fa)))) (q (q (q (w 0xbac034822712ce 0x21fc0b082ed103e 0x2164423808b10f6 0x25c094807d041a) (w 0x128c3348764841b 0x21544278843109a 0x22c75c8aca86fb 0x15e64338fc50cda)) (q (w 0x2841db8de11ee5 0x1d044ac88f30e32 0x198c24480690e8a 0xd1428f457b8116) (w 0x17f430584590312 0xe941ad857b07ea 0x34b42bc852d05da 0x25c106807d06fa))) (q (q (w 0x367c25180590252 0x4a403e837d05d6 0x238417688568af3 0x25cc3c380dd1992) (w 0x218442e8ac311b6 0x367c42d88671f8a 0x27fc1d2457b8116 0x128c2bd8d9f05da)) (q (w 0x8341be862f0bc2 0x138c1c2851500fa 0x25c2968a790af2 0x4a41be82eb0252) (w 0x1a440f420d80fa 0xbac41a82ed12ce 0x211c42c82270116 0x2214334887b00fa))))) (q (q (q (q (w 0x4a404b820d10fe 0x25e0bd8c1e80fb 0xfd42fa8af50911 0x4a604582c10c16) (w 0x1f243e58e970db9 0x254c09481d3043a 0x2b0c33284e7131a 0x5140c4808b1b16)) (q (w 0x24ac09f84f302de 0x34b453882ed0216 0x94403e84a305d6 0x4a602c84db09ae) (w 0x4fe295810b0c59 0x3a740a2c0690315 0x3e1c432882b114e 0x22c0b0866512a6))) (q (q (w 0x4a409f825105da 0x4a612882eb00fa 0x26428a84fd13a5 0x205a09fc07d0252) (w 0x20c441e8837012e 0xc2414a86ca812f 0x25c2308c0d08be 0x74c17488fd124a)) (q (w 0x163c29081eb0116 0xe5c17684a30c5a 0x94427e84e30746 0x4fc03e80990a2a) (w 0x25e12882eb0252 0x362c3eb89670f95 0x367c0458151147a 0x9446968c5505da)))) (q (q (q (w 0x94202cc059012e 0x20f202cc05905d6 0x2ba2094c8950346 0xe8c04b858b1326) (w 0x26427e84e3072e 0x1f4c03e80590a2a 0x1f604587bc80b3 0x20ac07e80691179)) (q (w 0xa5444188131142 0x24ac0b787cf05da 0x16425182511296 0x26633987de812f) (w 0x20aa04bc0970f95 0x22c40988a10e1a 0x128c75e813f852a 0x25c12882ed0fa6))) (q (q (w 0x1ea04bc7cb0f9e 0xcfc238898d015a 0x23845618b6b1f4e 0x206c07e808b1d1a) (w 0x216c42c8865100a 0x128c4ce85e1088a 0x25c12882ed0722 0x546056868680f7)) (q (w 0x267417684a3027d 0x1f4c03d809704a2 0x42c183407b8f96 0x14ac3d98bdb09b2) (w 0x338c63e409780b2 0x1d40a082d905b6 0x1d602c84d509b2 0x1a3a09fcbaf13ed)))))) (q (q (q (q (q (w 0x204c4158e9d00d2 0x4fc3ed8227052a 0x58614a8882827f 0x1d47e3894b027e) (w 0x16403d809704a2 0x2ebc06840758f96 0x1644a5862b0f92 0xa54453407580ea)) (q (w 0x20f42a88756827f 0x20fc106c8371072 0x13940a38fc70d2e 0x25c02c84a309fa) (w 0x1ee03a826700f6 0x1ec04bc69b0fa9 0x40c40b407580ea 0x11c44938dfb175a))) (q (q (w 0x238422d898d079e 0x2a341fa8ac31d1a 0x20c441f88371076 0x128c2228697106a) (w 0xcdc26e899d0bc2 0x22c02c8075176a 0x307c034897e80f7 0x223c74e882b044e)) (q (w 0xa541064147914e 0x42c7e382ed028e 0x1384251807b0282 0xb745da84dd09be) (w 0x1ee02c807504a2 0x20aa085c4dd12c1 0x9420a0c88f02f6 0x16403a807b0216)))) (q (q (q (w 0x1ee0458a8a80eb 0xbac02c897d00e9 0x18ac3e4405984a2 0x2ba427e8dfc80eb) (w 0x28cc432410b80b2 0xc6018882a828f 0x56a0abc08b02ad 0x22c227415b8116)) (q (w 0x9460458512841b 0x562174c08b0a1d 0x22c0ae41598116 0xdf6045848c82bb) (w 0x12221d2c08b0915 0x22c288444f8116 0x122e045850c8913 0x1152229c08b08a5))) (q (q (w 0x22c22844558116 0x1236045848e88a3 0xee21dbc08b076d 0x22c1da43b98116) (w 0xeee04583ba876b 0x1aba247c08b1171 0x22c4dc44d78116 0x138604589a489b7)) (q (w 0x1f0a273c08b154d 0x22c35b44f38116 0x14360458ac289fb 0x1992287c08b11f9) (w 0x22c56b45118116 0x14560458be28a27 0x1efa2bcc08b16d5 0x22c5f0457b8116))))) (q (q (q (q (w 0x18b604587528c17 0x32a2331c08b1875 0x22c6d146658116 0x1a3e0458c128ce7) (w 0x340a34dc08b11c5 0x22c35d46af8116 0x1aee0458d128d6f 0x2392365c08b1729)) (q (w 0x22c635470d8116 0x1d0604587a68e2b 0x237a371c08b0dc5 0x22c56547458116) (w 0x1d5e0458e808ea7 0x2b523b2c08b1cd9 0x22c747477b8116 0x1e9e0458e8c8f13))) (q (q (w 0x3bc23d5c08b1d4d 0x22c51547b38116 0x1eee04589d68f6b 0x3cd23dec08b1e7d) (w 0x22c6b547bf8116 0x20ce0458f788f87 0x24b2440c08b12cd 0x22c7d3489f8116)) (q (w 0x22f60458d0c9173 0x34a245fc08b117d 0x22c7ce48cf8116 0x120e045848291b7) (w 0x3f0246fc08b1eed 0x22c67648e18116 0x2396045891491c7 0x3d3a47ec08b2079)))) (q (q (q (w 0x22c80f49158116 0x24b60458d9a924f 0x40aa499c08b2019 0x22c5b9493d8116) (w 0x256e0458cee92a3 0x23a4b0c08b159d 0x22c283408f8116 0x259e04590128a0f)) (q (w 0x3dca4bfc08b1f25 0x22c3aa49938116 0x22e04581308eab 0x114a098ca4d0215) (w 0x172440b499d8e66 0x18640cc45c99d16 0x16bc66e85da8c33 0x26964b184549347))) (q (q (w 0x212a4d5cc551295 0x21f24d8c80b05a2 0x293451b49b383ba 0xfac2e98b2a9373) (w 0x11cc23b87029377 0x11de18483b888e7 0x173a4dec0cf1379 0x1d443c384890726)) (q (w 0x15ac64e49d387b2 0xee24ebc6430c7e 0x16e402a49df80d2 0xa341758e1480ab) (w 0x129c24445b98c7e 0x3ec0ac49f7879e 0x283e051868693ff 0x28ae45b875104a1))))))))) (q (q (q (q (q (q (q (q (w 0x3582519c1bd042d 0x1fc01c8013037a 0x56c0ac821b0432 0x28ee13288f312d2) (w 0x34f252bc4191551 0x18845824a598b6e 0x2a264c5848894eb 0x82659d82091541)) (q (w 0x1ac2545ca331d91 0x28ec17c46b18536 0x2c4c2dc4a3b8dee 0x117c22d8643068e) (w 0x1a1414781909543 0x6840ea81db1547 0x25a410d8219033a 0x2ade47984fc954f))) (q (q (w 0x137428d4abf82ba 0x2b1e1cf858e9587 0xb2c49b87af1839 0x25cc2864acb8cda) (w 0x2b56479815a959f 0x144a56bc1950ae9 0x262c1dc4adb83ba 0x3ab24c5c3d704a2)) (q (w 0x19d42414af585ae 0x2c564c6848c9627 0x1ea4eac9d50795 0x1ccc27b4b1b87fe) (w 0x2d5e1e683b496a7 0x22825aec3ff0919 0x1cfc2464b658a46 0x2db67c785a896d7)))) (q (q (q (w 0x2dce38e88f302b1 0x2d0a5bac6210c75 0x16c7984b959af2 0x2e8611f884e972f) (w 0x1d3a5d1c6770fb5 0x258c2284ba79272 0x7840ec8b6c92c7 0x7f40fa82b296db)) (q (w 0x1ce039816c975b 0x2ebe5828e170c75 0x107a5dfc92b1d11 0x174c543441f9bfa) (w 0xcc33d4be18ad6 0x2f847808df697c7 0x2dd47c087b11746 0x1ec45d18f8117c2))) (q (q (w 0x2dd453885d697c3 0x1ec45d18f8117c2 0x26442b58b3096eb 0x2e8c7c08be116ea) (w 0x204a04cc0990f62 0x2dcc1db47b181fa 0x2cc62b585dc9323 0xeda5b9c5b718e5)) (q (w 0x6625bac517079a 0x188c3e789fd0412 0x29d65828a7515ee 0x2d06321856d1681) (w 0x1f62590cb210c85 0xb044a987cd120e 0xdb4028805b0a22 0x18841838aad00a3))))) (q (q (q (q (w 0x87c04c82590c7e 0x37442978a0d040e 0x2c8452c85db03fe 0x2e8e321856b1682) (w 0x2ab4175825b00a1 0x374404c8621060e 0x81c10f8ba30c7e 0x7fc6e8852f141a)) (q (w 0x2c8452c80090bb6 0x146321856b1682 0xbbc103c3971a89 0x196432e8621060e) (w 0x20ba5d1c0070ad6 0x2f8675d884b1102 0x19743108d77060d 0x254c5f0805b0cb2))) (q (q (w 0x87c2b580990a22 0x283432180511746 0x7fc52c8dd10a5e 0x2e8e5a085db1642) (w 0x18841768207060d 0x1c5d186590cba 0x2964321856b00a2 0x2b72028cb411642)) (q (w 0x18841838207872e 0x190c2b586590cba 0x2d045908a5900a2 0x39fc3e640519a16) (w 0x2d064b6865a9643 0x1425d1c3ff08a9 0x32644fe405194ea 0x16ac6ee405180a2)))) (q (q (q (w 0x297e0018a5e94eb 0x2fd62c583951655 0x283458882010cb9 0x1443e74b118b6e) (w 0x3026251848897ff 0x151e58083450a8d 0x1142605c9c50a21 0x242a237c46f0152)) (q (w 0x219a485c511138a 0x5dc5424c138cd2 0x30663998454982f 0x1c6c0ae844d0775) (w 0x27664ec850c9837 0x12b42468fa51f41 0xc4c185898d095e 0xd6c3d1850d151a))) (q (q (w 0x1a40ae430b87fe 0x5741d98454951b 0x24ac5164c1d891a 0x30ee25482e89873) (w 0x123a61ec09b0291 0x1de4288448f9eaa 0x19a449b8acc98af 0xf5c1284acd8b2e)) (q (w 0x65c3118dd498cf 0x31b62ca8f4498d7 0x252c26a85631b81 0x31ce0c48c3898e3) (w 0x143a63ec27b1e09 0x2bdc7334c9d8e36 0x14c429781950b56 0x32de1ad848c9953)))))) (q (q (q (q (q (w 0x20d4418883b07fe 0x2b3e5678650997f 0x29f2660c3970785 0x321c2508a93083a) (w 0xf0c1e5898914fb 0x110415e85fa9313 0x2a4c6198307025e 0x124c4c4806f0042)) (q (w 0xf0c1ce83cb14fa 0x388451e89548927 0x14424aac2c10586 0x3f8410e498992a6) (w 0x266c4aa898914fb 0xd2c549819b0c82 0x128472985ef07ce 0x358c4a08d1d190e))) (q (q (w 0xc023806d008a 0xf2c02d83c30926 0x10ac01b89e68927 0x22e435d8b170106) (w 0x25d40ac800d0e86 0xcfc07d85790a1e 0xd8a35dc6e31352 0x7644f44955870e)) (q (w 0x5641598035001a 0x1b9c28789750af2 0x119c38149898a1a 0xf44381499b88c6) (w 0x105c12c43d587aa 0x12ec37149e78832 0xd4c27d4cc78cd6 0xc444ce850e89f7)))) (q (q (q (w 0x2b3e1658ace99ab 0x126a66ec6010ea5 0x145a671c4971bea 0x26428641318262) (w 0x161662b858499cb 0x13dc2298869103d 0x33b614a885298af 0x1ffc4038b171005)) (q (w 0x21fc084884e900f 0x33de1c985a499df 0x2702681cae709f9 0x144a4e0c1930b6e) (w 0x89c10b4d09847e 0x23cc0ad87c89a1b 0x1974100858c9a23 0xb1c78481589a27))) (q (q (w 0x23cc059828f0522 0x26427e84d706a2 0xac416286829a3f 0x3d6a690c1551dee) (w 0x29b469085791dba 0x29b604c84fd0d22 0x29b2690c40b1889 0xa44694c05f00ca)) (q (w 0x1bbc17c8d1f058e 0x1e2a68fc099126e 0xf9c4fe896d1946 0x34c61ba8f209947) (w 0x3ba23bc47708bd 0xdd445a4d3b8056 0x4ee10f813a9a7b 0x32ea69fc0690775))))) (q (q (q (q (w 0x1f24d2c0b7134a 0x3dac3ea4d459a92 0x26d64da88869a93 0x248e17c89231e15) (w 0x1cc44d48da708a1 0x89c5244d5180fa 0x2e8e1888ba29493 0x2b1a6b0cc990265)) (q (w 0x360c43e4ac7872a 0x35ae6c1880c9acb 0x36926b9c0990a1d 0x141404c888b0e7a) (w 0x1e1c32286cb11fa 0x222a365c099126e 0x26746b948fda082 0x35de21e8424933b))) (q (q (w 0x22a26bccf8b05f1 0x89c4304d7b844e 0x36366bb863e9b07 0x34fa6c9ce031041) (w 0x248a4cbc993132e 0x219c42d8859044e 0x1a4411492390c2 0x367e2bc88209b37)) (q (w 0x215440a89ff1059 0x2ade55b89029b47 0x39226d2c4a91065 0x16c56a4da98682) (w 0x4cc67f8b0e95ab 0xbfe00182fe99ff 0x36e61e583950791 0x1f1a609cc1310c1)))) (q (q (q (w 0x40d45834dbd93fe 0x3d4c3e841b5836a 0x36fe3158826960f 0x27aa64ac4cf1929) (w 0x18845a04dc380c6 0x11a41744b418606 0x372623482509b8b 0x372e181840b1a8d)) (q (w 0x17ea6e6c4510fa1 0x3faa6eac61b0822 0x18542fb4dd7844e 0x376e0f38d9c9bb3) (w 0x33e2496c66b1259 0x19dc7564cf9899e 0x30ee3358c3a9bc3 0x23a633c67518cd))) (q (q (w 0xe8c280408f8ce2 0xdc64d083708a03 0x274a33bc67715e9 0x53c49e49a18cea) (w 0x256e33a895a927b 0x267a334c6690d49 0x5e424146a58006 0x258633389608907)) (q (w 0x35e24e9c44518ad 0x19e45704af58132 0x248e60989228cf3 0xbe2570c2f31b1d) (w 0x22dc3778c138132 0x23a6bcc15b18af 0x19d44c5408f8c5e 0x199e3338cdc9317))))))) (q (q (q (q (q (q (w 0x259a336c66d159d 0xfa44dd46758cea 0x5e60bc8b1292cf 0x2a824ddc0c71a75) (w 0xe5428b4aa18196 0x11447b387d4959f 0x2fee5fd86829627 0x2209ec13d013d)) (q (w 0xe6432e437186e2 0xca40018d5299bb 0xf1a69dc1251ad2 0x356a67dc8b519f6) (w 0xd4c5ab4d5b859e 0x363e73f902e96af 0x221c44689b51a89 0x1140248c86911b))) (q (q (w 0x35cc4ba89269a8b 0x379e6c986e29bcb 0x11ac80284a90fdd 0x37d622282510912) (w 0x3602277c61709dd 0x1cfc0ac4d818026 0xf8448243a5874a 0x170459543e18596)) (q (w 0x176c0e685d68e7f 0x7366c385ad17ea 0x22121f7c3ef1f69 0x40540be46298c52) (w 0xa7c429417d905a 0x42442149058fd2 0x32da6fec81b10b2 0x40c40ac4cb78212)))) (q (q (q (w 0x9542fe47578eae 0x21d444242558836 0x92612f824890eb 0x263465b4e078506) (w 0x5bc0a583909c1f 0x33b6676882e9c33 0x2e1a35dc4ab0d75 0x25d40ac4e2d839a)) (q (w 0x362c51e88e49c77 0x30a41058b0891cb 0x28ae51581589c9f 0x20826f3cde71041) (w 0x12a44334e539d6a 0x209c03488609cc7 0x398e73188589ccb 0x1282734c3110419))) (q (q (w 0x2326b6c49d1ada 0xdd41bc842115ca 0x162c6ac8592811b 0x39b61bb906a9ab3) (w 0x208a737cff910c1 0x11f2739c839016e 0xdec5fe4e758856 0x39de1eb884e97fb)) (q (w 0x3a062958af71ab1 0x105c37c837b0b79 0x4f407845bd9926 0xae4dd80c70056) (w 0x356209ec3890cc5 0x28f41a8466398b2 0x9441e98eca8df3 0x7ec3414e8985d2))))) (q (q (q (q (w 0xbe40e086511a4a 0x7e619f81f89d17 0xc744fe8a2919b1 0x11a472e87d09453) (w 0x12f61c984bc9d1b 0x117c22d85430b71 0x227c3e745438196 0x1f3a747c7cb0fae)) (q (w 0x13547064e938772 0x37443ee44d589b2 0x3f474888029ba3 0x2012748ce7f108e) (w 0x25d460d4e978592 0x3a6634f85789837 0x1fba74dc1dd1179 0x3ec441a4ea18526))) (q (q (w 0x3ab67b181569d4f 0x3aee441829f0fdd 0x33946b98c1b1629 0x173a58ac06906b6) (w 0x5ec46d4c1b844e 0x23b41ac89469d7b 0x3afe18e8c9686b3 0xba2764c1770f89)) (q (w 0x1d4417c848903f2 0x1a9c45b86a10dde 0x119c25a46a18592 0x16225ac48911a6) (w 0x3c4c3414ecf948e 0x3b6614782911a4e 0x3bc60ed80610d99 0x15fa757c0b11d5d)))) (q (q (q (w 0x14ea77ac387071e 0x1f320dec1c5037a 0x16cc6894efb85d6 0xc1c4fe8b309a27) (w 0x3c0652189fc9663 0x300a19ac52b0669 0x3c4e29583231aa6 0x2ce62068b39167d)) (q (w 0x73226fc4df1e2d 0x9ec3e141cd97d6 0x3c5e16581dd0f6a 0x212a335c66b0ea5) (w 0x20ea78ec84d0a46 0x11a434d4dd39ba6 0x3c8e0ee88f89e43 0xeea529cd2d14a5))) (q (q (w 0x1b140f14f2b8e36 0xec1c38c689e6b 0x16ac5d48b86870f 0x31a61f48a3c9753) (w 0x23ee2c588fb0b25 0x1f1277cc1cf1df1 0x5de0bb8f3f98e6 0x239a7a2ca751235)) (q (w 0x38c4208812f1866 0x153c662412f8606 0xffc084848c998b 0x302e60585d09e9b) (w 0xe2c0fe8d4f06c5 0x2d1e02e8b469a9f 0x20a44398c170ff1 0x226c16b880a8ff3)))))) (q (q (q (q (q (w 0x22646e488869053 0x25f412d486d90da 0x2242439c0051a16 0x144a6e4c8490d1e) (w 0x408c442882d0212 0x1d7c42a45138d1e 0x3d3e6e48513108e 0x3d3a7a9c36b1589)) (q (w 0x64c1728e19147a 0x3d5611980990ae2 0x176c10f8e211e9d 0x3d3e11980991eaa) (w 0x87c71085130f99 0x3d5611980990bb6 0x213c42a86cb1099 0xb9470c8a3d0a26))) (q (q (w 0x3d3c7aa85710326 0xe641ca839b1f5a 0xc04119809906d2 0x213a2b8c5ff0a9e) (w 0x388451e85131816 0x2b7424b83cd13fa 0x17c45818f530ae2 0x190c31f85b90a9e)) (q (w 0xc17780990496 0x31c14688730466 0x18fa289c30505d6 0x14289825b04e2) (w 0x144e17580c7051a 0x1f4c3e68ebd0f91 0x37246b989751fda 0x126c02d816f147a)))) (q (q (q (w 0x15ac01583c901e2 0xc1c190834b069e 0x16e4138825b0c2e 0x1428986430c7e) (w 0x31c146887305de 0xe74103402b85d6 0x26ec0a180f0840f 0x31c18384ed069e)) (q (w 0x81c321863f0882 0xbac14688730056 0x110c183402b818e 0x36e40778c650c7e) (w 0x8406380ef836a 0x6c01481ab0362 0x15e440c402b8056 0x1ef444841439d2a))) (q (q (w 0x387a221c8491116 0x144e18484530152 0x209c6778c170fed 0x16e676e8a848ae3) (w 0x1a0c2dc82ef1041 0xa5c14d88df058e 0x16e600587f11116 0x1c0c2bc8b471475)) (q (w 0x23f423589a10fca 0x24dc27e846308ce 0x21ce530828c8d97 0x128c1e48c290052) (w 0x26434d89a9079a 0x348c4cd49bb800a 0x11ac36589a10fca 0x26ea235c93711fa))))) (q (q (q (q (w 0x26434d83cd13e6 0x7c01088728d97 0x26a425186cb1852 0x26416182f308d6) (w 0xbac3e880050016 0x2a12235c2ef0056 0x89411082971e12 0x237c1a887f7104e)) (q (w 0x2a1476e8da08d97 0xb2c235882d0ffa 0xbbc36582c704ca 0x1f440058efb0b72) (w 0x2646b989750056 0x16e62b08cf488d7 0xf3439985130791 0x16c04c869b1a6e))) (q (q (w 0x411474a881902b6 0xbac3e887e91092 0x185c2fd45138056 0xa1c6dc83070822) (w 0x33d42b3832d003e 0x222c55287f6850f 0x290c1834873904e 0x1f343de87e09377)) (q (w 0x125c2fa828c94c3 0xa1c4dd820706d2 0x33d40d885671606 0x2a9660587da850f) (w 0x29fc1e6854f0132 0x33d419685b9147a 0xa1e58182870a62 0x144c62f8df51121)))) (q (q (q (w 0x1e3c37b88f3124a 0x26411385d10f22 0x1fb43e88cf50a9e 0x1e3e1438c4f0056) (w 0x209c47e8cef10e5 0x25f43f6878f0f23 0xbac3e8809905de 0x16e41438c4f0056)) (q (w 0x21ce17787ec8f1f 0x18fc00f85f10519 0xf3458181b113a2 0x81c5a145f18f1e) (w 0x36c42f882e70a2e 0x81e143832d0362 0x2642a78a3d1549 0xf342dc8cf505cf))) (q (q (w 0x1e3e3c887d08be3 0x1e3e3c782271815 0x55c21780a118c5 0x40523c8c62f0ff2) (w 0x1e463c88e7f176e 0x1d243c886b10fc9 0x16541c785a70efe 0x144c62f85cb058e)) (q (w 0x25d437b87870f2a 0x24dc28682c304ca 0x89c46f8d7309fa 0x14c42bb85210ace) (w 0xac3f6878f1606 0xbac0d8820705de 0x33d42a78287189e 0x258a358c0990b72)))))))) (q (q (q (q (q (q (q (w 0x1fdc2b883ff0152 0x23f4452887f104e 0x81c177802b0d62 0xa1c62782eb0fa2) (w 0x18cc28b42878b72 0x17c41438cd3060e 0x2c0c2b382070a62 0x3ba103c32d19ea)) (q (w 0x840d580290036 0x6e0638207051a 0x145c0c4839709d5 0x33340998add0a3e) (w 0x37c470a902d1bb2 0x81c002863f0036 0x20b480a8a848037 0x3bac33640218ffa))) (q (q (w 0x87c63485db0b2a 0x2c1658c5f0d96 0x13f437b8d7312ea 0xeac02840c78132) (w 0x128c26e880681df 0xb2456e83530a2e 0x8407786cb1ac2 0x35cc4ba8743018e)) (q (w 0x6c3e880990016 0x3a546f288188043 0x5c2010c01b0042 0x6c010816f1aea) (w 0xbe200dc86f05de 0x131c2648ce100ea 0x26427e85170dee 0xbac00d8a3d05de)))) (q (q (q (w 0x50c34787e08043 0x338c24d818901ea 0x146c31f843d02de 0x26452683071ac2) (w 0x81c7798a3d05de 0x1443782eb0036 0x3ba2010c02107ca 0x2b8c51b80511de6)) (q (w 0x21bc175801b0042 0x18f200dc2070756 0x2aac00f828d12fa 0xc1c190856b1446) (w 0x2bbc175800519ae 0x861038add06ea 0x22b481187bf1145 0x7c4f940c79136))) (q (q (w 0x16fc53585128287 0x13f40cb89750dee 0x264063825b0a1e 0xac43982eb000a) (w 0x2b741ba835315de 0x1ce4077801b040e 0x840a1852d051a 0x3bc668856d036a)) (q (w 0xbbc1038add06ea 0x1ff4054897e8043 0x21ea063c885105a 0x211a0b8c82311b6) (w 0x1fa442488190906 0x1dea0d5c01b0132 0x9a411986831dba 0x19b4326828d1b26))))) (q (q (q (q (w 0x176c2b68595036a 0x87c11282210bba 0xb2c49b83510f5e 0x50c07781ab018e) (w 0xac439802105de 0x26400582eb0fa2 0x86437801b040e 0x1f52063d0470fa9)) (q (w 0xac43980c70d36 0x26401083cd10de 0x21bc23540218036 0x21ca010c0210036) (w 0x6e00d80210056 0x256a010c9cb1285 0x35c528402b844e 0xde4656858e818f))) (q (q (w 0x10f41b6856e8357 0x19b20dac45913ae 0x81e34786e30b8e 0xa1e113890b0f11) (w 0x269217cc8ef1351 0x15d2235c30900b6 0x271a0e7c34f039e 0xd3e14c829d0c6e)) (q (w 0x1632241c3f513e9 0x115c6ab4513a09a 0x36e4183456d9ac6 0xdac4d181ec8b73) (w 0x2ba22dfc3e31dca 0x106c50f45f1952e 0x30a430a8dd90bf2 0x16e619485b88c7b)))) (q (q (q (w 0x16e2358c935089d 0x11622dccb37081a 0x22c2365c30709de 0x95239cc4590a82) (w 0x1ce622c87390a82 0x1d8430385250e29 0xd741ad86851522 0x1e3e3a1844e8e93)) (q (w 0x28405b83c10fa1 0x171c76b87408f23 0xa5c78445c78b8a 0x1fe61e68eda8fcb) (w 0x38fa439c92b14d1 0x1de466148a59a62 0x397a456c51109ae 0x16dc32e48b189a6))) (q (q (w 0x20c24648ef85b6 0x143c3a181030af2 0x128c54483b691fb 0x242e250849b06a6) (w 0xd4c3a88c09092d 0x3d40ac8991116e 0x1a8c0fc490b9216 0xd0c31b8b8483f3)) (q (w 0xe3c47b4637838a 0x24ae5f2865c8d47 0x29d249ac6550f15 0x2bc60e49438e3e) (w 0x112c1dc495b8802 0x11ca4c8c67507ae 0x9a456649a3941e 0x1572134ccb9169a)))))) (q (q (q (q (q (w 0xc7c6a649439286 0x19861618660938f 0x2a724e5c10902b9 0x134c1fa849d06a6) (w 0xff42f649f3a0f2 0x1dfc33d86ff0476 0x17142d48bb90efa 0xdc00881fb0386)) (q (w 0x38bc10e87c3067a 0x14443b484fd12d2 0x16141c5850d0f2a 0x1804566423b8a46) (w 0x37dc20685f087fb 0x28a2286ca370a2e 0x10ec2fd45c58606 0x32746e345f18882))) (q (q (w 0x283e7518a4c8eff 0x28a616182f31781 0x1742528c2430175 0x283c02c4a6985ee) (w 0x29ae6d887dc941f 0x129e25284a70d59 0x25724bec97d0fb9 0x1f72542c4d1099a)) (q (w 0xd943ee4a899aba 0x19c6338825086cb 0x86a54bc4c71729 0x1aac4a9819d0382) (w 0x90411b89ea953b 0x16c1e48d8a954b 0x2b8e1848f309557 0x146a578caf1060d)))) (q (q (q (w 0x131c24d4b4782de 0x2e561f483c6970b 0x1f722fec5fd0fb9 0x17942fe44998932) (w 0x3c322f2c3f50a42 0xd2c1f84bb78f2e 0x2f9660287dc9783 0x2c224e5c0691395)) (q (w 0x38ec2874c0580b2 0x302666d87dc8a1f 0xd4254bc4d9152d 0x26442789011b7e) (w 0x1ec3d785e2982f 0x178e04c89370ef6 0x3b42104c2090c31 0x26414c829d1726))) (q (q (w 0x143a30cc7031972 0x210a287c09900d2 0x143c433885911b6 0x302e04c8c0a983b) (w 0x2bfa614cec90f91 0x1c5264ec52b12ce 0x32e604c83ff0c02 0x330e08482cb0561)) (q (w 0x26425785a10ea5 0x41c1ae848c8ea7 0x256e081895a99a7 0x3e0a5c1cb83076d) (w 0x408230fcbd50c3e 0x340a66dc3771866 0x264684823f042a 0x261e4c387dc9a07))))) (q (q (q (q (w 0x1f726a6cc6f0c85 0x178412d4417882e 0x92e12587dc84b7 0x1f72127c24f0fb9) (w 0x17e43ee461d8c3a 0x17de2fb87dc8bf3 0x1f722fdc5fb0fb9 0x243c3ee452b8a56)) (q (w 0x14c62f08530921f 0x1f722fac5f50fb9 0x178412c45ef8bde 0x10962f0842484b3) (w 0xba2128c09904a1 0x18543ee42e98132 0x186e30d87dc8c2b 0x1f7231cc0990c71))) (q (q (w 0x10443ee440d881a 0x105620a87dc8823 0x109a211c5e10845 0x10743ee44278bc2) (w 0x106e20d87dc883b 0x192a2e7c0990b9d 0x264328464b8132 0x172e04c85ca8ca3)) (q (w 0x1222326c0990c99 0x26424544898132 0x193e04c864e8917 0x1f7230bc6170fb9) (w 0x2642e8425384a6 0x135e04c84d68ba3 0x1f723aec5e10eb9 0x17845104a47948e)))) (q (q (q (w 0x14be2f0852e9443 0x26a24b8c09912e1 0x29ec3ee49a98132 0x2c7658e87dc94f7) (w 0x1f72584cb090fb9 0x2643c24b2d965a 0x2d9e5b387dc8f0b 0x2f0a5eacbd50fb9)) (q (w 0x2f6c3ee4bc38bc2 0x2f365e687dc97b7 0x1e8a466c8cd0fb9 0x26449b47a38132) (w 0x13f604c84fc926f 0x144203ec09900f9 0x26430845118132 0x29e653c87dc8c23))) (q (q (w 0x1f7259fcb3f0fb9 0x2642bc44cb8996 0x15ee04c857a8af3 0x1f72667cccf0fb9) (w 0x2f643ee4c8f991e 0x308e2f08c2297b3 0x1f72664c0991991 0x1784616494f929e)) (q (w 0x303e2f08c0e985b 0x1f72610c5e11841 0x332c3ee4b5596aa 0x4ae09587dc9997) (w 0x1f02608c5e11821 0x34543ee47c18132 0x341e68387dc9a2b 0x1f72655c5e11955))))))) (q (q (q (q (q (q (w 0x2643644c5d98ba 0x35766af87dc8d93 0x1f7234dc0990d35 0x34e43ee4ad195a2) (w 0x357e6b887dc9a73 0x36aa313c5e10c4d 0x2643864d718bc2 0x1c5604c87148e1b)) (q (w 0x1f726d0cde90fb9 0x29043ee4985930a 0x2bfe57f87dc9483 0x1f726d5ce5d0fb9) (w 0x39043ee4db19cb6 0x1b8e04c86e29b93 0x322a27ac09909e9 0x35543ee4c8b8bc2))) (q (q (w 0x2f7e5ef87dc9aab 0x1f726f4c5e11ccd 0x355c3ee4995932a 0x320664087dc9aaf) (w 0x1f723bdc0990ef5 0x29dc3ee4df19d4a 0x385675587dc94ef 0x1ed23d9c0990f65)) (q (w 0x2641a847b58132 0x387e79687dc86a3 0x1f7257dcafb0fb9 0x2640c74e3b9dde) (w 0x347668e87dc831f 0x1f0a3dfc0990f7d 0x26441947c38132 0x1bd604c86f49067)))) (q (q (q (w 0x2e2a440c0991101 0x26436e4b8b8132 0x22e604c88b88dbb 0x3d7a45ec0991179) (w 0x2645b84e3f8132 0x22fe04c88be96e3 0x238a470c09911c1 0x178447548e38132)) (q (w 0x39067c187dc91d7 0x24ca72dd0110fb9 0x2644a849338132 0x141e04c850692a3) (w 0x1f725bccb790fb9 0x28643ee4e5da106 0x156e2f0855a9433 0x1d524bfc09912fd))) (q (q (w 0x178428047558132 0x33e62f08cf88a03 0x20425bbcb770fb9 0x178442848118bc2) (w 0x22e04c808a90a3 0x8c2207c40f0fb9 0x1643ee42318bc2 0x1b3604c86cc80b3)) (q (w 0x1f723d6c7ad0fb9 0x25743ee4c939926 0x1ee04c807a92bb 0x51a2f9c5f30fb9) (w 0x26436841478bc2 0x27de04c89f68da3 0x2c6a51dc0991475 0x2645f04b1b8132))))) (q (q (q (q (w 0x107e2f0841e97c3 0x1f726eccdd90fb9 0x2646844c8d991a 0x262604c89889a13) (w 0x123a6d9cdb30fb9 0x26466a448f8132 0xc2e04c830a99ab 0x1f722c2c0990b09)) (q (w 0x26435d44938926 0x32a62f08ca88d77 0x35426e2c0991b89 0x26455f4d518132) (w 0x367e04c8d9e957f 0x37d26d2c0991b49 0x17846c64df58132 0x32562f08c949b1b))) (q (q (w 0x223604c85e11119 0x1f724ecc09913b1 0x17846bb4dd59baa 0x356e04c8d5a9aef) (w 0x1f72277c4ef0fb9 0x17846b64ccd999a 0x28ae04c8a2a8bc3 0x3a626b6ce4f0fb9)) (q (w 0x16f43ee4e4f8132 0x399e76787dc8b7b 0x1f7273fce810fb9 0x26437c4c5998b2) (w 0x2b6e04c8ada8df3 0x3a2255bc099156d 0x3a343ee4e818132 0x12d604c84b49d13)))) (q (q (q (w 0x1f726f3c0991bcd 0x3c043ee4bfd97fa 0x95612a87dc9d1b 0x3a2a350c0990d41) (w 0xf843ee4e8b8132 0x198e33187dc87c3 0x1f7274ac0991de1 0x137c3ee463d8c7a)) (q (w 0x3a6678987dc89bf 0x1f7274dc0991d35 0x2644364335866a 0x81e04c820690db) (w 0xa1a365c6cb0fb9 0x26417c42878132 0x15b62b687dc85f3 0x1f722dcc5b90fb9))) (q (q (w 0x2ce43ee4a439486 0x2dbe5b787dc9673 0x306a47dc09911f5 0x2643a44c1b8132) (w 0x3a8e04c8f168e93 0x1f72097c12f0fb9 0x26445647398e72 0x242e04c890a915b)) (q (w 0x246247ec09911f9 0x26479049198132 0x36be6d787dc9d4b 0x1f7211dc0990475) (w 0x17c43ee450d8a1a 0x1dfe04c877e8be3 0x602534c09914d1 0x283c3ee40998132)))))) (q (q (q (q (q (w 0x26ee4dd87dc8303 0x1f72507ca850fb9 0x8243ee4a85980a 0x301664e87dc8413) (w 0x304a30fc61f0fb9 0x1a0c16382ad03e2 0x1bdc148828f04fa 0x240442742ad8d22)) (q (w 0x2a842a186428fbb 0x2406832888e8a87 0xaca64ecfff1121 0x3fc25882d10f66) (w 0x1ece0258f508963 0x197432d85b50c49 0x14442918ed48c4b 0x21e423488829d57))) (q (q (w 0x2134386884a9d7b 0x20943598e009d93 0x9ac4ec4ecf9046 0x13f434882391e4a) (w 0x223c77f881284d7 0x3b562a88e2e9da3 0x36a62e78da90b95 0x20ba4f1c05b13c5)) (q (w 0x3b5e426884b1f76 0x10ba21cc3db0871 0x19d44214ee98f3a 0x2b6a775c84f1092) (w 0x1940ae4eef847e 0xdbc2678c0e9de3 0x6147124ef3860a 0x3404398807c9df7)))) (q (q (q (w 0x56401b8b5c9dff 0xce4253867b020e 0x2bc05a87891352 0x35cc3a189751dfe) (w 0x3c4e3a882509e03 0x390a78bc3f50bed 0xdbc72f4e43801a 0x3c8625486e29cbf)) (q (w 0x3322796c6470dc5 0x19ac4d483db0c6a 0x3cc649b87af0dc6 0x173c1a081c51f51) (w 0xd444d085cb1e62 0x1952798c9370f0e 0x1a5c6b68dd1040a 0xf346c246558b6e))) (q (q (w 0x16dc6c24f4f8dc6 0x25b47a787d49b0b 0x25c2db84a3098e 0x23827a7c4d3098e) (w 0x9ec2f44f5181ea 0x212c4268f1d1c5e 0x38be03e87970ece 0x23842f580f5093d)) (q (w 0x29641ca8e2f047e 0x153c03e87970bfe 0x14bc506856b173e 0x19741618f5d0402) (w 0x320c32a88ef0b6e 0x197410285d91e9e 0x27e21cac5b71e9e 0x8fc34882af052a))))) (q (q (q (w 0x322c16d82c309fa 0x9e46768655072a 0x19541ca8c8b05b6 0x33b47a88d46893f) (w 0x24d4183843d04f2 0xb6c1028bd1093e 0xe5467c8c8b0586 0x37a21cac5b70caa)) (q (w 0x25a24fc19705b6 0x16c44045d985c2 0x195653885da8bd7 0x17660b78bbf0bb1) (w 0x2122477c16f177d 0x1f4249ac80302fe 0x27641fa83ff1766 0x1f3411f86590bfe))) (w 0xbb42db8dd1012a 0xe542ec87d31c42 0x2ecc8ef0d2e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(13,136903090692231),(14,896304297045835911),(16,8707921659766699933834),(17,14429577351),(21,4169432588351825379360),(22,1085464278494945414),(24,5111781306086415294320222111416352),(40,1139547611097325646),(42,72845898136035275971076235),(43,13624508557),(44,995415378846400626),(53,2877827193384122531846),(57,62265583384414002768593030),(58,10604478497),(59,963870386419859607),(61,50583642456090),(62,420),(69,1117019163707097185),(70,4766896159275810590316447071936648),(71,1035928528602734689),(74,15033630753),(75,15033663521),(76,1711504755987808315),(93,25993897478173524536410118),(95,100615582834826),(99,968389382498607239),(104,10470228001),(110,13577312604388663763017),(112,12987070831177098764368),(119,139104932995279),(124,123623216985036756825120782),(133,8486497689285240144072),(135,17530531315172179787726854),(137,282277532887434866873424109578),(141,83566574952471),(146,8523413693780991590534),(148,1080990366620844071),(149,986399381619105906),(151,4766908538978287230469930816168050),(152,8486515702034012422344),(153,123709286916303),(154,34759827421229969580310534),(156,8855364983771751915550),(157,9335137998015349202993),(158,55497418989722276008234279252146061382),(159,136355548889143),(160,1117015863494377505),(161,114363102060679),(162,1360149215174770719),(163,9298276019114752237646),(168,15089684367317892415494),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(175,1058470171273437386),(176,136354072313911),(179,8670956117324985540767),(184,69521278119894782356971552),(187,1085491215790776351),(188,4169401059855831392281),(190,7018337715373481954060030612308060),(192,8302030246898474532978),(197,166033839407118),(199,111234457600773039487164461),(200,222104838832168),(213,1062978718636040331),(218,75264672261092505395183755),(222,196819494387753),(223,891425031574052344718489616454),(229,136355549462640),(230,8892389113699075989684),(231,136355549880457),(242,9187519004478375624876),(251,563013731606028348),(252,8701381527835383251052310149963802),(259,4612194978517769216032),(260,9187564043225106022514),(262,1540279456911474758),(273,1819516375354712104),(279,1966257),(280,8080637788417044865139),(285,307043890381960378622180409382),(292,4206118885623523786758),(293,100617462112370),(294,102816485367922),(295,99517816004722),(296,1585320401054597152),(297,100617327632498),(298,1017931725836279922),(300,819754100241612915),(301,837768498751094899),(307,1008927827197239452),(308,15089999664377422553128),(309,517972786523103285),(311,13872496542763753201752),(314,138548666662967),(323,544997683829014560),(325,138550680158332),(336,4427461800660425834520),(342,130880534912427423506317335),(371,16108036176),(372,1585320401323098144),(380,37783396411922746918273056),(383,1035945575932190859),(389,37783175096029308653264927),(390,2434178864865358158090130040651828),(410,1058472916428152946),(423,7708226811039945298484965820497992),(424,4026925088),(428,1040449725382910150),(434,1032479775902164654429017956383),(440,8634067138824708964486),(446,1558296054712582170),(451,32039854998553744164143110),(456,123155906789409),(458,1139543211574140983),(466,27808651527870649867649038),(474,1504246261309063238),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(480,127008023109782),(490,1837530776011939919),(494,3542153209056389070920),(496,37783138157505163081015310),(503,596756922666705236044943851689),(509,856689267197407851383156326406),(510,4612231017211802509372),(515,12470512453119216607250),(518,118211795902578),(519,986406528176250994),(520,120410819158130),(522,117112149532786),(523,120410953375858),(525,118211661160562),(526,120410684416114),(527,69521278363136448215449715),(529,963886882650996851),(530,981901281160478835),(531,981902380672106611),(535,921139219441970303187357696050),(538,8855450580209534304416),(540,4169401056007138213937),(545,9298240000217968279584),(551,1558296054712647754),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(558,827016490425324027076103684110),(560,16644489368),(565,60149335686491133622616095),(567,12618117929806504124441),(569,1837521980254421017),(571,12323393397626606575630),(573,36271058496239748084465688),(577,13651540942794041221170),(580,1585320401323032608),(581,1585320401323098192),(582,1558295504352788506),(583,122103721638081965563494414),(585,571995099381985655736910659698),(586,129204025663563),(588,70730462468694406227099762),(591,9335169523759543853171),(595,1747449987975569480),(600,940939013525403961419945697309),(602,1010265461108056599134906605597),(604,14315218390085811142728),(606,32946770778245046251094044),(613,1139540462795399282),(618,9335174025712856998109),(619,17594266599438),(621,1771058585456223633422),(623,1139527816330846322),(624,68722698223645),(627,10551803340134145040406),(628,932353984919879819),(631,9187518997333362139250),(632,12618009843415447429145),(633,4612231017761558331496),(634,29319845686869884500394006),(635,12618090910408166268998),(636,8855491084563197567006),(637,129758143275051),(638,432),(639,132505983885488),(640,1067473522573025395),(643,1117024664419754081),(645,15033884705),(646,8892366595152122929266),(647,43432857034778),(648,424),(649,9298240006267967348906),(650,846853145309220565352855535686),(661,129208120270962),(663,15436898419),(664,15705333875),(673,1121528263040491673),(675,8560329705974331482318),(685,76473708761182573218447475),(686,1139543212648169648),(694,4685796232327918672635962653196402),(695,1085484072322023622),(696,708174246064032567532456902743),(697,9150670557827942711496),(700,17594266632214),(701,940939013525403965817992208413),(706,58830449360938),(712,1062978719843696715),(722,33853944816841031007174696),(732,8523364149786573914226),(733,16711999689),(734,1058466873409724530),(735,8892389103253648261258),(738,1085485721589457035),(739,20771641892937597656682705808196436000),(740,963870386419859479),(741,1657386792527921200),(742,1657386792527921232),(743,1657386792527724592),(744,1657386792259289136),(746,130307833077937),(748,1139543208486166561),(751,9335151500564874297500),(752,8080637785666051260531),(753,37783175028475312430604314),(754,97863179329587),(757,78621994049584),(759,134705409843314),(760,121510330515570),(761,136903359094898),(762,124808731189362),(763,134155586912370),(764,134155586650226),(765,134154512908402),(766,124258908258418),(770,8195009592078595304595239553302568),(773,1504253408134668358),(775,4427745561526441508913),(776,931043344219167655751412547668),(777,1666466566462398514),(778,139104933027954),(779,136905641074802),(780,63145794036039231774377764022437511220),(781,139104664330354),(782,139104664068210),(783,76171477279255118063509618),(786,9335137989766931775669),(787,9150688572223633391731),(788,7018337715373481954044637315301468),(789,10469253151),(790,37782916796570231252451357),(792,213313376321576),(793,16711917781),(795,504460888599330892),(796,1693419988130267224),(798,626472923849592661209804882034),(805,1711436585663037532),(806,1711436585663037500),(807,1711436585662906428),(808,1711436585126035516),(810,1085497267669598384),(815,76472638732920062094139546),(816,1139544861982818365),(817,9187537018878160076914),(818,846849518089030855946956030024),(819,563016481593196636),(820,4612194984015327363104),(821,563013732344275036),(822,68726725247035),(823,12765561280206010277919),(824,12987052816778656350240),(825,827016490278240978391219650574),(826,508960090113040416),(827,1441220607818858525),(828,4612231007314788188192),(829,213856219643910),(830,8486466158039661658246),(831,216055242899462),(832,218254266155014),(833,213308745809960),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,5111761502976419162642285142917254),(839,68723436552224),(840,3547451),(841,136355146809450),(842,128107534688406),(843,2031671),(844,3186971),(845,53332220182560),(846,3318043),(847,100061396852759),(848,86744006640063546397007898),(849,37480722275687667310362664),(850,936862535235387531),(854,213310893555784),(855,68723436568618),(856,1589821252104241226),(857,8633787858466026315806),(858,220455571390504),(859,563003285641232413),(860,3187043),(861,3579078210303484485661),(862,30829600882747125929402374),(865,3186987),(867,3350827),(868,270242368740130830),(869,75264155635162102235725938),(870,56628540162062),(871,990912328437547147),(872,4169432579003291844622),(873,34456378341592113233592338),(876,3350835),(878,43432857034774),(880,3547447),(881,53332488618016),(882,3383611),(883,3416379),(884,118210990366855),(885,3800263490556664102922),(886,120410617757789),(890,15790683175510759129103),(891,3547457),(892,16106618912),(893,195168951697480),(894,3187015),(895,218258695880776),(896,222656742391880),(897,224306009833544),(898,3219805),(900,3318087),(902,517972787932479526),(904,3318091),(906,63779392733266),(908,3481935),(909,3514703),(911,1139543212648112304),(913,3285329),(915,3187027),(917,1441249195926708256),(918,138553095626845),(919,3383639),(920,3449175),(921,3514711),(924,70428452356703584060072050),(925,3318105),(926,9298240005718076661856),(927,623994324019996184319509495980),(928,36574286156395326617550880),(929,3514715),(930,544999334170386520),(932,20771520163811004558456401839370944518),(933,37480131907821365445066780),(935,10551929453568162258970),(937,563013732679770189),(938,542278793642921171429886263318),(939,86446239720617418101612558),(940,3285347),(942,1062974317032202355),(943,563003285842886688),(946,563016481593065532),(947,3449191),(948,3481959),(951,76473708761179823164465352),(954,3383659),(955,3416427),(956,3481963),(957,32989308665882),(959,481935193277063238),(962,396364600662482975),(964,544988887132012576),(965,1139544862318485724),(966,215417284494804797527227973638),(967,1932094823784398922),(968,1040445317067300887),(969,8486488680436583743688),(970,3416435),(971,3449203),(972,118211594346675),(973,1824024375511933004),(977,27506272499040244306853919),(979,544988887400448032),(980,1040449725315760270),(981,28455182449),(982,8634067138824910782578),(984,9150287688078612226075),(985,8117414163180929843339),(986,58827899101234),(987,981870487184031777),(988,76171514199766513923932342),(989,563012083009585200),(990,68727060520992),(991,517972787932512298),(992,4243215057748501389391),(993,3221569574),(1006,1080966175620202557),(1010,17833279332955296104652806),(1014,123155906756641),(1020,1058466322847948881),(1027,856720400505552597449374777372),(1032,569518312461471699435135221875),(1038,7637672709877644050571),(1044,1135033560404377661),(1049,29319845736439718850330655),(1058,9150593984536695742522),(1064,71032472508611135775236211),(1067,1008919576832491553),(1073,1135020366264647741),(1076,8043744286519219970071),(1077,1117015867252736089),(1078,871584749544235018415329902624),(1079,118211393020039),(1080,9150666047630171045977),(1081,132506252435616),(1082,9298212975317508284491),(1083,9298167937122211668057),(1088,56628540211214),(1094,70730646958599258543751206),(1099,102264782921786),(1103,31133049948876931300982798),(1106,1058470171944542394),(1109,1058466873409659027),(1110,515045622238861879591110434838),(1112,1139531115805499549),(1113,113813010628689),(1114,113813011112078),(1115,3383583),(1116,436899196801646618),(1117,9150621011627119288416),(1118,32989308600346),(1119,871584749913088801011032358944),(1120,10551947470165694996502),(1121,708176663915671796788658708502),(1122,34456378341592113233592343),(1123,2941215),(1124,7018293141067373108565363972071506),(1125,8264979067335235330075),(1126,1058473471284658290),(1127,53330273763357),(1128,3383599),(1129,1585320401054597151),(1130,118211795427475),(1131,83022926962826),(1132,2892063),(1133,562999985160060959),(1134,136351656951838),(1135,7583793184),(1136,517946946456313882),(1137,307045703955184262902547415072),(1138,72543149947027951834095642),(1139,1058466873409683663),(1140,1117024664621293736),(1141,74962256293718162583183475),(1142,118211460325511),(1144,954876934080757899),(1145,3547423),(1146,121510465020054),(1147,37480722275684918531293224),(1148,1360143716006101034),(1149,71032730740470033236230158),(1150,409868250168680467),(1151,2482463),(1152,9150593986731289845789),(1153,10551947470165694996494),(1154,136351925338170),(1155,1360145915297792014),(1156,15032655903),(1157,542281209391555010140188172302),(1158,86867525984283),(1159,842271545871089778),(1160,118211527385238),(1161,8892366588004559020166),(1162,1549697656571709014030),(1163,139104596893867),(1164,2213875027614258954266),(1165,1139543212648366288),(1166,27506272503542194532073478),(1167,132506252337312),(1168,136905574195401),(1169,5111761499046967536007330199470112),(1170,3514721),(1171,10552519497137359413270),(1172,123157517115488),(1173,9335043406478376927403),(1174,12987070831177165439005),(1175,104580015910998316176105495),(1176,707150362641645626),(1177,62266542610603327629811734),(1178,1008908581581832225),(1179,413),(1180,2580767),(1181,8264992611671437213754),(1182,86446239810705903323439126),(1183,3099395317540793450536),(1184,1013431426891784399),(1185,1139543212648005808),(1186,139103322103968),(1187,1040449725382910154),(1188,72846488553444473883279498),(1189,139103322218696),(1190,1058466873409265803),(1191,120410953269362),(1192,1032479775976032704315389599826),(1193,3481903),(1194,12175256457150223441930),(1195,1040449725651321031),(1196,64985297241889629805297678),(1197,856757880895007686586643243027),(1198,8523382168583935721586),(1199,120407194820742),(1200,309521584070576447957808676896),(1201,1292581477406097430),(1202,596757829398026493806371283150),(1203,72846451650959024357851345),(1204,3547439),(1205,164380478373928),(1206,139103053766856),(1207,9150593984536427307062),(1208,29319698144468883111936022),(1209,3416445),(1210,3514655),(1211,128105185640615),(1212,136354475016247),(1213,136354475720800),(1214,16980582514),(1215,409860003831472150),(1216,120410952876179),(1217,986402131471908998),(1218,1139547610090455154),(1219,1062978720179241074),(1220,2170366398229017461856369264246802),(1221,34155733468823776454246414),(1222,3416411),(1223,22669388493836525815160855),(1224,826978101976098343806891646990),(1225,1288072926284996630),(1226,139104932921458),(1227,2914918868503589281814),(1228,1117015863091470423),(1229,1837521980254511180),(1230,48384350666774),(1231,936862535235387526),(1232,15200626076826045120544),(1233,240187269024894923367306575878),(1234,26297162157928485549760526),(1235,1035930179346415677),(1236,53332488683552),(1237,1139547611097473245),(1238,13208413754460270542886),(1239,8855419053355559501905),(1240,8486340029207381065789),(1241,1053962165612404779),(1242,8634112177563386011744),(1243,8265123215508995563547),(1244,1085491219952951496),(1245,136902889504882),(1246,118211795673235),(1247,123709823377561),(1248,9335169526511208628397),(1249,8486340030308973068315),(1250,3481969),(1251,1085494517682487497),(1252,1135030266030686301),(1253,10551947481162623213590),(1254,1135039063399211180),(1255,131956429463761),(1256,1040445877024571527),(1257,846816880043695580120248672326),(1258,8634058125027579117706),(1259,136905372623052),(1260,63779392602162),(1261,1035947773277192231),(1262,113808983597131),(1263,1504246261309030431),(1264,986406530055766216),(1265,113812741693455),(1266,98967926169768),(1267,8080642294215360282803),(1268,1918659564040838266886),(1269,3947837442596651810822),(1270,11585690271164783878194),(1271,1360145915297710094),(1272,136355146186807),(1273,503678055741790088286143465109240276279323),(1274,13651153631026661179442),(1275,12986944727088460570656),(1276,1117021362931564587),(1277,986403230916862106),(1278,132505379938511),(1279,10551803340134145040398),(1280,1612345298024710199),(1281,127008760782983),(1282,129207784136843),(1283,1058466322848465038),(1284,8671005666816961405067),(1285,986406529451647123),(1286,1139543212648317098),(1287,8523391177982414659698),(1288,111834973357709642949214290),(1289,9335137998015013822650),(1290,111830102944390724457275474),(1291,1139531116342493384),(1292,1139528917520367730),(1293,1999030),(1294,11585073225236054728730),(1295,851282596369686674),(1296,1103499570611110003),(1297,1085481323139809415),(1298,87421443301514),(1299,139102986346675),(1300,111230510555992018222112829),(1301,29319698112917294823981070),(1302,123708481208477),(1303,9298172442926029996188),(1304,186372858675272),(1305,166029477363753),(1306,123709756661920),(1307,132506252443855),(1308,1058466323049865370),(1309,1950085029078229006),(1310,1966129),(1311,14020088508102268911676),(1312,9298276030114096889970),(1313,16711852146),(1314,118211393167510),(1315,986406529451376754),(1316,1657393389933256784),(1317,968390482010407062),(1318,123709890977992),(1319,968388282987135177),(1320,2332690047940347501533734184763398),(1321,1013424278790725789),(1322,116562259968199),(1323,8523382168583599734931),(1325,8154429270512010625174),(1326,264950301456979708518854885394),(1327,70730204160229230425260167),(1328,138550948274208),(1329,123709823377559),(1330,2039913),(1331,9335151511563212128460),(1332,1657386792259289121),(1333,1058472919313989746),(1334,1196798353319429846262175928238086),(1335,1135043461982617789),(1337,15101173920),(1338,9335137998013873062076),(1339,120410952876146),(1340,124259646742642),(1341,1017933926604423282),(1342,1360215742808899598),(1343,1058466322915647686),(1344,118209782145162),(1345,120410617782426),(1346,76473745632143375913828466),(1347,139103322112200),(1348,1017933926738837618),(1349,91277662759918509840760874),(1350,1288072926217846806),(1351,563003285842837578),(1352,27506161805062804009533446),(1353,127007620407462),(1354,8634067138824709456076),(1355,76473192207307015183794383),(1356,1080987619922919581),(1357,76171514199766513923891408),(1358,157783609909262),(1359,13356005721448725102666),(1360,9187559539076192723097),(1361,2029340028483095576582),(1362,34760565164878382554742790),(1363,15975146110450277695502),(1364,1040449725517127830),(1365,114362498138127),(1366,114363102093451),(1367,32039412254177976394006534),(1368,1139539913509396685),(1369,1139539913509298381),(1370,13577366650333038239821),(1371,409860003831472142),(1372,623993417178057513059625566343),(1373,1085494518957400233),(1374,12987052816778052313120),(1375,17044175241230),(1376,102266125508755),(1377,139103321718941),(1378,1058470170803519626),(1379,129206643695786),(1380,9298276025712023183453),(1381,4612231016110881308731),(1382,563013732679901244),(1383,123709823754443),(1384,76171182131349938308202610),(1385,6863008549520195027115),(1386,1950137255880548374),(1387,1117024664621220021),(1388,1058459725509836934),(1389,58827831918618),(1390,114363102478471),(1391,968389382498762887),(1392,940872212183331222551353810993),(1393,936862531476611143),(1394,116009685147786),(1395,1950088878576943126),(1396,1035946125889749192),(1397,1008926173902356513),(1398,1657386792527863887),(1399,8486488679886492393677),(1400,130307229122760),(1401,13208413754460270772294),(1402,96723363809133163582980128),(1403,16711999657),(1404,1121523315976364201),(1405,1121520564311597170),(1406,65894353303314524758671559),(1407,71032952232058840738758770),(1408,8560329705974331457736),(1409,1040455772629557383),(1410,136905574195431),(1411,136353804386393),(1412,1139547610761887858),(1413,11585037213481465954335),(1414,8671005660219488985293),(1415,71032878418060948539039944),(1416,9335137998015013953709),(1417,12618689962276062642198),(1418,3948013107173992423450),(1419,12765561280205473407007),(1420,465561775549407417097021457150760446427167),(1421,517964540790104090),(1422,9298276030116244635762),(1423,36272091640008665385730100),(1424,981886983817388059),(1425,27506272503543844001349638),(1426,986403780672577675),(1427,981897982156300423),(1428,131955691233486),(1429,8707921672962785788108),(1430,1139540463198052466),(1431,8670983144970466771151),(1432,9187564032779678744752),(1433,100949475365906288218857546),(1434,98416425255046),(1435,127008023134415),(1436,8338896712343852466290),(1437,1121528814205984976),(1438,76473708761179823500034248),(1439,124259109585010),(1440,1139547609620979900),(1441,8634058125577939419334),(1442,9298244509318241714380),(1443,15101296673),(1444,1842020078430904330),(1445,123623216985036756824997898),(1446,224858516987944),(1447,708169410360627974136431861792),(1448,26297235985448724523532298),(1449,15827824379233628250182),(1450,9003029041347177382002),(1451,1504317188130594886),(1452,4206335084793312657414),(1453,186368428949510),(1454,12765664862997775466522),(1455,36574212144214308915871762),(1456,4464346277208798609414),(1457,9335137995815588069581),(1458,9150638968851158327395),(1459,1013430327111688306),(1460,1040449725516931207),(1461,1292583126337929242),(1462,2515296122368783587787465577086982),(1463,118211795402866),(1464,4243233078744013463607),(1465,1139543211641249949),(1466,12323438472105720102926),(1467,8302003222002040750194),(1468,1017931725567844466),(1469,9298240006267967611082),(1470,76171182131347190535807180),(1471,14428987415),(1472,12322934001327489499150),(1473,6774550139004043850762386988482574),(1474,1139534415481421978),(1475,76473450479738995181469900),(1476,33853944816845430664527921),(1477,7707625169460437423097580949741640),(1478,33853797224878442478633000),(1479,8117553795113699328138),(1480,1058466873409667279),(1481,37783101318056363772248104),(1482,1085491219147604110),(1483,936862535234707471),(1484,30830486416546749686562822),(1485,76473745650166570851860680),(1486,120960977551387),(1487,9335174027361318961352),(1488,8855274888140710928435),(1489,103367400792108542871592982),(1490,1139543212648267957),(1491,11621840609843316252698),(1492,76473450479738995382894798),(1493,7383693401798483610300883088785451),(1494,1414190210337841178),(1495,9187577559522016379086),(1496,25994783138088232987738118),(1497,118211594150041),(1498,139103053611165),(1499,69953138594112420575669741950050074664),(1500,37480832969660159670714408),(1501,9150670557827942645841),(1502,114852565094406983399596124),(1504,1080992017700995276),(1505,981902930495455347),(1506,1085494518957547718),(1507,1085494518957662409),(1508,1666456664482406450),(1509,1121523315976626377),(1510,8892389116448459006066),(1511,132506990485703),(1513,118210788843673),(1514,76171477279255118197964914),(1515,5132063720829772909830683879964879),(1516,1062978720179503218),(1517,1139534964968824946),(1518,118210789040281),(1519,1139534962686836850),(1520,91282533493061179851276302),(1521,1751915099662180358),(1522,71335294367430789385797746),(1523,116008611299462),(1524,986374640459923590),(1525,1085496717980950733),(1526,8892371099301170544844),(1527,61147003124512628533347499552801423432),(1528,1630361895557636173),(1529,198465338834984),(1530,8707921672962785812686),(1531,4612231007314855395377),(1532,119858982232154),(1533,5128429063863818928134),(1534,8670956121169920614514),(1535,139104932995150),(1536,134702188298408),(1537,127008761258150),(1538,40047760311273757084720126559883165810),(1539,127008022642823),(1540,118207567519858),(1541,62129386946608),(1542,118207768879242),(1543,8117553798412569755763),(1544,8670983144970533838963),(1545,175925887369248),(1546,1845914700889494800027447644577810),(1547,8855274911783164182576),(1548,1932092074401251350),(1549,202317723697232),(1550,76170370343981555338436634),(1551,12987016787981905813536),(1552,981902930294153331),(1553,1040451375120064627),(1554,9298244509318174744777),(1555,14429085719),(1556,10604445729),(1557,120960977158219),(1558,579422437386274564424498511987),(1559,139100906021032),(1560,116008611340426),(1561,121510733349021),(1562,16712007797),(1563,127008022716551),(1564,132506251952285),(1565,12987070831177367224352),(1566,66496823744058005826723980),(1567,13651113095329265180691),(1568,297137346941367964621597106216),(1569,1044962122311057576),(1570,1040449725651320982),(1571,1058466323184050376),(1572,12618090908207934595091),(1573,1085496717980852429),(1574,1121523315976560841),(1575,127008022913159),(1576,4611951757196500664346),(1577,16712081639),(1578,16712081609),(1579,157783945510944),(1580,16711590002),(1581,1139539913106604205),(1582,990912325082046578),(1583,1441220604195110944),(1584,284744042610167870445854998534),(1585,100616455241779),(1586,16711819465),(1587,12987016787981637378080),(1588,123709085573169),(1589,9335174029561348718773),(1590,13577871057889954422845),(1591,1612416766616059942),(1592,9335137995815923720368),(1593,132506251927705),(1594,1139539913106366621),(1595,16712081577),(1596,11879669928),(1597,15101173963),(1598,7302553858654636807933865796984872),(1599,1121523866068074678),(1600,9335174027361318928498),(1601,139104597278893),(1602,130306826453197),(1603,986403230916870298),(1604,1139541011611418792),(1605,9335169526508390031475),(1606,76473745654662473360932978),(1607,9187537021627811831922),(1608,195166803951656),(1609,990912328974811250),(1610,9335038907277064642675),(1611,1058462474557808840),(1612,16980582613),(1613,1842071214915747880),(1614,9298276029012705771609),(1615,32039633637626512138633243),(1616,1139547611365736648),(1617,9335137998014544224463),(1618,986399382491603098),(1619,13651153627726985224245),(1620,9335137993614417010803),(1621,981902930159935603),(1622,114363102224523),(1623,1058470171206344843),(1624,1040445877025063113),(1625,14020088512500852293692),(1626,30830707804499984368852998),(1627,104576031409769848825667615),(1628,4612231017210795745367),(1629,10551929453568162258958),(1630,4206100871226155401234),(1631,7018293144695921571928420030791706),(1632,995409880751382726),(1633,11585118278274758623263),(1634,1612416773058781282),(1635,563003285104230429),(1636,7707625170669437038695704552898632),(1637,118209782112370),(1638,1121520566325100658),(1639,1121520566459342962),(1640,9298244509318241714379),(1641,12765556771658379026443),(1642,463919145969901590),(1643,76171514199766512648708300),(1644,1085485721589465289),(1645,8080619774019407945867),(1646,1139531665762771132),(1647,86441553801713007995387935),(1648,138550948626493),(1649,66499000698567076326113426),(1650,416),(1651,121510196502728),(1652,17531416866987303042629638),(1653,139104932692168),(1654,136351925583930),(1655,8855419042361449373723),(1656,7261726632732959085979889155498082),(1657,13355924648406880313355),(1658,1044962121035997319),(1659,33853944816850376856010792),(1660,9335169526510470668403),(1661,1067469673812541582),(1662,136905574113449),(1663,581901340000755290431814746247),(1664,12618090910408166268950),(1665,4243016879569526505487),(1666,118211594543305),(1667,986406529787306098),(1668,517946396431958042),(1669,16980582581),(1670,166033839439910),(1671,1139543211977171151),(1672,1950145502217682958),(1673,1139539913509404845),(1674,74962256311735308865028210),(1675,118211392749703),(1676,32038674276311596202786826),(1677,9297978754050212732982),(1678,1058472919582457970),(1679,2914851306263915266079),(1680,8523382168583868612758),(1681,1842004685268148230),(1682,208915598639157),(1683,26038665265),(1684,195612359892269427698423816207),(1685,1824007878944710662),(1686,123709890822301),(1687,27112407089),(1688,1058470171944542347),(1689,32039412254177976394047494),(1690,120960977551507),(1691,28723388447),(1692,1121520564580032626),(1693,1040455773166624950),(1694,1058466322848489614),(1695,1504245711217672223),(1696,1040448076048335047),(1697,76473081472792229632860314),(1698,986403230782185611),(1699,1139531116342476954),(1700,131956429406289),(1701,309520375144662246738926862376),(1702,1612425562709082150),(1703,269898132273184108093777444874),(1704,66194370657973198062354454),(1705,118210788909194),(1706,1017931727581429874),(1707,8338874179505261527154),(1708,1058470170803470504),(1709,14020088509751536082989),(1710,68312389450507019835555954),(1711,9335038901779036323954),(1712,1139547610023600335),(1713,1040455772025569414),(1714,916146359274931756155043266610),(1715,986402131404865678),(1716,1040455773166624934),(1717,916146356987535491015058538524),(1718,1139547609687761010),(1719,1035951071812124711),(1720,121510196109427),(1721,428),(1722,123708950970525),(1723,1103501769634365555),(1724,2213825479221526577166),(1725,138554572242993),(1726,8634058074443668545626),(1727,1049465171377447046),(1728,30829600828698431701794826),(1729,131955220398129),(1730,9335174030109359808685),(1731,129207784546474),(1732,10603847695),(1733,13825720335),(1734,1121516168143847539),(1735,8043618171432042995739),(1736,12617969311018801094687),(1737,9298167939323516395550),(1738,7600896314770914394139),(1739,8855274911783164182555),(1740,8264843959344266731547),(1741,1035914782559559695),(1742,1085496717980573866),(1743,8264852966541709492246),(1744,1017937225139748978),(1745,708177871660773688811612012558),(1746,37782510941182860168790047),(1747,120406858768467),(1748,911160140858078926697694363692),(1749,120410952753266),(1750,213862662881379),(1751,71032915262005098922950770),(1752,1099002568590942322),(1753,1058473471284396146),(1754,127004733890631),(1755,995415378779332754),(1756,113813212414094),(1757,1139539913509134509),(1758,10552240204141474078734),(1759,1080950782457413665),(1760,1085495068646342832),(1761,32340684329751772506767375),(1762,12987052816778924843040),(1763,12322906976431257542726),(1764,9335038899576925937778),(1765,1139531116678127770),(1766,1540348726211133462),(1767,9298172442926768193692),(1768,1139547610761625714),(1769,8634112154473641828406),(1770,1139531116543623282),(1771,1080992565912018987),(1772,1139547610090717298),(1773,1085496717980688557),(1774,1139540462124204220),(1775,1058466873409249419),(1776,175929444237344),(1777,1139544861982433437),(1778,981886975495888918),(1779,76170591758938245439946782),(1781,13577348635934797389872),(1782,1657391190910009447),(1783,1085494518957547689),(1784,1049459124130234482),(1785,1121528814205984944),(1786,871585958027008451779867836448),(1787,132506252443860),(1788,1139544862318485692),(1789,12765628834750780792858),(1790,8043708259925788049435),(1791,1139544860908757149),(1792,1630362445917470779),(1793,9298140884736309698590),(1794,74962256293718161576345773),(1795,6287829244992428595538186706436102),(1796,8892398125847945208020),(1797,100616858067082),(1798,1121524415823773900),(1799,126034464707929516676702239),(1800,118210789040295),(1801,1058466322915647630),(1802,1139534963089514610),(1803,1049465171444646094),(1804,67707963312575267686416417),(1805,1085491219281461263),(1806,136903627784393),(1807,9335110974215340597362),(1808,15033679905),(1809,8855364996965891448886),(1810,123709756276893),(1811,927841589400092687),(1812,3099395317539383951375),(1813,72544293924475519219761333),(1814,76473450479738995181469876),(1816,1058466322848104590),(1817,13208337187767973437495),(1818,224308023345251),(1819,981899631557959818),(1820,9298194954321929101383),(1821,8338910223695174844530),(1822,9150666051479267508390),(1823,3579060206902842753046),(1824,1099007517198532722),(1825,1823999082314743823),(1826,1058466873409658961),(1827,1062978719843827884),(1828,4427691511731091570732),(1829,7018293135022669957784852675117087),(1830,9298240006267967209642),(1831,819702963084976154),(1832,8671005660219421343883),(1833,1008919576832638991),(1834,13355924648408021327914),(1835,72846304045480686862852254),(1836,76171182131347190535807123),(1837,623994324019964650324212531314),(1838,1017933924591100018),(1839,8670960626971792859293),(1840,1058466323049701515),(1841,9298140911124588765262),(1842,1080977170870697999),(1843,8154429267762761384050),(1844,12618036865563303231567),(1845,120410617364555),(1846,986402131270672523),(1847,8855473096552094556231),(1848,8486430102296889712670),(1849,8486322015906839584791),(1850,103972048137830297382748184),(1851,8855274878243026100282),(1852,1035941176207327271),(1853,15435489319),(1854,15436529703),(1855,9187537021626939244658),(1856,123323420671523352985853984),(1857,9187564043226314096808),(1858,15703957547),(1859,8265123242997524987979),(1860,8080281956762583310425),(1861,117279825469335655615528992),(1862,1121528812393848946),(1863,69520835506102512187211790),(1864,8043618172539943247899),(1865,1504315530608689166),(1866,463914196288331787),(1867,927827290380279867),(1868,8671010164368401842290),(1869,58827899101210),(1870,1117019163639873575),(1871,28110587830386968389304326),(1872,119856968712247),(1873,563008781253271600),(1874,544988887064903712),(1875,8043618185727237677083),(1876,747734221765796387574675292166),(1877,517973337956999210),(1878,10552240221733660123158),(1879,11437373171306787553299),(1880,138554573168781),(1881,222109200908327),(1882,1008919572671356943),(1883,2914801757321091604502),(1884,2039925),(1885,136354072821850),(1886,9150593986729276547159),(1887,8670938105125499658439),(1888,12322888959833724805134),(1889,123709018071193),(1890,1824026575072108616),(1891,91284894117785883143143462),(1892,70730646787462470421659686),(1893,1837537373954220104),(1894,12080971821),(1895,896339319089276680710371368990),(1896,856729468851143229779579912251),(1897,1058466322915647503),(1898,108203325485551235583762470),(1899,886435798775119776134854410298),(1900,1747562685635420198),(1901,1058466322915647623),(1902,1751932692720738310),(1903,2535578531972398459317549885915176),(1904,41875732783973988844894913459260096719),(1905,1139539912234213546),(1906,1085496716705767594),(1907,1085496717511073962),(1908,990463861641951598581708652594),(1909,72543814246066556087255072),(1910,1085491219147251865),(1911,517972784979566618),(1912,10551893411576601034759),(1913,9335110967620351402099),(1914,1630361895557537869),(1915,1751930493697449994),(1916,15637487750),(1917,123709756268701),(1918,123709823811791),(1919,517963990832963606),(1920,2454456317570696588201617558601759),(1921,1842005786659029032),(1922,891425031574052344718489354278),(1923,767614100285683726121861111835),(1924,17833574498879822037737478),(1925,14020088509750865256508),(1926,61479310120983581885907971940762877992),(1927,61479310120983581885907973590030319656),(1928,222653185146895),(1929,1855536378696826912),(1930,950361788171845811),(1931,134155586125907),(1932,1918659564041710747663),(1933,139103322202272),(1934,8634112156672665083962),(1935,15089792469102649106447),(1936,563003285842821152),(1937,11142315362309506523184),(1938,1414189110893436978),(1939,777460801270952860481057275944),(1940,37481165011069980727738412),(1941,1932087675817869326),(1942,4612212999513684181024),(1943,13429788193594314154028),(1944,37783138229572105518055456),(1945,4125806661722910735585412702219999988033052682),(1946,14905446625006609326090),(1947,1010267275345448851108805279782),(1948,7261399777570449922909246547361830),(1949,33853944816841031007215656),(1950,33853944816850376856051752),(1951,132506251927576),(1952,10551947481162623221791),(1953,234214120738668559),(1954,9335137998015416565948),(1955,136351656935452),(1956,27504981055796855435386886),(1957,27202970889757340920266758),(1958,104576326557677776622018591),(1961,8670987641972487307402),(1964,13208332681419566997559),(1966,1121528813870096557),(1968,10470006845),(1970,10552357313124948500506),(1972,131947905556559),(1974,1824007878944710671),(1978,10551929466762301792281),(1981,8855256872091256086551),(1982,9335110971468507898056),(1983,32039965665507386935296006),(1987,1491065),(1988,2031798),(1991,200662080110598),(1999,2176950014818465832966),(2001,12027736552154121953286),(2002,12765628834200420605963),(2004,4612122918723365871656),(2007,102260688543771),(2009,136905372631244),(2010,1085494517749383337),(2011,10552375329725635362847),(2013,13208386729564038815799),(2017,15717659162145441464860687),(2019,136353267761230),(2020,1139540462795194525),(2022,111829881506892948957519927),(2024,1824007880823758854),(2025,1040430481513177223),(2026,936862535504150543),(2031,14942254543110431457290),(2034,74962256293718160368271494),(2035,777502516148493539412584661112),(2037,1080992565912535083),(2038,708177872841491411418101317646),(2039,927843788423381007),(2040,10551974491763392094230),(2041,85765866643483),(2048,9298275991627162722397),(2049,9298086840441269624910),(2050,9298122867041077305433),(2052,9298240005716868702286),(2055,9335137998015013798060),(2058,9298140900131283918875),(2061,119850727104539),(2062,119859249930267),(2065,1135035761441079339),(2067,1058470170803527819),(2076,34456378341592112360996879),(2079,1085484072322023566),(2087,8486484144393913065499),(2088,138546049294443),(2090,123153423212631),(2091,279806186981668449480836743208),(2092,11584825526706189361181),(2093,1950117466483326990),(2095,128650578813027),(2099,981871590654828571),(2102,120410953146515),(2108,1139531116342124698),(2110,1035914782559707169),(2112,9335169515515353694236),(2117,92487031332919954129707026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb842db84dd0cb9 0x29660c98e8291df 0x29c65b98d851769 0x128c5dfc6e30fa9) (w 0x23bc2ec8a71079a 0x2f3c5e248ef96e6 0x2f1624487d494e3 0x220a477c8ef0d2d)) (q (w 0x31f42174bd19da2 0x1ad4344879d0ee6 0x170c63ec28f0522 0x1e5c3b381ef0c8a) (w 0x3bc5c34d8580fa 0x417c6c24b879622 0xe542978b870c5e 0x16dc24f8cec9b0b))) (q (q (w 0x37a46c287d69bd3 0xb244704d8584f2 0x31f26f4d04f1016 0x3fc0e98a0d1afa) (w 0xb2450e82af052a 0x14bc0f786450b86 0x1d9c27e8691047e 0x36146f4807d0f2e)) (q (w 0x20326bec39511de 0x2e1c6b54e2f8a46 0x16dc32c8c8b0bfe 0xa547178c7c970f) (w 0x35f45c38201141a 0x1f43b387971bd2 0x170c2978d85047e 0xe5447781ef0c8a)))) (q (q (q (w 0x3d1c10f8df2970f 0x2f2452c4d6b86a2 0x16dc32c8c8b0bfe 0x2f247ae86969793) (w 0x1e5c5c38279047e 0xfb41334bc980fa 0x3d742988f450cba 0x16dc52c85611676)) (q (w 0x127c5e48cec84cf 0x16dc13c8b8704ce 0x35aa133c8ef072a 0x9e437182951202) (w 0xf3447785d9072a 0x25e42db89c10bb6 0x3e221cac26712fa 0xe5410282671ba2))) (q (q (w 0xd421cac2790b6e 0x127e27f83ed843e 0x35b2477c7510911 0x31c44e049019356) (w 0x240613383951202 0x240410f85d906a1 0x197410286548bb3 0xe542db8b2d0bb2)) (q (w 0x374434b439584ce 0x16dc1ca82c304ce 0x20d455b881684cf 0x255c6b14395905e) (w 0x340c55f45b78006 0x19564b1815a8bb3 0x89c37989c50b95 0x24453b49019bc2))))) (q (q (q (q (w 0xc1a048cd5d1512 0x2fac2d584cb14e2 0x185449044cb8a56 0x255e2d58c811243) (w 0x258e1fc84370e29 0x25e61a0830f0a71 0x3222332c3ff0cc9 0x34224e0c65d18d6)) (q (w 0x119c548410d821a 0x29c61638f0c94b3 0x223a5c3cdb50bd9 0x30646b94bc99592) (w 0x31c675088349833 0x238458d864913b1 0x3392324c23f07fe 0x3aaa640ca3f12e6))) (q (q (w 0x7d40f14c898b2e 0x35761e685189a07 0x122246bc06d11ad 0x23c42b746b18d62) (w 0xf342e748f18b8a 0x35f602d84d69ad7 0x1f2406580a11852 0x4245b54d858796)) (q (w 0xbac3e987cd124e 0xfd41a9800906ee 0x21bc0658d851852 0x249e05080930f92) (w 0x1f43988b0708a1 0x28406d801b0fa2 0x2fc493809307ea 0x36e1758de4817f)))) (q (q (q (w 0x14c45498411060d 0x153450381431b72 0x38947104b07803e 0x5225b5c16f00ea) (w 0x3882026c043009a 0x2dac6db816f0a36 0x36d64ba8d729b0b 0x24c4938d8501b5)) (q (w 0xf2a06dc0a10f92 0x4cc5e24de9808a 0xf2a5e2c6a5079a 0x2f1456ac75b15aa) (w 0xddc6f4849d0946 0x1f246c280a10822 0x2fc06d89270126 0x2e765ce8578978b))) (q (q (w 0x2845e284230876 0x36c1bb87c91b0a 0x2fe4938093017e 0x1f4406dc3f51831) (w 0x249e22b83090142 0x2f167c480bf817e 0x36161e284910a2d 0x3614099843d0c7d)) (q (w 0x38c00f8027178a 0x1f626c2c0bf0126 0x37a63e587d71f76 0x1d9c6f4854f0c75) (w 0x7c5038a2100fa 0x2fc04980e3004e 0x1f6c3dd87d89443 0x3cc2717ca3d0fc2)))))) (q (q (q (q (q (w 0x209c416882109f2 0x3a863dd87da89f3 0x10444be89fd1c5d 0x50c1e68a071442) (w 0x24c071801f004e 0x21dc4574a21817e 0x35cc3998b1290ef 0x28841fa80a10fa2)) (q (w 0x9c0128b071b0a 0x288605f809301c6 0x146c0b781891d59 0x13f43e988f30142) (w 0x28840498db70f92 0x50a03bc0bf00ee 0x2fc071807707e6 0x288421083050606))) (q (q (w 0x1cb424440778126 0x24dc3a883f38faa 0x28dc0a183cd1c42 0x108421e80770f16) (w 0x24c0718a211b6e 0x9c52f4077817e 0xd4c3584a5f803e 0x9c0a183cb079a)) (q (w 0x1dc52f46b1803e 0x108418280bf01c6 0x1f5a03bc0931442 0x28f402d87cb1102) (w 0x2886206800911e2 0x288252fc52b1ac5 0x115c0648a5f0126 0xf2a510c0bf00ee)))) (q (q (q (w 0x24c0648a2115b2 0x3792510c07708ae 0x662583c7c90fda 0x385411781d11b76) (w 0x12a43584b13960e 0x1f543e987e10d63 0x1962717c7ed1b0b 0x161c11781d1185e)) (q (w 0x38bc5898b070bde 0x9400c83f50142 0xc1c1a589fd0796 0x103422b801f1b72) (w 0x2fc51080d911da 0x1b8a00cc0770126 0x1e2c6c241d18946 0x3643f688ed139e))) (q (q (w 0x24c6bb80bf07ea 0x115c00c8bc30876 0x2b54244422f80ee 0x243ea872d06f2) (w 0xd2e3e4899f079a 0xd2c3c589cf133d 0x28411780c91c42 0x2f0c21d80931aee)) (q (w 0x6603b84570032 0x1f542448d110eb5 0x64c4e684d30722 0x163c54984a30366) (w 0x11c6a2852f093a 0x16c1ba8d31008a 0x2453f83cd140e 0x281c1ba801f0ade))))) (q (q (q (q (w 0x28400c84170816 0x1dc22b80bf0126 0x1f540e88b9c8033 0x2406487ed0f92) (w 0x28461883c5079a 0x74603b84570126 0x153c38a8c350fbd 0x1f646f485231daa)) (q (w 0x1f2c0d1807d0ece 0x494117c7db0fae 0xfd42b781d10006 0x14c42058457017e) (w 0x74600c8077082e 0x2b946b483f5045d 0x6429881d106ee 0x8be03b8417017e))) (q (q (w 0x8bc4fe81430011 0x7441bb840b0126 0xb0c16041d180ee 0x6dc2988124845f) (w 0x1dc00c80bf004a 0xd2e01f83ca836f 0x3e22274c04509d1 0x1d9c6f4854f0c82)) (q (w 0x14c40db8d6900fa 0x74405f80931aee 0x381a0dbc01900ee 0xbc3e580631cfa) (w 0xb741f945ef8546 0x1ea41e68043029a 0x1b8402d85ef06b2 0x13f42bc84d70ea2)))) (q (q (q (w 0x744050811f126e 0x2fc03b84570f92 0x1b842f74043836e 0x53627e857909ae) (w 0xd642dc834d01e5 0x35e42fa822e81e7 0x16c0238125147a 0x23c4001818d01e6)) (q (w 0x10c0a684e9081a 0x115c0db87c90142 0x2fc00180d900ee 0x23a42a540438126) (w 0x5341ac8c590366 0x23c4001809f032a 0xb0c37c409f881a 0x14c02b834a81e7))) (q (q (w 0x103447880f30296 0x10c074809f023e 0x6dc3e484570142 0x2fc00180d900ee) (w 0x17d416040438126 0x5343d485b7009e 0xf241ce84e305ba 0x14e6be811f081a)) (q (w 0x13941b6839d0785 0x744050804300a6 0x115c0db840d0f92 0x2846f280bf00ee) (w 0x10e71087c903a2 0x115c004801f13a9 0x1dc02181d10032 0x18fc23040198126))))))) (q (q (q (q (q (q (w 0x4cc21e8be70192 0x115c05f8c310792 0x1a9200fc01900ee 0x7e03b801f08ae) (w 0x4cc2058d8d0819 0x6403b8bc5003e 0x10ec53140198126 0x37a00fc0190266)) (q (w 0xf22021c0931d86 0x6422b851f02c6 0x50c0214053803e 0xbbc00f801900a6) (w 0xddc6b3401f8032 0x14e3978f128087 0x36da02bc2ef0031 0x7c3ea40778922))) (q (q (w 0x11441e68052813f 0x1f4406f886b0286 0x7c04983f50142 0x36e44eb405380ae) (w 0x24c06f806f004e 0x2206cc0570032 0x34c22b863f036a 0x64049846101b2)) (q (w 0x34c5f340d980ae 0x36344be40e98032 0x1184547828b0126 0xddc02b83f518e2) (w 0x3a604f835301d2 0x1eec41d82930fe9 0x47c750889c823f 0xf344be8a3d0516)))) (q (q (q (w 0x47c4e78422823f 0x27c00f83c900a6 0x37c013801900de 0x15c07480d90126) (w 0xc141b4842081b3 0x401435887ee823f 0x1d44397845109e2 0x14c4be8df50f96)) (q (w 0xdd41e48427079a 0x37c037802701b2 0x28404f80e90fa2 0x15c00c809307ea) (w 0x14e0498982804f 0x123202bcbd110a5 0x21e4404884901fe 0x9c1bc8a2480df))) (q (q (w 0x11a402b409f8032 0x1ccc3a1845100de 0x594026863f1ae6 0xe0c21f843d05da) (w 0x7c1fa80a10842 0x47c03b87d106a6 0x24c00c8027018a 0x9c0618053013e)) (q (w 0x5ac6b340278032 0xf2a029c01902d2 0x174c715405791ae 0x95c50f81951886) (w 0x2459f8caf204e 0x1be181852b17b2 0x9c493809300ad 0x7c04a40278032))))) (q (q (q (q (w 0x6401380c300af 0x15c013407797ce 0xf2c026809680af 0x3062026c06d02de) (w 0x36dc21f804d0612 0x24c1fa80a10842 0x3143e88077003e 0x66013801900ae)) (q (w 0x1dc00c837700a5 0x16200fc4590033 0x2afc3e44027884a 0x1344013404d9b16) (w 0x312c0e64027860a 0x21c5ad840880a7 0xc4466a8c190856 0x135c2bc803300ca))) (q (q (w 0xd4421b860e80af 0xee203bcacd1902 0x641e040939706 0x11042de409f966e) (w 0x2f345f58db1060e 0x28427a40d98a56 0x185c18340df88b6 0x3fe0f98d1881d3)) (q (w 0x229208fc1af14d5 0xf3406f41258a56 0x2a5c28b40df8946 0x28344f2855c8287) (w 0x5362958abb1c3e 0x41620b1c1971c15 0x185c47441658592 0x16bc1bf89d10266)))) (q (q (q (w 0x6646ac89871b0e 0x17f46ab82710576 0xc46681c90bee 0x6c42958a03000a) (w 0x259c68a416994d6 0xc0c59f8da10be6 0x176a0b5c8cd0a56 0x361c1f58e0918f2)) (q (w 0x108474c83071a2a 0x23340e4816902d6 0x29ac00180050a56 0x185c63d830682d3) (w 0x5a431f85670cc6 0x29ac46681c90a56 0x33320b5ca5f02d3 0x259c47481af882a))) (q (q (w 0x241bf83c90266 0xa142fe41b58392 0x2cfa0dbca6b0a56 0x5ac535852b050a) (w 0x7347088420839b 0x1c0b58a6b036e 0x3a441d28eba836f 0x128c26e87c9011a)) (q (w 0x251432e82ef02de 0x17f402d8a4107ea 0x6d42c481970402 0x2b140f6825306fe) (w 0x354c18082eb0012 0x7242958575039e 0x29ac0b58169119a 0x339c567408d836e)))))) (q (q (q (q (q (w 0x198c14285fd060e 0x6d60e4852b0ace 0xa140a681631481 0x14ac0da808d12ce) (w 0x6dc0b588cd14d6 0x2cfc1298008811b 0x4cc177899e82c7 0x23468e8d8706fe)) (q (w 0x5a40b581b702c6 0x16cc5ea408d8a56 0x261c0d68c010c86 0x14ac6c383071806) (w 0x5a6329851682c7 0x58c0b48c7f17a9 0x2d540038e3b0842 0xd141a3832306fe))) (q (q (w 0x34744c38307063e 0x58e046852b1b0e 0xde457f416b9486 0x38f42ba80290012) (w 0x6d629585c10326 0x10340da8a3715f9 0x361c68e8987082a 0x58c53c8303011a)) (q (w 0x3f1a0dbc16b0a56 0x56c35587191a7e 0x2840b787c91c36 0x116c28d82ed0a2e) (w 0x2ae455d83311aae 0xc246ce8a371802 0x361c68e8353130e 0x2cfc53c8303011a)))) (q (q (q (w 0x187c29585f702c6 0x310a0e6c16b036e 0x116c71e85750512 0x7342e081b50326) (w 0x2346c38d1d130e 0x14ac0b18b3f0606 0x36820b5c1b702d6 0x5ac003837f077a)) (q (w 0x58c0468d871a3a 0x2a64171416b8a56 0x289c28b82b7077a 0x28342d9861b0cb6) (w 0x58c59f8a7902d6 0x23429589871a3a 0x145c1a283f082c7 0x194c02c8b5482d7))) (q (q (w 0x15c20b5c16b14f2 0x31a42a78c571816 0xa1417781890a92 0x1054161806f05c6) (w 0x289c720865b079a 0x1f440b7861b1b42 0xca44a283071296 0xaec0b5832d063e)) (q (w 0x58c10185890a56 0x1be04685b10b56 0x17e459f8a5502d1 0x23429585b100de) (w 0x5a60998bf480df 0x5a40b5cbe50a2d 0x6de295806f165a 0x6dc0e6c31f192d))))) (q (q (q (q (w 0x2340378b2d17b2 0x5a40e6816a80df 0x5a65ec808d0a56 0x29e459583bd0a2d) (w 0x14ac5ec8169060a 0x14ac6d04169811a 0x301415d8d5482d7 0x29e45688a3702d6)) (q (w 0x14ac1818305167e 0x58c0b4858900de 0x6541258c4282d7 0x6b412b41b78a56) (w 0x14ac6d981b71ab2 0x5ac5788168835b 0x38ec1758ac0836f 0x2d540e38c011886))) (q (q (w 0xd1c1918ad11b82 0x23429583011806 0x5a4101858900de 0x1f2a037c16b02c6) (w 0x1bc0db408d934a 0x17c083815880df 0x5a675c89d882c7 0x3b6a0b5c4c90a31)) (q (w 0x57e5be837502be 0x39e20dbc49108b5 0x102c50b41c79b36 0x23d427141cd860e) (w 0x74623c89a8839f 0x9220f6c9e108b5 0x1d3c65d82830066 0x3322100c8f30dc2)))) (q (q (q (w 0x1e143e8420387b2 0x295a117c3090652 0x8945dc40cf819e 0x3812124c1fb044e) (w 0x2de472383011622 0xdcc542800904aa 0x31142d88bd906d6 0x301c2958bdb14ee)) (q (w 0x106c59c8bd4850b 0x6b2145c52b000e 0x3f920d6c25715ae 0xe640d68a41032a) (w 0x355c2068c450602 0x6b6603828b0a56 0x6b215bcb6f1889 0x16b40048399204e))) (q (q (w 0x301c14582b70a56 0x362c47d8cee835b 0x38646a48a3d11ca 0x1f24295806f05ca) (w 0x87447f87568577 0x1ecc670892300d2 0x17fc53782771c32 0x92c71e85f90336)) (q (w 0xbbc3e482bb032a 0x10473385ad035a 0x7ac5ec839f195e 0x24025804f03d2) (w 0x74c1828c070516 0x1bc29582b71b0e 0xdcc62c8e7e8083 0x1061428041056e)))))))) (q (q (q (q (q (q (q (w 0x93c0d9819315a5 0x2de439c85fd1b66 0x104004841b04aa 0x14ac15b8d87180e) (w 0x37840e5404194ee 0x28ea027c9370dde 0x19ea0d6c4fd00d2 0x3bda0d9c06700c2)) (q (w 0xf020f4c50f0072 0x55a125c7d10142 0x2e62127c15b1eda 0x119c01981030022) (w 0x3bfc26b85791832 0xcec31c427787fe 0x2e92142c5570a72 0x1874720428b9752))) (q (q (w 0x2f8c39b42b78c3e 0x2a4423e83bb091a 0xb8e23486708577 0x58c194cef7094d) (w 0x1a6c4d4897507a6 0xcec3bf434b9ae6 0x2a421acc505094e 0x38b21ccc46708c6)) (q (w 0x3974004428b8516 0x941978a6a873f 0x1c6c6b94025980e 0x624076432f93be) (w 0x8444ff43a58136 0x35cc60b88bd12ea 0x1f74407884f104e 0x3f0c4ff43bd9b7e)))) (q (q (q (w 0x25d411c81f10382 0x15e43bd88bd182e 0x203c42788271ae6 0x3c9a1f5cdbf0fba) (w 0x1bdc3488c130382 0x3acc0d386848813 0xfaa0d3c0b70506 0x11ac53f43eb9b2e)) (q (w 0x3d0c3e1441b9c62 0x109e288895313de 0x2272235c0c108b5 0x24e40b244798a46) (w 0xbdc553447d9fe2 0x12460b7816d00b6 0x13da271c4630c6d 0x39a2272c6871336))) (q (q (w 0x1c6c04944e98902 0x33402040939ae6 0x13d60c48d7489e3 0x14161ad8bab1ca9) (w 0x1aea2a4c1371b1d 0x53c499417582ea 0x96e12d828c8abb 0xa822b8c8e9032a)) (q (w 0x99407381c503fa 0x302c2e788df20aa 0x4cc51e8455041a 0xf2c1e38309079a) (w 0x1f441fa827906ee 0x1cc449b8787008a 0x48403a87db00fa 0x40fc20b82ef0822))))) (q (q (q (q (w 0x39e2088377008a 0x1b9c10690551fcd 0x1f4403e8ce50e62 0x2a6c18f8e6d149a) (w 0xbbc1758d1d1a86 0x32b41fa8a47093a 0x10442b7830913fa 0x27fa2bac3770942)) (q (w 0x1f243e387cd1b6a 0xaa410c458980ea 0x22c3ea45b79826 0x16e6001821f1662) (w 0x1bdc4b485b702b1 0x174e6b984fd12ea 0x1f242dc85ef8f9a 0x16242648e2105d6))) (q (q (w 0x359c02d857515de 0x291c17782eb13fa 0xddc24e84a10822 0x1d42648e208aeb) (w 0xbac2f784f88b73 0x396c34644f9947a 0x11c27c858f15a2 0xc269804300b6)) (q (w 0x12842dc8575017e 0xc041778377093a 0x13e602d8588817f 0xbbc05f804305d6) (w 0x408c33487d8817f 0x16c51e86c91fd6 0x359c1bb849d0946 0xc1c67083a30356)))) (q (q (q (w 0x2fc6e48c871cda 0x10442dc857505d6 0xbbc1bb849d0942 0x132427c8042817f) (w 0xbac1bb849d017e 0xddc45a40bf85de 0x213227cc0bf008a 0x15d642788550cd2)) (q (w 0x1c671839d1559 0x48417580e705de 0x1e647284589817e 0xc1c53c85f10a5a) (w 0x338c27c80450b12 0x2fc07380070242 0x37822c4c2ef05d6 0x15d415886e50dde))) (q (q (w 0x128c03a80f50fb6 0x12c68e8a1719c2 0xc1c22085fb0466 0x1142c483c7073a) (w 0x48467184f906ee 0x39c17782eb000e 0x3a944244575817e 0x2c1401887d915b6)) (q (w 0x11042fd82330aea 0x1f441e6839d060e 0x162468e87a9078e 0x1d427c8a17149a) (w 0x48402280e719c6 0xbbc05f80f50096 0xc61bb800705d6 0x4c3e880db19b5)))))) (q (q (q (q (q (w 0x35a460187c7002e 0x34bc0cd80fb0d0a 0x1b448389ef0f92 0x13f44b4802f00b6) (w 0x8e412180f51ace 0x1f6416587b51d36 0xddc01885310fc2 0xc404f82310f9a)) (q (w 0x111417f85e0802f 0x2fe0188377000e 0x36e710817700e9 0x1274670849f03d9) (w 0x36c0ad80a11cda 0x1b46b989750f92 0x1f4466c805b008a 0x39e1bb8017017e))) (q (q (w 0x20846cf8d991091 0x7b637686e282ef 0x2840f680d502ed 0x336c04b840b08b6) (w 0xf1c1e689fd0816 0x2fc3e88cd9172a 0xbac0738377002e 0x1f3431687c6802f)) (q (w 0xf342ca87d50fc2 0x2ab43ae8075172a 0x8c42f08121008a 0x34c4177852f013e) (w 0xc41bb8007002e 0xbbc03a40178df2 0x22f200bcce1002e 0x341466d40bf81f6)))) (q (q (q (w 0x39e48883c281ab 0x35400c8e6d063a 0xddc00385e106ee 0x29f206ac1210062) (w 0x35400b417780b6 0x197c22f401785d6 0x4b45928dcb0032 0x5c01883770462)) (q (w 0x25b432f80e681ab 0x128424e8dcb0032 0xc41bb80070bc2 0x34144b640e7802e) (w 0x3cc6ee41ed9ae2 0x2ab445a8cfb13fa 0x7b424b840b00ea 0x5c177803106ee))) (q (q (w 0x3ce07380450242 0x1f5407889990d35 0x2e5403a802d031a 0x15144528a670baa) (w 0x6541368d0b051a 0xc32b865b0bbe 0x1f4464a812105de 0xbfc1e58c0f087a)) (q (w 0x3cc00b84970032 0x1141bb803101aa 0x39c55683cd01ce 0xb445a896c805b) (w 0x5c1bb80e7008a 0xb621f80ec802f 0x1ffa018c0b71831 0x388206ac82d0cee))))) (q (q (q (q (w 0x3892073c04300da 0x1b403a80e702de 0x1a7c26b40e78086 0x5c3e480ed8fa2) (w 0x10c03680e700b6 0x1b3c5268941149e 0xf345df40f386ee 0xddc24e84a30786)) (q (w 0x62a0f6c0e701e6 0x1bdc51e8af51cfa 0x10c02d84fd12d2 0x13fa0c5c01701ce) (w 0x13f44b48be1043e 0x8144f382c08463 0x13fc63b822d032e 0xe8c0c582310ae6))) (q (q (w 0x197c18e8e6d060e 0x14bc69881ed077e 0x16c00b849d013e 0xddc5238043008e) (w 0x39f40bb40478816 0x28e404f84fd12d2 0x5c1bb8047164a 0x195441040478086)) (q (w 0x3c42e489990eaa 0x350c6bf8349132a 0x1f4407980e700b6 0x1b400b800301c6) (w 0x11c00385e10086 0x25b4250843b07ea 0x136a071c377093a 0x28f402d80b71cfa)))) (q (q (q (w 0x124c3e481778f96 0x134c0c680e30ade 0x3cc073804300da 0x1c2f080170fa2) (w 0x128424e843b008e 0x25bc4d440e386ee 0x2bbc1848cd7134a 0x16c0bb89fd0ade)) (q (w 0x1f4407980e70086 0x10ec25183f5008e 0xddc25080e3093a 0x2dc26b40e3802e) (w 0x16c071883702ef 0x1f4407980e70086 0x232071c017008e 0x16c07184930612))) (q (q (w 0x5c3e880e70086 0xfd402380070bc2 0x1f241bb84a1093a 0x23ba046c04300da) (w 0x106c65d83cd116e 0x1f243e887cb01c7 0xfd424e84a3011a 0x1b407380470942)) (q (w 0xddc00b804300b6 0x1f52021c0f30faa 0x2cbc1c887c901be 0x14bc67d8c93082e) (w 0x34c42c78e131ca2 0x48402580f506ee 0x11e0218127008a 0x20843ff8cc71059))))))) (q (q (q (q (q (q (w 0x39f438687d68097 0x19f418480910fb2 0x5c1bb80030796 0x14b4021812d008a) (w 0x3bbc3e64047808e 0xa0a036c7cb0fb2 0x48403a408d8482 0x1f2206fc043024e)) (q (w 0x393a073c043024e 0x11c3d487d101ea 0x5c021804506ee 0x2200bc0e701be) (w 0x1d2a021c0171156 0x234c305846708c6 0x1d4428887190dc6 0xec42294045926e))) (q (q (w 0x37e49b8750808f 0x126a073c5950b9d 0x6ac2df40f3882e 0x172a090c3e30b5a) (w 0x24dc3e187870a6a 0x62e0c38872825b 0x1a0a0c6c1f11979 0xa641a882d5053a)) (q (w 0x81646d87d283db 0x3c5a118cd970779 0xbfe1378e690bfe 0x1baa1bbc35f19e5) (w 0x1ed474d80850532 0xabc01c82b0873b 0x1dec13e8578877b 0x1da43cb8c7c877f)))) (q (q (q (w 0x144403e8523058e 0x227414a868f06a2 0x7840e08a6c8787 0x22541e18d09156e) (w 0x2eb432843c3913a 0x14ac6ab42cf859e 0x10ee0bd88188837 0x3aa21fc17b1059)) (q (w 0xaba04dc0bd0136 0x8fc27e869105ea 0x11061eb890a81d7 0x1e8a11dc23b1d55) (w 0x1f041ff895b0732 0x1d0c39989750622 0x3cac6b943999ae6 0x3344c044938622))) (q (q (w 0x127e5d0883c819b 0x319c13283431c91 0x13e637787511826 0x24940b18abd0651) (w 0x7e41a8432992ea 0x7e669b89a90dc6 0x13fe16f8bb50c49 0xf3c1db83890dc5)) (q (w 0xfea29acd730e36 0x13e21fdc15900ca 0x15162e885cf03fa 0xee622e89af0771) (w 0xcec22ec67b094d 0x12141da83b70022 0xd2a242c1630206 0x25d40b18ef70972))))) (q (q (q (q (w 0x2b9c27e44b99ae6 0x14ac621456f9ade 0x15d60fa85a48ae7 0x345a2c4ce9b1111) (w 0x153c60545b98192 0x212482d84fc8b7f 0x5bc00e45cf9112 0x1b200ec0d308be)) (q (w 0x5b407a82ed05de 0x1b60b780d30046 0x117c71b832514a5 0x34406980030232) (w 0x345c0b6801d012a 0x14bc001806d158a 0x34c01182ed186e 0x60428d402382de))) (q (q (w 0x25401180d316ee 0x252011c16f003a 0x5bc011801d0a3e 0x8e2968b1c803b) (w 0x1b60b7851f1c41 0x7461440d3803a 0xc9683e88868303 0x1d221dc43b1091)) (q (w 0x740b78e21145a 0x3c200ec0d3069a 0x740b781810192 0x32621f8890803b) (w 0x257a069c01d0011 0x3340694181803a 0x117c4fd851e819b 0x344062816d0092)))) (q (q (q (w 0x604712816f019a 0x3345b540d382de 0x2f4c1a480f0819b 0x3140b68049194a) (w 0x34c066809502de 0x2dac069809716d6 0x33600e8b6b12be 0x2072069c1151879)) (q (w 0x27c3eb40f1822e 0x3be404d41819102 0x87c51e89fd0bba 0x5b446a805b0302) (w 0xbbc3e58009022a 0x31400e816f01e2 0x454039409b812a 0x74004801d02de))) (q (q (w 0x2eca039c095018a 0xc8c5da81cf004e 0x1cc003881108be 0x31400e809b00b2) (w 0x1c6c1dc4027812a 0x117c1848d730b9e 0xb942d885b5147a 0x9cc02d87cf0416)) (q (w 0x5b401f81490296 0x3340138095018a 0x25c0b78073022e 0x35cc38d84768137) (w 0xea41e6805b0f9e 0x5b401f80490136 0x254062816f022e 0x33404b802700e6)))))) (q (q (q (q (q (w 0x87c2ee8a3c8093 0x1a5419187d71102 0x1241838bd31222 0x16c01f8149013a) (w 0x45c177816d0f96 0x254062816f00e6 0xfe0668097004e 0x116c18e802d060d)) (q (w 0xb6062816f17a6 0x12610f85db1479 0x1f5c02485eb078d 0xe6c1d383a1128e) (w 0x1f2c016800901a6 0x9c01f80f105de 0x5bc04b8095018a 0x29ca013c0cd003a))) (q (q (w 0x34b2016c02702de 0x35d428d80591842 0x31452d8bb2807f 0x5bc28d803f01a2) (w 0x3340b7802d0a3e 0xb2c3b24027804e 0x12683388e0805b 0x2382039c0c10749)) (q (w 0x16428d409585ea 0x5bc3e68109012a 0x9c3e480cd0fa6 0x1c5c70787c8812f) (w 0x1bc3ec87cd1b8e 0xc2419983f5084a 0x32c488845f08b6 0x31cc59480970f96)))) (q (q (q (w 0x1d43e987cf00e6 0x9c066801d1852 0x760138e21079a 0x17ea039c0271c41) (w 0x26e20680978c2e 0x27661484f500e9 0x76039801d004e 0x7600e802700d9)) (q (w 0x22013c0c11811 0x964160406d97fa 0x1d4712803e80e7 0xbb4710816f0a3e) (w 0x3494186401d803a 0x1d7c78585e305f2 0x22e416584a91e42 0x1baa01fcce512e6))) (q (q (w 0x1bbc3e185b70066 0x30627e8969126e 0x89c066ca3b09f9 0x75413d82ae81a7) (w 0x2a9c0d986831db2 0xbdc148828f05ea 0x309c03d40f192d2 0x27dc25c41158af2)) (q (w 0x45e49b875112fe 0x266c229833904a1 0x35320a4c4b71d96 0x6422c814b8612) (w 0x73e64f8a8e8303 0x82e365830312b9 0x1c32128c1030af1 0xd8a12cc00f0022))))) (q (q (q (q (w 0xec2c2427385f6 0x8fc14142e58072 0xbee0e08a3285f3 0x3d6414182330bc9) (w 0x3bc4591430d8346 0xd260848b170cde 0x2a2a1a6cd011105 0xb1c6094363858e)) (q (w 0xe8626988088737 0x35cc26b8733008d 0xc2c43240478d36 0x220c450882b115e) (w 0x1a1c71a8978874b 0x3c045a943a79646 0x78433d43a99a6e 0x26a474f869a83c3))) (q (q (w 0x15e426b80330022 0xee66b9873308a2 0x114a21fc4111999 0x3354399885b0772) (w 0x11c44343b99ae6 0x3a21dcc3b910ba 0x1bf425340e986d6 0x1ccc27b83390cca)) (q (w 0x11666b989a90d36 0x12cc1e98a310a29 0x1a6c39887190c16 0x11de03e85111352) (w 0x12e61dc8e711339 0x124a2dacfa50cf5 0x4d402f81590076 0x1c6430583d31cd2)))) (q (q (q (w 0x1a6c05a88f30e62 0x13f403e85111352 0x27a201dc31119aa 0xffc42345cf8482) (w 0x232c43c45d5847e 0x2d7469981588bcb 0x35cc3a189751172 0x17c607a8a2a8bdf)) (q (w 0xd3639882950699 0x2c6217cc0b705f1 0x307c1eb83110c16 0x17ce23488711132) (w 0x35cc399871b0cea 0x17cc01d88948beb 0x35cc399871b0bea 0x118c233813c8be7))) (q (q (w 0x2ccc1888c1f07ae 0x17d623483a8827b 0x206442188450075 0x2d244cd460f8fa2) (w 0x187622c82771172 0x187e05b803b1061 0x189642e86751129 0x16d2316c7011d65)) (q (w 0x20cc25380af016a 0x230c41588a107fe 0x119c23488451d7a 0xea443f44a78fa2) (w 0x16d622c887a8753 0x187e25c861f0c49 0x22144208cdf10a9 0x19063a78cbe8c6f))))))))) (q (q (q (q (q (q (q (q (w 0x81a03bc2cb00ed 0xcc2103c82d1b26 0x371443243318602 0x15c4324653983e) (w 0xee61dc84691132 0x349a32ac2210811 0x375c10d465f8532 0xebc1be4665843a)) (q (w 0x654116466f8dc6 0x322c4a18df90c4e 0x4ec0cc41958b56 0xb0c16f82e11826) (w 0x3bdc1ac413b832a 0x20fc45081958696 0xb7e6b9897502c6 0x2f2425483291081))) (q (q (w 0x25d40ac85790cde 0xa540d442e19ae6 0x894009867f0d7e 0xd9c00a8d3e8653) (w 0xaac30287110d0a 0x23f433d434b843a 0x58c41d86ad06b6 0x2af408b8d7312ea)) (q (w 0x27dc33782df094a 0x5640328579124a 0x3eda08bcd7312ea 0x36a16fcd7312ea) (w 0xb7e16f8367829e 0x2872302c1090a1d 0x19c641f88af0596 0x2ada16fc2df0fa5)))) (q (q (q (w 0x53c42186779b16 0x2bc7bf8b5c8d1b 0x18c1e087d11636 0x2adc3a180a100ba) (w 0x1a560848d7312fe 0xb7c34685770f9a 0x3c4414e81908d1b 0x8e4356c2c70d4b)) (q (w 0x1a445858e9b0486 0x219442f84fd156e 0xb7c0a788431bfa 0x1f4430e87d48d63) (w 0x2adc050805d0782 0x1f34084853312fe 0x1aee34686b105be 0x16c5ae83531729))) (q (q (w 0x1f446728ab7131a 0x1aec3e681091cae 0x53c34685310d62 0xb7e16f87ce8d1b) (w 0x2862358c8db0fc1 0x29d2206c40d0f32 0x53429583e71426 0x1aee6608b42829b)) (q (w 0x222440482c91d35 0x2ed4364c1091066 0x2a5c35d831f0d97 0x2d0a35dc7d10946) (w 0xb1c5b046cf96c6 0x204c56d8e9b04c2 0xb242c446ed901a 0x18c05786ed0956))))) (q (q (q (q (w 0x2adc4bf86c900ba 0x5340a187d10212 0x1a3416f87cd013e 0xb0c74289188957) (w 0x2d8c10f830709be 0x13fc5b981991f6a 0x1aec367831f0956 0x5343e6809f0212)) (q (w 0x1b2a255c68d05be 0x1f6226fc7d10946 0x137c32d82c31d36 0xfa41f389fd0c36) (w 0x1f3404f81090956 0x53634682df029a 0x53416fc14f05e1 0x21244228c3a829b))) (q (q (w 0x53435887cc87cf 0x66c02d89ee829b 0x12fa255c54d0792 0x1afc119870502ca) (w 0x109c0cd81a9051a 0x77413c8299053a 0x36c0a687d289bf 0xf5c143414d829e)) (q (w 0x1626424884f0a9b 0x19da346c84310a6 0x19de3e987cd029e 0x1741e0861d0fa1) (w 0x27c42246b18142 0x2adc358897e8d77 0x1ac608483ab0a66 0xb1c364c1dd1515)))) (q (q (q (w 0x378411386950532 0x14cc27e86f712d2 0x1f7c3ed82790756 0x1f4c3e68677029a) (w 0x258c26046959f12 0x1d1c3b185251972 0x272c05a867b0d0e 0x1f7c4ad8cb719a6)) (q (w 0x13f447985330f9e 0x1d0c24683890e66 0x1f4458d83ff1ae6 0x32d2260c109003a) (w 0x57419d801108ca 0x23cc5468c191dfe 0x1d0c246838909fa 0x1b2e58d83ff1ae6))) (q (q (w 0x1f340b9817b0981 0x2aba260c7d30d2a 0x2bc4838219007a 0x89c3658153016a) (w 0x25a43a1848d0712 0x14cc27e8d731636 0x1f7c00e87d107fe 0x1f6c3e681090756)) (q (w 0x13060a686950982 0x1f4a34ac4f51851 0x13e42e844c18982 0x1e343e844f987ae) (w 0xa7416380a10782 0x18c02e897f0532 0x1f7c46f82270ba6 0x19dc0a687db0f9a)))))) (q (q (q (q (q (w 0x3c0c4c446778fa6 0x12941ed80af0e06 0x20cc752897f1172 0x25ec14c829d1076) (w 0x2c9a365c109052a 0x74c6d78d1d1b0e 0x25a410d82190336 0x222c113806909fa)) (q (w 0x53c037852b10ae 0x1f3a367c17b003a 0x42436787d9162a 0x743e8814d0f9a) (w 0x5363e986770982 0x272260c9090ced 0x53433b84c1029e 0x404194834a829b))) (q (q (w 0x135c6b9871b020a 0x88411284fd12d2 0x1f7c1a5c5350a1e 0x362c2e987d50f9e) (w 0x53c67287950f9a 0x5342bb847f0a66 0xf3c25b84888983 0x1a242398e808cef)) (q (w 0x1d92239c677052e 0x21544018ce10976 0xd2e1a588668d9f 0xa643b28edf0c99) (w 0x8841a582cb0c02 0x25a437b85b7044a 0xd2e49b87af09fa 0x219c76e865f0d1d)))) (q (q (q (w 0x193232fc06900c6 0x180414c876519ee 0x89411088910596 0x1bdc32f85b70696) (w 0x24dc3d784fd12d2 0x1bb626987c68697 0x210237ec4ff0331 0x1c463478705852a)) (q (w 0x143c67287950695 0x1c5e3c384f88697 0x15e40418603187d 0x1a2476e867b0e06) (w 0x17416387950d06 0xa741ec83db00c6 0x34c46f8ce50532 0x1ef4457472f850e))) (q (q (w 0x1a40694737914e 0x216c3abc88b0e73 0xf4c5fb8a3a8eb7 0x3fbc75284fd1352) (w 0x211442a8853029e 0x53406c84cb0fa2 0x2e023aec8490982 0x23ec51d83530e3a)) (q (w 0x53c7f7878b844e 0x21243ae884f07ae 0x18c23aec4c10a56 0x2d411282211dba) (w 0x11c318c50f0ba6 0x1f7c3c6c46900d2 0x53406c87d10eba 0x19dc4cd47998982))))) (q (q (q (q (w 0x15e403287511a46 0x11e26b8047126e 0x1a445383d70f15 0x1e8e5ed895c8f17) (w 0x1e8c3d4c78d0fa1 0x1e8e0a6852b1562 0x14ac20b8d5517a9 0x5343c587a30f52)) (q (w 0x1e643ae84c10a56 0x8a41158d288f17 0x1c5a3cccd1f09ae 0x1b721cdc6ef0736) (w 0x1f44318c0690c62 0x1d74260814d01b2 0x1e2c3ab878b111e 0x3b1419c85148e2f))) (q (q (w 0x12cc6938d2f0e4e 0x1a3c33c82990e66 0x11a41658ea51a6e 0x11fc43288670a2b) (w 0x53426580d90fa2 0x28146f840d99086 0x2a241448b351b66 0xa262958041004a)) (q (w 0x216c4328d49050d 0x1c5c42d80d910c2 0x328c4a440d98982 0x130600b83750b56) (w 0xf3467a854f0e81 0x2582265cb910086 0x132c2518c3319c2 0x13043f044cb8c02)))) (q (q (q (w 0x13043e884690996 0x1f541ba89c7013e 0x132e06c814d0fbe 0x17c602d83cd0be1) (w 0x204c6b3885117d1 0x89c06988cf00b6 0x229c429801706ea 0x3640a68717911e)) (q (w 0x16c45947278996 0x1d0642780d3050e 0x3b4a2f8c5f110a1 0x89c14385d3079a) (w 0x1c9c1ba87410fb6 0x1c9e0a680d90996 0x359c4288be91011 0x34c46f805b0592))) (q (q (w 0x132c39388491116 0x53406c801706ea 0x328c5d386708997 0x30cc6528b9101ea) (w 0x1f4405b847d1026 0x20fc447809f047e 0xdd44e384cb10a6 0x20ba23ec0d9029a)) (q (w 0x25b45c84727852a 0xb2c38247419946 0x11a44b087048eaf 0x17c424e47578eae) (w 0x11a42518b910086 0x27c3a087d10eae 0xdd44e384cb0e4e 0x25ec23e80d9029a))))))) (q (q (q (q (q (q (w 0x37c6e2447d8996 0x37e251809f0fa2 0x2e441e682870395 0x11f438b892901be) (w 0x4940a680d90996 0x370206cc14d01b2 0x131c2b18ce107da 0x37e52684c30992)) (q (w 0x3d4092c50f0f9d 0x2dd2143c0df093a 0x1f3c0348d730e36 0x534143835301be) (w 0x1ce442740df81b2 0xfb606f82879086 0x37c0348a3d0ba5 0x1cda06fc7cf07da))) (q (q (w 0x2f042a343ed8c8a 0x14ac2638ab10a2e 0x64c723447d8512 0x29ac6018e3d036a) (w 0x2b14004836f0362 0x6d62958e5d0512 0x29ec20883350835 0x271c4dc42898a56)) (q (w 0x29344a08cb0866b 0x22ac19a85708987 0x33d447380191722 0xdd426180430362) (w 0x33b405b85d88033 0xfa468a80190f96 0x12741f2832d01ea 0x1f442618b910086)))) (q (q (q (w 0x36406f8375013e 0xb2c65940d9829a 0xcd6619804281bf 0x2b0a1f2c90901b1) (w 0x15c603a84cb82de 0x17c606c83e5029e 0xfc4549819b0289 0x1f843d5851912a6)) (q (w 0xd9c0b787cf0fb6 0x30440a780750992 0xf940a680d9003a 0x17643e641458be2) (w 0x12743e580f5016e 0x1f440a283750032 0x53c03a84c9003a 0x660a680d907ca))) (q (q (w 0xd9c7c4847d0369 0xf9403a84c91bbe 0x640a6814f01b2 0x2e442088132828b) (w 0x132400c814511ce 0x5340a783e500ea 0x2f1c422401981b2 0x212436789a912da)) (q (w 0x366251853110a6 0x174c1a880691d2d 0x158c2a385dd043e 0x516298896d178e) (w 0x1d9443380691b45 0x13f44ba86911fce 0x33840dac14f1ae6 0x53406c814507cb))))) (q (q (q (q (w 0x1e9a06cc4a30032 0x214c424884f07ae 0x307c40441459086 0x53c28780fb1b2e) (w 0x365474b81f887e3 0x1d441f8885b100a 0x3640a2814f126e 0x1d9442040d98946)) (q (w 0x3d1c07d8a1d0ce2 0x21220a2c4fd0d22 0x27ba0fcc8531b8a 0xfc643288a100d2) (w 0x37144448e5313dd 0x1d444b481f907e2 0x1f440cd893709fa 0x14c40a78bc71806))) (q (q (w 0x2f7445f41f98032 0x229a191c3230886 0x222a1f8cdc50ca6 0x22244478891177a) (w 0x1ebc19187d107e2 0x2242191c9370ea2 0x1a4c60f888f177a 0x1d443d78fc70396)) (q (w 0x30cc0fc8323126e 0x640a680d909a6 0xb444840d98946 0x5041c8817b09a6) (w 0x53c25180d90876 0x8845fd402d829a 0xd440d88009044a 0x28405780b5051a)))) (q (q (q (w 0x157412e8a270586 0x10f43e885df0cb6 0x3660a6840b0826 0x2a5406c8bed1859) (w 0x64298814d19f2 0x7e619489ee81b3 0x143c03481050202 0x25a429990030696)) (q (w 0x3ec74d432389fa 0x157419188891012 0x6d41a886911fce 0x1f3406c8ce109fa) (w 0x640a6847f029e 0x30b20dac5c3005a 0x2dcc37e8303178e 0x3602191c53119f2))) (q (q (w 0x41408089070376 0x143c03486dd13de 0x25a413c85330696 0x4c26b41bb89fa) (w 0x197c76e84270697 0x1abc45e8d270486 0x774165868f0532 0x1f7c0dd885f10ce)) (q (w 0x6d419185c308fe 0x53401685311576 0x266c74041b58032 0x6d60da87cc8377) (w 0x20fc409823f02c9 0x278454a43f190a6 0xa5468d440b99f2 0xfc467086cf028a)))))) (q (q (q (q (q (w 0x102a0a2c4fd0d22 0x27fa205c531178e 0x3f1c6768f470762 0x1f447528469041a) (w 0x33e454a83f50816 0x5344bd83f1028a 0x35cc3998975005a 0x640da84fd0d22)) (q (w 0x8fc16587b4828b 0x1a4c429883f115e 0xca21d8c1b50032 0x27bc28781050202) (w 0x13f44b480690dba 0x1a4c1d887270e22 0x534299840b1f8e 0xca600c81b5005a))) (q (q (w 0xd440cc821f07dd 0x10f427f865b0586 0x2dcc54a8c2d0606 0x1e34494430399f2) (w 0xc0c7e383b119da 0x6d40a283290fa2 0xb60168019029a 0x89c1cd88d10431)) (q (w 0x223c45389f900d2 0x210a0a2c86510a6 0x7e444e41b58b12 0x174c0828101044e) (w 0x14cc034850f0dba 0x21820fcc4fd12d2 0x7e60fc83038e5e 0x222c194ce5301a5)))) (q (q (q (w 0x53c0a281b503f2 0xb601680190a66 0xb20a2c4b31711 0x3a02016c14f1c42) (w 0x19dc55e870308e2 0x27ac05a84d6836b 0x92469785831e22 0x3aa436081a883f3)) (q (w 0x28ec1cdc0631e22 0xa7414c81f906a2 0x14cc3228d3506a6 0x7e603c827912d2) (w 0x18e414e83411719 0x7e442a86010966 0x33c251838d0fa2 0x1aec00489a90d36))) (q (q (w 0x5c2998849109a 0x24dc3d284fd0b86 0x220fcc5311606 0x33e5818017019e) (w 0xe6e2e9839b06a1 0x28405a83f909bd 0xc24624899d041a 0x14cc32287d90956)) (q (w 0x1a444b4853108fe 0xec66b9873309fa 0x18e432683411711 0xb2c300868f0966) (w 0x24dc3d787a51146 0x1af421343ef871a 0x77414e82990736 0x31244ce80b50817))))) (q (q (q (q (w 0xec41f784ab0612 0x3a946e283cd071a 0x25a42e1853308d2 0x1ccc49b875109fa) (w 0x1ddc0fc82791ae6 0x33c3e887df19ca 0x53400c8531005a 0x33e3ef8f870faa)) (q (w 0x99442989f906c5 0xc241fc820c83f3 0xf341ed83c90e96 0x3a946e284691342) (w 0x35cc39989370ea2 0xec436488888763 0x174c16382c900b6 0x9940fc87cd0f7a))) (q (q (w 0x9e43ed822711be 0x1f440a6847f0a66 0x33c47584fd12d2 0x3e2400c8531005a) (w 0x33e05a8edc805b 0xb60a78e210059 0x5c20b8a811551 0x283c62e837083f3)) (q (w 0x1f8a1d8c41716d2 0x3ec14f8a770196 0x1f7c016814d0a1e 0x3a5c74d43ef8f9a) (w 0xfbc42f8d9507f3 0xec43e68019029e 0x1ea4016814d0032 0x1f543e787df0f9a)))) (q (q (q (w 0x1a47b4890a8763 0x104e113891887df 0xec2194c14f0651 0x56a1d8c14f1c42) (w 0x29dc3e8443d8166 0xec61d882de88fb 0x12ae2bc80f51aa1 0x9e4299840b0fb1)) (q (w 0x2d405784fd12d2 0x643e684690956 0x1f540a681f90fa2 0xb601687df0762) (w 0x89c14e82990735 0x7e627e8969113a 0x12aa016c50b0059 0x27c3e884690d3e))) (q (q (w 0xb41d887df029a 0xb63ef802d1252 0xb21cdc4690955 0x15e2016c14f1c42) (w 0x5421d8c4d71e3e 0x1b720a8c3b10166 0x1a3c6978685014a 0xc8c3fd88af052e)) (q (w 0x40440984c918e6 0x219428780fb020a 0xec62988abb10a6 0x534263832301b1) (w 0x642988abb005a 0x128c26483e481b3 0xc8e0a68019005a 0x3a4a1f2c9650a2d)))))))) (q (q (q (q (q (q (w 0xf3470d84d70896 0x35cc38d814f0a2e 0x31cc07d88148897 0x51c42a87fd0a1e) (w 0x112c31c829f0c02 0x2c042a789370f4a 0x309419183e50fa2 0xb429883b101b2)) (q (w 0x229a06cc14d0032 0x56a191c8650e72 0x25d41d8c14f1b16 0xcbc3e743e59ae6) (w 0x145c1e6845f0612 0x112e1f280a1098e 0x137e0ac8f9f0b6d 0xa641d880b51b16))) (q (q (w 0x1bbc0a7844b0fa2 0x25a46b98975126e 0x364143832309fa 0x15e21d8c14d005a) (w 0x35cc4ba815b0cbe 0x13fe3de88668897 0x142e0a78e6500d2 0x2274205801313dd)) (q (w 0x5642db8101044e 0xa1c1d8844b0a16 0x25d44b480d90646 0x24dc6b984fd0dde) (w 0x4e00c82790a66 0x6426387ad1bed 0x3660a68013005a 0xa1c51e8d8b0ba5)))) (q (q (q (w 0x37da06cc0d9029e 0xec66128499149a 0x8847f582cb0811 0x142c2e982271af6) (w 0x36427e83b1050e 0x4c13c802d0032 0x389403a4013829a 0xb40a6814f01b3)) (q (w 0x532009c01302de 0xec6009802d1a1e 0x165460d83cd0285 0x131c46f82c30cba) (w 0xec43ed89370f0e 0x4c00c814d005a 0xec661289b88287 0xb400980190286))) (q (q (w 0x50c5304013829a 0x1f62009c0130fb6 0x14741e68c1b20a2 0xd9c3ed862b0992) (w 0x24dc3c3816f1e36 0x53401680190026 0x1a3c16586548027 0x53c00982f08033)) (q (w 0x210c72588488027 0x143c1fc402d908e 0x21e47438b5c8287 0x22240ba880c829b) (w 0x2c84016814310fa 0x3e3a016cd730e86 0x23c28288fd0016 0x3c744fb835b02c6))))) (q (q (q (q (w 0x214c424884d105e 0x24dc3a888471086 0x217a0bacd7312ea 0x35cc4ba887d1e82) (w 0x42c6ff825a87f3 0x1437480291aee 0xa622f845b0116 0xa443c8cb710b5)) (q (w 0x35cc3a1845b07ea 0x25d41fc893d0142 0xa6297828b1ae6 0x53c25c88c11d79) (w 0x1172045cd7312ea 0x2adc27b805d0672 0x1a6c4d48d730e66 0x21ec01d88588217))) (q (q (w 0x25d40a784a70216 0x2bc05a8d730e86 0x22e00987d10116 0xfe404585e50299) (w 0xa2c3e88d730e86 0x4c01480130a5e 0x20c475381168053 0x5d40148835106e)) (q (w 0x33943a18777005a 0x4c297828b1ae6 0x156a014c5c30c8a 0x2fa016c0130a5e) (w 0x128c0e8408b8592 0xb9403f849d0176 0xe0436e850f01ea 0x183c001800b088a)))) (q (q (q (w 0x20bc4258f1d011e 0x210c4298849109a 0xbcc1ce40bf829e 0x2034409822113de) (w 0x270c07d81050ba6 0x4c0a7850f00d2 0x50a085c4fd12d2 0x42c0a7885f1b2a)) (q (w 0x33e401680bf0217 0x349a08bc0130052 0x23c33d88a104d6 0xe0469f8003002a) (w 0x4042e9849d06a6 0x143c03480f5020a 0x50e6b9871b0dba 0x7742918a111d55))) (q (q (w 0x1e5c0a1885f10ba 0x50e54a83f500fa 0x9ac4f781a509bd 0x50c44488871ca6) (w 0x45c2698a9507ea 0x25d449b86ef029e 0x2fc27e89691ae6 0x4c0148cf9005a)) (q (w 0xa741558988822f 0x195c16185951d56 0x90c11c85ff0cb6 0x2a541fa85ed0bce) (w 0x20ec6e9810b09a6 0x2fc08b8839107e 0x33e4016807d0f2e 0xa634b80130052)))))) (q (q (w 0x2db205fccd90399 0x342c2857f11fa 0x11ea085c97f156e 0x129c4d18343088a) (w 0xc2434d84290a72 0xf1c1e583cd13fa 0x1ddc085835306c2 0x344ba87430ece)) (w 0x1f467288b900b6 0x2adc4bf8d730a46 0x220c44c88a10212 0x45e2e18013029e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(9,136354945515551),(11,14698537099),(12,130870832172744832287326240),(13,136903090692231),(14,1761313),(15,118211393142935),(16,8707921659766699933834),(17,76171477274750968814780530),(18,1058472920454586482),(19,118207768846450),(20,5132063720829403866845219733635103),(21,4169432588351825379360),(22,76473708761182570533511199),(24,391858252256043039),(29,284757342454557254828966543391),(31,37782510941178462122278938),(32,1058472920454709362),(33,1058466873409659014),(34,20605001551253254401820074633257541660),(35,309514329482560009116032688150),(36,65892287042749350055206967),(37,76170591488721168286089246),(38,113260301074454),(39,1117024661197520928),(40,1139547611097325646),(41,1085496717980836020),(42,72845898136035275971076235),(43,282281462117727569246406565910),(44,995415378846400626),(53,2877827193384122531846),(54,71032472544623990144024690),(55,1058472921126355058),(57,465521978768795551508016021619),(58,10604478497),(59,37783359595007339110293536),(61,50583642456090),(62,420),(69,32438411845661),(70,11437499269896189689875),(71,1035928528602734689),(72,8338914727845095194738),(73,27506272508047993652527118),(74,517946396431884314),(75,1121513419297931378),(76,1711504755987808315),(77,1121514519010885746),(78,123708950954017),(79,15503909071),(93,25993897478173524536410118),(95,76473450407675353091375306),(96,2089234281818564469141735863443474),(99,968389382498607239),(100,1135030262003892257),(102,26390426804238),(103,14351958734951286005783),(104,10470228001),(105,62124554706958),(106,96723363439837994205577246),(108,1013430323420315681),(109,132501754617887),(110,13577312604388663763017),(111,14020088512500852293691),(112,12987070831177098764368),(113,2620635682577669083426277507141292302430101518),(115,1657454962584191024),(116,75264672234066509316030578),(117,517946396431958049),(118,963870377963151374),(119,139104932995279),(120,130877804884378707606904850),(121,990912328974418034),(124,123623216985036756825120782),(127,32038784983802034270830602),(133,492749472607348385690430829725642760912927),(134,4243160996958571937803),(135,17530531315172179787726854),(137,282277532887434866873424109578),(138,7932514332890752081946),(139,185597648379633143121542401222806937977492636837347359),(141,83566574952471),(143,8671010155020405497970),(144,1085496716705767610),(146,113251845398554),(148,1080990366620844071),(149,986399381619105906),(150,4169450606049607680042),(151,4766908538978287230469930816168050),(152,8486515702034012422344),(153,123709286916303),(154,34759827421229969580310534),(156,8855364983771751915550),(157,6490997545790706143305672766152736),(158,479173070185680136428511368532915827367968),(159,136355548889143),(160,1117015863494377505),(162,2535578531972398459317551496757297),(163,9298276019114752237646),(164,8276094731445308140653526317793302),(165,1612425569151803430),(168,123615579906902095955222538),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(175,76171182131347190535807111),(176,136354072313911),(177,10551947481160811274251),(178,1414162721943052317),(179,8670956117324985540767),(180,136896915849266),(181,1013430326641557661),(184,69521278119894782356971552),(187,391843406298734606),(188,4169401059855831392281),(190,7018337715373481954060030612308060),(192,108208048302445747965321254),(197,1085491219952558233),(198,34456378337087414027485202),(199,111234457600773039487164461),(200,222104838832168),(202,17780392067639157296429785479467163658),(211,51509958133631061579194132508788801546),(213,1062978718636040331),(214,43433930784799),(215,1121520566324584562),(217,213860313350159),(218,123323420671536547729367072),(219,995415928602189974),(221,1010265462141119307110360383520),(222,196819494387753),(223,891425031574052344718489616454),(227,69520835506141546326319119),(229,136355549462640),(231,20771337609745171374369273957776424987),(240,14352048806944638648326),(242,9187519004478375624876),(244,117570950790807954502443031),(246,1747465383017054240),(251,563013731606028348),(252,39881586257008260482676762767654117394),(256,71946777681972486200700469567958466566),(257,517249969341432040698140380590894528208968),(258,981853442203189279),(259,5111721883150107646282532538023966),(260,9187564043225106022514),(261,75264155653179249926963314),(262,1540279456911474758),(273,1819516375354712104),(279,8523328116583991533599),(280,1080966175754780784),(285,37480943641132247355310118),(292,558506282278354993),(293,127007485247511),(294,102816485367922),(295,14943150779228091572246),(296,409845160357314579),(297,100617327632498),(298,1017931725836279922),(300,517972787932028935),(307,139104395567159),(308,15089999664377422553128),(309,517972786523103285),(311,13872496542763753201752),(313,12175256455500754657290),(314,138548666662967),(315,2332729673507765141262236626706454),(322,113652235457531251960594505),(323,8855364999162297057311),(324,71032915284526946693070962),(325,9335137998015014060238),(336,4427461800660425834520),(342,130880534912427423506317335),(347,9150643533480057020530),(349,258938448241298791826545500775206501218662569782427654),(359,114859537981668596111482906),(367,12483739679),(368,3858371965182265778337327209261927597938565146),(369,12987052816778589241376),(371,16108036176),(372,1585320401323098144),(380,93695994163116321102151711),(381,20267221033),(383,62480652945560966867165760774480781391),(385,4868288372746835709792133247664159),(389,37783175096029308653264927),(390,886458763679773548575596142614),(401,9150666037728257507359),(402,1035951070201561121),(404,8265069148673967128607),(407,43985767284767),(408,963883583713894534),(410,8670956116774759932038),(420,57494911814652729381826400448558653462),(421,175657979733983239),(422,1042420474522404676952757035030),(423,7708226811039945298484965820497992),(424,4026925088),(428,117269752542751101043810383),(433,747746613587538378143910199338),(434,1032479775902164654429017956383),(435,16173506591),(440,8634067138824708964486),(443,13355924648407215857675),(446,1558296054712582170),(451,32039854998553744164143110),(456,123155906789409),(458,65893320177534707198853134),(460,284757342454570765627848646662),(461,66193153172863779785138198),(463,8338914710249687531634),(464,9335061429124296605724),(466,5111781309109910651151394085429335),(467,32702370422052108271164855555639993704510256136198),(468,39881261738457322508150149482696409119),(472,76171219020334487509360847),(474,1504246261309063238),(475,1504246261309063182),(476,337598327834219589059138279401768351948822),(477,1504245711217672206),(478,1414163272303001611),(479,2213875031461878554650),(480,127008023109782),(481,21925134060230659347520825251581982248843505516550),(490,1837530776011939919),(494,3542153209056389070920),(496,37783138157505163081015310),(498,113251845398550),(499,7140022266452615480466820164960288),(501,72542412077327681185513490),(502,9150665993198036803616),(503,72543629796591288629592095),(504,777501304935043455967577399327),(505,12987642858157554401312),(509,57494911871598273567982749339076517914),(510,4612231017211802509372),(515,12470512453119216607250),(518,1139528917520408690),(519,986406528176250994),(520,120410819158130),(521,4169234409074412748826),(522,117112149532786),(523,120410953375858),(525,71032915243979706371031154),(526,120410684416114),(527,69521278363136448215449715),(529,963886882650996851),(530,981901281160478835),(531,32340942624702301068320786),(535,921139219441970303187357696050),(538,8855450580209534304416),(540,4169401056007138213937),(541,1008908581716049953),(542,10551785325735635435527),(543,1121520566727778418),(544,542281209981927381692559122446),(545,9298240000217968279584),(551,1558296054712647754),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(556,284757040223115862520848039968),(560,16644489368),(565,118211594100883),(567,12618117929806504124441),(569,871547570167794829552848732185),(571,2535583480105187805648709883576352),(572,8855491060922825105507),(573,36271058496239748084465688),(574,120406590505046),(577,13651540942794041221170),(578,454664764074847113837390175494599036100635),(580,1585320401323032608),(581,1585320401323098192),(582,1558295504352788506),(583,122103721638081965563494414),(584,1072104134504741746658267897874),(585,463918595677175822),(586,129204025663563),(591,8855274924974552252467),(597,66192267688615845080326166),(600,940939013525403961419945697309),(602,1010265461108056599134906605597),(606,32946770778245046251094044),(608,9335137998014544208058),(609,8523409193480704614602),(613,139103321694241),(618,9335174025712856998109),(619,17594266599438),(621,1771058585456223633422),(623,6491118875392635957800618090938374),(624,68722698223645),(625,4132543603804100812876),(626,56826829537097447402572292786294439942),(627,10551803340134145040406),(628,846782120142559458392667709515),(631,9187518997333362139250),(632,8671010164365583343730),(633,4612231017761558331496),(634,123708950945945),(635,12618090910408166268998),(636,68462706006797076615730139077420613664),(637,129758143275051),(638,432),(639,9298086816800494280736),(640,1067473522573025395),(642,7383693401798483610300884095459404),(643,1117024664419754081),(646,8892366595152122929266),(647,43432857034778),(648,424),(649,9298240006267967348906),(650,2535600816403930797758962309791775),(661,129208120270962),(663,15436898419),(664,15705333875),(666,436892599731879950),(673,1121528263040491673),(674,560846487607681651636061303842872865718304),(676,981886975428763675),(678,544997683829006368),(694,4685796232327918672635962653196402),(695,69521499588894111855689750),(696,139103321702433),(697,8671014676762847412338),(698,33853944816841031007166504),(700,17594266632214),(701,940939013525403965817992208413),(706,58830449360938),(712,1062978719843696715),(722,33853944816841031007174696),(730,4665493985457393509916897540948000),(731,96725207668329622987300878),(732,118211392774279),(733,16711999689),(734,1058466873409724530),(735,128100688592944),(738,1085485721589457035),(739,20771641892937597656682705808196436000),(740,963870386419859479),(741,1657386792527921200),(742,1657386792527921232),(743,284742833684348255816680292358),(744,1657386792259289136),(745,265738768441663502),(746,65893319875754501448589363),(752,8080637785666051260531),(753,37783175028475312430604314),(754,8265123232001669980187),(757,78621994049584),(759,156547503022194906266844678020992598163462),(761,263420327038105797349539695168114038386211460779081759),(762,36574249231378683204468767),(763,134155586912370),(764,134155586650226),(765,134154512908402),(766,124258908258418),(770,409871000759697439),(773,1504253408134668358),(775,337597330710398676098632265746109478420512),(776,931043344219167655751412547668),(777,1666466566462398514),(778,139104933027954),(779,136905641074802),(780,63145794036039231774377764022437511220),(781,139104664330354),(782,19109721485375612037220242445979303946),(783,2676402520823804549384600295711803846171033631),(786,72544035606949261717733408),(787,9150688572223633391731),(788,7018337715373481954044637315301468),(790,4316916457403008253991),(792,4464503922439961706527),(793,16711917781),(795,5801393134317497750423480742182943),(798,626472923849592661209804882034),(800,470998320466051795553780915749505871372314),(804,37783175023969513712836634),(805,1711436585663037532),(806,1711436585663037500),(807,1711436585662906428),(808,1711436585126035516),(810,1072090530620873365907384385568),(816,1139544861982818365),(817,9187537018878160076914),(818,11142914413086481104910),(819,563016481593196636),(820,4612194984015327363104),(821,563013732344275036),(822,68726725247035),(823,856683827031219585549185794063),(825,827016490278240978391219650574),(826,508960090113040416),(827,12987070831176561827872),(828,4612231007314788188192),(829,213856219643910),(830,8486466158039661658246),(831,216055242899462),(832,218254266155014),(833,213308745809960),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,74962256262181968127934496),(839,68723436552224),(840,3547451),(841,136355146809450),(842,1013423726216323105),(843,2031671),(844,3186971),(845,53332220182560),(846,3318043),(848,86744006640063546397007898),(849,37480722275687667310362664),(850,4464346277209671090191),(854,36572256811860492497862671),(855,68723436568618),(856,571990864304198780211976994847),(857,8633787858466026315806),(858,220455571390504),(859,563003285641232413),(860,3187043),(865,3186987),(867,3350827),(868,747748126257445910474561814572),(869,337598992448158062511399517691664534863903),(870,56628540162062),(872,4169432579003291844622),(873,34456378341592113233592338),(876,3350835),(878,43432857034774),(880,3547447),(881,53332488618016),(882,3383611),(883,3416379),(885,3800263490556664102922),(886,139103053766684),(890,15790683175510759129103),(891,3547457),(892,16106618912),(893,195168951697480),(895,218258695880776),(896,222656742391880),(897,224306009833544),(898,138550679928953),(900,3318087),(902,517972787932479526),(904,9297978734806208741408),(906,63779392733266),(908,3481935),(909,3514703),(911,1139543212648112304),(913,3285329),(917,1441249195926708256),(918,138553095626845),(919,36574249303439573898231839),(920,3449175),(921,3514711),(924,62127708831775),(925,3318105),(926,9298240005718076661856),(927,623994324019996184319509495980),(928,9335137998014544208072),(929,3514715),(930,544999334170386520),(932,20771520163811004558456401839370944518),(933,37480131907821365445066780),(935,10551929453568162258970),(937,563013732679770189),(938,542278793642921171429886263318),(940,3285347),(941,8855446074953256140831),(943,563003285842886688),(946,563016481593065532),(947,3449191),(948,3481959),(951,76473708761179823164465352),(954,3383659),(955,3416427),(956,3481963),(957,32989308665882),(959,481935193277063238),(962,396364600662482975),(964,544988887132012576),(967,1932094823784398922),(968,1040445317067300887),(969,8486488680436583743688),(970,3416435),(971,3449203),(972,34155069255419537026965526),(973,1824024375511933004),(979,544988887400448032),(982,8634067138824910782578),(984,9150287688078612226075),(986,58827899101234),(987,981870487184031777),(988,76171514199766513923932342),(990,68727060520992),(991,517972787932512298),(992,4243215057748501389391),(993,3221569574),(1010,17833279332955296104652806),(1020,1058466322847948881),(1027,856720400505552597449374777372),(1044,1135033560404377661),(1049,29319845736439718850330655),(1067,1008919576832491553),(1073,1135020366264647741),(1076,8043744286519219970071),(1078,871584749544235018415329902624),(1079,118211393020039),(1080,9150666047630171045977),(1081,132506252435616),(1082,9298212975317508284491),(1083,9298276029016866521177),(1088,56628540211214),(1094,70730646958599258543751206),(1099,102264782921786),(1103,31133049948876931300982798),(1106,1058470171944542394),(1110,515045622238861879591110434838),(1112,1139531115805499549),(1115,3383583),(1116,436899196801646618),(1117,9150621011627119288416),(1118,32989308600346),(1120,10551947470165694996502),(1121,708176663915671796788658708502),(1122,34456378341592113233592343),(1123,2941215),(1124,7018293141067373108565363972071506),(1126,1058473471284658290),(1127,53330273763357),(1132,2892063),(1133,562999985160060959),(1134,136351656951838),(1135,7583793184),(1136,517946946456313882),(1137,307045703955184262902547415072),(1142,118211460325511),(1145,3547423),(1147,37480722275684918531293224),(1148,1360143716006101034),(1150,409868250168680467),(1152,508966138500579360),(1153,10551947470165694996494),(1154,136351925338170),(1155,1360145915297792014),(1156,15032655903),(1157,542281209391555010140188172302),(1158,86867525984283),(1159,842271545871089778),(1161,8892366588004559020166),(1162,1549697656571709014030),(1163,139104596893867),(1165,1139543212648366288),(1166,27506272503542194532073478),(1167,132506252337312),(1168,1139547611097276530),(1170,3514721),(1172,123157517115488),(1173,9335043406478376927403),(1174,12987070831177165439005),(1175,104580015910998316176105495),(1176,707150362641645626),(1178,1008908581581832225),(1179,413),(1181,8264992611671437213754),(1183,3099395317540793450536),(1185,1139543212648005808),(1189,139103322218696),(1190,1058466873409265803),(1191,120410953269362),(1192,1032479775976032704315389599826),(1193,3481903),(1194,12175256457150223441930),(1195,9335174030111171895410),(1196,64985297241889629805297678),(1197,856757880895007686586643243027),(1198,8523382168583935721586),(1204,3547439),(1205,164380478373928),(1206,139103053766856),(1207,9150593984536427307062),(1208,29319698144468883111936022),(1209,3416445),(1210,3514655),(1211,128105185640615),(1213,136354475720800),(1214,16980582514),(1215,409860003831472150),(1218,1139547610090455154),(1219,1062978720179241074),(1220,2170366398229017461856369264246802),(1221,34155733468823776454246414),(1222,3416411),(1223,22669388493836525815160855),(1224,826978101976098343806891646990),(1225,1288072926284996630),(1226,139104932921458),(1227,2914918868503589281814),(1229,1837521980254511180),(1232,15200626076826045120544),(1234,26297162157928485549760526),(1235,1035930179346415677),(1236,53332488683552),(1237,1139547611097473245),(1238,13208413754460270542886),(1239,8855419053355559501905),(1240,8486340029207381065789),(1241,1053962165612404779),(1242,8634112177563386011744),(1243,8265123215508995563547),(1245,136902889504882),(1246,118211795673235),(1247,123709823377561),(1248,626472924366164548418509701288),(1249,8486340030308973068315),(1250,3481969),(1252,1135030266030686301),(1257,846816880043695580120248672326),(1260,63779392602162),(1261,1035947773277192231),(1262,113808983597131),(1263,1504246261309030431),(1265,113812741693455),(1268,1918659564040838266886),(1269,3947837442596651810822),(1270,11585690271164783878194),(1271,1360145915297710094),(1272,136355146186807),(1273,503678055741790088286143465109240276279323),(1274,13651153631026661179442),(1275,12986944727088460570656),(1276,1117021362931564587),(1278,132505379938511),(1279,10551803340134145040398),(1280,1612345298024710199),(1283,1058466322848465038),(1284,8671005666816961405067),(1285,986406529451647123),(1286,1139543212648317098),(1289,9335137998015013822650),(1290,111830102944390724457275474),(1291,1139531116342493384),(1293,1999030),(1294,11585073225236054728730),(1297,1085481323139809415),(1300,111230510555992018222112829),(1301,29319698112917294823981070),(1303,9298172442926029996188),(1306,123709756661920),(1307,132506252443855),(1308,1058466323049865370),(1309,1950085029078229006),(1310,1966129),(1311,14020088508102268911676),(1313,16711852146),(1314,118211393167510),(1315,986406529451376754),(1316,1657393389933256784),(1317,968390482010407062),(1318,123709890977992),(1320,2332690047940347501533734184763398),(1324,1967619063543171568573044056276998),(1326,264950301456979708518854885394),(1330,2039913),(1331,9335151511563212128460),(1332,1657386792259289121),(1333,1058472919313989746),(1334,1196798353319429846262175928238086),(1336,503638508511097502809358146676074482122792),(1337,15101173920),(1339,120410952876146),(1341,1017933926604423282),(1343,1058466322915647686),(1345,120410617782426),(1347,139103322112200),(1348,1017933926738837618),(1350,1288072926217846806),(1351,563003285842837578),(1352,27506161805062804009533446),(1358,157783609909262),(1359,13356005721448725102666),(1360,9187559539076192723097),(1361,2029340028483095576582),(1362,34760565164878382554742790),(1365,114362498138127),(1368,1139539913509396685),(1369,1139539913509298381),(1370,13577366650333038239821),(1371,409860003831472142),(1374,12987052816778052313120),(1377,139103321718941),(1378,1058470170803519626),(1379,129206643695786),(1380,9298276025712023183453),(1381,4612231016110881308731),(1388,1058459725509836934),(1389,58827831918618),(1390,114363102478471),(1391,968389382498762887),(1392,940872212183331222551353810993),(1393,936862531476611143),(1396,1035946125889749192),(1397,1008926173902356513),(1398,1657386792527863887),(1401,13208413754460270772294),(1402,96723363809133163582980128),(1403,16711999657),(1404,1121523315976364201),(1405,1121520564311597170),(1407,71032952232058840738758770),(1412,1139547610761887858),(1413,11585037213481465954335),(1414,8671005660219488985293),(1415,71032878418060948539039944),(1421,517964540790104090),(1422,9298276030116244635762),(1423,36272091640008665385730100),(1424,981886983817388059),(1426,986403780672577675),(1430,1139540463198052466),(1432,9187564032779678744752),(1433,100949475365906288218857546),(1437,1121528814205984976),(1438,76473708761179823500034248),(1439,124259109585010),(1440,1139547609620979900),(1442,9298244509318241714380),(1443,15101296673),(1445,123623216985036756824997898),(1446,224858516987944),(1447,708169410360627974136431861792),(1448,26297235985448724523532298),(1451,1504317188130594886),(1452,4206335084793312657414),(1454,12765664862997775466522),(1455,36574212144214308915871762),(1458,9150638968851158327395),(1459,1013430327111688306),(1463,118211795402866),(1464,4243233078744013463607),(1467,8302003222002040750194),(1469,9298240006267967611082),(1471,14428987415),(1474,1139534415481421978),(1475,111834161457776018038775858),(1477,7707625169460437423097580949741640),(1479,8117553795113699328138),(1480,1058466873409667279),(1481,37783101318056363772248104),(1483,936862535234707471),(1485,76473745650166570851860680),(1487,9335174027361318961352),(1489,103367400792108542871592982),(1495,9187577559522016379086),(1496,25994783138088232987738118),(1497,118211594150041),(1499,69953138594112420575669741950050074664),(1500,37480832969660159670714408),(1501,9150670557827942645841),(1505,981902930495455347),(1509,1121523315976626377),(1511,132506990485703),(1514,76171477279255118197964914),(1515,5132063720829772909830683879964879),(1517,1139534964968824946),(1518,118210789040281),(1519,1139534962686836850),(1525,1085496717980950733),(1527,61147003124512628533347499552801423432),(1528,1630361895557636173),(1529,198465338834984),(1532,119858982232154),(1535,139104932995150),(1537,127008761258150),(1541,62129386946608),(1542,118207768879242),(1543,8117553798412569755763),(1545,175925887369248),(1546,1845914700889494800027447644577810),(1548,47834259308566),(1550,76170370343981555338436634),(1551,12987016787981905813536),(1553,1040451375120064627),(1556,10604445729),(1557,120960977158219),(1558,579422437386274564424498511987),(1559,139100906021032),(1561,121510733349021),(1562,16712007797),(1564,132506251952285),(1568,297137346941367964621597106216),(1569,1044962122311057576),(1571,1058466323184050376),(1572,12618090908207934595091),(1573,1085496717980852429),(1574,1121523315976560841),(1575,127008022913159),(1576,4611951757196500664346),(1577,16712081639),(1578,16712081609),(1580,16711590002),(1581,1139539913106604205),(1583,1441220604195110944),(1584,284744042610167870445854998534),(1585,100616455241779),(1586,16711819465),(1587,12987016787981637378080),(1589,9335174029561348718773),(1590,13577871057889954422845),(1591,1612416766616059942),(1593,132506251927705),(1594,1139539913106366621),(1595,16712081577),(1597,15101173963),(1598,61484056214735868180431193447038640172),(1601,139104597278893),(1602,130306826453197),(1604,4612203994514123972650),(1606,76473745654662473360932978),(1607,9187537021627811831922),(1608,195166803951656),(1610,9335038907277064642675),(1612,16980582613),(1613,1842071214915747880),(1614,9298276029012705771609),(1616,1139547611365736648),(1617,9335137998014544224463),(1619,13651153627726985224245),(1620,9335137993614417010803),(1621,981902930159935603),(1629,10551929453568162258958),(1630,4206100871226155401234),(1633,11585118278274758623263),(1634,1612416773058781282),(1636,7707625170669437038695704552898632),(1637,118209782112370),(1639,1121520566459342962),(1640,9298244509318241714379),(1641,12765556771658379026443),(1642,463919145969901590),(1646,1139531665762771132),(1648,138550948626493),(1650,416),(1652,17531416866987303042629638),(1653,139104932692168),(1654,136351925583930),(1655,8855419042361449373723),(1656,7261726632732959085979889155498082),(1660,9335169526510470668403),(1662,136905574113449),(1663,581901340000755290431814746247),(1665,10994750418568285085706),(1667,986406529787306098),(1668,517946396431958042),(1669,16980582581),(1670,166033839439910),(1673,1139539913509404845),(1679,2914851306263915266079),(1680,8523382168583868612758),(1681,1842004685268148230),(1682,208915598639157),(1683,26038665265),(1685,1824007878944710662),(1686,123709890822301),(1687,27112407089),(1689,32039412254177976394047494),(1692,1121520564580032626),(1693,1040455773166624950),(1694,1058466322848489614),(1695,1504245711217672223),(1696,1040448076048335047),(1699,1139531116342476954),(1700,131956429406289),(1701,309520375144662246738926862376),(1703,269898132273184108093777444874),(1704,66194370657973198062354454),(1708,1058470170803470504),(1709,14020088509751536082989),(1710,123709823385681),(1711,9335038901779036323954),(1712,1139547610023600335),(1713,1040455772025569414),(1714,916146359274931756155043266610),(1716,1040455773166624934),(1717,1657439569421631536),(1718,1139547609687761010),(1719,1035951071812124711),(1721,428),(1722,123708950970525),(1725,138554572242993),(1729,131955220398129),(1731,129207784546474),(1732,10603847695),(1733,13825720335),(1736,12617969311018801094687),(1737,9298167939323516395550),(1739,8855274911783164182555),(1746,37782510941182860168790047),(1747,120406858768467),(1748,911160140858078926697694363692),(1749,120410952753266),(1750,213862662881379),(1752,1099002568590942322),(1753,1058473471284396146),(1754,287),(1757,1139539913509134509),(1758,10552240204141474078734),(1761,32340684329751772506767375),(1762,12987052816778924843040),(1766,1540348726211133462),(1767,9298172442926768193692),(1768,1139547610761625714),(1769,8634112154473641828406),(1770,1139531116543623282),(1772,1139547610090717298),(1773,1085496717980688557),(1776,175929444237344),(1777,1139544861982433437),(1779,76170591758938245439946782),(1781,13577348635934797389872),(1782,1657391190910009447),(1783,1085494518957547689),(1784,1049459124130234482),(1785,1121528814205984944),(1789,12765628834750780792858),(1790,8043708259925788049435),(1792,1630362445917470779),(1793,9298140884736309698590),(1795,6287829244992428595538186706436102),(1798,1121524415823773900),(1801,1058466322915647630),(1802,1139534963089514610),(1803,1049465171444646094),(1804,67707963312575267686416417),(1805,1085491219281461263),(1806,136903627784393),(1808,15033679905),(1809,8855364996965891448886),(1810,123709756276893),(1811,927841589400092687),(1812,3099395317539383951375),(1816,1058466322848104590),(1817,13208337187767973437495),(1820,9298194954321929101383),(1821,8338910223695174844530),(1823,3579060206902842753046),(1824,1099007517198532722),(1825,1823999082314743823),(1826,1058466873409658961),(1827,1062978719843827884),(1830,9298240006267967209642),(1831,819702963084976154),(1833,1008919576832638991),(1836,76171182131347190535807123),(1838,1017933924591100018),(1839,8670960626971792859293),(1840,1058466323049701515),(1841,9298140911124588765262),(1842,1080977170870697999),(1844,12618036865563303231567),(1845,120410617364555),(1847,8855473096552094556231),(1848,8486430102296889712670),(1849,8486322015906839584791),(1850,103972048137830297382748184),(1851,8855274878243026100282),(1852,1035941176207327271),(1853,15435489319),(1854,15436529703),(1857,9187564043226314096808),(1860,8080281956762583310425),(1861,117279825469335655615528992),(1862,1121528812393848946),(1863,69520835506102512187211790),(1866,463914196288331787),(1867,927827290380279867),(1869,58827899101210),(1870,1117019163639873575),(1873,563008781253271600),(1874,544988887064903712),(1875,8043618185727237677083),(1876,747734221765796387574675292166),(1877,517973337956999210),(1879,11437373171306787553299),(1880,138554573168781),(1882,1008919572671356943),(1883,2914801757321091604502),(1884,2039925),(1886,9150593986729276547159),(1887,8670938105125499658439),(1888,12322888959833724805134),(1890,1824026575072108616),(1891,91284894117785883143143462),(1892,70730646787462470421659686),(1893,1837537373954220104),(1894,12080971821),(1895,896339319089276680710371368990),(1898,108203325485551235583762470),(1899,886435798775119776134854410298),(1900,1747562685635420198),(1901,1058466322915647623),(1902,1751932692720738310),(1904,41875732783973988844894913459260096719),(1905,1139539912234213546),(1906,1085496716705767594),(1907,1085496717511073962),(1908,990463861641951598581708652594),(1909,72543814246066556087255072),(1910,1085491219147251865),(1911,517972784979566618),(1913,9335110967620351402099),(1914,1630361895557537869),(1915,1751930493697449994),(1917,123709756268701),(1918,123709823811791),(1919,517963990832963606),(1922,891425031574052344718489354278),(1923,767614100285683726121861111835),(1924,17833574498879822037737478),(1926,61479310120983581885907971940762877992),(1927,61479310120983581885907973590030319656),(1928,222653185146895),(1930,950361788171845811),(1932,1918659564041710747663),(1934,8634112156672665083962),(1936,563003285842821152),(1937,11142315362309506523184),(1938,1414189110893436978),(1940,37481165011069980727738412),(1942,4612212999513684181024),(1943,13429788193594314154028),(1945,4125806661722910735585412702219999988033052682),(1946,14905446625006609326090),(1947,1010267275345448851108805279782),(1948,7261399777570449922909246547361830),(1949,33853944816841031007215656),(1950,33853944816850376856051752),(1951,132506251927576),(1952,10551947481162623221791),(1953,234214120738668559),(1955,136351656935452),(1956,27504981055796855435386886),(1957,27202970889757340920266758),(1958,104576326557677776622018591),(1961,8670987641972487307402),(1964,13208332681419566997559),(1968,10470006845),(1970,10552357313124948500506),(1978,10551929466762301792281),(1981,8855256872091256086551),(1982,9335110971468507898056),(1987,1491065),(1988,2031798),(2001,12027736552154121953286),(2004,4612122918723365871656),(2007,102260688543771),(2009,136905372631244),(2013,13208386729564038815799),(2019,136353267761230),(2020,1139540462795194525),(2022,111829881506892948957519927),(2024,1824007880823758854),(2025,1040430481513177223),(2026,936862535504150543),(2031,14942254543110431457290),(2037,1080992565912535083),(2038,708177872841491411418101317646),(2041,85765866643483),(2048,9298275991627162722397),(2049,9298086840441269624910),(2052,9298240005716868702286),(2055,9335137998015013798060),(2058,9298140900131283918875),(2061,119850727104539),(2062,119859249930267),(2065,1135035761441079339),(2067,1058470170803527819),(2076,34456378341592112360996879),(2087,8486484144393913065499),(2091,279806186981668449480836743208),(2095,128650578813027),(2102,120410953146515),(2108,1139531116342124698),(2112,9335169515515353694236),(2117,92487031332919954129707026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf341958ea50fa1 0x1dbc1c183c70796 0x1f4a0a1c0031446 0x25d40a1805b1206) (w 0x4c08b808f1ae6 0x1f3401680290c8a 0x14e42408a14829b 0xf3418487a70f12)) (q (w 0x42c1a983c70796 0x22e43b387970eee 0xe5402d807d19ca 0x20d4753883b1ba6) (w 0x1f5408b814d1072 0x170c3228013029e 0x42e3e6802d0052 0x13f4348823f1615))) (q (q (w 0x191414a8116829b 0x1f34085802d0052 0x17947778888822f 0x1f34016810b022e) (w 0x22844fc85848217 0x3ec840849c822f 0x9cc0df417581ea 0xf2c3b6870f0612)) (q (w 0x16c01b867b0d02 0x15e40ac80b5015e 0xd4c05f87d102ea 0x25d423f83ab0b86) (w 0x45c03e87671ae6 0x4c44c88a10a46 0x21bc047411799f2 0xc6a0d2c7cb02eb)))) (q (q (q (w 0x76410682fd0f7e 0x1a0c38583f5097e 0x3b74691849b0e8e 0x128c23f80f501f6) (w 0x1a0c0f08582837f 0x6fc4c482c71772 0xa6414e80b5015e 0x11a46e2838d0956)) (q (w 0x19140d287d11d4a 0x24dc3a883ab0b86 0x6963ec8d730e66 0x37141e684a3171d) (w 0xd4c05f87d11d4a 0x1d4400b8cf9034a 0x33943bb8295126e 0x1f3408581170026))) (q (q (w 0x161208bc029005a 0x2fe05f835303ba 0x3d407d89f31011 0xe2c3c085a8834b) (w 0x38047888585058e 0x1f4405781dd1d36 0x22242e18645017e 0x5642bc8ce50eee)) (q (w 0x1ddc0d28d7312ea 0x222403e8ce50f2e 0x42c67c8117136a 0x4c014802d0f9a) (w 0x37f42a68cee8053 0x143c181402d829e 0xb60148323005a 0x53c0168b4f10b5))))) (q (q (q (q (w 0x17ba016cd7312ea 0x19ec15640bf815e 0x20fc68480ad006a 0x42455b800d0a0e) (w 0x13f40a788831186 0x1d2a085cd7312ea 0xd4c21c8f4d119e 0x2b741ed82990c06)) (q (w 0xe341d485b504de 0x3a942348dc5079a 0x1d44047886f0fa2 0x35cc3a189370f4a) (w 0xb1c79441178756 0x22e40278ded058a 0x20e441a8ea7107a 0xa5400989370f0e))) (q (q (w 0x42e009810b022e 0x3d3405783891a65 0xa3208bc00d1636 0x28a42ca862704e2) (w 0x237c6f6819b0586 0x1e1c22f8309135a 0x24a403e8767126e 0x25fc05081170fa2)) (q (w 0x223c443888b156e 0xeac08588790bca 0x4c6b98743005a 0x1f342bb80290c8a) (w 0x42e2f987d0805b 0x41408082970175 0x1b74732850f09be 0x53c13c808f0016)))) (q (q (q (w 0x35cc4ba89370dde 0x111443084fd12d2 0x21840858f89037f 0x42e00989370ea2) (w 0x307c55e847117dd 0x42a0e6c3d70cea 0x1f7c23f85770e5e 0x7463e68029005a)) (q (w 0x2e420f0c52f1149 0x15442e683cd0dda 0x74c04587db0fae 0xdd42c585930b2a) (w 0x1f3449b878703a2 0xa401687df0a5e 0x55424941d18026 0x12741fa83531832))) (q (q (w 0x3ec40484d320f2 0x1d6a12dc31101ea 0x2e42139c1d10052 0x22c1e6880909a6) (w 0x164c2ca81d30b9a 0x1e1c13983750b16 0x221c44589370aa2 0x14bc3ef81d11092)) (q (w 0xb601680290026 0x74600980290a0d 0x220c450814d107d 0x1b2c14f8a50829b) (w 0x25fc12c8b0b00ba 0x20ec41c8835072a 0x72c27e8691029e 0xb40e88ced029a)))))) (q (q (q (q (q (w 0x53414a80290026 0x53601681d119da 0x166c16282430dd5 0x37b446f8b0b00ba) (w 0x221c4458ab71daa 0x21e44448849111e 0x1d9c49b8787029a 0xb427e869100fa)) (q (w 0x1f420a6c0130052 0x22540df88710076 0x1cbc191868d10c2 0xa4009868d0646) (w 0x1b2444941bf9f12 0x9ce009850683a3 0xfd424b836914cd 0x134c2f485ed0bfe))) (q (q (w 0x20fc1f88523047e 0x1f43cb88991142 0x20e2146c4fd0d22 0x1746a742ab852a) (w 0xab60cf8585058a 0x9cc6768f870519 0x4c014802d037e 0xab446f41bf829a)) (q (w 0x24dc3c38ded03ba 0x3b540ac83290756 0x223c443888b034a 0x6fc4da88891092) (w 0x1e5c3bb814d08fe 0x1f467289750ece 0x4c014802d1ae6 0x2af42388b8a8053)))) (q (q (q (w 0x18042548f210ebe 0x214c42a88471086 0xb649b87af0ea2 0x22bc4328109007d) (w 0xfc3f0414d9106 0xa742ba403f8212 0xa643268d23117a 0x180433b81b50596)) (q (w 0x1d442e1803f110a 0x219a0d2c9370f5e 0x2c0d28e6301be 0x170c016814d011e) (w 0x216a06fc9370f5e 0x25d443c88491e82 0x42417041a59ae6 0x3f1c5fc8d730e86))) (q (q (w 0x69401680df029a 0xb601480130b86 0x1fc24d82450905 0x6dc36e850f01ea) (w 0x23c00180d7158a 0x1b64676852f04f2 0x210c30781b50532 0x53c42988551096)) (q (w 0x1f43cb89370ea2 0x2762001c0130052 0x182411c8d251b4e 0x88407a84730542) (w 0x219434781c10a1e 0x24dc3d78751115e 0x51432640df84f2 0x19dc165868f0c9e))))) (q (q (q (q (w 0x15dc55e87e10c02 0x24dc3d787510b86 0xa7425b8f3a828b 0x1a3c14c864f0c9a) (w 0x219c0a3814d8596 0x170c2bb80df028a 0x349a06fc9370f5e 0xa3c35786dd03d2)) (q (w 0x22bc41f868f047e 0x193414e8f3a828b 0x19dc16581478532 0x51438887050c02) (w 0x170c00180df1f8e 0xa449b87af0ea2 0x3cf2001c577005a 0xa64327864d053a))) (q (q (w 0x224430082cb0d1e 0xc016c849111e 0x15dc01489370f5e 0x4242f140038b86) (w 0x229445788831592 0x37e42988af0596 0x1d7c23884751715 0x24dc3d784a91e42)) (q (w 0x5140f08846828b 0x6962bb88550c02 0x17d43e881750e09 0x18040a641b7910a) (w 0x229449b87af036e 0x15dc29780df034a 0x24dc3d7802d0026 0xc2e185770052)))) (q (q (q (w 0xb601487e08007 0x11c406fc475069d 0x24dc3a287870f5e 0x213c42a884b0c02) (w 0x22940db414d90a6 0x1d443c381cd10ce 0x226c45788a9126e 0x21fa0d2c5770a5e)) (q (w 0x6fe46d81b78f7a 0x23c0af87bd0215 0x6fc23f83ed0a5e 0xc009814d034a) (w 0x1d12085c0290aee 0x1ebc25981cb01be 0x24dc33c82ab0f0e 0x2206fc6010596))) (q (q (w 0x57e72c815f002e 0x6941f6810b01bd 0xc0148013029a 0xe01480030886) (w 0x199c371859d07bd 0x1b643918ec5036a 0x91206fc6d50dae 0x17a404480df052a)) (q (w 0x1d9c3cb8299050a 0x1f42e189250f4a 0x18046b98715126e 0x21544258f1d029a) (w 0x1602044c853109a 0x109a06fc1d90b3e 0x40411c810b8dd6 0x27e474d87b5020a))))))) (q (q (q (q (q (q (w 0x33943bb80df1142 0xb2c44c88a10a46 0xa40018089005a 0x12dc0a340df8026) (w 0x24dc34786790f5e 0x3c2474d41478596 0xa7432681fb028e 0x24dc34787af0532)) (q (w 0xb2c2e1808f0016 0x20e4142893e829b 0xa6414e8d5b1ba6 0x1d9c25b84b3052a) (w 0x19e40a387a50f5e 0x1804165893700fa 0xb406f8601029a 0xa400180890b86))) (q (q (w 0x374765402d8026 0x229c51f82690b2e 0x1ebc3c388991142 0x171c44e40df926e) (w 0x24fc2918284828f 0x7ec0a383fd112a 0x19e432684b70966 0x70406f86010532)) (q (w 0x1d9c3f082cb0d1e 0x24dc03e87a50f5e 0xa40098089005a 0x10b449f402d8006) (w 0x356c0e08bf10113 0x1ddc3b28299050a 0x1c543d287af0ece 0x1f467282cb0d1e)))) (q (q (q (w 0x221c4488601126e 0x26d44448849111e 0x4c0148003005a 0x160479785848007) (w 0x1e0c3d0842f054a 0x1e5c16282c70d12 0x7ec2c0402980fa 0x390c2c2402d83b2)) (q (w 0xa9c152857902b2 0x6443d0842f0486 0x25d416282c70d12 0x37e03e87971ae6) (w 0xa7c3e28c730f8d 0x1f343ef82c90006 0xd40068c60828f 0x139c4ff816503e2))) (q (q (w 0x35cc4ba87c70116 0xa641a884fd0d22 0xa7c79f814d853a 0x1f7c00187cd028e) (w 0x5960fe86a2828f 0xa741798deb0ba2 0x2b0a0d2c5510532 0x1f143e381b58312)) (q (w 0x1fda0e6c2c9053e 0x6d40a641d9844e 0x7341a8829f03b2 0x51c3ef80030f9a) (w 0x16642e640038fc2 0x6d62648042829b 0x26b44fa819b18c5 0x2f7422d830907ea))))) (q (q (q (q (w 0x6443cd87d10196 0x241414e85a10b46 0x1e5c279829919da 0x1d1403e85510ece) (w 0x736300884b109e 0xa640e087bd0b49 0x19340fd87650726 0x180416589370f5e)) (q (w 0x2220ecc68f0fbe 0x22542918715050a 0xe4c0fd81d90b2e 0x1d9c0e082990c9a) (w 0x1a3c3b287a50f5e 0xb2c300893700fa 0x4c0a387df039a 0x8e44c440038006))) (q (q (w 0x2262bc877b0102 0x51e1eb8485183d 0x237a0e6cc6d0cb9 0x24dc3c38577034a) (w 0x7864fe83c883b3 0x7a616282c70181 0x3cc0aa83f51b99 0xa6425184df0936)) (q (w 0x23c0058e8905d2 0x24dc3a886ef01ea 0x25a46b9873312ea 0xc3c1ef41fb89fa) (w 0x3e1a122ce69041a 0x41e440441fb83f6 0x131c1d04269970a 0x1f1c79f87d484e7)))) (q (q (q (w 0xfd420b87d108de 0xc00981fb04d2 0x35cc39980fb01ea 0x14b4235806c83f7) (w 0x26a458e8c9d1d12 0x105c07984a3099a 0x1c94122406d8a06 0x55424d8b4b07ea)) (q (w 0x37146a884a3071a 0x1b43e888771d4a 0x24dc3a880f50a06 0x170c6b9873312ea) (w 0x11bc3e8406d9136 0x1ff424d80f307ea 0x1b44488c730992 0x41407d81fb102a))) (q (q (w 0x1f343ef8d730e66 0x4c001901d01ea 0x307c683880480db 0x41e46a384a3101e) (w 0x24dc3a8841701e6 0x2d414c84de83f7 0x1f442348d5102aa 0x24dc37780fb03f6)) (q (w 0x13f44b48d7312ea 0x407407a87cd0fbe 0x7a20fdc06d0006 0x222446f822703ba) (w 0x221c12d885b06ea 0x9cc24e81011116 0x1f120f4c0f501f6 0x3fcc0f48e250312)))))) (q (q (q (q (q (w 0x105c3e8846f0026 0x3ec13483f50006 0x7ec6b9873301ea 0x1b480e87cd0fbe) (w 0x124c0aa805680db 0x1b603687e08313 0xf5c4c5815512e1 0x2dc23e41e988d2)) (q (w 0xb0c0e641fb8142 0x14b45ed8bd6839b 0x3aa429481bc848b 0xb1416387610dd6) (w 0x89c46f805d1e22 0x25a403e87670aee 0x8a4536425b89fa 0x9a668f805f0456))) (q (q (w 0xb1416380810215 0x77474d8adb00ba 0x25d442e885f02b2 0x9ce6b985790a1e) (w 0x103400485c5060d 0x9140908ccb10de 0xb8c5118bba848b 0xd1c5554285811e)) (q (w 0xfa4596891b167a 0x16ac14285ab0faa 0x50c047428580b6 0x77404587c68287) (w 0x1f543ec87c518e6 0x56402d82850286 0x15e43a889750152 0x9143e889371ae6)))) (q (q (q (w 0xc7c3814f024a 0x3d943e8408b8026 0x37840d2885c8153 0x1bbc0a78e650a1e) (w 0x5640a1c9370f0e 0x9ca0d2c5771b6a 0x22c00981a50026 0x69603687cd0fbe)) (q (w 0x8cc2c386610ef5 0xfd430d85fb0bee 0xc24190820d060e 0xf345868add0792) (w 0x11a46e282e30946 0x24dc3a881750fa2 0x9160478d730e66 0x2b6c0fc88e31139))) (q (q (w 0x38ec05784690466 0x91429681750fa2 0x15e413c808f000a 0x35cc4ba815900b6) (w 0x1f343ef808b034a 0x23e03680130006 0x2a1a0bac1d9110d 0xc743ed817516ee)) (q (w 0xa74462417588be 0x237c56d82c5058e 0x7420ecc2791112 0x89c16282c7039a) (w 0x764522894b11be 0x1e1c13c81750fb6 0x28427e8969126e 0xb141638b5e82eb))))) (q (q (q (q (w 0x237c16286ac839b 0x1f4405787db03b3 0x25d40ac808f02ea 0xc0098d730af2) (w 0x1b43e687df0116 0x1f843ef8f87034a 0x105c06380088117 0x422a047ce5d002e)) (q (w 0x3c4456d8e9b0dae 0x3a6a0bac8a1018f 0x5d43ec8adb039a 0x2bc6b9897502b2) (w 0x14b404787d10af2 0x49609282790982 0x5642bb81430fbd 0x29da0a1cd7312ea))) (q (q (w 0x7362bc81a58142 0x11941ea814d0e05 0xbc17f868708da 0x222c44388bb1112) (w 0xbe296800910b6 0xed43ec83570e05 0x11b42328517079a 0x1f5c34383111cd2)) (q (w 0x1f3c0a6c15900be 0xbc263837107ea 0xbe2968e5d0a0e 0x3a2431288e31cc9) (w 0x112417f87da83f3 0x564006814d0fae 0x1f3c263852d015e 0x1f7c01781f91d6a)))) (q (q (q (w 0x24dc3d287870286 0x56400687330e36 0x1f440578d7312ea 0x15e40a78125039a) (w 0x21b412d8870805f 0x4bc1fa8cff041a 0x19f41e68a170612 0xdd47098d3d140e)) (q (w 0x1ccc49b8751029e 0x4be3e8805b1ae6 0x22720a1c27902e9 0x4bc0a181d9018e) (w 0x7343e880af005e 0x15e44ba8159001a 0x1f8413c81251ae6 0x1b400180130f9a))) (q (q (w 0x29dc054402f8116 0x25d405080030116 0x1b401785791ae6 0x307c25185bc805f) (w 0xb8c2518e4480db 0x2bc0c6408b9b8a 0x15e445e877b0382 0x20465e40a98d1e)) (q (w 0x15e43bd82250442 0xb2c80e82790d1e 0x31e001802f0f9a 0x143c092c2951d4d) (w 0x2122097c0c70fbe 0xf1c1e68b771e42 0x211c5b7830706d6 0x50e050845f063a)))))))) (q (q (q (q (q (q (q (w 0xa7c04080350175 0xb2c14a877b117a 0x340978fc70286 0x4942bc815900b6) (w 0x11140638d7312ea 0x4963ef8003005e 0x7b2097cc73112d 0x34ac33d81910456)) (q (w 0x1f44352815b016a 0x41c14c8d7312ea 0xb541a841438206 0x4bc67781430452) (w 0x24dc3a8884707ce 0x4943ef901b1642 0x84445e4125805e 0x5643e682cb0d1e))) (q (q (w 0xbc6b98975024a 0x4be2548114824b 0x5820a1c0c719d9 0xb2c74d8ea70212) (w 0x49401786930286 0x34bc0f640c7818e 0xa6402e8f110cf6 0x3b041c383ba824b)) (q (w 0x13341bd80228287 0x1f12011c8130012 0x32c06b8023053e 0x103c53b8a4701e6) (w 0x50a011c0f5082e 0xee41888155016a 0x22646b9871b10ca 0xe3c4cd40cb911e)))) (q (q (q (w 0x2d2c33689a90dc6 0x38c424e805b0946 0x11fc2bb80cb06ea 0x25d4080810501ea) (w 0x1952065c88f1ae6 0x9e406580d793f2 0x8c27e868f0fa2 0x32e32282cb01f6)) (q (w 0x624432837501ad 0x32c264849d06a6 0x9e423f88991026 0x13f434787d101ea) (w 0x191416580fb0046 0x15c1dc88868197 0x1abc0f8819080af 0x434286d5048e))) (q (q (w 0x1a3c0e08057016a 0x145442d40578532 0x3a2a02bc27900ae 0x16c251815b019e) (w 0x15c1ba8e31093a 0x41407a82cb08fe 0x24dc3d786ef0202 0x49202bcd7312ea)) (q (w 0x33e26b8c190022 0x35e0aa80b509bd 0x29ec58e83f5019e 0x40407a80570a5a) (w 0x25d449b86ef0fa2 0xa6427e89691ae6 0x191407d80230196 0x193425e864e80af))))) (q (q (q (q (w 0x114419d84650c6a 0x29ec58e83f51832 0x135c02d8e310a5a 0x35cc399847f0c8a) (w 0x1f3c06b89370f5e 0xa6402b85030c62 0x1bbc4ba89690196 0x1f4449b8d7309fa)) (q (w 0x4c07a80fb0046 0xb2c06380030c8a 0x193a011c02f0f9a 0x14b42ff85bd0946) (w 0xac41198a890bf6 0x15e20b86e712e6 0x15c35381a502ad 0x2a43e840578596))) (q (q (w 0x1f34165802300ae 0xbc001801304f2 0x1a5c41f4003818e 0xe0018f870006) (w 0x8e1e38ebf0791 0x292a017c6a102b1 0xd94378405796de 0x55c07a87548153)) (q (w 0x32e4848002818f 0x2d1a067c0130fad 0x743e88b1b0946 0x32c001901d0fa6) (w 0x50e1b387da81af 0x5361be84950ca1 0x17c66a846d1239 0x1234249815300ca)))) (q (q (q (w 0x30520b0c01d0fa2 0x12047348c1908da 0x256c25784ad02c2 0x35cc3a189750e66) (w 0x5d600e87d10622 0xfdc1aa879b0c21 0x24dc3d2807b06fa 0x1e743b08d730e86)) (q (w 0x1e6c27441898eb2 0x1d840c4860b02c2 0x35cc3a187330e36 0x62600e87d10622) (w 0x37ec1ad860b02c1 0x58600e87d10622 0x57448e800f1359 0x576224846d088e))) (q (q (w 0x9bc32382f71bd5 0x2d41d38ec0831b 0x58466a835d02a6 0x1d9c6b987430e36) (w 0x743e8840100fa 0x5840c48528834b 0x2bcc6b987430e36 0x154426588671c72)) (q (w 0x1d400e87d10fb6 0x58603e8767029e 0x6920a1c1430005 0x1f4455a835d02ba) (w 0x25d449b8787003a 0x1ec03e87670aa2 0x1f3c6b9874306fa 0x1f7c7d7836702c2)))))) (q (q (q (q (q (w 0xc06b80cb019e 0x18620aec1430026 0x210c23682cb0532 0x12bc2568175031a) (w 0x1e943c387d102ba 0xd9c0b089370f5e 0x50c06b80cb1f5e 0xc00e80cf0fbe)) (q (w 0x132c3f040138026 0xc065814f00ea 0x11b43c286d28287 0x2b2c1678299061e) (w 0x10043e6829d1986 0x1a4449b87af00f6 0xf74534407b89fa 0x12bc256818d08da))) (q (q (w 0x1e1c0bd87d100f6 0xeac00e89370f4a 0x4c0a187db0aa2 0x35c3ef8faf06ce) (w 0x4e3e98003019e 0xfd40b58b57092d 0x5aa03dc4c908aa 0x1ec0a98ec1079a)) (q (w 0x743e8816f0622 0x1f3c6b987330e36 0x32c0a78075019e 0x1d434a80130006) (w 0xe001814f0196 0x31dc104401398a6 0x4c6a482e680f7 0x12fa065c0030c86)))) (q (q (q (w 0x10c40aa874d0a6a 0x1a6c371879902a2 0x152475381050212 0x211c7908854819f) (w 0x50e73b884281af 0x34fa0a8c0650879 0x14143be867b062a 0x1c6c3bb89f702c6)) (q (w 0x339447e875112ea 0x213449b8d7306b6 0x54e42588431e3a 0x1ddc0de80290111) (w 0x1f467285230ece 0xc317885d10be 0x54c084850f0053 0x14bc2e186450516))) (q (q (w 0x2ba41fa8a8e8113 0x2e8c26b87d1075e 0x5766b987331e42 0xccc214800b1521) (w 0x2ba422f8959083e 0x1f4405a83988017 0x57405081550016 0xf4c1fd8c550206)) (q (w 0x35cc79089750e86 0x212c42a88430952 0xb2c25485e28017 0x22400581090fc2) (w 0x25f43f040898006 0x23043a1892e82bb 0xf841b286a70dea 0x1f4425482cb0212))))) (q (q (q (q (w 0x2243e6815d1b4a 0x2263e980030196 0x17742d6856b1375 0x181414341618bb6) (w 0xa6c1638f1882d7 0x1fac6f082970146 0x25fc55b86ef0a86 0xa1c0b58861126e)) (q (w 0x23f40b1867a82d7 0xd6c4ba8359062a 0x35cc34d877f0dc6 0x212c4218143109a) (w 0x62629180de82eb 0x5ae044816b0005 0x2bc08b8b5109c9 0x22e42528037001a))) (q (q (w 0x20cc7a6897f156e 0x1ccc2bb82870212 0x13da0c6cd730e86 0x1c0c4cd8625061e) (w 0xdc00680af0d0e 0x25fc55b88b9094a 0x5d408488331e9a 0x35cc3998743031a)) (q (w 0x224065816b0fa2 0x216439c887e806f 0x317a01bc089006e 0x219c054c2cb0152) (w 0x1814430822712fa 0xdc04480030f9a 0x211a01bc7d50fa6 0x42460e400b8016)))) (q (q (q (w 0x1a414784de8113 0x1bbc42c883502a2 0x25a46b98975126e 0xa2c005808909fa) (w 0xcdc20f416b8a5e 0x29c22d847b1932 0x35c2bc87d10142 0x27dc60f874f0862)) (q (w 0x20bc7758143028e 0x18bc4238843109e 0x1c6c4ba89370ea2 0xcdc54840a79ae6) (w 0x109420f83b500f2 0x326422f845b0612 0x19bc25287db07ae 0x5ac6b987430e36))) (q (q (w 0x28400180890212 0x2264bf8ab7001a 0xb14163803513d1 0xa4450e8d09015a) (w 0x42400680891062 0x13f4348897f156e 0x9a406781588113 0x216441a887f02a2)) (q (w 0x35cc4ba81b7135e 0x2bc52c8830819f 0x2dc5ae861f08c6 0x424044800d0fa2) (w 0x29c067897f156e 0x53c6b9874302d6 0x22601b80cb0006 0xfe4be803f0fa5))))))) (q (q (q (q (q (q (w 0x219a0a3c5ab1611 0x1f440b5c97d025e 0x37f4418897f016e 0x53c3e6803f10b2) (w 0xfe0448003006e 0x3c84044c97d10a9 0x2a0bac8470286 0xc42381530c8a)) (q (w 0x3d04014400b8b86 0x42432087d1025e 0x170c6b9874312ea 0xfd45d740298016) (w 0x1f4420181a682a7 0x35942f685ff02a6 0x8fc2918377005a 0x216441a887d1a3e))) (q (q (w 0x1a2c005802910f6 0x33943bb807d0f2e 0x9a41e1400b8006 0x1a443e58a1d058e) (w 0x25fc006810909fa 0x62450e4029956e 0x2174418885f0522 0x19043e8812f0052)) (q (w 0x1d0c4ba862f0212 0x33c27e86911ae6 0x32c001800b014e 0x2a3a005c03f006e) (w 0x25f442a875f080e 0x266c2294029888a 0xa43e88311016e 0x54400086870e52)))) (q (q (q (w 0x1ccc47e89f702c6 0x35cc1ad875112ea 0x210c417884d126e 0x58c0ca40019096) (w 0x228c420886702fa 0x25fc09789750e86 0x53c02c863d1ae6 0xa600081090a5a)) (q (w 0x35cc4ba897d0c6d 0x401487d11b4a 0x31dc7668f088003 0xefc148828f18b2) (w 0x5444be88850596 0x20d442c8d7312ea 0x2212014c001108e 0x1dc25188690c7a))) (q (q (w 0x21fc43e86e30f32 0x44d78859106a 0x14b4005802902ea 0x32c001862f007e) (w 0x316a000c7d5006e 0x342c004819906f6 0x15a44b68c4f20da 0xbc407400b8ace)) (q (w 0x53c25184d31b2e 0xb65bd849c8053 0x1bbc0348a3d0b6d 0x1f3427e8969126e) (w 0x6ea01bc50f0026 0x11c33b80b51a46 0x2c321403f9152 0x237a005c86109fe))))) (q (q (q (q (w 0x25b45cd89c10586 0x2f2c2988af910c2 0x218400584ff0a62 0x31d42c381e48017) (w 0x303c3118501185a 0x134c5a0865b0cba 0xb0c1658e9710ce 0x2c49b86ef1bc2)) (q (w 0xc009803710c2 0x1102005c7cd0002 0x1044277401380d2 0x6c45358c03060e) (w 0x35641b7837b0012 0x14ac57c8e5d15f6 0x25f403b8866808f 0xdc42f8c5310c2))) (q (q (w 0x18bc3e6800b008e 0x250a005c0010006 0x284c506900f03fe 0x202c4e1802e806f) (w 0x31544b6402f829e 0x1f9405d40478006 0x561a98d3f002a 0x4041128221093a)) (q (w 0x174c38d80f5020a 0x11c6b9850f0dba 0x1a43e68279088a 0x1de4cd89a8808f) (w 0x6a44f740a78946 0x12741a984931126 0x2d2c33f86bf014e 0x41408080b5044a)))) (q (q (q (w 0x14d44ba896901ea 0x13f428786dd0ba6 0xdc02387d11ae6 0x1f34297827900d2) (w 0x2ee61987c6808f 0x40408282790029 0x89411080bb093a 0x174c38d80f501f6)) (q (w 0x1a46b9850f0dba 0x1f34001844518aa 0x6ec44d40158002 0xee4cd803a8177) (w 0x128c065cc2b0925 0x2d2c067c0770176 0x143c29a80f5020a 0x35cc3a8897500d2))) (q (q (w 0x11c00a87d1126e 0x5600580010f9a 0xbe25184d3005d 0x1f92023c7391129) (w 0x89411087f7014a 0x143c36e85d3044e 0xa1c0018aa100d2 0x135a052c00b002a)) (q (w 0x3ee6b9871b1322 0x56405a8d230075 0x35cc4ba853509ae 0x4dc1e7804482a3) (w 0x31240a783eb0076 0x54e6b987330622 0x54c1eb84b50089 0x11618889370ea2)))))) (q (q (q (q (q (w 0x1a1c02286770075 0x31240a8806500be 0x1ccc49b87510622 0x2943e880471ae6) (w 0x423f8015050e 0x127200ac7cf0016 0x3d401f83530052 0x1d4407d81590ce6)) (q (w 0x35cc38d8975126e 0x105c30a8bae8053 0xfe184894e8077 0x29dc1a980a1132e) (w 0x1f82022c4170942 0x11e1e681610e56 0xac415a82cb2045 0x11c29685fd0466))) (q (q (w 0x1bbc1f784170076 0x56435388b70dce 0x105c485804501ea 0x323201dc7cd00d2) (w 0x255c01787ad1242 0xbc05380ca805f 0x348c06780290a6a 0x14d43a880f5016a)) (q (w 0x1f4449b850f0dba 0xc03487cd0076 0x1f3c00080150016 0x226a000c2df0faa) (w 0x15141a8400b8d5e 0x190a00ac9370f0e 0x1ef443040299c1a 0x2d9c105402f90ce)))) (q (q (q (w 0x348422d403b882e 0x2a0c266895c808b 0x1a6a023c41701e6 0x17e11784d713c6) (w 0x22c23488d9018d 0x37bc2b9406586ea 0x22e5f583070ac6 0x247a052c5ff13b1)) (q (w 0x5ac42c40a782de 0x8e416687b4816b 0x98481c8158818f 0x3a6c2bc89750102) (w 0x38a065cd7315b6 0x16c24e83f50946 0x33e71883751472 0x2dc05980ad1761))) (q (q (w 0x3ee644823a81c7 0x135c14180631549 0x3ea0a8c07d0d16 0x1554120823714ba) (w 0x68c76b82831d92 0x1a2c426882f1096 0x381a07dc07d0ece 0x54e01981a300c6)) (q (w 0xe40f886851e69 0x2cc0aa86cd1102 0x7c5254161815a 0x56a00fc307063a) (w 0x23cc370815702a6 0x211c5d1884282a7 0x2dc02641579096 0x13600e87d10f96))))) (q (q (q (q (w 0x29fa0adc3ff151d 0x328c3a085ab179e 0xacc0e9814c82c7 0x21ec42589b1209e) (w 0x9ac24382b4829b 0x5ae27e86910472 0x1c093837b0bc1 0x4e46c986e282eb)) (q (w 0x62620c846a82fb 0x1f420c6c72d183d 0x3062036c06d027a 0x3abc5ac80b9061a) (w 0x68c1888f591d2a 0x1d9c27e86e10aee 0x1d7c23b419580fa 0x69e29285ec834b))) (q (q (w 0x193a0d4cedb0011 0x12ec16881b19d72 0x37620dbc9370f5e 0x1fba0e0c9851e2a) (w 0x16120e6c7e30af6 0x1e5c2f683f51cd6 0x12c43e941d980fa 0x16420f2c7e10f8e)) (q (w 0x743e841ed8b2a 0x5a61ff816883f3 0x7fe2908fcd0a55 0x2b146b1833106fd) (w 0xe00187c88413 0x3c2105cfd10321 0xdac02b420d9d5e 0x8a62948a0080af)))) (q (q (q (w 0x385a115c1851871 0x8be321863f0c26 0xa0c75780b91d51 0x91615282398346) (w 0x33aa123c27905e1 0xd407f425b9956 0x3fe425888111f2 0x8fc16382391e19)) (q (w 0x237c148826501fe 0x13f43708969044e 0x1f6c130c07d0f2e 0x2294559825b0fa2) (w 0x191431785770a5e 0x9a634b897d0d2e 0x153c60581650b95 0x24dc3c386450c86))) (q (q (w 0x237c1488265044e 0x3abc05c867a82cb 0x3a5411787d104d7 0x218424f82831db2) (w 0x59444a884f0252 0x13f4370896904f2 0x9a44be807d0f2e 0x172a0b2c6970aee)) (q (w 0x74c2c6859514ca 0x3c32134c22711f2 0x212c11f82af03aa 0xbd4148828f04d2) (w 0x24dc3c386450aee 0x1e5c27e869112d2 0x18bc297816500fa 0x1a5c4be87db0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x53c757806a82cb 0x215c4218317006a 0x3d64500888111f2 0x13f437089690346) (w 0x9a60fc807d0ece 0x237c148828f01fd 0x13f44b4884f044e 0xa0c006867a81ff)) (q (w 0x1a0c0d188811d5e 0xef415781d51e1a 0x89c17a8291051e 0x30d2006c23f03f2) (w 0xfd429e89d90a9e 0x28422f845b0612 0x1d9c27e86e10506 0x18c536426f80fa))) (q (q (w 0xb1c4168fed00ba 0x1bbc6f087bd0522 0x9ce27e88f3126e 0xa1641387bd1059) (w 0x68c146c26f0fa1 0x1ef444d826184c2 0x1be214bc23f0c5e 0xa5c45482998596)) (q (w 0x1a5c2bb80ff02ca 0x19b40e981ec8537 0x20846c986af151e 0x2bac1ff86490212) (w 0x42611f80c903f2 0x3ac433684a31c31 0x3d42c685130b2a 0xb2c35788e103a6)))) (q (q (q (w 0x59421d823f0192 0x22a2064c29b0a5e 0x13f434886e1001a 0x12420f6c07d0f2e) (w 0xa760fc80a10162 0x19ec3b18403034d 0x6840d3c6890d06 0xa0c148828f0346)) (q (w 0xef40ea80f5053a 0x7b416586af11c2 0x1e5c06487cd047e 0x13f403e86e10d22) (w 0x18bc2bb829b03f2 0x252064c1650d2e 0x36204ac82d202a 0x24343e9429f82de))) (q (q (w 0xa7c04a82cb11c2 0x25606481650f9a 0x35d214fc0f50539 0xef433d4185830a) (w 0x3b641418eaf0172 0x25604a829a8543 0x168c2d0860720ad 0xf34328864f0ba2)) (q (w 0x1fa44df851f0946 0xa4c17a8291051e 0x212c42a884f044e 0x5bc49b87af0f0e) (w 0xa7473d8282854f 0x7b416588e101ea 0xa6c04a82a7047e 0x15dc06484fd0dc2))))) (q (q (q (q (w 0x2560b286970c5e 0x22a4433806d0ce9 0x1d442bb88911136 0x11fc6b9871b126e) (w 0x3260be882080db 0x5f6454818d10cd 0x2204184805b0795 0x1d9c44d8d7b1402)) (q (w 0x148414c818d80fa 0x3fc0b288a506ea 0x31453b41ed8aee 0x21843fb81950fa2) (w 0x1b43de8293112a 0x91c04a816503da 0x632036c57701fe 0x14a43e880a100ae))) (q (q (w 0xa9435c82390506 0x237c1488ed9051e 0x22a46bd81a31a1a 0x1b844b485771136) (w 0xcfc570405789fa 0x3c843af84a90866 0xb2c347887f03ee 0x24dc3d780570f7a)) (q (w 0x24dc3a8817c80af 0x12a42d2866c82fb 0x884112828f0cee 0x1ef4347886110fe) (w 0x3fc036805702fa 0x15dc22189370ea2 0x1be202bc09502ca 0x91c77d806d99c2)))) (q (q (q (w 0x1b20bec16500ae 0x1644df418d830a 0x65414987d10ffa 0x63414c889b10ce) (w 0x91c02b80ff02fa 0x15e04a81650aee 0x17ac1e540ff9c42 0x1d9c500830905ee)) (q (w 0xdd429087d700fa 0x13ea0bec057114a 0x2ccc686818d8b2a 0x213c42181a315da) (w 0x24dc3c388491096 0x35cc38d84fd12d2 0x15c0fc817d03db 0x226c0ca88668473))) (q (q (w 0x3b646d682688537 0x25a42bb81a305ee 0x15c0be823909fa 0xd0c2294269812a) (w 0x3c45c98c410162 0x17442d08291051e 0x89c1eb8aed01c2 0x9a4443889510ba)) (q (w 0x18bc0be82390536 0x15c0fc809502ca 0x1a4449b87870ea2 0x1a5c6b9873309fa) (w 0x1ae4008822882fb 0x22040ed8ed900d6 0x68c75782f711f2 0x13f4370896903f2)))))) (q (q (q (q (q (w 0x460a7807d0ece 0x1f341d585770fae 0x1ae07f8057012a 0x7b602b81f903da) (w 0x7e42bb81950021 0xa3c2338b1e8023 0x7dc070848b0b42 0x21741eb8aed0952)) (q (w 0x18bc008889510f6 0xb2c3c3875103f2 0x65442d40e1926e 0x7b414d80e1110e) (w 0x1a5c07f817d00d6 0x15c0fc809502ca 0x34431989be80d7 0x61451a8a2f161e))) (q (q (w 0x740b78165013a 0x34634b806b00ae 0xcdc3e480b70691 0x128c2648d2d0fa6) (w 0x1d43e687cf0a36 0x13f447981f902de 0x1f5a070cd730e86 0x38407fc7cd0022)) (q (w 0x1ac02b809501a2 0x1d3c07a80ce80af 0x17477b8ed880d7 0x3fb4442897f0346) (w 0x2b8204ac82d1136 0x1d7c0fb833f0c0e 0x4444108e031bce 0x1fc09b86991dee)))) (q (q (q (w 0x1241de82830d06 0x884112828f11c2 0x5c434782cb0346 0x1f3411f88a5012a) (w 0x23cc4b489370f5e 0x3bc27e86910dc2 0x25634b80570a5e 0x1d9c0c0814b08bd)) (q (w 0x118c0e740d180fa 0x3443e883ff1636 0x35c254875f067e 0x215445281a3108e) (w 0xeac2bb88491096 0x1a5c02b852f01de 0x19ec0ed810c81a3 0x9bc3e88eaf0172))) (q (q (w 0x22140d182831db2 0x13f437089691136 0x6dc08840d7847e 0x12a404c40e190f2) (w 0x221a086c9370f5e 0x1f44070810d04de 0x1a6403f867b0172 0xef410786830506)) (q (w 0x884112828f11c2 0x35c34782cb0d5e 0x53c068823f114a 0x15c29780ef012a) (w 0x1a5c27e86910dc2 0x9941488244812b 0x1b844b4835111f2 0x2ffc3f040d189fa))))) (q (q (q (q (w 0x1a5c02b81118756 0x87c5218b308297 0x4843e6814b0d1e 0x25634b8057012a) (w 0x10ea0a5ca431f65 0x211a084c52f0212 0x56e424885502b6 0x1abc547818d0cd9)) (q (w 0x12a40fc83ff047e 0x22943e680d70fa6 0x15c04a852f01de 0xa7c2b741658d2e) (w 0x59416588e109fa 0x4243e6823f01ae 0x25429780ef114a 0x25613c80570d2e))) (q (q (w 0x15c04a81210295 0x1e3c6b940958d2e 0x1f220b2c84707fe 0x83c76c82831dee) (w 0x1abc4b486e103b6 0x8fc06b84fd0d1e 0x1a5c02b80ef0f9a 0x7320b8c52f114a)) (q (w 0x1ebc34887430526 0x3bb449b84fd1ae6 0x5c40c287cd01ae 0x29c29780ef114a) (w 0x29e34b8057012a 0x59c0c28a4309d5 0x147c5ff82f1146e 0x2541f480a70242)))) (q (q (q (w 0x1a5c02b82790756 0x31543c98306812b 0x59e3478274814f 0x5c676c826b0505) (w 0x3abc05c86870375 0x138c734417d8cee 0x19c03083d3026a 0x124c7198677076a)) (q (w 0x212c42188550622 0x1c6c49b87510b86 0x1f43b38d730e66 0x3abc0d98ed880cf) (w 0x219c44d81a30926 0x3abc7ef8282826b 0xa3c0ed820f1a5e 0x8fc09a86af0d1e))) (q (q (w 0x60627e86e112d2 0xd4c0c080671091 0x29c3e88175158a 0xdc04a869717d6) (w 0x19e12380570a5e 0x1fc34e810d01c1 0x83c4708d2f0506 0xb2c347828f03b6)) (q (w 0x1f3411f80d70d5e 0x1fe0a784fd0dc2 0x8bc7e880b90fa1 0xa0c14788e11a5e) (w 0x35bc11f82cb0d1e 0x1fc424889110f2 0x1b8413c824700ce 0x25403e879709fa))))))) (q (q (q (q (q (q (w 0x15c29780370d2e 0x3c40d18eae80cf 0x1a44370832510ae 0x39e203fc1f909fa) (w 0xa0c2848215076e 0x3d42ca829d0cda 0xb2c0e988e10b1a 0x2b141a981350d5e)) (q (w 0x1f3411f807f02ea 0x13f4370896904f2 0x7e400e8d730e36 0x15c04a852f006e) (w 0x43c58d407f80ce 0x12a41ae80b90162 0x211c42a815b02ae 0x82c4ed40a79086))) (q (q (w 0xa0c148828f0342 0x75447080f5053a 0x8fc06b86af0596 0x5ec03f8109014e) (w 0x13f4370827902fe 0x19c0fc8d730e66 0x15c04a852f006e 0x35bc106407f8d2e)) (q (w 0x7e403f884910b6 0x1a44370827900ce 0x2802033c09509fa 0x1d9c0488521007e) (w 0x1fca01fc27900fa 0x105c01f82931766 0x1f4a03fc27905e2 0x1fc3e6815d021a)))) (q (q (q (w 0x1fe3ea869700ce 0x14a41a184630df5 0x3d647198677034a 0x212c42188550622) (w 0x1d9c49b87511092 0x19dc05d40a780fa 0x1f3c0ca8689110e 0x1a3c148828f0442)) (q (w 0x1d442bb80a70536 0x1f440338095126e 0x19c34b897d00fe 0x9e403382f101fe) (w 0x1f43cb822e80cf 0x91c0ba8ac480ff 0x1fc3e8818106a6 0x14bc02b8037047e))) (q (q (w 0x29e34b80950f9a 0x1abc1de820f02e1 0x29c06b82cb0d1e 0x1f3411f807f0fa2) (w 0x13f44b486e10d22 0x15c34b852f006e 0x26ac0a34037812a 0x143401f805880ff)) (q (w 0x6543eb403f8fae 0x1f3401f87d10f9e 0x19c04a8057006e 0x373c21482ba806f) (w 0x2ac05c80b10686 0xc4471987c107fe 0x210c42381571872 0x1c6c281862f1096))))) (q (q (q (q (w 0x1d9c6b987430e66 0x68c141403f80fa 0x1b84024904f053a 0x238407a823f09fa) (w 0xfc06b82cb1872 0x7e404a852f0516 0x19c01b816f10e6 0x215201fc69700ae)) (q (w 0x128c03f8ce10362 0x30e449b87af0a36 0x19c02b803702de 0x532024c697007e) (w 0x1d0c024829b0022 0x13f46b987af0d22 0x146c03a84a3126e 0x21cc01f807f1872))) (q (q (w 0x19c01b816f03f2 0x4634b8057012a 0x2eda01bc4c30085 0x1f4148828f058e) (w 0x2b84244403f91be 0x2e40d082828093 0xef40ea81a680af 0x104278856c80cf)) (q (w 0x358a03fc52b004a 0x28406184530612 0xb1c47b8da8812b 0x119c2318ae0814f) (w 0x1d7c790868f0f5e 0x12460940ab926e 0x12637787510f5e 0x190c31085411785)))) (q (q (q (w 0x16ec67540bb8c7e 0x35e00886970187 0x82070cd0b0331 0x133c1b7865d129a) (w 0x344c07040218b62 0x2bdc621856712da 0x91c01080d681e3 0x3fe11385ca8043)) (q (w 0x153c07f816910fd 0x24dc3c382791886 0x391c2d880d68213 0x159c6508916821f) (w 0x3564621858d072e 0x65c0c985b31a26 0x4413c810f026b 0x308c675410f8d2e))) (q (q (w 0x1a5c05d8010828f 0xffc61a87148177 0x30d42f4414d908e 0x6642b4814d047e) (w 0x148403e87971a16 0x1a5c00880bb0fa2 0x3c3a0a6c021021e 0x14cc2bb823f0522)) (q (w 0x1a244cd8458829f 0xa441c284f9051e 0x213c42380d7044e 0x1f43c38797029e) (w 0x18bc0088533126e 0x7bc3e886450d2e 0x8408780bb029a 0x222c11f803e8043)))))) (q (q (q (q (q (w 0x14cc2bb80211092 0x1a5c00886450c5e 0x86008869718a6 0x153c07f849f0211) (w 0x391c2ca8af71886 0x9e449b878703f2 0x3c409a86970022 0x84008869704f2)) (q (w 0x7477980c2807f 0x4457b86968177 0x24d408c907881af 0x17a438a823f07ea) (w 0x2e7c2b3863b0bfe 0x342c06b81990b66 0x1e5c290801d1de6 0x9e401f82f100fa))) (q (q (w 0x35e34b80110042 0x4449a81ff0f6d 0x175438a40f183f2 0x42603e87970bd2) (w 0x33f40cc85b31bc5 0x3c468581090bfe 0x148403e879701ae 0x7e40088697007e)) (q (w 0x2ec34b403f8042 0x339205dc0210022 0x2ec43c81ff0f2a 0x4401f8849021e) (w 0x1a5c629802103f2 0x2bdc07040218022 0x344c26a8c42807f 0x4205dc03f0326)))) (q (q (q (w 0xa201fc697007e 0x316c310802986de 0x84263803f1906 0x42206bc0110d2e) (w 0x51c31f87d10bfe 0x9e401080bb0a42 0x2ee008869701ae 0x2ec26c8c7b18b5)) (q (w 0x391a010c021007e 0x89c00a403f8b82 0x5642788430286 0x2ee1138a651815) (w 0x237c148828f14e1 0xa6411f88a901af 0x14cc2bb807d0f2e 0x1a5c00887cd0c5e))) (q (q (w 0x19c15740218042 0x15c17a828f0522 0x1f437086910f2e 0x1f3411f81f909fa) (w 0x4429985770042 0x86008869718a6 0x15e31f80e90cc5 0x1f340df82731151)) (q (w 0x1a5c295897d02be 0x400880210f92 0x2e4c6d440678f92 0xa441ed878708c6) (w 0x24dc3af82d305aa 0x211c11388df1e42 0x18bc299884f10aa 0x4434b802112fa))))) (q (q (q (q (w 0x268416280a681c3 0x22a46bd88df0522 0x2aa053c9370f0e 0x29c3de887f0952) (w 0x1fc3e8844301c2 0x18bc299857702be 0x4434b852b12fa 0x2ae033802104f2)) (q (w 0x89414786890375 0x29c33b868f0442 0x24dc3a88015005e 0x2ac03f87d10886) (w 0x18bc299857700ce 0x4434b802112fa 0xa4331402f84f2 0xbc037828915ee))) (q (q (w 0x9e400886970a56 0x3d4c18340298042 0xfa017c007035e 0x95c2108197060a) (w 0x3134017841b1c76 0x19e295897d02be 0x1fe1bd81270059 0x159c2b98193007d)) (q (w 0x1fc562836f060e 0xfe295897d0512 0x95c18281970e7d 0x14ac20d8e3b0842) (w 0x14003820880ff 0xbc2003c52b00fe 0x740338007007e 0x4434b897d0052)))) (q (q (q (w 0x1ea003c02104f2 0x14c30b8307068a 0x158462c863f119a 0x1a5c010852b000e) (w 0x11e444a40078022 0x1ad41208ee88023 0x34340f9825913d6 0x15546f0828f0cca)) (q (w 0x213442781a30aa2 0x9e44258f1d1dae 0x13f44b489370dde 0x1c03e87970ece) (w 0x227413088928043 0x18bc0038021047e 0xa600382951142 0x8fc3da82f31e45))) (q (q (w 0x3f447e489da807f 0x36a40c881a10b2a 0x269c11382911a1a 0xb1c01f88950556) (w 0x3bbc3da82c3058a 0x8411f802903ba 0x25a449b878704f2 0x1c52010c64509fa)) (q (w 0x11344f585ed04c6 0x155405c80b11a1a 0x213c07d81a31402 0x212c78e8ed7109a) (w 0x1d9c27e896904f2 0xa6003807d0f2e 0x1b8444e82950019 0x1f43cb84fd0d22)))))))) (q (q (q (w 0x7e40148645000e 0x774075400d8042 0x7e4014800d00cf 0xf14421400d8042) (w 0xd4c1d983cd00b6 0x2a7c52486650612 0x213c42a81a31402 0x1e1c4258f1d109a)) (q (w 0x1d9c27e8969126e 0x1c672877700fa 0xa5c3494021801a 0x340038279113a) (w 0xfc00540298042 0x7e2005c23f03ba 0xa416581a30542 0x8fc00588a31126))) (q (w 0x1b84348800d0042 0x3600384fd12d2 0x326a010cc951735 0x11644cd8d0b15ee) (w 0x34ec3e88c95108e 0xe1429980150756 0xacced0186 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1008919578711162911),(1,16644522142),(3,15772106807),(5,91283197575808795699273783),(6,1080990366889304119),(8,8855491124144945102947),(9,66196436765371994835517471),(10,23112671044177187567679647542614966599230538711072),(11,14698537099),(12,130870832172744832287326240),(13,136903090692231),(14,1761313),(15,118211728761036),(16,42041886280971222881502247317470249075),(17,8670938105125566800014),(18,1058472920454586482),(19,118207768846450),(21,4169432588351825379360),(22,76171182131347190535766170),(23,616565172294882412767007105138),(24,391858252256043039),(27,71032915311551844401627270),(29,9187519003931036016754),(32,1058472920454709362),(33,1058466873409659014),(34,1040451924875903126),(35,8523382168580244324466),(36,8356662271034155264641267499720736),(37,76170591488721168286089246),(38,7600878300364150136858),(39,1117024661197520928),(40,1139547611097325646),(41,1085496717980836020),(42,72845898136035275971076235),(43,75264303258652638277075058),(44,995415378846400626),(47,571990863640075441368765554710),(50,4766908537161725260207902129643542),(51,517972784979566625),(53,5801351044659167882822575827714079),(54,1135039059976224800),(55,1058472921126355058),(57,465521978768795551508016021619),(58,10604478497),(59,15052980063894223028256),(62,420),(68,1121498570119069754),(69,596758131850869347945742254194),(70,11437499269896189689875),(71,8338914727846504489074),(72,8338914727845095194738),(73,27506272508047993652527118),(74,6937156081058045269902805508489303),(75,1121513419297931378),(76,1711504755987808315),(77,1121514519010885746),(78,123708950954017),(79,15503909071),(82,134697892593714),(84,309519467786282295960818417695),(90,41376643466475583387001627713860788250),(93,16711032912),(95,156547503022194906266844678020992598204422),(96,2089234281818564469141735863443474),(97,139104932913356),(99,563013182521040949),(100,623994323614131779300587995166),(101,34458333727990772299718682),(102,26390426804238),(103,4766908537162942745316768503562271),(104,3800421124791033266208),(105,62124554706958),(106,96723363439837994205577246),(107,503638508511097504925126089601850137788448),(108,1013430323420315681),(109,132501754617887),(110,13577312604388663763017),(111,20605468108577185647608628124340977695),(113,23576710133417695275835402),(115,1657454962584191024),(118,963870377963151374),(119,139104932995279),(121,990912328974418034),(124,123623216985036756825120782),(127,202317723697256),(133,2170472861072396022579906656485386),(134,1121465033202294843),(136,136905372590204),(137,282277532887434866873424109578),(138,7932514332890752081946),(139,470969905621178990970224987483604441554959),(141,83566574952471),(143,8671010155020405497970),(144,1085496716705767610),(146,37783396119155231135227910),(148,1080990366620844071),(149,986399381619105906),(150,4169450606049607680042),(151,64984374927203939310100506),(152,8486515702034012422344),(153,123709286916303),(156,8855364983771751915550),(157,6490997545790706143305672766152736),(158,479173070185680136428511368532915827367968),(159,136355548889143),(160,1117015863494377505),(162,309521584107537497796823965728),(164,8276094731445308140653526317793302),(165,136905372565618),(168,2332742040212665789989130447609878),(169,1072090532207288853195393327126),(172,1288047087694594062),(175,9298240006267967594703),(176,32040334510305874335195159),(177,1139543212648259791),(178,65893319875757250496249914),(179,9297843592732258730016),(180,1121459535241470002),(181,34760565327021164353462314),(187,391843406298734606),(188,4169401059855831392281),(190,3925353125847526679901291024209511546639015946),(196,120410952900755),(197,1085491219952558233),(199,111234457600773039487164461),(200,222104838832168),(212,8670956117324985417866),(213,1062978718636040331),(214,43433930784799),(217,213860313350159),(218,8670983144970063683718),(222,196819494387753),(223,8855419008822787964959),(224,76473745587089785239273586),(227,69520835506141546326319119),(229,136355549462640),(232,6125867125758188055375005291511852),(236,66194370739048437453832234),(240,1085484072321990798),(242,940939013525975979599879561275),(244,2454451365810391832186183173267483),(252,704545),(253,986350994248163351),(256,71946777681972486200700469567958466566),(257,517249969341432040698140380590894528208968),(258,981853442203189279),(259,5111721883150107646282532538023966),(273,1819516375354712104),(277,132506251944093),(280,1080966175754780784),(285,37480943641132247355310118),(291,12483543095),(292,558506282278354993),(293,127007485247511),(294,102816485367922),(295,14943150779228091572246),(296,409845160357314579),(297,100617327632498),(298,1017931725836279922),(300,517972787932028935),(301,76473745551076932816830579),(307,139104395567159),(311,75263564888932946920488998),(315,2332729673507765141262236626706454),(322,9298239963925561212958),(323,8855364999162297057311),(325,9335137998015014060238),(326,75259875486065663632883750),(347,9150643533480057020530),(380,93695994163116321102151711),(381,20267221033),(389,37783175096029308653264927),(390,886458763679773548575596142614),(404,8265069148673967128607),(407,43985767284767),(410,8670956116774759932038),(421,175657979733983239),(422,1042420474522404676952757035030),(424,4026925088),(433,747746613587538378143910199338),(440,8634067138824708964486),(456,123155906789409),(461,66193153172863779785138198),(463,8338914710249687531634),(466,5111781309109910651151394085429335),(472,76171219020334487509360847),(475,1504246261309063182),(478,1414163272303001611),(480,127008023109782),(498,113251845398550),(505,12987642858157554401312),(521,4169234409074412748826),(522,117112149532786),(523,120410953375858),(526,120410684416114),(529,963886882650996851),(531,32340942624702301068320786),(535,921139219441970303187357696050),(538,8855450580209534304416),(543,1121520566727778418),(545,9298240000217968279584),(551,1558296054712647754),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(560,16644489368),(573,36271058496239748084465688),(580,1585320401323032608),(583,122103721638081965563494414),(619,17594266599438),(621,1771058585456223633422),(624,68722698223645),(634,123708950945945),(636,68462706006797076615730139077420613664),(638,432),(646,8892366595152122929266),(647,43432857034778),(648,424),(649,9298240006267967348906),(661,129208120270962),(663,15436898419),(664,15705333875),(696,139103321702433),(697,8671014676762847412338),(700,17594266632214),(706,58830449360938),(732,118211392774279),(733,16711999689),(735,128100688592944),(740,963870386419859479),(741,1657386792527921200),(743,284742833684348255816680292358),(745,265738768441663502),(759,156547503022194906266844678020992598163462),(764,134155586650226),(765,134154512908402),(766,124258908258418),(778,139104933027954),(779,136905641074802),(782,19109721485375612037220242445979303946),(788,7018337715373481954044637315301468),(790,4316916457403008253991),(805,1711436585663037532),(806,1711436585663037500),(807,1711436585662906428),(817,9187537018878160076914),(820,4612194984015327363104),(821,563013732344275036),(827,12987070831176561827872),(829,213856219643910),(830,8486466158039661658246),(831,216055242899462),(833,213308745809960),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(839,68723436552224),(840,3547451),(841,136355146809450),(843,2031671),(855,68723436568618),(856,571990864304198780211976994847),(857,8633787858466026315806),(859,563003285641232413),(865,3186987),(867,3350827),(870,56628540162062),(872,4169432579003291844622),(878,43432857034774),(880,3547447),(881,53332488618016),(882,3383611),(883,3416379),(885,3800263490556664102922),(891,3547457),(895,218258695880776),(896,222656742391880),(900,3318087),(902,517972787932479526),(906,63779392733266),(908,3481935),(909,3514703),(911,1139543212648112304),(920,3449175),(921,3514711),(924,62127708831775),(925,3318105),(926,9298240005718076661856),(927,623994324019996184319509495980),(929,3514715),(932,20771520163811004558456401839370944518),(935,10551929453568162258970),(937,563013732679770189),(943,563003285842886688),(947,3449191),(948,3481959),(954,3383659),(955,3416427),(956,3481963),(968,1040445317067300887),(970,3416435),(971,3449203),(984,9150287688078612226075),(986,58827899101234),(988,76171514199766513923932342),(990,68727060520992),(991,517972787932512298),(993,3221569574),(1020,1058466322847948881),(1027,856720400505552597449374777372),(1044,1135033560404377661),(1067,1008919576832491553),(1073,1135020366264647741),(1082,9298212975317508284491),(1088,56628540211214),(1094,70730646958599258543751206),(1103,31133049948876931300982798),(1106,1058470171944542394),(1110,515045622238861879591110434838),(1112,1139531115805499549),(1115,3383583),(1123,2941215),(1124,7018293141067373108565363972071506),(1126,1058473471284658290),(1134,136351656951838),(1135,7583793184),(1142,118211460325511),(1145,3547423),(1148,1360143716006101034),(1152,508966138500579360),(1155,1360145915297792014),(1159,842271545871089778),(1161,8892366588004559020166),(1162,1549697656571709014030),(1170,3514721),(1173,9335043406478376927403),(1174,12987070831177165439005),(1176,707150362641645626),(1179,413),(1181,8264992611671437213754),(1185,1139543212648005808),(1189,139103322218696),(1191,120410953269362),(1192,1032479775976032704315389599826),(1193,3481903),(1194,12175256457150223441930),(1197,856757880895007686586643243027),(1204,3547439),(1205,164380478373928),(1206,139103053766856),(1207,9150593984536427307062),(1209,3416445),(1210,3514655),(1211,128105185640615),(1213,136354475720800),(1214,16980582514),(1218,1139547610090455154),(1219,1062978720179241074),(1222,3416411),(1223,22669388493836525815160855),(1225,1288072926284996630),(1226,139104932921458),(1227,2914918868503589281814),(1229,1837521980254511180),(1232,15200626076826045120544),(1234,26297162157928485549760526),(1235,1035930179346415677),(1236,53332488683552),(1241,1053962165612404779),(1243,8265123215508995563547),(1246,118211795673235),(1247,123709823377561),(1250,3481969),(1252,1135030266030686301),(1257,846816880043695580120248672326),(1260,63779392602162),(1262,113808983597131),(1263,1504246261309030431),(1268,1918659564040838266886),(1269,3947837442596651810822),(1270,11585690271164783878194),(1271,1360145915297710094),(1272,136355146186807),(1278,132505379938511),(1280,1612345298024710199),(1284,8671005666816961405067),(1285,986406529451647123),(1286,1139543212648317098),(1293,1999030),(1301,29319698112917294823981070),(1308,1058466323049865370),(1309,1950085029078229006),(1310,1966129),(1313,16711852146),(1315,986406529451376754),(1316,1657393389933256784),(1318,123709890977992),(1330,2039913),(1333,1058472919313989746),(1337,15101173920),(1339,120410952876146),(1341,1017933926604423282),(1343,1058466322915647686),(1345,120410617782426),(1347,139103322112200),(1348,1017933926738837618),(1350,1288072926217846806),(1351,563003285842837578),(1358,157783609909262),(1359,13356005721448725102666),(1360,9187559539076192723097),(1361,2029340028483095576582),(1368,1139539913509396685),(1369,1139539913509298381),(1378,1058470170803519626),(1379,129206643695786),(1388,1058459725509836934),(1389,58827831918618),(1390,114363102478471),(1391,968389382498762887),(1393,936862531476611143),(1396,1035946125889749192),(1397,1008926173902356513),(1402,96723363809133163582980128),(1403,16711999657),(1404,1121523315976364201),(1405,1121520564311597170),(1407,71032952232058840738758770),(1423,36272091640008665385730100),(1426,986403780672577675),(1437,1121528814205984976),(1439,124259109585010),(1440,1139547609620979900),(1442,9298244509318241714380),(1446,224858516987944),(1448,26297235985448724523532298),(1452,4206335084793312657414),(1454,12765664862997775466522),(1458,9150638968851158327395),(1459,1013430327111688306),(1464,4243233078744013463607),(1471,14428987415),(1475,111834161457776018038775858),(1483,936862535234707471),(1487,9335174027361318961352),(1499,69953138594112420575669741950050074664),(1514,76171477279255118197964914),(1519,1139534962686836850),(1525,1085496717980950733),(1529,198465338834984),(1535,139104932995150),(1537,127008761258150),(1541,62129386946608),(1542,118207768879242),(1545,175925887369248),(1548,47834259308566),(1556,10604445729),(1559,139100906021032),(1571,1058466323184050376),(1572,12618090908207934595091),(1573,1085496717980852429),(1574,1121523315976560841),(1576,4611951757196500664346),(1577,16712081639),(1578,16712081609),(1580,16711590002),(1583,1441220604195110944),(1586,16711819465),(1587,12987016787981637378080),(1589,9335174029561348718773),(1591,1612416766616059942),(1593,132506251927705),(1595,16712081577),(1598,61484056214735868180431193447038640172),(1602,130306826453197),(1604,4612203994514123972650),(1607,9187537021627811831922),(1608,195166803951656),(1612,16980582613),(1619,13651153627726985224245),(1620,9335137993614417010803),(1621,981902930159935603),(1629,10551929453568162258958),(1634,1612416773058781282),(1636,7707625170669437038695704552898632),(1639,1121520566459342962),(1640,9298244509318241714379),(1641,12765556771658379026443),(1646,1139531665762771132),(1648,138550948626493),(1650,416),(1652,17531416866987303042629638),(1654,136351925583930),(1655,8855419042361449373723),(1656,7261726632732959085979889155498082),(1662,136905574113449),(1665,10994750418568285085706),(1669,16980582581),(1670,166033839439910),(1682,208915598639157),(1683,26038665265),(1685,1824007878944710662),(1687,27112407089),(1692,1121520564580032626),(1693,1040455773166624950),(1694,1058466322848489614),(1695,1504245711217672223),(1696,1040448076048335047),(1700,131956429406289),(1701,309520375144662246738926862376),(1704,66194370657973198062354454),(1708,1058470170803470504),(1710,123709823385681),(1711,9335038901779036323954),(1712,1139547610023600335),(1713,1040455772025569414),(1716,1040455773166624934),(1717,1657439569421631536),(1718,1139547609687761010),(1719,1035951071812124711),(1721,428),(1725,138554572242993),(1729,131955220398129),(1731,129207784546474),(1732,10603847695),(1733,13825720335),(1736,12617969311018801094687),(1748,911160140858078926697694363692),(1749,120410952753266),(1752,1099002568590942322),(1753,1058473471284396146),(1757,1139539913509134509),(1758,10552240204141474078734),(1761,32340684329751772506767375),(1762,12987052816778924843040),(1768,1139547610761625714),(1769,8634112154473641828406),(1770,1139531116543623282),(1773,1085496717980688557),(1776,175929444237344),(1779,76170591758938245439946782),(1784,1049459124130234482),(1785,1121528814205984944),(1792,1630362445917470779),(1798,1121524415823773900),(1801,1058466322915647630),(1802,1139534963089514610),(1805,1085491219281461263),(1806,136903627784393),(1808,15033679905),(1809,8855364996965891448886),(1810,123709756276893),(1811,927841589400092687),(1812,3099395317539383951375),(1816,1058466322848104590),(1817,13208337187767973437495),(1821,8338910223695174844530),(1823,3579060206902842753046),(1824,1099007517198532722),(1830,9298240006267967209642),(1831,819702963084976154),(1833,1008919576832638991),(1839,8670960626971792859293),(1840,1058466323049701515),(1841,9298140911124588765262),(1842,1080977170870697999),(1847,8855473096552094556231),(1848,8486430102296889712670),(1849,8486322015906839584791),(1850,103972048137830297382748184),(1852,1035941176207327271),(1854,15436529703),(1857,9187564043226314096808),(1862,1121528812393848946),(1863,69520835506102512187211790),(1866,463914196288331787),(1869,58827899101210),(1870,1117019163639873575),(1873,563008781253271600),(1876,747734221765796387574675292166),(1877,517973337956999210),(1879,11437373171306787553299),(1883,2914801757321091604502),(1884,2039925),(1886,9150593986729276547159),(1891,91284894117785883143143462),(1895,896339319089276680710371368990),(1900,1747562685635420198),(1902,1751932692720738310),(1904,41875732783973988844894913459260096719),(1905,1139539912234213546),(1906,1085496716705767594),(1907,1085496717511073962),(1911,517972784979566618),(1914,1630361895557537869),(1915,1751930493697449994),(1918,123709823811791),(1919,517963990832963606),(1922,891425031574052344718489354278),(1923,767614100285683726121861111835),(1928,222653185146895),(1932,1918659564041710747663),(1934,8634112156672665083962),(1936,563003285842821152),(1937,11142315362309506523184),(1938,1414189110893436978),(1942,4612212999513684181024),(1945,4125806661722910735585412702219999988033052682),(1947,1010267275345448851108805279782),(1948,7261399777570449922909246547361830),(1953,234214120738668559),(1955,136351656935452),(1956,27504981055796855435386886),(1957,27202970889757340920266758),(1958,104576326557677776622018591),(1964,13208332681419566997559),(1968,10470006845),(1978,10551929466762301792281),(1981,8855256872091256086551),(1982,9335110971468507898056),(1988,2031798),(2001,12027736552154121953286),(2004,4612122918723365871656),(2013,13208386729564038815799),(2019,136353267761230),(2020,1139540462795194525),(2024,1824007880823758854),(2025,1040430481513177223),(2026,936862535504150543),(2037,1080992565912535083),(2048,9298275991627162722397),(2049,9298086840441269624910),(2052,9298240005716868702286),(2058,9298140900131283918875),(2065,1135035761441079339),(2067,1058470170803527819),(2095,128650578813027),(2108,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54424818714e5 0x36a200acced0186 0x2154014c59705aa 0xa4c14787e9002a) (w 0x89c14888df052a 0x14c413c884d109e 0x24dc3c3800d0a66 0x25200ac247000e)) (q (w 0xfe0b687d11336 0x60c4d08fc71ad2 0x3d1c27c819b00b6 0x241c230868912f6) (w 0x89c14882951a1a 0x1ccc49b87870a66 0xb2427e89691ae6 0x9e402782c7058a))) (q (q (w 0x3bbc07a813f03ba 0x13e29882790d26 0x1e5c11f80d71139 0x29432c407b80fa) (w 0xcc2ca867b010e 0x241c3418da90342 0x1e1c11382911a1a 0x77427e8969126e)) (q (w 0xb1c16282c31dde 0x41e203fc23f0f6a 0x1f6a04acb410846 0x1ee317807b00fe) (w 0x1a4c09f829500fd 0x14cc322807b04f2 0x1ee00a8007001a 0x1fe44e87bd1145)))) (q (q (q (w 0x219c0c1809f007d 0x18bc27c89a102ce 0x14c413c8443009e 0x1ccc3c3800d0a66) (w 0x1a444f682471ae6 0xa443448eef01ea 0xb1c16289371152 0x35ec483805b0f6a)) (q (w 0x1fc11f81dd0d5e 0x13f44b4801500f6 0x13244df400d800e 0x3f44442800d0ffa) (w 0xa4c68681910342 0xb1416388a90522 0x3bbc3da89ed0d5e 0x8fc03d807f03ba))) (q (q (w 0x1a444b48247002a 0x1f62006c00709fa 0x563e6800700ce 0x9b4635400d801a) (w 0x1c13c89850382 0x2b4754403f801a 0xb543c38da8809f 0x89c46f8937051e)) (q (w 0x9ec3e14067852a 0xb0c79282350492 0x38042ca838b1ba2 0x33942c286910eee) (w 0x14843ec81dd09fa 0x1c3228697007e 0x363f087cd001a 0x1f640068a3d1d45))))) (q (q (q (q (w 0x10d2006c0070f9a 0x27ba01fc51f18ca 0x349c11e827b0366 0x13f44b483510f6a) (w 0x2fcc2af407b851e 0x75c11088f8814b 0x2ae57b8e82814f 0x1b840d182f90519)) (q (w 0x27a206bc23f09fa 0x41478382c70342 0x77456d87b50202 0x1b844b480d71126) (w 0xef206bc23f09fa 0x3abc068867b05e6 0x3b6413787d10172 0x1b844b481a30506))) (q (q (w 0x34611f84fd0d22 0x31405e809510f5 0x16c007816d1fa2 0x64448387c30306) (w 0xb0c16382f3134e 0x77456d87b501ea 0x1f2406888930fe6 0xa3c149829101ae)) (q (w 0x13f44b48007047e 0x1a5c4be86970f9a 0x2ac2988994801f 0x1c13c800f0ac2) (w 0x31f2007c697001a 0x540074095814e 0x3ce2007c69712fa 0x2c3e640158522)))) (q (q (q (w 0x1f6400784fd12d2 0x36c3e4400b800e 0xc246378cd0817b 0x3164fe81e1078e) (w 0x176c2ca8eb90c99 0x1f82068c14b07c6 0x27f477040d7801e 0x5f40a4807681c3)) (q (w 0x1a240d186771d2a 0x1d44444889310be 0x35cc39984fd0dc2 0xa3c34782250442) (w 0x5243274077926e 0x1ec2fc885b0bfe 0x1ed4119827d0d12 0x10fc3e880e100ee))) (q (q (w 0x1d4429682790122 0x1a5c0068d730e66 0x8843d782cb0016 0x35c147868f044a) (w 0x1f34003800f126e 0x1ebc16580d080ef 0x24649b868f043e 0x346444810d10f9)) (q (w 0x1ec42d810d10b1 0xb2c03b809101a2 0x2c006869701ae 0x1f12005c7cd000e) (w 0x79203bc00d0316 0xa4c03b87d90456 0x343e682470016 0x13f434889370f5e)))))) (q (q (q (q (q (w 0x1c0078d730e86 0x226c17b8f228017 0x1dc17b8ea280ef 0x13f44b487d90f9a) (w 0x2e0058007001e 0x1f8203bc43f01c1 0x16546f9821f1d46 0x33943bb87cd1c02)) (q (w 0x9e43dc85210fb2 0x2c003800f001a 0x81c41040078d2e 0x1f2a005c8271032) (w 0x5c1cf400d800e 0x1d7c06e8202801f 0x211c2cb84a91e42 0x213c42588551092))) (q (q (w 0x24dc3d78787109a 0x864b6802080f7 0x2466558d61150d 0x35e62a89bd060d) (w 0x2b8a04bc415012d 0xbbc00140e9879a 0xbbc00640eb801a 0x25a4162836281e3)) (q (w 0x3ee11384fd11be 0x2224445810583ba 0x169c07f4109800e 0x19ec341877d0aaa) (w 0xb14163806300ba 0x237c06980791342 0x21ec43f8009044e 0x43649b87871e9a)))) (q (q (q (w 0xb1416382a90181 0x89c46f8b5d00f2 0x209c411881f0012 0x3d3408688788183) (w 0x2b144c683530182 0x96c3e88a0919ca 0x3400d86451566 0x14bc452857701d6)) (q (w 0x6fc3f040c18f9a 0x43e29788a5021b 0x22943e680c10016 0x25f407540c18a5e) (w 0x3ac060897c8233 0x163c0e98412824f 0x47467084ed190a 0x107404b8a3901ea))) (q (q (w 0x10c3ed800904a6 0x3ac00d801706ea 0x4360868284812f 0x25c3e980a90fc1) (w 0x343e687d5044e 0x1f243ed80c1024e 0x25b40388d3c812f 0x2fa054c0170086)) (q (w 0x34c13b806302aa 0x213c40c8849108e 0x3b8c06140bf8756 0x14cc00380fb03a6) (w 0x1ac443f40c181d6 0x304413888b023b 0x2a404f87d1017e 0x15dc075800d0036))))) (q (q (q (q (w 0x266a054c0970a66 0xcd43e380d501f2 0xf1c53f805b063e 0xf341ec89750dde) (w 0x26a43718d73126e 0x128c04f87d10886 0x6c1ba80430fb6 0x2a404b80eb001a)) (q (w 0x110c35888848087 0x10c0548097037e 0x2a43e682850f9a 0xbc56c8d588087) (w 0x14ac57c8c4d15f6 0x3400d80970086 0xb2446f402f81d6 0x13740b28231100e))) (q (q (w 0x145c4c683530946 0x28246b08ce5158a 0x3ac01780910fa2 0x1f32021c52f114a) (w 0x1f341428043021e 0x1b2021c1190086 0x3ac006801b036a 0x1f32036c043005e)) (q (w 0x10e021806d021a 0x10c3e680c10fb5 0x6c1ba803680db 0x45a01bc0eb001a) (w 0x34c2bc8ce5131a 0x6fc4549015110a 0xeac03687cd050a 0xdc04f87d10aee)))) (q (q (q (w 0xdc037802f0086 0x3884017c02f0086 0x10ba017c02f013a 0x1747888ce90f3e) (w 0x1e54132803780c6 0x1e467288df01a6 0x18bc0038f1d0012 0x3ac00d87db005e)) (q (w 0x42a021c017001a 0x1f6400481dd00f2 0xb14163805d03a2 0x13f446f85d312d2) (w 0x6c3ed8227000e 0x3ac017800d002e 0x1ffa021c6450086 0x3b3c16485951f92))) (q (q (w 0x10c3bb82c31032 0x1f6c0178ce511be 0x322403c8dc28087 0x215400480d3037a) (w 0x1d9c426884b1e3a 0x1b646f826500fa 0x17481186eb0f85 0xb1c3de81d100f2)) (q (w 0x99403680090ba6 0x1c27e88df12d2 0xa1440c406d844e 0x1f6c017804300da) (w 0x5c00680eb0036 0x101404085ec80db 0x1e54132803704a2 0x211c67288df01a6))))))) (q (q (q (q (q (q (w 0x1c42788191e3a 0x25e01780eb0c5e 0x21f42f783390631 0xaa4446853d1816) (w 0x6443e1855503ba 0x1c1c03e87670dd6 0x1740318f110cfe 0x1f4455087f48153)) (q (w 0x2b6c2bc80af0146 0x28e07582430202 0x99416380a903a1 0x1c11388df0ba6) (w 0x2a627e89690756 0x33bc17d80df0565 0x2a47f5889d0022 0x13f437389690146))) (q (q (w 0x34075862f19ca 0x28e0368097005e 0xd8479940a98c8a 0x994163819f0f2a) (w 0xd443e18ce50b0a 0x207c412822703ba 0x2a441388230d66 0x3ac3178645012e)) (q (w 0x352a054c06d005e 0x75c33580dd07b2 0x237c13281bd0952 0x211c64485971492) (w 0x2134427884b1e3a 0x28c3c38767037e 0xbc49b807d0886 0x2e054806d0016)))) (q (q (q (w 0x3ac007c01b001d 0x25f403d406d8a5a 0x1fa03dc0eb0c5e 0x464051d0150196) (w 0x1c036807b037e 0x3ac007800c80db 0x2c036400f8a5a 0x2e3e4800d005e)) (q (w 0x9da014c2650051 0x84423861d02aa 0x27c3e8802910aa 0x378411380d300ba) (w 0xeac426884f1092 0x1e1c37785330c5e 0x3ac2988c4d126e 0x27c010902280db))) (q (q (w 0x1c3ed87bd01f6 0x3ac2988c4d0a66 0x1ac44d980fa80f7 0x1ec08e8533000e) (w 0x1b6299806d0212 0x378411380290111 0x14cc317884d109e 0x3ac49b87870dde)) (q (w 0x3ec4be902280f7 0x3ac29980070f7a 0x2c036807b0fb6 0x414412406d805e) (w 0x14cc0368819104e 0x2e01780070016 0x37a036c02f0fb1 0x25a40ee852305f6))))) (q (q (q (q (w 0x744036808989fa 0x237c4b482c5058e 0x1c021809709fa 0x191401780eb0c5e) (w 0x33741e34097844e 0x16c099894b060e 0x237c1618c9901a6 0x2c07580970b76)) (q (w 0x1fc044889a812f 0x3ac31787bd11be 0x1f6c04b87cd005e 0x317c81180fa80ff) (w 0x24dc37782270f9a 0x1f6c04b807f0a66 0x3c03fc02f000e 0x4054065400f805e))) (q (q (w 0x1f343de80a2812f 0xbc03f897d000e 0x3e3ed800f01d6 0x10742fd86171df9) (w 0x24075800d04a6 0x3400d8017149a 0x1ea051c0eb0b76 0x1ee03f800f005e)) (q (w 0x97c1a08437163d 0x24042c1864d0712 0x165c3348f251492 0x25cc4e2806d03ba) (w 0x1bc437986e50eea 0x1f841658c5f0dde 0x1fc075897d0c5e 0x3142036c22700f6)))) (q (q (q (w 0x3fac67788a9147a 0x3c051807b00da 0xbc075807f12fa 0x14cc021400f8016) (w 0x209c003828501f6 0x2064017882503ba 0x90c2f64043801e 0x5ac1ff87950dd6)) (q (w 0x33943e1859b06c2 0x1acc75587bf0fa2 0x2c07588230122 0x20940ee8827044e) (w 0x10c40f8819005e 0x14cc07d400b801e 0x10c00582848087 0x20940ee8827000e))) (q (q (w 0x2e0078819005e 0x2064005897d0509 0x3884005c0eb001e 0x444005c00b013a) (w 0x1f34102800f81d6 0x2a017c52f114a 0x10e1d580eb00a2 0x19f2028c0891d35)) (q (w 0x6c1f1807101ae 0xd4c3df87d680db 0x77400d800900da 0x176c10f85d280db) (w 0x3aac678859500b6 0x77403e87670a46 0x3c441a58edc80f7 0x34bc2138d271d36)))))) (q (q (q (q (q (w 0x226c063868f0596 0x1b4004807900f6 0x6c3e687d903ba 0xbc075800b001a) (w 0x254200dc0170086 0x1c8437f842b0c0e 0x12a419f8ef507be 0x21544238f210ebe)) (q (w 0xeac42688491e3a 0x344451406d8eee 0x4054028889a80f7 0x1ec10280eb0c5e) (w 0x2c2e18ce500da 0x3ac021802f0036 0x6c62980ea8037 0x52c005401b8016))) (q (q (w 0x6c005812101d6 0x14b40478076805f 0x64003809680a3 0x1c27e807b03ba) (w 0x6c021802f00a2 0x1f34075800d0016 0x1e075800b18a6 0x1f2200cccd1078d)) (q (w 0x128c04c4007800e 0xfa467289730a2e 0x3ac0058007001e 0x27471080078f9a) (w 0x1f3c003c0f1000e 0x1c14388188017 0x3c2e987c8801f 0xbbc0038a3d1b16)))) (q (q (q (w 0x3dd43e2400d801a 0x1c01f8e20801f 0x3c400680eb02de 0x60038000801b) (w 0x36f200dc0590a19 0x23cc3e6800b00d2 0x340008c7309fa 0x1c62a8130805f)) (q (w 0x2c19783cd001a 0xf94050845f0612 0x60018001000e 0x1f3c6b98975001d) (w 0x43e8802f000e 0x340018c530f92 0x405e800c8003 0x1d7c420400181e2))) (q (q (w 0xa8c000400392de 0x226464488ae800f 0x934000400b914e 0x3e16c8000801b) (w 0x2017c1e70001 0x243c000403f83d6 0x14609180008087 0x2036c2c10001)) (q (w 0x1c0f1407785ba 0x1fe175800080f7 0x2044c2ed0001 0xafc000408f857a) (w 0x25e15c80008123 0x24ea04cc2db0001 0x1c49840a3800e 0x2fe09580008153))))) (q (q (q (q (w 0x2060cb250001 0x398400040c79a72 0x3460038ec68197 0x3d2a06ace150001) (w 0x30bc00040d7800e 0x37e003811281bb 0x2075d0270001 0x376c00040f19b76)) (q (w 0x3ee12a800081f3 0x2080c0071a05 0x282c00041059cbe 0x42e45880008213) (w 0x2086c0070401 0x1c0b0400180e6 0x43e003815280e7 0x24aa003c007006d))) (q (q (w 0xde03b810b09a6 0x2040418dd30bd9 0x2d9444c4077815a 0x20e464488408103) (w 0x20d479088408217 0x4f463341119c46 0x6466283c88227 0x42c41e40198a46)) (q (w 0x3874574410b9076 0xffc0184117882e 0x1f444e98ebd12de 0x71a018cd730e66) (w 0x89c686821911f2 0x2c14a810a8233 0x1cc0ac400b8d26 0x144c036411d89ae)))) (q (q (q (w 0x48e119806c8243 0x49e11388f90fad 0x4ae00080791d51 0x49c098c1d3042a) (w 0x237c13282c30522 0x254c27e8a3b00c6 0x1a093c2270a22 0x3fc09685371892)) (q (w 0x343411389370f0e 0x93a096c51112a6 0x7f40c886eb015e 0x14444a98d0d025a) (w 0x28ec02e88df04ca 0x6e4098822709fa 0x96c41a81990fa2 0x20c45598e3101e2))) (q (q (w 0x16c03181271072 0x18bc29781ad1476 0x25d427e86451f12 0x33943ca8d730e66) (w 0x994161851112a6 0x342057c22711be 0x4d60f9812d92d6 0x205c0d188f90522)) (q (w 0x254c2bb80af1046 0x89c46f82650a22 0x74c04281d8815f 0x9440008579106a) (w 0x20ec003807900ee 0x18bc51d81271ba6 0x1e5427e86451f12 0x237c13282c319ca)))))))) (q (q (q (q (q (q (q (w 0x4aa003c0af044e 0x220414881d304b2 0x205c41281a311f2 0x99405780071046) (w 0x254c46f82270586 0x25ac08040078a22 0x3aa41a840af83ea 0x1e00387da824f)) (q (w 0x15e416a8f4910f5 0x46413f889b02be 0xa4446f87c311f2 0x89c0698063051e) (w 0x4c408cc51112a6 0xb0c14780d300c6 0x14bc11388df0522 0x4ae3e5851112a6))) (q (q (w 0x1a0c01a86c300f5 0x343410d82d505a6 0x68c11388df0522 0x4ac4118817105a) (w 0x4ae2bb851112a6 0x4c644980291135 0x3aa40e980790001 0x18c09881a311f2)) (q (w 0xa4451d82c3051e 0x1e1c27e822711be 0x4f62888953126e 0x1c3402d80e91c4d) (w 0x34c5248a9f042a 0x21046e9810b1076 0x33943bb813d1072 0x206a074c9370f0e)))) (q (q (q (w 0xeb410d83531faa 0x89c54f8309079a 0x68c359870d1492 0x208c40b8825105a) (w 0x1ddc3c3895301d2 0x4ac67289370a22 0x29c00a40e98c5e 0x1f6a00ac011113a)) (q (w 0x1e7c4800701d2 0x482074c5711c41 0xa0c686823303a6 0x7e429780b71cfa) (w 0x1a2c28889530f96 0x42e3ed87c900fa 0x90403189eb0fb1 0x3434141821b0522))) (q (q (w 0x2dc1138e7d051e 0x14444a987cb03f2 0x2e5a090c07d0d16 0x86c1848e71079a) (w 0x1c345248227153e 0x209441686b30346 0x3a408581211046 0x14443bb878712a6)) (q (w 0x1f2c0fc8ce5126e 0x1c32003c0070fb6 0x27aa074c9f10476 0x47403b80b3044a) (w 0x35cc4ba84d71102 0x4ae03e828f0f2e 0xa540f9808118f9 0x3a4095821106a2))))) (q (q (q (q (w 0x1e5c28887690b86 0x74c091408180fa 0x6b410f871e81d3 0xa2c3e48bff173e) (w 0x14e07780530b56 0x170c3ec85230129 0x14443b489530c5e 0x19143eb807d0f2e)) (q (w 0x14bc7c480530f96 0xa544574053800e 0x35cc4ba811c812b 0x77c3438f36823b) (w 0x1b3403b80b30386 0x1f43cb84d71102 0x14443b481a30a76 0xa0c05b828c80ef))) (q (q (w 0x48e03e868b0346 0x68c29d81c51e09 0xf3470d83f2827b 0x4fe02d8e310792) (w 0x19ec1488d27024d 0x4744a9805d00c6 0x48c11b82410aee 0x3e243eb81a30a22)) (q (w 0x148c03b41278f92 0x417c09e4077823a 0x9047888771027b 0x1da431785c30246) (w 0x18bc2e180770a22 0x2920a3c7d70287 0x220436681c303ae 0x126c1fa8714814b)))) (q (q (q (w 0x12c2bf84cd1e5a 0x386c1a98de71042 0x31400c83cb079a 0x209428887790ed2) (w 0x16c41186b3105a 0x329c05280199b16 0x3eec5008309067a 0x209441686b30346)) (q (w 0x1da43cb81471046 0x170c093851100fa 0x1c7c4862f00a6 0x25ac03d404b8f96) (w 0x1c06d804a80a7 0x342c7c440078f92 0x65c726404b800e 0x67411287c2814b))) (q (q (w 0x1f6c2978118818b 0x14bc02580a503a6 0x4d4686404b800e 0x29611388df0522) (w 0x12c41188270346 0x14444a9800704ba 0x38a025c7cb0aee 0x31ac7c44119867a)) (q (w 0x38c0a84135801e 0xcf40ef85550e72 0x1c3428887691f76 0x2c0e581478346) (w 0x174029400b8d26 0x343409581f3028e 0x14444a988df0522 0x2c31780150346)))))) (q (q (q (q (q (w 0x254c12e81a3026a 0x2262005c5110ed2 0xa54161813118d6 0x2c44a822711be) (w 0x17b2005c9370f0e 0x27ac12082830106 0x89c686888104b2 0x1acc0d18fbb0aaa)) (q (w 0x2c4118827104a 0x14443b4895304ba 0x1f2c03e87970d16 0x1f0a005c0070096) (w 0x254c10c40158346 0xb0c609404b8a22 0x74c091823300da 0x14e49b86ef002a))) (q (q (w 0x1c12e85cf0245 0x884112805d00c6 0x1f5c0298577023a 0xa4416a812c80a7) (w 0x14444a981a306a2 0x232041c577012a 0x8844f4808d815a 0x1740298083044a)) (q (w 0x1c12e811d00c6 0x1f434581a30aee 0x52029c7c90fae 0x28344a181d3043e) (w 0x14bc3eb8053001e 0x14e3e5800b000e 0x18c34387730279 0x18bc0d185c3011a)))) (q (q (q (w 0xc2400c4035806a 0x220401a88250e1a 0x1a2c2888769002a 0x1a5c3eb81a300fa) (w 0x1da00cc00b00a6 0x170c12e808d1e86 0xd60d1807d0d16 0x1acc11282211e71)) (q (w 0x1a5c3178019006a 0x2c2e1800704ba 0x68c02985110ed2 0x1a45ff40198fae) (w 0x170c31787c900ee 0xd404087c8806b 0x1f5c0d180190c8a 0x2e3e580530016))) (q (q (w 0x42c0054019817a 0x9c450d40358032 0xd4003800f00da 0x74c51e8014806b) (w 0x1f5c00c87cb006a 0x54090800a802b 0x29244ee881a806b 0x1acc4168b71153e)) (q (w 0x1e1c3ed8035104a 0x642888779126e 0x1f5c440805b03f2 0xbdc00587cb002a) (w 0x6400a81350016 0x4943ef4007800e 0x5618684548017 0xa44147827f1d51))))) (q (q (q (q (w 0xd651e821a8033 0x14e38d89250225 0x38a03bc1270f95 0x3eec38687df0aae) (w 0x1da40a181a30fb2 0x154c07140818a22 0x68c3ec8fbb0e1a 0x280408c853a8107)) (q (w 0x68c28887690022 0x14443b480810106 0x56402e85790a1e 0x1f5c07a8d7312ea) (w 0x2372008c00700ee 0x1da47dd854f0c86 0x4441188250a22 0x237a008c7cb00ee))) (q (q (w 0xf044308d830032 0x1d3c05080ad0fa2 0x23cc03480630af2 0x37200cc4fd12d2) (w 0x74c0a8806d0372 0x13f437082830466 0x314111821680db 0xa0c788825f00da)) (q (w 0x13f44b486e1011a 0x1e1c6b588ac80db 0x1745514077926e 0x18b2040c19d00c6) (w 0x11444ec84330676 0x20404280871892 0x85403b859b0b32 0x35cc399806d0426)))) (q (q (q (w 0x1f443ed815501ea 0x1b60088019013e 0x1de3b8818f0321 0x216400080371009) (w 0x3c44127807901ee 0xa3c1618c6b00ee 0x3f1c14a88df0522 0x24dc3c3806910c2)) (q (w 0x55407a84fd11e6 0x21f469580768003 0xa446268021051e 0x2274349829511be) (w 0x64000809f00da 0x18c29880110a66 0x1a5a000c9370f0e 0x92a00cc5310156))) (q (q (w 0x13f447985790e9e 0x4400c80008043 0x13f44b480348003 0x86a00cc4d704fe) (w 0xa3c4f5403584fe 0xd4112827f043a 0x25a405980ad006f 0x43ec84d709fa)) (q (w 0x3f1a000c7cb0f92 0x9f45db406d8dba 0x8841128295051e 0x15dc32281ad00fa) (w 0x4403685331f8e 0x2b1a03cc0010f92 0x32a46328307012e 0x158431d822d0c42))))))) (q (q (q (q (q (q (w 0x1e40558df31676 0x4400082670b56 0x6600c87c880f3 0x1f4203ccd8b00f2) (w 0x3e8c6c8408182ee 0x1c2478884031892 0xa3c399878700ee 0x237c6b989370522)) (q (w 0x2043ed808380c6 0x18bc04f87d101de 0xeac3e480110a66 0x27c008408580f2) (w 0x1f24040808780f2 0x20e14a8082811b 0x44299808d0396 0x21403c83ab0f92))) (q (q (w 0x1ec2046c0870fa2 0x1bdc14a88830276 0x2340b184fd0af2 0x21404387d1016e) (w 0x4400087c900f2 0x149465340018f96 0x1e669587611a5e 0xfd410e82810bd9)) (q (w 0x3b9c541852103a6 0x1e5c27e896917d6 0x116050804500fa 0x25414a80791105) (w 0x56401a80f5008a 0x2cc4ba89690f2e 0x135c6b984fd00fa 0x314c04085770a66)))) (q (q (q (w 0x1f2400c80010022 0xa3c69340199b16 0x34fc1af8ef7008b 0x89c44e845f0612) (w 0x1f4438d80a1006a 0x135c6b989751976 0xd600c84fd12d2 0x362c01a80d310c1)) (q (w 0x14c43dc8696806b 0x640008011006a 0x1e4426b40198f92 0x4404f8018806b) (w 0x1f6c1d5808280f3 0xd429980790fa2 0x122040c0110032 0xd400c404988c6))) (q (q (w 0x11427040358022 0xffc44280d70cf6 0xc243e88c4908aa 0x55409f8e3100f2) (w 0x84399892501ea 0x400c80811ae6 0x18c02e805b0022 0x1fe42444021806a)) (q (w 0x5c03290010012 0x1f7c1cd897a806b 0x14c469d87d1016e 0x1161d885310f72) (w 0x1f843e982510015 0x1ee426b8063008a 0x1f4405b80010102 0x6401085311a76))))) (q (q (q (q (w 0x63e587c90022 0xa42ac8fa91b89 0x292446f80ff07b6 0x1e1c6b98925044e) (w 0xcba005c597126e 0x461eb86dd16fe 0xa2000c07f0001 0x6649b88df0f0e)) (q (w 0x872007c00f18d5 0x18c092402180f6 0x1bac3618020808b 0x25a451d82211a4e) (w 0x89c01487d88043 0x24dc3c3862f11be 0x1ee1bc80ea80f3 0x9042018b871891))) (q (q (w 0xe40cd81a101ae 0x394c546804b0436 0x1ccc4ba80b710ae 0x1e5c27e89691ae6) (w 0x36401cc1f900fa 0x5cc0bd816f08fe 0x20600087db044e 0x5a402580f501d1)) (q (w 0x2bac0518e53151a 0x19142b8839110ae 0x7e46b98975016e 0x153c08085ca8107) (w 0xc24342854b0d8a 0x41c60c819b0342 0xffc4ad804b0436 0x215c5758e53151a)))) (q (q (q (w 0x1d0c3998975016e 0x1e1c27e89691ae6 0x16fa025c1f9126e 0x12c28f8643079a) (w 0x1f6c0bd82270102 0x15dc00087cb02de 0x2063a98b508097 0x11945a883d10125)) (q (w 0x256c0348c1919a6 0x22bc43383ff1dfe 0x1ccc4ba88851152 0xe2042cd730e86) (w 0x5ec3e587db044e 0x11fc3e38e2502e6 0xe6000817302de 0x21e0bd857112f5))) (q (q (w 0x2a344ad81070101 0x1f6c575860108ca 0x740a0803110ae 0x35cc3a1873312ea) (w 0x1f41a68087010a 0x760fc87cb016e 0x113c1db84a31ab9 0x306419d83130e92)) (q (w 0x1a43e983ff12b6 0x1ccc38d897502de 0x1f41a68d730e86 0x747e381f9016e) (w 0x12c01c8087010a 0x40fc87cb016e 0x3f440a40318a66 0xc2c575404b910a)))))) (q (q (q (q (q (w 0x29241e6851f10ae 0x1f6411380830fc2 0x24dc3c3816f0fb6 0x206000817b03f2) (w 0x742b882950749 0x1f2c01880390102 0x406d800103f2 0x3d40268000803b)) (q (w 0x1e03f801d000e 0x1a00ece210001 0x1f2400e8001013a 0xc4400a40018112) (w 0x561ba8108800f 0x15cc3318567188d 0x1b43e4401d95ee 0xe60308b588063))) (q (q (w 0x1f2c3e7811b0db9 0x13603f87c91852 0x20da030c00112f9 0x15a457f406d8222) (w 0xbc39f81990602 0x2242040c52b018e 0x6611388890032 0x13200dc0010035)) (q (w 0x184230404d8112 0x3f4c6b1408380fe 0x3c47be831f1806 0x1fc2958bdf167e) (w 0xcb408f40858002 0x1ec07880430332 0x4295808501aa 0x21e04f804c810b)))) (q (q (q (w 0x3752046c10f09f9 0x41838d5f011e 0x256295815e8127 0x18fc32186171c19) (w 0x165c03340978002 0xa4c3fe87f50fee 0x14cc03f87cb0147 0x40268083012a)) (q (w 0x118c2d08e28809b 0x135c7908251067e 0x1fdc3f7875f00ce 0x2ae14987f10ffa) (w 0x20f441a8179106d 0x1f2403780ab0fce 0x1342e487d10a66 0x403f8083010e))) (q (q (w 0x20f403c8840809b 0x20c03f804d0146 0x2b7a026cc530a66 0x2fc0d44079882e) (w 0x400b83751d1a 0x21e04687f28107 0x21a051c073025d 0x21e08d80010526)) (q (w 0x13f4000810f0fad 0x1fc04387ca8157 0x3502026c7c9009a 0x1fc0218d63167e) (w 0x344bb40878002 0xcb471d88cd14d6 0x22002c087000a 0x5c1ba801500f2))))) (q (q (q (q (w 0x134230400d8002 0x560448c2900fe 0x13f436e810f10b9 0x1946b7404d8002) (w 0x1d4401a40799d3a 0x23201ac051116e 0x10fc00e40878002 0x76000852b00fe)) (q (w 0x2a2401280cb0085 0x236000852b082e 0x23e53d808f167d 0x20c471181e91455) (w 0x20fc4b7883d1c4e 0xc2401880b7106e 0x300c0cc81c9119a 0x3c455880d50126))) (q (q (w 0x429587c9010a 0x1ada042c08d0fa2 0x21044b7883d044e 0xc405b8801106e) (w 0x43e48085012a 0x22a018c08d0fa2 0x22e000852b011e 0x352426d86d11ef5)) (q (w 0x66c2a78d8b147a 0xc1c1938c03119a 0xb41bd836f0012 0x2545ea8051083a) (w 0x23c04580850062 0x14ac00e808d0fa2 0xb6000807f0f92 0x105c53b80cb1819)))) (q (q (q (w 0x136a018c001002a 0x35bc729888b044e 0x231c50040859042 0x399473788951976) (w 0x389c069408b904e 0x132046c817107a 0x14c3b5408f805a 0x14c5328e3280a7)) (q (w 0x21404788231036 0xc43e8847f0aee 0xe47ac4085805a 0x4e41138053113e) (w 0x2c405c88211036 0x404280b71ce6 0x1f44016847f0aee 0xa3c64840398062))) (q (q (w 0x245475b852903e2 0x22c05b8cbb153a 0x209c73288610252 0x134408240538002) (w 0x15dc01c8052810b 0x23401680310fa2 0x163c4e280e68073 0x33c03580910d56)) (q (w 0x28f43ea87c906ea 0x2b741e680310fa2 0x405f80170012 0x1f2c3ed803906ea) (w 0x12ec024892c8073 0x1c44d880b1052 0x1a2c39887670ea2 0x38fc4c986a9116e))))))))) (q (q (q (q (q (q (q (w 0x1f4404187cf016e 0x2140a540078062 0xcfc73a40498002 0x269422989df0e76) (w 0xc44247871d0e6a 0x394c42d82d7021e 0x1c4048891110e 0x39400080b70092)) (q (w 0x1f44041862f002a 0xe403087c90062 0x1fc3e5802d00fe 0xa5474e8eb6800f) (w 0x1f4405b82271f8e 0xc43e8805311ba 0x1f2c003802d0aee 0x254c14780a48073))) (q (q (w 0x1ac45386ab0093 0x25ec05b857700ca 0x343e880b700f2 0xac1e68adc80a7) (w 0x20f441c80090aa2 0x14c41b883f12de 0x5c05f800d11ba 0xb4000803906ea)) (q (w 0x2dc0264017800e 0xc401cc7d10057 0x1f2c00388dd005a 0x33c01a806a805b) (w 0x2dc0008375017e 0x343e881630faa 0x1c00b802d0f92 0x198a003c07f0f96)))) (q (q (q (w 0x2bdc183800906e6 0x14ac647802501f6 0x38342b9400d8002 0x340408af71b0e) (w 0x25f4295863f0c2e 0x2bdc02b400d8002 0x1c295800d189a 0x1ce4433400d8002)) (q (w 0x13403980b4802f 0x1f6c000801110ba 0x3243ed83290222 0xb401c806c805b) (w 0x3400385770192 0x16c011402d80c2 0x89c60580cd079a 0x290c321854f0fb6))) (q (q (w 0xb63e4802d0002 0x378201ac0b7010d 0x22540318d2b00ee 0x1e1c148828f10f6) (w 0x21c26b85790dde 0x1f4431780b7126e 0x254c0cf80d08073 0x14443638b4d05aa)) (q (w 0x89c1ec899b06a2 0x210441c8f210ebe 0x15dc01c8835107a 0xd444340398fa2) (w 0xd63e88039106e 0x209c28881a30091 0xb401a88171046 0x1c2bb800d00c2))))) (q (q (q (q (w 0x118c3808076801b 0xa3c3c389a108ce 0x237c49b805f0522 0xb605b8533044e) (w 0x20d2006c00d1f11 0x21a001c8370006 0x223c44188af0146 0x3201ac2951132)) (q (w 0x1847c4400d80fe 0x15dc08e87d68073 0x1f2c0068c531b16 0xde4021809a8093) (w 0x3b942c785b9003e 0x664017c02f0b5e 0x400a8c7718b2 0x2dc0554053801a))) (q (q (w 0x14c02fc7d100af 0x1f2c0068c530092 0x401780148093 0x1243e4402f8332) (w 0x219c731864a8093 0x1c644b98d3f10b6 0x66c14186df0db6 0x8cc2ca85651b66)) (q (w 0x261c1a985ff0332 0x3ac72082b70bfa 0x241848457007e 0x9407d80a11ac6) (w 0x429580f90082 0xfe234875e804b 0x216c42c886710ca 0x943e880b70dba)))) (q (q (q (w 0x12401c800d000e 0x51431a875e804b 0x20dc41a883f1082 0x170c0038577004a) (w 0x960248039001a 0x34ec625807b0009 0x429580f9004a 0xd2002c00d000e)) (q (w 0x11401040258aee 0x13f430681070206 0x20fc4208145025e 0x9441b88351072) (w 0x342e180070aee 0x3602480050072 0x221c43d803f1135 0xc05b80871132))) (q (q (w 0x1c002800d0fa2 0x1fc3e480490072 0x400e806e8007 0x362c0998e12800b) (w 0x290c51e84db00b6 0x52a003c0030002 0x362c48a81d31dce 0x1f5c0d180070106)) (q (w 0xc0028001016e 0x1e01887d10f96 0x1f6c1138d8b0199 0xe8c0d58070801b) (w 0x3bf400f802311da 0x4521800d0266 0x31dc017801a803b 0x140008c59003a)))))) (q (q (q (q (q (w 0xc003800500be 0x52001cf890f96 0x1f22003c001004e 0x3884001c07f0006) (w 0x28f41e68e8e803b 0x1428f87cf1b12 0x31cc0fc816f013a 0x1d400a807f003a)) (q (w 0x1fc7c440038006 0x402340038006 0x19a4433400580a2 0x4c42f88632006) (w 0x404f84170fb6 0xb4431401380c2 0x434109835115ea 0x13f426b86ef00c6))) (q (q (w 0x1f4405b86dd126e 0x18431780010026 0x2244033888a8027 0x184009801d8e7a) (w 0x22a2009cc530a66 0x1c241a88b4d00ee 0x43418d82130e16 0x37c3c380631832)) (q (w 0x118c148828f0066 0x24dc27e84d708ce 0x436e8d510af2 0x4dc299847f0c5e) (w 0x222a010c06100a2 0x18bc03080210032 0x1f4400081fb0a66 0x166298013000a)))) (q (q (q (w 0xdc4060839709d9 0x105c0c48a890086 0x421f80151b56 0x22544148de08027) (w 0x2dc49b80870dde 0x18429680130fa2 0x19ac4334019800a 0x7c4cb885b2012)) (q (w 0xc242ff84a306a6 0x36c40798a471506 0x14b421f8417129e 0x2c44a40218002) (w 0x21c44388931136 0x1440fd80210fa2 0x1400080610032 0x244c6f88b448017))) (q (q (w 0x253c00980a91506 0x10fc23f8dab082e 0xaa009c0010a5a 0x18400987d101c2) (w 0x14296843f0016 0x163e580030002 0x2646e883a30185 0x185467e81991ada)) (q (w 0x217a005c001001e 0x4446f87870052 0x1f6c00b8227126e 0x3e299862f013e) (w 0x1b74454802d10cd 0x255454f4011816e 0x149c371887d10fe 0x1d8c3898149049e))))) (q (q (q (q (w 0x4416a8b4d0322 0x174086821306a2 0x1d44398897500c6 0x135c148828f0eee) (w 0x1f46b984fd0dba 0x1f4405b8ce5126e 0x14cc3178001001e 0x2c00e80030016)) (q (w 0x314c29980050006 0x68c02780868017 0x1e1c4a980630262 0x14440668291051e) (w 0x1f6c11388df126e 0xc005862f00c2 0x21640348036801f 0xfd431488c910fa))) (q (q (w 0x28405680b308b6 0x462888953009a 0x4e442804b0229 0x153c414827f0a79) (w 0x165421985d70c9e 0x117c1848cc908f6 0x7c05583850142 0x26a41e6833f0022)) (q (w 0x111431780e50912 0x1d9c49b8751199e 0x18400a801300fa 0x452008c0010a5a) (w 0x27240088879136e 0x21d469f401180c2 0xf4366401390ce 0x143c69f887b01ae)))) (q (q (q (w 0x5e73184a900d2 0x143c0d6898f1a7d 0x87200cc5110e32 0x14fc54781550afa) (w 0x216442f80b51cf2 0x5c692801910ba 0x116c18483f50026 0x28405680b308be)) (q (w 0x1f43b38001009a 0x4e288871912a6 0x664004836d00a9 0x27ac05740098946) (w 0x9fc10b829100ba 0x16542ed821f1476 0x26a4692833f1992 0x2cc3f080090912))) (q (q (w 0x23b40558385015a 0x18bc009801f13fa 0x31dc0038061018e 0x1d4427e8001199e) (w 0x14b42888953126e 0xa3c78c8036800f 0x29c05680b30522 0x1c4448887010e)) (q (w 0x25cc4a98011026e 0x3c6728511131a 0x17c002800b0006 0x3e243e487cb0016) (w 0x3bf2002ce2100fe 0x362c5218097098a 0x1f2c05b800109ae 0x14000803b0fa2))))))) (q (q (q (w 0x2ec62987da800f 0x27c02c8517079a 0x2600380050002 0xa3c3e9824f0321) (w 0x393c4ba81550522 0x7bc6b980ed0f96 0x1c00487d10332 0x3e240008c5915ee)) (q (w 0x2d9c00f8116800f 0x1f2a004c001087e 0x1400487d100ae 0x2600180070a5a) (w 0x193a005c01b0019 0x128c31f85ff1ec2 0x5427a8efd0fc2 0x1467289730016))) (q (q (w 0x466780090072 0xe00180070a5a 0x18c73e80b70219 0xc3e880ed0f96) (w 0x3e24003800109fa 0x29cc04b40018f92 0x3e24000800502de 0x1f5c51e88808007)) (q (w 0x31cc3e5809d1b16 0x1400a800100ea 0x44807f0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h23 h28 h32 h55 h59 h61 h72 h95 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3944,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1107 82),Z2077,Z2966⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1355,Z2281,Z3321⟩,⟨Z630,(R u98 Z1735 98),(R u63 Z2402 63),Z3639⟩,⟨(R u32 Z796 32),(R Z1901 u97 97),(R (R Z2722 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 (R u23 Z1184 23) 32),(R Z2112 u97 97),Z3003⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R u28 Z1418 28),(R (R Z2328 u111 111) u125 125),Z3452⟩,⟨Z653,Z1779,Z2488,Z3691⟩,⟨(R u23 Z934 23),(R u98 Z1944 98),Z2767,Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4049,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1251,(R u98 Z2160 98),(R (R (R Z3121 u92 92) u108 108) u123 123)⟩,⟨Z542,(R Z1498 u125 125),Z2355,Z3505⟩,⟨Z707,(R u34 Z1811 34),Z2623,Z3738⟩,⟨(R u28 (R u18 Z981 18) 28),Z1997,(R Z2805 u114 114),Z3885⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4110,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨Z563,Z1546,Z2375,Z3579⟩,⟨(R u95 Z753 95),Z1872,Z2678,Z3773⟩,⟨Z1043,Z2039,Z2912,(R (R Z3917 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3952,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1115 82),(R Z2089 u33 33),Z2972⟩,⟨⟨(R u1 Z426 1),Z4136,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1381,(R Z2297 u61 61),Z3328⟩,⟨Z634,Z1746,Z2450,Z3649⟩,⟨Z816,(R u34 Z1910 34),Z2736,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),Z2117,(R Z3015 u114 114)⟩,⟨⟨Z519,Z4164,Z519,Z519⟩,Z1455,Z2332,Z3463⟩,⟨Z660,Z1789,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3703⟩,⟨(R Z941 u17 17),Z1955,(R Z2779 u50 50),Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1260 u17 17),Z2174,Z3196⟩,⟨Z547,(R u32 Z1503 32),Z2359,Z3536⟩,⟨Z719,(R u98 Z1829 98),(R (R Z2642 u119 119) u123 123),Z3743⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),(R Z2880 u55 55),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u23 Z320 23),Z4114,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u28 (R u18 Z1303 18) 28),Z2229,(R u63 Z3266 63)⟩,⟨Z592,(R Z1550 u96 96),Z2379,Z3595⟩,⟨(R u95 Z762 95),Z1880,Z2682,Z3789⟩,⟨Z1059,Z2045,(R (R Z2934 u59 59) u61 61),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1132 23),Z2096,(R Z2990 u50 50)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u28 Z1399 28) 32),Z2307,Z3339⟩,⟨Z640,Z1763,Z2459,Z3668⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1918 34),(R Z2751 u125 125),Z3832⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4038,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1233 u72 72) u87 87) u96 96),(R u34 Z2128 34),Z3085⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2339,Z3488⟩,⟨Z667,(R Z1794 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3719⟩,⟨Z963,Z1965,Z2787,Z3874⟩⟩,⟨⟨⟨Z244,Z4062,Z244,Z244⟩,Z1274,(R Z2193 u59 59),(R Z3201 u61 61)⟩,⟨Z555,Z1510,Z2364,Z3543⟩,⟨Z726,(R Z1850 u108 108),Z2652,Z3758⟩,⟨(R Z1021 u92 92),Z2014,(R Z2884 u55 55),(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u87 87),Z4120,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u82 Z1323 82),Z2235,(R u63 Z3270 63)⟩,⟨(R (R Z616 u92 92) u108 108),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2388 63),Z3615⟩,⟨Z778,Z1887,(R Z2696 u114 114),Z3799⟩,⟨(R u18 Z1077 18),(R Z2060 u72 72),Z2947,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3965,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2103,Z2995⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 (R u28 Z1407 28) 32),(R Z2324 u111 111),Z3441⟩,⟨Z648,(R Z1768 u33 33),(R (R Z2483 u108 108) u111 111),Z3684⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),Z2756,Z3842⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4044,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,(R u34 Z2137 34),(R Z3092 u59 59)⟩,⟨Z532,(R u95 Z1475 95),Z2344,Z3495⟩,⟨Z694,(R u34 Z1800 34),(R (R Z2615 u55 55) u59 59),Z3726⟩,⟨Z970,(R Z1983 u55 55),Z2795,Z3881⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4104,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R Z1285 u81 81),(R (R (R Z2217 u108 108) u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨Z559,Z1533,Z2369,Z3561⟩,⟨(R Z748 u31 31),Z1860,Z2665,Z3763⟩,⟨Z1032,Z2025,(R (R Z2907 u119 119) u128 128),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨Z406,Z4124,Z406,Z406⟩,Z1341,Z2242,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z620,(R u32 (R Z1630 u31 31) 32),(R u63 Z2396 63),Z3620⟩,⟨Z784,Z1894,Z2706,Z3806⟩,⟨(R u18 Z1088 18),Z2067,(R (R Z2960 u123 123) u125 125),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2080,Z2968⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3323⟩,⟨Z631,(R u98 Z1736 98),Z2435,Z3641⟩,⟨Z804,(R Z1903 u97 97),(R (R Z2724 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3975,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1186 23),(R Z2114 u97 97),Z3004⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,Z1447,Z2329,Z3456⟩,⟨Z654,Z1780,Z2499,Z3692⟩,⟨(R u23 Z935 23),(R u98 Z1948 98),Z2768,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4053,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1254,(R u98 Z2163 98),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z543,Z1500,Z2356,Z3517⟩,⟨Z710,(R u34 Z1813 34),Z2630,Z3739⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z2859,Z3886⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4111,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1297 18),Z2224,(R u63 Z3235 63)⟩,⟨Z564,(R Z1547 u96 96),Z2376,Z3582⟩,⟨Z755,(R Z1874 u33 33),Z2679,Z3774⟩,⟨(R Z1048 u17 17),Z2040,Z2922,Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u82 Z1120 82),Z2091,Z2977⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1384 95),(R Z2299 u61 61),Z3333⟩,⟨Z637,Z1751,Z2453,Z3651⟩,⟨(R (R Z824 u72 72) u96 96),(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨Z176,Z3979,Z176,Z176⟩,(R u32 Z1200 32),(R u34 Z2119 34),(R Z3016 u114 114)⟩,⟨⟨Z522,Z4165,Z522,Z522⟩,Z1464,Z2333,Z3464⟩,⟨Z663,Z1790,Z2525,Z3704⟩,⟨Z951,Z1958,Z2781,Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,Z2179,(R Z3198 u61 61)⟩,⟨Z548,(R u32 Z1504 32),Z2361,Z3539⟩,⟨Z721,(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),Z3745⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),(R Z2881 u55 55),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4115,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u18 Z1306 18),Z2230,(R u63 Z3267 63)⟩,⟨(R Z613 u108 108),(R u127 (R u95 Z1592 95) 127),Z2380,Z3596⟩,⟨(R u95 Z767 95),Z1881,Z2690,Z3791⟩,⟨Z1069,Z2051,(R (R Z2935 u59 59) u61 61),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z1135 23),Z2097,(R Z2991 u50 50)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 (R u28 Z1400 28) 32),Z2309,Z3341⟩,⟨Z643,Z1764,Z2460,Z3670⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),(R (R Z2752 u119 119) u125 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,(R u34 Z2131 34),(R u28 Z3086 28)⟩,⟨Z529,(R (R Z1471 u31 31) u61 61),Z2341,Z3489⟩,⟨Z668,(R Z1795 u97 97),Z2594,Z3722⟩,⟨(R (R Z964 u81 81) u87 87),Z1971,Z2788,Z3875⟩⟩,⟨⟨⟨Z281,Z4063,Z281,Z281⟩,Z1277,(R Z2195 u59 59),Z3220⟩,⟨Z556,(R u32 Z1513 32),Z2365,Z3553⟩,⟨Z729,Z1852,Z2653,Z3759⟩,⟨Z1023,Z2016,Z2897,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),Z4121,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u82 Z1331 82),Z2236,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R (R Z617 u92 92) u108 108),(R u32 (R u28 Z1617 28) 32),(R u63 Z2390 63),Z3617⟩,⟨(R u32 Z780 32),Z1888,(R Z2697 u114 114),Z3800⟩,⟨(R u18 Z1081 18),(R Z2063 u72 72),Z2948,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3969,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2106,Z2997⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,(R u32 (R u28 Z1411 28) 32),(R (R Z2325 u111 111) u125 125),Z3445⟩,⟨Z650,(R Z1769 u33 33),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3686⟩,⟨Z917,(R u98 Z1938 98),Z2757,Z3845⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4045,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1245,(R u98 Z2148 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z536,(R u95 Z1484 95),Z2345,Z3496⟩,⟨Z695,(R u34 Z1801 34),(R (R Z2616 u55 55) u59 59),Z3730⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),Z2799,Z3882⟩⟩,⟨⟨⟨Z300,Z4105,Z300,Z300⟩,(R Z1286 u81 81),(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z560,Z1535,Z2370,Z3574⟩,⟨(R Z749 u31 31),Z1866,(R Z2670 u50 50),Z3764⟩,⟨(R u23 Z1037 23),Z2028,(R (R Z2909 u119 119) u128 128),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1343 28),Z2247,Z3317⟩,⟨Z621,(R u34 Z1719 34),(R u63 Z2398 63),Z3632⟩,⟨(R u32 Z787 32),Z1898,Z2710,Z3808⟩,⟨(R u18 Z1089 18),Z2070,(R (R Z2961 u123 123) u125 125),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2083,Z2969⟩,⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1378 95),Z2285,Z3325⟩,⟨Z632,(R u98 Z1739 98),Z2446,Z3642⟩,⟨Z807,Z1905,(R (R Z2726 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2115 u97 97),Z3010⟩,⟨⟨Z517,Z4162,Z517,Z517⟩,Z1452,Z2330,Z3460⟩,⟨Z657,Z1781,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3696⟩,⟨(R u23 Z936 23),(R u98 Z1949 98),(R Z2776 u50 50),Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1256 u17 17),Z2170,Z3177⟩,⟨Z545,(R u32 Z1501 32),Z2357,Z3524⟩,⟨Z713,(R u98 Z1826 98),Z2636,Z3741⟩,⟨(R u28 (R u18 Z985 18) 28),(R Z2006 u111 111),Z2872,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z318,Z4112,Z318,Z318⟩,(R u28 (R u18 Z1299 18) 28),Z2226,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z565,(R Z1548 u96 96),Z2377,Z3589⟩,⟨(R u95 Z756 95),(R Z1875 u33 33),Z2680,Z3784⟩,⟨Z1057,Z2042,Z2932,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),Z2093,Z2978⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1391 u92 92) u123 123),(R Z2300 u61 61),Z3335⟩,⟨Z638,Z1752,Z2456,Z3661⟩,⟨(R (R Z827 u72 72) u96 96),(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3980,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R (R (R Z1229 u72 72) u87 87) u96 96),(R u34 Z2122 34),(R Z3017 u114 114)⟩,⟨⟨Z524,Z4166,Z524,Z524⟩,(R Z1468 u31 31),Z2335,Z3465⟩,⟨Z664,Z1791,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3706⟩,⟨Z952,Z1959,Z2782,Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1268,Z2185,(R Z3199 u61 61)⟩,⟨Z551,Z1507,Z2362,Z3540⟩,⟨Z722,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),Z3749⟩,⟨(R u82 Z1009 82),Z2011,(R Z2882 u55 55),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z341,Z4118,Z341,Z341⟩,(R u82 Z1319 82),Z2231,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R (R Z614 u92 92) u108 108),(R u127 (R u95 Z1595 95) 127),Z2381,Z3613⟩,⟨(R Z772 u111 111),Z1882,Z2691,Z3793⟩,⟨(R (R Z1070 u81 81) u87 87),Z2054,(R (R Z2938 u59 59) u61 61),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3960,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1141 23),Z2100,Z2992⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R u28 Z1401 28) 32),Z2320,Z3384⟩,⟨Z645,Z1765,Z2476,Z3680⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2753,Z3835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,(R u34 Z2132 34),(R u28 Z3087 28)⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),Z2342,Z3491⟩,⟨Z670,(R Z1796 u97 97),Z2598,Z3724⟩,⟨(R (R Z966 u81 81) u87 87),(R Z1979 u55 55),Z2793,Z3879⟩⟩,⟨⟨⟨Z283,Z4064,Z283,Z283⟩,Z1280,(R Z2196 u59 59),Z3223⟩,⟨Z557,(R u32 Z1515 32),Z2367,Z3559⟩,⟨Z735,Z1854,Z2654,Z3760⟩,⟨(R u23 Z1025 23),Z2017,Z2901,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u87 87),Z4122,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u82 Z1332 82),Z2240,(R u63 Z3272 63)⟩,⟨Z618,(R u32 (R u28 Z1618 28) 32),(R u63 Z2392 63),Z3618⟩,⟨Z781,Z1892,(R Z2699 u114 114),Z3801⟩,⟨(R u18 Z1083 18),Z2064,Z2958,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3970,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2109,Z2998⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,(R u32 (R u28 Z1412 28) 32),(R (R Z2326 u111 111) u125 125),Z3447⟩,⟨Z651,Z1777,(R (R Z2485 u111 111) u128 128),Z3688⟩,⟨(R u23 Z922 23),(R u98 Z1942 98),Z2761,Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z539,(R u95 Z1485 95),Z2351,Z3498⟩,⟨Z698,(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨(R u28 (R u18 Z972 18) 28),Z1985,(R Z2802 u114 114),Z3883⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4108,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1288,(R (R Z2220 u108 108) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z561,Z1536,Z2371,Z3575⟩,⟨(R Z750 u31 31),Z1867,(R Z2671 u50 50),Z3765⟩,⟨(R u23 Z1038 23),(R Z2033 u8 8),(R (R Z2910 u119 119) u128 128),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4128,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u28 Z1344 28),Z2249,Z3318⟩,⟨Z622,(R u34 Z1720 34),(R u63 Z2399 63),Z3633⟩,⟨(R u32 Z789 32),(R Z1899 u97 97),Z2719,Z3810⟩,⟨(R u18 Z1094 18),Z2074,(R (R Z2964 u123 123) u125 125),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3951,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R Z2088 u33 33),Z2971⟩,⟨⟨(R u1 Z424 1),Z4135,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1379 95),Z2294,Z3327⟩,⟨Z633,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2448,Z3644⟩,⟨Z810,(R u34 Z1906 34),Z2732,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3977,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 (R u23 Z1191 23) 32),(R Z2116 u97 97),(R Z3013 u114 114)⟩,⟨⟨Z518,Z4163,Z518,Z518⟩,Z1453,Z2331,Z3462⟩,⟨Z659,Z1782,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3697⟩,⟨Z937,(R u98 Z1950 98),(R Z2778 u50 50),Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1259 u17 17),Z2172,Z3194⟩,⟨Z546,(R u32 Z1502 32),Z2358,Z3525⟩,⟨Z716,(R u98 Z1828 98),(R (R Z2641 u119 119) u123 123),Z3742⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z2875,(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4113,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u28 (R u18 Z1302 18) 28),Z2228,(R u63 Z3265 63)⟩,⟨(R u28 Z575 28),(R Z1549 u96 96),Z2378,Z3591⟩,⟨(R u95 Z758 95),(R Z1877 u33 33),Z2681,Z3787⟩,⟨Z1058,Z2043,(R (R Z2933 u59 59) u61 61),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z1130 23),Z2094,(R Z2989 u50 50)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 (R u28 Z1395 28) 32),(R Z2302 u61 61),Z3337⟩,⟨Z639,Z1754,Z2458,Z3665⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),(R (R Z2750 u119 119) u125 125),Z3831⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,(R (R (R Z1232 u72 72) u87 87) u96 96),(R u34 Z2125 34),Z3071⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,(R (R Z1469 u31 31) u61 61),Z2337,Z3467⟩,⟨Z665,Z1792,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3716⟩,⟨Z953,Z1962,Z2783,Z3873⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1271,(R Z2191 u59 59),(R Z3200 u61 61)⟩,⟨Z554,Z1509,Z2363,Z3542⟩,⟨Z724,(R u98 Z1841 98),Z2647,Z3756⟩,⟨(R u82 Z1012 82),Z2013,(R Z2883 u55 55),(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨Z344,Z4119,Z344,Z344⟩,(R u82 Z1322 82),Z2233,(R u63 Z3269 63)⟩,⟨(R (R Z615 u92 92) u108 108),(R u127 (R u95 Z1598 95) 127),(R u63 Z2385 63),Z3614⟩,⟨Z777,Z1886,Z2692,Z3794⟩,⟨Z1076,(R Z2059 u72 72),Z2946,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2102,Z2994⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u28 Z1406 28) 32),(R (R Z2323 u111 111) u125 125),Z3424⟩,⟨Z646,Z1766,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3682⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z2755,Z3837⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4041,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,(R u34 Z2134 34),(R u28 Z3091 28)⟩,⟨Z531,(R u95 Z1474 95),Z2343,Z3493⟩,⟨Z671,Z1799,Z2604,Z3725⟩,⟨(R (R Z969 u81 81) u87 87),(R Z1982 u55 55),Z2794,Z3880⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4103,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1282 u81 81),Z2211,(R (R Z3224 u125 125) u128 128)⟩,⟨Z558,(R u32 Z1516 32),Z2368,Z3560⟩,⟨(R Z747 u31 31),Z1855,Z2655,Z3762⟩,⟨(R u23 Z1027 23),Z2019,(R (R Z2906 u119 119) u128 128),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u87 87),Z4123,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u82 Z1334 82),Z2241,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z619,(R u32 (R u28 Z1623 28) 32),(R u63 Z2394 63),Z3619⟩,⟨(R u32 Z783 32),Z1893,Z2700,Z3803⟩,⟨(R u18 Z1087 18),Z2065,(R (R Z2959 u123 123) u125 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3971,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R Z2111 u97 97),Z3001⟩,⟨⟨(R Z510 u66 66),Z4159,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 (R u28 Z1413 28) 32),(R Z2327 u125 125),Z3449⟩,⟨Z652,Z1778,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3690⟩,⟨(R u23 Z924 23),(R u98 Z1943 98),Z2762,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1248,(R u98 Z2152 98),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z541,(R u95 Z1487 95),Z2354,Z3500⟩,⟨Z701,(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨(R u18 Z974 18),Z1991,(R Z2804 u114 114),Z3884⟩⟩,⟨⟨⟨Z315,Z4109,Z315,Z315⟩,(R u28 (R u18 Z1290 18) 28),(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3228 u125 125)⟩,⟨Z562,Z1545,Z2374,Z3577⟩,⟨Z751,Z1868,(R Z2673 u50 50),Z3771⟩,⟨(R u23 Z1039 23),(R Z2034 u8 8),(R Z2911 u128 128),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4129,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u28 Z1349 28),Z2276,Z3319⟩,⟨Z628,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2401 63),Z3635⟩,⟨(R u32 Z793 32),(R Z1900 u97 97),(R (R Z2721 u55 55) u61 61),Z3813⟩,⟨(R u82 Z1103 82),Z2076,Z2965,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
