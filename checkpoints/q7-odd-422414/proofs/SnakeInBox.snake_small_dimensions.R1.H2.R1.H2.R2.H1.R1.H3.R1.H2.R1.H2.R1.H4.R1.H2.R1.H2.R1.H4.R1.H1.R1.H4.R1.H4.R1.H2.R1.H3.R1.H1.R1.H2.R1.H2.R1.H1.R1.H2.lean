import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2574500 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953073193006) (lf 90119) (lf 90119)) (lf 102266259734699) (lf 13758980237) (lf 8121032793)) (node (node (lf 79724190736521) (lf 133055537627226) (lf 79724190736521) (lf 79724190736521)) (lf 106114751733905) (lf 14564368595) (lf 3178789)) (node (lf 14698127515) (lf 101717107974297) (lf 139103322218653) (lf 3490145)) (node (lf 88521223381137) (lf 12953526449) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 22541129293831) (lf 12214796342) (lf 22541129293831) (lf 22541129293831)) (lf 12684992683) (lf 114363102478478) (lf 1139544861982818492)) (node (node (lf 1728691) (lf 16108003440) (lf 1728691) (lf 1728691)) (lf 133603213631667) (lf 53332287332377) (lf 3162419)) (node (lf 6936696433977169445004) (lf 11584825526706189451290) (lf 12986944727638820388896) (lf 3285391)) (node (lf 827437) (lf 125358554317000) (lf 9298226494919463764140) (lf 113260167282716))) (node (node (node (lf 9887797121270329483274) (lf 119859653066816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524477583) (lf 123709085573321) (lf 3326211)) (node (node (lf 1252030384833748998) (lf 16107110512) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 12685090997) (lf 1558295504352788506) (lf 3547567)) (node (lf 10671571086) (lf 68723570860061) (lf 1941733) (lf 3187075)) (node (lf 126455515512999) (lf 14027399367) (lf 7718330451) (lf 10603749406))) (node (node (node (lf 43432789794823) (lf 119860592590926) (lf 43432789794823) (lf 43432789794823)) (lf 62125695672337) (lf 1745107) (lf 3277079)) (node (lf 1269787) (lf 12349530290) (lf 68725987057741) (lf 3162451)) (node (lf 53328528777233) (lf 139101174472861) (lf 108807751456828358694338600) (lf 113259361976336)) (node (lf 15637881001) (lf 129207314800843) (lf 68727597867061) (lf 14630469667)))) (node (node (node (node (lf 1006706695) (lf 102266795671606) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 15906611405) (lf 66527500640313)) (node (node (lf 114908697043081) (lf 15369764960) (lf 114908697043081) (lf 114908697043081)) (lf 8855301943827497320616) (lf 16443449557) (lf 3326245)) (node (lf 14698373275) (lf 106115288703129) (lf 8265136760400524181660) (lf 3195235)) (node (lf 123705863938193) (lf 614467) (lf 68727060930667) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 113262180548666) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 53331750412365) (lf 1974497)) (node (node (lf 1243039678521868309) (lf 1876088) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 3825639475) (lf 15101272277) (lf 3391803)) (node (lf 8117414155484147122316) (lf 103916399583387) (lf 1013430876934635680) (lf 3482023)) (node (lf 1482921) (lf 127007486189767) (lf 1657386792527921232) (lf 15369207836))) (node (node (node (lf 112711552868493) (lf 126456722931776) (lf 112711552868493) (lf 112711552868493)) (lf 96768768655502) (lf 132505178595473) (lf 3514795)) (node (node (lf 119307817394325) (lf 16912449656) (lf 119307817394325) (lf 119307817394325)) (lf 16443220149) (lf 120960977617050) (lf 3260741)) (node (lf 35736342749213) (lf 68723570810909) (lf 128108608643271) (lf 3416479)) (node (lf 3825541159) (lf 14564335817) (lf 134706483716275) (lf 10604027934))) (node (node (node (lf 113811198713999) (lf 126457662455886) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 1990867) (lf 3244315)) (node (lf 50031738724379) (lf 1515577) (lf 105181121517887267174711324) (lf 3424597)) (node (lf 53330676293657) (lf 9298023808193998979228) (lf 1049465172316979368) (lf 131951059927056)) (node (lf 32438747504683) (lf 128657491869899) (lf 1135041812513980628) (lf 983075)))) (node (node (node (node (lf 1543626759) (lf 119858981978166) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 1695823) (lf 1711436585663037500)) (node (node (lf 7674638256168252850316) (lf 133055940280416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11289920813158069854242) (lf 9003002018649834406036) (lf 3326247)) (node (lf 51129237020685) (lf 833265998702641304) (lf 1843297) (lf 3309929)) (node (lf 8265006124671624773776) (lf 696393) (lf 110016824881924623227781164) (lf 133051108442136))) (node (node (node (lf 2885787659) (lf 15369453626) (lf 2885787659) (lf 2885787659)) (lf 8707709976289488486540) (lf 53331750412305) (lf 3162371)) (node (node (lf 14295441557) (lf 133056342933606) (lf 14295441557) (lf 14295441557)) (lf 3825639445) (lf 14564270233) (lf 3277117)) (node (lf 10551681742394114621454) (lf 103366643761306) (lf 128658297356515) (lf 3309941)) (node (lf 125356406571176) (lf 1646665) (lf 16175177905) (lf 133051376877596))) (node (node (node (lf 17043571204103) (lf 12885884992) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688749) (lf 132505178546321) (lf 3178765)) (node (lf 119309428072601) (lf 3825655847) (lf 53332555817045) (lf 3342663)) (node (lf 53328528793625) (lf 106115557187741) (lf 127558852821158) (lf 3383707)) (node (lf 11879653543) (lf 1663051) (lf 134156727763122) (lf 131951999451166))) (node (node (node (lf 113261375783055) (lf 13825409102) (lf 113261375783055) (lf 113261375783055)) (lf 97318524493969) (lf 7852433491) (lf 3490077)) (node (lf 50031738707979) (lf 66524279136281) (lf 123709890977949) (lf 3490139)) (node (lf 106113677910173) (lf 11806208974138999439392) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 58827026554891) (lf 5436448781) (lf 991287) (lf 11677491246)))) (node (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 1504245711217672206) (lf 16980549853)) (node (node (lf 1466517) (lf 15436914790) (lf 1466517) (lf 1466517)) (lf 12550840499) (lf 1769670) (lf 3408175)) (node (lf 103914386186389) (lf 33539064422427) (lf 12986944727638820388896) (lf 3457387)) (node (lf 417827) (lf 1679561) (lf 139104127639725) (lf 95667980976156))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417102) (lf 62128917192721) (lf 3252619)) (node (node (lf 954862087519273109) (lf 133056611369066) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852171285) (lf 1794139) (lf 3440961)) (node (lf 87971601793166) (lf 35738222026797) (lf 893029) (lf 3309943)) (node (lf 127005338443943) (lf 5973352521) (lf 1990771) (lf 95668115193886))) (node (node (node (lf 43433863553039) (lf 15435874371) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446959) (lf 63228026200147) (lf 3227925)) (node (lf 972878685320454292) (lf 3691307031) (lf 68725718605909) (lf 3408207)) (node (lf 18143888220177) (lf 139100906021037) (lf 66528037642343) (lf 95667175669776)) (node (lf 12416589993) (lf 99740291233316286277107722) (lf 68727597867123) (lf 11677319203))) (node (node (node (lf 26939175837705) (lf 15369715802) (lf 26939175837705) (lf 26939175837705)) (lf 132503030849681) (lf 5973385237) (lf 3440927)) (node (lf 10671595675) (lf 66524816023593) (lf 121510733389981) (lf 3375457)) (node (lf 123705863954585) (lf 1441187618644951072) (lf 130307900334251) (lf 100065759117336)) (node (lf 102816082665643) (lf 59929625468941) (lf 1684412238985478198) (lf 11677769774))))) (node (node (node (node (node (lf 286727) (lf 133052584837166) (lf 286727) (lf 286727)) (lf 128654538801323) (lf 14832771277) (lf 8121032761)) (node (node (lf 97316511015049) (lf 14630715482) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607913) (lf 14832804051) (lf 3195173)) (node (lf 120409073885339) (lf 106115288719529) (lf 139103053717661) (lf 3514795)) (node (lf 106113677893785) (lf 12953526433) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 40133315338247) (lf 138550679928886) (lf 40133315338247) (lf 40133315338247)) (lf 11611234445) (lf 114363102445710) (lf 2072817)) (node (node (lf 115460667555988) (lf 16241279077) (lf 115460667555988) (lf 115460667555988)) (lf 16308953267) (lf 66526963769417) (lf 3309875)) (node (lf 8117288054694580748428) (lf 1414162721943142426) (lf 15101305049) (lf 3375473)) (node (lf 827445) (lf 1630279) (lf 9298240007367613317292) (lf 119857237147676))) (node (node (node (lf 9887797121271134789642) (lf 123158187999296) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96218744414351) (lf 132505178595529) (lf 3350935)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 12416622741) (lf 121510733439179) (lf 3178821)) (node (lf 1318945) (lf 68723839311925) (lf 2007269) (lf 3219847)) (node (lf 126456052383911) (lf 14564270279) (lf 7718199347) (lf 113260301500446))) (node (node (node (lf 43433863667727) (lf 123159127523406) (lf 43433863667727) (lf 43433863667727)) (lf 35737416572945) (lf 133605361361107) (lf 3293463)) (node (lf 17044376608779) (lf 101167352135846) (lf 53332555702301) (lf 3277139)) (node (lf 53330676293661) (lf 139100905971869) (lf 132506789404873) (lf 119856431841296)) (node (lf 15637749897) (lf 119860593524939) (lf 112434528969722038816768052) (lf 15704342563)))) (node (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (lf 3288703019) (lf 14832738445) (lf 13872496542763149099064)) (node (node (lf 114910844559497) (lf 126458870415456) (lf 114910844559497) (lf 114910844559497)) (lf 8855301943827363070096) (lf 14564368533) (lf 3162407)) (node (lf 1286173) (lf 106115288604825) (lf 9298167940976811344028) (lf 3309923)) (node (lf 123708011454621) (lf 680003) (lf 68727060930637) (lf 126454038577176))) (node (node (node (lf 109962438246537) (lf 119859250413626) (lf 109962438246537) (lf 109962438246537)) (lf 15906250925) (lf 53331750412361) (lf 1974465)) (node (node (lf 1243039680132481045) (lf 16913309820) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 4094074931) (lf 14564368537) (lf 3473723)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 1859683) (lf 3506545)) (node (lf 1876137) (lf 15503794375) (lf 1657386792527921200) (lf 126454307012636))) (node (node (node (lf 112161729937549) (lf 128655746220096) (lf 112161729937549) (lf 112161729937549)) (lf 96218677297294) (lf 123709085556881) (lf 3547567)) (node (lf 101715094446217) (lf 9002857885867424759956) (lf 120960977551514) (lf 3293509)) (node (lf 53328528793629) (lf 95509714816837451367415836) (lf 128108608413863) (lf 3473789)) (node (lf 7046766631) (lf 14027399305) (lf 133605898215603) (lf 15369224222))) (node (node (node (lf 113811198828687) (lf 128656685744206) (lf 113811198828687) (lf 113811198828687)) (lf 97318524526737) (lf 16309248211) (lf 3293467)) (node (lf 32437673615371) (lf 35737953558581) (lf 123709890978005) (lf 3359067)) (node (lf 53330676293649) (lf 1581121) (lf 1080992018976014504) (lf 133050571571216)) (node (lf 58827026571307) (lf 5436448843) (lf 1135041811574325428) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 123157516910646) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 1504246261309063238) (lf 1711436585662906428)) (node (node (lf 7674638256168252850312) (lf 15033368672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816619602099) (lf 14564352199) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 864792845495894168) (lf 53332555800657) (lf 3342697)) (node (lf 8265006124671490523280) (lf 696397) (lf 132507057873101) (lf 10201530392))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 62127843434513) (lf 3187075)) (node (node (lf 12147990677) (lf 15436021862) (lf 12147990677) (lf 12147990677)) (lf 7852204085) (lf 123709622493337) (lf 3350935)) (node (lf 1288047087694594070) (lf 102816283967642) (lf 133056612303075) (lf 3342709)) (node (lf 1368103) (lf 5973286983) (lf 16175145137) (lf 10469965852))) (node (node (node (lf 43431850270727) (lf 138551351017536) (lf 43431850270727) (lf 43431850270727)) (lf 35737416622121) (lf 8265082710607389065360) (lf 3244301)) (node (lf 119309428007049) (lf 3825655831) (lf 53332555817037) (lf 3162443)) (node (lf 35736342749201) (lf 103916399665309) (lf 127558852591782) (lf 83572547584016)) (node (lf 12416524455) (lf 58829979639883) (lf 1099011914909499570) (lf 133051511095326))) (node (node (node (lf 113261375897743) (lf 138552290541646) (lf 113261375897743) (lf 113261375897743)) (lf 132503030849705) (lf 5704933397) (lf 3522845)) (node (lf 10404224882845128286218) (lf 35737953542169) (lf 139103053766869) (lf 3539291)) (node (lf 123705863954589) (lf 1441187618913452080) (lf 1630362445917470762) (lf 86871619387416)) (node (lf 58827831861259) (lf 7315628109) (lf 942183) (lf 113261375242286)))) (node (node (node (node (lf 4765048839) (lf 128655075131446) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 114912858300559) (lf 16980549821)) (node (node (lf 1728661) (lf 15704342629) (lf 1728661) (lf 1728661)) (lf 133603213615283) (lf 1720518) (lf 3457327)) (node (lf 121508719730843) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3506539)) (node (lf 811043) (lf 1745097) (lf 132507057627309) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 12483231802) (lf 1155085) (lf 1155085)) (lf 1360113478899384334) (lf 123709085573325) (lf 3260675)) (node (node (lf 17044108140551) (lf 15704457322) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 1558296054712647754) (lf 3473729)) (node (lf 10738720922) (lf 35738222026781) (lf 958565) (lf 3342711)) (node (lf 127005875314855) (lf 7047094345) (lf 7852679251) (lf 100066161770526))) (node (node (node (lf 25840603750411) (lf 16107044931) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688721) (lf 1522279351851835458) (lf 3277077)) (node (lf 972878684850651272) (lf 101717107957927) (lf 68725718605853) (lf 3457359)) (node (lf 35736342732825) (lf 139100906021021) (lf 66528037642313) (lf 100065222246416)) (node (lf 11879653513) (lf 120410416455883) (lf 68727329415253) (lf 12214255651))) (node (node (node (lf 44531361882121) (lf 126458467762266) (lf 44531361882121) (lf 44531361882121)) (lf 106114751766673) (lf 6241820693) (lf 3473695)) (node (lf 102815008792731) (lf 66524816023577) (lf 139103053766813) (lf 3408225)) (node (lf 106113677910161) (lf 11806208974138999439392) (lf 130307900137643) (lf 102264782405656)) (node (lf 129204361732267) (lf 14027432139) (lf 8121131113) (lf 15369355310))))) (node (node (node (node (node (lf 548871) (lf 11677925422) (lf 548871) (lf 548871)) (lf 128655344107691) (lf 15906513101) (lf 8120901689)) (node (node (lf 114908697059465) (lf 138553095848026) (lf 114908697059465) (lf 114908697059465)) (lf 132503030800529) (lf 16443416787) (lf 3260709)) (node (lf 12550660251) (lf 106115288719513) (lf 139103053652125) (lf 3539297)) (node (lf 123705863938201) (lf 869298094524989600) (lf 129207784521898) (lf 123155503644696))) (node (node (node (lf 9740205152083120300038) (lf 105565599039546) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906218155) (lf 113813011087502) (lf 2072801)) (node (node (lf 1220629) (lf 16242221170) (lf 1220629) (lf 1220629)) (lf 16308986035) (lf 53332287234073) (lf 3211577)) (node (lf 8117414157133615939732) (lf 103916399648939) (lf 15101272273) (lf 3408241)) (node (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 12885729344) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 114912858284177) (lf 3416479)) (node (node (lf 48932092846101) (lf 16241328242) (lf 48932092846101) (lf 48932092846101)) (lf 16443187381) (lf 121510733373595) (lf 3195205)) (node (lf 18144022470681) (lf 68723839311917) (lf 1892455) (lf 3375485)) (node (lf 1384489) (lf 15638012103) (lf 13651113095330339110962) (lf 119857371365406))) (node (node (node (lf 96217938927759) (lf 13825253454) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 16309248211) (lf 3522841)) (node (lf 32437673631771) (lf 12349530278) (lf 68725987057693) (lf 3293523)) (node (lf 35736342700049) (lf 139100905906333) (lf 132506789404841) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 128656686547147) (lf 139104664576213) (lf 16107044899)))) (node (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 15906480269) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 128657893703776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 16443482325) (lf 3211559)) (node (lf 15944730714125) (lf 864792845495992488) (lf 9298167940976811278492) (lf 3342691)) (node (lf 106113677861009) (lf 811075) (lf 68727060930605) (lf 128653061865496))) (node (node (node (lf 109962438312073) (lf 123157785346106) (lf 109962438312073) (lf 109962438312073)) (lf 12684992653) (lf 62127843434569) (lf 1843393)) (node (node (lf 10537345173) (lf 128658296356966) (lf 10537345173) (lf 10537345173)) (lf 3557187605) (lf 15101272265) (lf 3506491)) (node (lf 1302559) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 1482925) (lf 15503843527) (lf 1657386792527724592) (lf 128653330300956))) (node (node (node (lf 112161730035853) (lf 131954281152576) (lf 112161730035853) (lf 112161730035853)) (lf 1450033) (lf 132505178579089) (lf 3383707)) (node (lf 119307280490633) (lf 1499191) (lf 120410617757850) (lf 3342661)) (node (lf 18144022437905) (lf 106115557187765) (lf 127008828350631) (lf 3506557)) (node (lf 3825606697) (lf 15638143177) (lf 134156727894226) (lf 126454441230366))) (node (node (node (lf 95668115996815) (lf 131955220676686) (lf 95668115996815) (lf 95668115996815)) (lf 132503030849709) (lf 1744981) (lf 3375389)) (node (lf 50029859659787) (lf 35737953558553) (lf 123709890977997) (lf 3391835)) (node (lf 88521357631641) (lf 35738222010417) (lf 1925227) (lf 9664659472)) (node (lf 58827831877675) (lf 5167996941) (lf 991347) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 12214640694) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 1504246261309063182) (lf 1711436585126035516)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 14497235142) (lf 3309867)) (node (lf 85837127663781805736280076) (lf 864792845361676440) (lf 53332555800609) (lf 3359083)) (node (lf 319523) (lf 827469) (lf 132507057873069) (lf 138548666662936))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 62128917192781) (lf 3195139)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 4094074901) (lf 123709622395033) (lf 3375425)) (node (lf 1288047087694594062) (lf 1548349) (lf 827491) (lf 3252619)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 132506789224625) (lf 138548935098396))) (node (node (node (lf 25840603766799) (lf 13825065027) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688745) (lf 8855446076609772716176) (lf 3522833)) (node (lf 828750302635262088) (lf 3691405351) (lf 68725987057755) (lf 3342667)) (node (lf 53328528793617) (lf 139100906021045) (lf 127008761233574) (lf 85771570872336)) (node (lf 11342766217) (lf 99739700883462732043010058) (lf 133605831098546) (lf 10604183582))) (node (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 6241853525) (lf 3359007)) (node (lf 10404368998033204142090) (lf 66524816023605) (lf 121510733455517) (lf 3244381)) (node (lf 88521357598865) (lf 1441187618913452064) (lf 1630362445917274154) (lf 10200834072)) (node (lf 90067113590792198824411146) (lf 6241755149) (lf 942135) (lf 119858445107246)))) (node (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 7315234829) (lf 113813078204559) (lf 16980484317)) (node (node (lf 1466523) (lf 15705350250) (lf 1466523) (lf 1466523)) (lf 16308936883) (lf 1777753) (lf 3506479)) (node (lf 103914654638229) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3539307)) (node (lf 434217) (lf 1745101) (lf 9298240007368016167116) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 138550948364346) (lf 24740957921293) (lf 24740957921293)) (lf 1360112928808026126) (lf 132505178595533) (lf 3285391)) (node (node (lf 30238650343447) (lf 138554169589866) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 1558296054712647706) (lf 3506497)) (node (lf 87971601793166) (lf 68723839311931) (lf 1876195) (lf 3424633)) (node (lf 127005875364007) (lf 7047159881) (lf 7852679219) (lf 102265185058846))) (node (node (node (lf 43432789794827) (lf 16241279043) (lf 43432789794827) (lf 43432789794827)) (lf 35737416605713) (lf 14698586323) (lf 3162391)) (node (lf 972878685320454280) (lf 101167352135846) (lf 68725987057749) (lf 3490127)) (node (lf 53328528777241) (lf 106115557138589) (lf 66528037642281) (lf 102264245534736)) (node (lf 15637815465) (lf 129206509478091) (lf 68727329415221) (lf 12482723875))) (node (node (node (lf 82209907429036952849072140) (lf 128657491050586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607917) (lf 7852433429) (lf 3490079)) (node (lf 120407194837147) (lf 94300641405253634983526424) (lf 123709890928797) (lf 3440993)) (node (lf 123705863954577) (lf 12953559225) (lf 129207851638955) (lf 105563317338136)) (node (lf 129205167038635) (lf 14832738507) (lf 8121131097) (lf 126455514972206))))) (node (node (node (node (node (lf 1161964990027087878) (lf 138550143057966) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 128655344124075) (lf 14027432077) (lf 66528306077785)) (node (node (lf 97316510998665) (lf 15033213024) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607889) (lf 14832836821) (lf 3309861)) (node (lf 14698143899) (lf 101717107875993) (lf 9298167940976811344076) (lf 3162467)) (node (lf 106113677893777) (lf 581699) (lf 1941613) (lf 10201374744))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 1712209) (lf 2072769)) (node (node (lf 1243022086335823893) (lf 983141) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1482805) (lf 66526963769369) (lf 3359035)) (node (lf 8117414157133615939724) (lf 103916399648923) (lf 15101272225) (lf 3457393)) (node (lf 1417385) (lf 13893181639) (lf 62129454063665) (lf 10469810204))) (node (node (node (lf 112710479126669) (lf 15369502784) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 123709085573265) (lf 3482023)) (node (node (lf 84628054252200188107194376) (lf 138554706460786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12685058197) (lf 120960977617098) (lf 3227973)) (node (lf 18144022470673) (lf 68723839311901) (lf 6912794663) (lf 3391869)) (node (lf 3288670247) (lf 13490512009) (lf 134706483716307) (lf 123155906297886))) (node (node (node (lf 113810124972175) (lf 15369617486) (lf 113810124972175) (lf 113810124972175)) (lf 62125695639569) (lf 1794259) (lf 3162395)) (node (lf 50029859676187) (lf 12282380454) (lf 105180088500219139439820828) (lf 3342675)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 128108608430249) (lf 128652524994576)) (node (lf 1400875) (lf 128657491853515) (lf 139104664576181) (lf 16241279011)))) (node (node (node (node (lf 4764803079) (lf 113261912113206) (lf 4764803079) (lf 4764803079)) (lf 3020251149) (lf 8707854109071898132620) (lf 1711436585663037532)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878454323) (lf 14832803989) (lf 3309863)) (node (lf 33537050976269) (lf 864792845495992472) (lf 9298154428528259072156) (lf 3178857)) (node (lf 123705863905425) (lf 630857) (lf 110016824868412175078228012) (lf 131951596797976))) (node (node (node (lf 1006739467) (lf 12483076154) (lf 1006739467) (lf 1006739467)) (lf 15906349229) (lf 62128917192783) (lf 138554573062336)) (node (node (lf 12147957909) (lf 131956831289446) (lf 12147957909) (lf 12147957909)) (lf 4094107701) (lf 15101272217) (lf 3522875)) (node (lf 10551681742394114621454) (lf 103366643826842) (lf 133606435250403) (lf 3359091)) (node (lf 1876149) (lf 126457663258823) (lf 1657386792259289136) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 133053792796736) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 123709085524113) (lf 3178761)) (node (lf 119309428007061) (lf 3825655859) (lf 1810525) (lf 3211591)) (node (lf 35736342749209) (lf 106115557187757) (lf 127558852821190) (lf 3539325)) (node (lf 7046897705) (lf 14564270217) (lf 134156727894194) (lf 128653464518686))) (node (node (node (lf 113260302041231) (lf 133054732320846) (lf 113260302041231) (lf 113260302041231)) (lf 106114751783081) (lf 5973385299) (lf 3391773)) (node (lf 50031738740763) (lf 66524816023607) (lf 139103322218715) (lf 3473755)) (node (lf 88521357631633) (lf 35737953509409) (lf 58830516477995) (lf 138548129792016)) (node (lf 58827831894059) (lf 6241787981) (lf 991335) (lf 105564793733166)))) (node (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 1504246261309030414) (lf 16980549869)) (node (node (lf 1269909) (lf 15435874405) (lf 1269909) (lf 1269909)) (lf 133602945179827) (lf 1769682) (lf 3359023)) (node (lf 121506840682651) (lf 1531963) (lf 1585320401323098192) (lf 3391851)) (node (lf 352291) (lf 11953940565911115726914) (lf 139104127639757) (lf 86871887822876))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417126) (lf 62128917192777) (lf 3227907)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 7852236853) (lf 1008925627771322520) (lf 3408193)) (node (lf 1288047087694561294) (lf 35738222026805) (lf 860261) (lf 3277175)) (node (lf 100617059377319) (lf 4899528713) (lf 1085497268139327664) (lf 10603487262))) (node (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622097) (lf 1728595) (lf 3178773)) (node (lf 972865490711117960) (lf 3691405335) (lf 53332555816989) (lf 3359055)) (node (lf 53330676293663) (lf 103916399599773) (lf 1908841) (lf 86871082516496)) (node (lf 15637749927) (lf 99740291179273090748661770) (lf 2007157) (lf 138549069316126))) (node (node (node (lf 18143082815497) (lf 14630559834) (lf 18143082815497) (lf 18143082815497)) (lf 132504104607919) (lf 7852466261) (lf 3408159)) (node (lf 10404369013426366930954) (lf 35737953443865) (lf 139103053766861) (lf 3318163)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 90068884478223274941366282) (lf 7315496973) (lf 843831) (lf 123156980039726)))) (node (node (node (node (lf 13745036271623) (lf 133053121708086) (lf 13745036271623) (lf 13745036271623)) (lf 11879686315) (lf 114363102478534) (lf 139104664395965)) (node (node (lf 1728667) (lf 16107044965) (lf 1728667) (lf 1728667)) (lf 12550856883) (lf 66526963769429) (lf 3522863)) (node (lf 121508719763613) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3244397)) (node (lf 434221) (lf 1876181) (lf 9298240007368016167084) (lf 105563585773596))) (node (node (node (lf 42333143965709) (lf 113262583201856) (lf 42333143965709) (lf 42333143965709)) (lf 97318524510375) (lf 114912858316945) (lf 3293443)) (node (node (lf 30238650327047) (lf 133057014022256) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 1558296054712582170) (lf 3522881)) (node (lf 10738720910) (lf 68723570860085) (lf 1908965) (lf 3449251)) (node (lf 100067236446375) (lf 7047028745) (lf 64329148424243) (lf 105563719991326))) (node (node (node (lf 25840603750407) (lf 983107) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446957) (lf 16309199059) (lf 3211543)) (node (lf 7969822190145161560200) (lf 101167352135846) (lf 53332555767837) (lf 3539279)) (node (lf 35736342732817) (lf 106115557073053) (lf 108807456308923179341512744) (lf 105562780467216)) (node (lf 12416524425) (lf 129207314784459) (lf 68727597867093) (lf 13825064995))) (node (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833297) (lf 102762974726248130400632852) (lf 3522847)) (node (lf 12550643867) (lf 106115288719541) (lf 123709890863261) (lf 3473761)) (node (lf 123708011454623) (lf 12953559217) (lf 129758144512202) (lf 10201096216)) (node (lf 129205167055019) (lf 15906480331) (lf 8121131065) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fda465c4650929 0x163a466c76504b6 0x9a43f748cf8a72 0x9643af48d184b6) (w 0x104a468c8d10eb2 0x17bc45748d3885e 0xf241d048d59182 0x23661d3849891af)) (q (w 0x19d246dc5f71041 0x237e35a88dd8ea2 0x1ad2470c4a70f15 0x237c1bb48e38ea2) (w 0x223c253878e91cb 0x3bc09948e79182 0x23ae2f7878a91d3 0x23b644585ef1125))) (q (q (w 0x222a477c64b0d7d 0x1af2470c8b311c2 0x23c633e83790c92 0x20b239ec73f0e79) (w 0xf2425b48f381de 0x23de297854e91eb 0x126a47cc4690935 0x12c41d048fb8b8e)) (q (w 0x23fe3a8869691fb 0x4dc480c8dd0df1 0x236e2f788da9207 0x2062482c5ef0fa9) (w 0x236e46d88b30be2 0x1a1a483c7510d4d 0x24260d286cb0dee 0xeb446d490b872e)))) (q (q (q (w 0x243e2fb881c921b 0x702488c1d305c1 0xb840e981b103f6 0x160c1d6890d05ce) (w 0xe9c1d083dd0c2e 0x17bc44549138a86 0x15fc2e48912922b 0x23e41d383a107ba)) (q (w 0x179c2f286170a86 0x244e47186968b93 0xb8248bc3e1098d 0x75c2b5491985d2) (w 0x247623284c69237 0x108c48fc3fb11ad 0xeb42f788ac9243 0x17262e488bb0936))) (q (q (w 0x1722491c7510e45 0xeb424d45c988d2 0x10fc22283a0924b 0x249e15182e0888b) (w 0xa8c2ea854d05cd 0x24ae04e85d49253 0x1c7a33fc64b0cfd 0xe5c2c786c70e6a)) (q (w 0x24b60ff824a8b1f 0xb82497c1e70661 0x23fc39149318542 0x24d6150832c9267) (w 0x1eba49bc25906f1 0x19ea49cc87f09ae 0x1eba49dc69b0e52 0xcec3d1493d8676))))) (q (q (q (q (w 0x414197493f86ea 0x7fc3de4941854a 0x17bc42449438f72 0x251e0778134928b) (w 0x2484212494982ae 0x252e0f782389243 0x25360ab81530ec9 0xde428f86090b5d)) (q (w 0x182635a86f90e46 0x4fa4a7c4470845 0x1d04350495182fa 0x69414886810d43) (w 0x125c24485cc92a7 0x15a24abc45f12ab 0xdca4acc3c50a96 0xb142f5495b867a))) (q (q (w 0x178419f861092bb 0x9542ae85aa867f 0xf041e4849892bf 0x258e21e83a092c3) (w 0x4d24b2c3c1075e 0x2f409b49679276 0x241c35a496982a2 0xcf41ba831b12d7)) (q (w 0x5fc09f496d82ae 0x10c1ca81a492df 0x18e431e86530d0a 0x405386590cb6) (w 0x61442143958006 0x13bc42949718306 0x22524b9c8411086 0x25cc1b0888509e2)))) (q (q (q (w 0x25ce4b881210246 0x1e144bac62d0ef9 0x191c34d823a92ef 0x25ee09b867b12f3) (w 0x24006807900ee 0x18b43cf497d8016 0x1cd432c497f8f4a 0x10c1c980a89303)) (q (w 0xe4e00086510cae 0x13c40c58361024d 0x1e0c3c2877d0f2a 0x18943da465192e6) (w 0x194632889738f4a 0xe5c37a87350d8d 0x18441fc847b09ce 0x260437a43f98c26))) (q (q (w 0xfd427389818152 0x62c3be44e788f6 0x141fc86509307 0x38405280230076) (w 0xe5415c82b50346 0x83c00f810d0042 0xfd44c084e887f3 0x6f42a8498188f6)) (q (w 0x1dc4c0851c930b 0x184400f810d00f6 0x4341ca82b9056a 0x14624c0c01f0042) (w 0x1964054847908f6 0xfdc02186530c72 0x1d141b883f91302 0x19d432686b50df2)))))) (q (q (q (q (q (w 0x1e4004800b026e 0xad4158807b00ee 0x7d40778021072a 0x4341c986330d26) (w 0x83c001897d003e 0x8641ca41f58002 0xdc63078615056e 0xe5415a82b90c25)) (q (w 0xe521b8c371043a 0x1e5210cc219056a 0x237c09b43f98c4a 0x67c053451986ee) (w 0x1942053c6570726 0x29401d84e706e2 0xe5a1c9c10d01c2 0xab436483950342))) (q (q (w 0x2a432d831b0c7a 0x864002847b07ea 0x146428e839289cf 0x1be410c807b00f2) (w 0x139c33a864d0e8a 0x4dc33b86450d52 0x3dc03b80090016 0x29c31986670002)) (q (w 0x8c010810d03ea 0xd4441e41f5803e 0xd84421439390a6 0x48409183930a02) (w 0x25c44c1878489cf 0x2132273c97309ce 0x1946316863d8c52 0x18e423986590151)))) (q (q (q (w 0x10c1eb86530976 0x16b410e83f70b12 0x18cc36980050002 0xd444164043814e) (w 0x105c02186511086 0x191436b86eb0e4a 0xdc43a287470c9a 0x25c40908123099e)) (q (w 0x1464273807b001e 0x1e403b80210432 0x434077800b0012 0xec00f80a501c2) (w 0xd44090404383ea 0x1df43bd84e78316 0x29401d80430f0a 0x7d428c80ef01c2))) (q (q (w 0x7c010810d0432 0x2c004807900ee 0x196c39086c88087 0x2a605483970c73) (w 0x86428c804312fd 0x1dc00f8021021a 0x10e005800900f2 0xe4c1b0835b1049)) (q (w 0x1946481851c8727 0xe4e1c98129099e 0x195e3a387490df5 0x135432cc3710a3a) (w 0x134426980a88d27 0x1e9c3288725800a 0x146402186930726 0x1e401d80090016))))) (q (q (q (q (w 0x29403d80770046 0x84086821901c2 0x10e0fa80ef003e 0x4820fac35b065d) (w 0x1ac09f439386c2 0x19463f7883f0f7e 0x37a4b9c13b0f71 0x6c4257897d8616)) (q (w 0x26060bc813a92ff 0x260e0b681850f8d 0x35a4bfc7cb12fd 0x12d44be4987895e) (w 0x1f2c4bec3a10362 0x1fac035880e9313 0x263632687449317 0x1efc1ae835f1311))) (q (q (w 0x25f6455897c9313 0x13f44c480e10275 0x48c090801d09fe 0x10c052803b01c2) (w 0x6c418580d4931f 0x210c1ae835f1323 0x25c4090898f1112 0x384052803b003a)) (q (w 0xe8425a80d6931f 0x140427f84fd1156 0xe8425880d69327 0x22544cac5050a06) (w 0x133c1b889931112 0x29401d801d0246 0x1adc322874701c2 0x8644c7807706ee)))) (q (q (q (w 0x1e400f8021021a 0x25d24c1c0431306 0x1d1c32286b706ee 0x133c280879506e2) (w 0x1e143b981730246 0x1dc03c803b1306 0x8410c80e1014a 0x25d6021810d003e)) (q (w 0x260e3df83610fad 0xd741af88ab1321 0x2654429498f86c2 0x1af41bb898f108e) (w 0x133c28e87010c92 0x1c024c7c1210246 0x264e35e89918e06 0x26661bb89978a3a))) (q (q (w 0x1f243df899b8e4a 0x744c7816d0306 0x5c41c9498f814a 0x192435e83770efa) (w 0x1e54392851d0e02 0x1a4c4c787870ee6 0x8c03c803b12ea 0x384052807b00ee)) (q (w 0x199c07a80210432 0x400f80a70c66 0x1b6a1c9c043021a 0x266c3d246938e52) (w 0x4ec0bb81790f3e 0xe4c3cb87710f4e 0x1ec03b802300f2 0x3d4010821901c2))))))) (q (q (q (q (q (q (w 0x7c05386330cce 0x10e021810d0002 0x1a74053c7030db9 0x8ec086c41701eb) (w 0xba435b837a8727 0x12d43a380df0c8a 0x1f5c4c483a106e2 0x86428084ff09fa)) (q (w 0x48c26781210216 0x199e3e580a50076 0x191424e86fb0a41 0xdc4185874701be) (w 0xd741af89830362 0x1f2c08580a506d6 0xdc4325874e8db7 0x1afe10c83770d7e))) (q (q (w 0x1b763ea85f10f75 0x1efc08580790d7d 0x8403b807b0db6 0x1f1236dc01d003e) (w 0x1b6c3eb84fb131e 0x1e400e86670f8e 0x86403d80770046 0x48400f80210216)) (q (w 0x29401d8123099e 0xdc44c686748ccf 0x2400586db825e 0x10c03b8021003e) (w 0xd741af897d0e4b 0x1e9e08580a5003a 0x2400586db10a5 0x10c03b8021003e)))) (q (q (q (w 0x25f6472812e92eb 0x13fc27e87a712e9 0x48c26781210a02 0x8644be80a50076) (w 0x10c00f80210216 0x2c004807900ee 0x25d6480851c8f4f 0x1c9444a49838262)) (q (w 0x10c4c1810b06c2 0x2c004807700f6 0x25f43d389831086 0x48409184cf0cce) (w 0x1e401d80090016 0x10c052807b00ee 0x7c010810b0432 0x1d1c3a486b68ccf))) (q (q (w 0x2a24c4c3770f4f 0xfd6002847b07ea 0xc7c156820f0729 0x8644cc447b863a) (w 0x192435e8376931b 0xfd44cc498f8e02 0x8643e487c70f7e 0xfd44c1499b8216)) (q (w 0x266c4be8971108a 0x2c33381850306 0x1dc01180790012 0x42c10c804300f6) (w 0x25fa333c01f0042 0x29400e835d06be 0x37c18286dc92ff 0x13fc27e83a1096a))))) (q (q (q (q (w 0xec00e897f0256 0x2a24bfc7cb014a 0x12fc25e83ed08e6 0x1baa054c3f5000a) (w 0x267637c899b8ea2 0x1f1c4cfc51d0152 0x26863e287c907ea 0x1ad432686a708f5)) (q (w 0x1efa4d1c21906ee 0x26844d1818512fe 0x1e408080ff0f7a 0x1dc0108023003e) (w 0x199c085804300f6 0x11ee10c847a92ff 0x268628083610255 0x19dc32286a908f5))) (q (q (w 0x24005812f825e 0x10c03b8021003e 0x1b6c41e49a38216 0x7c004800b01fe) (w 0x42c02180770042 0x68c1ca46db9346 0x192435641a18342 0x3fc097882c8347)) (q (w 0xec004800b1342 0x29403b8021003e 0x1aa21cac10b0086 0x269633b89a38e92) (w 0xe5407f812f1049 0x25f44c186db12e2 0x24005866712fe 0x10c03d807700f2)))) (q (q (q (w 0x840d083f50432 0x4be00f80230216 0x20aa0d1c1a30de1 0x4ea1cac0ff0202) (w 0x1b6e097866782da 0x2a44b8c99b0e89 0x2a60d083f506e2 0x4be09780f90db5)) (q (w 0x1e143ca818b1341 0x25f44c187250efa 0x1e401d80090016 0x10c052807b00ee) (w 0x840d083f50432 0x4bc00f80230216 0x1934353847a8317 0x11ee3ca83710e8a))) (q (q (w 0xec0b981230a02 0x42c0d083f5014a 0x4841b0847a8db7 0x1e144c6877d02e2) (w 0xfd4052803b0db6 0x1dcc07c810b0342 0x8401180790316 0x4bc021807b00ee)) (q (w 0x139c3c2418b803e 0xd864be89830efa 0x13c43ca80a90f05 0x5cc090812306b6) (w 0x3fc08580a50076 0xd6c32c87948153 0x267c3c1447b8216 0x4a432c879509f6)))))) (q (q (q (q (q (w 0x1dcc054878508f6 0x62c3bd80ff06c2 0x1e401d80090016 0x10c052807b00ee) (w 0x840d083f50432 0x7c09780230216 0x196c39086848077 0x11cc054c0ab034a)) (q (w 0x1bac18e84bd055a 0x2aa097c0030d4e 0x11f415c83970c72 0x1efa002c53b000a) (w 0x2400581310c5a 0xddc3a2864d0cea 0x184c3a386450d6e 0x2ae00f8023000a))) (q (q (w 0x2ac098851d0f8d 0x193432286750df6 0x2c30987450e8e 0x7c01180050012) (w 0x4c61d6841e8157 0x22520c5c6250fad 0x132a15cc7d71306 0x12ac47e436187b6)) (q (w 0x25f44c1884288e7 0x139e316885288f7 0x191400287470c25 0xddc35f86b7007e) (w 0x4440d083f48c73 0x686323869a8223 0x261a1fac9790d75 0x43c10c465982f2)))) (q (q (q (w 0x193434b823a821f 0x218c03587f68433 0x1e401f80aa8cb7 0x444021807b00ee) (w 0x7c010810f0046 0x2ac39287968157 0x8c01081110076 0x25f43eb40ab803e)) (q (w 0x10ec1d0469b90a6 0x18b4312869a8d7f 0x1b6e146831c8d37 0x19d2002c03f0009) (w 0x17c4407403f9246 0x2ac34d467590e2 0x1dc03c80090016 0x7c010810f0086))) (q (q (w 0x1c9618280d48d37 0x1a6a34fc64b0d3d 0x196600e80a50cb2 0xe8234dc1bd05cd) (w 0x2ac15c48fd89ee 0x1ec03b80090016 0x8c01081110086 0x2242055c659003e)) (q (w 0x2aa15cc7d31306 0x1d243a340ab8c4e 0x19f6324867c92f3 0x25fe3ea89831125) (w 0x41c326812f1021 0x205428e803d0df2 0x261e08788130f36 0x41c326812f1105))))) (q (q (q (q (w 0x229c01e851d0df2 0x261c2f887b31126 0x2ac0bb87250276 0x29403d8077003a) (w 0x8c088803b0086 0x196400f8021021e 0x1efc4cc87c6930f 0x1a943a18682931b)) (q (w 0x4bc43a499f834a 0x1ad4448864d08ca 0xf41bb85ed025f 0x1e9444388431126) (w 0x17b44a949a1821e 0xab4107884510a2 0x1af418e831f06ee 0x1c0432686490d4e))) (q (q (w 0x125c4d0851d0df2 0xe166810f0006 0xeb436b841710c5 0x126c35a888b0c9a) (w 0x224c4d083770bde 0x10c01d800f1086 0x84088810f0012 0x1dc03d801f0046)) (q (w 0x344170420f80f2 0x105c1bb828d0ca2 0x1b5c35e823b063a 0x193432486970d4e) (w 0x83c28e86f90e02 0xec006800f0006 0x2c004804308f6 0x4440878659130e)))) (q (q (q (w 0x1ec00f80230042 0xdda001c07900ee 0x210c01e85f5025e 0x43c3d288871026) (w 0x4be0358140807b 0xddc3f7883f013e 0x1b5c35e823b082e 0x1c0432686490d2e)) (q (w 0x3c01e851d0df2 0x11ec4c6803b001a 0x43c00580090086 0x7c01180210222) (w 0xee03c807700f6 0x1af420b8377107d 0x1c0432686490dae 0x83c1d6851d0df2))) (q (q (w 0xc01d849b11b6 0x19644c38009001e 0x8c0108111021e 0x1e403b807b003e) (w 0xdc400286128007 0xe5a002c10f0222 0x22ac0d8403b8d86 0x6943218688807b)) (q (w 0xe5c1588908841f 0xcc404e832c86e3 0x4ea328c1f90c87 0x260c3de4689820a) (w 0x17b415c46a7905a 0xc14170897f0542 0x21162a185ce8573 0xae435348878a7a)))))))) (q (q (q (q (q (q (q (w 0x1ec03b80090016 0x8c01081110086 0xae632c8003003e 0x7415c81770e49) (w 0x23fc37c42b9814a 0x1a2440446a78476 0x17c4344883a8e4b 0xae405581770e4a)) (q (w 0x11ec4c640ab8006 0xddc4c985208573 0x125a23dc825105a 0x7fc122472588ce) (w 0x20b44cb837a9157 0x7041734909904a 0x25fe03583ad053e 0x261e082814110c6))) (q (q (w 0x1af41bd897f107d 0x261c28e87010c92 0x105a4bfc1050282 0x1ad44c3c64d0dae) (w 0x24421837b131b 0x1ec03b8079001e 0x196400f8021021e 0x7fc2c1437b8156)) (q (w 0x261e4c386f89343 0x12644bf837b0a3a 0xc1c082813b01a2 0xae400182e91212) (w 0x44408786590156 0x10c00f80230042 0x3c03c807700f6 0x5021bdc00b0012)))) (q (q (q (w 0x17b4427497f820a 0xa7c17049a790a2 0x202c2f888509353 0x204c2f888929357) (w 0x1924380851d135b 0x26a44d583770d7a 0x36e06d849d08f6 0x105c28e865b12fd)) (q (w 0x1a5c36b87010476 0x1ad435e864d0c92 0xdec48489ab06ee 0xae400180db05d2) (w 0x44408786590156 0x10c00f80230042 0x1e403b807b014a 0x2c004800f001a))) (q (q (w 0x189c3ca4003803a 0x7632b8520801f 0x19143a38005001d 0x1e12002c51d0df6) (w 0x14bc2c0400f8c4a 0x25f44c18976814b 0x1dc03c80090016 0x8c088804300f6)) (q (w 0x7c0018021021e 0x6f41d680708013 0x27c3c582e70936 0x4ec3c985ef013a) (w 0x1e12005c17f12de 0x1dc03a800b000a 0x84011811100f6 0xc00f80090ee6))))) (q (q (q (q (w 0x1c0428e800e800b 0x18e435e87950c92 0x1e4002877d06ee 0x8c088807b00ee) (w 0x7c0018021021e 0x262f88792800b 0x7c00180050ef2 0x161fa83768007)) (q (w 0x1b5a005c1070275 0x7e37c800f8ea2 0x1752010c7490dd9 0x1a4c33d40238a5e) (w 0x108a03bc4170087 0x6f42a9407980da 0xcf419d87b480f7 0x1ec419d88388157))) (q (q (w 0x1e641a3880681b7 0x4464788136821f 0xae6453899f05f9 0xdee29e85430b99) (w 0x12ac23dc461092d 0xd34149832c8a43 0xf241fd84548c73 0x1c9a22ac423084a)) (q (w 0x136c43a46458c8e 0x160a324c7a5112a 0x1c5232cc221045e 0x7bc18f465b8ea2) (w 0x6a418746978682 0x95c1bc430f8626 0x1d1e1fa83788627 0x1c52397c7510e5d)))) (q (q (q (w 0x6b4186471591c6 0x1e9c1ba4909834e 0x25de07c813a92df 0xcba2d0c5410b41) (w 0x4ea4bec2bb0582 0x25ac18e497f82e2 0x18c24cfc3751307 0x1c34089af8e82)) (q (w 0x7ac0f889b1834a 0x26ce2ec87d483d7 0xaa4dac1ef0479 0x26cc3eb49b7879e) (w 0x8e448983769367 0xb7614682dc9373 0x18c63198631000d 0x1a62319c21f0409))) (q (q (w 0x1e4a34cc6a90e92 0xc7a354c2ed05de 0x7bc402496b92d6 0x110c1d049bb9076) (w 0x192e32586ae937b 0x1602357c9070e89 0x1b5a4dfc1e70b0e 0x191c35d49239246)) (q (w 0x16b41bc86478e4e 0x13ce27988fc8e4f 0x1c6247ec1090991 0x270e35589c18e52) (w 0x27161108227048d 0x15d24e3c1d1048d 0x270c18f49c983de 0x1d2438b49c38aea)))))) (q (q (q (q (q (w 0x24ce49982388e2f 0x1b8636187410dc1 0x1b0c369c7410da5 0x1da21eac39707aa) (w 0x9644e5c80104ae 0x23444e549cd8466 0x273e2c486149397 0x21424e8c28d05c1)) (q (w 0x12a41d042f185e2 0x274e24d8497074e 0x133246cc4ad11b1 0x16242d649d588ca) (w 0x2766293813a93af 0x1092488c9110381 0x13b41d049db875a 0x277e27684c693bb))) (q (q (w 0xe824f0c3410f3d 0x258424b89e3890e 0xe9c20f49e58806 0x27a61e1849693cf) (w 0xa2a4f5c3fd0991 0x12b41d0428b835a 0xa3417349ed8952 0x27c60d3831493df)) (q (w 0x27724f9c4830741 0x110435f49dd89d6 0x27d60e981c08d7f 0x18524fbc91105cd) (w 0x1b0a326c64d0e8a 0x1b0e1cb8007135e 0x187e30f82c90bd5 0xcca4d7c2a105cd)))) (q (q (q (w 0x14f429849f98542 0x263e4c7851a8a63 0x142e285839d0a19 0x1322286c4390a3d) (w 0x1c0c39549fb88ca 0x27fe232849693fb 0x1324500c48d0b99 0xf8420f4a0388c6)) (q (w 0x27a64f4849a940b 0x19da4f5c9eb0999 0x269409a4a078e92 0x282619e8153063a) (w 0xdd2505c3e5098d 0x19343754a0d868e 0x145a507c4bb0c9b 0x28462178415003e))) (q (q (w 0xb2509c5890ae1 0x285e0ef8a15878e 0xe82376ca070dd9 0x12fa25ac4b50966) (w 0x1332503c3d301ce 0x40c50cc9eb07ca 0x1c6439486ee9437 0xf4c2bb84bb0e33)) (q (w 0xafc164832c8e53 0x2406480851e943b 0x15c2188a1f826a 0x288e07281329443) (w 0x12fa512c02d0129 0x17242e84a2789aa 0x271e4e3824a8b93 0x12f4514c99d0a35))))) (q (q (q (q (w 0x190435986d49457 0x15fa516c00707ae 0x5d409f4a2f8b2e 0x1c064fe87009463) (w 0x173a4fec2650b55 0x15744fe4a338542 0x147c00f841293fb 0x28de26b8798946b)) (q (w 0x16a251cc9010265 0x15942a84a3b885e 0x10ac28f4a3d8376 0x290637d851a947f) (w 0x1ff2366c6cd072d 0x29164028a438bde 0x201a3d3c7a70c29 0x50c09d4a478c4a))) (q (q (w 0x1c144778a0c9493 0x29361a0831c9497 0x293e2d487010a2d 0x2552528c9230b51) (w 0x16b2529ca450a5e 0x127424b4a55885e 0x175415f85ea94af 0x296e2978a598b9a)) (q (w 0x294c1d08597148a 0x267428e4a5d8ff6 0x298622f83a094bf 0x1542531c30305bd) (w 0x1b1c1cb4a658376 0x299e2fd860e8d8f 0x1552534c6f90a2d 0x16a248dc54f1236)))) (q (q (q (w 0x17fc3084a6b8aae 0x29762348a5c94db 0x277a191c0ef0645 0x3bc25f49df87be) (w 0x1b2e365839694df 0x25cc3dc80f90f31 0x25ce0a1815702c6 0x1472538c623100d)) (q (w 0x15c539c415003e 0x1b86370839694eb 0x1bc253bc9870a3d 0x238c37546f18e06) (w 0x124605b84908dd7 0x146a471c4a9092d 0xf8c2bf4a4b9496 0x29ee1a8832e94f3))) (q (q (w 0x29f619282210401 0x1fec4aa862514b1 0x12524aaca450a5e 0x4a451b4a7f875a) (w 0x295c04e80990a2e 0x234c36b87510df2 0x10bc3fd891b0746 0x175453e87f31002)) (q (w 0x1d4635786128daf 0x1fd436b862314b1 0xf7c1fe83dd0802 0x25543fb8a530742) (w 0x14bc2bf83d10ff6 0x1b5e52e8a45014a 0x105a4aac0570269 0x1dc09a4a378746))))))) (q (q (q (q (q (q (w 0x150c2f4407780ae 0x256629f89588bd3 0x17aa4aec54312b9 0x14fc2b545eb8a86) (w 0x168e2a085a28ad7 0x167a2cec5410b39 0x14fc2b4459f8a82 0x272e1b589ca8ad3)) (q (w 0x7da30fc48d0c3d 0x14dc2af41f7832e 0xe961c383a48abf 0xf5a1ecc38907b1) (w 0x14dc2b043d78712 0x178e29d85e28ac3 0x1642148c1990521 0xe2c22d45918a72))) (q (q (w 0x6d60ca81b488b7 0x254a296c19b0a59 0x1fa415c41998332 0xe261c48a2c8573) (w 0x1a0f5c19703d5 0x1904003463f8c7e 0x18d631a80068c83 0x1a31bc637000d)) (q (w 0x1a040d240078c76 0x1a0634181a48c77 0x692341c6850349 0x1b141cb41a58d0e) (w 0xe5e36483968d0b 0x17e223fc6e908fd 0x1ce42fc46878e6e 0x17e639d85f88d8b)))) (q (q (q (w 0x11fa337c7490cdd 0x1c0c338447f8e7e 0x195636086548ce3 0x19ca332c6c10cc9) (w 0x1d0438346738d82 0x19763a0865c8d83 0x1c22345c7410d15 0x1d0c31a46c98e86)) (q (w 0x1a063a186808c6b 0x18da342c7430d09 0x1cd436346378e6a 0x1e39080068d8f) (w 0xe5a341c7210d05 0x1bdc33143978e42 0x19ae37b866a8cc7 0x18fa372c6f70dc9))) (q (q (w 0x1bdc365463f8dee 0x1a4635986908d97 0x14b2320c6b30c81 0x14ca1c6c535071a) (w 0x75c4ac452d8a7a 0x150e2a1861e8a67 0xcba30fc1551441 0x6b41648201013e)) (q (w 0x189405085cf0bd6 0x1b5c3fd8a61073a 0x291452e852f014a 0x1ba601086d88d67) (w 0xdd237bc0e91499 0x88410147038676 0x27c383c333065e 0x1c8618c85748e13))))) (q (q (q (q (w 0x1a8a39ac6470b59 0xb9239bc2910c7e 0x120c50047398366 0x173c24285d48e77) (w 0x1d0602181348e7f 0xf9c20f47438832 0xe8422f88e28e93 0xd1410748e38ff6)) (q (w 0x18544b884be92a7 0x25661a084db01d2 0x281a500c3a31235 0x14ac48d4a2189b6) (w 0x196c20985710746 0x23442d68723001e 0x15c2516c4270896 0x1d1452c865b0a56))) (q (q (w 0x43c507861508ae 0xe743fd84cf09fe 0x19345034a4d8c1a 0x18343cc810f09b6) (w 0xbec21987268c9b 0x6243bb875911a2 0x1c9e0a187ef030a 0x5f447788d106ed)) (q (w 0x136c30a87b90e9e 0x1c9c3cc810f0c9a 0x28b452685290286 0x1fbc40088050b12) (w 0x1fec1e9862d0c52 0x1acc3ff88e3148a 0xff4098464d8c1a 0x115c49247278876)))) (q (q (q (w 0x18543a2899b097a 0x1e6408784db01ce 0x1e2516c7ef0c1a 0x1ee45168189075a) (w 0x136c3d38376945b 0x5cc4688799021e 0x14a40a18a2d02fa 0x1fbc40085890e4e)) (q (w 0x1fcc21d862d0c52 0x1ffc4718a450c9a 0xdda326c60d0d66 0x56c50647278e6a) (w 0x23bc257877705f6 0x136c1a386150e9e 0x1cd6402862d0fde 0xf441e981310fe5))) (q (q (w 0x1fac2eb8a328f4f 0x284c2f886110a56 0x1ad435b865b12f2 0x103a516c58906ea) (w 0x80c1f482250446 0x28b419a82a1065a 0x1cda516c7ff0972 0xc7419f801100ba)) (q (w 0x241c4bc8133026a 0xdd435a86b711ba 0x28b43f680ef067a 0x1fc40a785f10fd6) (w 0x20042c485b90fb2 0x1ffc3d3880505f6 0x3e44ec47378822 0xcd40708126945b)))))) (q (q (q (q (q (w 0x19fc1ba8135149b 0x14ac509871d11de 0x1004211891b009e 0x1cdc3f98131075a) (w 0x1e9c51687b9029e 0x1e64257877705f6 0x148c3f788050e6a 0x1fec31685250a4e)) (q (w 0x162432688e3148a 0x18a435987ff1002 0x1cd622b85d08c9b 0x10cc39bc7410829) (w 0x1934523474180ae 0x1e9e14689188c9b 0x1fb2516c7170ae1 0xdd43cc833d0206))) (q (q (w 0x3f43dc4a45941a 0x29140ad814f0f32 0x12bc24b4a4585f6 0x23bc5228777148f) (w 0xf4429585710e3a 0x11944f584c714b2 0x1fbc40388010b12 0x201431686250c52)) (q (w 0xe7435987ff0ff6 0x238c32687f509da 0x1ace1d184128c9b 0xdd2471c5ed1005) (w 0x25c425e4a4591de 0x29f62f6880494c3 0x28b436c4a819006 0x16241e98a0e945b)))) (q (q (q (w 0x3a45308612941f 0x1a4c20c4a618682 0x1bdc2df84bc9507 0x26243094a858c26) (w 0x26262ec84db068e 0x8942d14a8782be 0x4fa545c5851513 0x136c5304a8d82f2)) (q (w 0x16342c5890a94c3 0x2a3e2c485a88b1b 0x170c2dd87510ded 0x115c24b45bb89b6) (w 0x136c0748a848b87 0xde432385ae950b 0x39c26d84bc9523 0x2a5605089f69527))) (q (q (w 0x2a5e0958097024d 0x116a54cc3a30935 0x1b4437383a50722 0x12fc00a80330c82) (w 0x164254dc8d30976 0x16462bb85710422 0x263a54ec7fb0361 0x1b8422d4a9f82c6)) (q (w 0x115c1e984ba8dc3 0x2a8e00a83a49543 0x2a96217841511a6 0x140e28185050741) (w 0x115c2bf83d10975 0x2a92553c6d70a5e 0xf4c2f7860114a2 0x128c2c38a5d0ffe))))) (q (q (q (q (w 0x2aa647786de94a3 0x12462f2845f0921 0xd400a86410da1 0x2a9446984bf1557) (w 0x156c1e985751422 0x161c52e8a4f0ffe 0x2ab621787d90fe2 0x1c2c552838d1459)) (q (w 0x28b634286cb0d9e 0x105420986cf1545 0x2a9625185130d0a 0x147a557c16906e9) (w 0x23443044ab192e6 0x1ddc0c181810fde 0x147c26b84a70f32 0x1252559c1430a3a))) (q (q (w 0x234c25d83a308ae 0x189c55887ee956b 0xeac2b1854e9563 0x29c626a8a708ac7) (w 0x2ade29783ab0a9d 0x1ffa55cc39914f1 0x14bc2b14abb87a6 0x2af423486d6957b)) (q (w 0x10545518412957f 0x2b0623484969547 0x29f44018ac3893a 0x234c5558aa2958b) (w 0xf4c2ba8a11097e 0xeac2ab88f70ffe 0x161c5568a4f0762 0x1ff421787d90fe2)))) (q (q (q (w 0x14bc55c8aa6949f 0x2a6c5084aa78972 0x293c55387ff07a6 0x1ff4007899b0cb6) (w 0x10bc28b85ef0df2 0x201420887d90fe2 0x293e5628a7d1006 0x18ac4b9c9730fdd)) (q (w 0x2a9e2ef860e9537 0x2a8a555ca9b0a35 0x1b8c367845b0722 0xcc00a80070c6a) (w 0x104c20a84bf0976 0x145c37c800f1336 0xcd449787ec8dc7 0x14ac309833d0aee))) (q (q (w 0x188c52c87ef100e 0x1bec32d89790c56 0x11b42388aab0df2 0x12ec07084570dc2) (w 0x1fc43fc87fb097e 0x200c55f87ff07a6 0x2a6c28d86f91336 0xf4c371842b0852)) (q (w 0x17bc3fe8abf0ffe 0x1fc45628a4f1002 0x29f440188050fb2 0x1b8e297857e88e3) (w 0x2a941e883d30ffe 0x134c3f887f90ffa 0xeac24c47d989a2 0x144c24e8a51125f))))))))) (q (q (q (q (q (q (q (q (w 0x1fe425186850d9e 0x1ff426884d30fe2 0x11c52684c0949f 0x1fbc468845706ea) (w 0x1fec1d08627092e 0x129c3bb84910a2a 0x200c26784d5100e 0x200424e84d70f32)) (q (w 0x85c46783d3125e 0x1c8c55985a90b5e 0x3c47780210dfe 0x1f6436f86d90d26) (w 0x127426a8801149e 0x1b1c38f88030a26 0x134c3f887f90946 0x164210bc7fd09a2))) (q (q (w 0xf4c55286d90e2e 0x85c2d28abf0ffe 0x181430087fd071a 0x1b2c38f870b0bde) (w 0x1fc43fc84a30d8e 0x134c53e8803100a 0x85e23884d109aa 0xf4c3ff8ab714b9)) (q (w 0x156c34286cf1546 0x1fe42c385a90aae 0x234a248c7fd0fe2 0x29e41e883991402) (w 0x144e208852f0afe 0x2aea28ac62712e5 0x1ff42488aa30a26 0x10bc25c88050ff6)))) (q (q (q (w 0x1fe434286cf1002 0x264455844918fe2 0x1c7e22f85cc8b23 0x179438f47778912) (w 0x1c7e53884708bcb 0x3c47b872314d5 0x200c5168aa30ffe 0x1a14367842f0ffa)) (q (w 0x173a342c7f10ff2 0x159c54e82970bce 0x1ffc29788f70b32 0xec41d5868507a6) (w 0x159e2c387fd1006 0x156c2d485910e55 0x29743ff83d3145a 0x1fc43fc85870ace))) (q (q (w 0x13442698a7d1006 0x85c23884d5100e 0x20142f887eb0bde 0x159e38f8801085e) (w 0x1bfc00786450921 0xec428a851f0df2 0xb92248c801085e 0x2a7417485918376)) (q (w 0xcd41b2836306ea 0x23ec31043638fde 0x28d41d1891b06c6 0x3c28987ff07a6) (w 0x147c38286f911de 0x159c24886270a2a 0x1fac38f8801085e 0x85c2f785f10ffa))))) (q (q (q (q (w 0x134426b88070f32 0x11c426784d309aa 0x1fec25c8a7d1006 0x1bd42744217900a) (w 0x2af436b43638d8e 0xf7c2bf436588ca 0x34c04744718b26 0x12dc171840101a2)) (q (w 0x15343ac891f1416 0x187c244852f0786 0x1cc2e885d50936 0x125c083809d0f72) (w 0x119426384c901c2 0x17b43fe87eb1006 0x10443fd85ef0be2 0x1fd42678511100a))) (q (q (w 0x27fc4714491842e 0x201424884e9893a 0x1c4a248c2170fea 0xeac24a4513841e) (w 0x159e32b851a8a2b 0x286c3f646218c26 0x25e4309833d021e 0x2a6c3f7851b0df6)) (q (w 0xd9430684650c56 0xdd44c9851a821f 0xcf4522870486cb 0x18ac54d87ef0a36) (w 0x17fc2e882a10fda 0x17bc3fe810f0bae 0x200c23285f10fd6 0x294c52d410f8bda)))) (q (q (q (w 0x299c2d446858ff6 0x25e434287ff0b12 0x145c37f86fb0c8a 0x18340878801085e) (w 0x17bc3fe84910822 0x20142f6880308ca 0x126a087c2170fea 0x1a1626383d10d66)) (q (w 0x1a1427983ab0935 0x10bc28b86f9001e 0x43c40386231002 0x17b43fe880308ca) (w 0x1fd440287fb0bde 0x1fd42748491042e 0x792087c805042e 0xf142a84217804e))) (q (q (w 0xcec54f44918aaa 0x1a1616485ea89d3 0x14bc37183fd14f1 0x1b1e4ba81328d67) (w 0x179e2f3829b0b9d 0x1b6a36bc09d05c1 0x28438446f581c2 0x162e2c585a88e13)) (q (w 0x20142f7892f0ff9 0x1fdc540864d095a 0xa8416f410f821e 0x1c4e2e184bc8c9b) (w 0x13e438fc4f50741 0x16142048a888e57 0x248c2d647598afe 0x5bc09d4799882a)))))) (q (q (q (q (q (w 0x147432b86148f73 0x15423ecc4e50682 0x120448f47ed837e 0x121c20188d68fe3) (w 0x1fde19e83748feb 0xdda3fcc1010991 0xf7c51747fb867a 0x1ffe14f82e68ffb)) (q (w 0xe8c400c4570935 0xb8246bc4bb119f 0x25bc30948e38526 0xa840fe832c91f7) (w 0x25be23585d49247 0x1be4007899b1569 0x10241ff84c692e7 0x286e20183a09403))) (q (q (w 0x2a3a516c2a1065d 0x1b0431d4a2f885e 0x293e1a08a84949b 0x4fa528c3ad0a9d) (w 0x120448b4a5380ce 0x896112820094bb 0xf5a533c3ad0931 0x245a1ebc03b0da6)) (q (w 0xcba242c48d090a 0x1c042d646d38592 0x29c639584ca94d7 0x266c400c8010975) (w 0x297253ec51b0df2 0x2c40514a5d890e 0x20061e888008163 0x83a542c39b0a11)))) (q (q (q (w 0x662132c25f04ca 0x1cc42f14a898552 0xff44f147318d96 0x2a7623289249537) (w 0x2a04552c4691249 0x2014521810f0fe6 0xadc23b8730821f 0x26ba15bc6150c1e)) (q (w 0x1332398c2a11222 0x107a3f9c46b0212 0x10f44de480587ba 0x26f622189e69223) (w 0x16da4f3c3e70261 0x1d22521c6150b0e 0x232c3a44a81874e 0x175c2e84aab874e))) (q (q (w 0x2ac61528332955b 0x147a4f9c3fd13e5 0x2ace2d487018e02 0x249255ac4650ff1) (w 0xf3448d4ab7813e 0x7440df4ab98a9e 0x2aee152832e83a3 0x1c6a55ec1a3063d)) (q (w 0x29ac2864abf814e 0x177c2c64a6b8872 0x3a425e4ac58bc2 0x246e297891a958f) (w 0x135c411835b0f35 0xac40544ac989aa 0x73410a80c508f2 0xdd41bb81150226))))) (q (q (q (q (w 0xcec38288ef0ce6 0x12744cd87128153 0xfc423c8370818b 0x45408981cd042a) (w 0x19b41ba8377042b 0x203407480c50d6a 0x3161dc88150fb6 0x55c3cd89770f75)) (q (w 0x1262158c14302c6 0x18ac4054371895e 0x11e612d8257103a 0x207a336c4e51495) (w 0x11fa389c5d70ba2 0xe241eb80030bb6 0x29ac2d78589077e 0xe841f6843d103a))) (q (q (w 0x109c4b0807d00fe 0x12ec1e880370262 0x1bf432a899b0c8a 0x146c38286f90dfe) (w 0x207c40884d51456 0x120422b846908ce 0x203440b8a67124a 0x236c20888150fb6)) (q (w 0x1d40388479009e 0x3e43cd40038466 0xe260a181610276 0xbec41040038006) (w 0x1c144778a0d077f 0x1e6c40584e50a36 0x5d40b7817b0ef2 0x207c556861287af)))) (q (q (q (w 0x28ac37d85bb12f2 0x202427283410a36 0x41404f879b1022 0x38407c8107013a) (w 0x145a1ebc3d70276 0xe8c21783ed930e 0x1e6c24d881d09ca 0x202c07c809f0c56)) (q (w 0xf5c0a182b10276 0xc3ad8067101e 0xabc0d24003809e 0x16b431f821b05f2) (w 0xe400d837706f2 0x105c20a88ef0c8a 0x1c1437f82390476 0x182428f88ff001e))) (q (q (w 0x1f6c406880f085e 0x26c200dc259102a 0xbe41578031001a 0xddc1bc807d00fe) (w 0x8ec47786550422 0x143447f87050472 0x10e412c860914d6 0xac400d80670eb6)) (q (w 0x189c410881d1016 0x203400188230c46 0xe02788150fb6 0x3641084a70ef1) (w 0x1c453385f31031 0x125c234881f0466 0x208200dc003093a 0x5d40064039894e))))))) (q (q (q (q (q (q (w 0x125c04f813b0036 0x2042001c003093a 0x11a4233881f150e 0x5cc24b875b0f36) (w 0x202c09d89d902fa 0x208431288230c5a 0x6e38988fa801b 0x1de40ad82fb1312)) (q (w 0x125c1a384db095e 0x27404f879b1022 0x96400680f9020e 0x202c4118821103a) (w 0x204c31686250c52 0xe8c53b40038006 0x1f624b849b093a 0x208203fc1ff0665))) (q (q (w 0x11a41ebc81f0bda 0x1d6c218838900fa 0x1fac027898b00ca 0x9a400643898006) (w 0x18a440e862d1016 0x1943ad83891026 0x2632006c0030fd6 0x126c0af87fb0746)) (q (w 0x41404f879b1012 0x9a4219800d01f2 0x18a44058823103a 0xe24409862d0c4a) (w 0x1fac4c580650eb6 0x1262001c04f0006 0xe26007800d946e 0x10f626a89970ff5)))) (q (q (q (w 0x3f63cd80fd1021 0x204c23fc6251045 0x91a2edc4d709b6 0x1fac304c31f03ce) (w 0x23bc1df83748cab 0xcec0ba87790286 0x202c0b7879b1012 0x1d6c001813f02f6)) (q (w 0x1c1401c851a8dfb 0x20442ed81050dfa 0x25444098143020e 0x5bc3cd81750ef2) (w 0xe63ad8003027e 0x93423c864b0ca9 0xcec28d84e90e0a 0x314054851c8cab))) (q (q (w 0x20242ed833b0caa 0x41c082879b1022 0xc40a87db01f2 0x3f2054c03901c2) (w 0x1632062c4e509aa 0x66207ec55b0aba 0x44c30982ad0b7e 0x2022156c3410642)) (q (w 0x91c0f382ad020a 0x11e413082670fd6 0x19cc0018815049a 0x1bec4bc87050c96) (w 0x3840838811097a 0x10e428e86f91336 0x31401c862b103a 0x2a440586271046))))) (q (q (q (q (w 0x207c22c80fc84c3 0x206430986e30692 0x161c2ad8559158a 0x1f6c40685ad0b5e) (w 0x15744eb881b102a 0x191441082610b5e 0xf4437d89790dfe 0x41c40884bd097e)) (q (w 0x147437c899b01c2 0xe4315881d0872 0x202c3138823018a 0x5c409f40c58152) (w 0x202c00180c50f36 0xbec00d40a98152 0x27c0bc8779150e 0x176c1a3813f013a))) (q (q (w 0x208400180f90f36 0x207413486251046 0x18b440580390c52 0x41c40880a91026) (w 0xe60a1813e8037 0xc0a080030036 0x6e2af860a8007 0x2a625382fb06c9)) (q (w 0x1902062c9130471 0xd0c1ba40fd81d6 0x184a130c2f502f3 0xab61a183750566) (w 0xace12782530c75 0xc8619e896b0ff5 0xe821a4c0ed0c7d 0x13a222cc4ff09fa)))) (q (q (q (w 0x94c0d2447989ae 0x205c0d8455d849e 0x74612081d08abf 0x9060b582570879) (w 0x91a21ec52f0eed 0x70c125458d84da 0x18cc12541c3938e 0x6e42a845db8492)) (q (w 0x18ce00187ba8c17 0x12ea32ac3fb07cd 0xcb237ec51b133a 0xffc1f147138536) (w 0x10524c4c5850b02 0x544409498b803e 0x3fc09249978f76 0x76c50a49c786b6))) (q (q (w 0x157a0edc08f0122 0x2a2a51bc35f06ba 0x183a525c6e30a5e 0x6e412246078c0e) (w 0xc24185855e950f 0x2ab607381349517 0x1e5a562c6230fa1 0x1abc4e74acb82c2)) (q (w 0x132234bc3410d2e 0x273a357c3a1090e 0x23ea00ec439003a 0x110c20f4acd868e) (w 0x107c4de89628887 0x275c0f7893292c7 0x1abe4f586ae9267 0xcec4dec96b06ed)))))) (q (q (q (q (q (w 0x132c2418a1a959f 0x11a44954a1b899a 0x195632a84229257 0x1fc621187f10931) (w 0x126c24b83c3075d 0x1752569c46715a3 0x2b5623285cd057e 0x12da56bc20d1361)) (q (w 0x6f41724ad981a2 0x15540eb81be95b7 0x5a43c141bf8a9e 0x2b7e04e89f695bb) (w 0x2b8619d815f06ed 0x15fa34cc6990635 0x154a112c585044a 0xeb42aa457f879a))) (q (q (w 0x2b961d583a095c7 0x22620dfc3ad037d 0x2b9e29e853f14a2 0xeb44ed87f11249) (w 0x244e48982368fe3 0x12624edc3ad0aa5 0x1021e2c3cd078a 0x1eba020c6370ca6)) (q (w 0x8bc2d146538682 0x2bae34c823c95d3 0x126c24b83ab0d5d 0x2bb624e84988d5f) (w 0x2a02577c0a1092d 0x27da4b0c39912c2 0x6cc16e4a818546 0x1a7c32582370636)))) (q (q (q (w 0x15fe1d4857e85bb 0xffe2c083ff0b09 0x161602c80630ead 0x16143e180550ec1) (w 0x2bc621985ae8b0b 0x147a559c42f1565 0x1d7a4c5c42f1316 0x2bce42187bf02aa)) (q (w 0x146a57ac0fb0275 0x25345794af789ca 0x105257cc143012a 0x2ba41984afb885e) (w 0x1efa574c3ff0b02 0x105257ec83f00c6 0x19440d846e98dd2 0x1f2c0d84aff8f96))) (q (q (w 0x2c0e04f8ad09603 0x2572582c8470361 0x4ea583c5cf0e7e 0x1542584c2e7013a) (w 0xb041964b0b8a5e 0x2c3e04f85d0961b 0x912588c6231099 0x1602589c1d903a6)) (q (w 0xaec58645998b32 0x10c421c886c961b 0x135426b87b4962b 0x2c66082882c962f) (w 0x1dc258dc1bd00e1 0x1e0a58ec7b3094e 0x15a258fc883094e 0x135c3ce43c5878a))))) (q (q (q (q (w 0x3c20a4b21905a 0x83c386838c9647 0x104e1e984128e1b 0x2b42592c3d30829) (w 0x90c1994b2788d2 0x1bba594c29f05ce 0x2a0e25d83a31506 0xe82595c4d51455)) (q (w 0x1c40a04b2d88c2 0x1e8c2728884965f 0x176445c4b17962e 0x24c203804c9663) (w 0x7fc4c4408d811a 0x1cd62eb87349313 0x2cce1cc839b0a1d 0xcba324cb170c91))) (q (q (w 0x4242668b178142 0x2cde23485d0966b 0x1f3a587cb0f1575 0x59c5354b398b12) (w 0x113c1d04b3b894e 0xe742294b3d8896 0x2cfe217851c88a7 0x2d060d382051625)) (q (w 0x2d0e13f82851601 0x12fa5a2c02901ad 0x11441d04b4787a6 0x2d2608184c888a3) (w 0x2d2e0f083cd0ad5 0x1a8c0da819d0521 0xc6c009863f0d1e 0x23fc48382370472)))) (q (q (q (w 0x6760f783730d6a 0x241c11c8033063d 0x67435a8b4d91fe 0x2d320cec1ef06e6) (w 0x7bc2b94b4d83de 0x2d4626a87c4969f 0x23de1e683c311ed 0x69c0fd856b0fd9)) (q (w 0x2d5615186dc96a7 0x2d545abc4690ba9 0x2c1c1704b558a5e 0x2d6e31487c696b3) (w 0x2d762e7873f0bd5 0x2d7e22380690841 0x22f25b0c4a70ee5 0x2841704b6387a6))) (q (q (w 0xaa5b3c49716cb 0x2d543e94b698796 0x2dae2f785ed0f9a 0x75e0ee81d70491) (w 0x14f429881b90361 0x133c264864896db 0x1d5c0b587c696df 0x10bc407494d929a)) (q (w 0xa042af4b71903a 0x13b44f64b7384f6 0x2dde031880e96eb 0x266619d81631331) (w 0x2bca545c3051515 0x7ec2c6494d929a 0x29661bd8a588b1b 0x2be2370c38b0dc1)))))))) (q (q (q (q (q (q (q (w 0x34418a4af3825a 0x2c3e1528b0e95f3 0x2a22ddc3410b75 0x20c40d840a982d2) (w 0x2dee59e852896f3 0x146a5bec21b1215 0x10c43b74b7f9322 0xbfc0d84b8190e6)) (q (w 0x25625c2c3031707 0xfec1f14b8787a6 0x2e2e15e82e09713 0x273a5c6c54114f1) (w 0x2e4637d8b8f92f2 0x15aa5c9c2a305cd 0x1f1a2b5c5510922 0x1b5c09d4b958c5a))) (q (q (w 0x2e661008580972f 0x218a289c5130ac1 0x25425cdc7650866 0xffc2d14b9d80ca) (w 0x22a40d84b9f8b02 0x1b5e36b812e9743 0x15da5d1c3d30981 0x7ec1224ba587a6)) (q (w 0x6b41018638974f 0x2ea61508b068c73 0x14c238cc7190aed 0x282a5d5cb5d0376) (w 0x13fc4f64bad88ba 0x2e1629e8b84975f 0x6c25d8c53d0361 0x10cc4374bb38526)))) (q (q (q (w 0x176445f4bb58ed6 0x136c4414bb79186 0x1a0c3584bb98f66 0x1ac623287d28d07) (w 0x23f25ddc3db13d9 0x190a58bc109162e 0x2e4459f4bbd83fe 0x2efe05d86409723)) (q (w 0x125c24d83c313c5 0x2e7c115858093c7 0x2f0e12d87569783 0x2eca5e2c1bd05bd) (w 0x2f1e17082e50376 0x6ec482c9050f99 0x2f261a7834d1602 0x1cd625e87350c25))) (q (q (w 0xb7a5e5c5ef0f99 0xd3458083031792 0x17b43ea4bc9869e 0xa845e7c7d3179b) (w 0x9bc5434bc99792 0x1eec2fb87cc84df 0x1f4c5aa87ce97a3 0x2f265e486dc97a7)) (q (w 0x2c365868b131761 0xdca369c6d31465 0x1e240d84b1387ea 0x2f5e38485d097ab) (w 0x2f661818bb116b9 0x251c5edc0e50f45 0x7bc4e14bdd826a 0x218c1e988749387))))) (q (q (q (q (w 0x2f6e0778bda97bf 0x21ba5f0c1e70489 0x7bc40d4be380b2 0x5743a94be59012) (w 0x3bc3cb4be782c2 0x2c944074be981d2 0x5443b24beb9036 0x24ec4a34bed829a)) (q (w 0x13c09f493b8472 0x2fc644481b097df 0x3d611c80f50829 0x13225f9c0551275) (w 0x2fd623289eb13c6 0x240e59f80631205 0x25722ccc1fd0b31 0x9641bb4bf78912))) (q (q (w 0x2fee22485b697f3 0x16c62c085b11781 0x25ea206c40d0b45 0x12242f445a380c6) (w 0x95c02a81108bd3 0xf2c042802a9783 0x2734468884c8797 0x27360ec828891a3)) (q (w 0x17425fec589169d 0x6b44f84bff8542 0x2af655e84be93e3 0x300607780550269) (w 0x1b2a601c1ef17e5 0xd0c4a94c0589ba 0x16ac21a8b7c92a7 0x10d42c54b7d8b5e)))) (q (q (q (w 0x9961328732886b 0x162e27084dd0d99 0x28fa399cba91261 0x13846024a3f8946) (w 0x1a6634c8236980b 0x17662ec85e10e19 0x8dc11c80130369 0x3fc14c832e8027)) (q (w 0x16a41de851e8e1b 0x181c28b4c07886e 0xf52604cc050c0f 0x135427084dd085e) (w 0x15ac0f08ada87ab 0xf524c2c985037a 0x26444e789d7180e 0x1aec35e89790c8a))) (q (q (w 0xf562c483770d6e 0x302e31d868b0025 0x4f2606c46b11f9 0xfcc2c7413d80ca) (w 0x303e26a851c8b1f 0xe92608c6410b15 0x2a9a609c6410da2 0x10d421b86cb180a)) (q (w 0x10d63a287230b52 0x10d42d3855b1811 0xcfc0d244358e8a 0x196c4c88745086a) (w 0x9442c48bfd0e36 0x1d343028b7e886b 0xd922adc61311f6 0xd962ad85ff0bfa)))))) (q (q (q (q (q (w 0x18c22adc28d12d9 0xf742c145a781d6 0x9a457845938b26 0x25e401087348b53) (w 0x1cd605f86308bfb 0x11f400883b90d85 0x147430983f1005e 0x44c09a81330a36)) (q (w 0x19f44c88745022a 0xc7435689070ce2 0xbe1a080e509ca 0x44e07784d50d8d) (w 0x2b1a1f8c6ed140d 0xb3c18e447d89ae 0xb5418d467186ea 0xb5647f8907046e))) (q (q (w 0x256c16782d10d31 0xb3e19e82d50d6a 0xb5626a80ef0bf9 0xb5234ccc050ab9) (w 0x29ba16ac0ef0db6 0x8ac2c146c387a6 0xf542ba422b843e 0x196c0f78589169a)) (q (w 0xcf412c83770d6a 0x1146226845087ab 0xc6a36dc1ef0635 0x114048474d9512) (w 0x29960f08a6492db 0xb7a553c6030b55 0x251a5a6c2bd0582 0xa8c4b74b7f80c6)))) (q (q (q (w 0x27261e989c89813 0xfdc018821d0081 0x45418f86150176 0x19cc32589791446) (w 0xd0438286fb0cfe 0x1354441403181ca 0xd5c2af40419192 0xe8c2a9411586a6)) (q (w 0xccc1108368843b 0x92408743f7865e 0xd2e341834a8abf 0x1da2339c4d50c25) (w 0x1a0e58a8761085e 0x91a511c1d90491 0x30560fc8b1584d6 0x1de25bbcb770f75))) (q (q (w 0x1df21dfc6a9077e 0x872178c6a905e2 0x18c09b46a98366 0x9c40db8248982f) (w 0x306e1a4855c9833 0x6c260ec37b1149 0x1644dc4c1f914a 0x96452a4c2184ae)) (q (w 0x20fc02c875e94ab 0x30961e98a269847 0x1d8e3b784d50ec5 0x24da5a8cb510fad) (w 0x2ab2613cb3f1326 0x137c36643f187e2 0x19fc5564c2989c6 0x90621882409857))))) (q (q (q (q (w 0x30b643080e90f41 0xde40d982e905c9 0x8d418f4c2f8476 0x8d635e86ad06ee) (w 0x30c63cd85f10f65 0x25b2619c6450b55 0x13943d8496d84fe 0x30de19a8230986b)) (q (w 0x48a61cc0ef1011 0x2dc0914c3b808e 0x2d406a44f589ea 0x7560ea82e4987b) (w 0x162a4ddc9bb1175 0xb4c2d14c3f81fa 0xb6410c4c4185a2 0x17b443742198d6a))) (q (q (w 0x31161ac89229887 0x19c232fc65f0181 0x19dc46e89a30d6a 0x311e14b82e08ce3) (w 0x16541184c498602 0x3ca625c04503fa 0x1d52079c6370cd2 0xcba31bc16302d6)) (q (w 0xd4c58046698536 0x2dc06f4c4d86ae 0x31460b187a0989f 0x21dc3f088571215) (w 0x22f426a887c90af 0xd9c11681229217 0x7560ea80dc98a7 0xc8a62ac14b0f3d)))) (q (q (q (w 0x135c3cf432383de 0x197632e803a98af 0x29ba503c4d7140d 0x6c238cc1ef0e32) (w 0x17d43dd4c59843e 0x18c11e4c5b8fa6 0x317e072813498bb 0x52c615cc2b0de5)) (q (w 0x7bc45d4a07940e 0x17c44084c619076 0x5543aa4c639106 0x2f0c3e84c658296) (w 0x20dc0f788b69787 0x208c2f888c898cf 0x2e6c02c893298d3 0x2882635c8630eca))) (q (q (w 0x2b2c3ab4c2b9856 0x18c3de4acb98ca 0x24cc3e84c659052 0x2baa499c7bd0fae) (w 0x17c43b64aeb83de 0x17c441d4c6d8eb6 0x5a44264c6f9012 0x5443be4c718f1e)) (q (w 0x5a43b94c7382ae 0x17c44604c7582ae 0x1e2a63cc81d18ef 0x1dc23c5c7790bee) (w 0x1e5a63dc1510296 0x31ee63d877302ba 0x21c263ec8a10361 0x20ea63fc781094e))))))) (q (q (q (q (q (q (w 0x20ea640c88301de 0x59c3aa4c83894e 0x23225f3cbe70ee2 0x1dea642c795094e) (w 0x13943d94c839906 0x10bc4734c879192 0x144428d851d18fe 0x5540b387729913)) (q (w 0x230400e88ba82cf 0xb6c2b5401d8eda 0x1e3c0ae87ae9917 0x21c42f7886882bb) (w 0x61c13d8384991b 0x32462978732991f 0x12da649c34f1245 0x12144ae47778eee))) (q (q (w 0x323e1af8c8e890b 0xb9464ac54d0935 0x325c1d58776992f 0x1dde288849b092e) (w 0x17444ae84891581 0x30c23487770546 0x20cc2f7883a8eef 0x1dde3bb8b269933)) (q (w 0x221264dc4890ba5 0x126264ec83d01de 0xf3c24c4c9f9572 0x146a016c02d142e) (w 0x14bc4fb43cf8c92 0x2a942984a1796b2 0x8cc1518b59142e 0xe7425b47778eee)))) (q (q (q (w 0x6a45d58a62942f 0xb8417f8bd894c7 0x23e25d5c2a11926 0x2d7429889af0a9a) (w 0x18e61508bab0c72 0x22c62f685ef1161 0x1db25d5cc35118d 0x30d63b58bd98bda)) (q (w 0x229c464802f0f65 0x324e41d885f0fd2 0x1eca650c5ed117d 0x1fa44648c870062) (w 0x328e0a8883b10be 0xc2652c0631315 0x1f9c46387b109ca 0x328c2f6885d1072))) (q (q (w 0x2b9c64f403182a2 0x7bc45e4ae7875a 0x10bc6214c9f907a 0x310a651c51f1942) (w 0x1c1433f813700c6 0x17cc4594ca39946 0xe92653c8b1118a 0x1ecc368872b0762)) (q (w 0x38407280fd0996 0x4d420b80bb1106 0x19fc007813716fe 0x147c1e887050df2) (w 0x544031842f194a 0x3f63f488a910be 0x281444180ef1655 0x115c24c848111ea))))) (q (q (q (q (w 0x3f44388925075a 0x15140a880c30a22 0x322405d8c3e9657 0x19fc37c8137026a) (w 0x10bc20b86df001e 0xe8c1d68c7f00c6 0x2cac24e84a50932 0x1fa445388c91182)) (q (w 0x544061883b10be 0x18c4215803a9657 0x1f9444f886d09ba 0xfbe1f788c310b6) (w 0x1f7c42a8c1110e5 0xfbc217843710ca 0x231a1f7c51b0a3e 0xe3c1ec47df8bda))) (q (q (w 0x105c36886d5074a 0x18c2178ca516fe 0x20e43f3886f0c82 0x3c65085ed10ba) (w 0xfbc38286f90cfe 0xe040168092871f 0x10345cc43d98706 0x28540c38c8f011e)) (q (w 0x27464b849b16de 0x1a0c1ec82e10142 0x144428d851f084e 0x262c414440d8c56) (w 0x328409a80eb006e 0x1cc20687050cfe 0x328c05d838f00b6 0x15140a880c30466)))) (q (q (q (w 0x18ac59584a70ada 0xc41e7440d8eee 0xb841c1837d024a 0x2adc050809b00ea) (w 0x2814402850700f2 0xeb424c848111ea 0x2cac253840d124a 0x54406185110466)) (q (w 0x21c2018c62b0eee 0x1e641d88c101fa 0x20e443781ef18b9 0xe3c382869f0bda) (w 0xdfc04940fd87de 0x2dbc50a8187024a 0x28404e80990936 0x109c34183d905c2))) (q (q (w 0x144428d851f099e 0xd409a41878c56 0x1c1434f867f047a 0x3f402d8073030e) (w 0x30c03c8ca30176 0x6cc119854502a2 0x1ddc018852d0ad6 0x151457340798c56)) (q (w 0xe8c086823c81fb 0x12644dd8063085e 0x127425388e718fe 0x15ac0d980fd00f2) (w 0x144411980310a5a 0xc631587770186 0xc403cc777194d 0xc0c2c88ca68063)))))) (q (q (q (q (q (w 0xcba018c7770062 0x310c438410d853e 0xe3e29f854e830f 0x4321e7cca11181) (w 0x1c1433f813501c2 0x18c1e7842f0a3e 0x18ac4d4837d030e 0xf660a887770062)) (q (w 0xdf420f857d0c85 0x14b424089a911ea 0xeb407e89250932 0x1ddc061851107b2) (w 0xc603c862b0062 0x1e60c3842f079d 0x22ba1ecc5ed1181 0x103645f83ef8be6))) (q (q (w 0x153e37c84311645 0x322426a8467163d 0xe8c20b800f0df2 0x18c21784970932) (w 0x30c64288c118fe 0xc4253849d02a2 0xc424e8a670c56 0x2182018c777194e)) (q (w 0x4cc0318c6501de 0xf0c25b457d826e 0x248236ac4970936 0x2c844154777875a) (w 0xc6313803090ab 0x257c1c682511499 0x16245fe89d7067e 0x17bc2f68b6b0f9e)))) (q (q (q (w 0x196c32289790faa 0x147c37c86ff0df6 0x1edc31587d1085e 0x1f0c3de87d70f92) (w 0x311c58042518062 0x28bc2fd861090b7 0x1aac48386450e8a 0xe1414683350db6)) (q (w 0x162442d828114c6 0x1f443eb8b550f9e 0x1f3464787d50c56 0xc43de87d50bde) (w 0x216e6458b068d57 0x1c8c4eb895f0869 0x216c2958b4f0cb6 0x1f3c2c486ab0606))) (q (q (w 0x1f243db87c116aa 0x1f542f787cd085e 0x1f5c3de862b0fa2 0x17b43e946ab8062) (w 0x1d5c3ea86ab113f 0x9440a18c7b02ce 0x59e01887c30186 0xc40b384a70fa9)) (q (w 0x177c2fd8b7c82cf 0x183c19f8437086a 0x1d1428b895f139e 0x1c6c32d89910e46) (w 0x3f2128c589169e 0x2a745a882510a56 0x1f5c3e487b70f82 0x2d543e787d10faa))))) (q (q (w 0x18ac3ea84a7113e 0x2f2c01887bd02ce 0x59e31380310faa 0xc40b38931179d) (w 0x2d4454e87c284a3 0x264428f851b085e 0x79c2c485730e36 0x324449a852b0f9e)) (w 0x1f442f687d31752 0xbfc580834f0c56 0x1f5425381670606 0x15ce01887d704a2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12215115830),(2,19647258394225192422604814),(3,1805979736741068806),(4,10200997912),(5,14698152095),(6,1504321028166901774),(7,3383631),(9,747804643539490373091471999016),(13,62481017768964913116192491671568973864),(14,39881586313959245351701369235456884768),(15,2892111),(16,3416411),(17,1094503917571162290),(22,101716101103753),(23,20771215915279992755492794126762762269),(24,58337423016358905968320537),(28,10671472673),(29,14315123807345938333762),(30,1135006073687965820),(31,3023135),(32,1135026960918650973),(33,2744607),(59,24181431293125797785845777),(60,1090003065044213841),(61,1044962120432017583),(62,7748069404107633590286),(63,1058448728716075162),(70,53199082463666751791022216),(82,1094504467595583658),(83,3514703),(84,4464548965583463874585),(85,1134992872366907451),(88,959382181297471641),(98,1445681871819456526),(109,8929061886975671803965),(121,163425615864568328805763072006),(122,24181431311148993462222862),(126,131956899332303),(134,103366643867802),(135,1425454),(136,19647110820264355939139598),(137,309514329630138465305336471574),(138,6973711533059362496566),(151,113811198828698),(152,127007553347786),(158,788217906391629969),(174,8855139800492855271457),(179,58337533809446877370114073),(188,11806479192865420779552),(195,16242032718),(197,123705662341150),(204,34458075451054643992690728),(206,1271288134118283426971757827006145081196797986),(208,3481903),(209,2842939),(210,14905419600110310195234),(218,10847144912192706764806),(223,1040455772629549230),(225,1035927981598785678),(232,100067437764751),(234,7969822202790619119769),(235,128104850071694),(237,62871485144761566481203340),(245,264949393987766175309473579014),(250,1139513522008596634),(251,10994736874783114616842),(263,15089887040847405711394),(266,212523165492200682788326650029407069528578917757329434),(267,70124486732194071539032209),(268,11843057419692470886414),(270,127558852329543),(274,1058470170803519662),(277,129206173704365),(282,1059696320886729280101571313679),(288,309514329630133965006056054801),(296,58337460022470582531907609),(304,11806479223652350337056),(306,112736502093620529255030818),(311,1040437628540108969),(325,8855301946026721869968),(328,1378164161762459699),(342,114859759342597481028821024),(344,819708462857895969),(345,117269494144196338226946082),(347,517249969341432039186687935647780430217282),(348,36269877760486248263516184),(359,37781330205429361757511722),(362,8458542304514273450104985848602655),(366,1072111691360620170398830813226),(376,105563317280823),(391,105565532897432),(393,11806208971939372072977),(400,37781330205425513064038426),(401,94904624852840169098043423),(415,14020088512500382261301),(420,122407096840658888262115334),(421,2515266397298923014271456770277404),(432,990912328437964954),(433,2515266406971510306941989988876316),(434,37783396411922745173442592),(440,15101116569),(445,16309330130),(452,1860105398729170958),(454,194621209362531),(455,127008962789574),(457,24181431293134594952708110),(458,86322065391674),(459,14794739153262386675778),(466,1468229558448218118),(479,100065759207481),(482,15638249640),(485,114910240563337),(487,16242311280),(490,20771479611373918284407259527203119136),(491,16241836086),(492,16107069552),(502,29319845722925073020010510),(503,131956831314032),(504,264946977058585738679398146062),(506,1445681871819423758),(507,76169411027718040785748122),(508,123705259687960),(511,129207784546474),(518,133057014972528),(521,12322906976431257542726),(538,11419330890557600452357785333550205835935274565666),(542,1094503917571219669),(545,1085481323207401670),(546,1026937277300465809),(552,1085492868750647441),(553,8265100726655300206736),(554,72543814295617704243101838),(556,1026944424931295389),(557,185825116192851),(568,1085496717980950733),(569,125358889861273),(572,29319808829428677921341469),(573,1769685),(574,12765583798204147130397),(575,123707272953910),(578,9298262524265634586809),(584,127008761258150),(602,1026944424662892697),(627,138553565610048),(628,29319845722916825340444701),(633,1139536064883155144),(634,66196547657538609962229900),(641,1139536064882999453),(645,1135030266232520860),(646,12987016787981636993041),(649,2434149150677748454006948261855266),(650,127008090243273),(652,19647258394216945615552526),(656,1745049),(662,16242262243),(664,15705358563),(665,15637995687),(673,16443482301),(679,13023838208638473871374),(685,443220316574990212290379595807),(686,122105197422654854925770786),(687,96768164479022),(688,13282196222757367775272),(689,132506655146185),(691,1715924790516842528),(692,128108541313192),(693,1080990919329906854),(697,5111739206755793808880616687796249),(702,5801308950768048777592174132060182),(703,1040450824827379878),(706,927828394320977935),(709,123315045737123898500644930),(710,1085496714558021774),(711,2515288693821595332952751874785324),(712,127005942538409),(713,1085496716705767594),(716,1139539913509134509),(718,1135039063399416012),(719,1135039063399415980),(720,1135037413930401964),(721,23878056036510077672480790),(723,117570471193471488694116358),(724,13577312602188029632529),(728,1135036313881682090),(733,4612203982417885093917),(737,1769555),(740,9335146991469098057834),(748,2535600817310809674953263623241762),(749,1053944579131490446),(753,13724918087124272185396),(754,139104530219221),(755,1139544311555645621),(756,138554908754137),(757,138554908508340),(764,1837534626316075062),(766,1032515441575152628765896966170),(771,7708187196958688130282974519984208),(772,94907170881870340119027738),(773,1044962122311000233),(783,3579064710499651502097),(784,37783211944482009621430304),(792,1751936541212622854),(793,12214255646),(794,1769950939722104838),(795,702640713217089569),(796,9298253493974487982254),(797,14315123789751604543522),(798,123707943944256),(799,1823994135250550790),(800,1842008533760032774),(801,12617998506),(802,3481969),(803,3023169),(804,1135030266030686301),(805,3547451),(806,1094477526137757862),(808,103366643802285),(809,8855139785649448001595),(810,8634058125027915120782),(811,3121505),(812,129206173802669),(813,3383659),(814,10293733599277256081474),(815,1765440742353985542),(817,3318039),(818,3547417),(819,87421711761561),(820,1094478076094881946),(821,3318043),(822,37782510927659966457446429),(823,3416349),(824,86742825904327642453377050),(825,14020088509750865256508),(826,13825917006),(830,3514655),(831,3547423),(832,14499591230488700059682),(833,1080977169931051089),(834,138554908508349),(835,1801505829297111094),(836,12550668447),(837,3186983),(840,3350823),(841,3481935),(843,309519165923766777377276010522),(844,170157800778040553344717729201773397532706),(845,127005875388591),(847,3547439),(848,3186995),(851,1589797059895279630),(852,127558851551271),(855,1040456872946712730),(856,986404327475003422),(857,73450951463264434129682638),(863,1026944424327389391),(864,3187043),(865,104576031414278396255363103),(866,1819520227806593078),(867,29319845686869884500394006),(868,3219811),(869,14942313105852063088706),(870,15052993570294320398402),(873,73450582312183786861117594),(874,123159531110552),(875,932346290217803935),(877,11585037196439035723823),(878,12215107614),(880,4206308054953573843016),(881,1094504467595583690),(882,3318099),(884,1562793056464879630),(885,2842945),(886,2842911),(888,3514715),(890,1414228699687387195),(891,11585118278274758623261),(894,29319845736440270149992480),(896,1661881594719895584),(897,11806208973589243494429),(899,1053945129088696474),(900,128657021952174),(902,103366643851421),(905,1094478076094881962),(906,2974017),(907,3416427),(908,264948790484262715057731133471),(911,8412710713539419504797),(912,109411771653769707727052827),(914,1794264),(915,34156139261156903793066016),(916,32342381650910976496230442),(917,1026942225773822109),(919,3383667),(920,1094501165839081646),(921,1135040711928275127),(922,117570471175457090184601610),(923,24181431311140196295327758),(924,12349530151),(925,133605831188693),(926,3449209),(927,133605831123122),(928,34155069322960886986653713),(929,23879015370781403396653070),(931,19647110820272602746191886),(932,8634058125577939419334),(934,52174511276858908223245567086349860904),(936,1418702609883824188),(940,9298240006267967611082),(945,9298140877039728304144),(955,8523422702080093708430),(965,126456052252696),(972,34156139261164601313984526),(979,12281389107),(988,87421711761553),(1004,37782916796570231252451357),(1007,138554706460793),(1014,8560329705972183711912),(1016,127008895525006),(1017,133605361270971),(1018,125359158403281),(1019,11806479192865622130720),(1020,120960977617053),(1021,11806479192865622065184),(1022,1139539913509396685),(1023,12550856870),(1024,1558357084788719707),(1026,1058460275534569670),(1058,133606032556210),(1066,8265123232005697019962),(1067,539769061058762446553242501160),(1069,623995230898850858423259947176),(1091,16309330098),(1103,133051511152670),(1109,1058448728581857446),(1112,16242229369),(1125,133605361385670),(1126,8264925050529462878257),(1127,680007),(1128,8855301942176215605295),(1129,12322934001327489499206),(1130,16108011632),(1131,1558296054712582215),(1132,15101190345),(1133,1884342),(1134,3383583),(1135,2629919),(1136,1035951069798907993),(1137,102816686727349),(1138,1292568831210160160),(1140,10551947470165694996502),(1141,126454038732824),(1142,15436873824),(1143,3547457),(1144,1292568830941724704),(1145,8264979067335235330075),(1147,1094503917571219657),(1148,1990854),(1149,37783211921949166198521888),(1150,120960977617083),(1151,3383599),(1152,1292586425275514912),(1153,279803768724178316658479456278),(1154,15436333086),(1155,3383611),(1156,105565532897453),(1157,9298212975316300472413),(1158,13893165238),(1159,131953610063975),(1160,1085492868750647503),(1161,1445681871819456550),(1162,126458870571104),(1163,1058466873409683663),(1164,12282380345),(1165,73451099037217024275710150),(1166,133605428519114),(1167,1026940026280878283),(1169,8966176069101918019757),(1170,15503868111),(1171,16308961463),(1172,1094501717138530487),(1173,16309305499),(1174,1058448728514674830),(1175,15503917257),(1176,133603213639863),(1177,41875550106091177529371455989481717774),(1178,1094478076094898346),(1179,11806425149669892284448),(1180,8855419025868775497821),(1181,225322920576877649162462814222),(1182,8855139778499468304443),(1183,792347517355601883927392223264),(1184,133603280773279),(1185,8670739917045080899614),(1186,126456723087424),(1187,10551947470165694996494),(1188,86441775180659589822799886),(1189,11142315338119512449038),(1190,1008911880251637793),(1191,1013423728900579470),(1192,123705729622158),(1193,123617277192009961460531234),(1194,10551893412126692425745),(1195,16309305557),(1196,4612172457219889520669),(1197,11806479192865622130736),(1198,138554908508345),(1199,13577348635934796931113),(1200,128657491878089),(1201,8892357580805170086086),(1202,8892366596800853450951),(1203,1364608281359892494),(1204,10551974489564368805902),(1205,1445688469694529562),(1206,72845455256526777952116878),(1207,133605831172274),(1208,3121499),(1209,874050953899138724460071870538),(1210,1292586425543950368),(1211,10738720925),(1212,3416445),(1213,14508844000472858901004302),(1214,102816753819802),(1215,106113543676058),(1216,123705729695897),(1217,1445688469694595098),(1218,1080990919330029743),(1219,1589814654229069838),(1220,8670987648019868377263),(1221,34155733468823776722681870),(1222,1445699466153213966),(1223,29319845722916825407553568),(1224,3514721),(1225,2892097),(1226,626466576804301995803847852168),(1227,8264961087019103297561),(1228,29319845686888028321480733),(1229,3383643),(1230,2892123),(1231,19647258443769736931311642),(1232,1062978718233223343),(1233,3416379),(1234,2580767),(1235,16241918016),(1236,12550865079),(1237,12886392896),(1238,15033876576),(1239,133603213631654),(1240,247607957051759260403119505414),(1241,1134993975368638494),(1242,11142315338119445266446),(1243,119308287082633),(1244,19647258394225192691040270),(1245,1053944579064004651),(1246,19647258443765338347929626),(1247,129207783759915),(1248,3481963),(1249,32644945066126123295170586),(1250,103915594293390),(1251,9335043396030130528404),(1252,109411771653779054783848495),(1253,1080959577744744497),(1254,8855301948225745174700),(1255,14020088508102268911676),(1256,12349530163),(1257,1026944424193155276),(1258,133605361270938),(1259,13577366650333239574576),(1260,123709622050970),(1261,127558852665510),(1262,1026944424931451080),(1263,1058469622188753101),(1264,7084252354570109820987),(1265,125359158345932),(1266,125359158345937),(1267,8634116677870720508108),(1268,1720521),(1269,120410617782426),(1270,125359426838732),(1271,12282282035),(1272,105565532823704),(1273,1026942225236975816),(1274,126456253759655),(1275,126456119574702),(1276,1094477526070542490),(1277,133605428519066),(1278,13577348635934797078569),(1279,16309248216),(1280,130306826453197),(1281,1094498968963555482),(1282,1058466322915647686),(1283,32342344752912628957028366),(1284,309504657042854804172140847118),(1285,8634067138824709456076),(1286,11806479192865420607517),(1287,309519165923766794971811274812),(1288,34155733486843123370377230),(1289,13356005721448725102666),(1291,1008925627301560472),(1292,1053962723422486682),(1293,8412701700842472407194),(1294,134702725243050),(1295,29319698112917294823981070),(1296,104576695564619044209549341),(1297,833262149673730190),(1298,515043509127709532471063355532),(1299,12765709902292852490266),(1300,1562802403186245664),(1301,29319845736440270149648410),(1302,1094478076094898330),(1303,111225787599529900205940815),(1304,87421443252366),(1305,1099011914909311159),(1306,29319698112943136233275424),(1307,7121294492848293650486),(1308,29319698112917294823981078),(1309,13577312604388730871887),(1310,1085494518957400233),(1311,12987052816778052313120),(1312,1873550777474809888),(1313,940907276197746886020248076348),(1314,1950094376806318112),(1315,15101214873),(1316,10671570977),(1317,76171292834334579537576138),(1319,940939013525403965817992208413),(1320,127558852821199),(1321,113810192195729),(1322,111225344855148633803726895),(1323,1720409),(1324,1135040711928479954),(1325,76171292811814382176207058),(1326,1058466323519676623),(1327,1562802403186180128),(1328,4612208486017445355549),(1330,1040455771153162409),(1331,15503917263),(1332,1855536378965327952),(1333,34156139337730741036646417),(1334,14020088512500382269497),(1335,12765561280205473407007),(1336,8412701696994047139994),(1337,29319845686895725909377038),(1338,240188175867049786649616834577),(1339,29319698112943135964528654),(1340,8707921672962785788108),(1341,869297544366366874),(1342,59845407153655643204304928),(1343,127008090243279),(1344,133606099312814),(1345,60147454136610015368790030),(1346,8265136760399987286172),(1347,1040428282691272873),(1348,34458075464566542386429992),(1349,869296444452053046),(1350,123705729687694),(1351,13577366650333239771216),(1352,34155991687204313848217632),(1353,12765709898993713274909),(1354,126457998663854),(1355,990895282853224588),(1356,1720391),(1357,1026942225639629000),(1358,133606166716623),(1359,29319845722916825407553565),(1360,12766097217358431739983),(1361,100957333674368742474727496),(1362,16309346511),(1363,13577348635934797013040),(1364,2744641),(1365,73450877590707101048078537),(1366,10551947455322220896270),(1367,11806353092076122865689),(1368,133603213525146),(1369,34156139369260888915304480),(1370,133605428519069),(1371,15503843483),(1372,8855477612254001307846),(1373,133603280773274),(1374,27808651491857247890653210),(1375,2974031),(1376,1990872),(1377,1990745),(1378,139098825031710),(1379,12765561280206010277917),(1380,57128644878783260614418486),(1381,711654512695975969),(1382,37783211921949165929889821),(1383,19647221500734295821754394),(1384,15436759246),(1385,15436832974),(1386,133605831172277),(1387,2028404386888390116774549011906566),(1388,8265118742702674354337),(1389,127005942538415),(1390,8043465016613079097377),(1391,126456119541915),(1392,11806208973588706598929),(1393,127008761307302),(1394,1040456872476901575),(1396,76171182131347188388020378),(1397,32340979549720044529565710),(1398,1622105),(1399,1769651),(1400,13577312602188029493265),(1401,554660008826812758685718421535),(1402,102815075917981),(1403,12987070831177165439005),(1404,8006751720835307077793),(1405,12322934001327489499150),(1406,7600923336362504347663),(1407,56826413414915290053197854),(1408,810742502202261534),(1409,15436726427),(1410,864790096045736000),(1412,100616455323807),(1413,1094503917638443174),(1414,8375664084311025746090),(1415,134156727582907),(1416,139101106733120),(1417,19647258430254539801411598),(1418,788225053955334286),(1419,120960977436859),(1420,1008893738108059706),(1421,8523323604193573470351),(1422,702645111263797276),(1426,12322906976431257542670),(1427,16309338318),(1428,842273747377537167),(1430,125358487208136),(1431,927837191421509776),(1432,8929278042715825545322),(1433,1135028616763613340),(1434,120410080772283),(1435,16376553650),(1436,8633787863964255625246),(1437,36574175493945280184918033),(1438,1026944424327389329),(1439,12987016787981905813536),(1440,1053944579802652841),(1441,8892141388778314014750),(1442,7969898751338826858641),(1443,12765628834750780792858),(1444,990912328639144093),(1445,131957033476281),(1446,103916131229862),(1447,13355929156955920621615),(1448,9298140884736309698590),(1449,594282251772298576948570202283),(1450,1094503917570736158),(1451,16309305522),(1452,1135040711928242354),(1453,132501755133982),(1454,1135040711928217778),(1455,1013423729169260689),(1456,5829855740962542395422),(1457,9298212923638247186507),(1458,14161477815),(1459,14497022135),(1460,114910240571529),(1461,129203220455454),(1462,8634098642579275219111),(1464,8855364996965891448886),(1465,7121262966551994310710),(1466,1026944424931451097),(1467,7600878300365559554063),(1468,837768498281513018),(1469,68917073743777711762178193),(1471,86441553765684210439553055),(1472,9298086833846011830353),(1473,8412584594056745943208),(1474,1022423230701822124),(1475,37782916841612276182507549),(1476,119860794867915),(1477,103916198355125),(1478,8671001163217602461900),(1479,15385147569556775731260),(1480,309519165923789313519502458912),(1481,16308953254),(1482,106113476067358),(1483,101167351988383),(1484,8707921672960638042284),(1485,8265069165717538734161),(1486,123706803478673),(1487,9298240006267967209642),(1488,98967590600824),(1489,12765628834200420999194),(1490,13355924648408021327914),(1491,1058442681200779430),(1492,9298253512116429856951),(1493,9298248970028995846237),(1494,8634067138824910782668),(1495,1026944424931434653),(1496,124806650757288),(1497,8412557571359201657000),(1498,8929151952371149840465),(1499,9298249016208954138736),(1500,981870489063325789),(1501,8412728727938801459403),(1502,129205234262191),(1503,123615100178952994213257226),(1504,19647110815760756311769105),(1505,8855148803289835233310),(1506,1040432681274720431),(1507,8523422685585540047020),(1508,869298644481982494),(1510,10604142622),(1511,16241639454),(1512,126456052301854),(1513,1040418382992457758),(1514,810742502202212376),(1515,9003105611335123484846),(1516,9664618512),(1517,981870484633411611),(1518,86446239585456102966550542),(1519,8265123242997524987979),(1520,96768768655403),(1521,8929151935873978343439),(1522,8633913996085943459883),(1523,702645114417979425),(1524,711654509138894875),(1525,827014676003959742973000204302),(1526,1008885483583037465),(1527,10738720783),(1528,1008905284121591904),(1529,225322920576877649162462814225),(1530,133605965389978),(1531,138554908549305),(1532,11806425149670160719904),(1533,8892393620597305114769),(1534,109412398870107956040917039),(1535,1099011913835569335),(1536,86441553675605619815735313),(1537,264946673646399610962649014289),(1538,122408351372412926619615298),(1539,111234162421339913628229664),(1540,133605831172279),(1541,411078048925814595148352666896638757109794),(1542,133605428519099),(1543,12987070831177367158816),(1545,30830265051111517839245318),(1546,842269349196734606),(1547,10551893420373096783894),(1548,824254950418817166),(1549,136128068075627420567365118791552516448262),(1550,15369650290),(1551,1089970077414260850),(1552,23878683284360327426474001),(1553,7600923328665922953231),(1554,104576695564622343550132250),(1555,279803768724178326555694850080),(1556,123314123386407213708361757),(1557,309517351944682983435171766286),(1558,8043708243427744768027),(1559,792372905793825371783038238734),(1560,12215091228),(1561,1914091971288039472),(1562,16241524752),(1563,8707655931444491026493),(1564,6863008500583537827867),(1565,66498483964537087903039633),(1566,6789217058629136621704),(1568,23878388113937700028153887),(1570,9335147005211651268781),(1572,133602945179801),(1573,596758130264273693579135918225),(1574,6973711525362110013470),(1575,65289853400915678606860424),(1576,7600761173241754034209),(1577,41875144472763757057525538908229812372),(1578,7084252339176946802719),(1579,7084252339178893434944),(1580,1026919682966642856),(1581,133053122068510),(1583,10551803340134145040398),(1584,1053944575439527979),(1585,14631223386),(1586,7600896314764337471503),(1587,8855491099955487432747),(1588,16912924796),(1589,37222562414920511100912505753277169711),(1590,12214992912),(1591,12483739706),(1592,8855301930079440609313),(1593,864774697848676383),(1594,711652310518341665),(1595,16107044919),(1596,16107618416),(1597,711654513232846881),(1598,1080962878159519856),(1599,927825092632322126),(1600,981886981401468955),(1601,837753100084912186),(1602,1134990677303369817),(1603,1134992876058189917),(1604,106394327491067840591265824),(1606,15436726350),(1607,869295894763380881),(1609,623978000606368375088116662303),(1610,127008828440743),(1611,1040456322586706103),(1612,15436562490),(1613,8966135552649935339698),(1614,9298140900131283918875),(1615,9298212957725321977899),(1618,279803768576604378913216659487),(1619,1982694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574500,get4 s2574500 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574500 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa842efc0ff065d 0x31ec2f687d30d57 0x2c041a780c30ae6 0x1f540b3830305fe) (w 0x2ea22b9c03104a2 0x17b43e989230a62 0x2c043ea834f0ae6 0xc412882ff0606)) (q (w 0x1a9a018c62702ce 0x59e02a850d04b6 0x20aa017c28d005d 0x1ec2128c79d01ce) (w 0x1f9c4518839005e 0xbe2f682e110ba 0x15ce3c885ed0f25 0x1a9e46081670ed9))) (q (q (w 0x17b41e781670ed5 0x59e17281b30d4e 0x16445d0829505c1 0xb8414a8c1e8d4f) (w 0x1a9e64786a70bda 0x249c315859102ce 0x5543538c3482cf 0x59e493859102ce)) (q (w 0xbe2f6802f118d 0x1ecc2c8c5ed0f61 0xa3464946a78296 0x249c353802f05c2) (w 0x12745b3402f82ce 0x1e42017c02f02cf 0x23ac3c946a78bda 0x8961f0822491cf)))) (q (q (q (w 0xbc47ac927194d 0x22662f78898805f 0x1612490c5891661 0x10e4499804f0fe2) (w 0x1f443e58bc30eae 0xb940dd81b09267 0x24cc6478a159892 0xc43b987cb0c56)) (q (w 0x24ce0178b550f9e 0x1d3c32589d10db5 0xd0431587d1139e 0x1f3c499879709ca) (w 0xbc3de87d716aa 0x24cc0178bce9267 0x302a017c02f120a 0x1d144af833f086a))) (q (q (w 0x1c7432d869f0e46 0x1e340f7858917fa 0x151442d852b0a5e 0x1dfc3ba8787059a) (w 0xbfc5ea82090f26 0x1e3c3bd87950606 0xc401783050c56 0xbc182879311d6)) (q (w 0xc143c986a70062 0xbe3138031005e 0x26a2104c0310f25 0xbc104833f860a) (w 0x17b431c87908413 0xc4104802f0466 0x8e2017c02f067e 0x189c017403192ce))))) (q (q (q (q (w 0x321c2f68baa805f 0xcfe2c48b3a8413 0x7bc16e89d70ca5 0x1d5421c87ae85bb) (w 0x1ebc12d82dc886b 0x22d216ec7550f5a 0x96c19f46538bde 0x1d7441a88371076)) (q (w 0x10d416e433f8ef6 0x74490861485bb 0x25e416e83410c26 0x1c1437f86fb0c8a) (w 0xcfc1e782090a36 0x1f7c464401d97ce 0x26fc11b401d803a 0x2b1a16ec25b14d6))) (q (q (w 0x25da0d1c6f70346 0x325a0b8c02f02e2 0x1a7c61a82dd0142 0xb8417287050366) (w 0x18ac1e782090a36 0x5c45f3892702ce 0x30d402c898682cf 0xe8c3418c7f1912)) (q (w 0x2c74272849901fa 0x14b400e849d190a 0x18ac0b88be702ce 0x764938ca7124e) (w 0x74017817b172d 0x3740ea802a803b 0x740bb8b9681bb 0x14bc42d401d805e)))) (q (q (q (w 0x21ec2f7888282cf 0x1b542a68c9a82e3 0x17bc45d41d58936 0xb761c1801c8413) (w 0x4ec09f8ab700e1 0xb740178233067f 0x7060e08b08886b 0xbc11982dd086a)) (q (w 0x2c2216ec01d0606 0xa8c2348ac103aa 0x5ec00e83050a22 0x5ec0e0802f05ba) (w 0xc0c017823305ba 0x5ec4bb41d5803a 0x61c03c83ec886b 0x126c24b83a3093a))) (q (q (w 0x19240e0809f156e 0x4ec09f800b009e 0xb740bd862b086a 0x8cc00e830303aa) (w 0x21c200ec02f0a22 0x1daa03cc76d00b2 0x8cc46841c197c6 0xb7629f8bf483ab)) (q (w 0x25da1f6c3530e19 0xa4c369443582da 0x9fe13f8c4a8d4f 0x144a369c2c11715) (w 0x66c2ec45138a6e 0x1bde1528bd68bb3 0x2f022c7c5390b1d 0x14bc2e646ff82a6)))))) (q (q (q (q (q (w 0x9fe1ab827e8e1b 0x19b22ecc53b0bb1 0xe6c229466d82c6 0x741c189a888a7) (w 0x76017801d0d12 0x72017c64b0639 0x17b4448401d8c4e 0x5143d7477f9126)) (q (w 0x8bc5cf47878fa2 0x216e0db88aa8fbf 0x1e3a455c1bd0ad5 0x266c54947878f0e) (w 0x2486649889291a3 0x11944ef89ed092d 0x19241e8891c9267 0x162434b89c3099e))) (q (q (w 0x1f1c446834101ca 0xc7234bc7a5105a 0x1a5c447496781ca 0x2fdc2e94697912a) (w 0x2b04151849b0a9a 0x21d22e9c4691612 0x22324c3cc03153a 0xe824dfc82d18d6)) (q (w 0x174c5cb45158a2a 0x170e24e85c28ba7 0x201e403801d1129 0x2d3a4e8c73b14b1) (w 0x71c0cc85350a72 0xc7c11e82130556 0x71e0f7894b0646 0x19ec4d187170342)))) (q (q (q (w 0xc8a109c0ef0cee 0x135c44142ab851a 0x26764ce8b468647 0x277e07484d7167e) (w 0x29365f48bdb0f89 0x252a531c0e9168d 0x84c5bf494b80b2 0x17b44494a6b80c6)) (q (w 0x18b400e877e9527 0x74476477f821e 0x189c31c877e953b 0x18b454e810e8c73) (w 0x1dfc1c18926953b 0x22344c389be8707 0x261e3b2882d111e 0x261a4dfc9270efd))) (q (q (w 0x261e44788cd17da 0x81c11884050b39 0x261c022802d012a 0x59c1be87850d2e) (w 0xe0418283031706 0xe0c2e987c7137e 0x74444877f153a 0x189c4038639021e)) (q (w 0x2b6c016c62d0c56 0x122436a416791ea 0x11a456082a30ba2 0xc143168ca7040f) (w 0x18b4103423182ce 0x2e140fd852d060a 0x22ac1c081bd048a 0x59c181802d0462))))) (q (q (q (q (w 0x31d43df402d8c56 0x1a9c5ae416798e6 0x2e5c4fa8b088463 0xc1614f89f68607) (w 0x28c2195c3350655 0x159c339437d80ca 0xcf441c438189aa 0x101605082e68707)) (q (w 0x159e288802d0c5d 0xcbc0f383351371 0x244c1bb459d8666 0x18e647789368ba7) (w 0x18e234bc7010b5d 0x147c34b87050c06 0x191c49b463984b2 0x96430086050b5e))) (q (q (w 0x2b40c080d48d2f 0x1c0662a87be8d4f 0x1b523bfc4d7167d 0x116c060846d0186) (w 0x190400386e70cc2 0x19fc47489470022 0x146c515870508ae 0x28a236c0ef0a22)) (q (w 0x2b044938207019e 0x144445882a308d2 0x22ae0c08120900f 0x14c247acc571081) (w 0x22c42ea85c90ada 0x159c04e809f15a2 0x55c3cb4567900e 0x1f0a380c70102c6)))) (q (q (q (w 0x1322458c83f02ae 0x55c3e6491389f6 0x26fe2f789879092 0x26de06c89b701a9) (w 0x329a304c64b0c11 0x11bc3704a319502 0xb0c06783149503 0x2b0417380a3036e)) (q (w 0xb0e1518469124e 0x28c60168a31194e 0x14c42b685c90c5d 0x14445688ca70baa) (w 0x28c404f809d005a 0x2b1e31188c6953b 0x21ea573c6231169 0x188c1184b078bde))) (q (q (w 0xa8419981ff0a62 0x8c654e8ca7060a 0x135458ec33d06c9 0x17bc4248ae7163f) (w 0x8c454e802d1932 0x9cc0db82448463 0x8c61188b0695cf 0x329a34cc2610d31)) (q (w 0x2ffa4fdc23113f6 0xa84197846b0a86 0x212458e88b488d7 0x11ac64c88498bde) (w 0x27ec2678231194e 0x8c654e8623005a 0x8c465385311255 0x27ee56f823088d7))))))) (q (q (q (q (q (q (w 0x16dc2c1841b07c5 0x9b42ca81fb048e 0xe6c1ce8bb10ad2 0x1744162895d036e) (w 0x27c49582e105ce 0x8c44fd8623013a 0xf8e653846b153a 0x1744170848515a1)) (q (w 0xf8c311809d013e 0x2a741188ca708d6 0xf8e56f88068463 0x1d7a235c73b0a0d) (w 0x58631b879f02c2 0x50c07c813f00ca 0x34c0348092890b 0x125c568852112ca))) (q (q (w 0x15a613c82e10936 0xb9c299854117f5 0x9e424d8ad10ad2 0x59c4a6809d013e) (w 0x14440168807090a 0x2a741f182310286 0x1f2c0ab88468463 0x121631188c887c7)) (q (w 0x14464d1833d05a9 0x1ab41ba87a70639 0xa3436d45338d7a 0xf8450d8a048ad3) (w 0x18de29284228b07 0x10ec35f845f13a5 0x1e9e254895c8db7 0x274a403c2a316ad)))) (q (q (q (w 0xfd24b2c8d9165a 0x2ae21fac93704b2 0x23e4296438f871e 0x23f623388fc93a7) (w 0x2bbc0a08b1b05cd 0x117c53f49fb813e 0x29fe1ee89ec9437 0x2ae625688a90741)) (q (w 0x3f409883e10a59 0x4c41fe89e69637 0x29644f987589643 0x57c3a947598e76) (w 0xe742318a0a93e7 0x56c0b2875488c7 0x27ce4f987709647 0x2cae3b481650f1d))) (q (q (w 0x132596c4671431 0xd1c4e74b318452 0x2b9657288ca9677 0x203c3ad85a91039) (w 0xf9e1f38424969f 0x27ca323c64706e5 0xbc440549f39646 0x214c2c48b869647)) (q (w 0x1e7c420884b107e 0x5243aa4b57909a 0x3bc25e4b6782a6 0x206c2f888ba96df) (w 0x206c2fb88ac96fb 0x22c645888629707 0x2e1644681571095 0x14ca5c3c1571081))))) (q (q (q (q (w 0x2e1c3e24b8b8de2 0x2e165c287ce970f 0x31e2375c6eb168d 0x2e7e4cd8745139e) (w 0x2eae3e281490f45 0x1e7c3be81450f7d 0x2f060a78770828b 0xf4c07483411579)) (q (w 0x2b7656e88409787 0x2d1a5e5c05901e9 0x196c4cd83d30e42 0x2f560a189768e43) (w 0x30825ebc1ef1785 0x2e325f1c1ef067a 0xe6c2834b8d8a7a 0x153c28e4be78732))) (q (q (w 0x2fb621880590a9f 0x22ec4dd83d31579 0x2ff62fb88b497f7 0x300e431836510e1) (w 0x2554605c6ed168d 0x30fe5c388749823 0x1acc297840908d5 0x10c44ba895488d7)) (q (w 0x2e2e5c58b4692eb 0x310e077888d135a 0x2142623c063021d 0x14ac4e84945928a) (w 0x312e2fb881093a3 0x116228ac37b0a29 0x11a452c4c55925e 0x2e7c361473b8e76)))) (q (q (q (w 0x19d2361c6dd16fa 0x14f45ae4b9f805a 0xb446d41af835e 0x1b8262ec46b18af) (w 0x11be23784290856 0x1b8643485f7101d 0x21a64e78971168d 0x173a16ac9a305a9)) (q (w 0x1bcc295864b0556 0x3bc1e98b470e32 0x54405e89028557 0x240e59c87d08e33) (w 0x29ba487c90f115d 0x2f024b8c15714be 0x148c5604a5f8292 0x10d445883649673))) (q (q (w 0x21c441f833d10c6 0xd9462187c69783 0xac44d64c43867a 0x6f413c8be098d7) (w 0xaac1e9810f157a 0x2f863e3888d01de 0xa340d98aeb021d 0x34c17082e515b6)) (q (w 0x2d0c0488095009e 0x17ac5f081570f9e 0x50c4a68c6b1892 0x17c4317833d1886) (w 0x9e40698af295d7 0x1be4087851b15b6 0x17ac4cd875f0556 0x3bc6248a6f0c3e)))))) (q (q (q (q (q (w 0x212c3df880b07a6 0x12742f88aeb1086 0x55c52042ab8c5e 0x214444987d50a22) (w 0x127421a82ab0a23 0x100c28584cf1782 0x12dc23585070816 0x2b0459c8be7090e)) (q (w 0x10d45c383648557 0x220c4208875067a 0x142c26784b70556 0x2ce4560848717ce) (w 0x121c21a84b68557 0x24544df88488817 0x1274267840b0a22 0x2b045f3850b02e2))) (q (q (w 0x2fba155c2ab1672 0xb44d6440b8286 0x187e0c189768a23 0xaaa424cb9f0555) (w 0x1c8453449bf8c56 0x2df43618589085e 0xb442489bf18f2 0x2f9c24384b70c3e)) (q (w 0x2ce428582ab0a22 0x318c2678ac1093a 0x272230fc2ab005a 0x317430f46c38b12) (w 0x284a155cb390556 0x312c43d461f87a6 0x55c5148a6e8e43 0x212421a87d69093)))) (q (q (q (w 0x214c43988bd07a6 0x194a424c885112a 0x12dc464884908d6 0x2f9c285849d099e) (w 0x2ce41558ac1090e 0x26fe0168c689093 0x22b2155c8490556 0x298c5be42098412)) (q (w 0x21264cd8c631862 0x26b44d581631861 0x6ac29f87ec915b 0x188c15541ab8a7a) (w 0x3a419d8abc8a7f 0x1e945ef81ef0fdb 0x1a5c31c49c9911a 0xf4c4b98b3e9453))) (q (q (w 0x25ce63c8b7d135a 0x210c3d281490f8d 0x55c4d547018e02 0x55c4764a418dba) (w 0x2e2a531c905128a 0x1efc3e786dd0676 0x922534cbe90f2e 0x2b406b4a6f84f2)) (q (w 0x187630e86b295d7 0x14bc20485e50a11 0xe645424af38d66 0x20fc2178b10950b) (w 0x1f0c21787d09623 0x226644c88a89687 0x210a5c3c5f71025 0x314441f49c99392))))) (q (q (q (q (w 0x146c42486f89717 0xdca424c8ad0cea 0xba412288ef049a 0x2b6c0de86f303ce) (w 0x43c4458b47157a 0x17bc5ef80e90676 0x210c3d289c9135a 0x133c449888d10c6)) (q (w 0x14ca4e4cac10a46 0xcec5cfc51b1322 0x20fc61687a11716 0x8245508ad09717) (w 0x6f40688b089543 0x1be44cd8aa115b6 0x12741be86830a2e 0x1743f1846c9543))) (q (q (w 0x19fc4cd8bdd168e 0x29a438286f90716 0x1c045f4851b1456 0x2e2c16685b91542) (w 0x201a1c5c49d1092 0xf4c0f785770a56 0x22dc12c847888db 0x11b223cc84b0f5a)) (q (w 0x11b628d86f90cb6 0x2af43f1c93d1099 0x4ec02780e11422 0xf4c2368143027e) (w 0x267428d446d83de 0x11e4236870117d2 0x21245c5838b021e 0x14fc24e84cf1392)))) (q (q (q (w 0x148c2438a85096e 0x2a7446d438b9582 0xe2c57988ed08db 0x2b0415585230a7e) (w 0x204456d85668717 0x23bc1ba82e905de 0x146c12c8705021e 0x21fc0b1833b09d2)) (q (w 0x220c42088750f46 0x127426785230716 0x26b21c5c53f1582 0x2b044448473040e) (w 0xaac1c585050a02 0xe340cb857688f3 0x1b3c07886c90c6a 0x2a8c5a38387002a))) (q (q (w 0x3c4cd865b11a6 0x10bc50885170df2 0x19d463c854507a6 0xec410388db16fa) (w 0x12742dc84cf096e 0x124c1c74015890e 0x11cc29e837b1132 0x140429f8ac1002a)) (q (w 0x11e4155838b0a0a 0x23dc10388da802b 0x2262078c487096e 0x3c423985410d66) (w 0x14142808ac1002a 0x318a00ac2ab0716 0x309c43d810f00f6 0x2b743c182fb0bde)))))))) (q (q (q (q (q (q (q (w 0x140c23983cd0786 0x220c420887510fe 0x141400a887910c2 0x133c29f838b0a02) (w 0x43a00acac10556 0xefc1bc40f180f6 0xaac3138014840f 0x2964295861e802b)) (q (w 0x56c3cb42ab8cb6 0x5160a28a5f0ee6 0x278a1bdcb390a15 0xe1e1cf839d0906) (w 0x208a018c1e70061 0xf4c5f6438b97fa 0x43c3ae882d073f 0x12da1d8c829106a))) (q (q (w 0x2b0423ccbe7090e 0x5b61bd862902da 0x121e14d81f90361 0x31ba274c43114e9) (w 0x47c00a8abb0586 0xd22161c37b022e 0x15f409a855d0176 0x1c14477867f06f2)) (q (w 0x320c17d83430a36 0x20b43bd883b06ca 0x209c41287bd18ca 0xec21a4c7dd105e) (w 0x50c00a84cf1576 0xdec3148117023e 0x145e15682b28a17 0x1b04477874506f2)))) (q (q (q (w 0x14d41c686f31336 0xf4c39484bb0336 0x19d422b83bf16fa 0x79c15084971356) (w 0x6041a48331065e 0x542dc84cf0a16 0x45c08f81430a8a 0x5b4087837b0c52)) (q (w 0x28b4631419b8586 0x540cd82c39056 0x66e1bd8117023e 0x47c00a8abb18dd) (w 0x11e40688adb022e 0x142e0cd837b0c52 0x264429ac51b1359 0x95c636453f8d3a))) (q (q (w 0x14fc19881e70472 0x133c1d88a2d1356 0x1614161810f093a 0x11e40c0850b021e) (w 0x47c0a180150336 0x5b41bd8629022e 0x20f45168c6882db 0x5408f811702da)) (q (w 0x14c079411786f6 0x266c20a8b470066 0x10c428e86f9001e 0x6f45c9403387a6) (w 0x3ce00a8c6f00a7 0x1f043db80330ead 0xf4c5be40338f9e 0x19d40198c6d09d2))))) (q (q (q (q (w 0x121c197411f935a 0x133c08f416d8662 0x45c0798af50216 0x66e00a837b0c52) (w 0x66c161c2a10d35 0xc9459b419b81e6 0xd945f84479950e 0x11e401e8ba1160a)) (q (w 0xd4c19a84cf0a86 0x9e407f8abb06ae 0xdec07986290336 0x6c41f18bf08337) (w 0xd4c1ab854308f2 0x253413c80ff1576 0x45c0798af50336 0x318a079c37b0c52))) (q (q (w 0x3cc00a882b0586 0x133c31483b081e7 0x16740708c108337 0x1f1c08f82570542) (w 0x218c44688430eca 0x38401843b18b0a 0x95c19a859d126a 0x16143e187611806)) (q (w 0x302c3b340318542 0x1db21f1c975026a 0x167419a825706ca 0xcc1f180e1145a) (w 0xc615085850062 0x20fc425839f0ebd 0x22f41cf876e8067 0x47c019803110e6)))) (q (q (q (w 0x42c57a810f0762 0x54267819b0c52 0xc6079811706f6 0x2852019cc0b0269) (w 0x31244188b79060e 0x66e0568120823f 0xcc070811f008a 0xd942f883351012)) (q (w 0x25dc3de8c650692 0xc408b84cf1076 0x20a441a80f3021e 0x18a44168825107a) (w 0x1c1a018c01506f6 0x114101411f854a 0xd9419a8aba8693 0x18c5be803301c2))) (q (q (w 0x146a1cfc4cf021e 0x1be425d841508de 0x19ec46e80210d26 0x115c54143b18cee) (w 0x145a1f1c4970932 0x1bec11d88ef12f2 0x127428d853f0e0a 0x305c16c873507c6)) (q (w 0x217c45388210762 0xcc076839f0fd2 0x1b740318b7d07a6 0x43c4d685b90cea) (w 0xc4314811715ea 0x26ac267837b01e6 0x80c199439f98d2 0xa84355811b06ae)))))) (q (q (q (q (q (w 0x3cc1bd839f0407 0xcd41b240318062 0x20ac4418c630d56 0x2214420862910ea) (w 0xdec00a84cf0062 0x55c5ea87bc8063 0x26b21cfc825105a 0x45c57a43b18c52)) (q (w 0xe7c1d88a4106f6 0xdec01880150c52 0x18a4018839f0406 0xc600a837b01e6) (w 0x5464c873311b6 0x222a018c0310a62 0x3ec33340f3970e 0xc63158030822f))) (q (q (w 0x187c30789fd0bb1 0x266c32289c10e8a 0x283c25d83450dde 0x1452101c58907a6) (w 0x11be27e84ff175e 0x1c8c3a28607145d 0x162438d865b1322 0x274430f4479885e)) (q (w 0x115c237882d08f2 0x209441b883b0406 0x20c44148835107a 0x187a237c545099e) (w 0x3152243c6ef1382 0x80c454450b8a46 0x142c44e88471142 0x274a101c67518d2)))) (q (q (q (w 0x145629e84590756 0x115c2a284cf0405 0x80e27e851514b2 0x80c51985430d55) (w 0xf4c4c542038a2a 0x11bc101862e89fb 0x80e00a837b0062 0x47a237c0ff1575)) (q (w 0x20ac63182c3072a 0x80e1bd80150406 0x11e4509852b0e75 0x20dc41d882d07a6) (w 0x133c4148835107a 0xe561a8846e8587 0x54018862d0586 0x20aa018c37b0406))) (q (q (w 0xdec00a8031072a 0x55427440318406 0x326439988da8407 0xc600a80310a62) (w 0x3262161c46b1931 0xdec5d78459125e 0xc416180151062 0x172c4c442c3802a)) (q (w 0xe560ff832d092e 0x2ba419985cb092d 0x2e344f683950236 0x7fc1bd84ff0c52) (w 0xff44d0411b8062 0xe1c28343958812 0xc408d8395070f 0x2ebc497411b8586))))) (q (q (q (q (w 0x236c29781ab0eb2 0xdec018811b0c52 0x6bc5d78ac08357 0xb0c1bd81ab0542) (w 0x6ac23588da8357 0x11ac182437b8062 0x12345ff40318062 0xc41bd43058906)) (q (w 0xc6161811b0356 0xc208dc15312a9 0x5463741ab8c4a 0xdee30e80308587) (w 0x10263cf83f11095 0x1bf2235c6230061 0x10bc24e8a35119e 0x31e4456897307a6))) (q (q (w 0x19d463189ad16fa 0x11ae23581ab099e 0x3c4cd88d70825 0xf4c2178b3f0df2) (w 0xc43128af288f3 0x1e5c0af87568907 0x1ebc0b1888e891b 0x11ac24188da89d3)) (q (w 0x224c0ab87d488d7 0x204c0ab87ba8907 0xb0c1ad846e8a0f 0xf8a161c03108d6) (w 0x189c161446b87a6 0x11e441b42c38062 0x189441681630c46 0x209401884cf0f3a)))) (q (q (q (w 0x5441a882b1052 0x20ec497823088f3 0x309c07888328a2b 0xf0c3bd82fb0bde) (w 0x20dc28a84b1079a 0x140c4168623073e 0x20ec41284790a02 0x5426788311052)) (q (w 0x2ffa078c2c30062 0xc4078861908d2 0xdec64c40f18586 0x1cc200ac01501e2) (w 0x6ac5798509072a 0x540788031060a 0xd6c35540f18586 0xc4161801501e2))) (q (q (w 0x543138030802b 0xc65b3848c802b 0x3c62f885f51189 0x24843ea41ab87ae) (w 0xba4146899e8587 0xc160de8adb05ce 0x43a1bdc1d9183d 0xfc43ce4395848e)) (q (w 0xe7e4158829106a 0x4421e6c3db0261 0x310412c89370432 0x267a10cc06304b2) (w 0x321ebc2d705a6 0xdf4087400d80ae 0xfc604f813a86fb 0x1b3223cc8a50a15))))))) (q (q (q (q (q (q (w 0x3d2246c4a1094a 0x147a07ac3d303de 0x237c3fb44a19326 0x2b6c08744a5928e) (w 0xdd4284c2e90a03 0x2bbc173451597f2 0x14fe078881f0a2f 0x6f440181c10475)) (q (w 0x1506078881f0366 0x21bc0e0821d082d 0x19142d485570a82 0x1ad435d88ff001e) (w 0x1dac1348bb510de 0x126429383f08383 0x159e65383ad124a 0x2c4a2bbc17d1611))) (q (q (w 0x13c40181b305d2 0x25445ce8577172e 0x207c016884f02fa 0x1504584457781e2) (w 0xba41b986b511fe 0xb44278ca7172e 0x15dc2b380f1103e 0x149c4fd84968a83)) (q (w 0x207c65385770a82 0x22fa2a0c56701e2 0x213c13485678c52 0x15de078881f005a) (w 0x200c2ecc2590acd 0x213c2bb876b173a 0x15de078881f005a 0x5f44bb868901b5)))) (q (q (q (w 0x2c240de833e8c0f 0x15dc2a08607194e 0x3c440f802d109e 0x181e31288c6867f) (w 0x5cc30cc7b1068e 0x213c2bb8541067e 0xcfe078881f005a 0x207c0168619109d)) (q (w 0x7140da454181e2 0xb9c34789f11766 0xd40d9863f05ca 0x23fc09a823b0472) (w 0x1bfc35a80bb11ba 0x54c02a825706f2 0x299442d852c838b 0xb9c4f88bb303b2))) (q (q (w 0x4422bbc1bd15b6 0x15dc0874619809e 0x22943c882fb038a 0x151446287e710ba) (w 0x207c016884f194e 0x71619f87d301e2 0x207c30ec1bd0ffd 0x159a347cca701e2)) (q (w 0x200c12b83770382 0xdc42a083ad0d1e 0x54c65381c5030a 0x207c016884f186a) (w 0x70619f87d301e2 0x21bc4aa867d0a65 0x1ec406d83ad01ca 0x54c653818506e2))))) (q (q (q (q (w 0x3c440f802d109e 0x150641c833f0fa6 0x237435a87f70c0d 0x20e419f87d302a6) (w 0xb4427879105f6 0x159e46280f1103e 0x249418a806f1445 0x2b6c17384050576)) (q (w 0x1014357468f837a 0x38447f823b0366 0xc4c09a88810d6a 0x200c02a82571802) (w 0x54c65388a50d1e 0xbec41c833f0fa6 0x207c016884f0f22 0x30d42b388c501e2))) (q (q (w 0x30d40e085410627 0x30d40e283128383 0x2ed44c68378838b 0x22fc174805704d2) (w 0xeb431480dd10de 0x12bc1b883a30756 0x30d40a981c1038a 0x207c016884f194e)) (q (w 0x37619f87d301e2 0x27743d88aad1101 0x105c213852908f2 0x1f4c45288dd001e) (w 0x12bc06e818f067e 0xeb443783ab0746 0x14fa0e0cca706e2 0x213c12c810f037a)))) (q (q (q (w 0x18a445f84af005a 0x716078881f194e 0x213c1bc82e916c9 0x207c2578497005a) (w 0x1012189c1c501e2 0x12bc24b8ca7037a 0x1ad22a0c0f1103e 0x200c03183130382)) (q (w 0xdc41d6886f0a82 0x70619f87d3194e 0x14a40d984270725 0x5243d88479080a) (w 0x150440180630382 0xe8c1d6886f038a 0x63c2578371092e 0x207c016884f194e))) (q (q (w 0x37419f87d301e2 0x7162ec87468383 0x53c1d6886f00c6 0x213c17d833f0fa6) (w 0x200c0d988c5005a 0x3c440f8ca7037a 0x18c4a7886e8627 0xc4c0e28393809e)) (q (w 0x329c0d981bd1006 0xcfc3e9814f01ba 0x213c0e0879105f6 0x2314078881f005a) (w 0x48c04c82e6838b 0x49a189c13501c2 0x1fdc19a883901fe 0xc4c46e86b506ea)))))) (q (q (q (q (q (w 0x27b43128047118e 0x22940c484790a52 0x1f4c0a780dd194e 0x7043c882fb067e) (w 0x3c440f802d109e 0x24ba189c1c5118a 0x2ab444089dd095a 0xcfc3e98ca7114a)) (q (w 0x53c506860688f3 0x213c17d833f0fa6 0x2314078881f005a 0x106421683a48a83) (w 0x1b4443783d1082a 0x22043208b1b0996 0x11e407080e30176 0x3c09a8137155a))) (q (q (w 0x1ec42a086b511ba 0x15143f3885d0626 0x7043c8814f194e 0xb4427833f0fa6) (w 0x18a445f80f1103e 0x2cf4254853e8627 0x374452804f0626 0x9342af43a5838a)) (q (w 0xe2435a8379126e 0x2cf422384a910de 0x18a418988bf084e 0x1f4c0a780dd114a) (w 0x7043c882fb067e 0x3c440f802d109e 0x7061d281c5118a 0x18c1c983ad10dd)))) (q (q (q (w 0x307c14a82e68627 0x43c60c824904d6 0x7141d281c10626 0x1f4c65380f1103e) (w 0x213a06ec0dd067e 0x3c440f801d04b2 0x3020e0c0dd1122 0x71609b823b002e)) (q (w 0x1a5c2178a6710dd 0xe241f5865c852b 0x21bc0318419038a 0x23fc00783a3075a) (w 0xde435a849911ba 0x329c46284a70c0a 0x55c24e885d1146 0x3c440f801d109e))) (q (q (w 0x7606e88910fa6 0x213a0e2c063082d 0xc4e078881f005a 0x3c440f8adb194d) (w 0x18044c8851e867f 0x10e41bc8a910d7a 0x9ac45f876b02d6 0x76415d8c1f04da)) (q (w 0x93419f82e905ce 0xc4c06e8891048a 0x207c65381bd118a 0x87c1bd433f81e2) (w 0x4a428188c6843f 0x124406d833d06f7 0x14b418d8099013a 0x7ec11182211072))))) (q (q (q (q (w 0x79c18988a503f2 0x6f4173828d067e 0xc6e078881f194e 0x109c21785b7117d) (w 0x15e41d6851f10de 0x1e44296807b094e 0x307c1838a6503c2 0x1af448389910636)) (q (w 0x231406e88910d6a 0xb9417382bb043e 0x3c440f8ca7037a 0x10bc03e431b867e) (w 0x21bc4638623117e 0x20e420283ad0fee 0xc1c0f0857700f6 0xdac06e8891114a))) (q (q (w 0xaec10f8249009e 0xba418d833f05ce 0x207c65381bd05ca 0xdea03dc31301e2) (w 0x1fdc04c809d0922 0x88c41c80db0a5a 0x1ec60f81f903f6 0x229418d8375066a)) (q (w 0xaec174833f0626 0x329c0de82e505ce 0x1daa03dc0f1103e 0x55c0b587d300ca) (w 0xaec10f824900f6 0x37444882e505ce 0x207c65381bd0626 0x240203dc33f01e2)))) (q (q (q (w 0x8da06dcc17085e 0xcc441c416b8392 0x5c0e48ad6843f 0x4d411d8239006a) (w 0xabc33f869f026e 0x83439c82368637 0x1ec40180f1103e 0xcfe17c88c4841b)) (q (w 0x26c418988ef06f2 0xc6c02f805b041a 0xde41bb82e9055e 0xc4c3f3885d1146) (w 0x1a7c477807b1006 0x374448851f0e0a 0xdd40f3832a80b7 0xb840d982e9047a))) (q (q (w 0x4d4070829f0ffe 0x1ec4018313009e 0x329c3f880f1103e 0x1fc4653405f914a) (w 0x119c492420d914a 0x25244408ca70657 0x17c41c820d009e 0x17e18980dd1122)) (q (w 0xad406383b70049 0x198406082f306ea 0x18c4003864f0566 0x105409a8019006e) (w 0x21bc0318c17038a 0x16c12b825300be 0x1a7c33f8665001e 0x147c38286f911de))))))))) (q (q (q (q (q (q (q (q (w 0x3c43f3885d1146 0x200c18980dd1122 0xd0c563402580f6 0x7c20c405b8626) (w 0x6d42c585470a36 0x38c01b823d0696 0x18c2d3863f006a 0x31e345820f0d3e)) (q (w 0x8f40f38319043d 0x157415980c7002e 0x228c1ba833500b6 0x18c07887e710ba) (w 0x37444880250856 0x384189824f04a6 0x200c33f8c170d3e 0xd9202dc86f00f6))) (q (q (w 0x228c56380c78b16 0xc4c06e889110ba 0xd439c823c81c7 0x38c17e80bb0c7e) (w 0x157410786810d4a 0x207c3f3885d1146 0x200c127825301e2 0xc4c1b682e900f6)) (q (w 0x38c17a88c481c7 0x1a7c33f8c1700b6 0x1ec40180630626 0x2244012886f0856) (w 0x1a64563405b81ba 0x16c382851b118a 0xc4c3f3885d1146 0x21bc215807b1006)))) (q (q (q (w 0x16e06e8891004a 0x1c4417a85e10035 0x231c2c58c05041e 0x329c46285450c46) (w 0x22443f3885d1146 0x93c12985a501ba 0x146c189807b1006 0x1af439e89910037)) (q (w 0x21bc215805b0d72 0x16e06e8891004a 0x237439e86f90035 0x18c02d81350cf2) (w 0x21bc215807b1006 0x6e06e8891004a 0x8e400b80350c81 0x23fc60b81350476))) (q (q (w 0x254a01ac06311ba 0xddc3f388a3067e 0x231c2c5831306f2 0x224442e88a30c46) (w 0x162c563405b81ba 0x228c02d86b5006a 0x1ec40187e710ba 0x2244012886f0856)) (q (w 0xde2012c01b01ba 0x263c38288ef0636 0x18c00d80250a36 0x1f9c42e88a310de) (w 0x200c18980dd1122 0x19fc02f401b80f6 0x146c38288ef0d3e 0x9600d80dd1122))))) (q (q (q (q (w 0xcac44084d5158d 0x9465380dd1122 0x329a00dc7d30036 0x6c24e8499075a) (w 0x128c24f801c804b 0x200c06e8891118a 0x1354235401d80f6 0xe8445c845d1102)) (q (w 0x2244452859b0b2a 0x31a01ac49701ba 0xc041078bc70706 0x228c4528c1f054e) (w 0x3c440f87e710ba 0x16e18980dd1122 0xd42db854b0a2d 0x21bc03180f1103e))) (q (q (w 0xeac40187d3004a 0x1ec00e824d0932 0xd600d8ca7093a 0x6ec2b28307042d) (w 0x94c02d8ac680bf 0x1e4402f84a3049e 0x37444888c5094e 0x1ec40182570ed6)) (q (w 0x6c00e824d0626 0x76078881f194e 0x7600e8035158d 0xde41bb831b0dbd) (w 0xe241d186b5038a 0x1f9c42e88a30932 0x200c031849d0626 0x220201ac7d300f6)))) (q (q (q (w 0xe2422e86f9181e 0x18c06e8891092e 0x12743e9807b1006 0xd412b876b08a2) (w 0x6c012886f084e 0x74189807b1006 0x2b4200dcac7114a 0xba4336401d952a)) (q (w 0x6cc20284c8804b 0x1dac17d82571626 0x199c027816f0f22 0x41c3d881410276) (w 0xd9444084cf09ca 0x374448833d163e 0x207c03d88030626 0x20e4462801b01e2))) (q (q (w 0x3ec3dc4035958e 0x13941b288c480b7 0xc4c06e8891068e 0x1d1c0d987fe818f) (w 0x45c3c888c505f6 0x95c07d8141009e 0x31c3d8805b0ed6 0x207c01a8623118e)) (q (w 0x1ec401801b01e2 0x73c289401b8626 0x16e0d98746806b 0xe843c8857f05f6) (w 0x13c40284730902 0x24941d68a670a5a 0x10bc43780fd0fe2 0x22944628639084e)))))) (q (q (q (q (q (w 0x70418980dd1122 0x1ec401801b117e 0x37414a8890818f 0x22fc03d88030626) (w 0x2314063849d0036 0xde418d83768037 0x1a7c617407b91de 0x6c65340c791de)) (q (w 0x1e4421a87b08037 0x55c0b481630fa6 0x37444883130036 0x3763fa80de8037) (w 0x38e06b87f50129 0x35a069c0d3092d 0x12bc29440f18796 0x48c06680948383))) (q (q (w 0x1282106c047039f 0x10bc53b4217885e 0x5de0bb813a843f 0xa561e483c31409) (w 0x288215ac6550849 0x8c44284313890e 0xcfe218854e8637 0x13021a5c1bd0aa9)) (q (w 0x16340d8436b8dda 0xe0e04d849686f7 0x86e10d8211063d 0x251a1c9c3bf1645) (w 0xc7a1b5c0ef06d6 0x133c28e43a5934a 0xefe12c8a90876f 0x17f21e4c2690b59)))) (q (q (q (w 0x7ec58a43cb89b6 0x10b61f084cc87d7 0x146a21ac4ff1875 0xf4c101445d89aa) (w 0x11ae47881348407 0x1136023844d0129 0xe7a23cc0ad0245 0xb643a3439f90aa)) (q (w 0x442243c2d305b3 0xb660318c4105b2 0x12460fc834f0c85 0x96449b80630189) (w 0x128646e8134818b 0x147a251c4d5167d 0x135c25f4503885e 0x7460e884228a27))) (q (q (w 0x4d228bcb4f1015 0x24fc420453f809e 0x144e07485128a83 0x108421183c31535) (w 0x152e0a487028a8f 0x18942a7ca9d111d 0xb041704555837a 0x6dc4508bb318fa)) (q (w 0x4d402789c48acf 0xba450686b511ba 0x4143e8814905c2 0x155446180e1064e) (w 0xd5c3d7834f109a 0x27e420643278ace 0x6f42b38221064e 0x1032086c10d064f))))) (q (q (q (q (w 0x7e41938935037a 0x23045db8acc881b 0xb143c3884d161e 0x230c174830105fe) (w 0x21fc26d82e10f5e 0x10345d98c7d0212 0x155446181b71142 0x3fc3d78105064e)) (q (w 0x26bc1e7410d821a 0xc1c63e410d821a 0xe9c22c42ff8602 0xa4026808e864f) (w 0x2eac42043a787fa 0xff4290850e879f 0x18942578529064e 0x111c034842316be))) (q (q (w 0x13c41d389dc864f 0x111c1ed84b50a52 0x2d7c034826b064e 0x20ac1e78540864f) (w 0xff429083a0874f 0x8a44e643cf8a52 0xa4056808f01be 0xc9c20e83cf1666)) (q (w 0x12bc29486290c5a 0x143a06fc625088e 0x20c06b848f015a 0x14a41fe80df0846) (w 0x37e3128447095e 0xa4047841d0929 0x13c426189dd1662 0x37c1ed84b50a52)))) (q (q (q (w 0xe0c06b408f888e 0x108404181c10a46 0x1eca047c08f088e 0x20da06fc8510292) (w 0x210a114c87f01de 0x96411b432798e6 0xe0e1398a86846f 0xf3e08487091431)) (q (w 0xcc2206c1811689 0x48207dc35b01f6 0x18c20c435b81fe 0x125618088e2891f) (w 0x130e12682590abd 0x143e13488e512a9 0x9142a0c26d0361 0xc9a2aac29315ce))) (q (q (w 0x59c3c287c7029e 0x136200804c864f 0x159e461825910a5 0x123a2bbcb510f8d) (w 0x223a021cc170086 0x80a2bfc6831736 0x2f5c3d2420389aa 0x21d4446889510c6)) (q (w 0x10222c6c649105a 0x166e41f87bf15fa 0x84e07782130269 0xd22ecc433082d) (w 0x25f40d843bb8776 0xfec21145e183a6 0x16fc33943fb884a 0x844bc831d16de))))))) (q (q (q (q (q (q (w 0x251c07786771346 0xd5c355442389aa 0xc1c3368bb10f42 0x1096016883f05d2) (w 0x135443084651691 0x1aac19a80a9099e 0x129c17d866d0f42 0x2bb2054c02d107e)) (q (w 0x2d7417384250a9a 0x2a43c08c4905c2 0x218c43988710462 0x2a631186290542) (w 0x27dc29881ff0b25 0x2b04624847316ba 0x6bc55282310f26 0x16da212c6230542))) (q (q (w 0x9b42ca86590836 0xf145f88651138a 0x2d7418389f70a62 0x188c1508c4905c2) (w 0x2b321e2c4250f0a 0x175c3d287010c92 0x1bdc07f8b190212 0xb8429782e90e0e)) (q (w 0x22541e2869b16b2 0x188c18b84251086 0x2a9448a43c58542 0x1784173441b9126) (w 0x27e411082a1124e 0x30344414425945a 0xcd42eb85430702 0x2ffc04f84248703)))) (q (q (q (w 0x1ecc01282e0884b 0x2b0c15083810d56 0x232415081af084a 0x2a9418d823102d2) (w 0x2a431183c50836 0x1c22012c02d0c52 0x1a6c5198bff0a5e 0x24a424d40a98542)) (q (w 0xa8434d870902d3 0x248c11780a4835f 0xb140d881af03fa 0x219c0e98c8d0152) (w 0x2a64d782a105c2 0x8842f08bb11089 0xb040e982a113f2 0x173c30d8ba8835f))) (q (q (w 0x15341f343818542 0x171c4e287310046 0x4240e982c51762 0x25741ce82e7035e) (w 0xb8429e84250c36 0x111c3a443c58542 0x1b634d802300da 0x1f143cb83cb0fad)) (q (w 0x1ad435b88dd026a 0x4d41e5867687cf 0x1efc3cf884110a6 0x14a21e5c3e706ea) (w 0x13c1e5814301e2 0x18bc4ae8489078a 0x3840848105012e 0x6bc30d854306ae))))) (q (q (q (q (w 0x2ec418a82e9066a 0x74c29e8425058a 0x3c615082e705c2 0x18bc4ae839d00d9) (w 0x1f441fa87be80db 0x1b43128701026a 0x13c11e869d0cfa 0x1cc42a682b505d2)) (q (w 0x38408481e7021e 0x1aac32889411246 0x2ec40788a2d126a 0x14f421282c50b8e) (w 0xb9c17081d30366 0x24ac516406d8542 0xa84170806d0702 0x96012802d0152))) (q (q (w 0xb8417381af1459 0x111c5d6406d8542 0x325429840a9967a 0x1c02078c96f08ca) (w 0xc2c1c241af9226 0x51c3af42818502 0xc6018879f0f7e 0xa020a3c4a91571)) (q (w 0x3e43dc4281831a 0x17e142805e856b 0x2f0a142c1890869 0x63c047438189b6) (w 0xf16096857c811f 0x8321e5c15512e9 0x3bc0e3420d8302 0xf9e25789fe838f)))) (q (q (q (w 0x15412b88e50269 0x109611785a08837 0x1e9221ac10717e9 0x1ba425f453d81d2) (w 0x150e2c487d8897f 0x210c41f88f50811 0x314c09244099082 0x2214535883c8afb)) (q (w 0x164e43987d7117a 0x77630581dd150d 0x4d22d0c0ef1745 0x1752128cbdd04a2) (w 0xdaa2dfc469054a 0x221441e88bd07a6 0x22121b5c8730fae 0x120c42845c796c6))) (q (q (w 0x2dfc01f8a548907 0x178624485ea807f 0x19d45be83d30ae1 0x2afc20a45eb98c6) (w 0x306c03d45fd8ae2 0xf1403180bb026a 0xd9438283430cfe 0x1dec64184d508ba)) (q (w 0x20a43ee8827105e 0x9a43ab46019056 0x2baa303c7bf0fa2 0x59c013863188e6) (w 0x13f463141678286 0x13f64d68c7916fa 0x21b231cc4d510e5 0x26aa327c7d100c6)))))) (q (q (q (q (q (w 0x194638288ef06f2 0x14bc1ba87150bd5 0x17ae29588db1356 0x2ac3ce83471079) (w 0x18e631c88608157 0x49a2a0c2730a81 0x210a32ac181008e 0x9cc0f2431b8636)) (q (w 0x57c3b241e58372 0x57e0b087a51086 0x586426842f107d 0x146c28f842b0b15) (w 0x13242678a428b17 0x85232cc46505ba 0x9c458042158772 0x189419343b984d6))) (q (q (w 0x271a332c6270cbb 0x1c043e580ad132a 0x50c3328625004e 0x2f2414046658c4e) (w 0x18bc22681668503 0x1f1c01386650f96 0x50c1dc82810e02 0x74c06e812482cf)) (q (w 0x1f2c12480ff015a 0x2341dc80270126 0x2361dc8027034e 0x2b414284b515d5) (w 0x69c3e5836901fe 0x1b72049c281004e 0x23432182430ffe 0x19940a181670126)))) (q (q (q (w 0x1f54237889e811b 0x37631681450127 0x24c63d4167811a 0x24e04681670f8e) (w 0x1f1c193835118f5 0x6dc0dc8bd082cf 0xb9c36e4369989a 0xda41228325089b)) (q (w 0x18b40a283530772 0x6a4049416782ce 0xe141f683108127 0x50c06e8327005a) (w 0x316a049c1670126 0xee406ec2930536 0x8fc22642938126 0x59c0498293065a))) (q (q (w 0x59e06e832c8127 0x24c0a28c7b1729 0xe141848afe8127 0xd341a78b008527) (w 0xa0613a82810526 0xb6c0de8b0307ed 0x26a436e42939212 0x305412280690526)) (q (w 0xa04580835903f2 0x1f4a149c1430126 0x283c2f684570ba2 0x17b4358429b89b6) (w 0xa6c3e281091432 0x1f443eb83350f9e 0xb6e31487c30faa 0x1fc04f85d1113d))))) (q (q (q (q (w 0x24216dc7d505b6 0x2d7c0348311809a 0xb241aa82db088e 0x1e5c14981ad057a) (w 0x50c04982810e02 0x1a460a8310835b 0xf92149c44716be 0x2c5a024c04d0092)) (q (w 0x25401483e913ba 0xf92026cbbd0f96 0xa4c024804d0896 0x27740544049977a) (w 0x13622587cb089e 0x5b430f85c10fa5 0x283c3a280e10cb6 0x2563e589cf10d2))) (q (q (w 0x136c04a86290fa1 0x2ef43e287cf068e 0x1f0c14087bf0316 0x1e5c0d68049166a) (w 0x24c14087010526 0x6a404640498286 0x136c04a408d8126 0x19145538372812b)) (q (w 0x2a63a7874b11de 0x2a430a84cf0381 0x1f5c14087bf0faa 0x240c04a87c5009a) (w 0xd1c3e187d10f9e 0x13614087bf0fae 0x8cc026894302cd 0x9e41268625062e)))) (q (q (q (w 0x1363e5808f0772 0x25611f8b4d0db9 0x1f5414d81090f89 0x25419987cf0fae) (w 0x1f2c04787c30fa2 0xd5416482bd066a 0x1f52047c2790772 0x134047809596d6)) (q (w 0xa043cb87010092 0x12604681430126 0x23462680dd0bbd 0x2346268aff0092) (w 0x2b41ad40498092 0x2a9429885d4809b 0x2412046c2a308d2 0x23436e408f96aa))) (q (q (w 0x1f2c4ee8015011e 0x11042568aaa8127 0x23e04780930732 0x13ac2568ae51209) (w 0x23c00a89dd09da 0x24e5e7808f8f96 0x20ac0738be90f39 0xcec41f40dd97b6)) (q (w 0x7bc43540e78f42 0x5b60a9850e82cf 0x6b640581530eb5 0x154a11fcc391021) (w 0xa060dd864d03c2 0xa4e3e881490f5d 0xf2214dc6470b59 0x88c49a42db8866)))))))) (q (q (q (q (q (q (w 0x85428d4223845a 0x1be41bb83750a3a 0x19dc46e866f0d6a 0x2c9c653422d8676) (w 0xc96297892a8623 0xd3e19d896b0a95 0xd6622f84ab092d 0x10bc06a81431469)) (q (w 0x2d2c31289ad0daa 0x2645d0860b03c6 0x1754100849d057e 0x11a45a984970e1a) (w 0x21c41d185bf100e 0x22a41cc83dd1236 0x29437183d10a5e 0x23dc24c40a59182))) (q (q (w 0xbc455742bf8756 0xb3a178c79310a2 0xa541d0435b83de 0x1d4418f429594ba) (w 0xdce2f6885086d3 0x1c4a1dcc34d0cd1 0x6b43dd434d869a 0x10f447b83a0835b)) (q (w 0xe261c486f88793 0x15612b805500f5 0xf963c9814f0fa9 0xde41ba824d186d) (w 0x11061808c3c887b 0x211c3e581490f51 0x2f342f680de889b 0x112c1d083590036)))) (q (q (q (w 0x5143808031089e 0x6a225c02d089a 0xb406f844d8bda 0x1c040a284af1582) (w 0x9641ca40df805a 0x6a41454395849a 0x113e2d985508517 0x143e2a881e10ad5)) (q (w 0x1eac0b4c46902d1 0x15463d985ef1862 0x3622a9c9830fed 0x27c04d83f712fa) (w 0x28c05783f68ad7 0x85c49b40af8ad6 0x1ecc2a88590842f 0x15463ef858087ef))) (q (q (w 0x1a942f680bb05f9 0x69434081990c7e 0x1fc446d41998552 0x13c02b880f034b) (w 0x20540f981991412 0x98c40687db102e 0x13c0d2425d84ba 0x19f44aa8135101e)) (q (w 0xcf412e831f0d5a 0xbdc32f41a5902e 0xc7402881990c6a 0x7b446e8907026a) (w 0xddc19086b503e6 0x1f6c40a833d034a 0x1fc40e14051901a 0x203c02781e7102e))))) (q (q (q (q (w 0x241c4aa8135063e 0x106c08786b511ba 0x1441ba4199867a 0x6aa028c33d0332) (w 0x1a8414881998b72 0x7b415482630c76 0xc7c18e87fb06ea 0x19dc46e89a30d6a)) (q (w 0x20543ed80510266 0xf5c0994051867a 0x14619e80510ce2 0x17d400d88a90869) (w 0x19c3f841a58be2 0x7b65fd883a8387 0x296c30b86230149 0x255c1d084690e1a))) (q (q (w 0x14bc2f888a9057e 0xb3446d85f50036 0x214419d82f0814b 0x10c43b6817b02ea) (w 0x266c47786f90a3a 0x50c26b85130de6 0x17c405288bb07a6 0x5ee16681a518c6)) (q (w 0xe4c5dc86eb0e05 0x5fc5468c6910a2 0x30c40bd89ad0c4a 0x50c082883b01f2) (w 0x21c40a080e1027e 0x22ec45488db0fe2 0x69463185f1014a 0x16244ac417b859a)))) (q (q (q (w 0x7ce3128c6882ff 0x3ec61881630efd 0x189c5d2885103ce 0x1b6400787170df2) (w 0x318c43883d315f6 0x17c405288bb034a 0x18944d6817b009e 0x41408f40fb859a)) (q (w 0x17d400d80fb00d6 0x1f207dc17b014a 0x3e4234813b0286 0x1b6401085130f66) (w 0x3ec41d842f15f6 0xf4c0278625135a 0x236c0bd8aa510e2 0x318c2f880a51176))) (q (q (w 0x17d400d82cd034a 0x50c31284fc81f7 0x2b04495849d0276 0x2a94438804f014a) (w 0x6942f888db02f6 0xb3407d852b0b4a 0x31e207dc5f50036 0x3ee16680fb0c46)) (q (w 0x289c28d80e11491 0x1b6400780210df2 0x127424d83a30832 0x26b402083e308d2) (w 0x21c41e9804f0c52 0x6c46d817b154a 0x17c405288bb0bea 0x3ec63481a518c6)))))) (q (q (q (q (q (w 0x16fc41d425d859a 0x1c5c50986c30a56 0x126c1d184190db2 0x13c032810f08d2) (w 0x5ec552887107a6 0x22ec2fa801b11b6 0x31a40d28c63014a 0x97446082cd01f6)) (q (w 0x3844bf42638be2 0x116c25d84c11772 0x1c3c54785610722 0x8439189ab0dca) (w 0x99c134870b0d82 0x1e641c686d9001e 0x1db421985fd164a 0x974460858904c6))) (q (q (w 0x21c41e980fb18d2 0x22ec0bd804f154a 0x236c0d28c63014a 0xb342fb85f10faa) (w 0x14d2052c5f50036 0x27ac26489ed099e 0x384077899118c6 0xb343fd80510d7a)) (q (w 0x54c24e85f11152 0x5ee3118c6881f7 0x9dc3b6885101f6 0x17c43ea82cd04f2) (w 0x26aa07dc24d04ba 0x31a40d2c35b0c56 0x22ec12682cd0c46 0x17d400d852f021e)))) (q (q (q (w 0x1440bd42638be2 0x11940a98c6301de 0x9dc07d876d10a2 0x1f54166826304f2) (w 0x6c29788bb04ba 0x1c7a07dc5f10bea 0x232c4f584c90756 0x3bc3d98c6308ca)) (q (w 0x54c02880e101ca 0x9e413b876d10a2 0x22ec454825d0faa 0x17c42fa801b0a5e) (w 0xb343118c6901f6 0x1440d2810e80a3 0x14bc45d862318d2 0x17c42fa801b059a))) (q (q (w 0x5541d84051849a 0x16c44dd40fb859a 0x2b54631417b83ce 0x1db45d080fb17e6) (w 0x26ac143828304fa 0x188c634817b059e 0xc5c2fa801b059a 0x93412e85f10faa)) (q (w 0x74207dc10f00a2 0xeb45288ae30b6a 0x19c419e8c6882f7 0x5ec43889550c46) (w 0x2b540a98c6301de 0x9dc3b68ba110a2 0x3ec13c827304da 0x17d400d82cd00a2))))) (q (q (w 0x14612e85f10faa 0x154a07dc33d0ce1 0x3ec47482d705a6 0x3bc3158851067a) (w 0x9742f887d518c6 0x120a0bdc2cd18d2 0x17c40d2c6290c56 0x744311817a83a3)) (w 0x24ac26441d184ba 0x17d400d81d108ca 0x3a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12215115830),(2,19647258394225192422604814),(3,1805979736741068806),(4,10200997912),(5,14698152095),(6,12323397862743259471889),(7,3383631),(9,747804643539490373091471999016),(10,133605495619790),(13,1982578),(14,126457663119534),(15,2892111),(16,3416411),(17,1094503917571162290),(18,133603213631566),(22,1581239),(23,1950091627960090650),(24,864778000343892001),(25,264946977058585738679398121486),(26,297137347494716231541116469282),(28,10671472673),(29,14315123807345938333762),(30,1135006073687965820),(31,18777536180887004683810397234389057567),(32,1135026960918650973),(33,23879015370789649801011222),(36,6899870500373311791134),(38,6936818032816577257612),(40,1085494515668049975),(41,133606166421679),(42,8782530966338704681682979587874833),(45,50475051297868320851886094),(47,8892371075658583056529),(54,133603213631642),(59,24181431293125797785845777),(60,927820696128970767),(61,71946493676246668789299004826024402958),(62,7748069404107633590286),(63,1058448728716075162),(70,133606367944887),(71,1094498419341508638),(73,123709890478110),(74,15771877406),(82,450590),(83,3514703),(84,115154648939325402485588016),(85,1135009371148263485),(87,5111702068252531456627936576356505),(88,959382181297471641),(98,279798327561762288056119066655),(99,130872971774374953070362638),(105,115461137309833),(109,279803768576604364068803043350),(110,8043618172539943247899),(111,824245603696648223),(113,4624936612328584705020866029781128),(115,7600923335263932358715),(120,1094503367009779879),(121,126458871070816),(122,264946674421302480245042307086),(125,86745039536134485736423450),(126,131956899332303),(134,1080966727188471920),(135,1425454),(136,19647110820264355939139598),(137,309514329630138465305336471574),(138,6973711533059362496566),(139,102815008792729),(141,10551893430268634284049),(143,1094503364862263450),(151,113811198828698),(152,127007553347786),(158,788217906391629969),(162,864778000343957537),(163,123709622419576),(174,8855139800492855271457),(175,1008911880117420065),(176,8855365002463449587776),(179,8634004010904221769771),(180,16309346487),(181,11142090152090762821673),(182,34155069282443883503108113),(184,15436824666),(187,106113543651481),(188,11806479192865420779552),(189,9298244500510537605152),(191,37783101309053012942479389),(195,16242032718),(197,123705662341150),(204,1491059),(205,6936696433977169485964),(206,1271288134118283426971757827006145081196797986),(208,3481903),(209,37782326473739374294351901),(210,132501755330593),(213,1982646),(214,7084369466307731963937),(215,626465367804920604102992543777),(218,10847144912192706764806),(223,1040455772629549230),(224,1013430876397371545),(225,1040456872140988561),(226,12322785372643577421855),(227,492781045625923436016862688577876807376910),(231,36558171682005433899783182154179158156),(232,1085491769774661687),(234,1080969473349263407),(235,128104850071694),(237,62871485144761566481203340),(238,1040455770481967273),(242,72846340961464289745772680),(245,264949393987766175309473579014),(246,4746544413541805826861177466486810),(249,15100985468),(250,1139513522008596634),(251,10994736874783114616842),(257,37782879903088132489469969),(259,11806735945873540644896),(260,15705358442),(262,4462667441652123926058495919726737),(263,15089887040847405711394),(265,2312459641489936854962547059843086),(266,25942769225122153660669548427196984680334556897306),(267,279803768576604373966018437152),(268,34155069282441135797829663),(269,1414190210337841178),(270,127558852329543),(271,34155733468823776454246414),(273,1094477526070567053),(274,8670987648569691291822),(276,8855419042361449373723),(277,129206173704365),(278,390660774542806199975480254115423709274138),(280,126456119107681),(282,1059696320886729280101571313679),(283,11142342363015744405542),(287,8043618185727237677083),(288,309514329630133965006056054801),(296,86446239720617418101612558),(302,16174538807),(304,11806479223652350337056),(306,112736502093620529255030818),(311,1040437628540108969),(319,8892389092256384262289),(320,8966158060200966676649),(322,8301958157414907936913),(325,1080969475833340048),(328,1378164161762459699),(329,8855148809891133005857),(330,8670996655769617293516),(333,34156139261156903793131568),(341,68626507051319342068935786182552019023),(342,114859759342597481028821024),(344,819708462857895969),(345,117269494144196338226946082),(346,10671595665),(347,517249969341432039186687935647780430217282),(348,36269877760486248263516184),(353,623989486508630527713980334112),(362,1032515439619671655611281924127),(364,23878683261842879380979743),(365,13577312604387052888081),(366,133606300934298),(383,8855270421928506237040),(385,1035928531287408799),(386,571983612962746249051568865306),(391,105565532897432),(392,1884366),(393,309519165923793816569373777949),(397,1035951072483926080),(401,981850695974756381),(402,133606435250331),(403,1008911880251703329),(405,15503941839),(415,29319845682389374684241934),(420,8633859946850014077069),(421,1040455772025577647),(422,1094480824873951402),(423,19647221536763092773609498),(428,16309199001),(432,990912328437964954),(433,2515266406971510306941989988876316),(434,37783396411922745173442592),(436,37783211921946417352228890),(437,41875428490876228158385511650449162254),(440,15101116569),(441,12885844032),(445,72846451628415734097707150),(446,87421443252270),(448,37782879876059936313393181),(449,1085494515534741673),(451,1135030266232520908),(452,1589889421086941198),(453,138553901629564),(454,194621209362531),(455,1080990919330308294),(457,105565331324985),(458,765690009562390577),(459,14794739153262386675778),(463,38884462676264130927638662805811617806),(466,1292566082363932698),(467,792347518684199853932508037176),(475,1585388571379499040),(476,1094480824873951386),(477,297137347494756763937762803746),(479,34155991687204313848209440),(482,708167596529302768272017711126),(484,8966176092744169758924),(485,3579082724898160984081),(486,1040451924406165709),(487,1053962723153895598),(490,20771479611373918284407259527203119136),(492,16107069552),(497,7969407821041325654030),(498,711652312061845537),(499,133605764063385),(501,1058442131310518414),(502,12550840477),(503,131956831314032),(504,14161281183),(506,34154552733070276633559054),(507,1277980),(508,123705259687960),(509,113813212414094),(511,129207784546474),(514,14161469606),(516,38884462676264131148999594988861120526),(517,10670579727),(518,7969898749689559416977),(521,12322906976431257542726),(529,2535585955985303143781221217329166),(530,1135037413930401981),(534,1058466323049865370),(542,792352958149339777467081490464),(544,6752323570481717518472),(545,1085481323207401670),(546,1026937277300465809),(549,941352938038853665),(550,1982585),(551,1085494518957351078),(552,1085492868750647441),(553,1008923428546789520),(554,72543814295617704243101838),(556,1026944424931295389),(557,185825116192851),(558,12987070831177367224352),(561,8966171583096624423118),(565,19647110820264355939172366),(566,16108011617),(567,133603280773277),(568,1085496717980950733),(569,125358889861273),(572,8117288054694580789388),(573,1769685),(574,12765583798204147130397),(575,123707272953910),(577,1008911880251441185),(578,16174252152),(579,19647073926784454924361742),(582,123314123386405014953541657),(583,12322780866295170981919),(584,106115422871725),(586,102816619602073),(592,1860004240370647054),(593,106390084321065885076414496),(594,309512515282083774287235506190),(602,1026944424662892697),(607,27808651518889292021841934),(609,747675611052908593),(627,138553565610048),(628,8855446047466539458593),(633,1139536064883155144),(634,66196547657538609962229900),(640,127005942538286),(641,12987016787981637378080),(643,8264961087019841667105),(644,127005874397230),(645,1040456873349456029),(646,12987016787981636993041),(647,1080990919330046118),(648,15033966688),(650,96722588789153246367678496),(651,911196412064140109638250856502),(652,19647258394216945615552526),(656,1745049),(662,16242262243),(664,15705358563),(665,129361814499863264477052954),(670,8264843959346414444571),(671,1288108110657085466),(672,1085492866602901679),(673,309519165923789306921090285597),(675,8412710712440176369806),(677,11806208973589243486237),(679,1080990369439998064),(680,9298240006267967348906),(682,596756014607177867081553363110),(685,443220316574990212290379595807),(686,122105197422654854925770786),(687,96768164479022),(688,13282196222757367775272),(689,132506655146185),(691,9298239982621621100591),(692,11585361481450796834863),(697,16241590296),(699,9298167939323516395550),(702,5111711971772808855189187672096916),(703,1080987069696835665),(705,71032804604059206840533146),(706,927828394320977935),(709,8276094665860160089353458796740640),(710,5111746643766496111482519551737903),(711,307042076882487431396084695084),(713,343043510197258061073494111458073199894560),(716,1139539913509134509),(717,38884097528503874937803025255802200096),(718,463043377573595008880301309966),(719,1135039063399415980),(720,104576031409769848825667615),(721,23878056036510077672480790),(723,117570471193471488694116358),(724,13577312602188029632529),(733,4612203982417885093917),(735,16309305531),(737,729171),(739,9298212975317508284491),(740,9335146991469098057834),(745,19647258394225192691089440),(748,12322933991431280402446),(749,1053944579131490446),(752,138554908549300),(753,13724918087124272185396),(754,139104530219221),(755,1139544311555645621),(756,138554908754137),(757,40379905018750972461144767554877063200),(764,1837534626316075062),(768,2431061650217814913501919617662676736611188767),(771,8855301933380122583070),(772,130872714015405558066536474),(773,1044962122311000233),(780,43221496380180544797007894),(782,127006143865007),(783,109412398870107956041179215),(784,37783211944482009621430304),(792,8412634119907006685320),(793,12214255646),(794,1769950939722104838),(795,1013429227063132302),(796,9298140911124588765262),(797,14315123789751604543522),(798,123707943944256),(799,1823994135250550790),(800,1842008533760032774),(801,12617998506),(802,3481969),(804,1135030266030686301),(805,3547451),(806,1094477526137757862),(807,8855364983772758269967),(808,13024266107226715193376),(809,138553901154425),(810,66498484090637877469454481),(811,3121505),(812,7707917361092588698444738874810428),(813,3383659),(814,1139516269445447713),(815,1765440742353985542),(817,3318039),(819,87421711761561),(821,3318043),(823,3416349),(826,13825917006),(834,138554908508349),(835,1801505829297111094),(836,12550668447),(837,3186983),(840,3350823),(841,3481935),(845,127005875388591),(847,3547439),(851,828748653367795848),(852,127558851551271),(853,1094478076094898333),(855,1040456872946712730),(863,1026944424327389391),(865,896306371543924372040243961903),(866,1819520227806593078),(867,29319845686869884500394006),(869,14942313105852063088706),(870,15052993570294320398402),(873,12685074613),(874,123159531110552),(875,932346290217803935),(877,1094500068877803727),(878,12215107614),(880,126457663111246),(881,1094504467595583690),(888,3514715),(890,1414228699687387195),(891,1099011915446182062),(894,29319845736440270149992480),(895,2398328957001978265617),(896,1008911880251736097),(899,1053945129088696474),(906,2974017),(907,3416427),(908,279803768724178321057532600345),(912,126458468417626),(914,1794264),(915,34156139261156903793066016),(916,32342381650910976496230442),(917,1026942225773822109),(919,3383667),(922,117570471175457090184601610),(923,24181431311140196295327758),(927,133605831123122),(928,34155069322960886986653713),(929,23879015370781403396653070),(931,19647110820272602746191886),(932,8634058125577939419334),(934,52174511276858908223245567086349860904),(945,9298140877039728304144),(955,8523422702080093708430),(965,126456052252696),(979,1135041811373039801),(1009,8855301932278463569979),(1014,27808651491859996669722653),(1016,127008895525006),(1017,133605361270971),(1018,125359158403281),(1019,11806479192865622130720),(1020,120960977617053),(1021,11806479192865622065184),(1022,1139539913509396685),(1023,12550856870),(1024,1558357084788719707),(1026,1058460275534569670),(1027,16309305527),(1067,539769061058762446553242501160),(1091,16309330098),(1109,56825306493165181198278796),(1112,8265069192108837552161),(1125,133605361385670),(1126,8264925050529462878257),(1128,15237573604870793191453),(1130,16108011632),(1132,15101190345),(1133,1884342),(1134,3383583),(1135,2629919),(1136,1035951069798907993),(1139,15436283928),(1140,10551947470165694996502),(1141,126454038732824),(1142,15436873824),(1143,3547457),(1145,8264979067335235330075),(1147,1094503917571219657),(1148,1990854),(1149,37783211921949166198521888),(1150,14765744315),(1151,3383599),(1153,8855491084563197567006),(1154,15436333086),(1155,3383611),(1157,9298212975316300472413),(1158,13893165238),(1159,131956831862896),(1160,1085492868750647503),(1161,1139531116342124698),(1162,126458870571104),(1163,1058466873409683663),(1164,12282380345),(1165,73451099037217024275710150),(1166,133605428519114),(1167,1026940026280878283),(1169,8966176069101918019757),(1170,15503868111),(1171,16308961463),(1173,16309305499),(1174,1058448728514674830),(1175,15503917257),(1176,133603213639863),(1177,1094503917369958619),(1178,1094478076094898346),(1179,11806425149669892284448),(1180,8855419025868775497821),(1181,225322920576877649162462814222),(1186,15436611648),(1187,10551947470165694996494),(1189,91277847339953085911261201),(1190,1008911880251637793),(1193,123617277192009961460531234),(1194,10551893412126692425745),(1195,16309305557),(1196,4612172457219889520669),(1197,11806479192865622130736),(1198,138554908508345),(1199,13577348635934796931113),(1200,128657491878089),(1201,8892357580805170086086),(1202,125359426756812),(1203,11584825526706189361181),(1204,10551974489564368805902),(1206,72845455256526777952116878),(1207,133605831172274),(1208,240188176272882659873069162527),(1211,10738720925),(1212,3416445),(1213,14508844000472858901004302),(1214,102816753819802),(1216,123705729695897),(1218,1080990919330029743),(1219,8486367051903113371681),(1223,29319845722916825407553568),(1224,3514721),(1227,8264961087019103297561),(1228,29319845686888028321480733),(1229,3383643),(1233,3416379),(1235,16241918016),(1236,12550865079),(1237,12886392896),(1238,15033876576),(1239,133603213631654),(1241,1134993975368638494),(1242,11142315338119445266446),(1243,6789158511833712328848),(1244,19647258394225192691040270),(1245,1053944579064004651),(1246,19647258443765338347929626),(1247,16913014908),(1249,32644945066126123295170586),(1250,103915594293390),(1253,1080959577744744497),(1255,14020088508102268911676),(1258,133605361270938),(1259,13577366650333239574576),(1260,123709622050970),(1261,127558852665510),(1263,279806791223248854758038175773),(1264,7084252354570109820987),(1265,125359158345932),(1266,125359158345937),(1267,8634116677870720508108),(1268,1720521),(1270,125359426838732),(1271,12282282035),(1272,105565532823704),(1273,702645114417717281),(1274,126456253759655),(1276,1094477526070542490),(1279,16309248216),(1280,130306826453197),(1281,1094498968963555482),(1283,32342344752912628957028366),(1285,8634067138824709456076),(1286,11806479192865420607517),(1287,309519165923766794971811274812),(1289,13356005721448725102666),(1291,1008925627301560472),(1292,1053962723422486682),(1293,1094501717541298383),(1294,134702725243050),(1295,29319698112917294823981070),(1296,104576695564619044209549341),(1298,515043509127709532471063355532),(1299,12765709902292852490266),(1300,36574175444396339576037408),(1303,111225787599529900205940815),(1304,15436538010),(1305,1099011914909311159),(1306,29319698112943136233275424),(1307,7121294492848293650486),(1308,29319698112917294823981078),(1309,13577312604388730871887),(1310,1085494518957400233),(1311,12987052816778052313120),(1314,1950094376806318112),(1315,15101214873),(1317,76171292834334579537576138),(1318,981871590654828571),(1319,940939013525403965817992208413),(1321,113810192195729),(1323,1720409),(1324,1135040711928479954),(1325,76171292811814382176207058),(1326,1058466323519676623),(1328,4612208486017445355549),(1329,1035951072483721249),(1331,15503917263),(1333,2312459641490674747247342876098591),(1334,14020088512500382269497),(1335,1085463728604979342),(1336,8412701696994047139994),(1337,29319845686895725909377038),(1340,8707921672962785788108),(1341,869297544366366874),(1342,59845407153655643204304928),(1343,8670996659068152176843),(1344,4206308057702352912456),(1348,34458075464566542386429992),(1349,869296444452053046),(1352,34155991687204313848217632),(1353,15033327712),(1355,990895282853224588),(1356,1720391),(1357,1026942225639629000),(1358,131956831871073),(1359,29319845722916825407553565),(1362,16309346511),(1364,2744641),(1368,133603213525146),(1369,34156139369260888915304480),(1370,133605428519069),(1371,15503843483),(1373,133603280773274),(1376,1990872),(1378,139098825031710),(1380,57128644878783260614418486),(1381,711654512695975969),(1383,19647221500734295821754394),(1384,15436759246),(1385,15436832974),(1388,8265118742702674354337),(1389,127005942538415),(1391,126456119541915),(1392,11806208973588706598929),(1393,127008761307302),(1394,73450766964291902237212876),(1395,1085468127255675049),(1397,972865490979594376),(1400,13577312602188029493265),(1403,12987070831177165439005),(1404,8006751720835307077793),(1411,126458467917914),(1412,100616455323807),(1413,1094503917638443174),(1414,8375664084311025746090),(1415,134156727582907),(1416,9334980348379897929792),(1422,37783396411922745173434400),(1424,8634116679520659046607),(1426,12322906976431257542670),(1427,16309338318),(1428,842273747377537167),(1429,8855121781696299016225),(1430,128657558978714),(1431,927837191421509776),(1437,114852565058373786924490781),(1438,1026944424327389329),(1439,12987016787981905813536),(1440,1053944579802652841),(1441,8855364983771751915550),(1444,990912328639144093),(1448,9298140884736309698590),(1449,594282251772298576948570202283),(1451,5111761502069282085085689812615227),(1452,1135040711928242354),(1453,132501755133982),(1454,1135040711928217778),(1456,5829855740962542395422),(1458,14161477815),(1460,114910240571529),(1461,129203220455454),(1462,8634098642579275219111),(1464,8855364996965891448886),(1465,7121262966551994310710),(1466,1026944424931451097),(1467,7600878300365559554063),(1469,68917073743777711762178193),(1470,15704965226),(1471,86441553765684210439553055),(1472,9298086833846011830353),(1473,128658296979562),(1474,8634085138376321482785),(1476,119860794867915),(1479,15385147569556775731260),(1480,309519165923789313519502458912),(1481,16308953254),(1483,101167351988383),(1484,8707921672960638042284),(1486,123706803478673),(1487,3711921145644417822216086402367514),(1488,98967590600824),(1490,13355924648408021327914),(1491,1058442681200779430),(1492,9298253512116429856951),(1495,1026944424931434653),(1496,124806650757288),(1497,8412557571359201657000),(1501,8412728727938801459403),(1502,129205234262191),(1503,123615100178952994213257226),(1506,1040432681274720431),(1509,24181431311148993462222865),(1510,10604142622),(1513,1040418382992457758),(1514,10671595553),(1516,9664618512),(1519,8265123242997524987979),(1521,309517351501898090115840081937),(1522,8633913996085943459883),(1525,827014676003959742973000204302),(1526,29319845682389375690997777),(1530,133605965389978),(1531,138554908549305),(1532,11806425149670160719904),(1535,1099011913835569335),(1538,122408351372412926619615298),(1539,111234162421339913628229664),(1540,133605831172279),(1542,133605428519099),(1545,30830265051111517839245318),(1547,10551893420373096783894),(1550,15369650290),(1552,23878683284360327426474001),(1553,7600923328665922953231),(1554,104576695564622343550132250),(1556,123314123386407213708361757),(1557,309517351944682983435171766286),(1558,8043708243427744768027),(1560,12215091228),(1561,1914091971288039472),(1565,66498483964537087903039633),(1567,8265123235304366096417),(1570,9335147005211651268781),(1571,95662813470735),(1575,65289853400915678606860424),(1579,1884353),(1580,1026919682966642856),(1583,10551803340134145040398),(1584,1053944575439527979),(1585,14631223386),(1587,8855491099955487432747),(1588,16912924796),(1591,12483739706),(1592,8855301930079440609313),(1595,16107044919),(1596,16107618416),(1600,981886981401468955),(1603,1134992876058189917),(1606,15436726350),(1612,15436562490),(1614,9298140900131283918875),(1615,9298212957725321977899),(1618,279803768576604378913216659487),(1619,1982694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574500 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152448f8a010b6d 0x27fc24d84631416 0x131c264852f156e 0x6c2f888a908ca) (w 0x120c0bd42638bea 0x98c31586290c46 0x9742f8805103a2 0x2c8447b8a9a82f7)) (q (w 0x541d6841f14ce 0x24443fa8a1a83a3 0x19620e8c01503a2 0x192c4bc85d10dea) (w 0x188438286fb0bae 0x26b4634833d0a36 0x18ac314862310a2 0x11942678051093a))) (q (q (w 0x17c4454817b03a2 0x27fc2fa801b059a 0x17c4454817b03a2 0x11944f285f50036) (w 0x17c4454817b03a2 0x9740d285f50036 0x14616688db0be2 0x2920bdc0bd11d1)) (q (w 0xd7c0d841a5825a 0x152424d425d86ba 0x5cc4bb42638b9a 0x11942d0888284cf) (w 0x14cc56886f108ae 0xb43ea885110e2 0x9de653808d1176 0x18943118a9d1125)))) (q (q (q (w 0x214419e88c904fb 0x244c52c4283805a 0x1ecc44184651406 0xa1e07080e501de) (w 0x14c4143828304ed 0x15445de42778faa 0xdb43a6428383fe 0x73e0c081ce850f)) (q (w 0x13241e884cf14e5 0xedc26342bf899a 0x1cdc46e83d10df2 0xafe15f80e1026a) (w 0x1a6a143c2ef050d 0x190424642cf8576 0xbbe1d4844285af 0x166a178c43b1009))) (q (q (w 0xbf601687bf01be 0xb43f78053134d 0xd6e074879e8643 0x27b41ee813111d5) (w 0xd763c087930f12 0x16e4296862901f9 0x1e021afc78111ce 0x239c1af801b154a)) (q (w 0x1e243c086bf06ba 0x124c52d435d8952 0x1e2430685731236 0x18a447384a9095a) (w 0x29b414d435f87f2 0x162421982690152 0x23bc1b785148537 0x17fc308874f0152))))) (q (q (q (q (w 0x43c5a08ada86db 0xdbe1268259144a 0x184435d85fb1865 0xdbc054895b0723) (w 0x16242f8877906da 0xdb63bd833d0f1a 0x1dc414d8753008e 0x1e4c3bd833d12b2)) (q (w 0xa6e3c683d30b12 0x17445d884930501 0x1a141ab83531466 0x6c3bc82a10d56) (w 0xa063c985ed0be2 0x1d1422b82ab0035 0xd1c59d8a0f0bda 0xa043b842ab89b6))) (q (q (w 0x27b4256829b0556 0xd743c984a90f12 0x18b43be85270a4a 0x18943ca86290f1e) (w 0x43a140c35f0f1a 0x2ad4226429b8bb6 0xa043c185230f26 0x1de45ff836c8557)) (q (w 0x18442f885d70ea6 0x196c391874505b6 0x100452c852b0ae2 0x6c48e846507a2) (w 0xaac1fb83470bda 0x1e3c2c482810f06 0x148c293877d0f2a 0x18b431285250c52)))) (q (q (q (w 0x12a43c489ed095a 0xd741af878d0f26 0x2b042b9428191ce 0x2a41c842818502) (w 0x134c01d40a986ee 0x11c0ed42ab89a2 0xd7621f83fb03b7 0x27fa1afc96f0035)) (q (w 0xb5400d436d8792 0xdbe140878485ab 0xe463b6805710e1 0x218c4668bdf1795) (w 0x15fc4468765111e 0x55444943a9821e 0x14321d8c7d50eda 0x2f414043b78e0a))) (q (q (w 0xfe627784c887af 0x6a1fdc5d50035 0x173c00d440196ba 0x236c0128ca68837) (w 0x22ca20fc5450822 0x6aa20fc41f156e 0x187465344359562 0x107e20f843513f2)) (q (w 0x10ee20f861d0621 0x186c221c4890d09 0x27432184970ba2 0x10d421d81ab08d2) (w 0xc4620f83110c3a 0x424596443583fe 0x1ffc0d5443b886a 0x1136593801a8357)))))) (q (q (q (q (q (w 0x23e2249c6251191 0x1c6c05384190746 0x6ac2df852b174a 0xf4c18881e70486) (w 0x13c438843b1106 0x6aa053c4351176 0x29c20f824311f2 0xc44012890c8623)) (q (w 0x107c12184110356 0x37c3df40a7814e 0x112c29441ab9356 0x50c36e808f095e) (w 0x90e0a483f6811f 0xc463808145011e 0x23c18880df1355 0x1d4a047c701028a))) (q (q (w 0x1dca06fc757029e 0x37e06f816502a6 0x54e077833d0639 0x108a0b2c26d174d) (w 0x52c2a14311867a 0xb431689ac8833 0x10d65b087d4883f 0x6a21dc4650035)) (q (w 0xa7400d4297852e 0x112e2e8801a853b 0x6a232c52f0035 0x16e429642a5854a) (w 0x13062e5801a8977 0x6a22fc45f0035 0xa8400d446988d2 0xa8e151801a8543)))) (q (q (q (w 0x6a263c9570035 0x296400d44cd93aa 0x13f64d7801a89df 0x6a286c5c90035) (w 0x179400d451394b6 0x14b6493801a8a4f 0x6a297c73f0035 0x232c00d45358dc6)) (q (w 0x1546560801a8a93 0x6a2a9c9310035 0x246c00d456b8fe6 0x15ce55a801a8ae3) (w 0x6a2c0ca4b0035 0x2c3c00d45919576 0x16965d4801a8b37 0x6a2d8c9ff0035))) (q (q (w 0x193400d45b3926a 0x1706491801a8b6b 0x6a16ec2dd0035 0x179c00d45c997ea) (w 0x173637b801a8b97 0x6a2e7cb590035 0x16e465345d1981a 0x61e2dc81868bab)) (q (w 0x6a2efc9330035 0x302400d45e5900e 0x17ee36d801a8bcf 0x6a2fec92b0035) (w 0x11bc00d4015802a 0x118e231801a88df 0x6a2ffc91d0035 0x311400d46158d56))))) (q (q (q (q (w 0x1876572801a8c2f 0x6a08fc11f0035 0x8c00d464793f2 0x1936585801a8047) (w 0x17a2012c0250035 0x1b400d45b98b72 0x3c6078801a80db 0x6a2f4c8870035)) (q (w 0x17ac00d4659954a 0x236046801a8bd7 0x6a2dfc5bf0035 0x74400d42238446) (w 0xee61dc801a83a3 0x6a1a6c34d0035 0x98c00d4325864a 0x5a60b4801a84c7))) (q (q (w 0x6a1e4c3c90035 0xf9c00d427784ee 0xd661ac801a87cf 0x6a029c0530035) (w 0xdb400d46659726 0x6e047801a86db 0x1fc2047c7e3106d 0xc8c449466980d6)) (q (w 0x4b405280028647 0x19c621d8a188cdb 0x122c08e82c70171 0x11a424b80a30192) (w 0x2e634482a50b22 0x6940a08b290005 0x119c35740c9820a 0x1824382411d820e)))) (q (q (q (w 0xb1e4c7851b049a 0x1e7a059c0b30251 0x4a6425883f0702 0x16aa1c0c4570b41) (w 0x28d21ddc5ad0776 0xe6450b448b885e 0x19ce313880a8c13 0x55640981550c65)) (q (w 0xc31285070ce5 0x204c0a587ba8ce7 0x19e63cd862d0006 0x19e440581490c65) (w 0x149462746798f36 0x50c06a467d967a 0x3e40a181388cff 0x19e4056867e8d03))) (q (q (w 0x28dc071812a8cff 0x205c184830b16e6 0x33e06786790286 0x33c40589770a0d) (w 0x205c2578473008e 0x33e33f86790286 0x19fe04f809d0895 0x19e40a180cf15d5)) (q (w 0x19e40a1819a819f 0x28dc158880a8337 0x66e40986790336 0x27c51b80d30709) (w 0x66c07c85071016 0x20c01386790286 0x19fa0cdc0cf0102 0x73c259812b0d0a))))))) (q (q (q (q (q (q (w 0x116429480cd0332 0x21404180810336 0x19e43398143102e 0xc32040c0cf0052) (w 0x149406c419b8582 0x702048c1430122 0x4640cd80910116 0x11640a18081004e)) (q (w 0x19e431680cf0052 0x3345bd4091902e 0x2de0148459016e 0x11c04484b50a51) (w 0x48a044c02908b2 0x2dc044812b0122 0x19e40a1881708b2 0x4e2044c0cf0052))) (q (q (w 0x28dc405850701f2 0x33c01386790286 0x19e2048c0890102 0x108205bc0810d02) (w 0xd641d0844507fa 0x1cac0408199002a 0x33c01488170cf2 0x32c5b983848103)) (q (w 0x32e33c8143016a 0x1140438a8b0709 0x202c06580810256 0x22404880b70a0e) (w 0x20633c8143019e 0x2043ad862d02a9 0x22400181ac8113 0xa3422540818102)))) (q (q (q (w 0x202c0a787ba8113 0x2043bc862d0006 0x2043bc8003132e 0x202c1c987f68103) (w 0x16407a40918102 0x2fac5548206816f 0x20742b8843304d2 0x32e4078081102e)) (q (w 0x32066c1990029 0xd84408400d801e 0x52067c0e101de 0x299c46d411989e2) (w 0x14fa0aac4af0273 0x27b42548777019e 0x236c46e8a670a46 0x205c0aa80910d6a))) (q (q (w 0x18b400187bb0102 0x33e31288231012 0x187c148819f03ed 0x241c32d8153063e) (w 0x30406180910d6a 0x1a543518661071a 0x1f6c31f80070e16 0x3bc405833d101a)) (q (w 0x184314881d0bde 0x2dfc4a388e900ba 0x66400187bb0102 0x33c40788211012) (w 0x14940ed89ec800f 0x16c41f381890936 0x255409a875b009e 0x205c21d84c901c2))))) (q (q (q (q (w 0x13c400187bb0102 0x203c00388110332 0x2141ca4007819e 0x1d6c143867d03ce) (w 0x14a440e826904be 0x61408c84af0c52 0x1fec04882e905f2 0x23744d186b50fee)) (q (w 0x205440580070cee 0x20840cc8081102e 0x11fc3168809019e 0x24621d8b48800f) (w 0x12b440883a30195 0x3404888190bb2 0x1ad408c8559001e 0x2041c982071522))) (q (q (w 0x9a441080070332 0x15c208862d1016 0x207421980030f76 0x16c45c440578c52) (w 0x161c40d88190a6a 0x145c16d89d70ab2 0x12bc00685290e46 0x208c0cc80030f76)) (q (w 0x9a403a88210c4a 0x10cc208862d1016 0x15c0c28629103a 0x3427880cc801b) (w 0x1194141400d8822 0x206c2c480a880af 0x204237833500ae 0x1c31288211046)))) (q (q (q (w 0x18b440582690332 0x206a03ac629103a 0x201429583d11426 0x14944f6838f0262) (w 0x15438e890d14ce 0x17bc40c80750fd6 0x1f6c40a800d101e 0x1eec0408817101a)) (q (w 0x18b440588230006 0x18943148821103a 0x3fc53f811e801b 0x1d622381390262) (w 0x1d1c34580170369 0xd14301863b0222 0x2a42d5895f0686 0x2054406807b0e5a))) (q (q (w 0x2463ed808104b2 0x162440d84650b7d 0x1d45bb40c3903a 0x1eec40b82330122) (w 0x2074316880b0006 0x30c006875b1042 0x18a431288231032 0x130a03ac199000e)) (q (w 0xcd408a80a90372 0x18b440588230102 0x18943148821103a 0x208c061846f000e) (w 0x66400386250c52 0x1a1429083928123 0x11a422583350bd6 0x46423785730b7e)))))) (q (q (q (q (q (w 0x1fac0488069054a 0x18b404080c300ea 0x1c31286291046 0x2064006875b0332) (w 0x31ba003c8210bde 0xd6c420400d80a2 0x1d629e887480a3 0x2463d980e91105)) (q (w 0x6ba061c4b10819 0x17f42e440cb87f2 0x2ddc2ed87ea819f 0x203c0788743009e) (w 0x12241d083db07be 0x16c422583a30786 0x41c04e87bb0936 0x13241e880e10ba2))) (q (q (w 0x10ec40b80810bfe 0xc742eb8088822b 0x20440483410c42 0x13e427b879b1046) (w 0x192c21d80e113c6 0x2dd4409851b0e0a 0x133c24e8081102e 0x22640b85c9022a)) (q (w 0x45440b84c50b91 0x2262d880890ad6 0x224a08ac1d70361 0x278442940418082) (w 0x17b445441198156 0x17a40508c1c823f 0x28a43ea411f823e 0x46405588248273)))) (q (q (q (w 0x4662f883b08157 0x208a0aaca291041 0x204c40888090226 0x112a089c7bb0102) (w 0xb40cc419b8d0a 0x6b608f83a0833f 0x13ca0d7c11f08e5 0x47c4f641c1823e)) (q (w 0x75e08f8512839f 0x1fd20d8c11f0361 0x47c39541db823e 0x81e08f87f083ef) (w 0x2cf212fc11f0d5d 0x47c4884283823e 0xa4608f8bb2850f 0x177a158c11f0b91))) (q (q (w 0x47c53842c1823e 0xbe608f896285b7 0x2592186c11f0bf5 0x47c2c14341823e) (w 0xd8608f8bba86b7 0x2eba1c6c11f0c39 0x47c22c4395823e 0xdee08f837a8743)) (q (w 0x38a1d8c11f08a1 0x47c2a340e3823e 0xfe608f8c588787 0x1552222c11f0889) (w 0x47c2a04447823e 0x74608f81d088a3 0x9721e4c11f0791 0x47c0e1425d823e))))) (q (q (q (q (w 0xa5608f82948387 0x142a1b6c11f06d9 0x47c3344459823e 0x47608f811c88e7) (w 0x33a23fc11f0c61 0x47c5ba40cf823e 0x45608f8114895b 0xdd208fc4bb15c5)) (q (w 0x17b442f44b392a6 0x130e2f8885e896b 0x13160fb81010249 0xdb2279ca5d05f1) (w 0x13ca1b6c46508e2 0x11c61f08a67075a 0x6c20dfc465037d 0x7fc2e5859903ba))) (q (q (w 0x73a02bc46500ae 0x119406741dd85e2 0x13ce2f78858819f 0x2b4a27bc6f90a35) (w 0xac2283c08d02d2 0x9cc124450b820e 0x145e26a83648a27 0x100214bc2970b9d)) (q (w 0xa5e23282970546 0x13cc26181691019 0x259a25ac4b510be 0x13c10344c38676) (w 0x299c0ed813089e7 0xeb431b8a6683b7 0x11941c784988a47 0xeac0d6438f8c52)))) (q (q (q (w 0x117c1c7846507fe 0xffc1e484968a7b 0x75a29ec53d08ca 0x182a29fc62508d2) (w 0x2d4c10081b1022a 0x107415282a3053a 0xe742978a790c52 0x119429a853f0736)) (q (w 0x160208ac53d071e 0x15ec312839d0c52 0x45629f853d022a 0x3b602e80ed0269) (w 0x144a100c4b5177d 0x102c17e438f8372 0x135c0b089df097e 0x188c312884d1086))) (q (q (w 0x12e4028879f07a6 0x15b40f7812910a6 0x304a028c9ab0822 0x287c00c83b5006e) (w 0x18c65280db043e 0xa2201bc4b5085e 0xd9a06dca25044e 0x36c0d481a701fe)) (q (w 0x62402383990466 0x62454b86290c4a 0x43441b4129808e 0x626233825e82c3) (w 0x139a113c2830a51 0x97e0a88895029e 0x2c2144c3e10999 0xe9409940b188c2)))))))) (q (q (q (q (q (q (q (w 0x1d7c0a687be85fb 0x183a06fc0df0efa 0x53626a845d0cae 0xe6e07c82b5165d) (w 0xf2212fc25f0fad 0xe9623285b10ffa 0xf260d683c9125d 0x2d4c5cc81b90361)) (q (w 0x188c5a9440b8c46 0x122c33a441d8732 0x3540a189ad18f2 0x6c42b281e303c2) (w 0xe8c205864d083a 0xfec24d829d0132 0x127423485bf0bca 0xf441ee85510c12))) (q (q (w 0xe641ff85970a6a 0x149c1d283c9022a 0x131c0eb40d588ca 0x35606a846508d2) (w 0x3620ebc02d18f1 0x12bc0c28aeb03be 0xb4c17e4185815a 0x17d41928c67069e)) (q (w 0x1ebc41b87d101c2 0x21341498109011e 0xd3a0efc101020e 0x3841928c671232) (w 0x1ebc41b87d1013a 0x404083884d0212 0xf6408781df103a 0xf8408d886c83bf)))) (q (q (q (w 0x91c1f5822b0ed2 0x1ad446e8c5f009e 0x74c0d8854b03f6 0xb8417382e9058a) (w 0x112c56f802d109a 0x27407085e70a62 0x42441b87d1013e 0xb442682930f5e)) (q (w 0x22bc2f98101020e 0x1a6c63c411b921e 0x46c04e81d703be 0xac20c4c1890237) (w 0x1d3208dc11b07de 0x192c1bb8375039a 0x62408d41d391de 0x62634d8a9c8237))) (q (q (w 0x23a0efc1a51039 0x12740688a9f1352 0x46c49c87af109a 0x7845338a9c83c3) (w 0x213409789cb111e 0x199c09d817502ee 0xba0f0c1df1302 0x1c1404780e9051a)) (q (w 0x147408681610312 0x24e40f0857f00e2 0x5d40a0888f0f5e 0x4ec4c086670286) (w 0x46c43f817703be 0x58c52b8b9e805f 0x21343d788371272 0x223a038c02d011e))))) (q (q (q (q (w 0x41407c8071148e 0x46c01780e1013e 0x57428d402f83be 0x5bc09e40719272) (w 0x2ce36980b2827b 0xfba0aec5f51039 0xba402d416188e6 0x2cac4e5804f00b7)) (q (w 0x70c1038b65080a 0x58408783ef124a 0xbc0ae802d109a 0x15b42868bf682bb) (w 0x14b4151808d0896 0x243c0b0c4690aa2 0x5760ae8469124a 0x1f20bac0530899))) (q (q (w 0xfbc0de807d880a 0x5041cd804f02ea 0x69440e80f910da 0x5cc2bf888f0286) (w 0x5064bb815d02de 0x223c03885c308f9 0x672038c7af10fe 0x14c45b810f1396)) (q (w 0xf6417d85ef01aa 0xb343f288c111aa 0xb44268317011e 0x12d401781410f1e) (w 0x22dc1ec832482bb 0xdd435a88ff136a 0xc0c02782e90366 0x4fc5cb8b09021e)))) (q (q (q (w 0x5740be8b9d0276 0x14cc378899100e2 0xb4426808f02b6 0x3a418b802f0f1e) (w 0x46c43f81410f5e 0xf6405c402f98f2 0xbe0178837020a 0x154429687a70895)) (q (w 0x207431282a308d2 0xdc2038c3d918ee 0x2bac0c2802b078e 0x43c103864e8057) (w 0x4d4027854f0d36 0xba41ba86b511ba 0x21340ab82a305c2 0x223c01787d1005a))) (q (q (w 0x29ac45b40b980e2 0x21fc32c80d510da 0x21340ab82cd0236 0x223c01787d1005a) (w 0x62454e810f00e2 0x1c44478615106e 0x50605c83350546 0x1ffc086816913e9)) (q (w 0x2e40a0808f1352 0x7aa047cc79005a 0x12d431f40b9896a 0x57625a86408283) (w 0xe5a0b7c4b506c5 0x12d43654173896a 0xee25a803a82eb 0x18d20bbc4b50d99)))))) (q (q (q (q (q (w 0x12d415b4189896a 0x67625a819c83bf 0xf520f0c4b51809 0x12d439a41e3896a) (w 0x7ee25a85a683d7 0x30a2115c4b50b1d 0x12d403d4293896a 0xade25a848c80f7)) (q (w 0x162a10ac4b50429 0x12d411642fd896a 0x15625a8054845b 0xb5a155c4b50555) (w 0x3fc32342d7896a 0xd3e16085308607 0x31c40ab81170fa1 0x45e447884d09d2))) (q (q (w 0x193c49c80330fa1 0x38407f8105116e 0x43403680d5021e 0x21fc4368c7911aa) (w 0x1c408b888f0236 0x9463c410d83ae 0x372086c10d0822 0xb3400640dd825a)) (q (w 0xddc18c8238801b 0x46e21d84c8822f 0x22540ab89bf10a5 0x1f5c2348497095e) (w 0x23220ebc25f0f2a 0x75e0eb825f8bda 0xc6622b843b06d5 0xd8e2e38c9d0e85)))) (q (q (q (w 0xdae2ce80e108d5 0x1ed450380f11109 0x22f427e806d01fe 0x23242f788b508ca) (w 0x9403182a10b4a 0xdc641e8553107a 0x159c1b582e90aa5 0xa841b888950c52)) (q (w 0x94031802d10a6 0x88430a436b907a 0x154c1808307007a 0x53c00d87950606) (w 0x6e0168853025a 0xa8434d836b021d 0x194a00dc83d0036 0x20f42d288c908ca))) (q (q (w 0x53e082806c807b 0x1f5c2d2801b0a61 0xc5c01e883d029e 0x82c544401b8aa6) (w 0x584226403d839a 0x20940ab87bc829f 0x82e21782be82af 0xa52150c0e10269)) (q (w 0x43a14aca670c12 0xef401a41e583ca 0xddc1bc8503055e 0x2b6a181c6b50df2) (w 0x12ec2b142cf859e 0xdc62ae850086d7 0xe5e42080ef1049 0x23a403081890cbd))))) (q (q (q (q (w 0x202030c0ed128e 0xb40a883c7814a 0xb4004808082a3 0xaec225400982a2) (w 0x17c40404151858a 0x2600485108577 0x22162c5ed1075 0xc2c35340098c5a)) (q (w 0x34a185c009004e 0x2a5c45580e3013e 0xc2405681b1008a 0x50c00480d3870a) (w 0xe16185825d0616 0xb2c2dc83c30029 0x2a5c0908505013a 0x21c04581af098a))) (q (q (w 0x1a9c06c80290106 0x240d88309016a 0xe1413d830b0286 0x112a004c30b04ba) (w 0xb41e3408388d2 0x107c0a583f6810f 0x202004c0870012 0x18b4004802d0232)) (q (w 0x2060d280808013 0x1e7a004c009005a 0x21e4f9875f02b2 0x222a045c5ed0905) (w 0x55c4164119930e 0x92c0ec83f882af 0x32c0eb41598492 0x2438084670202)))) (q (q (q (w 0x7dc014847e8197 0xaf42be41d789f2 0x119c05181d7024a 0x1c041938143015a) (w 0x4043068009129a 0x28e00487010196 0x119c0048a470289 0x32c27887f88197)) (q (w 0x2a051c0a308ce 0x1eca051c0a30286 0x242f6837302c6 0x2c242a683fa8197) (w 0x113424d808102c7 0x57c0a180670196 0x206004809f013a 0x4fa065c0511095))) (q (q (w 0x26b2040c1430102 0x274226849b02c6 0xe40338a93013e 0x240af81430102) (w 0xe65ea81430276 0x20600480870501 0x204043c3f1148d 0x20601c8bd50286)) (q (w 0x21a09fc47b0505 0xfc424b40878286 0x8c5ab415f8286 0x27c04e844d104a) (w 0x276409483f702b6 0x543148625039e 0x2e7408782810012 0xdca011c08702be))))))) (q (q (q (q (q (q (w 0x244bb83f702b6 0x21c14080230286 0x4fa011c14314a6 0x28c01180878a4a) (w 0x2da2011c0810072 0x12bc0a18aeb030a 0x2404380df0062 0x101c23c40398046)) (q (w 0x17b40b440818806 0xe41e083af0906 0x202043c0230012 0xaec2414081813e) (w 0x8c01c8009010e 0x50c040849a810f 0x2419381af0e02 0x12640118039010e))) (q (q (w 0xd642224081810e 0x204011894d064e 0x299c08c85f30012 0xc9c4a6843f035e) (w 0xe400480230102 0x14a446c83a08073 0x253401884af0103 0x21e004814301be)) (q (w 0xe8404ec2430355 0x50c29488d90126 0x298c01180390012 0x43a08cc0090046) (w 0x12bc531412980d2 0x46601180090232 0x36c0d481a706cd 0x11c1ae8a9700d2)))) (q (q (q (w 0x20206dc39909fe 0x189431480db039e 0x21c08c8327028a 0xe401180090286) (w 0x21e1f288508103 0x2062ea80810899 0x125c0d6809f1875 0x5208cc0ad0a42)) (q (w 0x6b41fe81db0116 0x8c05180090742 0xaea09fc0810a42 0x161c4e1810f00a6) (w 0x2e141f483d3081e 0x22c461f80e1064a 0xcd40ab84830bda 0x48c09584af156e))) (q (q (w 0x6b409f80470232 0x28c00481430186 0x20429080390046 0x12bc01540c3815a) (w 0x240a180c3129a 0x52404940c38046 0x6ac25783f70a52 0x240a180c30e02)) (q (w 0x24a061c0390046 0x50c2948459013a 0x20401c80230012 0x103c117859e8127) (w 0x2a5c2f6811507d2 0xe54023862901b6 0x189404981cf010e 0x30c193814501be))))) (q (q (q (q (w 0x28c01180390102 0x482011c0090286 0x13201cc0b506a6 0x8c0a1804506ae) (w 0x244a68701064e 0x1a9c0ec80e2809b 0xe409181b1004e 0x8c0a180ff015a)) (q (w 0x244a68701064e 0xa640584039809a 0x103401381ad0362 0x6bc23f80ff015a) (w 0x25340268039008e 0x240a183270e02 0xa41d040278046 0x26c29480d7015e))) (q (q (w 0x125c141809f0142 0x8c00481430a42 0xe601384af0c4a 0x12bc01c802b0061) (w 0xae01380090286 0x21c24b85ed08d1 0x112a018c02b0012 0xfb42f0809b0bda)) (q (w 0xc40e782850132 0x21c312802301fe 0xac06f8027028a 0x50c34440098012) (w 0x2df2004c0090046 0x7340b54023805a 0xae136810e804f 0x43a018c491021d)))) (q (q (q (w 0xce41bb403983f2 0x13602b810e808f 0x287a02bc8f310e9 0x65411e408181c2) (w 0x56456d4087832e 0x2660c889b68127 0x2dfc04dc305021d 0x1ecc19d84d7045a)) (q (w 0x1fa444188931076 0x17b41b98199114e 0x27606e812d0e02 0x24e0de82cf0125) (w 0x24c182804f073d 0x8cc06e832101aa 0x208c1b288208143 0x2ac05089ad1356))) (q (q (w 0x3409687010c92 0x28604e84110c46 0x1eb444684d70459 0xe7c20481c71136) (w 0x19dc38b89a301ba 0x94433d81a1010e 0x43c06a812d0e02 0x5d41b883768147)) (q (w 0x130c17482a909c6 0x8b451f84df0676 0x220c40887a3074e 0x21dc43a882b1082) (w 0x1ad437c80870146 0x19ec46e89a30342 0x43c03182510cee 0x1c04208800d0142)))))) (q (q (q (q (q (w 0x27604e80dd025a 0x2860278a6f0721 0x28e31183111191 0x28620881bd0142) (w 0x28408780630145 0x220c44984831076 0x4b42f683730332 0x28e02780928143)) (q (w 0x2be0068053047d 0x1d74019804f14dd 0x135406a83cb106a 0x20b4637883d037a) (w 0xcf428b89ac8163 0x30e4d5882118d2 0x129418c8a9906c5 0x28c1748411025a))) (q (q (w 0x30c1908adb01aa 0x8cc31180af0162 0x6ba051c00d0142 0x80c1f1875d0caa) (w 0xcd406a883507a6 0x13541b28601002a 0xe5c0778c9d1076 0x18c20880e100ae)) (q (w 0x20b4612883480af 0x22ec4858b1c815f 0x2bc535888d1096 0x19dc01080d50b26) (w 0x18c3118057026a 0x4b400680a3021e 0x24050809d0822 0x5c0fd831e80af)))) (q (q (q (w 0x23fc48383c5136a 0x215c13086b511ba 0x74c3828a3f0076 0x7bc4dc8253049e) (w 0x43c03180d510fa 0xd9426e84e100a6 0x318c3118885067a 0x21dc3f08411001a)) (q (w 0x30fc42088831056 0x4b4050805710ea 0xcf418240178c52 0x5c0c3403b81de) (w 0x11744c8823480af 0xcf424e810f0846 0x232453380ef0076 0x17b41b988931076))) (q (q (w 0x18a43118057013b 0x18e41b240578332 0x18a443140a190e6 0x21cc19e88710142) (w 0x188c00b8829107e 0x220a02bc0570cb2 0x218432c80a38bda 0x5e0048057002e)) (q (w 0x6f4049804f00f9 0x1f61ec8057885e 0x16bc11c82110605 0x96401f86450342) (w 0x19ec46e87e9085e 0x18c5bf85ed07b2 0x61c2a2807d021e 0xec12f403f9526))))) (q (q (q (q (w 0xb1401f80a28077 0xd201fc199002e 0xcdc32285a9076a 0x5b433d846b0672) (w 0x251c134843300ee 0x1fa407783910eda 0x2dfc46f8514806b 0xec464810f067a)) (q (w 0x61c2f688c10c4a 0x66401f8017058a 0x13c50f403b8146 0x224c3b684550872) (w 0x1a4049403f893a 0xeec268822a80d3 0x10dc382872d0a36 0x1de12c8a1f00f6))) (q (q (w 0x1ad403b83370a29 0x24ec23588dd03d2 0x964103804f128e 0x15b401f8069021e) (w 0x27424e84bb0c1a 0x299c1d680fd01de 0x229c3f488831126 0x5c2a285ed07b2)) (q (w 0x12ea01fc2c50076 0xeb407e814705e2 0xfc034c5ed14ce 0x77201dc03b002e) (w 0x66201fca67075a 0xee1b980090076 0xec00b8229011d 0x10bc18185ae80ef)))) (q (q (q (w 0x1f6049810e80f7 0x1542047c053021d 0x26b451c809d893a 0x140a051cc6f01de) (w 0x1a4c37c84130766 0x116c2d086ef1336 0x7ac0ae82ab0dce 0x25c439b84d100ba)) (q (w 0x35405f88bb07a6 0x229c3f488210146 0x3bc33a89ad085e 0x28fc540405d98de) (w 0x8437c85a10a06 0x182051c67711ba 0x126a030c5f1094e 0x1be41d1899b0702))) (q (q (w 0x28c03085030916 0x206c1e9897109a6 0x17c440a87db01aa 0x19d4637842f00ba) (w 0x318a02ec169135a 0x1dc01d805d02d2 0x1304523831480bb 0xb3c34d850f1682)) (q (w 0x5a2030c1bd15b6 0x18408740a38076 0x208407d81f280c3 0x63c1ac8226815f) (w 0x2bc0bd8793095e 0x3bc33a8821006a 0x18940bf8822806b 0xd42f880070f36))))))))) (q (q (q (q (q (q (q (q (w 0x19d40668c6f07a6 0x4540518b7d18c6 0xec2a2807700ba 0x17623280fc806b) (w 0xd601d86590069 0x26ea03bc33d0925 0x24e18f804f0126 0x29ac051c0d51095)) (q (w 0x209442082cd0642 0xd401d883f1356 0x212c27982128163 0xc8416680fd08ca) (w 0xd441288410076 0xd44d580b1002e 0x119c15f40178012 0x2f6444983910862))) (q (q (w 0xd600b85ed030e 0xba40f3855b05cd 0x188c56d82451192 0x147201dc279037a) (w 0xbf2058c42909c2 0xbcc10780bf856e 0x13d41d840c38162 0x1160c0804512da)) (q (w 0xae402f82a71742 0x1fdc03980c30f26 0x188c129824f1192 0x68435a86f9022e) (w 0x229c166867b11ba 0x336070810f0fd2 0xbcc0da855d0009 0xb5c17e40d785ee)))) (q (q (q (w 0x1fdc35e89910162 0x6240a0868d01ae 0x35e19e80bb0402 0x36416d83df035d) (w 0x110418080b50052 0x60403980451742 0x232406b879300be 0x1ecc06681370c46)) (q (w 0x4b407080e501d6 0x229c0c382cd0a8a 0x17b401d810f0fd2 0x2d606182b88053) (w 0xc74129824f051e 0x232419e87fb0fee 0x268c35a86f90c46 0xa409a867711ba))) (q (q (w 0x1fa44538187059a 0x18c2f6803b021e 0x20ec449803b021e 0xd400b85ed030e) (w 0x1c8c03d40298332 0xee23384c8806b 0x18c02bc057021d 0x237401d80e1026a)) (q (w 0xcec3d984fb006a 0x23043f485450672 0x5bc072821a8077 0xef423a83f30456) (w 0x26442d78b3f0a06 0x1aec35e89070c8a 0xec28a87270d6a 0x229c306856d0972))))) (q (q (q (q (w 0x15a01dc8c1085e 0x17b4460803b04b2 0x6641628029002e 0xa4317403b830e) (w 0x261408740298076 0xa60148a928077 0x15e014836d002d 0xa431783a5002d)) (q (w 0x11c01a402980ae 0x3844de40358d6a 0x13c2138080808f 0x4c424e84b106b6) (w 0xa5453383ad040e 0xa400b889307c2 0xc9421640578bda 0x5c01480570876))) (q (q (w 0x1c92014c0d506e6 0x5a02bc3df028e 0x18c250407b8e4a 0xc1428a810f0d6a) (w 0x132c46480e1067a 0x230403d84ad0c4a 0x21c441d80570c52 0x6642f680170052)) (q (w 0xdcc014803f01aa 0x702014c00901aa 0xda202bc4bb0ac6 0x3942de83051376) (w 0x17b446487b30586 0x15c055807b825a 0x133c0148017058a 0x317c1a58c4680af)))) (q (q (q (w 0x1ecc1d580e5045a 0x61c45387e91126 0x150c46440818bda 0x22ec3d9842f0382) (w 0x61c1ec80811126 0x12ec02b82c50bda 0x66400b84cf0052 0x206014836a80af)) (q (w 0xeac0f1834b021d 0x229c44988bb1192 0xb1425d85ed07b2 0x13ec0fb80810332) (w 0x22c014801700ae 0x321c4494057825a 0x188c05585ed00f6 0x1fe203dc029058a))) (q (q (w 0x5c02b807b08ce 0x24c62f40578332 0x145435a88dd120e 0x1ee41d80e50676) (w 0x96401a88ff0471 0x224c46089bb00c6 0x43c3f488711076 0x12ec2a289850bda)) (q (w 0x28ea02bc0570052 0x662040c5370a72 0xbf202bc00900ae 0x2c451f8177093e) (w 0x15e02b83728117 0x15c049c32b002d 0x5cc23b851a80af 0x1a1c36281e10c26)))))) (q (q (q (q (q (w 0x93c0e987050e9e 0xafc4dc842b0852 0x14c08789bb00c6 0x10ec31188c9067a) (w 0x224c41d88a70a8a 0x5c02b8871059a 0x14e014812d0906 0x1ecc31784fb0ae5)) (q (w 0x5c02988c100f6 0xa4096848300ae 0x1ee21d892480a7 0x14e02b801700a6) (w 0x336029800d1041 0x28e438282d31489 0xcec2d8849d0a06 0x208441d87b301ca))) (q (q (w 0xcf45c740d7885e 0x13ec59f88c90df6 0x20ec06b8573099e 0x230443888bb1126) (w 0x120c02b8017019a 0x1ec0298029025a 0x5a2029c01700ae 0x384158407b80ae)) (q (w 0x35e2f88088819b 0x1ec0298057002e 0x14c03d89aa80a7 0x96403b89b880a7) (w 0x261408789bb00c6 0x61c41d86291182 0x14a02bc4bb0bda 0x15c02940778c4a)))) (q (q (q (w 0xe3202bc3730052 0x1ee27584ed095a 0x19fc078895d05c5 0x1ec231811b0546) (w 0x14c014807701b3 0x362014c01700ae 0x2401440578c4a 0x1de0cc80298126)) (q (w 0x2bc09983e707ad 0x22403d811b01c2 0xa40298c6f01ae 0xa44d5801700ee) (w 0xa61b085fe802f 0x1fb200bc009002d 0x5c2ea405389ae 0x1ee00b8c9880ef))) (q (q (w 0x236a049c0ef02e1 0x2be00b88c904fa 0x17bc31282311115 0x5c46d80af002e) (w 0x2be00b80af0ca6 0x113206cc2e90a59 0x36e03b8411002e 0xc7c3fb803d0ff5)) (q (w 0x23744d186b502a6 0xf6077833d0cee 0xb5437d809d08b9 0xd0206ec8831126) (w 0xc3406fc42107ba 0xf409a804f01ba 0x229c03b80db10e2 0x220c07788db059a))))) (q (q (q (q (w 0x5c057883b067a 0x32640778b0681bb 0xcf428b891481c7 0x13c06f40e5960e) (w 0x225c01e830d026a 0x2c1c16685ef191a 0x38c06d8c9901ca 0x1dc06e80af002e)) (q (w 0x9da01ec01711b6 0xe0427740db825a 0x183429984c70de2 0x3762f7887b067a) (w 0x36c06e808d1919 0x1ec04985310412 0x1dc01e80af002e 0x24e00b88da807b))) (q (q (w 0x14e4308403d807a 0x1dc06640db8a76 0x104456840cd807a 0x188206fc43b01bb) (w 0x19fc267849d0bae 0x14c414489170b62 0xcf406f88710bce 0xd3c1af40df8876)) (q (w 0x38e4d1831d051a 0x12b406e802910e1 0x10ec06f88930b62 0xbec1f3836e8053) (w 0x222c07186b70fee 0xa419e85ef0462 0x1dc00b807b019a 0xa6049803d015e)))) (q (q (q (w 0x1be425e85c308b9 0x135433b88dd0042 0x5c01489448043 0x16f40d140178012) (w 0x102014ca6109b6 0x144421786c70c4e 0x81411080d2807b 0x9d412482470372)) (q (w 0x13c0318183021e 0x1d0439b8c310eda 0x22ec3c983d313be 0x10bc01e80d5017a) (w 0x31bc6318c791902 0x144400685f10cea 0x2dc2006c62d005a 0xb440981130c56))) (q (q (w 0x22a01ec12d0c4e 0x266c00886f902ba 0x84513803301da 0xf4c313882309aa) (w 0xf441080d51036 0x203c408862d1026 0x343ed8815047e 0x19c2006c19f005a)) (q (w 0x8c20c8c310202 0x31e463480cf085e 0x14443158627005a 0xb4637862d001a) (w 0x4601686750bea 0x34008819f0111 0x360cf8659005a 0x872008c4bb01f9))))))) (q (q (q (q (q (q (w 0x2bc42ec81b30aae 0x24006403d8476 0x17fa006c02d11b6 0x1de1e683db0806) (w 0xb4319800d0149 0x299c470400d801a 0x293c441407b893a 0x43a045c83b1192)) (q (w 0x7fc0874093836e 0x336122810e815f 0x43a067c273021d 0x6f408740d38496) (w 0x196032810e81bb 0x43a039c23300e5 0x6e4087406b80d6 0x38e138810e81bf))) (q (q (w 0x43a072c26b021d 0x24b408740eb938a 0x3be097810e81db 0x43a078c6d7021d) (w 0x2c3408740fb96da 0x44e11985cc8203 0x43a08bc2330449 0x8cc383411995ce)) (q (w 0x48e11983488243 0x72095c37b021d 0x1fc087401d8466 0x4be11983ce80ff) (w 0x43a099c383021d 0x111c087413f978a 0x126024810e8283 0x7b20a1c451021d)))) (q (q (q (w 0x29bc08741458466 0x52611983a8828f 0x43a053c0a7021d 0xb1c087415382ca) (w 0x326064810e82af 0x43a0acc233037d 0x8cc1cd415b871e 0x4f609e810e82bb)) (q (w 0x43a0afc26f021d 0xb4001410f859e 0xa62dd802882cb 0x5ae00680171365) (w 0x2920b6c00d002d 0x252a0b7c00d002e 0x8c43e3417184b6 0x5c0b787bb0faa))) (q (q (w 0x2a744764173801a 0x5ce0b781730006 0x2520bac16f0005 0x66204ac00d002e) (w 0x5cc04a806b00fa 0x5cc32c81730022 0x5bc0b686328023 0x3400b890482e7)) (q (w 0x5862ea816082ef 0xfc008417b82e6 0x1ac03e417f82f6 0x181c094855e8307) (w 0x240c19e80a9049a 0x1ef43e886250fae 0x4400680170faa 0x5ec0b9832101ba))))) (q (q (q (q (w 0x1ac14d401182fe 0x5cc06e817f0022 0x1eea008c00902f6 0x4a60b7800d002e) (w 0x5c3ea823102e5 0x3400b8b5b001a 0x24c095417b8022 0x3c404f866502a2)) (q (w 0x44046806b01de 0x1ae0b985d502f6 0x24e03584710021 0xcf447d86290aed) (w 0x5ac04985090fae 0x3400b83210f7a 0x5cc03580110c46 0x47c03581730306))) (q (q (w 0x19640b9806b01ba 0x236a008c00900d6 0x17b4046406b82c2 0x5c04a87bb0faa) (w 0x562049c16f001a 0x3be03580110332 0x1db202ec05d00d5 0x19c24e80c7076e)) (q (w 0x224c1038a67009e 0xdcc1ec85ed04b2 0x4400680ef00ba 0x101202ec09300d6) (w 0x41c1ad842d0a9a 0x4408b83e105de 0x2ca008c09300d6 0x64c4f883150096)))) (q (q (q (w 0x4ec40280d1070e 0x2d9404f82870376 0x249424081c3080a 0x188c00683ad14ce) (w 0x3bc008809300d6 0x5d4049401180ba 0x27c56c813a8097 0x158c24d8b6508c2)) (q (w 0x12ec1d68a6701fa 0x24c025806b0022 0x46008804b011a 0x196201fc06b007e) (w 0x232025c06b0bda 0x208401f862900d2 0x1ac0b780110096 0x77c28d40118012))) (q (q (w 0x340b687be807f 0x8ec35484168097 0x19e21d820a80bb 0x8c201bc0371565) (w 0x1f1c25d87d50076 0x4a40068095002e 0x1f443e3842f0272 0x3402580170f86)) (q (w 0x5a4482404b8022 0x12e0b6804b0252 0x12741d1821f030d 0x13c24b849b005e) (w 0x2a7406e807d080a 0x1a602581990022 0x1ae0b780030095 0x2662034c0691525)))))) (q (q (q (q (q (w 0x4740ae87b30646 0x12c034883b0022 0xdcc2ea842f04b2 0x1a400681870bda) (w 0x59c41440698022 0x39c4de407d8022 0x344148c2d00fa 0xbc025408d8022)) (q (w 0x1aa034ca9300d2 0x23c049c069029e 0x2102035c06900d6 0x1d7c15a80510a16) (w 0x140c382869f02e2 0x20fc06a884b013a 0x256008800d104a 0xac204ecb7102a9))) (q (q (w 0xad404680e7008e 0x21c403e8a290afe 0x964008800d1052 0x12c035809501aa) (w 0xefa023c46d00d2 0x4c11b80270396 0x318401a869111fe 0x28a441d87e90bf2)) (q (w 0x96406a8047085e 0x1a4025816f012a 0x4e236854500d6 0xad40ea8c2301e9) (w 0x4441f882500a2 0x4c0174027801a 0x1d456740138096 0x7bc0a482b50f4a)))) (q (q (q (w 0x96428580d5111a 0x1c54361402f911e 0xb7a01ac2590ff6 0xba40d989070ad2) (w 0x2fe40ce85d30d6a 0x1aa023c1ef04b2 0x20b44218093005e 0x3402580690026)) (q (w 0x5d40bb40138022 0x2a017c5d5029e 0x17540a7400b82fa 0x210408a80ca8097) (w 0xba034c2b50016 0x1b7c20a406b81aa 0x1d742198059018e 0x1d612c80111052))) (q (q (w 0x1eec2f68b6b00c1 0x5c009816f0faa 0x26a030c02f001a 0x1ecc08e833b0122) (w 0xbc19085ed1076 0x23c009806104ce 0x186030802f02ea 0x2f4c3e280350315)) (q (w 0x1f0c2f68b6b00ae 0x1eec3e887bd0f7e 0x4c008816f0faa 0x1840068017005e) (w 0x2f9407489bc806b 0x22406a833b1022 0x1c0cc82590f36 0x5bc006880b1012))))) (q (q (q (q (w 0x454013884a80af 0x1d7c219850b1082 0x209441f837300d2 0x18401a8011001a) (w 0x1eca013c013005e 0x2e00582b50116 0x2c5ec80790079 0x3c4cd89790c8a)) (q (w 0x1adc35d88ff120e 0x96446487fb0d6a 0x17b441d8011030e 0x58c24d400b8c4a) (w 0xf60be82a308d2 0x45441a83d300ea 0x44414850b1056 0x2c035406980ae))) (q (q (w 0xbc0308035004e 0xf402b406b8026 0x18401a80270016 0xc7201ec013005e) (w 0x1448381b313de 0x2b8407480590d6a 0x1eb43b3887d0676 0x11c0ca85d2800b)) (q (w 0x2da023c1ef04b2 0xcec3aa87a30866 0x5bc0468005008e 0x44285815d04b2) (w 0x1ac01e802f0a8a 0x15c013800b00d2 0xd4030802f0026 0x16004801300e2)))) (q (q (q (w 0x2e00680171799 0xd9426785730aed 0x1ef43ea87d7067a 0x3400b87c70f7e) (w 0x14314800b0c46 0x4e31480048017 0x1eec3ea85ed011d 0x3400b817702de)) (q (w 0x3841588a4c804f 0x146c1078292806b 0x28fc1ba860505ea 0x93c12989910d6a) (w 0xc7c4de86ad120e 0x7bc31487c7006a 0x1f5400285ed17a6 0x443e187c90f6e))) (q (q (w 0x1ef43df87970676 0x9c0bb800d002e 0x202a005c0090016 0x5e0b7800d0642) (w 0x4f2013c0b1017d 0x474005403581f2 0x3a40ab403d8baa 0x1e6c253833b09ae)) (q (w 0x204c41088110ef2 0xd40a380dd1012 0x140b7806506fa 0x1b5200bc0170016) (w 0x28f42bc85b708a6 0x50c08c8565060e 0x140408784050362 0x374002801102a6)))))))) (q (q (q (q (q (q (w 0x43c57c8b08806b 0x28f42808405092e 0x5d406e80350976 0x2c006803d002e) (w 0x121200bc0050baa 0x20ec44187b30052 0x440ae80050bda 0x5e005803d002e)) (q (w 0x5a014c1ef1841 0x5e00480050c52 0x2da01ac2b50015 0x5c285403d84ae) (w 0x23c017400b8016 0x28a023c173002e 0x308c26a833f07a6 0x210c42088530ebe))) (q (q (w 0x188c008800d107e 0xd4002802f002e 0x28202bc0470016 0x20a44388873067a) (w 0x13545f640598022 0x20d441e875d07a6 0x2e0401e40619056 0xf644288bd0ede)) (q (w 0xa648580290ec5 0xd9444182410ed9 0x18401e833d0052 0x2232014c01100b2) (w 0x218c44a876517c6 0x15c06a8029105a 0x188c0088035008e 0x2c002802f002e)))) (q (q (q (w 0xd600b808e8053 0x20fc42080510145 0x5c008800d104a 0x5e00b80d4807b) (w 0x11e41d83651079 0x22142e38c9f00a5 0x2440a240518f6a 0x11c02883651106)) (q (w 0xf400b858d00b2 0xa40558649006a 0x340b986230016 0x4c002802f0022) (w 0x2e18b80058012 0x122006c10d0009 0x460028acb0296 0x12009c3550009))) (q (q (w 0x2bc002401783fa 0xbe15280048053 0x1201ac1090009 0x414002403d8206) (w 0x1261a88004808f 0x12028c0ff0009 0xcc40024053865a 0x166197800480af)) (q (w 0x3da030c3330009 0xe4002400b8016 0x19614f80048073 0x12034c3290009) (w 0x2b24002406b943a 0x1e6321800480eb 0x1203ec59b0009 0x1ffc002408b81da))))) (q (q (q (q (w 0x2464be8004811b 0x12049c5a50009 0x16cc00240958522 0x2862da80048137) (w 0x12051c5c10009 0x44c00240ab8202 0x2c62e88004815f 0x12059c27f0009)) (q (w 0x11bc00240b79352 0x31e30a8004817f 0x12065c1210009 0x1fc00240d18c8e) (w 0x39e53d800480ff 0x12074c12f0009 0x23f400240318062 0x96012800481db))) (q (q (w 0x12077c1410009 0x1254002406d80da 0x3d62df800481e3 0x1207bc2230009) (w 0xd3400240f98772 0x29e053800481ff 0x12080c6170009 0x32400241038b22)) (q (w 0x13602680048193 0x1200dc01b0009 0x42c008400583ea 0x20604088648023) (w 0x106a025c04b11b5 0x288440741058d0a 0x1c40d879b1046 0x41402941079022)))) (q (q (q (w 0x3f402541058a5e 0x98a07ec07f0976 0x299c4ed84690bc2 0x1fc31380f901f6) (w 0x186c04140f581ea 0x12c02c80f50c5e 0x11a4254819a81eb 0x16407a862514ce)) (q (w 0x3d601c804b01fa 0x318c33a80751721 0x17c406b8c7918d2 0x3ec008855f014e) (w 0x10041fb85110046 0x3e4073862d06fe 0x16419a807f0c4e 0x318c26b87288023))) (q (q (w 0x26b45be86750ce2 0x112c20d84570a56 0x18bc002861b07ee 0x664008805900fe) (w 0x160f3803901ea 0x13642f187e904c9 0x273c30885f105d6 0xdd41bb810701b6)) (q (w 0x196c47786f10e8a 0xf4c2ba871d0e36 0x19d4338858918c6 0x26ac63c8c6916fa) (w 0x1fc36e80050c4a 0x6640088059066a 0x240f3803901ea 0x664017400580c2)))))) (q (q (q (q (q (w 0x110c2254005800a 0x40c017846914ce 0x1402581990c46 0x1d616480828023) (w 0xc3c2db808503c9 0x1a141ce8521084a 0x33c03784690896 0x1d40d8815b0aca)) (q (w 0x1402586230c56 0xa40cc80590072 0x160cc802f0022 0x664002802f00c1) (w 0x460258ab7000b 0x122a017c0350009 0x2df433a8c6307a6 0x126c24e83a3135a))) (q (q (w 0x14006809f092e 0x66431280110052 0xc4c6314059805e 0x1d66348b7d0cea) (w 0x17f41fb852b0dba 0x1a40068035017e 0x6640088029000a 0x1a405f405980b2)) (q (w 0x26b203fc199000a 0x2df433a8c63140e 0x2640a3804f0dba 0x15344ae84b70352) (w 0x125c24d84890bc2 0x27c04b807d13d2 0x1a403f83f70bfa 0x18ac0088029000a)))) (q (q (q (w 0x66402c86230c52 0x13da017c02f0096 0x24017404f89aa 0x16604f849a805f) (w 0x57c07f80310361 0x153402c40318096 0x66401780cd0bfa 0x31e202cc0050096)) (q (w 0x106c009852b00ea 0x6c414e806b00a6 0x1441fb80e301ca 0x4401780590dba) (w 0x6640268005006a 0x3ac03c40138096 0xa2c06980df0362 0x4c037803100b2))) (q (q (w 0xbc0cc804b0022 0x1ac04f844a8023 0x16401581b1053a 0x66402580110266) (w 0x29a002c005005e 0xec25d808b0bda 0x1994025800501ba 0x46025800501ba)) (q (w 0x12ec51e809505cd 0x4406e80290072 0x113a009c04b000a 0x3bc015813f0156) (w 0x4406e8013019a 0x14047804b000a 0x172002c0c90096 0x1ad42ab88ff001e))))) (q (q (q (q (w 0x4612c8937077e 0x4e093812300ad 0x8f2014c063030d 0xe24251402b8172) (w 0x4417480b6805f 0xb4031842f06e6 0x6645498005030e 0x5c0d8401187b2)) (q (w 0xb9c03080910376 0xb41b9403185c2 0x16c05b40358332 0xa41fa4039811a) (w 0x1c405b81b305d2 0x440028035011a 0x462ea8bcd0332 0x93c12980c30965))) (q (q (w 0x1ad437c8029804e 0x6d40f8823c806b 0xee05d86910402 0xacc34581b50055) (w 0xbcc0bc402b84a6 0x9c38288ef0056 0x305c05d82530076 0x23fc031803511ba)) (q (w 0xae45064027806a 0x2cc64387b3055a 0x1e4c02f80f11742 0x95c129803517b2) (w 0xb41b982cd049e 0x17b446488a70fd2 0x1ad433b89790c46 0x72405a402b91ba)))) (q (q (w 0x8ec01dc2af068a 0x1be4015837906ee 0x19ec46e81a10d6a 0x1fa40168373059a) (w 0x188c2f688c9114e 0xc603280308057 0x18c015813501c2 0xae2f68893000a)) (q (w 0xf441e982db1105 0x1ecc24c83a30086 0xae417e8a0d093a 0x1ad445387e9041e) (w 0x18c09b88dd0df2 0x87 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12215115830),(2,46),(3,123707273224246),(4,33),(5,1270064574820999178),(6,16107061360),(7,3383631),(8,1080977170870722592),(9,579422436242333207234568396847),(10,121510666289266),(11,15772000427),(13,138550747037810),(14,126457663119407),(15,2892111),(16,10588994101595125055514),(17,15705055338),(18,12281856078),(19,93545879718851571368623392239188739727705545252266009),(20,3925366737142264389427441521246598391790829593),(21,4888642616122247749212305895981087),(22,1581239),(23,4381309993554315638976456754987022),(24,129208119910554),(25,264946977058585738679398121486),(26,560806111901621871709627116021657440092185),(27,18777536193268218797498059050755293215),(28,6751801091344908419086),(29,32154429981206925804014531940695825566429167763488),(30,14698127515),(31,4237620726065064683823065261805323755931107360),(32,1135030266030391389),(33,82282962021735873366865438007475885636130376419525868430496563222),(34,596753294007457792766359249038),(35,1302683),(36,12953559197),(39,15200680120022513418272),(40,1286299),(42,1072086299564918101250582765585),(50,1499315),(51,542252195762256630592366174222),(54,12282183794),(57,113260302032943),(59,1040451924339040370),(61,1008920126185848921),(64,1657437920154132577),(67,166029410197518),(68,120408737988662),(73,1135031363327942770),(77,103366375325810),(78,4868288391182880671931786162724896),(80,101167352037490),(81,1058449278807416946),(82,450590),(84,309521583996838996413585424416),(87,134156122996783),(88,14765744242),(91,1507511),(98,279798327561762288056119066655),(99,103366375219314),(101,128654807089199),(104,100616723710066),(106,15772475506),(107,120408738046066),(108,12281856057),(116,128657558978607),(118,1802459),(121,126458871070816),(123,100616924930162),(128,1139539910623338610),(130,1135031362858074226),(136,19647110820264355939139598),(138,1058472921126355058),(141,120960977158258),(152,127007553347786),(166,37783211994024354503131168),(172,8671010159969080066095),(178,12953313334),(180,15503646834),(195,13825368142),(204,1491059),(208,3481903),(210,1302583),(215,14564294809),(226,12322785372643577421855),(232,1085494518622142578),(240,14942425704640249831496),(257,37782879903088132489469969),(262,4462667441652123926058495919726737),(266,3166841946426044148029137236295895989476368410),(267,279803768576604373966018437152),(268,34155069282441135797829663),(331,1135036314217275506),(336,1288114707726852110),(337,12282388594),(342,114859759342597481028821024),(344,14698102898),(351,542281209391555010140188172302),(352,129207717552242),(364,23878683261842879380979743),(366,128107802738802),(380,1085484072322023622),(383,8855270421928506237040),(397,1035951072483926080),(403,1008911880251703329),(405,15503941839),(428,14295441522),(434,37783396411922745173442592),(441,12885844032),(452,1589889421086941198),(453,138553901629564),(457,105565331324985),(472,132505379938449),(491,1013393482733314071),(492,16107069552),(497,7969407821041325654030),(507,1277980),(538,711652310518538270),(541,14698569842),(542,792352958149339777467081490464),(558,12987070831177367224352),(559,14295916658),(565,19647110820264355939172366),(579,19647073926784454924361742),(583,12322780866295170981919),(593,106390084321065885076414496),(605,15705333875),(633,15503843343),(643,128657558790258),(648,15033966688),(652,19647258394216945615552526),(657,127008694198414),(662,12349530226),(664,15705358563),(676,120411020378226),(680,1769586),(686,122105197422654854925770786),(688,13282196222757367775272),(689,132506655146185),(703,1080987069696835665),(706,927828394320977935),(721,23878056036510077672480790),(743,1135031363193684082),(746,1884275),(772,123159866613912),(780,43221496380180544797007894),(783,109412398870107956041179215),(784,37783211944482009621430304),(798,123707943944256),(802,3481969),(808,13024266107226715193376),(812,15503843442),(814,1139516269445447713),(817,3318039),(818,12282282098),(821,3318043),(822,1491103),(823,3416349),(826,13825917006),(841,3481935),(847,3547439),(878,12215107614),(880,126457663111246),(894,29319845736440270149992480),(895,2398328957001978265617),(907,3416427),(908,279803768724178321057532600345),(912,126458468417626),(919,3383667),(932,8634058125577939419334),(965,126456052252696),(1024,1558357084788719707),(1128,15237573604870793191453),(1133,1884342),(1134,3383583),(1149,37783211921949166198521888),(1154,15436333086),(1164,12282380345),(1170,15503868111),(1179,11806425149669892284448),(1186,15436611648),(1200,128657491878089),(1204,10551974489564368805902),(1212,3416445),(1213,14508844000472858901004302),(1224,3514721),(1229,3383643),(1237,12886392896),(1238,15033876576),(1267,8634116677870720508108),(1283,32342344752912628957028366),(1286,11806479192865420607517),(1300,36574175444396339576037408),(1303,111225787599529900205940815),(1304,15436538010),(1310,1085494518957400233),(1331,15503917263),(1342,59845407153655643204304928),(1352,34155991687204313848217632),(1378,139098825031710),(1403,12987070831177165439005),(1416,9334980348379897929792),(1426,12322906976431257542670),(1441,8855364983771751915550),(1448,9298140884736309698590),(1464,8855364996965891448886),(1467,7600878300365559554063),(1470,15704965226),(1473,128658296979562),(1488,98967590600824),(1496,124806650757288),(1510,10604142622),(1516,9664618512),(1539,111234162421339913628229664),(1547,10551893420373096783894),(1557,309517351944682983435171766286),(1560,12215091228),(1579,1884353),(1585,14631223386),(1588,16912924796),(1596,16107618416),(1603,1134992876058189917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574500 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x321c02080730089 0x10c15382ad1742 0x19dc4bc88c91126 0x18c09b88dd0d6a) (w 0x220a021c793000a 0x86010804581d2 0x9c5ec804301c2 0xb34127825704a6)) (q (w 0x1fa401683730a8a 0x188c4648893114e 0x158c51e85ed1176 0x664008802b0976) (w 0x10e0028063026e 0x168c28c803b0221 0x4dc46e86f90086 0xdcc0028063059a))) (q (q (w 0x224c45387e9005a 0x4431185ed1192 0x1394005403b8332 0x1274027400b89aa) (w 0xf4c24783e3001e 0x2c022804380c6 0x19ac06080010032 0x1514013855d0cc6)) (q (w 0x22ec45387e91192 0x102000c005059a 0x123a005c4cf01da 0xe8c11e85c50ade) (w 0x125c24c81b308ae 0x1a7c007872f05ca 0x1d1417482a9093a 0x184c47d86210e9e)))) (q (q (q (w 0x42ee83430016 0x2324449800500c6 0x8409a40019176 0x224c00280630002) (w 0xac01d80391192 0x188c01685ed06e6 0x1403181990022 0x17540c380110c52)) (q (w 0x96401c4001979a 0xb400283d906e6 0x2e00084f30332 0x1752007c0650195) (w 0x1174464400b8016 0x4c2008c8931106 0x266c5ec84491002 0x10438286f900aa))) (q (q (w 0xb41b986230022 0x12741d688a70fd2 0x18a42f6888314ce 0x2c0cc80050656) (w 0xb418d40018002 0x2f3400085d48017 0xc451840018012 0x6607480048023)) (q (w 0x6640028011001d 0x236a000c001008e 0x32007c00101aa 0x406a40118c46) (w 0x1f1c21a82168043 0x79c07080d08057 0xac03180c508d6 0x1412c8001004a))))) (q (q (q (q (w 0x2514006800101b2 0x1b2018c001064e 0x18c000813501c2 0xe60008025000a) (w 0x188c01086250061 0xa44114031801e 0xa640a88130ef2 0x3cc3c588970069)) (q (w 0x21c01485f70716 0x23740d086b50df2 0x18c0888c170cf6 0x1c506879a8053) (w 0x234435a403b9046 0x414b40418f36 0xc40078945008b 0x8f40d986648097))) (q (q (w 0xdd419a809b03ce 0x68435a80b705d2 0x18c01c867b11ba 0x1360028001004a) (w 0x134027c0451209 0xc400783270096 0xba449b800c809b 0xe446e86b5016e)) (q (w 0x12c0278001000a 0x3c02686290062 0x152442040318012 0x147c59283a3093a) (w 0x12e0008005038a 0x1410c809d1359 0x188c33a8001001a 0x25a2026c9ab064e)))) (q (q (q (w 0x1e4c3f4803511ba 0x18c2f882d9114e 0x129c328845c806b 0x22441080271022) (w 0xd43ed88150ef2 0xe4c4d68b7d18d2 0x19d42a280050002 0x1344d583270062)) (q (w 0xbb405e8028804f 0xd622b86fc8053 0xf8c1d1849d14f9 0x1c8426a83d30086) (w 0x3cc3c580290112 0x140318b830716 0xc402686e10002 0x1b7401389ab064e))) (q (q (w 0xa6314800c804f 0xa2021c625004d 0xa600080050432 0x1c4088c2b0f35) (w 0x206c411804d8112 0x400280630052 0xc402189ab0cea 0x9e36e8009004e)) (q (w 0xa648c802b1589 0x140318b110095 0x19ec3498001004a 0x212c01c88dd0df2) (w 0x9c018802b9086 0x6cc0504043864e 0x96449b823b05d2 0x42025c001000a)))))) (q (q (q (q (q (w 0x10c02580118002 0x19ec46e81a10d6a 0x94002803900c6 0x10e1938001004e) (w 0x9415180290009 0x1efc1938001004e 0x40b440298086 0x10c29885ce8087)) (q (w 0xa415180310087 0x412014c0270002 0x187c2ba852b03ce 0x210431e83d30b12) (w 0x212c312801b0032 0xa400080250546 0x2401c86770e2e 0x13e3df8031004e))) (q (q (w 0x23740d086b50095 0x1401c80630cf6 0x1e5a025c001004a 0x14e19a8347018e) (w 0x6c2c487d50152 0x96402587cf0c4a 0x24314800d009e 0xc40138001000a)) (q (w 0xc0d280278052 0x740024029804e 0x32a00ec0290042 0xa8c0138005008e) (w 0x7600e80010052 0x94002815911b5 0x9e00e80010822 0xa620880251355)))) (q (q (q (w 0x109c26780b10e91 0x1af44c8851f0a36 0x18240148937135a 0x12741d68005001a) (w 0x1044012839314ce 0x1894018c001003a 0x9446d4027804e 0x9c000801d0822)) (q (w 0x72013c65d0c46 0x148a014c0010052 0x3401882590c32 0x940ac80290726) (w 0x7400280010822 0x279c31486088063 0x17c43b6804f8892 0x13c3ad405594ce))) (q (q (w 0xe4c37f803100aa 0x299c00281590052 0xcac0008411004a 0x1c0204031803a) (w 0x117c25b83d70076 0xc4492896108ae 0x564533832b18c6 0xe4c013800518d2)) (q (w 0x40148411004a 0x104401286dd003a 0x9446d8001003a 0x24000801d0822) (w 0x1044012866c800f 0x1e00e80070002 0x315c003401d8c4e 0x18b400340278042))))) (q (q (q (q (w 0x1c4412a85608053 0x28bc60381e10b5a 0x191438c8081085e 0x305c46e86f90cf6) (w 0x1e0a018c589017a 0x12741c484a300ce 0x18c3ba8001006e 0x204201dc42f000a)) (q (w 0xdc044849d005e 0x1f6c0008005085e 0x31a42f88030805f 0xea018c02d0a22) (w 0xc43ca87850b12 0x43158545001a 0x7400280070046 0x1c0168675004e))) (q (q (w 0x13440940298052 0x206c40e8589005e 0xa45bb880f1046 0x14013801d005a) (w 0x4003862b0a8a 0x236c003802d0dba 0x2ba00ec007005a 0x318c2c4814d0bae)) (q (w 0x1444634832b18f2 0x18ac313802d000a 0x84011854500f6 0x1c000801d0c5a) (w 0x76003802d11b6 0xc00e4027834a 0x240138007005a 0x25ec16881108007)))) (q (q (q (w 0x760258944800f 0xc00082ff0a59 0x14b41748a90804f 0x1f545a182590ab2) (w 0x743df87c70f9a 0x10440808021004e 0x14000800f004a 0x10f4005401d8c5e)) (q (w 0x2ec407b80170b2a 0xba418383010126 0xe446e86b5016e 0x431180450006) (w 0x114482800f003a 0x2e00e800f0c46 0x7600580010581 0x1542013c6250015))) (q (q (w 0x45446d40298002 0x2e0058001003a 0x28c117843d1289 0x24c5d880f7002e) (w 0x2dc17483070602 0xc01c88dd0d6a 0x11448280450002 0x2e004800b004e)) (q (w 0x19d42798487000d 0x26ac63c821904b2 0x432c4007800a 0x20745148b71002f) (w 0x1c40588131042 0x763118007800a 0xfa013c2a10561 0x46c2db84cf0b0e))))))) (q (q (q (q (q (w 0x1be433b897905ba 0x854506402f91ba 0x30c4643834715ee 0x1be401780e1007a) (w 0x19dc46e866f0d6a 0x35c3f488a718d2 0x10ac0138427049a 0xb6403182bf0852)) (q (w 0x144d589ad0cea 0x421d8007003a 0x299c03b81ae804f 0x2240018001004e) (w 0x8340d740278002 0x3841ac83e30762 0xcc12687b30eda 0xb641e98a070406))) (q (q (w 0xc000800500c6 0x2492017c4d50be2 0x12ac17c83d1006a 0x19d453383ad093a) (w 0x318c63484d5005e 0x7444d589ad16fa 0x9c00380010006 0x492017c00b003a)) (q (w 0x1d6c0708181015a 0x2ddc40782030066 0x5c26a8003000a 0x1e6c408800103a2) (w 0x13541b28335068e 0x206c41088231022 0x9c017880b1026 0x236c0058007003a)))) (q (q (q (w 0x104401540078dba 0x4200ec001004a 0x2c003801d0096 0x7600085068023) (w 0x4400082a30085 0x28a2008c0070016 0x1f5431187d11686 0x1400080250822)) (q (w 0x2d440298364804b 0x1f5400e80250036 0x1c00887bf0f8e 0x1e004800b0002) (w 0x1c00184af0051 0x1b2005c66d000f 0x4003800b008e 0x62005c627000f))) (q (q (w 0x1c01688db0042 0x1c016800e8023 0x19d46158c62801f 0x18c33a401998d2) (w 0x8c002802d0032 0x44005800f000e 0x1c01686dd07ee 0x63400980048033)) (q (w 0x14400380490006 0x440078001002a 0x2c92001c0090032 0x19d463184a3003e) (w 0x4006851118d2 0x8c008800b005a 0x142c28007001e 0x1c31580030afe))))) (q (w 0x2940b240018012 0x5c0008007025a 0x18b4003802d11b6 0xe) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h69 h73 h75 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574500 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4030,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1070 u69 69) u81 81),(R u98 Z1938 98),(R u59 Z3079 59)⟩,⟨⟨Z380,Z4130,Z380,Z380⟩,Z1225,(R u98 Z2145 98),Z3488⟩,⟨(R u73 Z651 73),Z1423,Z2371,Z3762⟩,⟨Z814,(R u128 Z1650 128),(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z147,(R Z4048 u124 124),Z147,Z147⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R Z3228 u125 125)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z4146,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1274,Z2236,Z3553⟩,⟨Z718,(R Z1472 u61 61),(R Z2461 u64 64),Z3823⟩,⟨(R u18 Z896 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2804,Z3949⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4069,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1161,Z2042,Z3327⟩,⟨⟨(R (R Z536 u9 9) u43 43),(R Z4163 u124 124),(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1510,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1826 98),(R u59 Z2926 59),Z3967⟩⟩,⟨⟨⟨Z318,Z4104,Z318,Z318⟩,Z1198,(R u107 (R u73 Z2094 73) 107),Z3427⟩,⟨Z618,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2343,Z3697⟩,⟨Z792,Z1542,Z2671,Z3906⟩,⟨(R u82 Z1011 82),Z1892,Z2978,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4034,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u98 Z1948 98),Z3091⟩,⟨⟨Z392,Z4134,Z392,Z392⟩,Z1230,(R u98 Z2157 98),Z3496⟩,⟨(R u73 Z663 73),Z1432,Z2377,Z3767⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),Z2755,Z3933⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,(R u82 Z1114 82),Z2013,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z4150 u124 124),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R u18 Z1290 18),(R u107 Z2250 107),Z3591⟩,⟨Z722,Z1481,(R Z2483 u111 111),Z3830⟩,⟨(R u82 Z907 82),Z1778,(R (R Z2880 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z289,Z4073,Z289,Z289⟩,(R (R Z1180 u95 95) u119 119),Z2047,Z3337⟩,⟨⟨Z604,(R Z4167 u124 124),Z604,Z604⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z780,Z1519,Z2623,Z3875⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),Z2947,Z3973⟩⟩,⟨⟨⟨Z336,Z4108,Z336,Z336⟩,Z1202,(R u107 (R u73 Z2106 73) 107),Z3445⟩,⟨Z628,Z1394,Z2354,Z3710⟩,⟨Z796,Z1552,(R Z2697 u124 124),Z3914⟩,⟨Z1025,(R (R Z1904 u69 69) u97 97),(R Z3012 u124 124),(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4040,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z1958,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,(R Z1259 u9 9),Z2166,Z3506⟩,⟨Z689,(R Z1444 u124 124),Z2435,Z3799⟩,⟨Z827,(R u34 Z1720 34),Z2779,Z3937⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4058,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1126,Z2020,Z3317⟩,⟨⟨(R u73 Z489 73),Z4155,(R u73 Z489 73),(R u73 Z489 73)⟩,(R u18 Z1302 18),(R u107 Z2258 107),Z3602⟩,⟨(R Z746 u47 47),(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3848⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1799,(R u128 Z2900 128),Z3958⟩⟩,⟨⟨⟨Z305,(R Z4077 u124 124),Z305,Z305⟩,Z1186,Z2056,Z3372⟩,⟨Z610,(R u59 Z1350 59),Z2330,Z3651⟩,⟨Z784,Z1529,(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨(R u82 Z997 82),Z1852,(R (R Z2961 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4112 u124 124),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1214,(R u34 Z2125 34),Z3456⟩,⟨Z638,Z1404,Z2359,Z3739⟩,⟨Z806,(R Z1627 u31 31),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨Z1039,(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1093 18),(R (R Z1984 u47 47) u55 55),(R u128 Z3215 128)⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z4142,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u73 Z1267 73),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3538⟩,⟨Z703,Z1455,(R Z2457 u47 47),Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2788,Z3943⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1153 u31 31) u55 55),Z2031,Z3322⟩,⟨⟨(R Z511 u66 66),Z4159,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1308 18),Z2276,Z3616⟩,⟨(R (R Z772 u75 75) u111 111),Z1502,(R u34 (R u18 Z2560 18) 34),Z3856⟩,⟨Z950,(R u34 Z1810 34),Z2912,Z3963⟩⟩,⟨⟨⟨Z310,Z4091,Z310,Z310⟩,Z1191,Z2070,Z3415⟩,⟨(R Z614 u75 75),(R u59 Z1361 59),Z2335,Z3682⟩,⟨Z788,Z1535,Z2652,Z3900⟩,⟨(R u82 Z1007 82),Z1877,Z2966,Z3981⟩⟩,⟨⟨⟨Z365,Z4126,Z365,Z365⟩,Z1218,(R u34 Z2132 34),Z3463⟩,⟨(R u73 Z645 73),Z1412,Z2364,Z3758⟩,⟨Z810,(R (R Z1631 u31 31) u64 64),Z2733,Z3923⟩,⟨Z1051,Z1925,(R u59 (R Z3042 u43 43) 59),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4031,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1072 u69 69) u81 81),(R u98 Z1942 98),(R u59 Z3080 59)⟩,⟨⟨Z385,(R Z4131 u124 124),Z385,Z385⟩,Z1226,(R u98 Z2148 98),Z3489⟩,⟨Z654,Z1425,Z2374,Z3763⟩,⟨Z815,(R u128 Z1651 128),(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z148,Z4049,Z148,Z148⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R (R u73 Z455 73) u75 75),Z4147,(R (R u73 Z455 73) u75 75),(R (R u73 Z455 73) u75 75)⟩,(R u73 Z1277 73),Z2240,Z3560⟩,⟨Z719,(R (R Z1473 u31 31) u61 61),(R u128 Z2473 128),Z3826⟩,⟨(R u18 Z898 18),Z1746,Z2805,Z3951⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4070,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1167,Z2043,Z3328⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,(R u82 Z1328 82),Z2307,Z3632⟩,⟨Z777,Z1513,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1827 98),(R u59 Z2928 59),Z3969⟩⟩,⟨⟨⟨Z320,Z4105,Z320,Z320⟩,Z1199,Z2096,Z3428⟩,⟨Z620,(R (R Z1391 u75 75) u123 123),Z2344,Z3703⟩,⟨Z793,Z1545,Z2679,Z3908⟩,⟨(R u82 Z1012 82),(R (R Z1900 u69 69) u97 97),Z2989,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1077 18),(R u98 Z1949 98),(R Z3097 u64 64)⟩,⟨⟨Z398,Z4135,Z398,Z398⟩,Z1234,(R u98 Z2158 98),Z3498⟩,⟨Z671,Z1437,Z2378,Z3773⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),Z2767,Z3934⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4055,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1115 82),Z2016,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4152,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u18 Z1293 18),(R u107 Z2253 107),Z3594⟩,⟨Z723,(R Z1494 u95 95),Z2488,Z3831⟩,⟨(R u82 Z909 82),(R u107 Z1780 107),(R (R Z2881 u55 55) u64 64),Z3955⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4074,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2052,Z3339⟩,⟨Z605,Z1337,(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z781,Z1525,Z2630,Z3877⟩,⟨(R u18 Z974 18),(R u98 Z1838 98),Z2958,Z3974⟩⟩,⟨⟨⟨Z346,Z4109,Z346,Z346⟩,Z1211,(R u73 Z2109 73),Z3447⟩,⟨Z632,Z1395,Z2356,Z3733⟩,⟨Z797,Z1606,(R Z2699 u124 124),Z3915⟩,⟨Z1027,(R u34 Z1906 34),(R Z3017 u124 124),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R (R Z1979 u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z404,(R Z4139 u124 124),Z404,Z404⟩,Z1262,(R u107 Z2198 107),Z3517⟩,⟨Z694,(R Z1445 u124 124),Z2446,Z3800⟩,⟨Z829,(R u34 Z1723 34),Z2782,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2021,Z3318⟩,⟨⟨(R u73 Z491 73),(R Z4156 u124 124),(R u73 Z491 73),(R u73 Z491 73)⟩,(R u18 Z1303 18),Z2262,Z3613⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨Z917,(R u34 Z1801 34),(R u128 Z2903 128),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z307,Z4078,Z307,Z307⟩,Z1187,Z2059,Z3375⟩,⟨Z611,(R u59 Z1351 59),Z2331,Z3661⟩,⟨Z785,Z1532,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u82 Z998 82),Z1866,(R Z2962 u123 123),Z3978⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4113,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1215,(R u34 Z2126 34),Z3458⟩,⟨(R Z639 u9 9),Z1406,Z2361,Z3741⟩,⟨Z807,(R (R Z1628 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3919⟩,⟨Z1043,(R u34 Z1922 34),(R u63 (R u59 Z3029 59) 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),Z1988,(R u128 Z3216 128)⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4143,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1268,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3540⟩,⟨Z707,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2795,Z3944⟩⟩,⟨⟨⟨Z247,(R Z4063 u124 124),Z247,Z247⟩,(R (R Z1154 u31 31) u55 55),Z2039,Z3323⟩,⟨⟨Z517,(R Z4160 u124 124),Z517,Z517⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1503,(R u34 (R u18 Z2561 18) 34),Z3857⟩,⟨Z952,(R u34 Z1811 34),(R u59 Z2915 59),Z3964⟩⟩,⟨⟨⟨Z314,Z4095,Z314,Z314⟩,Z1192,(R (R Z2088 u9 9) u43 43),Z3417⟩,⟨(R Z615 u75 75),Z1369,Z2339,Z3684⟩,⟨Z789,Z1536,Z2664,Z3901⟩,⟨(R u82 Z1008 82),Z1880,Z2971,Z3983⟩⟩,⟨⟨⟨Z366,Z4127,Z366,Z366⟩,Z1222,(R u34 Z2135 34),Z3464⟩,⟨Z647,Z1413,Z2365,Z3759⟩,⟨Z811,(R Z1632 u64 64),Z2736,Z3924⟩,⟨Z1053,(R u98 Z1932 98),(R u59 Z3073 59),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4032 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1074 u69 69) u81 81),(R u98 Z1943 98),(R u59 Z3081 59)⟩,⟨⟨Z386,Z4132,Z386,Z386⟩,Z1227,(R u98 Z2151 98),Z3493⟩,⟨(R u73 Z656 73),Z1426,Z2375,Z3764⟩,⟨Z816,(R Z1653 u95 95),(R (R Z2752 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4050,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R u73 Z1280 73),Z2241,Z3582⟩,⟨Z720,Z1478,(R u128 Z2478 128),Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1770 u43 43),Z2859,Z3952⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2044,Z3331⟩,⟨⟨Z581,(R Z4165 u124 124),Z581,Z581⟩,(R u82 Z1329 82),Z2311,Z3633⟩,⟨Z778,Z1515,Z2594,Z3873⟩,⟨Z970,(R u98 Z1828 98),(R Z2937 u61 61),Z3971⟩⟩,⟨⟨⟨Z334,Z4106,Z334,Z334⟩,Z1200,(R u107 Z2102 107),Z3439⟩,⟨Z621,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2345,Z3704⟩,⟨Z794,Z1546,Z2680,Z3909⟩,⟨Z1021,(R (R Z1901 u69 69) u97 97),Z2997,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),(R u98 Z1950 98),Z3177⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,Z1235,(R u98 Z2160 98),Z3500⟩,⟨Z676,(R Z1442 u124 124),Z2379,Z3774⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),Z2768,Z3935⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4056,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1119 82),Z2017,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u73 Z486 73),Z4153,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u18 Z1296 18),(R u107 Z2254 107),Z3595⟩,⟨Z724,(R (R Z1495 u95 95) u125 125),Z2512,Z3832⟩,⟨(R u82 Z910 82),(R u107 Z1789 107),(R (R Z2883 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4075,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1182,Z2053,Z3341⟩,⟨Z606,Z1341,(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z782,Z1527,Z2636,Z3878⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4110,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1212,Z2117,Z3451⟩,⟨Z633,Z1400,Z2357,Z3735⟩,⟨Z804,Z1617,Z2700,(R Z3916 u124 124)⟩,⟨Z1032,(R u34 Z1912 34),(R u63 (R u59 Z3019 59) 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),(R (R Z1982 u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,(R u73 Z1264 73),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3524⟩,⟨Z695,(R Z1446 u124 124),Z2448,Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1724 34),Z2783,Z3939⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2025,Z3319⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,(R u18 Z1305 18),Z2267,Z3614⟩,⟨(R (R Z748 u31 31) u47 47),Z1500,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z941,(R u34 Z1802 34),Z2904,Z3960⟩⟩,⟨⟨⟨Z308,Z4079,Z308,Z308⟩,Z1189,Z2063,Z3399⟩,⟨(R Z612 u75 75),(R u59 Z1356 59),Z2332,Z3670⟩,⟨Z786,Z1533,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u82 Z999 82),Z1874,(R (R Z2964 u123 123) u125 125),(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z353,Z4124,Z353,Z353⟩,Z1216,(R u34 Z2128 34),Z3460⟩,⟨(R Z640 u9 9),Z1407,Z2362,Z3745⟩,⟨Z808,(R (R Z1629 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨Z1044,(R u34 Z1923 34),(R u63 (R u59 Z3031 59) 63),Z4024⟩⟩⟩,⟨⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R u18 Z1095 18),Z1997,(R u128 Z3217 128)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4144,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u73 Z1271 73),Z2223,Z3542⟩,⟨Z709,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3809⟩,⟨(R u18 Z891 18),(R u98 Z1739 98),Z2800,Z3945⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,(R (R Z1155 u31 31) u55 55),Z2040,Z3324⟩,⟨⟨Z518,Z4161,Z518,Z518⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨(R (R Z774 u95 95) u111 111),Z1504,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z961,(R u34 Z1813 34),(R u59 Z2916 59),Z3965⟩⟩,⟨⟨⟨Z315,Z4097,Z315,Z315⟩,Z1196,(R u107 Z2091 107),Z3422⟩,⟨(R Z616 u75 75),(R (R Z1388 u75 75) u95 95),Z2341,Z3686⟩,⟨Z790,Z1538,Z2665,Z3902⟩,⟨(R u82 Z1009 82),Z1881,Z2972,Z3985⟩⟩,⟨⟨⟨Z377,Z4128,Z377,Z377⟩,Z1223,(R u34 Z2137 34),Z3465⟩,⟨Z648,Z1418,Z2368,Z3760⟩,⟨Z812,(R u128 Z1645 128),Z2745,Z3925⟩,⟨Z1058,(R u98 Z1936 98),(R u59 Z3074 59),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4033,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1075 u69 69) u81 81),(R u98 Z1944 98),Z3085⟩,⟨⟨Z391,Z4133,Z391,Z391⟩,Z1228,(R u98 Z2154 98),Z3495⟩,⟨(R u73 Z657 73),Z1428,Z2376,Z3765⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),Z2753,Z3932⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,(R u82 Z1113 82),Z2011,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4149 u124 124),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z1288,Z2242,Z3589⟩,⟨Z721,Z1479,(R u128 Z2480 128),Z3829⟩,⟨(R u82 Z906 82),(R u107 Z1777 107),Z2878,Z3953⟩⟩,⟨⟨⟨Z288,Z4072,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2046,Z3335⟩,⟨⟨Z591,Z4166,Z591,Z591⟩,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z779,Z1516,(R u59 Z2614 59),Z3874⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),Z2946,Z3972⟩⟩,⟨⟨⟨Z335,Z4107,Z335,Z335⟩,Z1201,(R u107 (R u73 Z2103 73) 107),Z3441⟩,⟨Z622,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2351,Z3706⟩,⟨Z795,Z1548,Z2683,Z3913⟩,⟨Z1023,(R (R Z1903 u69 69) u97 97),Z2998,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4038,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1082 18),Z1955,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,Z1242,(R u98 Z2161 98),Z3505⟩,⟨Z688,(R Z1443 u124 124),Z2380,Z3793⟩,⟨Z821,(R u34 Z1719 34),Z2778,Z3936⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4057,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1120 82),Z2019,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u73 Z488 73),Z4154,(R u73 Z488 73),(R u73 Z488 73)⟩,(R u18 Z1299 18),(R u107 Z2256 107),Z3596⟩,⟨(R Z745 u31 31),(R (R Z1496 u95 95) u125 125),Z2525,Z3833⟩,⟨(R u82 Z914 82),(R (R Z1795 u67 67) u97 97),(R (R Z2884 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z300,Z4076,Z300,Z300⟩,Z1184,Z2055,Z3351⟩,⟨Z607,(R u59 Z1345 59),Z2329,Z3644⟩,⟨Z783,Z1528,(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4111,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1213,(R u34 Z2119 34),Z3452⟩,⟨Z634,Z1401,Z2358,Z3738⟩,⟨Z805,Z1623,Z2719,Z3917⟩,⟨Z1038,(R u34 Z1916 34),(R u63 (R u59 Z3023 59) 63),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),(R (R Z1983 u47 47) u55 55),(R u128 Z3214 128)⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z4141,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1265,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3536⟩,⟨Z701,Z1447,(R (R Z2456 u47 47) u64 64),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2787,Z3940⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1151 u31 31) u55 55),Z2028,Z3321⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,(R u18 Z1306 18),(R Z2275 u124 124),Z3615⟩,⟨(R (R Z749 u31 31) u47 47),Z1501,(R u34 (R u18 Z2557 18) 34),Z3855⟩,⟨Z948,(R u34 Z1803 34),(R Z2908 u119 119),Z3961⟩⟩,⟨⟨⟨Z309,Z4083,Z309,Z309⟩,Z1190,Z2064,Z3412⟩,⟨(R Z613 u75 75),(R u59 Z1357 59),Z2333,Z3680⟩,⟨Z787,Z1534,Z2647,Z3897⟩,⟨(R u82 Z1000 82),Z1875,Z2965,Z3980⟩⟩,⟨⟨⟨Z364,Z4125,Z364,Z364⟩,Z1217,(R u34 Z2131 34),Z3462⟩,⟨(R Z643 u9 9),Z1411,Z2363,Z3756⟩,⟨Z809,(R (R Z1630 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨Z1046,(R u34 Z1924 34),(R u63 (R u59 Z3036 59) 63),Z4025⟩⟩⟩,⟨⟨⟨⟨Z146,Z4047,Z146,Z146⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),Z3222⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4145,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u73 Z1273 73),Z2235,Z3543⟩,⟨Z713,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨(R u18 Z894 18),(R u98 Z1742 98),Z2801,Z3946⟩⟩,⟨⟨⟨Z262,Z4067,Z262,Z262⟩,Z1156,Z2041,Z3325⟩,⟨⟨Z529,Z4162,Z529,Z529⟩,(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1507,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1815 34),Z2922,Z3966⟩⟩,⟨⟨⟨Z317,(R Z4099 u124 124),Z317,Z317⟩,Z1197,(R u107 Z2093 107),Z3424⟩,⟨Z617,(R (R Z1389 u95 95) u123 123),Z2342,Z3688⟩,⟨Z791,Z1540,Z2670,Z3903⟩,⟨(R u82 Z1010 82),Z1886,Z2977,Z3993⟩⟩,⟨⟨⟨Z378,Z4129,Z378,Z378⟩,Z1224,Z2140,Z3467⟩,⟨(R u73 Z650 73),Z1421,Z2370,Z3761⟩,⟨Z813,(R u128 Z1647 128),(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z1064,(R u98 Z1937 98),(R u59 Z3075 59),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
