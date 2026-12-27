import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577883 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (lf 7315365933) (lf 4058707078566841499718) (lf 1099011914909499570)) (node (node (lf 96217938911371) (lf 15369715802) (lf 96217938911371) (lf 96217938911371)) (lf 92487031319405306755432466) (lf 14832836821) (lf 8658067569)) (node (lf 396347555212083208) (lf 12550824091) (lf 6241755165) (lf 105562780467216)) (node (lf 811043) (lf 1745101) (lf 136904835915977) (lf 133051511095326))) (node (node (node (lf 4765048839) (lf 119859653066816) (lf 4765048839) (lf 4765048839)) (lf 97318524510375) (lf 5436465169) (lf 7986896999)) (node (node (lf 14026940553) (lf 16644874360) (lf 14026940553) (lf 14026940553)) (lf 16443154611) (lf 118761685926086) (lf 3277077)) (node (lf 87421711769747) (lf 106115557187765) (lf 6375989279) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 8486466154191170060422) (lf 495455339820105770) (lf 14362632278))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 1728595) (lf 4722911483303528431672)) (node (node (lf 10182981059645553156114) (lf 16241361010) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1515577) (lf 136903762043093) (lf 3195205)) (node (lf 8043618171440365453450) (lf 4228341807) (lf 860261) (lf 86871887822876)) (node (lf 3825541159) (lf 15638012041) (lf 7449960527) (lf 102266258800686))) (node (node (node (lf 25839664226315) (lf 126457662455886) (lf 25839664226315) (lf 25839664226315)) (lf 132503030849681) (lf 8929206034056162730178) (lf 576529479565672540)) (node (lf 30238650327047) (lf 136902151184537) (lf 14832853195) (lf 3309933)) (node (lf 12953313437) (lf 581699) (lf 128108608413863) (lf 136349911810076)) (node (lf 58827831877675) (lf 6241787981) (lf 132506990739664) (lf 12885426230)))) (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 114912858300615) (lf 112434676543674628493180980)) (node (node (lf 113810124955783) (lf 133055537627226) (lf 113810124955783) (lf 113810124955783)) (lf 1089973376486105250) (lf 14832803989) (lf 1056889)) (node (lf 14563877013) (lf 35738222026805) (lf 121510666338508) (lf 117657408552976)) (node (lf 1859747) (lf 1630279) (lf 8855486620552901755048) (lf 442403))) (node (node (node (lf 11208417415) (lf 12885770304) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 7583965257) (lf 7986798647)) (node (node (lf 3422724115) (lf 131956831289446) (lf 3422724115) (lf 3422724115)) (lf 12685058197) (lf 1777753) (lf 3260709)) (node (lf 102814874558611) (lf 103916399599773) (lf 51683221241936) (lf 10201096216)) (node (lf 56628540153895) (lf 7047028807) (lf 68727060930667) (lf 15436374118))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 102157552558725185994768402) (lf 136905641107641)) (node (lf 117108525670547) (lf 35737953558553) (lf 136903762043033) (lf 3211591)) (node (lf 414364153013288972) (lf 4228243487) (lf 1908965) (lf 102265050841116)) (node (lf 7046897705) (lf 58829979639883) (lf 7449731119) (lf 113261375242286))) (node (node (node (lf 43433863553039) (lf 136353267253326) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607913) (lf 8929206034056095482002) (lf 1056887)) (node (lf 87421443301511) (lf 1116998273120764056) (lf 14698569883) (lf 3162487)) (node (lf 10537345169) (lf 1630403) (lf 1044962122311188646) (lf 10603642910)) (node (lf 102816082665643) (lf 14832738507) (lf 1085497268139327664) (lf 14362001462)))) (node (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 114363102478534) (lf 1117027414004498644)) (node (node (lf 7600770206283894702214) (lf 15436914790) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7852171315) (lf 4353854988144777773126) (lf 1056833)) (node (lf 1269787) (lf 68723570860085) (lf 778331) (lf 9664544784)) (node (lf 1417379) (lf 127007486189767) (lf 61030211084363) (lf 12885426211))) (node (node (node (lf 1138699) (lf 12885917760) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 114912858316945) (lf 66528440393817)) (node (node (lf 12013707411) (lf 16107044970) (lf 12013707411) (lf 12013707411)) (lf 65424767508531) (lf 5973401625) (lf 3309863)) (node (lf 120409073885339) (lf 864795044787683484) (lf 70374918914128) (lf 119856968712216)) (node (lf 56628540137479) (lf 7047159881) (lf 132507057627309) (lf 16107462768))) (node (node (node (lf 112709673787531) (lf 16643981379) (lf 112709673787531) (lf 112709673787531)) (lf 62126769446929) (lf 133605092925651) (lf 136905573990584)) (node (lf 117110136348821) (lf 66524816023577) (lf 977398781112287384) (lf 3293523)) (node (lf 1302559) (lf 576496490592567352) (lf 61029942616135) (lf 113260167282716)) (node (lf 15637749927) (lf 113813212455051) (lf 62129856913489) (lf 15369355310))) (node (node (node (lf 87420906365067) (lf 15369683030) (lf 87420906365067) (lf 87420906365067)) (lf 8855301943827363070096) (lf 7852466261) (lf 974959)) (node (lf 118208171532423) (lf 279256166205636650) (lf 6241869909) (lf 3219847)) (node (lf 86871888822416) (lf 598083) (lf 66528037642343) (lf 13087522846)) (node (lf 837765199746654370) (lf 15906513101) (lf 531488535422451762) (lf 15435874358)))) (node (node (node (node (lf 873787397950750854) (lf 12885450816) (lf 873787397950750854) (lf 873787397950750854)) (lf 4058562945784431853606) (lf 113813011087502) (lf 8121147507)) (node (node (lf 360314359609671688) (lf 16108003440) (lf 360314359609671688) (lf 360314359609671688)) (lf 7852236853) (lf 119311441748167) (lf 3326211)) (node (lf 32437673615379) (lf 68723839311925) (lf 6376087639) (lf 9664692240)) (node (lf 1876137) (lf 127007486173319) (lf 61030076801099) (lf 1597603))) (node (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (lf 62125695688749) (lf 132505178579089) (lf 66528305946681)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 4353710855362368127014) (lf 8120901705) (lf 3277107)) (node (lf 120407194820747) (lf 4362592311) (lf 106994141352965631956762658) (lf 131951596797976)) (node (lf 127005338427527) (lf 15638012103) (lf 7584211047) (lf 16644333688))) (node (node (node (lf 774704907479523466) (lf 117661569302606) (lf 774704907479523466) (lf 774704907479523466)) (lf 106114751783081) (lf 133604958691475) (lf 1794235)) (node (lf 30238650343447) (lf 136902151184565) (lf 423388948615282714) (lf 3309923)) (node (lf 10671546511) (lf 12953559217) (lf 4353927054535982366758) (lf 126454307012636)) (node (lf 15637749897) (lf 981897982089117834) (lf 4722875450107926020144) (lf 133052584837166))) (node (node (node (lf 113809185431687) (lf 133055269191766) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 7852433429) (lf 909375)) (node (lf 963857191877664902) (lf 12685107379) (lf 68725718605853) (lf 10939924496)) (node (lf 105563586494608) (lf 1745091) (lf 108807751488355205353373736) (lf 15369224222)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 16443662547) (lf 16643981366))))) (node (node (node (node (node (lf 155655) (lf 113262180548666) (lf 155655) (lf 155655)) (lf 11879686315) (lf 4058707078566841499662) (lf 2007157)) (node (node (lf 113810124955787) (lf 126458467762266) (lf 113810124955787) (lf 113810124955787)) (lf 102816485367955) (lf 16443449557) (lf 1056893)) (node (lf 10268893321) (lf 12550758555) (lf 8389369885) (lf 9664225296)) (node (lf 1368227) (lf 1876173) (lf 136904835915945) (lf 136350046027806))) (node (node (node (lf 10134610055) (lf 12885729344) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 62127843434513) (lf 7986896983)) (node (node (lf 14027202705) (lf 1015909) (lf 14027202705) (lf 14027202705)) (lf 12685090997) (lf 118761685926038) (lf 3178789)) (node (lf 87421711769739) (lf 106115557187757) (lf 6376071249) (lf 10200989720)) (node (lf 1368103) (lf 1646665) (lf 495455339819909162) (lf 14631067738))) (node (node (node (lf 13624270987) (lf 15436636262) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 50033618231379) (lf 4722911483302723125304)) (node (node (lf 86321931657363) (lf 16644014200) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 119311441764505) (lf 3260741)) (node (lf 8043618172539877081226) (lf 4228341791) (lf 893029) (lf 10940022812)) (node (lf 7046766631) (lf 8560262142083443769480) (lf 7449960495) (lf 105564793733166))) (node (node (node (lf 25839664226311) (lf 13825294414) (lf 25839664226311) (lf 25839664226311)) (lf 106114751766673) (lf 8043744303020015894674) (lf 576529479565672508)) (node (lf 47832447049751) (lf 136901614182553) (lf 14832853147) (lf 3342701)) (node (lf 10671562897) (lf 614467) (lf 127008828350631) (lf 10469998620)) (node (lf 58827831894059) (lf 7315529805) (lf 132506990739632) (lf 548918)))) (node (node (node (node (lf 1335431) (lf 15369453626) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 114912858300559) (lf 136905641320661)) (node (node (lf 113811198697607) (lf 136354072559706) (lf 113811198697607) (lf 113811198697607)) (lf 1089970077883973778) (lf 9003002018649834406036) (lf 8658034753)) (node (lf 12416393353) (lf 35738222026797) (lf 121510666338460) (lf 119856431841296)) (node (lf 434221) (lf 56630687948871) (lf 9150634525732254580904) (lf 1335350))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 5436416017) (lf 7986667575)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 16443220149) (lf 5973401685) (lf 3309861)) (node (lf 120407060603027) (lf 106115557138589) (lf 70375053164632) (lf 13087473688)) (node (lf 30239724199943) (lf 5973352521) (lf 68726792478797) (lf 868387))) (node (node (node (lf 7453250302387237781643) (lf 16107724912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695672337) (lf 102158438002440724053245970) (lf 136904835801273)) (node (lf 117110136283283) (lf 66524816023607) (lf 136903762026649) (lf 3162443)) (node (lf 12684861589) (lf 1581121) (lf 1941733) (lf 105563585773596)) (node (lf 7046766601) (lf 58829979607051) (lf 1974385) (lf 117659421818926))) (node (node (node (lf 25840603750411) (lf 13825441870) (lf 25840603750411) (lf 25840603750411)) (lf 132503030800529) (lf 5973385299) (lf 1056879)) (node (lf 118208171548823) (lf 1116994424494424216) (lf 14698504347) (lf 3211639)) (node (lf 12953297049) (lf 1663171) (lf 127558852591782) (lf 102265185058846)) (node (lf 96218878664843) (lf 15906480331) (lf 1990771) (lf 14630469686)))) (node (node (node (node (lf 1597579) (lf 133053390143546) (lf 1597579) (lf 1597579)) (lf 15906218125) (lf 936862535504150670) (lf 1117027414004498612)) (node (node (lf 7600842263877932630150) (lf 868453) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094107701) (lf 4353854988144777773078) (lf 3162371)) (node (lf 32437673631771) (lf 33539064438813) (lf 778327) (lf 131951059927056)) (node (lf 1482915) (lf 127008023060679) (lf 61030211084331) (lf 12886237248))) (node (node (node (lf 2885787659) (lf 13825065027) (lf 2885787659) (lf 2885787659)) (lf 1450033) (lf 132505178595529) (lf 66528440393785)) (node (node (lf 14161191059) (lf 16241279082) (lf 14161191059) (lf 14161191059)) (lf 31339772698647) (lf 66526426882073) (lf 3244331)) (node (lf 102815008776339) (lf 864795044787617948) (lf 1859683) (lf 15369175064)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 131957302001836) (lf 16241279011))) (node (node (node (lf 112710479093899) (lf 16644595832) (lf 112710479093899) (lf 112710479093899)) (lf 106114751783085) (lf 118211795902611) (lf 136904768684216)) (node (lf 954862087250813074) (lf 66524279021593) (lf 1117012018828214424) (lf 3211609)) (node (lf 34636696870935) (lf 576496490592567344) (lf 61029808365639) (lf 117658213859356)) (node (lf 12416589993) (lf 120410416439435) (lf 62129856716849) (lf 126455514972206))) (node (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 5973385237) (lf 974943)) (node (lf 711652314142883974) (lf 279256166205636634) (lf 6241869901) (lf 83572547584016)) (node (lf 105563720745112) (lf 11953940565911115726914) (lf 62129454243913) (lf 113260301500446)) (node (lf 783720904639398026) (lf 15906611405) (lf 531488535422320690) (lf 868406)))) (node (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 4058562945784431853582) (lf 1712209) (lf 8121147495)) (node (node (lf 14026940559) (lf 16241279077) (lf 14026940559) (lf 14026940559)) (lf 12416622771) (lf 119311441748119) (lf 3350935)) (node (lf 32437673615371) (lf 35738221912093) (lf 6376087631) (lf 85772107743256)) (node (lf 1482925) (lf 127008023044231) (lf 61030076801067) (lf 13825064995))) (node (node (node (lf 11476770955) (lf 14630469699) (lf 11476770955) (lf 11476770955)) (lf 35737416622121) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 4353710855362368126998) (lf 5973286937) (lf 3211577)) (node (lf 120409073901723) (lf 4362592303) (lf 1035953273856082082) (lf 133051108442136)) (node (lf 783718705347707014) (lf 14564335817) (lf 7584211023) (lf 1015843))) (node (node (node (lf 918828891648401546) (lf 119860592590926) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 133605361377491) (lf 16242131130)) (node (lf 47830836387863) (lf 136901614280857) (lf 423388948615217178) (lf 3211625)) (node (lf 87421510402190) (lf 12953526449) (lf 4353927053985891008550) (lf 10469851164)) (node (lf 1400875) (lf 1679437) (lf 4722875450107657584688) (lf 136351119769646))) (node (node (node (lf 96217938927759) (lf 136353804124246) (lf 96217938927759) (lf 96217938927759)) (lf 63225878470707) (lf 14564368595) (lf 778303)) (node (lf 963857191810515078) (lf 12685107371) (lf 8389369941) (lf 95667175669776)) (node (lf 319523) (lf 1679561) (lf 136905372803303) (lf 126454441230366)) (node (lf 3020251149) (lf 1695823) (lf 134706483716307) (lf 1015862))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117660227125306) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 4058707078566841466894) (lf 68727597867123)) (node (node (lf 113811198697611) (lf 14630600794) (lf 113811198697611) (lf 113811198697611)) (lf 133602810945683) (lf 14564368533) (lf 8658067521)) (node (lf 12416393367) (lf 846779546229620890) (lf 121510733455517) (lf 13087408144)) (node (lf 1400995) (lf 1876181) (lf 136905372803273) (lf 10604216350))) (node (node (node (lf 11208351879) (lf 15369502784) (lf 11208351879) (lf 11208351879)) (lf 97318524477583) (lf 7583965261) (lf 7986896951)) (node (node (lf 1204243) (lf 1876092) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 118761685827734) (lf 3195173)) (node (lf 102815008792731) (lf 106115557187741) (lf 6241853521) (lf 102264782405656)) (node (lf 30239724216359) (lf 5436416071) (lf 495454789460115498) (lf 1876131))) (node (node (node (lf 11476885643) (lf 868419) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 63227757764691) (lf 136905641238745)) (node (lf 99516071190675) (lf 66524279136309) (lf 136903762043081) (lf 3293509)) (node (lf 1286173) (lf 4228309039) (lf 958565) (lf 95667980976156)) (node (lf 3825606697) (lf 1663051) (lf 7449927759) (lf 11677491246))) (node (node (node (lf 25840603766799) (lf 131955220676686) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607917) (lf 8929188018558074372242) (lf 576529479565541436)) (node (lf 87421443301523) (lf 864792845361676440) (lf 14698569931) (lf 3285391)) (node (lf 12953313433) (lf 680003) (lf 127558852821190) (lf 10940039198)) (node (lf 58827026554891) (lf 5436448781) (lf 132506990543024) (lf 1597494)))) (node (node (node (node (lf 1597575) (lf 126456320278586) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 114912858267791) (lf 136905641320629)) (node (node (lf 113811198828687) (lf 14630748250) (lf 113811198828687) (lf 113811198828687)) (lf 1089973376418857106) (lf 1761367) (lf 1056881)) (node (lf 14564139161) (lf 35738222026781) (lf 121510666272924) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 133053792796736) (lf 13356032135) (lf 13356032135)) (lf 96768768688270) (lf 7583965201) (lf 113038991888536552793096246)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 16443154581) (lf 5973401673) (lf 3326245)) (node (lf 102814874558603) (lf 106115557073053) (lf 70375053164624) (lf 113259898847256)) (node (lf 56628540203047) (lf 7047094345) (lf 68726792478765) (lf 1335402))) (node (node (node (lf 42333143965709) (lf 16241279043) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 102158438020455122562727954) (lf 136905574121688)) (node (lf 117108525703317) (lf 66524279136297) (lf 136903761928345) (lf 3162451)) (node (lf 14832345229) (lf 35738222010417) (lf 2007269) (lf 10469531676)) (node (lf 11879653543) (lf 99739700883462732043010058) (lf 62129856946257) (lf 119858445107246))) (node (node (node (lf 25840603750407) (lf 119861129461846) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607889) (lf 7852433491) (lf 1056863)) (node (lf 118207768879239) (lf 1116998273120665752) (lf 990912328639266970) (lf 3252619)) (node (lf 12953297041) (lf 1728707) (lf 127008761233574) (lf 105563719991326)) (node (lf 102815948431499) (lf 13758980237) (lf 64329148424243) (lf 827446)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 114363102478478) (lf 1103514964915290292)) (node (node (lf 1187857) (lf 1876074) (lf 1187857) (lf 1187857)) (lf 3825639445) (lf 4353854988144777674774) (lf 3187075)) (node (lf 50029859676187) (lf 68723570860077) (lf 778319) (lf 133050571571216)) (node (lf 1417385) (lf 127008023109831) (lf 59930565173323) (lf 548899))) (node (node (node (lf 2885902347) (lf 13826023502) (lf 2885902347) (lf 2885902347)) (lf 35737416622125) (lf 114912858284177) (lf 66528440164409)) (node (node (lf 10403111059) (lf 16643981418) (lf 10403111059) (lf 10403111059)) (lf 65424767508519) (lf 8120901717) (lf 3326251)) (node (lf 120407194820755) (lf 851282596235411612) (lf 63229100089443) (lf 126454038577176)) (node (lf 96218610196615) (lf 14027399367) (lf 130307430383788) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 1015875) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 133605361361107) (lf 1990875)) (node (lf 954862087519273109) (lf 94300641405253634983526424) (lf 1794139) (lf 3318163)) (node (lf 10671579287) (lf 576496490592534576) (lf 4353927054535982596166) (lf 119857237147676)) (node (lf 15637815465) (lf 927853687049044106) (lf 4722875450107926216784) (lf 11677810734))) (node (node (node (lf 113809185431691) (lf 14362165334) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 7852499029) (lf 974911)) (node (lf 963857191877664914) (lf 279256166205571098) (lf 8389369947) (lf 85771570872336)) (node (lf 105563720745104) (lf 1646787) (lf 108807456308923179341512744) (lf 117658348077086)) (node (lf 837764100167843978) (lf 14832738445) (lf 531487984525656114) (lf 16107044918)))) (node (node (node (node (lf 2617319431) (lf 113262583201856) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 5436465225) (lf 8121147479)) (node (node (lf 14026940557) (lf 16242221170) (lf 14026940557) (lf 14026940557)) (lf 12685058227) (lf 119311441649815) (lf 3326221)) (node (lf 50029859659787) (lf 68723839311917) (lf 6376087583) (lf 86871619387416)) (node (lf 1876141) (lf 7896134315035445444742) (lf 61030076604459) (lf 13825761358))) (node (node (node (lf 13624254603) (lf 14631329882) (lf 13624254603) (lf 13624254603)) (lf 26941189333009) (lf 941365585509941392) (lf 4722911483303528562776)) (node (node (lf 14161436819) (lf 16107143280) (lf 14161436819) (lf 14161436819)) (lf 4353710855362368028694) (lf 8120901657) (lf 3350935)) (node (lf 120409073868947) (lf 4362592287) (lf 1089996469384528034) (lf 136349643374616)) (node (lf 1035920284480454790) (lf 15638077641) (lf 7584210991) (lf 1335420))) (node (node (node (lf 918828892453732493) (lf 13825253454) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783057) (lf 120410953375891) (lf 68727329366109)) (node (lf 47832447000599) (lf 106115288604825) (lf 423388398255423514) (lf 3309929)) (node (lf 10671595673) (lf 106115490054320) (lf 128108608643271) (lf 131951865233436)) (node (lf 32438747504683) (lf 5436448843) (lf 132507057856689) (lf 11677958190))) (node (node (node (lf 113810124972175) (lf 14362312790) (lf 113810124972175) (lf 113810124972175)) (lf 63225610002451) (lf 14832804051) (lf 576525630872207422)) (node (lf 1253401) (lf 12685107355) (lf 6241820701) (lf 9664118800)) (node (lf 352291) (lf 1745097) (lf 132506789404873) (lf 10604068894)) (node (lf 4094042157) (lf 44535523139655) (lf 16309313747) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 119859250413626) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 4058707078016750108686) (lf 112434528969722038816768052)) (node (node (lf 96217938911367) (lf 131956025983066) (lf 96217938911367) (lf 96217938911367)) (lf 837768498751226002) (lf 16443482325) (lf 8658034801)) (node (lf 14563877015) (lf 1548349) (lf 121510733389981) (lf 113259361976336)) (node (lf 1466531) (lf 1026937276964864194) (lf 136905372803241) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 5436448785) (lf 7986798679)) (node (node (lf 1812111379) (lf 15435907174) (lf 1812111379) (lf 1812111379)) (lf 16443187381) (lf 118211594469526) (lf 3227941)) (node (lf 120407194837147) (lf 103916399665309) (lf 576512435524665424) (lf 105563317338136)) (node (lf 56628003282983) (lf 5973286983) (lf 1941613) (lf 15435874339))) (node (node (node (lf 13624369291) (lf 1597546) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 63228026216531) (lf 136905641238713)) (node (lf 99516339626131) (lf 35737953558569) (lf 119311441666201) (lf 3342661)) (node (lf 414364153013288980) (lf 4228309023) (lf 1876195) (lf 10469425180)) (node (lf 7046832169) (lf 58829979623499) (lf 7449927727) (lf 13087653934))) (node (node (node (lf 43432789811215) (lf 133054732320846) (lf 43432789811215) (lf 43432789811215)) (lf 132503030833297) (lf 8929206032956583854226) (lf 576529479028670524)) (node (lf 118207768879251) (lf 1116998273120764072) (lf 120410684874907) (lf 3309941)) (node (lf 12953313425) (lf 811075) (lf 127558852821158) (lf 95668115193886)) (node (lf 90068884478223274941366282) (lf 14027432139) (lf 132506722107568) (lf 13825065014)))) (node (node (node (node (lf 1204363) (lf 12483117114) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 113813078204559) (lf 136905641074869)) (node (node (lf 6420178585566483398790) (lf 15435874405) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3825639475) (lf 65426915254355) (lf 8657969217)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 121510263619740) (lf 126453501706256)) (node (lf 1384611) (lf 118211393167559) (lf 61030211084387) (lf 12483584058))) (node (node (node (lf 900812294115631238) (lf 136352327729216) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768655502) (lf 132505178595533) (lf 2039929)) (node (node (lf 10134659219) (lf 15436054630) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759956) (lf 8120901719) (lf 3162407)) (node (lf 120407060603019) (lf 864795044787683500) (lf 70375053131856) (lf 117657945423896)) (node (lf 56628003266567) (lf 5436416009) (lf 110016382146554406048989228) (lf 16107044899))) (node (node (node (lf 9887797121271134789642) (lf 16241942642) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446953) (lf 120410953392339) (lf 136905574121656)) (node (lf 117110136316053) (lf 66524279136281) (lf 1117012018962530504) (lf 3277139)) (node (lf 8117414155484147122316) (lf 4722659250934311747632) (lf 1892455) (lf 13087506460)) (node (lf 12416524455) (lf 120410416455883) (lf 62129856946225) (lf 11677769774))) (node (node (node (lf 43433863667727) (lf 14362124374) (lf 43433863667727) (lf 43433863667727)) (lf 8855234388183685070992) (lf 6241853525) (lf 1056831)) (node (lf 118208171532435) (lf 1531963) (lf 1810525) (lf 3187075)) (node (lf 12953264273) (lf 1859779) (lf 1908841) (lf 10603749406)) (node (lf 102816082649227) (lf 14832771277) (lf 531488535422451794) (lf 1876022)))) (node (node (node (node (lf 1597587) (lf 12483264570) (lf 1597587) (lf 1597587)) (lf 61026184060967) (lf 114363102445710) (lf 1117027413064843444)) (node (node (lf 360297316978098184) (lf 16107044965) (lf 360297316978098184) (lf 360297316978098184)) (lf 7852204085) (lf 4353854987594686316566) (lf 3285391)) (node (lf 50031738724379) (lf 68723570860061) (lf 778271) (lf 136349106503696)) (node (lf 1482921) (lf 118211393151111) (lf 59930564976683) (lf 1335363))) (node (node (node (lf 5033517067) (lf 14362001475) (lf 5033517067) (lf 5033517067)) (lf 26941189365777) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 12013723795) (lf 1015914) (lf 12013723795) (lf 12013723795)) (lf 65424633258023) (lf 5973385241) (lf 3162419)) (node (lf 102815008776331) (lf 4362592315) (lf 106993846205060452603936802) (lf 10201415704)) (node (lf 127005338443943) (lf 14564270279) (lf 7584211051) (lf 16643981347))) (node (node (node (lf 112711552966797) (lf 1597564) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849709) (lf 120410819158163) (lf 1990843)) (node (lf 1237015) (lf 106115288703129) (lf 423388948615282762) (lf 3162467)) (node (lf 10671579279) (lf 12953559225) (lf 4353927054535982596134) (lf 15369207836)) (node (lf 15637881001) (lf 981896882577490058) (lf 4722875450107926216752) (lf 131953073193006))) (node (node (node (lf 96216999387271) (lf 131955757547606) (lf 96216999387271) (lf 96216999387271)) (lf 63225610018867) (lf 6241820693) (lf 909407)) (node (lf 963853893275631750) (lf 279255615845777434) (lf 6241869853) (lf 86871082516496)) (node (lf 105563720712336) (lf 1679555) (lf 108807751456828358694338600) (lf 119857371365406)) (node (lf 1417261) (lf 15906480269) (lf 16443662563) (lf 16241279030)))) (node (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (lf 4058562945234340462606) (lf 7583965263) (lf 8121147447)) (node (node (lf 114910844559501) (lf 16643981413) (lf 114910844559501) (lf 114910844559501)) (lf 12148170901) (lf 118211661586583) (lf 3178773)) (node (lf 50031738740763) (lf 68723839311901) (lf 6376054815) (lf 10939990040)) (node (lf 1876149) (lf 8486430125394151096454) (lf 495455339820105802) (lf 14362001443))) (node (node (node (lf 10403045515) (lf 1876163) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 1080978823225868432) (lf 4722911483303528562744)) (node (node (lf 7748434236364146507923) (lf 136355683172466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4353710854812276670486) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 120409073868939) (lf 4228341815) (lf 827491) (lf 10201563160)) (node (lf 1035923583015338118) (lf 15638143177) (lf 7449960551) (lf 11677384750))) (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 133605092909203) (lf 68727329235005)) (node (lf 30238650327059) (lf 136902151184553) (lf 14832853203) (lf 3342697)) (node (lf 10671595665) (lf 1597507) (lf 128108608643239) (lf 133051376877596)) (node (lf 58827026571307) (lf 6241755211) (lf 132506789224625) (lf 12482723894))) (node (node (node (lf 113811198713999) (lf 14630559834) (lf 113811198713999) (lf 113811198713999)) (lf 92487031301390908245950482) (lf 16443416787) (lf 8658067577)) (node (lf 396347555212083220) (lf 12550824107) (lf 8389369933) (lf 102264245534736)) (node (lf 417827) (lf 1876169) (lf 132506789404841) (lf 131951999451166)) (node (lf 3288702989) (lf 61028331806795) (lf 16309313715) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231612282510f85 0x231437d82430e01 0x23261dd8386918f 0x232e20c83b50829) (w 0x233645485bd0fa5 0x23342dc85c70fad 0x233e1208354919b 0x15c4468c4bd0e69)) (q (w 0x22ec25e873891a7 0x1fc218841491ab 0x234646888ac91af 0x18f246cc4c7070d) (w 0x1efa46dc5710c36 0x14ba46ec33b0672 0xb2c15c48df8a2e 0x7442c648e18672))) (q (q (w 0x2396011841691c7 0x105c473c3e71191 0xe1c1e8801891d3 0xe1a475c38f072e) (w 0xe1a476c431086a 0x6b410c48ef87a2 0x23ce121835491e3 0x23d644384f70eb9)) (q (w 0x18f247bc30d0eb9 0x10b429748f98ade 0x23f61a087c291f7 0x23fe3f083470ed9) (w 0x240619b83390fbd 0x240e2db85bf1151 0x2416288851310d9 0x241e30e862b0ff1)))) (q (q (q (w 0x241c43d861f0fd1 0x23a64748418920f 0x242630d861f0fe1 0x24243fc86291159) (w 0x144428b87769217 0x243e0f1821a921b 0x176a488c4af0a5d 0x18ee1aa852f0c76)) (q (w 0x244e43683951105 0x162a35bc6ef0d6d 0x104248ac3b90ac2 0xd3a48bc42f07a2) (w 0xa9c30b434f861e 0x179c1f885e28c2f 0xed41dd84a49233 0x16fc2b885589237))) (q (q (w 0x15c4321491d8c36 0x248630d867f123f 0xed41cf842f070d 0x249614d82869247) (w 0x1a0c493c30f06a1 0x24ae2bd85e29253 0x194a496c47b11cd 0x1e8400c492f8992)) (q (w 0x2343f349319072 0x20400c49338f7e 0x1efc3f2878b126b 0x215c49a87dc926f) (w 0xcdc1a949358f7a 0x24ee28b852c9273 0x1daa49ec5190eed 0x4bc00c493f867e))))) (q (q (q (q (w 0x1e3c40389418256 0x1e8c00c49439002 0x4a409687a3907a 0x62098c9430262) (w 0x624a1c7bd10ae 0x624a2c81b0f26 0x10423c7c8010f1e 0xf4c40e4947872a)) (q (w 0x236626188d89293 0x252e3e6808d10b5 0x25363d1808310b5 0x207a4a7c2c10579) (w 0x144c3e549518a26 0x1db428f881e92a7 0x1e963d2801892ab 0x255e09a81390031))) (q (q (w 0x22324acc5111101 0x9ec15f495b8a22 0x21a430f87e692bb 0x207c31587e092bf) (w 0x1f943c5801892c3 0x258e0f5822c8f17 0x207c3f482cb10f5 0x259e31587fa92cb)) (q (w 0x25a63f484af0ff1 0x6824b5c4c90ca1 0x22943de87dd04a6 0x25be046822c92db) (w 0x1aa414086970d71 0x25b412c87dc8d2f 0x21c43d081a08d53 0x1e8635f83728d73)))) (q (q (q (w 0x1ef645287bd0341 0x25b63b4861f0f05 0x25c62de85c70ae9 0x1a6e0c6869b0d59) (w 0xa561b982950d8e 0x1062356c3390ed1 0x14443d14973893e 0x25de289880492eb)) (q (w 0x1e8a4bcc0831289 0x25ee09d81370266 0x4dc4bec08102b5 0x25e64bc881c92ff) (w 0x26061b4836d094d 0x2344c1c3450f85 0x24ca4c2c81d0fc2 0x26164c2833b0672))) (q (q (w 0x261e4a283390f15 0x2340ad49898266 0x20bc30c882c9317 0x1f8430f882e931b) (w 0x264612f835c931f 0x22f24c9c5130a59 0x13624cac8af0af6 0x97c45e4997888e)) (q (w 0x15ec43949998fba 0x111c3bb499b90ee 0x10c047499d8f02 0xe82047c4170822) (w 0xd0c3e0499f86d2 0xd043b549a18ece 0x1d9a4d0c9a10692 0x1dd24d1c7c90a42)))))) (q (q (q (q (q (w 0x1474436493d927a 0x1df249ec93d0a3e 0x1df24d2c77f0b6e 0x1d8a4d3c7730b82) (w 0x1d624d4c30f061a 0x8c24d5c80d061a 0x195c4ce49ad83de 0x111c416499d8cb2)) (q (w 0x26be32c86571042 0x26c63a2831f0fb9 0x26ce3ad831f116d 0x624dac33d06a9) (w 0x623c3c7870f8e 0x1dd23cec8350f3a 0x1dea4dbc5130a2e 0x14d43be49b98a2e))) (q (q (w 0x1de24ddc5170f02 0x145c3b249bd8a2e 0x27060f7822c937f 0xd2410e49c3810a) (w 0x271e49185e6938b 0x272626184530945 0x17942f183bd0b15 0x16fc2dc88b09397)) (q (w 0x15242a6864e939b 0xeec1df85e6939f 0xeec1f3843e93a3 0x1f5a4e9c4170832) (w 0x1f524eac8b10b86 0x27564ea85bd0b6e 0x275e3e584af0fb5 0xf0e219857d0785)))) (q (q (q (w 0x27661be8381087d 0xaf24edc6050c81 0xe6420b49dd81ba 0x278618f835093bf) (w 0x278e18b81e305e9 0xba6176819705d1 0xbb60ca819b05d5 0x178a4f2c5a90b41)) (q (w 0xfc42da49e78b4e 0x6640eb85e70bc6 0x16a42b885d493d3 0x6540cd82e693d7) (w 0x27be18f866493db 0x19024f8c66d0a06 0x16a433049f3897a 0x27de13d85f093eb))) (q (q (w 0x27e607880ef0031 0x22c24fdc41b082d 0x152c2da49fd8bca 0x19dc33689ea93ff) (w 0x280618b82f493d7 0x87a501c3170ccd 0x19ec33b8a0583c6 0x28263778692940f)) (q (w 0x282e0c680050d46 0x18fa0f2c1df03ca 0x18143c14a0d8ade 0x284611985e4941f) (w 0x284e45a82cb1051 0x1992507ca0f0f09 0x285e2818a15862e 0x1a4e34a86930009))))) (q (q (q (q (w 0x14c234ac3b5133d 0xb3c4f94a19897a 0x287630286649437 0x105a50fc5a90ccd) (w 0x18142f94a218056 0x289633d82f49447 0x78c513c27b05e1 0xb3c15e4a29862e)) (q (w 0x28b616482bc9457 0x1a5620c86950829 0x28be11681db05e9 0xd4a518c20303e9) (w 0x19b44934a338466 0xaf251ac2c90cf6 0x8cc1aa4a378346 0xb24165873c9473))) (q (q (w 0x28f629a85a49477 0xd7251fc60513ed 0x65c1348a41866a 0x78c3ed4a43832a) (w 0x27c43a84a45902a 0x27c63028515103a 0x1f9a523c51510cd 0x14544344a498a2a)) (q (w 0x293628a886a9497 0x293e288851510b5 0xe1a528c2cf0c81 0x6b410f4a538866) (w 0x295e3368a1694ab 0x176a52cc2cb06a9 0x19dc336842d048a 0x29760d682b894b7)))) (q (q (q (w 0x297e28a85170ee5 0xae2530c30d06a1 0x10b42ed4a6384f6 0x299e165876c94cb) (w 0x214a534c5170ed1 0x17d2535c81b0596 0x145441a4a6d84f6 0x19ec33b8a5494df)) (q (w 0x6428b877094ab 0x6b410e49bf937e 0x29ce06c82ba94e3 0x281a53ac27b0575) (w 0x145c3b34a77835a 0x29ee06b82bc94f3 0x8b253ec5170ef9 0x8b253fc2050416))) (q (q (w 0x14543ce4a81839a 0x2a1623f84649507 0x86a543c42d0a61 0x200a544c67b0cee) (w 0x14444a64a8b8a2a 0x253652783fb0112 0x4cc546c511100d 0x169c2f04a8f826a)) (q (w 0x29de02f8a769523 0x2212549c5111105 0x14544304a958a22 0x1b3637786cc952f) (w 0x1bbc3654a998d7e 0xf361b983cd0d7e 0x21aa365c0dd0575 0x2343c34a9b8c0a))))))) (q (q (q (q (q (q (w 0x15bc3214a9d8112 0x1f5c1208712953f 0x2a8e10a82431543 0x247a550c8c71541) (w 0x287a48fc6730cda 0xb3c4174aa5862e 0x224014815a954f 0x2aae06b82be9553)) (q (w 0x2fc152848501a9 0x2abe273815a955b 0x1ff2558c5a90bb1 0xe5420c4ab38cb2) (w 0x2ade2888820956b 0x1d2a55cc5170ed9 0xb42534abb862e 0x12041c34abd8052))) (q (q (w 0xfbc48d84a3157f 0x1ff413d8aab1583 0x1954276882d0cb2 0x20843b68abd12ae) (w 0x19ec33985110a2e 0x68c3c988251036 0x6fa555c7e112a2 0x1054208808d072a)) (q (w 0x1e4c55e85170eda 0x1052555caab12a2 0x145440e4ac3811a 0x1042555caab158b) (w 0x2244bc4ac7871e 0xb420c4979903a 0x145422e8979103a 0x144441085170eda)))) (q (q (q (w 0x56a564c9511556 0x2b244ab8419093e 0x20743b6845d12f2 0x144428a85171042) (w 0x25443c9881b1556 0x56c09a8ab69557 0x8b4024801913f2 0x2aac4a887931036)) (q (w 0x6fc0de81cd1572 0xb44a88793072a 0xb44ab815a9593 0x20ba565c81b0f26) (w 0x2b3630186050c9a 0x1964416895d0ff9 0x208456580d70caa 0x2074290851b0eda))) (q (q (w 0x68c33d86731592 0x103c5624ac98fc2 0x2ae2564caab1592 0x208422e84a701de) (w 0x6456489510a22 0x2b2e09a815a9573 0x2ae640d87931571 0x144428a89491041)) (q (w 0x2b3e0cd82709293 0x2ae655589491571 0x206c55e892d0949 0x2b245558951104a) (w 0x2b2420b8ab90052 0x2af2496cab9004a 0x945558951155e 0x14843b68ab90052))))) (q (q (q (q (w 0x24b440e851b1042 0x2aae11887c2925b 0x17842f281d50b15 0x280633d8a00955f) (w 0x28040ed81e31555 0x1ff44148111125a 0x129a500c8310e96 0x25044aa8aab872e)) (q (w 0x1e4c40d84e7024e 0x1db4290881c9283 0x250655b81271282 0xf64290813b0ed9) (w 0xf66023881b103a 0x4f44aa8aab1289 0x255602384e70276 0x1db409988eb082d))) (q (q (w 0x14741c083e7103e 0x255441083d70a32 0x206c4a08a0107b2 0xf660238793104a) (w 0xf6428b815b0ed9 0x19ec3398a2a87b3 0x250630285ee91d7 0x20843b6845d12f1)) (q (w 0x129c4aac5110a2e 0xf641fd840f12a2 0x22420c43d9958a 0x1db44bc84189403) (w 0x145428b845d103a 0x2adc1ec8951094e 0x194c153861492f3 0x181431f4a2b8c9a)))) (q (q (q (w 0x20bc51f87e09573 0xe1c28381790992 0xe3c33988310902 0x19643fe84a300fa) (w 0x56c4aa88290a6a 0x255c32a882d104a 0x1e4c28b876d072e 0x209c28888211036)) (q (w 0x25e428a881d072a 0x56c4aa84ed12a2 0x20743b6839712ae 0x144428a85171042) (w 0x206c1ec897912a2 0x25cc27643d98f26 0x27e409c808312ab 0x7c24abc7931036))) (q (q (w 0x8bc0258589032a 0x28c04e8437159a 0x141429a817913ee 0x12741ca8387104e) (w 0x20a43fe83b507de 0x196420a84191062 0x4e432a882d12ae 0x3ac3f080831292)) (q (w 0x145c40e876d13f2 0x209440d86730a2a 0x2761ec892d0f26 0xaea1ecc1ad0aad) (w 0xbc23c9c6510582 0x23aa496c27b062e 0x75c2c44949835a 0x176a4abc64d0ca2)))))) (q (q (q (q (q (w 0x2ada4b9c6770cda 0x19b4333409d813a 0x27e62d485d492f3 0x106204ec09d12a1) (w 0x1c7c00c4951811a 0x282435f471f8e56 0x282a35fc373000a 0x62504c27504f2)) (q (w 0x181450a418f831e 0x19342a68a2a942b 0x21b408b8752947f 0x19ec3368354956f) (w 0x1efc1648720958b 0x14ee2a3853a9593 0x1f22566c51510c5 0x1a444184ad18a2a))) (q (q (w 0xedc1ce4ad38d06 0x142c1c0850c95ab 0x143622d84a28a17 0x194256bc4b10a55) (w 0x63256cc64d03ae 0x187c50d46978d2e 0xd0c18782f29437 0x2b7630c867c95b7)) (q (w 0x15aa56fc6830cf9 0xbd2570c3bd076a 0x1a144f04ae38226 0x2b96345835093c3) (w 0x19f22dac3f30b69 0x107c2014ae78d1e 0x16a42cf4ae98b76 0x15ec2f34aeb8b6e)))) (q (q (q (w 0x2bbe08f84da95db 0x2bc6119856f0bcd 0x2bce1e4811509b5 0x179c2f0820f0b69) (w 0x2bde1e485a495eb 0x6dc00c81eb0341 0x16c41c34af98372 0x14ba57dc9d10bc6)) (q (w 0x12f43214afd8842 0x1252580c57115ff 0x129a581c0db0962 0x13d426d4b05872a) (w 0x2a065408230960f 0x2c26023803f0829 0x15ce2b984290ba9 0x1252585c41f0ba9))) (q (q (w 0x10842014b0d81ba 0x38c24a4b0f80ce 0x2c4e27b852a9623 0x14aa58ac4bd0a55) (w 0x15bc2aa4b1789ea 0x2c6e281852a9633 0x1efa363c6c706e5 0xd1c5394b1d868e)) (q (w 0x2c7e041815a94e7 0x149a590c41b0a59 0xe2c2004b2389ea 0x2c9e20d85d4964b) (w 0x2ca6250802b0945 0x2b6a595c41b0821 0x9c2084b2d823e 0x106c2934b2f882a))))) (q (q (q (q (w 0x2cce160863e9663 0xe5c59ac0230831 0x12cc5284b379556 0x2ca41cf84a09673) (w 0x104459783a09677 0x2cf620f85d88743 0x125259fc4a90a55 0xc3c1784b4181b6)) (q (w 0x1a345854b43866e 0x2d161c584909617 0x1b9a5a3c51109ad 0xdcc30486c50daa) (w 0x2d2e20f85269693 0x160c2b381cf0ca5 0x159c016839c969b 0xe642b64b4f8aca))) (q (q (w 0x1594471856c96a3 0x2d4e2bd864c91c7 0x19f25aac4f50a59 0x47c17b4b578c52) (w 0x1b16362837296b3 0x15c430d86870c79 0x156c0e1857896b7 0x1a1433e41c38aaa)) (q (w 0x2d7e58c85e096bb 0x194254cca9906e5 0x45c26d4b618996 0x2c7658e876696c7) (w 0x122a5b2c33f0f81 0x76c17840cd819a 0x2da6183835c96cf 0x17825b5c3950941)))) (q (q (q (w 0xb241aa4b6d8af6 0x14ee0c4853a96df 0x6fa0ddc1830375 0x153430841bf8306) (w 0x118e1b684628c23 0x14f230ac54d0c29 0xda41ce453d8312 0xa2e0c3828a873b)) (q (w 0x7c2233c36d08cd 0x6140fa41f1830a 0x7ce0c281f283eb 0x1192230c36d08c1) (w 0xdb4234446586da 0x6f60c181bc88d3 0x2452146c1870519 0xda41cf49158a92))) (q (q (w 0x184e2a68612873f 0xa1a144c1870511 0x153430b4287830e 0xf5e1b583d68c2f) (w 0x239a1eac36b07a9 0x15242c448e786d6 0x16362a4858c8b13 0x162a2d9c54b0b65)) (q (w 0x61c492458b8a92 0x2a861a58aa0924b 0x2a724a6c94d1219 0xdb45424a9d8106) (w 0x28c60c28a30950b 0x79a56ac36915a9 0x15042ba41e782fa 0x18262a286088aeb)))))))) (q (q (q (q (q (q (q (w 0xe325b8c69111bd 0x15042bb438d86c2 0x15e62a085788aef 0xa02303c5450c0d) (w 0x5fc13f428182fe 0x150e2a185ae84ff 0x1122226c3650899 0xd94225444986ca)) (q (w 0x6ce0bd81b28897 0x14da29cc1810a71 0x15044b845378302 0x25c607389c88b5f) (w 0x286a1e1c3910785 0x144458349c98d12 0x23ee34688fa9437 0xd3a491c3691245))) (q (q (w 0x2604560434f866e 0x2c1e31285f09583 0x24a257cc18515f1 0xcfc15f4929867a) (w 0x27de31289f696e7 0xaea0f2c17d03c9 0x144c24a4b75868e 0x2b8e1a18ae2892b)) (q (w 0x2c5a5bbc6910a55 0x145c5814b798a22 0x2dee34685d49607 0x13625bec5b90ba9) (w 0x18ac5884b7f8a22 0x271e1b489c69703 0x2c32580c6891601 0x18ac33e4b0d8962)))) (q (q (q (w 0x18ee345863a9707 0x12543c68d150d 0x1a8c0c640058d32 0x1a8e352818c8d33) (w 0x632352c6a70319 0x1b041b9418d8d56 0xdce36183728d4f 0x18b2355c6eb0c59)) (q (w 0x1bbc36b462d8dd2 0x1abe37786ae8d83 0x1a8a316c6ef0c59 0x1bc435346a38de2) (w 0x1a9637686a48d4f 0x1b421b9c6e506e5 0x1b5436246c38daa 0x1a7635e869c8d8b))) (q (q (w 0x1235ac6bd0d69 0x60c00c40058d7a 0x64e0c980188307 0x620c4c1890031) (w 0x61c00c4185830a 0x6460c88018830f 0x6235ec7970031 0x1ea400c46d18eca)) (q (w 0x1b5e3da80188dab 0x62372c7b10031 0x1ee400c46e98e86 0x1bb63d680188dd7) (w 0x68200cc6f90031 0x440d0400b8016 0x5600a81a08023 0x14e20d0c7990341))))) (q (q (q (q (w 0xd9c29b453986ce 0x14e629f85388a6f 0x1e9229bc53f0a6d 0xdbc29d453f907e) (w 0x14f62a3853c8a77 0x622377c1d11229 0xd7c35e418986de 0x68641f81a08d7b)) (q (w 0x1b52368c7710da1 0x213c36b46d59086 0x1b9642586e48daf 0x1baa374c74f0dd1) (w 0x211c37646eb90a6 0x6638280188ddb 0x23821a7c685069d 0xd044f146f18c3e))) (q (q (w 0x1d0e28a8ae88df3 0x2de23b2c51d15dd 0x147c5c047978d06 0x1e9628c89968f33) (w 0x2c323d4c61b1601 0xf2459247ad8c56 0x162c2f347b18b7e 0x1ed64ff820f032a)) (q (w 0x61a3dcc33f0f7d 0x19f241fc0110016 0x186c3ea88e18b7e 0x265e1e484d6922b) (w 0xd6c4f1c3f30bc9 0x2bbe187893895d3 0xe82580c3c909b9 0x38c5ba4b0d879e)))) (q (q (q (w 0x2e062e0867c964b 0xf5a5c2c9d50cf9 0x105c2088b878086 0x179c10789fe9713) (w 0xb441a84b8b8bc2 0x1f5457587d6971b 0xc7618e869a971f 0x2d4a5c8cb810fa9)) (q (w 0x13e45794b938c16 0x2e5605c846295e7 0x1e1a51cca390bc9 0x2e5e00880150016) (w 0x2bd25ccc0090281 0x28cc2f34b9b8af6 0xb045b44b9d8af6 0x2e7e32a87cc96d3))) (q (q (w 0x2e5a5d0c0ef0309 0x2e8e3e882d905be 0x2e9633385a70bc9 0x16543304ba78466) (w 0x1f022cac4d70bde 0x45c26c47b98f72 0x2eae2f686649753 0x27be30284f913dd)) (q (w 0x19f25d6c0250305 0x180c2f74baf8b76 0x150c36286e09763 0x1b6c2ba42018402) (w 0x111c5a24bb38d46 0x2ed60218786968b 0x10025dbc60516b5 0x198a5dcc5c10792)))))) (q (q (q (q (q (w 0x188c33e4bbb8b26 0x2d3a5dfc7cb177b 0x180c3284bc18af6 0x45427c84d89787) (w 0x2f1e01384a6978b 0x2f263ed86191721 0x112a5cbc7d1172d 0x2d2c3eb4a999532)) (q (w 0x2f2e0e485749697 0x135a5e6c0eb0945 0x11042504bcf8882 0x2e42334bd18712) (w 0x15925e9c4a50942 0x2a425eac3930afa 0xa40dd4a918ade 0x2f661c9856497af))) (q (q (w 0x178a055c0ab0895 0x135a225c5e5077a 0xdcc3678a1b0156 0x1f143e786610b56) (w 0x1f543ee80ab8792 0x12bc25c8b910c62 0x16ae3ed8bc9096a 0x14aa318c26d0bcd)) (q (w 0x13d43ee45ab8b56 0xa5c30445ab8b56 0xf5214bc63d0c86 0x2f2c320460987d6) (w 0x1a9c36d8bc98c7a 0x17bc05684489797 0x19543ec4bdb8be2 0x1f343ed8b910c32)))) (q (q (q (w 0x1a6c36f45ab8b56 0x2f7630289f48dbf 0x159a358c6b10365 0x14ba5efc56d0772) (w 0xb041a84be1883e 0x2f961cd84a497c7 0x1e1a5f3c29d0515 0x2e2a5f4c0ed01ce)) (q (w 0x18e43324beb877e 0xdf41da8bd28c73 0xdf41c98bd297db 0xdec2be8b8a97df) (w 0x2fce1e4840297e3 0xe1a5fac5030a59 0x2e725fbc5070a0a 0x1acc0f34b9d9642))) (q (q (w 0x3c45f246a58d4a 0x2fe620f852c8d67 0x1efa32ec65d0b3d 0xb40dd4bfb8c4a) (w 0x19425fec5670aca 0x11ec4734bff8952 0x300e2c283869803 0x301626284c1070d)) (q (w 0x1592603c4a916e1 0x16045ec4c098b02 0x2f661c48b028b03 0x302e2b283b7169d) (w 0x133626684cb070d 0x28aa606c0e30f7d 0x15ec5a98c0f890e 0x12041f788c89823))))) (q (q (q (q (w 0xdf42c28a2a9193 0x305617086529827 0x2f6a60bcb4d17f9 0x70c1c583fd0cba) (w 0xdf41de8a2a8387 0x1976155861487fb 0x30662c481970c29 0x1f624fcc41f13f1)) (q (w 0x15ec5a54bfb97f6 0x1f0c2548b769697 0x10843eb86fb0c62 0x306e293841b083e) (w 0x2d1260ecbfb1721 0x2d2c3e94b458c42 0x2dee2d48b7a9697 0x18a43df4c1f883e))) (q (q (w 0x12a427a8b4b1843 0x13d460d4b4b8b56 0x99c2f44c1b8952 0x2d2c60d4c238b62) (w 0x306e1878b9c9697 0x1f2c612c62b0f7d 0x2d2e5a587dc984f 0x2f3c1fd87c71675)) (q (w 0x1f5c2bd858509ea 0xf2433885ab13f2 0x27d24fcc56f0faa 0x16c45cb49f589ea) (w 0x2c5e58b87dc9853 0x17ac25d84b70155 0x1bea055c4f5183a 0x106c2108b8b1846)))) (q (q (q (w 0x1c841718b970a5a 0x123427a8b170156 0x27d43eb86530c1a 0x1f744fc864d0c06) (w 0x309c2d58c1d0faa 0x12a446f40ab9696 0x30740558b9e8b57 0xc8c1ae40ab9722)) (q (w 0x27542bd87d293f3 0x2e1258bc7d50b7e 0xe542b24b4b8af6 0x2e7e25487969723) (w 0x124201bc0370799 0xedc1d043cd888e 0x14d42aa4c1d8822 0x251c1c487d31847))) (q (q (w 0x183c3284c278822 0xe5c47284a49857 0x16fc5c887d291cb 0x30b63ea853d162e) (w 0x160c2528bd70ad9 0x30b25ebc3951722 0x305c3e94c2d8f8e 0x14f4617cb170b7e)) (q (w 0x1f1c5fd867d0faa 0x10b42964bfb967e 0x23945da84169863 0x1f4a5dac395128e) (w 0x2e425248e191c2 0x2ed65b58395176a 0x30ce1be838f17a5 0x12f42528be90e41))))))) (q (q (q (q (q (q (w 0x940dd4be98952 0x74461bc417186b 0x14f45c883950ada 0x2cc405587c90f8e) (w 0x2fa400381ba9663 0x7441ca8c3697d3 0x7445f48b30986f 0x1f6c1ca8b910ada)) (q (w 0x1f243e3853d17f6 0x275c2954b318156 0x2cc65fd8b311873 0x1f543ed861911c1) (w 0x2cc65fd8b310fb2 0x926124824f0d35 0x181a5fdc3c50829 0x2afa61dc6c50dce))) (q (q (w 0x186c5c24c3d87d2 0x17f45eb4c3f8fa6 0x17dc60b4bd796d6 0x1f2c6128b4b0c9a) (w 0x2ac3e484a917ae 0x30845c24b4b8fb6 0x30ea5a5cb4b0fa6 0x199c330829908e2)) (q (w 0x14ac5a58b308533 0x198431b85d488e3 0x1f5c3ea89d50b52 0x2ac3e48bb50836) (w 0x1f7431789d70952 0x11c6238852b187e 0x251c31bc3eb0bc1 0x13425a5c42f0af6)))) (q (q (q (w 0x10bc5294b8588f6 0x2dac2fd8b9097af 0x2e2a60bc57b16a6 0x30861c384330b0a) (w 0x128a61dc433158d 0x74c6144c3f88be 0x17842f38b8b0c1a 0x23842bd8b530ca6)) (q (w 0x30963e58c250faa 0x12a43ea8c1711c1 0x238605587c90fb6 0x2382614c0b71249) (w 0x305c3e987bf0c52 0x2ac3e487db0952 0x2c843ed84a9184a 0x23862388b310a56))) (q (q (w 0x105a60bc1d30bcd 0x2e1e1ca8947170e 0x30961bd8381099d 0x2dac5da845117ad) (w 0x2e225dac7d10f8e 0x24543e94c41871e 0x245605587c9176a 0x17923dac3eb0f69)) (q (w 0x30e25dac5b104ca 0x18dc5c54c398c5e 0x1ed63da8aae8c6f 0x2cc459f89151871) (w 0x30da238c8e108e2 0x2e442b6856f164e 0x15cc01b48e1872a 0x1f3c29a8b8f0b42))))) (q (q (q (q (w 0x16a44ea80ab0f8a 0x1f2201bc7d50fae 0x1f4c5df80ab11c2 0x1f5c4ea85a9006e) (w 0x13d43ea84ff09f6 0x15ec5c8403788e2 0x18843ed87d30ae7 0x15bc5c548e18c32)) (q (w 0x10541c483cf0aaa 0x103c2764915882e 0x30b433e4b27894e 0x14f401b8b3191c2) (w 0x1f243ec87c70fba 0x23e45c84b8f8156 0x181433e85bf0fa6 0x23843ea8b8f0fb6))) (q (q (w 0x1f1c3ee853d006e 0x23e605587c90fb2 0x2cc25c7c56f184d 0x1f243ec87c70a7a) (w 0x15fc5f44b318156 0x2efe1ca8b910ada 0x2efc3e9853517b5 0x181425c87a10d9a)) (q (w 0x238447c8b310fb6 0x13ec3e287cf0f96 0x1f5405587c909fe 0x11c427a853d006e) (w 0x2ae3ee87d90f8e 0x1252470cbbd0fb1 0x1f4c2b28389181a 0x1f5447085bf162e)))) (q (q (q (w 0x1f6431187c70a7a 0x23e61c489fa91c3 0x2f2c31e83a90929 0x30342e587c50f9e) (w 0x1f6c302867d0b7e 0x1f5427f84fb11c2 0x1f1c238853d006e 0x1f6405586230fba)) (q (w 0x275c6178bbc806f 0x2ac24680370952 0x1f643e387d50a7a 0x2ae1cc8418806f) (w 0x5743e18ac9124d 0x1d9c32c87c102c2 0x1f342818745006e 0xde3ee847109ea))) (q (q (w 0xda3b3c3990ad5 0x1f7427a87cd0caa 0x11ec233403788e2 0x129405c8b6a88e3) (w 0x2d458247c3872a 0xefc47147c58176 0xe4460447c78aca 0x23860e681ba8f9f)) (q (w 0xa5e36286e7052d 0x124a4ebc3eb0821 0x2f743ea49fb888e 0x29463028a509593) (w 0x1f721e6c6230799 0x13dc26d4b178d06 0x2ef622384d69663 0x178201bcb17006d)))))) (q (q (q (q (q (w 0x2dca58bc38707e6 0x15ec2b24b7384f6 0x2f2e32a8a2a977f 0x2fd25edc2df0ca5) (w 0x1bec3a28bdd885a 0x19644d0816702c2 0x18524d0c0370cde 0x30263278be98906)) (q (w 0x1992606c2ab0c9d 0x19bc4ed4c278a06 0xfb402d49db8cea 0x30be61886fa985b) (w 0xda61bc66f0a55 0x15bc2ed4c39963a 0x30e40b38c2e9887 0x1992617c0370cde))) (q (q (w 0x30bc3eb4bc39786 0x13d44d087cc985f 0x26863ee87d7185e 0x60a617c1651639) (w 0x1f9a61cc0290172 0x2dda622c7f30b82 0xe544854c4789ea 0x11cc14a4c49920e)) (q (w 0x51c0e281ff07ca 0x4843c541478292 0xa562818b7683ff 0x1c8a1f2c2d10ff1) (w 0x13dc296447381d6 0x313625e87969897 0x1fe44b484bd08e5 0x106421883d688e7)))) (q (q (q (w 0xe5c2738418989f 0x11ec4744c519556 0x314e5558397094a 0x2ac262ac4bd0ff1) (w 0x48c0ff4ab18b6e 0x12c4289852e83ff 0x28ce519822c98af 0x1a6262cc24306a5)) (q (w 0x8b211ac2350476 0x443c54c5b80fe 0x1bf262ec7ef002a 0x2e2c3fa4c5f8842) (w 0xefc1bd87f30b6e 0x16dc3f94c618776 0x8944704c638fea 0x179c2b588e1804a))) (q (q (w 0x16fc3f885b70fea 0x17043f384170fe6 0x117c5824c658fe6 0x53c50b874698cf) (w 0x1f7c30282130422 0x196427587fb13fe 0xe1c5c48481090a 0x15b447085e507d6)) (q (w 0x1044630866b0fde 0x1fe42e087e7082e 0x16dc3fa8c650af6 0x1fdc3f985bf0fe2) (w 0x2e2250bc7e50a7a 0x2bba632c3810caa 0x1f7c2f282330cd6 0x97c3f086570ff6))))) (q (q (q (q (w 0x31941c383eb0bca 0x1fbc3f28411142e 0x1fd42e187bf18c2 0x1fcc2e087e70b6e) (w 0x31a627b8b7e942f 0x8ba62ec00b18b9 0x984116407780ee 0x2c8e59187fa98d7)) (q (w 0x14ba636c2570459 0x106c33b866b0952 0x3bc3c54a17942e 0x3940ad4c6f81e2) (w 0x195429e4c71826a 0x31d6042841898e7 0x97c2818b770fc1 0x4bc11687470ff6))) (q (q (w 0xe1c23d84ed008a 0x318433b84a9085e 0x1fbc04284151192 0x2c8a63bcc630fca) (w 0x1fac33b866b0952 0x6f41184b238836 0x2c8c20a4c799502 0x2e2a591cc77010a)) (q (w 0x1fc41188c778ac2 0x1fcc2db85bf0fea 0x2c8c20483d10092 0x1fca591ca17010a) (w 0x2c8e59187bf0b86 0x31ee1178a310461 0x170c3df8b8b0ac2 0x16fc3f885b70fea)))) (q (q (q (w 0x10242078b230fe6 0x31f632c83cf142e 0x105448c88e10acd 0xe1c267842f0af6) (w 0x16dc3fa8c610fde 0x31f432a853d072a 0x285c3f985bf0fe2 0x2c6c3a34c7f8fca)) (q (w 0x31fc23d84ed0256 0x19ac2548c7d0ff6 0x1fc41cc878b0cee 0x2c8c50b87f30b7e) (w 0x23245cd84ce9647 0x1fbc3f28b230902 0xe542db87f518c2 0x285c3f985bf0fe2))) (q (q (w 0xa161428600899f 0x1fea50bc1f50455 0x19ac254852b09ea 0x133e26787eb0cee) (w 0x159a591c261045d 0x133c6224c61836e 0x31f60468416899f 0x2e5263fc02b133d)) (q (w 0xf9c1eb4b9588f6 0x4dc099878a9903 0x31763f78c5c9907 0x6f2642c32d0656) (w 0x1a342934c8783a2 0x8aa644c41f0a2a 0xc8462e4c8b836e 0x1ec62f4c8d8646))))))))) (q (q (q (q (q (q (q (q (w 0x27ea647c7bf1266 0x108c37e49fb8c46 0xf2426d4c918fea 0x28562818a149927) (w 0x1dfa64ac391070d 0xe1c2b7842f14b6 0x246c2b586f714f2 0x9403c808b089e)) (q (w 0xfc4df8b370046 0x1f144a383950832 0x243452f89b7137a 0x26e252dc5170ee2) (w 0x30143c188e3176e 0x297c20484a10952 0x26f41c3844f0efe 0x14f43c08785136e))) (q (q (w 0x325e3b8890d0caa 0x283c52d88db1371 0x232460284ed0f06 0x26dc4de866d0952) (w 0x29a246dc771121a 0x1e0c4ab860313ee 0x26e44dd8b7d0ae2 0x16a464b88db16d6)) (q (w 0x1e143b58a7d0f02 0x1dfc22786590caa 0x10c421a8437070e 0x26dc4de866d0836) (w 0x10d63b8890d14be 0x236e27680b5137d 0x255c20a848700ea 0x297c4a3890d137a)))) (q (q (q (w 0x325e4db84a31652 0x283c5ad852316f9 0x148e3c185710cda 0x148c5adc6550f01) (w 0x2434291ca7d0b52 0x10d452f89471372 0x10d464b877f136e 0x1dc44de83870f0a)) (q (w 0x325c6028522992f 0x10d452f89471372 0x1dc43c2877f136e 0x1d02291c9bd121a) (w 0x26fc512812b062e 0x2cbc584876b03c6 0x13b432c8a7d0222 0x29f2512ca5f121a))) (q (q (w 0x19b432c876b154a 0x13bc5fb8741121a 0x148c46b8a79144a 0x1dc448689bd0f0a) (w 0x2b1c52f84350efe 0x148e21a8a5f136e 0x235e2d381e30b41 0x10d452f80750829)) (q (w 0xe5c03c8412944b 0x2bd44dd8b18958f 0x19cc33b865509da 0x10441c489471372) (w 0x26f448689b714be 0x1d0437c8a7c992f 0x44409e812b0ed6 0x1fc53c8785192e))))) (q (q (q (q (w 0x243422e8523082a 0x148e4db843514be 0x2b1c2918a25137d 0x148e21a8a5f136e) (w 0x28961cb8079082d 0x245633986771229 0xe544dc86551376 0x26dc52f8435082e)) (q (w 0x68c2b64ac7921a 0x19643b587b5140e 0x1dc41c38c650a7a 0x17c53e8beb079e) (w 0x1284602807f14f2 0x103c4de83cf0ee2 0x28944df845d158e 0x148c1e989b7086a))) (q (q (w 0x8723daca5f121a 0x26ec5754ac78346 0x26dc1ca89b90caa 0x1e1452f890d078a) (w 0x148c53e87b50efe 0x1e0c5db8b5a97d7 0x117425084a9180a 0x28944df4b5b8ee2)) (q (w 0x10d44db89bd16b6 0x297c48683d3079e 0x1e143da877f0a46 0x31cc3e34b5b97d6) (w 0x28944df87c3180a 0x243452f89b7137a 0x2edc5ad89b8976f 0xf3c1e987b517d6)))) (q (q (q (w 0x243452f84350a46 0x2cdc46d44358ee2 0x148e4868a5f136e 0x26ec3b58a0f13ed) (w 0x29a432a86590f02 0x26dc2508c05121a 0x13b23dac771137a 0x104420c88c9007e)) (q (w 0x232429148db87a6 0x1ed41e7841111b6 0x26dc4de84a1094e 0x148e3b8890d14be) (w 0x1623dac41b0a61 0x1662f283f9041a 0x1ed402c85a712f1 0xc5c2818a1f0efe))) (q (q (w 0x295a3dac66d0e82 0x1ed460288db941e 0x4ac3b587810e82 0x26f427686590caa) (w 0x1e1421a8771121a 0x297c1cb89bf14fa 0x1ed64db85230952 0xc5c50f8b5f0efd)) (q (w 0x19544dd86590ed6 0x2fdc1c3874107e6 0x1ed42778ac10902 0x19cc33b866d093a) (w 0x1e143b8890d137a 0x148c1c7838914fa 0x283a3daca5f136e 0x9ec4fb86030f26)))))) (q (q (q (q (q (w 0x1e044dd86590ed6 0x128c06b8a690caa 0x2434339867b0f6a 0x303c3264793936e) (w 0x15542b788db0f6b 0x1e143398677093a 0xe3c5fb87410712 0x26f448689b714be)) (q (w 0x236e4dd87810ee2 0x2b0450f8c970efd 0x19643b5831711b6 0x29f43c2866d0caa) (w 0xe3c5fb874109de 0x24344db8a5f0a46 0x24342718771137a 0x8c437c8a7889c7))) (q (q (w 0x19cc33b855b0346 0x243432c876b0712 0xfc4dd87410f0a 0x1954088812f008a) (w 0x24343c984e309da 0x297a271c52314fa 0x1dfa3c9c90d122a 0x19544dd879315d6)) (q (w 0x138c1e28409081e 0x1e144868a5f0a46 0x30644ab44e394fa 0x283c2f745239456) (w 0x22c4df47938ce6 0x2ac41228a79010a 0x19b4291849911d2 0x153c3b88a5f137a)))) (q (q (q (w 0x1e143c9844f08ba 0x10d437b842d14fa 0x116c3c089bb0efe 0x138c22089b7121a) (w 0x13141fe8410886b 0x26f43c98435071e 0x26ec3c0844114be 0x243427289b708b6)) (q (w 0x235c1fc443589c6 0x26fc042803914f2 0xe1c2178415165e 0x13943b584351876) (w 0x26f433b865909be 0x117453e877114be 0x138c22d89bb089e 0x2bd201cc9b7121a))) (q (q (w 0x140c50f43f99632 0xa841454435862e 0x138e5d8864c89bf 0x1292291c2510bb5) (w 0x18f23c9c4a11872 0x12a46028783141e 0x15942b6856f0f26 0x19cc33687810a7a)) (q (w 0x1dec1ca8771137a 0xf4c1e789b70072 0x243432a8a5f121a 0x26fc22e84ec91af) (w 0x26f43c980251192 0x10644a38771121a 0x296c52f89b7072a 0x236e01c877b11ae))))) (q (q (q (q (w 0x236c48ac53d0ad9 0x195452f83950ee2 0x26dc48680390ef6 0x19543b8891491b7) (w 0x1dec4db8395121a 0x29f248aca5f0072 0x19ec32c876b140a 0x29e4486805f0cee)) (q (w 0x235c20c88db010a 0xe43bd89b7072a 0xe648a81a314be 0x169246bca370ad9) (w 0x95c4e545a583c6 0x181458348db832a 0x19cc33d82ba921b 0xe628b8038922b))) (q (q (w 0x25e62f389190879 0x2b2a4dbc3e70879 0xb241a849b981de 0x26f633d866d1377) (w 0xb2415d49bf861a 0x28de23884a49457 0x10fa52bc3971556 0x2dc0c34a5b87a2)) (q (w 0x1c0148c7a94bf 0x6f40ca81f494d3 0x31ea53ccc7b18f2 0x13ac4a84a7d85de) (w 0x29f4565c02d1583 0x31e40228a78960f 0x2cde64084169633 0x14d42ad4b5b92a2)))) (q (q (q (w 0x8c40228c7a96bf 0x2ede60084a49763 0x2aac4a88beb882e 0x2dbc04e4c01872e) (w 0x30661ca8c78981f 0x128c632c3b7073d 0x13a455e4c73894e 0x4ec401800714fa)) (q (w 0x144c42c80f102b6 0x145401c8a4f010e 0x19cc33d8a2a94fb 0x10b45588a4c9457) (w 0x59c12f870710ca 0x3ac3968a2b013a 0x1140ad8acd01ae 0x8bc118879d0466))) (q (q (w 0x216401c866d1372 0x29f452785130a2a 0x219450f8acc9903 0x1d44281866d04be) (w 0x325e28a803902c2 0x5e44f884c91495 0x27c6289851510b2 0x15bc432842d0a45)) (q (w 0x14f4525856716da 0xf541f383eb15ca 0x2fdc39684ed0592 0x207418789f102ba) (w 0xe433b867b0cda 0x29bc5268707148e 0x27c628a885f149e 0xc5c64b8b670455))))))) (q (q (q (q (q (q (w 0x29344f881610ea2 0x129c25183b7073e 0x55c0ac8a8308ba 0x9ec640808100f6) (w 0x145442c80390cf6 0x291c53e8a4f0a26 0x27c432c880293e3 0x293c32a8a4f0a2a)) (q (w 0x4e409a8a8293e3 0x2bba525ca4f0072 0x10d43a84a8384a2 0x19b4541809d02c2) (w 0x25e443244358a2a 0x19644018acd086a 0x1c1c1cf8561149a 0x128c03d8225076e))) (q (q (w 0x3bc22e89b9094e 0x145442c80390306 0x27c45378a4f0a26 0x2574523443594fa) (w 0x293c339867b0caa 0x56c06b89f10346 0x292c01c84350102 0x15ec643443594fa)) (q (w 0x145421a880293e3 0x29be25e8a86886b 0x10d652786590869 0x29221eac3d509d9) (w 0x177c43b4435886a 0x14f443e8a830ace 0x25dc0b28655013a 0x19b407b899f0e12)))) (q (q (q (w 0x3c009815b0a26 0x8bc0518951076a 0x8c40f783d31586 0x29f601c8435011a) (w 0x1fbc405827b1455 0x5e45fb889d0e66 0xfbc21f825f013a 0x3ac32a849f09da)) (q (w 0x8c405181ef14fa 0x2340ad80d7045e 0x254456183b50026 0x1cce01c843507a6) (w 0x19ec3368a3b06a1 0x1fc44f587f49457 0x27ae3fd87f90fe6 0x203c40a891d1021))) (q (q (w 0x27ac51589a91356 0x178c19a835d013a 0x73c2da8bf70f6a 0x7ac11081970332) (w 0x321c0de865909da 0xe5424f849d18f2 0x2340ad80eb0caa 0xed420d83890026)) (q (w 0x68c1e989511586 0x21ec4d48a1c923b 0x25dc43c887d0a06 0x19543a9809d0ca6) (w 0x41c08285610cb2 0x3dc4cf815d02ca 0x2b0c1da8733123a 0x19b400783d312a2))))) (q (q (q (q (w 0x10d4046815b0a26 0x18144e447338072 0x26ae0d182be923b 0x19644bb8c7b04f6) (w 0x35c339867b10f2 0x2340ad87330fd2 0x19542898039086a 0x6140c1823093d7)) (q (w 0xda41b589509457 0x27ac4dc8a2a94fb 0x10d453e808d0e66 0x196453447338072) (w 0xe4046815b0e66 0x2c1c4bb4733886a 0x4e453e81351456 0x10d404687330276))) (q (q (w 0x139c4a849eb8072 0x29a44f583971556 0x4ec09c81351456 0x10d453e808d0e66) (w 0x3c460044e78072 0x1f1453c4733811a 0x56c4bd80470f46 0x144c4368733011a)) (q (w 0x10d428884e71102 0x25ec58c49eb8072 0x1ccc4f58951072a 0x10d4046815b1102) (w 0x1444273886d0072 0x97c0bc49eb8a26 0x29e60228c7894d3 0x1240de839512a1)))) (q (q (q (w 0x234117822d039e 0xe540248c78950f 0x1932583c417082a 0xb9413882a70bbe) (w 0x28c1ad81d305d2 0x19ec3368b6e9633 0xe43f580eb0e62 0x1444273886d13d6)) (q (w 0x12f448f4c018a26 0x1624329888b059e 0x27412c825f110e 0xe3c24e8b191802) (w 0x31e40f5804912a2 0x1fac07587311526 0x3bc3d18b070466 0x21b4440873313d6))) (q (q (w 0xe421a808d0a26 0x2e422c4c51109ce 0x2fb41de84a10bfa 0x28c12f843f13a6) (w 0x25441e8808d160e 0x3bc3d18589072a 0x144c436873313d6 0xe428884e71102)) (q (w 0x19b41198c0f086a 0x1fac07587310cf6 0x139c289886d13d6 0x28b22c4c0390a22) (w 0x1cc406b86730cf6 0x8bc0d187eb01d6 0x27ac21a8589011a 0x1444273886d0072)))))) (q (q (q (q (q (w 0x584520491f8a26 0x6f40cb891f013a 0x7ac0248951072a 0x270c117822d150e) (w 0x3bc3d1808d0b12 0x144c436873313d6 0x10d428884e71102 0x3bc3d144358072)) (q (w 0x7440dd44e781e2 0x253a2c4c5650ada 0xaf248fc6730cf6 0x29224f5c6730cf6) (w 0x281c3c74a4184f6 0xe542b64a07835a 0x30061c4855a9633 0x16224f5c1ad13d5))) (q (q (w 0xc5c4a14c0f872a 0x1b5c13d867b05e6 0x1ba43c7878b0caa 0x4ec0938139026a) (w 0x19dc5af41278222 0x272640c1ad0ce6 0x914121870b02ce 0x256e37c895a992f)) (q (w 0x14443e68111110a 0x201c0918755086a 0x144401c8127026e 0x326601c812712ea) (w 0x69e0d781a71415 0x1f343aa895b1529 0x326454781210a22 0xe40888435024e)))) (q (q (q (w 0x26044ac8c52824f 0x6be01c8155024e 0x6ba4adc2450dfd 0xe40aa812718a2) (w 0x127426088e8824f 0x49c0ad8038835f 0x194c2b785d69417 0x6be41e81ae951f)) (q (w 0x15bc2ea85a91109 0x1c2c21681af0ca6 0x144433b866d02ce 0x1cc45b7809d123e) (w 0x19ec06b8c9701d6 0x29bc44585110cda 0x59c3aa870b0a06 0x6b45b7809d02c2))) (q (q (w 0x1f3464b888d0e62 0x10d433d866d12b2 0x49c0ad80eb0a22 0x15bc4b941af8072) (w 0x14c421684a90ca6 0x10b433689eb0582 0x14c455887d48a63 0x2a92298c42d0cda)) (q (w 0x19643e0491f8cda 0x14c412287d5123e 0x2dba298c0d7086a 0x1d140b0809d118a) (w 0x1d6a462c67b0cda 0x2dbc04e81611562 0x10b429888c5048a 0xe421a867b0cda))))) (q (q (q (q (w 0x78c32c86fe8a63 0x16a438a85350b42 0x23160b387110caa 0x27448fc24316dd) (w 0x19dc33d866d118a 0x2744d889bc92e7 0x25cc37d816702be 0x14c601c84350a62)) (q (w 0x316418786590e49 0x1cda4d8c67b0cda 0x231421682451562 0x14c439089b1013a) (w 0x3ac21a86770cda 0x9145b745318072 0x1e1c33d866d12e6 0x1c7c3748161013a))) (q (q (w 0x13bc281895507a6 0x3ac07784350a62 0xe4093815b01e2 0xfbc21f4531835e) (w 0x106420a838f118b 0x247c04e816712e7 0x1cfc4dec3d312aa 0x19ec33689430fba)) (q (w 0x3ac07785cb086a 0xe4093815b01e2 0x26f43ed4a6f835e 0x19ec33686eb0e7a) (w 0x3ac07785cb086a 0xe4093815b01e2 0x26f65378531035e 0x1c7a552c97312a9)))) (q (q (q (w 0x2a941e987871292 0x35c2e5843502ce 0x56c07880eb01de 0x26f40d78039024e) (w 0x314647987869293 0x19ec336891f1361 0x26c456487d89363 0xf4c32a895509de)) (q (w 0x252404e8a3b18a2 0x6bc5378531137a 0x56c07780eb01e2 0x10d401c867b0cda) (w 0xb4449041af824e 0x90c56242d1897a 0x106424e8a8e8a63 0xb443fc85310582))) (q (q (w 0xf4c33b866d0486 0x1fec2d485110fd6 0x2740b38aa485a3 0x1c8c1e987f305a2) (w 0x3bc07580f10f16 0x1efc28887eb0b96 0xe409381af086a 0x6be01c812702b6)) (q (w 0x1cc2168c5110e15 0x14443e645318a22 0x19ec336891e9243 0x15245c88890923f) (w 0xf4c0c449498a8e 0x26c61ca8ab50b12 0x25cc0b3891f0139 0x1cd43e987f10b96)))))))) (q (q (q (q (q (q (q (w 0x1b541e9895501d6 0x26e407884351362 0x49c01c81af02b6 0x195c2d28a8c923f) (w 0x14cc1e28677137b 0x3c42c4853d152a 0xdac21a83950072 0x6bc48f8a93156a)) (q (w 0x2a3e28887ea94df 0x2c12490c4351241 0x105c4908a6f176e 0x247c5498395156a) (w 0x2c120d7c1af1292 0x247e1ca8ab517d6 0x2222537c511110d 0x14444454aa58a22))) (q (q (w 0x105c48b8a52958b 0xf4420a49178026 0xe541c78923070e 0x156248bc013122e) (w 0xe241ca8a93035a 0x248454786730cee 0x114432d45598ade 0x245c17785590942)) (q (w 0x282c07880ef12ea 0x25640d78a6f0072 0x294e13289f88ab3 0x2a4c0d685350aad) (w 0x2a5429e8aa5181e 0x15bc2ac8a8d0cae 0x2a3c21a86730cee 0x3bc4ba80131242)))) (q (q (q (w 0x156601c8a0b01e2 0xb0416786531589 0x2ede1ca856a9593 0x24840d181ad1526) (w 0x19ec2ac8ac9057a 0x14c406b8a8f0ce6 0x156601c8a0b01d6 0xb3c06b89eb1241)) (q (w 0x256448b84c1158a 0x25d454780eb0a62 0x156401c80f101de 0x14c60d78a6f1416) (w 0x303c29989bd0a79 0xf1454a85311526 0x19dc2ac849d0832 0x25d40098921086a))) (q (q (w 0xe450580f101de 0x1d744df809c8a63 0x20444b98bf702ce 0x3ac0d788990e72) (w 0x14c44aa86590072 0x10641c78369024e 0x22fc522892c835f 0x19422acc8c3116a)) (q (w 0x24522acc559129e 0x9ec48ac6510582 0x23ac2ac875f0ec2 0x121c21a86730cf6) (w 0x204c5af880e91d7 0x2fdc475880d122f 0xe2433986771246 0x53402548eb86d2))))) (q (q (q (q (w 0x6741c281f10a1e 0x18144fb414d886a 0x1cdc38d85350ab2 0x1cd4392873b0e7e) (w 0x19cc33d81af11d6 0x3c44d880eb01ae 0x196401c843501de 0x121c5fb849d0caa)) (q (w 0xe3c20a83ef070e 0x14c44aa841906d2 0x2d7c3fb41af824e 0x19dc0d787f10fe6) (w 0x3bc07889b10ce6 0xfbc0a683890caa 0xe421a8659082a 0x1064298812712aa))) (q (q (w 0x1ed450c87f88a1f 0x1fdc29a85550ade 0x19b43f887230fe6 0x156627786730cee) (w 0x9ec48689150fb5 0x1f543ec87dd0a6a 0x28a43ac48eb835a 0x1f4c45788a71156)) (q (w 0x23ae21a867b11d6 0x23ac3e081ad1019 0xe1c243850f0ab2 0x3ac06b814d17ee) (w 0x10d407780f11362 0xe2432a86590072 0x106424e838f06d2 0x255420a83ef0836)))) (q (q (q (w 0x6ba0a6c1270a62 0x1e2c29f86d5035a 0x3c44d8814d0f0e 0x10d401c853101de) (w 0x1b5c0f18a3c829b 0x1e1c37686d50f1e 0x19540a683c507a6 0x3bc07889b10cb2)) (q (w 0xe421a85310cee 0x49e01c812702b6 0xe241cd8c81152d 0x13a45668a47094e) (w 0x10d45688a4f0caa 0xe40ad8a491496 0x1454396414d824e 0xa8c1ab82e4835f))) (q (q (w 0xbc2287c65115b2 0x14543a8453183c6 0x19ec17883170ab3 0xe451a809d02c2) (w 0x293421a8ad103c6 0x2b345248a4704f6 0x293c32c8a8b0caa 0x53401c80eb035e)) (q (w 0x5842ac4127824e 0xe41878317013a 0x128c0138c64829b 0x9c2b641af894e) (w 0x29041784559804a 0x2a2c0a68a470cf6 0x19545458acd03c6 0x2b445278a4d0cb2)))))) (q (q (q (q (q (w 0x2f4251414d886a 0x196450386ec8f0f 0x253454e878b0daa 0x534044808300be) (w 0x49a475c039024e 0x9144fe490d94ee 0xe1c1f9821d0466 0x19ec48688950e22)) (q (w 0x5644c0805f0cee 0xe4093814d00fa 0x19dc0d68917035a 0x243632a86590ce6) (w 0x287c3eb8b8f15e9 0x1f745fb8745062e 0x1f443e087d50fb2 0x19cc33b866d121a))) (q (q (w 0x5340ac8981086a 0x195432c8039024e 0x22a2270c4e109de 0xc5c50f8a891422) (w 0x2fdc0f183f30eb2 0x203445388af070e 0x19b427089490fa6 0x19644c0805f086a)) (q (w 0x55c593848109de 0x129c206838f0712 0x23ac22e84a3029a 0x138601c812702b2) (w 0xc5c50f83f90fe9 0x1fdc5fb85350e8e 0x1fc43f987fb0fbe 0x19cc33b866d0fde)))) (q (q (q (w 0x13bc32a86591302 0xe3c1c48157164e 0x11740a684a7081a 0xe4093815911d6) (w 0x295454743f989c2 0x2a4c490812700be 0xdec48d8c4089c3 0x24840f184e08cdb)) (q (w 0x3002270c3f9152a 0x24840d686730cee 0x10bc4eb85e48fa3 0x2484119824514de) (w 0x11ec1c3821d11d7 0x6b43e884a7094a 0x195c5528535151e 0x2a5433684e1151a))) (q (q (w 0x256449082d11526 0x17c33b867b07f2 0x53403e81591302 0xe1a1fcc039024e) (w 0x9144758a6f13a2 0x24844ac89810466 0x11ec0a6807d05a2 0x49c0ac84a5094e)) (q (w 0x17f429e407d8072 0xfe41ca8b050ada 0x49c0a681591302 0xe5403e42d18072) (w 0x19dc33d821d029a 0x248416881a300be 0xb4421a81bf024e 0x49c0a680390112))))) (q (q (q (q (w 0x117458281be80fb 0x224168818300fa 0x5644c0814d0106 0x1f621a8039024e) (w 0x49e03e843512a5 0x536003800f01ed 0x2fea168cae1087d 0xee420b43f98836)) (q (w 0x159a21ac4331716 0x10cc4cf44e18af6 0x1f4651387e88cdb 0x78c32a88790cf6) (w 0x25dc187812710ea 0x2414289887d0cb2 0x18144f948eb80fa 0x1d4c18b87d0921b))) (q (q (w 0x78c475809d02c2 0x144c43a887910fa 0x49c32c865512ee 0x19ec01c807d120a) (w 0x9d418882f08073 0x2244ef407d867e 0x49e1208352813b 0xf5a3e8c5350b41)) (q (w 0xc0c11848eb87d2 0x17c248ac02d120b 0x108c29149178a6a 0x1bda291c5bb0d1e) (w 0x1c1a490c06900de 0x2486490877300ca 0x1f82491c9a3006d 0x1da2496c8dd1306)))) (q (q (q (w 0x20824a6c349068a 0x1a345f0494f8f2e 0x1dcc089875092a7 0x18ac43649559006) (w 0x19ec59849598fd6 0x1c5412e882c92e7 0x4400586d692eb 0x94c0054977913a)) (q (w 0x8140fa498384b2 0x61411549a38456 0x60c0d080110016 0x1e3a4d8c0110016) (w 0x26f640580110016 0x26fe3c5833f0f1d 0x275e403833f0fd5 0x2d9249fc93f0ed1))) (q (q (w 0x6844d849eb868a 0x8b404087789363 0x1de24f9c1ef0022 0x27f600589f782ca) (w 0x27f44f9853f1361 0x5229fcc5d068e 0x31741a3853f13ee 0x1dd44ce85f28a7f)) (q (w 0xa2c50780bd0946 0xc1432b82730f02 0x26745bf49f38cea 0x1ddc3ba878509f2) (w 0x1b44048813d0f86 0x8ac01281bd007e 0x14b24fbc111045a 0x27ca4fec67b0cde))))))) (q (q (q (q (q (q (w 0x27ce0f4874113ee 0x8b4115803f1759 0xd1c3f281e913ef 0x282e3d287e8940f) (w 0x128c3fd87f709ea 0x4f405d86570fd6 0x281e1a38111140e 0x2f408a84a31415)) (q (w 0x1fdc14587eb0a06 0xc1432b86590ff6 0x27cc1a38747140e 0x4140b7816b021a) (w 0x14fc19181e902ca 0x14fe16e82e105ae 0x27ce0b2894d185d 0xd0c3ef453f8a7e))) (q (q (w 0x59449f4a07868e 0x26f229fc53f140e 0xf244b94a11802a 0x25364a68b1c9433) (w 0x289e18286570515 0x24fa29fc35b0a7d 0x544d84a07940e 0x1ab619e86ac9363)) (q (w 0x111c2f948ff91fe 0x2c00886d08be7 0x108c5584a298ef2 0x1de400a8a28946b) (w 0x290600a89449453 0x20940f481ef0016 0x2c0088a40948b 0x95c4fb4a41904a)))) (q (q (q (w 0x28d63378a34948f 0x2512524c53f11fd 0xfc44ff4a4b810e 0x293e2f185e7149b) (w 0xcbc52ac2fb0455 0x24b417389ed03a6 0xb9a197c53f0546 0xa8c29f832f039e)) (q (w 0xcbe0438a7e85cf 0x82c19781bd0455 0xb8c4968a41040a 0x292429f82a305ce) (w 0x1c0451a882a85cf 0x8cc12a8257130a 0x2904522822b0462 0x1f8419f87fd125a))) (q (q (w 0x16a42b88b0a865f 0x293c41549ed8cf2 0x2924117898513da 0x75c0e98195125a) (w 0x27b629f82e3105e 0x39451ac13302b5 0x14fc4f68826948b 0xcfc48287fc93db)) (q (w 0x56c29f892d0fc2 0x8c40f7819301d2 0x29244f6832f1036 0x24b43f0833f0ffa) (w 0x21c0c94a6f8a7e 0x24b440d8a6f0102 0x14fc52489ed065e 0x261429a8af694df))))) (q (q (q (q (w 0x19640ad882d1042 0x4cc18281db0cae 0xcbc14d8a6f01ca 0x1f8419f87fd13da) (w 0x14fc4138a490cf2 0x20452542e785ce 0x7ac0438184865f 0x27b612b822b045e)) (q (w 0x1ff2525c4210a59 0x29be3f0833f0cae 0x286440e4a77905a 0x4ec3a5882116b6) (w 0x1c0ad815d0222 0xb43fe80e9010e 0x24b43f081bd067e 0xb9c0e7853f1492))) (q (q (w 0x2a2608b8a1885cf 0x2a2e09981371289 0x1f840dc833f0ffa 0x292c4c24a8d925a) (w 0x1d2c380815b0a06 0x19bc0ae8163020a 0x29241738a8d0cf6 0x10845f94a8d8a7e)) (q (w 0x1ff2547c67b0cf2 0x2c245458c7b11fa 0x26140ad8b21013a 0x140c33d866f103a) (w 0x1d2c38085031496 0x19bc0ae8163020a 0xb9c524853f0cf6 0x2f7c1ce409d951a)))) (q (q (q (w 0x23f6547882085cf 0x2a363fe833f0fc1 0x27629f809d1051 0x2a4e0e981cf0455) (w 0x20c254ac3890ad9 0x309a04ec53f013a 0x2a3c45b453f8c0a 0x56a54bc88d10d6)) (q (w 0x13dc5254a9d810e 0x2a9654786fc9497 0x323c33d866f1895 0x27419c833b1492) (w 0x2b2632c87ea958b 0x56c0ae8747158a 0xcdc19c87df1492 0x1f7a562c105013a))) (q (q (w 0xce456283370606 0x1e4c5054acd813a 0x195c11887f7005a 0x21c09b87e50222) (w 0x320c46e84f7021a 0x4ec3f581250e8e 0x2b1452483370fbe 0x276566809d0672)) (q (w 0x8a60e981cf0451 0x2376210842d10c9 0x282e27a84f70ec5 0x200c3a48a19100d) (w 0x4dc09c8a49901e 0x4d45244ac58222 0x25ea524c1110266 0x1e74374878f1432)))))) (q (q (q (q (w 0x4445628a490dda 0x2b1627b87a49493 0x1c6a566c67b11f5 0x1cc2568c761097a) (w 0x1f5256cc88b097a 0x19bc57e4b0b9432 0x45c6344b1d8cf6 0x205425e8b1c9643)) (q (w 0x2c9e39288030dfe 0x200a598c8fb1021 0x24045464afd95fa 0x21c04089be951b) (w 0x2a341ad822e937f 0xcfc62e4b5f937e 0x3c63d49bd937a 0x14f42ff80be96cb))) (q (q (w 0x1304325856701aa 0x5c00484a318e6 0x1fcc55287e6971f 0x203c54786fe954b) (w 0x2eb6552833f1006 0x275a5f0c4f70e91 0x55c5c7845d175a 0x59c5b2805f011a)) (q (w 0x2a3416c809d02c2 0x202a5afcb5f01de 0x2d9600a8c5d067e 0x2c7625184a91639) (w 0x275c08b84f709b1 0x1d1c58e844108ba 0x3bc546867b02c2 0x1ec37e833f1266)))) (q (w 0x2e3e19f8215045a 0x2e3e5c789bf0459 0xb7c19f8c5d04a6 0x5025f5ca8d05b2) (w 0xa455e815b09d2 0x141830a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(27,95663820357678),(28,95),(44,4888645088677190119349292484395146),(59,792729752825897095),(62,562982392705753130),(71,62871780463815627174445190),(78,12416393279),(85,1040445326933213319),(102,73752592536779443454320793),(147,4722659250934311673873),(152,707150362641645626),(160,35726937634748104863230726902924820618),(163,1115162498626862568999740453831568170053509146),(166,117657945956491),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(198,14905419600110310195234),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(208,107214464712872),(211,17115838850114959986196219847254360074),(215,8486470663288824971407),(217,10847144907794660253702),(221,95668787273862),(222,126455112851590),(223,126455515504774),(225,1213336651434709854225462877293230616804341222807568832172872042143816),(242,2170465435547780508135207559380998),(243,10994736874783114616842),(248,102266259734699),(249,95669055742090),(250,102266125508746),(255,716158662817660982),(256,2271899778577775247328590166507581),(276,833262149740863630),(282,117269494144196338226946082),(292,123616834470152191827386402),(319,11289920813158069854226),(320,11289920815357093109778),(322,9003105606938620502163),(323,102266662445202),(324,133053390684339),(325,133052988022930),(326,133053390676114),(330,563001636373930013),(331,1427416492866919709398011996156749585058431042),(332,174245343485126068015606331356558073069634),(360,8855477601807164031120),(371,69823804974949734867583110),(372,136352328261784),(374,136351858401432),(398,1012672734756945604285477224482),(407,7084337941660231131200),(423,562985691509096496),(441,14794739153262386675778),(454,12027736550504451858438),(462,963883583378350214),(463,1035941177416278150),(464,69521130771167260737863874),(481,8892371093803075444872),(486,4243174525351855054918),(490,66499000698578074529382538),(491,119860459298954),(492,35667370430758769427669039),(498,1116928445541433369),(508,113808983597131),(510,9187568545176003158217),(538,1085481323341619342),(548,12470404365078758055954),(549,132506990485680),(550,12470512453668838203410),(560,1089990970954121427),(561,981902380739747986),(562,1089988771796639890),(563,1089990970819895442),(564,1089990970954113170),(568,1089990971155439762),(569,1116980128896458806),(586,531473140380385302),(614,9187505488733100589209),(615,14563532854),(623,134706416214162),(624,1121528813870399654),(625,75264192533103265773797458),(627,8043748777478558138458),(645,14832844956),(646,1094495120471548054),(647,1121530462130905240),(657,508963937799643153),(664,3947882487940049682479),(667,194620672491619),(668,194621209362531),(669,1884387),(670,16242204866),(671,4722929499351238017053),(673,13429734148749316948012),(684,127008760782983),(697,9187564043226314367183),(698,13282160193960348811304),(699,13282196222757367775272),(700,13282196226605859799080),(704,1121523315976626377),(708,1040455772025503878),(709,1117020816129196200),(710,1117024664621220008),(714,21270183525948022788615549289702842450),(722,4058765635257266298927),(725,119305602203679),(727,13282155690358707970088),(729,16108069036),(730,130307430523052),(761,4353954082180255375410),(771,13724918087124272185396),(772,130305953980554),(776,136355885498580),(777,136355885498548),(778,134706416484532),(779,136355885252793),(790,117572463712091412198244406),(792,1085495067505336465),(795,132506722107595),(796,38690238458672699398389817),(797,299615645720173218365675388976),(814,134706416484541),(822,72846267097940547285344390),(841,14351864145614343323654),(842,8486466158039661658246),(843,2312442300355490579888528234397714),(844,14315123789751604543522),(845,15089887040847405711394),(846,3350797),(849,14499591230488700059682),(850,2150183021712667094620374800023562),(851,14499591248083033849922),(852,869293696008290350),(853,118479158076802384079274038),(854,10603733055),(855,3186983),(856,14905428604010761609222),(857,1040450275608092807),(858,3350827),(859,3186995),(860,963869287847886934),(862,80273610948675),(863,2028448957264014187361744988487686),(864,3187043),(865,3318099),(866,14942313105852063088706),(867,15052993570294320398402),(869,35666521691354353029759001),(870,3187027),(872,711649014735487006),(874,1035908187906162790),(875,1089951383434608754),(879,13318999609771288756258),(882,1080944184179867760),(884,702641815480746012),(885,1116972981198831736),(886,80273610948714),(887,136355079839911),(888,544971292731129894),(892,4612167936026263920666),(911,684627416971264024),(921,8412683685342639022215),(929,62127709175822),(946,414381198463688735),(947,1044962121035858055),(963,972895729025728659),(965,80273610948662),(967,837749804301860922),(969,7969961822627082592394),(971,8389353560),(972,396364600662482975),(974,927821796849270862),(976,14315123807345938333762),(977,981864992377716826),(978,517964540790104090),(980,544997684231471129),(982,423386198426705945),(984,32342566127358913182040143),(986,9187568547375831818456),(988,102266258841646),(990,98967590600828),(993,1040450275608486035),(994,1040449725315375251),(995,74962256293719262833090758),(999,1121523315976560841),(1000,4243246592293017018410),(1055,68915929865480813025755282),(1122,1080985420631179408),(1123,864786795631353905),(1124,1026942225639678146),(1125,113813011112078),(1126,131956831797359),(1127,4722659250934043238417),(1128,1117019161626460249),(1129,8486186887577791701081),(1130,1117024659184681049),(1131,571996609764096025585397456918),(1132,8412692696941886718105),(1133,74962293209726508034547885),(1134,131955220422673),(1135,70374650413087),(1136,11879637135),(1137,74962256293719262832951494),(1138,972895730972352647),(1139,1026940026280878283),(1140,68916778559838786648817806),(1141,121510666264714),(1142,8412670175645416308881),(1143,68916594069877852527411339),(1144,33249260347934903160397866),(1145,4722875425365827190831),(1146,1080983767806247005),(1147,8855139778499468304443),(1148,113808983597127),(1149,62128715923473),(1150,539799889515726353389410459662),(1151,12886196287),(1152,12482781247),(1153,131956831281259),(1154,842269348727054478),(1155,16644751479),(1156,15436030071),(1157,16644882551),(1158,38690238458686994794348569),(1159,33249407921889691860066318),(1160,576527279065849936),(1161,8043712770668483002454),(1162,7342646410684390293639),(1163,4353954082181329248306),(1164,132506722082992),(1165,118211527385238),(1166,563016481592762393),(1167,8523422700980246069390),(1168,927828394320977935),(1169,927837191353647150),(1170,102266997989522),(1171,4722929468561355661368),(1172,562985691509096479),(1173,1121528814205984944),(1174,12886327359),(1175,1121523864993988761),(1176,963850593868234838),(1177,716150961068228654),(1178,5866722219609308495918),(1179,5866722219609307922478),(1180,576496490458341424),(1181,70374918848543),(1182,119861130018911),(1183,102265185099806),(1184,4612231018861204095058),(1185,80273610948732),(1186,864771402066083904),(1187,1040449725382910154),(1188,125908511481958),(1189,8043496567099238236206),(1190,11678236735),(1191,981890280272363584),(1192,932356186829086879),(1193,62128715923535),(1194,7600896314770914394139),(1195,75264635363109006095352008),(1196,119861129699418),(1197,6862837375892594237487),(1198,35667554709024130031992854),(1199,136353267245134),(1200,117660630048832),(1201,792729753295634571),(1202,1117010368217661497),(1203,8322474071),(1204,136353803870262),(1205,1121530462063755417),(1206,136350046019614),(1207,932341891634380959),(1208,118211795427475),(1209,409868252249038874),(1210,8929021365024385925136),(1211,8929034874177625145458),(1212,8892375591904674709648),(1213,842260551895662682),(1214,788217356300238987),(1215,842269348257251467),(1216,14430003350),(1217,8412584591307564245127),(1218,864778549226750015),(1219,864771402066083903),(1220,58035339139943329923383359),(1221,932341340804694166),(1222,1117025761380720704),(1223,136352327721024),(1224,1085473625686343855),(1225,70374918905936),(1226,1121524408642306150),(1227,3948026620722459328591),(1228,869292043183980590),(1229,9187528005075795230806),(1230,842259997576028190),(1231,1035945575462789254),(1232,1080970025118711854),(1233,6973707026161670078602),(1234,131951999442974),(1235,113260301770782),(1236,85766269542459),(1237,6161743979463571816470),(1238,842269348726947979),(1239,864793938631483456),(1240,8412526042313250930856),(1241,85769021038653),(1242,576496490189815839),(1243,941365585442832528),(1244,986406526565638286),(1245,4722659250934311739417),(1246,6862999537922155364415),(1247,6862977012775716511807),(1248,842269899086741643),(1249,932347939015483531),(1250,4058499894839288782862),(1251,596757225119620152176533700742),(1252,66528238559257),(1253,74962293209726508034556072),(1254,16107036775),(1255,16711983288),(1256,132505715417264),(1257,8855414550312466382990),(1258,16107552879),(1259,119859250413631),(1260,131955691233424),(1261,4612231017210124427320),(1262,35666521691354353029660697),(1263,1040445877024571527),(1264,562985691710423069),(1265,1085489020191482032),(1266,4612194985665601749034),(1267,132506721845357),(1268,1085469226834428073),(1269,102266258841655),(1270,72844938756707060769087634),(1271,38690238458685343916367901),(1272,1121528814004134022),(1273,106114550276159),(1274,4722929496602325114971),(1275,7158129430352400441490),(1276,869297544769175725),(1277,4243174525351855054870),(1278,6174670911),(1279,15906472108),(1280,932356186828955783),(1281,4722929492202868924445),(1282,33249407921889691792883726),(1283,12483543103),(1284,16616688732438838669006218255830958086),(1285,10469744731),(1286,8596759265629327753272),(1287,1116979576859156510),(1288,8412553066109837049914),(1289,1116998267818156087),(1290,4722929499351238008861),(1291,6862981525173181923466),(1292,3948013102774872154138),(1293,68725584248858),(1294,4722929499351238279228),(1295,4722929494952654897212),(1296,936862532081139847),(1297,4612231018861203963954),(1298,968388282986668167),(1299,6936818043812565958802),(1300,810742502202261534),(1301,7158124910807975280774),(1302,35665710034614558912618518),(1303,53199193063014718004224026),(1304,102266461053066),(1305,52896777140706607834316860),(1306,842260551560224910),(1307,73148055835491134084399250),(1308,72846488431803294284234808),(1309,1116976274834137143),(1310,4243246591742992531498),(1311,1121529363693240532),(1312,864790096045736000),(1313,8892199940523017183388),(1314,842260551761551502),(1315,72844938756707061037490322),(1316,62265546477415605148835898),(1317,4722789871267698941969),(1318,15906513068),(1319,132506721845420),(1320,316950433453563861357451206681),(1321,1085473625619234989),(1322,851283145722814630),(1323,73148055835488931839885447),(1324,4722911454162846146608),(1325,72543260848257297793810571),(1326,35667111987164711735410735),(1327,873796744135131270),(1328,4722659250934244638749),(1329,35667554709024130099240998),(1330,4722875450107657322513),(1331,7084261359569871495198),(1332,8892127876879786115216),(1333,1116999922856960055),(1334,4353949569234174959671),(1335,133603548201023),(1336,33249260347934903160397838),(1337,4353683833214512390169),(1338,35667554709024130099240982),(1339,105560767201343),(1340,8486290489062865330310),(1341,5571448169104933314598),(1342,113812541137055),(1343,103915594293390),(1344,96218677321870),(1345,4722929494949836054545),(1346,1103514963975757970),(1347,532376785629966612291304644742),(1348,3948013102774872399901),(1349,7084391984856363483200),(1350,12886425663),(1351,3948013102774872055822),(1352,132505110683753),(1353,101716571013289),(1354,127008760971335),(1355,8043708225834551746574),(1356,2312442308819152052944432278290450),(1357,927808051544481870),(1358,788217356300238983),(1359,8596759265629327523896),(1360,1080959577744744497),(1361,1080943079768596527),(1362,7600707126746683981838),(1363,9150449786876590481433),(1364,932336942758183047),(1365,968389382498336903),(1366,4401802874728299242425065558687891),(1367,74962293209726508034818248),(1368,4722929494952654798896),(1369,120409408667706),(1370,1040449725315760270),(1371,8043744272225300602907),(1372,38690238458686994794741816),(1373,7084252354570109820987),(1374,118211594215559),(1375,8412710712439907877058),(1376,8080606258271045804187),(1377,936862535503962271),(1378,517963990765379610),(1379,6161707950666083065870),(1380,12550094902),(1381,66196326364169217751867527),(1382,62128313065489),(1383,8855301946026721869968),(1384,1116978479696125980),(1385,1572993),(1386,977398780709625990),(1387,576512435524657177),(1388,1117012564556595289),(1389,4611978784842115702810),(1390,4722911481653858385982),(1391,563014831990095934),(1392,127007620407462),(1393,270248416054075421),(1394,544971293200973880),(1395,4353940568632795340862),(1396,8892326053408620945593),(1397,563012083009732682),(1398,1121528813870252208),(1399,576529476142719024),(1400,132505110650929),(1401,37782879889577333607358493),(1402,1085495068847743184),(1403,4058765635258407313450),(1404,571997214079711165617330774162),(1405,596757225045783636285458874541),(1406,62266542475461257706553361),(1407,4722911483302722863129),(1408,3948026620172099510298),(1409,531472589483401241),(1410,1040449725517127830),(1411,64987437582162320977649798),(1412,114363102093451),(1413,52591630816476792503902234),(1414,569518614656042153484305891522),(1415,4058707078016749789201),(1416,35666780062882018712018975),(1417,576512435457556509),(1418,576527279065890841),(1419,596757225045801650684908077250),(1420,1040455773166624934),(1421,576529478089113629),(1422,7933045790085529198609),(1423,932332544376094859),(1424,50033282474013),(1425,1085463728604979342),(1426,4353823445353052389407),(1427,74961001712418480405864506),(1428,118761685926023),(1429,113813011087441),(1430,4612095881731566354463),(1431,114363102478471),(1432,8855274876594228248593),(1433,6825871834553210798184),(1434,932356186828890247),(1435,8043712772873949134986),(1436,38690090871222504845139993),(1437,69521204589670402503540930),(1438,4722875450107926011952),(1439,119305602318428),(1440,35666780062882018711822361),(1441,562985691509047338),(1442,34760417766588171598618703),(1443,50583642456138),(1444,2515308503280075497729613917339700),(1445,9187564043225576104141),(1446,1121523315976634537),(1447,70126220951341723301773506),(1448,1040455772629418119),(1449,1121530463808970968),(1450,576529478089138256),(1451,4722861935459813539895),(1452,3357586677030984171551),(1453,65894095012852749934117002),(1454,4612217503662865915966),(1455,616559126189945720787329867839),(1456,1121530461929537689),(1457,3468402267055859392541),(1458,6862999537922155372607),(1459,770149625167831090),(1460,106114683740217),(1461,1040450275608510671),(1462,1121528814205984976),(1463,4722659250933976137753),(1464,48383880863775),(1465,4353949547791886106646),(1466,4353683833214512390166),(1467,51683221241921),(1468,70377133531224),(1469,4612194985665601798224),(1470,4722875449008146145360),(1471,50583642456090),(1472,4722897966455855898686),(1473,4722861930511541452855),(1474,977398781045178520),(1475,8523377664984039940300),(1476,981899081869263046),(1477,132506722107596),(1478,4722911454162846187545),(1479,532370438437367735812958445627),(1480,1044962122311327951),(1481,9187573055923462799573),(1482,981904030141407383),(1483,810743601982406702),(1484,8043618171440365387911),(1485,9187564043226448634064),(1486,5050916748228390361472018302877756),(1487,14563647579),(1488,64986920911189875035816070),(1489,9187347845151943131182),(1490,72845455270019982500266044),(1491,72845455053845548904185905),(1492,3468402267056396263453),(1493,38690238431651101231513651),(1494,7600896307069970800654),(1495,4722897969754390782014),(1496,837765749099683982),(1497,2271889873848535090615370251567138),(1498,1085481873164476589),(1499,1044962121573064870),(1500,3948026620171965292614),(1501,38690238436165147829960747),(1502,4243174525901812195402),(1503,1121528813870399686),(1504,616566985868164851538708725954),(1505,75263602093183217221468220),(1506,4612109406825642975261),(1507,968389378673074311),(1508,7301984406539018407394448899768392),(1509,9187523509179930837204),(1510,972895731106177177),(1511,950311204596441162),(1512,118761684885575),(1513,8929206035155875692742),(1514,1085494518957662409),(1515,8892357580805304344770),(1516,896281202871492633),(1517,1121523865061171369),(1518,4722929494951781965841),(1519,127008761258150),(1520,837755298839748666),(1521,833236304170303548),(1522,1040450275608019079),(1523,133053592002706),(1524,134706416525492),(1525,5050852361748035344692005300592699),(1526,8929206035155875668169),(1527,8929264583050610270409),(1528,132506654998729),(1529,33249408066022474269712398),(1530,576529478089048093),(1531,8412710713539151020189),(1532,576522881019379791),(1534,1044962122310992040),(1535,136905573728345),(1537,75264524651118265860980930),(1538,9187505488733838868674),(1539,119302380855327),(1540,9187568547375093317812),(1541,70126220951343373106135234),(1542,1121523863249158325),(1543,8523413693780991524998),(1544,75264561580636860640370904),(1545,9187568552323634102473),(1546,1121523865061171353),(1547,1085495067505270953),(1548,64987400652645378418655366),(1549,41377110001486974984885928550029836347),(1550,69521241478653850850771138),(1551,4612194985665601798223),(1552,75264524628591471295561922),(1553,35667554925223303713710150),(1554,136354006221005),(1555,576529479565279261),(1556,102266997989527),(1557,1121515068766748853),(1558,914325292021031050),(1560,576522881019379729),(1561,8929206035155875651785),(1562,95668787273871),(1563,51683221241919),(1564,950366185211486346),(1565,1085485721589465289),(1566,8412710712439840768194),(1567,1094493471136465043),(1569,8596759261230744076336),(1570,13825335350),(1571,563001636575445057),(1572,136353335009399),(1573,576512435457490973),(1574,68727597654041),(1575,65894168840374084862853258),(1577,68916704750337343626526855),(1578,136345414975513),(1579,70374583304217),(1581,932341891634380945),(1582,98967590600758),(1583,79170273665078),(1584,1044962122311000233),(1585,16107036726),(1587,8966158069548157419667),(1589,1085463728873414798),(1590,1085463729074946190),(1591,968361341193633846),(1592,986375739837407374),(1594,932356186829086859),(1595,8892371089404827590823),(1596,1035924132972314758),(1597,837765749099577482),(1598,936862535235526815),(1599,1035945575462789271),(1601,842260551895662646),(1602,869298643206905910),(1603,128108541042822),(1604,62128581705807),(1605,1040428282691272873),(1606,869298644482064438),(1607,716150961269555246),(1608,1080943080842584118),(1609,3948026620722459303962),(1610,69823878752919380542677186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577883,get4 s2577883 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577883 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c48f8a890fcd 0x2407789b9037a 0x1fcc0b087470282 0x31745f581eb044e) (w 0xb7c19f87ef0fca 0x13a65af8a8d05b2 0x6f40ad891f1491 0x2a26405800901de)) (q (w 0x26f411681eb0281 0x58416f82d91512 0x2a341ad8b5f1002 0x312c4eb414189d2) (w 0x200c2108b1d08ba 0x50404689bf02b2 0x5840b387490dfe 0x13a4546867b0cde))) (q (q (w 0x1ee41a087de8283 0x5060a084e993d6 0x19543fd8a150fed 0x275a4dfc33f0cde) (w 0x1d1c33789bf1626 0x1fe454684bd02c2 0xcfc04e87230282 0x23457e49bf8cf6)) (q (w 0x12f44f5867b0cde 0x6f400381f4942b 0x28541174a89839e 0x27439282ed1512) (w 0x28563ef89eb102a 0x2bf2544c08d164d 0x8bc0dc81f5150e 0x19ec3378a151512)))) (q (q (q (w 0x2543ef89eb05da 0x1c940a08815097a 0x8b250ac09d137e 0x1f7c4f58a151512) (w 0x2744df8141012a 0x285412f8b30942b 0x1f7c4f58a8d0cf6 0x1c940a08815097a)) (q (w 0x1bfa0a0c09d137e 0x2a344df814102ce 0x1ec04080188283 0x59c4a249bf810e) (w 0x27ae3c580190672 0xb9414d82a30609 0x2856114822d06b6 0x3c40aa89eb03de))) (q (q (w 0x2a1e4df8141013a 0x8c455e802d146d 0x28de0ad813b0cae 0x56c09b89eb0606) (w 0x27ae0a089bf150e 0x1c2c25484f90a55 0x2f432c84a30e32 0x2a1e33d866f060a)) (q (w 0x2f3c544caad0945 0x1c6438584f90792 0x27433d865905fe 0x2c4a556c7110dea) (w 0x2a1a55ec67b0cde 0x5841ab86f5155a 0x1c1c37e83390e02 0x3bc0ad808d00f6))))) (q (q (q (q (w 0x27ae0a089eb0266 0x219a543c0f11539 0x27f254ec889151e 0xbfc5444aad8842) (w 0x2a1c0c280ef013a 0x22c257ec14103de 0x229c45a87370f52 0x19bc46e852e8f53)) (q (w 0x134c4e88b278cf6 0x21a2598c09d0952 0x16a45568b7d11a6 0x234456888d50a06) (w 0x1ea454b88dd164e 0x159c59884a5138e 0x19bc175819903ae 0x22023d4c09d0582))) (q (q (w 0xb7c00a885f151e 0x234e04a809d02f2 0xb7c46988950029 0x25404e87a902f2) (w 0xce43f947a981de 0xb640bc48d39052 0x1faa4e3c095013a 0x24344344aa5954a)) (q (w 0x19d43378a8f0e5a 0x222a556c09d0582 0x2745568731123a 0x2a7602f8a9d00be) (w 0x22d439b891d1165 0x271c5528a97153a 0x27ac04a809d0f52 0x17c0a0865903d2)))) (q (q (q (w 0x56c1138223011a 0x117c29e845301de 0x7bc543818515fa 0x19bc52547a98282) (w 0x29f441a874f0cf6 0x19644f587a9107a 0x1d3e0a083030282 0x1ea616c82df0015)) (q (w 0x1fac3f98a190fcd 0x3bc4c3491d8e8e 0xce4552498782b6 0x17c04a898511fa) (w 0x2a1c4c3808d11a6 0x27ac3a7812502c2 0x1d3e0a0865903de 0x21c1978339126d))) (q (q (w 0x20450a48d3842a 0x28dc4c448fd826e 0xa6c151830502aa 0x23f4469822905ca) (w 0x8a604e81410e9e 0x55c182829b144d 0x8a41ad8357045a 0x1d42114c1410e9e)) (q (w 0x23433d866f1626 0x128c254816102b6 0xd5c18280ef017a 0x8a40a0874f0266) (w 0xc1405e89eb163a 0x1d3c1ab80ef0266 0x252a47ec2290282 0x196405e88fd163a)))))) (q (q (q (q (q (w 0x27ac10a8357060a 0x504099815b0e9e 0x261247ec22901de 0x4cc0ad89eb163a) (w 0x23f411480ef0282 0xa8c54982e4926f 0x23f449b80bd060a 0x2743a782290266)) (q (w 0x192c5c842298282 0x8a4496474f8f86 0x31741a28ba291fb 0x119a49bc2df05b2) (w 0x2f4513494b8cae 0x2b343fa4987860a 0x26264d083450dfa 0x12a43258c051232))) (q (q (w 0x8a449b819d0cf6 0xdb447e816706b6 0x255c02c8386938f 0x142c619840d081e) (w 0x14f40498c0f0c2a 0x114c22f84a502b6 0x1661b6800901de 0x12944f5c02702b5)) (q (w 0x7b402c818501e2 0xdb40ce89870412 0x1f24585874480b3 0xd1448e47c98f9a) (w 0x6441cb87c98f92 0x55409b8133094a 0x5044e380590222 0x59c114893705b2)))) (q (q (q (w 0x19641b688fd06ae 0x3c44f540598282 0x139c55e86e8923b 0x3c42548a2703da) (w 0x196425384a101de 0xb6449b835700b2 0x271e0a0822911fa 0xbfc0c280ef1511)) (q (w 0x2bec4c442ff83da 0x128c25484c10c96 0x247417f8a2701de 0x27433d89c706d2) (w 0x24dc0ce82d90282 0xd5c0b3835b0452 0x1f2217fc05911fa 0x4cc4c081911556))) (q (q (w 0xbfc0888155026e 0x24dc0a080590cb2 0x252a02cc22911fa 0xbfe25384a508f6) (w 0x16647e816100b1 0x1f263e683450fd5 0x24de182829b130d 0x1f743ed890d0fb1)) (q (w 0xb0433a866f0e42 0x140c58a490d813a 0x1d1c3fc87fb1297 0x19ec33783450e46) (w 0x50432b890d013a 0x23f40b080590452 0x1d54281888c80b3 0x2a6c43342299416))))) (q (q (q (q (w 0x19d4337864091fb 0x261e25e89da921b 0x12cc33a866f14a1 0x1fd41a287d69313) (w 0x1fa41a287ca8faf 0xc1405b8a26938f 0x1f6425889fa93b7 0x1c8a4f5c67b0e42)) (q (w 0x8a433d866f15ae 0x27aa505c92d02c2 0x282c1a2872101ba 0x27ae32c86570f92) (w 0x1fc2505c67b186d 0x27ac4e34a158a6a 0x1fe24f5c09d00b2 0xd1437e4a37943a))) (q (q (w 0x30c437e46fb8df6 0x292e33d866f04ba 0x1b42528c2830609 0x3172544c78b068e) (w 0x2d5254bca29068e 0xce462e4a9b885a 0x12c45054a9d9482 0x1d1c19c874a9417)) (q (w 0x2ab606e8494954b 0x2af63f583391041 0x2b3641883390ff5 0x2b4637e83390e01) (w 0x2b5e3fa83470efd 0x1e0425e8a0f1219 0x14cc2d0490d8f06 0x19ec337894a95fb)))) (q (q (q (w 0x128c59480f29297 0x2c560dc822e9617 0x14f42b34b1d8ab2 0xa41174b278cae) (w 0x13d43324b298046 0x2d7e1c0843c9663 0x2a4c117804103e9 0x73e0e981cf032a)) (q (w 0xd425bbc03916ed 0x18943b44b7d8d22 0x2f3e3488b6e9747 0x2fae14d89911299) (w 0x1dea5fdc43b070d 0x18842aa4c018af6 0x2f4c004839e985f 0xe46234c3188ce))) (q (q (w 0x75c1df858c986f 0x13d43bb43bf8c96 0x311e2c185669883 0x31461ce800908c5) (w 0xcc6198819b0665 0x2e22199c6831661 0x2cc61d0899f07d2 0x316634186891185)) (q (w 0x31963fc84b30e45 0x8cc12f8a650fe9 0xcd2532c1670dfa 0x1fa40a086510556) (w 0x31a619f82ef140e 0x2e3a639c02d0f25 0x29941ae8c69040a 0x1fa40a086530ade))))))) (q (q (q (q (q (q (w 0x19bc25481610962 0x1efc19b87e10cf2 0xcfc1778a070682 0x29961de858c8283) (w 0xcfc391814118a9 0x12bc258873c8283 0x31a625e872e971f 0x320609a81390305)) (q (w 0x31a65c78c6910f5 0x216264bc3c9116d 0x2cea64cc72d0962 0x1cda64dc4a10772) (w 0x12c439d4c9d8962 0x3286020822a993f 0x2a32651c40d073d 0x5060a082ef02ca))) (q (q (w 0xbbc0a08343127d 0x1bdc5ee87408283 0x2c1a1a1c16f02d6 0x3284117493f810a) (w 0x25b43148c00960f 0xb64514496d8ed2 0x29545034bdd85be 0x7540e8822e9803)) (q (w 0x32960778a2a9943 0x232a21ac37b0869 0x293a653c37b07ae 0x9442ec4ca98b0e) (w 0x12841dc86528bb3 0x32b604089c09957 0x2922657c13702b5 0x60c53e815b024a)))) (q (q (q (w 0x28d61778a35195e 0xe142a484d10c99 0x1e721c2c37f0a9a 0x207a524c18314fa) (w 0x3172657c7e90672 0x1f9a658c26904ca 0x19f2659c7f5083e 0x44c1794cb5920e)) (q (w 0x1f9a65cc317196f 0x170c33e4cbb80de 0x243e2e1890e997b 0x1e2a65fc30d06a5) (w 0x1342660c0e501d2 0x14f2661c37b0702 0xdb461c453d86de 0x2e5624d8b949873))) (q (q (w 0x23fa616c03d1859 0x152c2da4985930a 0x30f61b58c3c8b6b 0x2ac2577c68515dd) (w 0x5441f4ab18d02 0x331633f8a1c907f 0x27ea50fc681143d 0x234c49649fb8a32)) (q (w 0x26f65b289bc91a7 0x2f123d8c51b0f61 0x146c5794b658a3a 0x2f161dd8bec95e7) (w 0x2fba5a2c51b1689 0xdfc6094bed898a 0x268601c89a09827 0x32aa5fcc68d17f1))))) (q (q (q (q (w 0x144c3d64cab898a 0x2a661b28a988f5b 0x2a0a49fc007127d 0x18ac59c4a838d1e) (w 0x32a60ca8ca89673 0x2bea663c67f15b9 0xdec5864afb833a 0x27be33f89ee961b)) (q (w 0x19925d7c68d175d 0x1a245c64cc98d0a 0x332e28c84dc971b 0x14b226bc51909ad) (w 0x1a0c6134ccd8a22 0x2dbe19c8b6e984f 0x19f2629c00d18a5 0x5ec0d34ccf866e))) (q (q (w 0x2d0628f8b40834f 0x14ba668c5b716f5 0xce45e74cd38d12 0x335619d88f2979f) (w 0x28e21a1c68d0685 0x187c46b4a398d16 0xcde19b8c1a91af 0x138a60dc5110a55)) (q (w 0x2407c44e38c4a 0x68441f40f581ea 0x20fe46988fe81f3 0x30ca1e6c5190799) (w 0x196417f44c5898a 0x234e28a8bf885ff 0x254a5fcc5c1183d 0x67446d49538a2a)))) (q (q (q (w 0x2fae14e8bea91b7 0x2eba57bc5c115ed 0x146c5c045158a2a 0x307e3418bf4975f) (w 0x333a5adc08d16b5 0x14645de4c338d0a 0x2ef63478cd48a33 0xcda1a1c1650685)) (q (w 0x1a445ce43378d22 0x333e4b48cd2973b 0x2f1a508c80b1421 0xc7c6644bc78046) (w 0x19ec337852e99ab 0x13e466241418282 0x336632585e299af 0xd725ccc0071731))) (q (q (w 0x1245184cdb85da 0x10541178a318462 0x97c6484cdd8836 0x33743f3822f04ba) (w 0xbbc1a087bf151a 0x317a648c141067e 0xbbc5038a8d02ce 0x321a62fc141067e)) (q (w 0x1bf266ec02d0ac2 0x1fd466fc167085a 0x337454685e719c3 0x1f9c0a0841b082e) (w 0xbbc503833f18be 0x97c6704c5f9922 0xbbc5038a8d18be 0x50419f83410f7e)))))) (q (q (q (q (q (w 0xbbc5038141191e 0x2c6a0a0c33f0682 0x1c6219fc67b0cde 0x1d421a0c86b0842) (w 0x7d262fc6f50842 0x32460248c8f8412 0x323e1158b07191d 0x2542670c37b13fd)) (q (w 0x293a336cac30cda 0x307c43e4ce38ade 0x152c2f14ce58ea6 0x17fc29e4ce78a92) (w 0x33a6206856c8bff 0x267a670cce10b15 0x33b65ad8ceb994e 0x1632677c04513ed))) (q (q (w 0x309a2c6c56717be 0x309e18b8bdf8c0a 0x15da678c4f9143d 0x8cc55845778dbe) (w 0x33ce08b8c928dbf 0x1b42665c4471995 0x28aa67ac08b010a 0x260c0088cf7802a)) (q (w 0x260e12982590342 0x2c00880150dd5 0xb9c2b64cf99142 0x13b41fa805c85cf) (w 0x12521fac3d30096 0x181443e4cfb8712 0x56a67fc87919fb 0x13d44184d0181ae)))) (q (q (q (w 0x1dac52a89909a07 0x293a682c25f0282 0x26c46828d0783a2 0x339c4c889f90642) (w 0x34160a0876b04be 0x1cc3b98a8f0ded 0x17c0a0876b1386 0xbb44f8822a9a13)) (q (w 0x195c48649f183d2 0x242486c1410ed6 0x26c2b28d09081a 0x179c16f81bd045a) (w 0x2f740f489f10456 0x196429e8777121a 0x27438e82c10cae 0x97c0a0876b0efa))) (q (q (w 0x7a45238a26921b 0x291e00680090336 0x1e0c684c56f15fd 0x24345238bdd149e) (w 0x1c7416086750cde 0x5043b58357013a 0x168a486cd0504be 0x2d40794d058792)) (q (w 0xbec683822a9a17 0x343618389909a0f 0x26444fc8d071919 0x45450c4d0784be) (w 0x10dc3f387f31592 0xd1c3a38a0702e2 0x32a466787f89433 0x2740738991191a))))) (q (q (q (q (w 0x97c33d841b1432 0x28664868347140e 0x1fec2c38969067d 0x2740738991191a) (w 0x161c62a833e999f 0x31564c88c8d0ff6 0x1fec687c9870ff1 0x195c54b87f705b2)) (q (w 0x315416081d713e2 0x28642f38ccf0e46 0x2ca448683470e8e 0x343a4f8ca0704be) (w 0x1fec0eb8a9705b2 0xb043fb81e9149e 0x264432b83050e46 0x281c4f8832502d6))) (q (q (w 0x2d4486834704be 0x19bc5fa49f1816e 0x140c49d4a198cf6 0x1bf43a384210ff6) (w 0x270c0b7816b0fce 0x27c4503878b01e6 0xd1c12f866f1652 0x74452a49f1921a)) (q (w 0x199c2d385e314ab 0x5ac3a385030cde 0x26441838c8d0ff6 0x24341a38a07013a) (w 0x97c6004a9784be 0x30064f4899097eb 0x97c0ca81b517ea 0x19d43378afe836b)))) (q (q (q (w 0x319417f87e897eb 0x293c2b786430012 0x19d4337822f004e 0x1ea43fc82c113e2) (w 0x2a5c12f8ce7148e 0x281c0da8c8d1322 0x272a62ac90d068e 0x293c12f8ce719c2)) (q (w 0x1ea462a81b904be 0x264412f8ce7148e 0xd1c50381b5191a 0x10dc0b841b5921a) (w 0x8bc37784168f53 0x1fe46848a4e948f 0x544c882d90582 0x339c33a866f191a))) (q (q (w 0xd1c54b872304be 0x7bc54481e9121a 0x300262ac1b5140e 0x281c0f4825f064a) (w 0x179c0eb8d069803 0x97c62a8c010f52 0x281c4868347152e 0x1fec57987ea98ab)) (q (w 0x1f9c50383470cb2 0xd1c3a3890d068e 0x31543f98c65921a 0x2fd262ac90d068e) (w 0xb0416c87f919c6 0xc946008991002a 0x7bc0f48a8918aa 0x1c8c503825f19ce)))))))) (q (q (q (q (q (q (q (w 0x6d44868347152e 0x289c5f5830497eb 0x2fae503800f007e 0x1fac3f484f51415) (w 0x24dc32c8b050ff6 0x2fac54480910252 0x5b44c88a93037a 0x1c8c50389f1064a)) (q (w 0x6d44868347152e 0x6d612f822d0456 0x6d4632807f02e1 0x97c3f98bf5045a) (w 0x6d654b890d068e 0x243619183211361 0x1e920dac1b51299 0x27c608a893789f2))) (q (q (w 0x2292505c4231561 0x2a4e450889d0c0a 0x1bac4a1860512ed 0x2a4c0058011002a) (w 0x4400a81889527 0x60a54bc5470016 0x94c4fc4beb802a 0x185623f861497eb)) (q (w 0x300645e86051171 0x22c262aca1f1165 0x221c432875d15e6 0x222a632c77f117a) (w 0x1d1a667c76109f2 0x2b22671c741068e 0x19ec337852d09ea 0x6d456b86fd085a)))) (q (q (q (w 0x281c47f8ce302da 0x27f621689fc9593 0x5b456483470dee 0x23fc0da8ad719c6) (w 0x13d432c877699c7 0x281c564834719c6 0x1ddc1a387ea9593 0x281c27c865919c7)) (q (w 0x18143fc4d079592 0x1e02687c7f71a13 0x343e6878347141e 0x344616f825906b9) (w 0x344e3f383470ee5 0x345633d8675092d 0x307660e83690821 0x2b5a055c08b0155))) (q (q (w 0x341c47f81b511a6 0x346632b8a069a2f 0x2f740b881e918b5 0x281c47f835d013a) (w 0x34646874bdd929a 0x51468b8d1317ba 0x19bc33083071592 0xd0c0b84bdd9a0e)) (q (w 0x253433d8bdd04ba 0x51447f81b515ae 0x1f0c0de43439592 0x1fe45128d111512) (w 0x1c8c25884bd0fd2 0x1bf403f816f045e 0x14b4254841b085a 0xd1c52589c30a56))))) (q (q (q (q (w 0x281c33d866f0686 0xc1c47f81b515ae 0x253468b8d131a0e 0x1df41a387f28687) (w 0x2b5c1a185a90cf7 0x287a1a1c8ff036a 0x19646718a2589ea 0x23fc0da8ad7140e)) (q (w 0x234a1a1c67b0686 0xc7c50f467b8a06 0x2a26258833e9497 0x129c4c083b7157d) (w 0x94450543b78946 0x2b261a18784957f 0x2b5e1de83bb0ca5 0x293a5eec2450ded))) (q (q (w 0x12420a4c5b99c2 0x4f44fb40418082 0x338e5f4865299c3 0x341e16f85830c9e) (w 0x193a687c2cf13b9 0x19cc6794d1385be 0x344c16c8a9699e7 0x181466a4d138c9e)) (q (w 0x4400586ec99ab 0x61268bc895002a 0x1e7268cc0150016 0x217c00a80110016) (w 0xbd60a082f49a37 0x170c29a862907b1 0x171c2e188a687b3 0x1ee63dc80369a3b)))) (q (q (q (w 0x2ff268fc1130ea9 0x5042984d218af6 0x348e29a88828a63 0x1d9268fc11f1a3d) (w 0x6f45834d258792 0x8aa694c1911a4f 0x27ea695c1a303b6 0x22aa696c0dd0962)) (q (w 0x3643974d2f8c52 0x189415d4d3181c6 0x78c3f94d3384f6 0x18945314d358fbe) (w 0x346394a638282 0x47c3a04c73800e 0x36c3f44d37822e 0x1f9a06dcd310e46))) (q (q (w 0x86a5f9c7f317e6 0x4400c421b8282 0x149e01c85268033 0x4400a800b0da9) (w 0x544bb4d319122 0x34e6032821a92ef 0xf3269dc0390cf9 0x78c69c4d3d895e)) (q (w 0x10dc2f34d398b86 0x148629084069a7f 0xbca6a0c0e30579 0x3b40c24d438282) (w 0x160c5ed4d4581ce 0x1c16d80f29a8f 0x1bc4e24d49801e 0x18ac43c49c58b92)))))) (q (q (q (q (q (w 0x180c5ff4d4b8c4a 0x35360898d4297ff 0x15362a685490c99 0x231e55188c71055) (w 0x243c3f981ad114d 0xd3c414490f843a 0x170c4314d4f916e 0x1ec6354d518b92)) (q (w 0x21d42db88769aa7 0x355e27d86c49aab 0x1b1a18cc3190639 0x355a18ec4ff09f6) (w 0x77410c4d5789fe 0x14e636c853883bb 0x14ba36cc1b916a1 0x19c421485d50762))) (q (q (w 0x32842c645d58ce6 0xb1434d46738ace 0xf143b242c5859a 0x1e603c89de859b) (w 0x8b24e0c0731381 0x7345fe4b51810a 0x35661e98c3897fb 0x356e332863306a1)) (q (w 0x1d46aec3d30829 0x35862818a1e9abf 0x2bba6b1c11b0d25 0x50433e4d658466) (w 0x35a62bd864e9acf 0xd42623c1b7188d 0xc3c3428d6b8282 0x24ac1048a4e9adb)))) (q (q (q (w 0x153c43b899b1adf 0x27962db89e49ae3 0x35ce12d82570d71 0x266c6b882210acd) (w 0x50469d4d7590e6 0x16fc6bcc6851aef 0x1fa46a5881f10e6 0x194c3058afa9af7)) (q (w 0x8cc4cd8d69149e 0xd4449c82c112ca 0x16dc2df887710e6 0xc3c34281411072) (w 0xbca6bec875103e 0x24a46b382b18562 0x21b449e811f1afa 0x1a143f481410caa))) (q (q (w 0x35f63ba881f061e 0x35fe40f89290ee9 0x10bc1e782250829 0x194c2b384cd1232) (w 0x170443b899b10b2 0x14f46bd85b70b7e 0x20e443888750cb6 0xb2439789650582)) (q (w 0x207c4028d7d1afe 0x35f46a58d790fd2 0x35ee402881f0fd2 0x504179815d156d) (w 0x35f61658d6c85e7 0x13d43cb8bff0cc9 0x1a141a882c112ca 0x207c1878141103e))))) (q (q (q (q (w 0x2ffe402865510da 0xfd2179c30f05e5 0x29240ae82571902 0x31c41168a850732) (w 0x31ac6b48bbf0ace 0x21dc4cd8873011a 0x16dc2df8d7510b2 0xbcc43a853d0b82)) (q (w 0x1cbc01c8c331072 0x35b416089650592 0x21e413d8d4b103e 0x20146bd8bff0fd2) (w 0x11ac1d58a9885e7 0x1364295852d07ba 0x22c49880a51436 0x19dc335886f010a))) (q (q (w 0x1ae21fac4f5023e 0x18a46b34677865a 0x504517493190e6 0x2a160d1822a945f) (w 0x106c6b88a470bcd 0x13d41fa852d045a 0x21cc2e088590cd6 0x16dc43b825f0b7e)) (q (w 0x2db443b43f590ea 0xa6443985a70b52 0x106c483861f0c52 0x14b433e83c70756) (w 0x1a0c27a8a1b0a56 0xfd43f4886f106e 0x21b449e8875023e 0x20140a085eb0caa)))) (q (q (q (w 0x350a1e3c77505e6 0x32dc3a943f584f6 0x2b7a49ec14102d6 0x2b7e0a08a478072) (w 0x21d25ffc7e91a96 0x97c6aa4c338b6e 0x5045b3822c996f 0x5c4195867696cf)) (q (w 0xb3c4c8887b1952 0x2d9c03f8b750582 0x1dd449e872f01b6 0x170442c87e904f6) (w 0x32dc43a85b710ee 0x20143f488791a96 0x26441608a748cef 0x36c43a85b710ee))) (q (q (w 0xc1c18b875302d6 0x352c3ba81410cee 0x19de40287e910f2 0xf1c33b8bff1009) (w 0x33c443a43c785e6 0x1d4c18b865510da 0x97c43b880502d6 0x31a4669467785e6)) (q (w 0x194249ec03910f6 0x12a453ac60d05b2 0xe421688fb127a 0x1ae412e87090cee) (w 0x97c43b825904a6 0x1a0454d467785e6 0x2a6e65b82f2927b 0x352c54d86811a75))))))) (q (q (q (q (q (q (w 0x50412f88770cee 0x19de17988050fd2 0x178c17585bf1335 0x814104899110ea) (w 0x254254dc8770d72 0x293c0fa85610092 0x8bc0db8a9b0336 0x2164439808d045a)) (q (w 0x21dc43a85c10b7e 0xf1c1798c3302ca 0x2b7c4024a9b8cee 0x234679885895bf) (w 0x35c42168ce496cf 0x21b443a8b67045a 0x352c28188730caa 0x1c243a989070c52))) (q (q (w 0x59c0b08adf0072 0xf1c17988050fd2 0xe1a179ca9b0cee 0x32e21e3c4cd1726) (w 0x145c5aa46778282 0xa6c4c845178d06 0x1a441a94a9b853a 0x321a5aac14115bf)) (q (w 0x16fc43a4b67804a 0x1a4465f4bff90e6 0xac615883509867 0x105265bc5b71aed) (w 0x21f2462c8cb118a 0x90c57742f385e6 0x32fe2e188749973 0x864672c2b705e1)))) (q (q (q (w 0x1a140a08be299e7 0x120c57d4be3861e 0x266c6b48a4f0ca6 0x2bee439883910ee) (w 0x1f2a679c14119e5 0x241c33e8d55997e 0x207c34282f30282 0x35c601c887d100a)) (q (w 0x155c2ad83a90af1 0x155e34289308753 0x156e0a08b5d10f9 0x5041a782b50431) (w 0x10ec1e382e48433 0x293c2f383f10336 0x266c384892b1952 0x90c1208afb10ee))) (q (q (w 0x21d40f182190466 0x155c2a7855b1a96 0x21c401c8d711aaa 0x1f2c3f488051072) (w 0xf1e40f887d05e6 0x17944e883f3070d 0x156e0a082f08aaf 0xbcc6aa457984f6)) (q (w 0x21f43418cb49263 0x24c440281410072 0x1a0c6b3880495f7 0x339410f4b5d90fa) (w 0x266c69f4cb58282 0x2824178499b90ee 0x8cc4cd8239047e 0x5043cf886f106e))))) (q (q (q (q (w 0x1943848cf310b2 0x32d4035806d00de 0x18a440282f30f96 0x358a035c7e916ba) (w 0x1a6417b806d8232 0x5040d582b7034a 0x1e7c4378837043e 0xc543f487cb0282)) (q (w 0x5b438441198622 0xc5c3a9811900ca 0xbcc3e58b5d00d6 0x1ae1e3880510fa) (w 0x201403581e310e9 0x2bec01c82f30f96 0xfd2035c7751262 0x19f208cc3170226))) (q (q (w 0x2ada11cc141197e 0x1ac40281610caa 0x1be443a423f878e 0x201411f81610ea6) (w 0x1ac43e82f30f96 0x50465e406b878e 0x1a0c6a58238847f 0x1fa4402806b0072)) (q (w 0x1ae43e82f30f96 0x1dd211cc6c10a6d 0x12042ab42f181b6 0xf1e27a8cc485e7) (w 0x12fe35386d3097d 0x17942f385b11805 0x155e21c8bfa8a6f 0x2c1c50b45b18a6e)))) (q (q (q (w 0x15f421d85e68d83 0x1be618782f48da7 0x1e7e48189cd114d 0x219a42cc2cb06a1) (w 0x20c2437c8b30b82 0xb2c3a34931929e 0x21a421089929337 0x222a4c9c52b095e)) (q (w 0x8ba50bc8c309ea 0x18142f94ab78116 0xd841b2849695f7 0x2fee0458b1496bb) (w 0x12b425584270d8d 0xb1c12683549807 0x14ac24784d8996b 0x13660428a80891f))) (q (q (w 0x1d4265ec03b029d 0x234c4584ce5863e 0x35563158b2499e7 0x358e108820b1255) (w 0x31aa6b3c08b0461 0x16dc4434d718136 0x35ee46987129aeb 0x264c29584af0e2d)) (q (w 0x17042db88649327 0x1d8462f89109aff 0x230c1a089109b03 0x24464c98d810a06) (w 0x264e3f8857b0fe9 0x1c4a017c3c1005d 0xf0646e8707083e 0xd0c56483470ff5)))))) (q (q (q (q (q (w 0x17242e388608687 0x23762c1856a8e0f 0x360631586270fe1 0x13d46c1c42110b5) (w 0x179a6c2c52b0a5e 0x361e21b858704d6 0x9560f482550459 0x22c265dccbb0ed1)) (q (w 0xf943914d8992a6 0x2a9c39343e59476 0x37438e4aa79476 0x1cda6c5c48d01b6) (w 0x34626c6c72d0b82 0x27ea68cc1a10022 0x171c5384d8f81c6 0x2c961658b2494e3))) (q (q (w 0x23ca6c8c3890799 0x123c33e48f38596 0x25de44e8976891f 0x14b259ec2431679) (w 0x13bc59f4d938782 0x17242de88649b2b 0x1c5c16586fc9b2f 0xd4c1a882411b33)) (q (w 0x182602486089b37 0x33326cecbaf0ef9 0x13d43854ccd89ea 0x31043c24d9f8e32) (w 0x1d7418f88bc9883 0x140427e86c69b43 0x1da442c87829b47 0x123e08f848e90b3)))) (q (q (q (w 0x15162a285410c79 0x1faa6d2c57b0ca5 0x300a6d3c86d01c6 0xf8c1004c038d36) (w 0x1592100c6610cca 0x250a1b7c36f06d2 0x12bc3cb466589ea 0x36ae18c831c9b53)) (q (w 0x6600580150031 0x50a6d6c5030ebd 0x1fea0a1c0070012 0x47c3ef4daf8f2e) (w 0xad615a89c49b63 0x27126d9c33d06aa 0x36d644189c5835a 0x3322479c68b11e5))) (q (q (w 0xf243ad4db78c06 0x12bc3214db98ea2 0x2eba6ddc6910596 0xc9c5144dbd8c46) (w 0x16a44324a298652 0x266c3b04dbf90c6 0x1f9c16588689337 0x31741658cf89b83)) (q (w 0x259e4b3887c9b87 0x360443986290fd1 0x360627b88d290e7 0x4400580150dd1) (w 0x2c00a86e49b8b 0x8445274dc78022 0x13d44424dc98bc6 0x263c33e4dcb916e))))) (q (q (q (q (w 0x373e306864e9b9b 0x2d626e8c9fb1041 0x15bc5fc4b5983c6 0x4741e584dc9ba7) (w 0x375e1e28a1a9bab 0x4400a86250dad 0x1e026eccc5d0016 0x18843f84ddb9746)) (q (w 0x34bc3fb4ddd8c4a 0x242c33e4d2f9bba 0x37861328a969bbf 0x1faa6f1cbaf1115) (w 0x1dfa6f2c88b0c3e 0x1a0c45e4bdd97ba 0x78c4584de78d1a 0x187c4614de99022))) (q (q (w 0x256c4084deb8ff6 0x37b631088a692b7 0x20526f7c41b1749 0xbd26f8c7df0c3e) (w 0x187c45d4df3862e 0x18a439a4df58fea 0x2c3d14df78e46 0x371a6fcc0150022)) (q (w 0x12f44344dc79132 0x47c40a4dfb8e5a 0x22046fc4dfd9116 0x37fe25e88149bf3) (w 0x108438b84bd0de5 0x3806295852d1bf6 0x230a00cc70d0031 0x1c92701c73f097a)))) (q (q (q (w 0x140c3b04dff9bfe 0x1d44281886a9c0b 0x14ac27a83409c0f 0x140c3ae4e098a5e) (w 0x13d47014e0b917a 0x12c443e4e039c02 0x38144614e0d8e7e 0x380e7018e089c0b)) (q (w 0x221a3d4c7a90bc9 0x107c46a4e0991a6 0x383e295852d1bf6 0x220a708cab11a2d) (w 0x199a436c86d0c4e 0x2ac2709c86b1b7e 0x13d44694e15885a 0x223456c8d849c2f))) (q (q (w 0x36167008e031b3e 0x32a270cc11f16fd 0xfac2f24e1b84d2 0x129270ecb87128e) (w 0xfbc2844e1f8f8e 0x388e1c084d29c43 0x22aa712c67b0eb5 0x22fa713c6190c36)) (q (w 0x4bc2764e298c42 0x219c21087149c57 0x38be20484ec9c5b 0x387e1ca89491c3d) (w 0x38c640b81e3116d 0x2dac5f78d59128d 0x2e443e388e314ca 0x16342a783951292))))))))) (q (q (q (q (q (q (q (q (w 0x238e2a78e1e8f8f 0x2fbe7138e291159 0xe545b5847f17a5 0x387e1ca84a49ab3) (w 0x440d0800b17d5 0x23a61b588e897d7 0x201a713c395156a 0x15fc5274be197c2)) (q (w 0x38ce0ca82691c53 0x38d62f283eb1711 0x2b56015849d15a9 0x106271bc6770eb9) (w 0x300448b48e991d2 0x1bda48bc8b91162 0x2ae439d4c019c2a 0x1d5e3ab8dc49573))) (q (q (w 0x37161a0850318bd 0x38e639c84b110ed 0x38ee20d84170781 0x201264ecc9d10e9) (w 0x1d4a71ec7250962 0x56a71fc71b0962 0x23467a43018602 0x231e10a88c699eb)) (q (w 0xbda4f9c9f31259 0x15345e542f78282 0x2ee628d8bb89797 0x2c3228ec51d1ba9) (w 0x18ac6a04b0d86ee 0x341e0cb8d069a83 0x24f24ddc3391375 0xcec467493d8a22)))) (q (q (q (w 0x32d619c8cb4919f 0x272a6ddc61f1b75 0xdfc1fe49cb99ce 0x15de2a0857687fb) (w 0x1752687c61f1a1d 0x19c410c45d58d1a 0x2cf62e48b3c8433 0x2c4a28fc51f1621)) (q (w 0xd145384b118a22 0x23ce1a288f294e3 0x2532320c6890c81 0x504487494d93d6) (w 0x27ae33f863e921f 0x2822589c33914b1 0x67429b417f82fe 0x16c60ce85b08a6f))) (q (q (w 0x312a504c61b0c85 0x65469445118a22 0x34a63348d5a9897 0x244259fc66b167d) (w 0x186c48b49118a26 0x28f62df8a3c922f 0xa5a42ccac910b1 0xd1c6a042978a8a)) (q (w 0x34ce0a08d329a83 0xff228dc51b1925 0x1a3c59e43fd8776 0x2cf60a08b588d1f) (w 0x243a5acc1411865 0x1a2c589490f9a3a 0x2c4e19e8b7c8d17 0x16c2179cce705e5))))) (q (q (q (q (w 0x19d4694426784ce 0x144e2898b3e8b63 0x22a259fc37d16bd 0x346248bc8bb122e) (w 0x80c0f94b5f8412 0x30ce1228a0a8407 0x78c6f482450e21 0x201c27c87489927)) (q (w 0x356e23d84ec9a53 0x3756191832119f1 0x37a6191832112ed 0x39063ac81171105) (w 0x27ea402c4af1009 0xc8c5cb4e43895e 0x22aa722c7b90642 0x22ba455c8b30b7e))) (q (q (w 0x272a723c8b70b7e 0x12bc43e4c5b98b6 0x268e58389a29c93 0x392e40785bf1019) (w 0x39363ac85bf0eb5 0x393e44185bf1109 0xd72728c42d1b3d 0x1f1a729c32d04a6)) (q (w 0x2e4458c88e303a2 0x238e2e088608f8f 0x395645d84af10ed 0x222a72bc8051029) (w 0x252c3904e5989ee 0x3976024822c9cb7 0x2e322b8c5711411 0xe246174a09861e)))) (q (q (q (w 0x39861878a249cbf 0x28aa731cac50e95 0x1ec0bc4e6594fa 0x14bc2e983549ccf) (w 0x2c0440e45d38cfa 0x222a33ec8291042 0x195c5f74b018cb2 0x39a620f893a97df)) (q (w 0x39ae09981370dd5 0x20a202ec42f00b9 0x31aa736c8270b7e 0x16fc3764e6f80e6) (w 0xfac5574e718daa 0x2e24208837b0706 0x2cae1e28b2a9ce7 0x1042471c8e3114d))) (q (q (w 0x1ab43fe4e7597ae 0x140c6644e778282 0x16fc2e288629cf3 0x360c38548e391c6) (w 0x1dec2df877c9b07 0x357e21b8d5e9cf7 0x295a73ec53d0ad9 0x4e458f4a578012)) (q (w 0x39960468e649cff 0x42740c043082d 0x10424b1c98312c6 0x1282741c36906d6) (w 0x1782742c36d06d2 0xe7a2f0c5490a96 0x62458c4e878772 0x3a261ca87c30f26)))))) (q (q (q (q (q (w 0xf5600780b507a9 0x30ba745c0d91a65 0x4140794c2f8a6a 0xbc66c582f09d1b) (w 0x1fec37e8a830fbd 0x30fe0778c3e9b17 0x18026dbcdb70c99 0x182c2288651124a)) (q (w 0x66417289ce924b 0x148c3fa4e8f833e 0x302a748c7e70dfa 0x7346544e938af6) (w 0x3a5e2bd85671d2b 0x68c5314e999a42 0x183c17286529d37 0x2d365a98b4d0af6))) (q (q (w 0x3a7623e84870c01 0x3a7e09981370dc9 0x1062750c1ef18f1 0x94437f4ea387ae) (w 0x3a9e06e8d329d4b 0x56a754c2c9124d 0x187c3f94eab8112 0x3abe18b87609d5b)) (q (w 0x1f82758c51b101d 0x16ec4584aa7954e 0x323c2f24eb39afe 0x9c01184a49d6b) (w 0x129474686509d6f 0x2e6c59d839f0bf2 0xf941a8439f8bc2 0x21ac692888c9d1b)))) (q (q (q (w 0x22ea75cc785116e 0x1df275dc67f0d02 0x2ee63bb87731772 0x157449280b71d39) (w 0x128c25086570c9a 0x238c6ef492588fa 0x1ddc6ce87729bbf 0x3af603387189b3b)) (q (w 0xfcc75fcd650bc9 0x326c23e850907de 0x2e344348db7066e 0x13bc40e872d061e) (w 0x1c9a760c0390282 0x3a32761c82f189a 0x2b4c0a08ec3061e 0x208456c8b769d1b))) (q (q (w 0xe44cb4ad99d1a 0x265c5778828932f 0x1fac5ab88829d1b 0xfcc2f282331d1a) (w 0x2cec220847d0a12 0x2b645cd858511c6 0x50427785e115ea 0x5840ae8ec115a6)) (q (w 0x388256cc0390a16 0x57c56c8e21967e 0x2e9c1a74ad98a16 0x2bfc3934ba7861e) (w 0x2bfe4c78aa7105e 0xe40b08ad30a59 0x57c28584ef0682 0x2c4a56cc50b15b2))))) (q (q (q (q (w 0x2182760c30f1b82 0x3b045cd88e316ae 0xe42f081410fce 0x2d5e5698773103a) (w 0x3734187876510b1 0xe40a085c10792 0x22d41658ba69b9b 0x2e9e6e687f31052)) (q (w 0x37366f28b811109 0x2e9e01c8141174e 0x3a343f58a711105 0x179449182331242) (w 0x31cc75b83f318f6 0x11f41cf8509000e 0x161464d844108be 0x2bd45ab8ba71736))) (q (q (w 0x50432b84ef0bc2 0x38025d3cad915a6 0x2ba43284e018072 0x326c23e85f90a12) (w 0x2ba62f08af51736 0x2ba4746cc591c01 0x142c2778ba702d6 0x282438e4ae99c42)) (q (w 0x28260a0876d0f06 0x86a5d3caef0ed9 0xf245874e2183c6 0x21ac44687190b82) (w 0x2b645748785116e 0xf945894ae98072 0x28265048aff061e 0x1df43f989c5114d)))) (q (q (q (w 0x1ddc6da87ea938b 0x248c11989c5132e 0xfcc0fa8c6b0bca 0x142413380071d6e) (w 0x110422f847d073e 0x28245cd85851936 0x142c32b84ef02d2 0x2d5c5698ae90282)) (q (w 0x178457a856f15b2 0xfce28b885a873f 0x2ee41f985171b99 0x128459d8389124a) (w 0x10ec284847d090e 0x5041cf841b07de 0xe45698ae915b2 0x2b64574816d1d72))) (q (q (w 0x384a1cfc50b09de 0xfce569881d061e 0x2b4c0af80391b25 0x10ee1cf850b09de) (w 0x249a492c0390a59 0x34943bf49278282 0x38244e2c925083e 0x10ec56983f319e6)) (q (w 0x24921f9c39f09de 0x21ac45e843b883e 0xe7c2778ad307e6 0xe4341852c87e7) (w 0x145c0b683c09413 0x271256cc77310b6 0x107c50449c589de 0x1a0c27789c5110e))))))) (q (q (q (q (q (q (w 0x22c420f8516938b 0x2b644e2877d110a 0x10ea4e2c50b02c2 0x271443588bd1bce) (w 0xe7e277839f07e6 0x20521f9c4211249 0x18a430f880d1736 0x106c5d787df1016)) (q (w 0x1bfc0af8e77124a 0x201c28584ef07e6 0x205c341880f1006 0x1bfa4e2c657073e) (w 0x13bc4e2816d07e6 0x205c34188030a16 0x20424e2c657073e 0x205c34189c50876))) (q (q (w 0x195c277839f1006 0x10ee01c8b62873f 0xe7c01c8ad31b29 0x282601c852a938b) (w 0x14aa56cc1610a15 0x22d2574c0391bce 0x2b644e24af59d5a 0x134c5cd890e95ff)) (q (w 0x97c491892102d6 0x5040b682f30466 0xfbc1c1837b0a16 0x27141cf84810a12) (w 0x13bc574438395fe 0xe0e1cf83830952 0x1bfa487c0f114bd 0x2324179826d161e)))) (q (q (q (w 0x170440383c91016 0x271456c876b101e 0xe0c32b839f1006 0x5b437f439f8072) (w 0x2044285874300ce 0x271456c876b073e 0x201c401880f0792 0x235a1c1c6570706)) (q (w 0xddc284439f859e 0x2d4a1bcc38306f2 0x170441443838c1a 0x170442d4509903a) (w 0x18e45894921910a 0x2f0a295c0390a56 0xfbc4f146398582 0x248e31487ea87df))) (q (q (w 0x186e417861b104d 0x27166bf8eb310c5 0x278e43086290fcd 0x2b6645386290fe5) (w 0x1fd24abc54d12ad 0x1bf2574c8a90c52 0x107c4434aff8c52 0x248c4414b1390b6)) (q (w 0x2d5e31487fa9247 0x1b4a5b1c0391c1d 0xc346b54b9b84c2 0x2bde0f18af69773) (w 0x377a47bc8f71055 0x33944354bc38072 0x16a434086609937 0x33ce0ca8e2899cb))))) (q (q (q (q (w 0x3612587c039161d 0x6e403b4d6b8072 0x4a40c289f680ef 0x1a0c4354d7f825a) (w 0x23760db88dc9b0b 0x364e1cd81b90ad9 0x365609681290f39 0x6126daca1f1061)) (q (w 0x6b43fa4dcd83de 0x9444da4ddf9152 0x383e733815a9c13 0x22fa709c8fd10d1) (w 0x1fe2714c61f0c4a 0x399e71487f70c32 0x39de43485c11169 0x3ab643585c1116d))) (q (q (w 0x136c01c83ff0a59 0xe424843ff8072 0x14b601c852e8923 0x136a297c03911f5) (w 0xe429444db8072 0x125e01c84968a53 0x1372249c0390925 0xe431d44dd8072)) (q (w 0x100e01c84028c77 0x1002202c0390809 0xe420344018072 0x23ee01c8cc6880f) (w 0x2b725c1c0391705 0xe419b4add8072 0x307e01c8c1e866f 0xda5cec0391739)))) (q (q (q (w 0xe414a40378072 0x2ea601c8ba8852b 0x2fca663c03919a5 0xe43dc4bf38072) (w 0x8fe01c823e8f73 0x2d72247c039091d 0xe45c04b5d8072 0x334e01c8e029703)) (q (w 0x2c6a573c03915cd 0xe47224b1b8072 0x165601c85949c07 0x174a33ec0390cf9) (w 0x15ec67140398072 0x16fc69d45d39ad2 0x391634188c099c7 0x323a75cc3c509b5))) (q (q (w 0x161c5ed4ec18346 0x30ae16c8c2a97b7 0x161c16f8c0917b5 0xbc43b44c09832e) (w 0xda474940db81b6 0x13e421d42f1977e 0x3b0e06d84949d27 0x1f9a762c3c91d25)) (q (w 0x1fac3fd87f315e6 0x1c4754af38e8e 0x6f2598cb310742 0x4545bf4ec7804a) (w 0xb7c16c89b09d93 0x8ac5b3822c9d97 0x3b36223849696cf 0x3b3e22383c909ad)))))) (q (q (q (q (q (w 0x3b461ae89cf1219 0x3cc03c841b1275 0x376c33487c3094a 0x3b4e6978d4b072a) (w 0x222476ac3cf128d 0x12a46028b110862 0x19a4427889d1da6 0x3b4e6978d4b1c52)) (q (w 0x1d7c7698e6910cd 0x59c0b6816f1bb6 0x30147444e698cd2 0x295c0118b369da7) (w 0x1c6978d4b072a 0x14f43c98b189daf 0x213c44e83cf180a 0x1c76b8ed9872a))) (q (q (w 0x3b5e6978d4b1c52 0x1fc6ed8e090e29 0x22e429e858918fa 0x239c39d8b4b0592) (w 0x13042648c051c4e 0x38a4334884f113a 0x3b5c6978d4b072a 0x176c119822c91cf)) (q (w 0x10c02486710cd2 0x14f45c8856f0b12 0x38a46ac8b531172 0x213c7448b890836) (w 0x239c5e983811dae 0xf4c6978d4b072a 0x34bc42788e71d12 0x3b62473ced71a96)))) (q (q (q (w 0x3b4432d4d5987a6 0x2c64623874f044a 0x1304713853d0b12 0x213c44e86d71d12) (w 0x258a3a7cd59072a 0x16246238ed19856 0x10c29e8c05070e 0x3564262874f07a2)) (q (w 0x227476b88e7105a 0x352c1ca8e29109e 0x3adc744474f9a5e 0x22e4297871491cf) (w 0x13046028e750862 0x38a4427889d0952 0x34bc3a78947072a 0x14f460744319a96))) (q (q (w 0x10c475b88e718ea 0x213c1ca874f156a 0x2ef2218cd2f1a96 0xfca15ac243056a) (w 0x1d7c460874f8a06 0x19a40b7816b0e2a 0x1c525dec43110ce 0x20b421888670a46)) (q (w 0x13246d288b9177a 0x35667148d2f1a96 0x234c76bc5031181 0x219c6ac81690ebe) (w 0x15bc6d288b90862 0x38a46a584c90ca6 0x19a41584d599a5e 0x11bc25f42b18cea))))) (q (q (q (q (w 0x2dc449283a707be 0x376c03384050806 0x5a40ae87151c5a 0x19c4334884d1136) (w 0x10c4433862b0c3e 0x3b665de882d01fa 0x20b433a89e11181 0xb0476c875f177a)) (q (w 0xa9c30a4bbd9ab2 0x23026accb531b4a 0x24945b884bb1b56 0x8ec2f389bb0836) (w 0x22e44da857b0466 0x1ecc426889b056a 0x219c6978e290cd2 0x2ef439d82c90862))) (q (q (w 0xe1c29e8b4c8477 0x24ac2f383f1180a 0x22742bd8b9b04c2 0xd2c6a58e29109e) (w 0x376c11d8037177a 0x16aa15acd2f0cea 0x19a41aa45ab8cd2 0x249c4094b4d8cea)) (q (w 0xc6418e8924924f 0x19a44dd88c10cd2 0x2d343d9824f083e 0x2ef439d82c91172) (w 0x226c426843110ce 0x14b45de873b0976 0x19a415a88b9083e 0xb92127c43110ce)))) (q (q (q (w 0x369446e82b5854e 0x10142d5838916a6 0x38b40338e091172 0x8ec01b824f0e2a) (w 0x19d4334834b0592 0x219c6978e290ce2 0x2ef439d8ddb0862 0xe2429e85648477)) (q (w 0x219c3388421080a 0x34bc714857b0862 0x93e218886700ce 0x2d7c29e8d711a41) (w 0x10e41c38c051856 0x9b431886d31256 0x15ec604824f0e2a 0x352c714884f113a))) (q (q (w 0x36b4734424f9a5e 0x376c12788b902da 0x230411d882d0e2a 0x25c125804e8633) (w 0xe34000801f0132 0x1b1c353869d0d92 0x51425b84bb07be 0x226c0b8852d11a6)) (q (w 0x108c04a873b109a 0x100c31586290cd2 0x108c0338bbd080a 0x20b412788b90632) (w 0x219c3388ddb0476 0x57c38a40018862 0x27841aa875f04a2 0x1cec33a86690592)))))))) (q (q (q (q (q (q (q (w 0x219a00fc001177a 0x13e76b843111a6 0x1d7a04ac4f507e5 0x13e0008161009e) (w 0x13c416801f1181 0x24640b3843c803f 0x34845ea825f0bce 0x352c604857b0a7a)) (q (w 0x22e400084311a5e 0x293a027ce29003e 0x1c54130807b04aa 0x204c29e8d2107e6) (w 0x219c33484f5066e 0x22e42bd80010862 0x20b46978e29003e 0x249a000c8c1009e))) (q (q (w 0x230400088890cb2 0x13c41682c90cd2 0x2c9a000cbbd0e76 0x3a5a027c57b1d2a) (w 0x22e471480010a7a 0x105a000cd2f003e 0x1bc202401f80ea 0x26627a8d24812f)) (q (w 0x9c211dc41b1249 0x107c202409f813e 0x93e20d852c8497 0x29e23b80a70d7d) (w 0x2bb218cc45d1609 0x21e2107cb6d041e 0x7242bb44399c3e 0x600087f688ef)))) (q (q (q (w 0x39436b45779a76 0xb5c4bb45ab81d2 0x172469d42dd85ba 0x1afe0078cee8d3b) (w 0x5fa369c33b15cd 0x8f459e821f0356 0x5040328d39046e 0x22223d9c1e30b86)) (q (w 0x22ac69d484d8f2e 0x1b4e2de86d29137 0x249e08881251cc5 0x125c1fd81530cf9) (w 0xe2c68a41538cea 0x56c088867c93c3 0x19f63b680d709aa 0x19f4573c05f080d))) (q (q (w 0x13540a983fb0cf2 0x54e4f0838b0792 0x61a039c07304a9 0x10620c3cd67010a) (w 0x34541c4867d966e 0x2d3606b849693c3 0x2084559c1411565 0x101621184049737)) (q (w 0x19f25dec3071b69 0x1740254cef844e 0x335c3a5405d882a 0x54c4144cd79042) (w 0x209c676881d088e 0x2084496848d11fe 0x33b61c4849682a7 0x2786410844713c1))))) (q (q (q (q (w 0x169c2d4892b1055 0xb9c1e482210b46 0x76c41489e1103a 0xb941518831060a) (w 0x123433c8153188e 0xba40a087fd125a 0x1964416853d1042 0x3c00480d70cae)) (q (w 0x56407280b70266 0x278647f81410ffa 0xc9c3a58a890e4d 0x29fc4188a811482) (w 0x5043fe892d05f6 0x180c27a85949a2b 0x20bc6238a41055e 0x20b40a988311312))) (q (q (w 0x195c0f4853d135e 0x20844148d15060a 0x1c9c0ac89e11566 0x2bc07287e1125a) (w 0x240078133016e 0x5043fe86750cde 0x3b3c414415391fe 0x207441084f514ee)) (q (w 0x54c4a2802b16b6 0x2626418892d11fe 0x33744158e3b16f5 0x6f43298da50ade) (w 0x8c45408831105e 0x29bc41689fb095e 0x53404e8163020e 0x20844c4800703de)))) (q (q (q (w 0x24b406b848d0cf2 0x5043fe8153107e 0x1ff432c882911fe 0x6e451a41538282) (w 0x2626482815a907f 0x249c3fe483f907e 0x249e5cd88ff0282 0x2e6c4f0ca8f1051)) (q (w 0x23fc03d870100be 0x23fc493898b103a 0x249c0ad892d02a6 0x19f20a9c15311fe) (w 0x28d64828927805a 0x1ff40a986571059 0x106c66341538282 0x29de051843e94df))) (q (q (w 0x2ace07880ef1289 0x2dee0a9881f11fe 0x261a5cdccc5105d 0x261e393882f154e) (w 0x28c469801f1039 0x193c415827119ba 0x66c27a89871ad2 0xa2c4188821037a)) (q (w 0x8c4540882d09be 0x7bc32b8659045a 0x3ac0ac890f125a 0x16440d80f101de) (w 0x1ff447f8153103e 0x2784410490f8282 0x261403d87010cb2 0x5043fe892d00be)))))) (q (q (q (q (q (w 0x23fc180898791fe 0xc0648781410ffa 0x20844a883c512e5 0x49409d83970e96) (w 0x5043fe81111516 0x23fc0a9881f125a 0x2a741938178921f 0x24fc182820b0146)) (q (w 0x2dec0f784d91386 0x2614487815b01d6 0x24b40a087fd103a 0x23fc0a9881f0602) (w 0x19bc68183f289b3 0x23fc0af870109b2 0xc145de882a921f 0x2dec0bc81ef1cde))) (q (q (w 0x13dc4c3815b01d6 0x1964410890f0e96 0x24b40a087fd1052 0x23fc0a9881f0602) (w 0x44428d84d882a7 0x2084092874b09ee 0x1ff447f81530276 0x31b20a9c8290282)) (q (w 0x9ec6aa430180be 0x243e254849489b3 0x2e008800b19ed 0x261617182db1a31) (w 0x261e3f08d2d0e4d 0x194c4f0c587182d 0x2a76088898a9517 0x2a9a5bdc57b06dd)))) (q (q (q (w 0x19c2014aa787ca 0x305e1648d32977b 0x34ca67bce851071 0x30c42304d15954e) (w 0x35c61b78b4e9863 0x47c26e4dab8af6 0x35760418d5c9b5b 0x3ae26dacad31a75)) (q (w 0x24b401b4ddb822e 0x38a65468db49c13 0x1592716c0070cf9 0x35025a7cb4f076a) (w 0x370440e4e3b8596 0x2a7e1678a9e9cc7 0x34ea6cbcd971a75 0x1792734cad311fe))) (q (q (w 0x241c69d4e95886e 0x3ae6340887c9d2f 0x2c3a51ac08b1469 0x179a587c3c90b82) (w 0x18ac3f94ecf8afe 0xa8c6064ed990ea 0x15762ae864c981b 0x24926d9c6691b65)) (q (w 0xb646e74edb885a 0xe76013839c9b9f 0x3b7619083230d71 0x1ac3f486571a95) (w 0x193415a86529a97 0x3b7e16c835c856b 0x34ea770c5b71a75 0x3b1c1154ee39a96))))) (q (q (q (q (w 0x271c7714ec7845a 0x105c1e78c949dcb 0xa2a64ac8ed082a 0x16e469d4ee7817a) (w 0x3bae0dc8d669dd3 0x2b4c6578ee110e9 0x16dc7714eed9a96 0x140c76d4ee390ea)) (q (w 0x5843a9887d1d72 0xd1c3ba81670e12 0x3bb475c8ee30fd2 0x179c20685689d73) (w 0x15fc0db8ee3845e 0x2eca35cc6b91ae6 0xed41ce41c7838e 0x6dc767822f0ad2))) (q (q (w 0x8cc5b7439d8afe 0xb645278ad3103e 0x10341164bb38336 0x35cc35c8aed03d2) (w 0x1ae643d857b0aca 0x1ae416d8bb30e5d 0x20e43278b531816 0x2f02397c87b0af6)) (q (w 0x19241538c130d72 0x105235cc87b1072 0x293c5d9c63711c2 0x2fa4241819b17ae) (w 0x1cbc35c8da51816 0x21c43f4883900d6 0x21dc43d857b0ace 0x1a2c40f46b99d72)))) (q (q (q (w 0x1fa4397c23304be 0x18fa5e0ceb910ee 0x25963178d4b12ca 0x2ccc4c84d738cfe) (w 0x352c6b98b339dba 0x21dc035887d0cfe 0x10345a74d739d72 0x35cc2b785e70aca)) (q (w 0x21dc41c822d1916 0x21dc3f4872f1d72 0x1bbc117472f9d72 0x2592377c08d16b6) (w 0x33cc527856f1666 0x33fc39781e91782 0x1ac6a586b90cfe 0x1ae643e8eb910ee))) (q (q (w 0x19fc0f48a0d149d 0x293a397c25f10fa 0x2cce7638b67032a 0x2f7c3a94bc184be) (w 0xb041ae8307064a 0x352c12f8bc10e5e 0x21f475c887700d6 0x293c2b789648e5f)) (q (w 0x3ae443b806b03d2 0x21dc599887d0cfe 0x8cc34549659d72 0x1fa4397881f12ca) (w 0x34ea397c6b910f2 0x25965698caf17fe 0xd72599c6b91a96 0x7a46548ecb1dba))))))) (q (q (q (q (q (q (w 0x32be5e0825f10e2 0x1ac397887b1666 0x1cbe35c8eb910ee 0x3ae443b8caf00d5) (w 0x1cbc302887b12ca 0x21e46a5887d0d72 0xb2c57246b98a7a 0x32fc35c8ee48e5f)) (q (w 0x105a35cc6b90f96 0x170c69d47cb91c2 0x1ae4341887c92cb 0x341235cc06b0cae) (w 0x164426d4b338b82 0x2f5c29b4caf8cce 0x23c62e388f0997f 0x1fe216bc2d71321))) (q (q (w 0x1d1c3fb87fb0a7e 0xc9c4d8453f98b2 0x3a443f04cff8652 0x35ce4a6835c9a97) (w 0x87410f8c9312b5 0x12ac25686c6843b 0x3a463418b1a92b7 0x1fea21dc4f70875)) (q (w 0xd2c6da4eb99562 0x17162e28d3a9dbb 0x2ef2772c51b0fe5 0x21941e089c50792) (w 0x29825dec7131162 0x34ea356c1510d5a 0x4b43724a618f3e 0x11045a34eed8252)))) (q (q (q (w 0x22dc27c875a9ddf 0x12546d387769de3 0xb2c3fe4da7879a 0x14644104ef3902a) (w 0x221c08f88109deb 0x2ad42ef8e5c9def 0x3976040893f1722 0x3ba25ddcbbb0ab5)) (q (w 0x96c64546818d02 0xeee1dd843e9dd3 0x2822184c3090491 0x3bee43c8ef9895e) (w 0x35c071891f10f1 0x38c24b4efd913a 0x3c064378d3a9dff 0x3302781c3471591))) (q (q (w 0xb245394f058596 0x1d0e3a1886a9e0f 0x3e2179c8c905e5 0x12c43794f0984ae) (w 0x1c7462b87749e17 0x37466e8881e9e1b 0x34ec787c33b02a5 0x20c4d64f1195a6)) (q (w 0x119e23f8466935b 0x221a789c25f19cd 0x238c69d4f1593f6 0x3c6633d87489e2f) (w 0x207278dc6830f09 0x13d42474f1d961e 0x3c7e70b87e6891f 0x2e4c6b484cb05c9))))) (q (q (q (q (w 0x6540cd82670c16 0x19d4338848e84cf 0x3c86313877b0cd2 0x1342791cb7b1095) (w 0x35a46d2848313a2 0x7bc273898a8907 0xe541cb8c7912f6 0x12c455644e7811a)) (q (w 0x59439884e70d72 0x54c33a8141100e 0x139e4a883890672 0x205c561841b1431) (w 0xce40a981610e92 0x2ab632c8a198282 0x2b22792cbe11249 0x30640a64a199432))) (q (q (w 0x38fa60cc02b03de 0x3bc35c84950a22 0x35c0158c191456 0x23453e86750cde) (w 0x2b240b281610712 0x28aa71fc33902a6 0x56c4bf8133122a 0x25440468a7d1c7e)) (q (w 0x2ab42738ac30836 0x3b2c1ae44e79592 0x2456116890d03d2 0x19f2273c4e71431) (w 0x2f1421f4a198cb2 0xf4449f865704be 0x28ac07b8cad07a6 0x2862556c08d14fa)))) (q (q (q (w 0x23455680070056 0x2922556c16502ce 0x23411789c31652 0x1cc4544888c9493) (w 0x2a243af4e3f8eaa 0x38fc28c873b1182 0x58432b86590452 0x1ae419c815302ca)) (q (w 0xbec1164a8981de 0xf145448aac9c7f 0x28aa544c33902a6 0x25fc09d8133146a) (w 0x23453e8a8902b6 0x10b43378f249513 0x2ab60a086ff1022 0xf4c3c784eb1551))) (q (q (w 0x97412f8161155a 0x28c40a0833902a6 0x25cc4034a31811a 0x25ce0a08111026a) (w 0x262c0778e3d0a59 0x10b40b2897392e6 0x19bc51881610e92 0x1bfc12f8811078a)) (q (w 0x50419c815304ba 0xb42758b5a9463 0x8bc0a0878f1552 0x234518822d0092) (w 0x2ab666e85e689d7 0x106c21684171022 0x59437f874912e6 0x8bc275816702c2)))))) (q (q (q (q (q (w 0x139c1e28a891462 0x2b243378141011a 0x2492273c33902a6 0xf040b0866f1c0e) (w 0x13ae19c815302ce 0x21aa47ec65711f9 0x1d446fd866f1636 0xce40a9816502c2)) (q (w 0x3744fd885a92e7 0x1ae464c88670cb2 0x24344c880590cae 0x1cb442f89731952) (w 0xce40a9825f02ca 0x139c27581411006 0x252c3ed44e79592 0x8ec70185e70b0e))) (q (q (w 0xd144f987210cde 0x35cc281833902a6 0x5043e081610e8a 0x13ae19c8153068a) (w 0x5843a289f31cb5 0xd143ee833902a6 0x15bc72f8bd29297 0x12c43298c2b138e)) (q (w 0x14d432c833f0952 0x14f43ec8d210fa6 0xd6c1348657172e 0x1f6c4d084eb04ca) (w 0x1c8433c87dd1296 0x1f040b0874513e6 0x1f5419c81530282 0x139e56484e7068a)))) (q (q (q (w 0x1efa275c3891d99 0x337c75c472189ce 0xd741198cb10fea 0xa0c17c87458fe6) (w 0x1fd23e0c1410fbe 0xc1c6468c09143e 0x1f4e0b087470a06 0x1f4c182820306b9)) (q (w 0x3c3c3e087fb0cae 0x1fcc00781410fbe 0x1f060a087df129a 0xd743a2820314a1) (w 0x80e00781410fbe 0x28743a2c6570fed 0xc1c3fd85030fa7 0x19bc3e087f90406))) (q (q (w 0x1f7c4a681610e8e 0x3c3c56484e70282 0x35843a342038e42 0x1f4c3fc47c182c2) (w 0x140c3e087d71952 0xc1c64683590ff6 0x3c3c0b087470cde 0x1f060a087df0fe6)) (q (w 0x1bf23e9c5030ff5 0xc123eac16713fa 0x106c32880410542 0x2c6c49284a908e6) (w 0x1f7c3e98b1f0cde 0x1f543eb8cb10282 0x25343e0835d0ff6 0x5843a3878b0fa6))))) (w 0x80c0a087df1e1e 0x2b2427387210fce 0x407 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(2,15089733908562725388294),(5,68915929865478614002499726),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(15,936862535235281035),(23,1049431081818857606),(27,11677450286),(28,38689980168224669811851320),(32,114363102224523),(39,9187564043224166654121),(44,118209916428351),(46,40047192331988312521137636160897663115),(53,14362820694),(54,117570471193471488694116358),(57,842269349196734603),(59,1040428282691068039),(60,1040445877024596103),(62,562982392705753130),(71,62871780463815627174445190),(74,576529477887713297),(75,4058644027621698297887),(76,4612167953620597694495),(78,12416393279),(79,72543260780689007853240461),(83,16617236399593237087901235419493253126),(85,1040445326933483655),(102,73752592536779443454320793),(109,117658348617751),(122,117658348617879),(124,1026919683100868776),(140,4612203964823819771933),(147,4722659250934311673873),(152,707150362641645626),(160,516155),(161,981886983952621703),(163,1115162498626862568999740453831568170053509146),(166,117657945956491),(169,12885426239),(191,2028404386284037923462673126735878),(193,873790146729820294),(194,873792345753075846),(195,512565815771121345115649622159),(196,124804368777350),(198,14905419600110310195234),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(208,107214464712872),(211,2089335797133173826439968242941962),(215,8486470663288824971407),(217,10847144907794660253702),(218,132504104452159),(221,95668787273862),(222,126455112851590),(223,126455515504774),(225,1213336651434709854225462877293230616804341222807568832172872042143816),(227,2271889873848535090615370587144226),(231,102266997956777),(238,33247747701406211737231398),(242,2170465435547780508135207559380998),(243,10994736874783114616842),(248,102266259734699),(249,95669055742090),(250,102266125508746),(255,716158662817660982),(256,174245343403991477236379598329606440550466),(257,6420160565666053087262),(263,1121528813870252205),(268,309520977762821076142776508458),(269,4058549434985549742094),(270,594267439220752335483579973646),(276,14631010397),(282,117269494144196338226946082),(284,213862125977699),(285,14026801244),(287,576525630670594095),(292,123616834470152191827386402),(293,508967236334567438),(295,14026801240),(298,842269349196734606),(307,616567590700032047329567940753),(319,11289920813158069854226),(320,11289920815357093109778),(322,9003105606938620502163),(323,102266662445202),(324,133053390684339),(325,133052988022930),(326,133053390676114),(330,68725382848541),(331,174245177351918909838624457204208132227138),(332,174245343485126068015606331356558073069634),(344,4390617856507961073690),(346,9187523502581048737944),(354,123617129618052973334986786),(358,914281307998478367),(360,8855477601807164031120),(363,8892199941622327533721),(366,8929093428119875035250),(371,8523413693231168536710),(372,136352328261784),(374,136351858401432),(376,75264524642109967430238414),(377,8892357585753643434160),(378,32989308600346),(379,32438948806682),(383,968382784086392978),(384,1085463729074946063),(388,1012669107979486760398422941730),(396,8523382168583599734931),(398,15053106169082238533698),(407,7084337941660231131200),(408,105565801365660),(409,68727262109756),(411,75264524642054433703206971),(415,68725382832157),(416,113259362353233),(417,1294399),(423,562985691509096496),(439,15571148995),(441,14794739153262386675778),(444,1094496220117393614),(449,9187573055923462799541),(450,136904567341208),(454,12027736550504451858438),(462,596756922740528242234702028969),(463,571996609764109536384212213782),(464,69521130771167260737863874),(468,7301964598591474088643648282755110),(475,8412710711340798935190),(477,1080983221607956624),(479,131957033476281),(480,131955220938833),(481,8892371093803075444872),(483,563016481593057340),(486,517963990832963654),(490,66499000698578074529357971),(491,119860459298954),(492,4243233079294842822703),(498,136349642924089),(503,132505983885488),(505,70374918840337),(506,517946946456313882),(508,113808983597131),(510,136905439715529),(511,4722866433011925770266),(512,495439944778072134),(513,495439944778072078),(514,4169459600052776476686),(515,495439394686681102),(536,1089984917264023607),(538,132505044328590),(540,73148535455338447915335766),(541,50032745603101),(548,12470404365078758055954),(549,132506990485680),(550,12470512453668838203410),(560,1089990970954121427),(561,981902380739747986),(562,1089988771796639890),(563,1103514964244193426),(564,1089990970954113170),(568,1089990971155439762),(571,297137347494716231541116469282),(577,75264524642103368145567896),(583,316950433047613879150994481183),(584,531473140380483654),(585,531473140380483606),(586,531473140380385302),(587,531472590289027094),(607,2434136767347830231678982132613144),(610,9187568539678377894089),(614,9187505488733100589209),(615,14563532854),(619,414381199336292426),(620,4243142982560129671199),(621,50583642390554),(622,50033282596890),(623,134706416214162),(624,1121528813870399654),(625,75264192533101615365374007),(627,42885181792286),(628,12483674175),(629,7342335629320457478166),(644,113262583472192),(645,14832844956),(646,1094495120471548054),(647,1121530462130905240),(648,70374851739677),(649,119304461451351),(650,64878769987646),(651,68725584298015),(652,517964540790104138),(653,481935743771074586),(654,481935193410887691),(655,4353827965996116664351),(656,4058639521273291726862),(657,508963937799643153),(659,70374918914128),(660,6174736464),(661,38690238458672697787777055),(662,8590655568),(663,7584022545),(664,481918149437308975),(667,75264524556531677361733805),(668,222109000056931),(669,1884387),(670,1982691),(671,1117025758964318262),(673,13429734148749316948012),(674,576527280676577368),(678,16711983320),(683,8892357580805304238225),(684,127008760782983),(685,32989308665898),(686,9187577554025263595719),(696,4722911480553876947000),(697,9187564043226314367183),(698,13282160193960348811304),(699,1089941486219149374),(700,517946946456313898),(704,1121523315976626377),(708,1040455772025503878),(709,1117020816129196200),(710,9150666051479267508390),(714,2596457949944827000563421409927250),(722,4058765635257266298927),(725,8928940288138948984946),(727,13282155690358707970088),(728,4612231019409416134716),(729,16108069036),(730,15906611372),(738,576525630402322494),(745,9187568552323835166900),(746,65428526039113),(748,38689795687284129957158929),(752,16175112400),(761,4353954082180255375410),(767,1859763),(771,13724918087124272185396),(772,130305953980587),(776,136355885498580),(777,136355885498548),(778,134706416476340),(779,136355885252793),(781,1117019164310954048),(790,117572463712091412198244406),(792,1085495067505336465),(795,132506722107595),(796,75263601840979986606424121),(797,36574175502943134731976752),(800,545000433883217976),(814,134706416484541),(818,657601420891758683),(822,596756620066319953411897024646),(825,74962256293718159898493070),(827,562982392370028573),(829,68727060684829),(830,981898531508961418),(832,563014832191496254),(837,66524816007216),(839,508966136822898735),(841,14351864145614343323654),(842,8486466158039661658246),(843,2312442300355490579888528234397714),(844,14315123789751604543522),(845,15089887040847405711394),(846,576525628791570479),(849,14499591230488700059682),(850,2150183021712667094620374800023562),(851,14499591248083033849922),(852,869293696008290350),(853,118479158076802384079274038),(854,4722659249284775665693),(855,3186983),(856,14905428604010761609222),(857,1040450275608092807),(858,3350827),(859,3186995),(860,1753174),(862,80273610948675),(863,873795096478441611),(864,837766299459616934),(865,3318099),(866,14942313105852063088706),(867,15052993570294320398402),(869,35666521691354353029759001),(870,3187027),(872,711649014735487006),(873,64878769872943),(874,1035908187906162790),(875,1089951383434608754),(876,1040455772629491847),(879,797205861105492048),(882,1080944184179867760),(884,702641815480746012),(885,1116972981198831736),(886,80273610948714),(887,614088687458253926528391045258),(888,544971292731129894),(892,562985691508981786),(893,95667175809040),(899,126457662529583),(911,684627416971264024),(912,783669220344184862),(919,544971293200973879),(921,8412683685342639022215),(929,927809700543152142),(930,12550291510),(935,576529477081997329),(939,810742502202245148),(946,414381198463688735),(947,1044962121035858055),(963,972895729025728659),(965,80273610948662),(967,837749804301860922),(969,7969961822627082592394),(971,8389353560),(972,396364600662482975),(974,927821796849270862),(975,16108011631),(976,14315123807345938333762),(977,981864992377716826),(978,517964540790104090),(980,72846488427326089177825432),(982,47833453879321),(984,3948067152569081397327),(985,17780452909908651570057190087237705738),(986,9187568547375831818456),(988,12483674158),(990,98967590600828),(993,1040450275608486035),(994,1040449725315375251),(995,74962330121229603585056975),(996,119858445107263),(997,936862535235543207),(999,1121523315976560841),(1000,4243246592293017018410),(1001,6241566749),(1026,963872582959571002),(1055,69822365953245758243323967),(1062,1089990964980629592),(1068,9150296699674168885278),(1078,1035947775424913498),(1079,133054732320879),(1081,15436791927),(1101,8929260029966382153790),(1109,133056342933615),(1122,8855432564711244300430),(1123,1080969473349263407),(1124,1026942225639678146),(1125,113813011112078),(1126,131956831797359),(1127,576496490189807633),(1128,1117019161626460249),(1129,7584055375),(1130,1117024659184681049),(1131,571996609764109536384279568406),(1132,8412692696941886718105),(1133,9150670557827942441133),(1134,1121523314097250473),(1135,70374650413087),(1136,11879637135),(1137,15436726383),(1138,972895730972352647),(1139,69823436044572409724002442),(1140,8412692695292820635790),(1141,121510666264714),(1142,8412670175645416308881),(1143,68916594069877852527411339),(1144,3800308532600855978026),(1145,544997681681326127),(1146,1080983767806247005),(1147,8855301932278463569979),(1148,113808983597127),(1149,563016481593212990),(1150,927844335696650318),(1151,12886196287),(1152,12482781247),(1153,131956831281259),(1154,842269348727054478),(1155,16644751479),(1156,15436030071),(1157,16644882551),(1158,68915893012529460567990440),(1159,977345996164481046),(1160,9150512887854747615319),(1161,8043712770668483002454),(1162,616563055457122893113695993998),(1163,9150675063626592550962),(1164,132506722082992),(1165,118211527385238),(1166,968383331963191431),(1167,8523422700980246069390),(1168,119860592762970),(1169,126458467901530),(1170,8590688336),(1171,8043712753078981705863),(1172,562985691509096479),(1173,1121528814205984944),(1174,12886327359),(1175,1121523864993988761),(1176,119859653050432),(1177,716150961068228654),(1178,5866722219609308495918),(1179,4612203982418153283610),(1180,576496490458341424),(1181,70374918848543),(1182,68727060783121),(1183,968388282986913931),(1184,4612231018861204095058),(1185,80273610948732),(1186,864771402066083904),(1187,1040449725382910154),(1188,125908511481958),(1191,981890280272363584),(1192,932356186829086879),(1193,7584022607),(1194,7600896314770914394139),(1195,9187577558973267247304),(1196,119861129699418),(1197,15052993573043837698114),(1198,35667554709024130031992854),(1199,136353267245134),(1200,117660630048832),(1201,68915892971990466314748043),(1202,576525630670618671),(1203,14362312823),(1204,136353803870262),(1205,1121530462063755417),(1206,1085495613905100830),(1207,932341891634380959),(1208,118211795427475),(1210,8929021365024385925136),(1211,1089970077414260850),(1212,8892375591904674709648),(1213,842260551895662682),(1214,788217356300238987),(1215,842269348257251467),(1216,14430003350),(1217,8412584591307564245134),(1218,9187505471138766872729),(1219,7084234334675854352448),(1220,6899870504772298784910),(1221,932341340804694166),(1222,1117025761380720704),(1223,136352327721024),(1224,1085473625686343855),(1225,1121524407836917814),(1226,1121524408642306150),(1227,481935743771099215),(1228,869292043183980590),(1229,1116978473857392668),(1230,842259997576028190),(1231,1035945575462789254),(1233,851282595967000742),(1234,131951999442974),(1235,113260301770782),(1236,85766269542459),(1237,6161743979463571816470),(1238,7637794315864481456267),(1239,864793938631483456),(1240,8412526042313250930856),(1241,85769021038653),(1242,576496490189815839),(1243,941365585442832528),(1244,986406526565638286),(1245,576496490458308633),(1246,837768498281513023),(1247,788217355763310608),(1248,842269899086766219),(1249,932347939015483531),(1250,16107815023),(1252,66528238559257),(1253,9150670557827942449320),(1254,16107036775),(1255,16711983288),(1256,132505715417264),(1257,8855414550312466382990),(1258,16107552879),(1259,119859250413631),(1260,131955691233424),(1261,6936818043812565958807),(1262,35666521691354353029660697),(1263,1040445877024571527),(1264,1121528812326559913),(1265,126457662595150),(1266,563012083009732650),(1267,132506721845357),(1268,1085469226834428073),(1269,4612231018861271253048),(1270,72844938756707060769087634),(1271,4612231017210325770269),(1272,4612203982418153299997),(1273,11678195775),(1274,4722929496602325114971),(1275,7158129430352400441490),(1276,869297544769175725),(1277,517963990832963606),(1278,62128581500945),(1279,15906472108),(1280,932356186828955783),(1281,4722929492202868924445),(1282,33249407921889691792883726),(1283,12483543103),(1284,8590688344),(1285,4612194984014454849553),(1286,8596759265629327753272),(1287,1116979576859156510),(1288,837768498281513018),(1289,1116998267818156087),(1290,1035891143395270710),(1291,136354072559709),(1292,932353987067363466),(1293,68725584248858),(1295,563012083009683516),(1296,936862532081139847),(1297,4612231018861203963954),(1298,563012083009675324),(1299,6936818043812565958802),(1300,6973711525362110013470),(1301,7158124910807975280774),(1302,35665710034614558912618518),(1303,6494042121949904592922),(1305,52896777140706607834316860),(1306,65894094963313153764573319),(1307,74958123745603059991412790),(1308,72846488431799445993537592),(1309,1116976274834137143),(1310,517972787932512298),(1311,1121529363693240532),(1312,864790096045736000),(1313,8892199940523017183388),(1314,842260551761551502),(1315,68727396483134),(1316,512563700040256549024015990862),(1317,4612194984015327404061),(1318,15906513068),(1319,132506721845420),(1320,6936818044362321772691),(1321,1085473625619234989),(1322,8597034021494373867689),(1323,8929206034605582499975),(1324,4722911454162846146608),(1325,72543260848257297793810571),(1326,35667111987164711735410735),(1327,873796744135131270),(1328,1080990362997014590),(1329,517946396499173414),(1330,1117024664621293736),(1331,7084261359569871495198),(1332,8892127876879786115216),(1333,1116999922856960055),(1334,4353949569234174959671),(1335,14026743896),(1336,463901001410535438),(1337,4353683833214512390169),(1338,1121529912375124149),(1339,1080978823225868465),(1340,8486290489062865330310),(1341,5571448169104933314598),(1342,113812541137055),(1343,103915594293390),(1344,96218677321870),(1345,563012080190840849),(1346,96768768688167),(1347,968370137823658119),(1349,9187564043775399035049),(1350,12886425663),(1351,3948013102774872055822),(1352,132505110683753),(1353,9150675030637351862389),(1354,127008760971335),(1355,124806650757288),(1356,282280555275775397087943393298),(1357,1085473625216540847),(1358,932341340804661275),(1359,70424651904035451075747865),(1360,1080959577744744497),(1361,1080943079768596527),(1362,105563585765404),(1363,136352327991353),(1364,932336942758183047),(1365,968389382498336903),(1366,1085481872761684135),(1367,74962293209726508034818248),(1368,563012083009585200),(1369,7932964730244871307328),(1370,1040449725315760270),(1371,932341891634348167),(1372,4908719496545885456885798201131032),(1373,7084252354570109820987),(1374,119859653066815),(1375,4612194984014454988817),(1376,8080606258271045804187),(1377,936862535503962271),(1378,517963990765379610),(1379,6161707950666083065870),(1380,10603716638),(1381,66196326364169217751867527),(1382,12885917759),(1383,8855301946026721869968),(1384,105562780459024),(1385,1572993),(1386,119310837670039),(1387,136903225057464),(1388,15436013674),(1389,4611978784842115702810),(1390,576527280475324478),(1391,35738289143856),(1392,127007620407462),(1393,270248416054075421),(1394,544971293200973880),(1395,644075225155715142),(1396,131956831346800),(1397,563012083009732682),(1398,1121528813870252208),(1399,68723839295536),(1400,132505110650929),(1401,981897978933854239),(1402,16643973226),(1403,3948044634570407501871),(1404,571997214079711165617330774162),(1405,37783396506510983476994098),(1406,1022377595801264170),(1407,79172823998480),(1408,136351992184922),(1409,531472589483401241),(1410,1040449725517127830),(1411,96768768655499),(1412,114363102093451),(1413,7969961829221736317074),(1414,8486488679886492393677),(1415,481935193209561105),(1416,70374851805213),(1417,1080983771161509969),(1418,1040428282691043463),(1419,596757225045801650684908077250),(1420,1040455773166624934),(1421,70377133506589),(1422,1040455770549117063),(1423,932332544376094859),(1424,50033282474013),(1425,1085463728604979342),(1426,36574359866792833389576223),(1427,1044962120163614886),(1428,96768768532615),(1429,113812741693515),(1430,4612095881731566354463),(1431,114363102478471),(1432,569519219266552935536223912130),(1433,486447589735653418),(1434,932356186828890247),(1435,8043712772873949134986),(1436,4722911482202070376473),(1437,69521204589670402503540930),(1438,3948013091778883608607),(1439,117112015798416),(1440,4353827965996116467737),(1441,562985691509047338),(1442,4243215057748501389391),(1443,50583642456138),(1444,2515308503280075497729613917339700),(1445,9187564043225576104141),(1446,680108420758126662),(1447,70126220951341723503149250),(1448,932341891634380939),(1449,1121530463808970968),(1450,35738154917936),(1451,8322474087),(1452,35738087718941),(1453,8043712770123626700938),(1454,64877025058838),(1455,1067478468093370536),(1456,1121530461929537689),(1457,9150666037730405777500),(1458,562999986703556637),(1459,1049465168827113642),(1460,106114683740217),(1461,1040450275608510671),(1462,1121528814205984976),(1463,576496490122706969),(1464,48383880863775),(1465,4353949547791886106646),(1466,4353683833214512390166),(1467,6174736449),(1468,70377133531224),(1469,136905372786883),(1470,35738289143864),(1471,50583642456090),(1472,576525630670757950),(1473,576521231281930295),(1474,977398781045178520),(1475,8523377664984039940300),(1476,981899081869263046),(1477,132506722107596),(1478,544971293200973849),(1479,136349643120727),(1480,1044962122311327951),(1481,9187573055923462799573),(1482,119861331779735),(1484,981886983818403975),(1485,74960484928844494814052412),(1486,75264524642036289949384764),(1487,14563647579),(1488,64986920911189875035816070),(1489,86869405491230),(1490,72845455270019982500266044),(1491,7084261361769028911134),(1492,414381199000559645),(1493,38690238431651101231513651),(1494,7600896307069970800654),(1495,4722897966455654572094),(1496,837765749099683982),(1497,8892375593004656107687),(1498,1085481873164476589),(1499,1044962121573064870),(1500,576496490391207965),(1501,316950433269064891023038570546),(1502,8855364976076177235999),(1503,1121528813870399686),(1504,1085493966986928298),(1505,1117019165250551870),(1506,1089990971021205705),(1507,118211594018951),(1508,7301984406539018407394448899768392),(1509,1121523865262686420),(1510,972895731106177177),(1511,35737819283481),(1512,118761684885575),(1513,8929206035155875692742),(1514,1085494518957662409),(1515,8892357580805304344770),(1516,896281202871492633),(1517,1121528812863496361),(1518,8855148803289835233310),(1519,563016481592803357),(1520,981886983817895994),(1521,101713214709819),(1522,1040450275608019079),(1523,133053592002706),(1524,134706416525492),(1525,1026919682631073959),(1526,9187568546825404866761),(1527,136354878414967),(1528,132506654998729),(1529,7600554004360494235662),(1530,869297544769167533),(1531,8412710713539151020189),(1532,563012083009781839),(1533,1040445325188653191),(1534,8560329705971848167591),(1535,126458199400534),(1536,47757883100083163761082398),(1537,16617155297192223428673112734328700945),(1538,9187505488733838868674),(1539,119302380855327),(1540,1121529364297031849),(1541,70126220951343373106135234),(1542,136904768463029),(1543,8523413693780991524998),(1544,75264561580636860640370904),(1545,1121529364297220297),(1546,1121523865061171353),(1547,4243043903368260165654),(1548,512567327223543758684859515019),(1549,70374918938712),(1550,8486479672687237652682),(1551,8389263389),(1552,75264524628591471295561922),(1553,35667554925223303713710150),(1554,136354006221005),(1555,563016481592795165),(1556,102266997989527),(1558,111611974123661),(1559,4243246591743059877958),(1560,599232500292505204447992463560),(1561,4612194984014454841361),(1562,95668787273871),(1563,68725584363585),(1564,116009685147786),(1565,1085485721589465289),(1566,1026942225639629000),(1567,1094493471136538771),(1568,119857371389982),(1569,8596759261230744076336),(1570,13825335350),(1571,1121523315976298665),(1572,136353335009399),(1573,69520392757271530147299462),(1574,68727597654041),(1575,65894168840374084862853258),(1576,65894353330339971014918343),(1577,8412683685340961161351),(1578,8928787144308591132732),(1579,70374583304217),(1580,2031745),(1581,9150670554525783654568),(1582,98967590600758),(1583,927827294809628700),(1584,1044962122311000233),(1585,16107036726),(1586,8855419053359653683312),(1587,8966158069548157419667),(1588,136353804386393),(1589,1085463728873414798),(1590,1085463729074946190),(1591,968361341193633846),(1592,986375739837407374),(1593,118761685573767),(1594,932356186829086859),(1595,8892371089404827590823),(1596,1035924132972314758),(1597,837765749099577482),(1598,936862535235526815),(1599,1035945575462789271),(1600,8080547694432385982598),(1601,842260551895662646),(1602,869298643206905910),(1603,128108541042822),(1604,62128581705807),(1605,1040428282691272873),(1607,1067455378080784550),(1608,130305752514731),(1609,72542412014223955658661931),(1610,571997215002192502084613578894),(1611,68175828475979),(1612,963883580156223566),(1613,927827290380312637),(1614,117657945587801),(1615,1089954680358510679),(1616,128104850071694),(1617,8486443636193032790150),(1618,532372856252041408883350126726),(1619,981898531710288010),(1620,136905372336297),(1621,1121514518809747640),(1622,842269899086880907),(1623,316950433084579427643176747034),(1625,131955220422710),(1626,576496490122649617),(1627,576525631073640507),(1628,563012080190840879),(1629,927828388281180175),(1630,66497856824778177679360139),(1631,616566985757421332852572029101),(1632,716156463526002742),(1633,119311374590104),(1634,563016481593065532),(1635,8120893520),(1636,563013731270271036),(1637,517963990765748250),(1638,70377133531216),(1639,9150566931049000927325),(1640,563012083009781840),(1641,9150512885655724359771),(1642,4612231017210392879133),(1643,539799891323714469535376998460),(1644,9187564045974489211056),(1645,9150454358653925695640),(1646,15637995687),(1647,869282146840879158),(1648,66195846802871445708161179),(1649,576525630670954558),(1650,563013732679901276),(1651,16175112368),(1652,8523413690482456576143),(1653,569518312424582741825109966982),(1654,896281202871910422),(1655,65894095012852750739628170),(1656,4612194984015260254237),(1657,132506654736553),(1658,932341339932188702),(1659,14497112150),(1660,1116991675178483832),(1661,896281202939060246),(1662,963836848563445846),(1663,68915745429563624255717533),(1664,87421510336535),(1665,105559358136384),(1666,4058770143805837008938),(1667,1121529363625943209),(1668,1116961434917298230),(1669,711653963477475462),(1670,1085473625417834557),(1671,4464503913093844484121),(1672,1121502422705234089),(1673,9187577554575019221164),(1674,74960485050441682538389526),(1675,98967590600810),(1676,1026919682631098536),(1677,927840490828922958),(1678,15435948079),(1679,981870484633411611),(1680,9187564043226314031272),(1681,8486484121854260568154),(1682,3948017612972643278879),(1683,8486295003659353809030),(1684,8043618171438351753274),(1685,96768767647783),(1686,517963990765592601),(1687,16242229367),(1688,1035926881885814886),(1689,517946396499173398),(1690,102258205646891),(1691,711654509138894875),(1692,3947868970543292342289),(1693,70376663924798),(1694,544998782938046534),(1695,1085495067438088337),(1696,391843957598109727),(1697,32989308665882),(1698,7932973744041330139274),(1699,1121523315305357481),(1700,9187311814154826997899),(1701,8855365002466603892790),(1702,270248416590946333),(1703,864749406531289136),(1704,13825335343),(1705,1085463728873529489),(1706,391843957598208031),(1707,14942425704639981224002),(1708,9187568552323835429075),(1709,8117553800061904306330),(1710,986402681496264843),(1711,1085487920612253835),(1713,1121528813870096557),(1714,97315168198715),(1715,932341341542989959),(1716,1121530463808970936),(1717,9150566958538603757696),(1718,68723839295544),(1719,9187564043776405405867),(1720,8560329705974331457736),(1722,1080983764786307162),(1723,70376663924795),(1724,563014831989858363),(1725,1080943081580781584),(1726,563016478237351991),(1727,58639802126322834567553158),(1728,62128514523165),(1729,981897978128842833),(1730,13825482830),(1731,1121528812259319953),(1732,131948509593679),(1733,837748703111946294),(1734,113259899117592),(1735,4243161012903638130719),(1736,896279553872953431),(1737,1040455773166362759),(1738,7600900817820719300686),(1739,8855364967280486629423),(1740,1116971876787626000),(1741,74958714054896727775215663),(1742,65894057939194776144822302),(1743,119856431865872),(1744,1080949679992610877),(1745,15052993575241854238749),(1746,1121528813870317752),(1747,539806540489477797792937861190),(1748,68727597654103),(1749,75264524642109967228846280),(1750,409872651033993247),(1751,6107627574),(1752,837719562094108699),(1753,35968458011863079627120671),(1754,105561036013630),(1755,75264192533107112520720444),(1756,927827291252809756),(1757,544992735355478071),(1758,38689869460740280534294590),(1759,1080977168656080974),(1760,1117005962520567865),(1761,9150395803062139101241),(1762,927827294809727057),(1763,1080962878159519856),(1764,132506721951920),(1765,14630600797),(1766,7158178969948368552070),(1767,1121529913448865973),(1768,65894353240215193989414934),(1769,1049407440238239823),(1770,9150454359204419666040),(1771,111608819572762),(1772,8929251051358054056055),(1773,914281307998478365),(1774,15436013683),(1775,1080990361922691111),(1776,8892353066758370107560),(1777,614084150665624593343284109374),(1778,136354072551514),(1779,1966209),(1780,8929093430319905046642),(1781,16644014199),(1782,126451824091242),(1783,72844274462224831493054524),(1784,136351925067834),(1785,562982391833141274),(1786,136355548946544),(1787,126454038716440),(1788,981883686357368922),(1789,1117005967486820430),(1790,9150566947541339070491),(1791,1116994972370542650),(1792,9150512885655724359772),(1794,136349911810141),(1796,12886327342),(1797,131951865233501),(1798,117657945735257),(1799,58034896418086111723847830),(1800,54408008319293133406470192),(1801,1117025762320228430),(1802,563012083009323025),(1803,68727060783183),(1804,414381199000559647),(1805,136905372475561),(1806,72846304009446391815987376),(1807,1040450275608486038),(1808,4058765613815044628494),(1809,1117012018358452376),(1810,702630268930703439),(1811,69823878775441777262977166),(1812,105565599481966),(1813,8117553796212875042955),(1814,981898531508961415),(1815,66499000698579723998519450),(1816,102262903267371),(1817,132506654875817),(1818,72845824349060080711811248),(1819,72541305124040277894774815),(1820,1080981568514555993),(1821,4464503914743111925791),(1822,963872585039945786),(1823,851283145722814606),(1824,8486484144393913065499),(1825,544998782938046486),(1826,16241401970),(1827,15436054639),(1828,117656066662489),(1829,126456320352314),(1830,126454307086364),(1831,126458467835994),(1832,981863891188031569),(1833,869295894897729693),(1834,1117024663345430617),(1835,1117010367815032890),(1836,1117012562409136157),(1838,596756922740532746384017973387),(1840,4612194984015260295227),(1841,1117005970171084857),(1842,7637740263871517638790),(1843,16644980855),(1844,105563720433774),(1845,9150427321111833264248),(1846,126456723005504),(1847,1085463728873414795),(1848,1035908187906162799),(1849,74962293182698311858643142),(1850,72846193301955953345216706),(1851,136353267253359),(1852,563013729458290717),(1853,126454441304094),(1854,133056410730662),(1855,986402128519151755),(1856,936862535571259531),(1857,13960339651),(1858,14497276099),(1859,1049465170840576134),(1860,69823436044572409723961478),(1861,4243016880121228550169),(1862,1117005967487271004),(1863,136904567160984),(1864,8389328925),(1865,562999986166915101),(1866,1085497266461343889),(1867,1117010363922890814),(1868,1121528813870399662),(1869,752164363649351735),(1870,1094498969097773234),(1871,8855279415932480438384),(1872,8486344543253510054022),(1873,8043712773423704948874),(1874,6862837375893064073265),(1875,4243142982560129671193),(1876,38690238206454625577918489),(1877,932332544376094855),(1878,13825441903),(1879,9150287690829337698363),(1880,6862603176618752426010),(1881,131955220668495),(1882,8892267494516890919078),(1883,118761685377159),(1885,136355549028477),(1886,648586521364127759),(1887,8892393607397661745211),(1888,1067455378080784423),(1889,64683361205121973517738054),(1890,4612167953620597694493),(1891,1035924683063902376),(1892,414381199000330269),(1893,75264044855604722401665196),(1895,1085494517749383337),(1896,5050884557257033510424541899374731),(1897,5050891988524120531592713103032454),(1898,8523382168583667310797),(1899,133048558133277),(1900,14362271850),(1901,70376328232977),(1902,64878568546366),(1903,1121502422705283248),(1904,576525631073640510),(1905,596757225156504630374375481510),(1906,414381198799192090),(1907,133055068405939),(1908,1085494515534741673),(1909,1040445325121503367),(1910,8855279414832968810608),(1911,116004651491402),(1912,85769021268059),(1913,9150449853946866901047),(1914,65893541236686135010869312),(1915,8855419042361449373723),(1916,70376865103959),(1917,8929187972372545552476),(1918,599232802117798418224710410263),(1919,4353823459647710224415),(1920,8929151943575325261886),(1921,10603716663),(1922,48060446713487482973331513),(1923,4353724365611158724633),(1924,72846193157825370428661928),(1925,684626314170916880),(1926,7895918115860286930974),(1927,12885418031),(1928,105561036013615),(1929,132506520658095),(1930,72543592475269423551930390),(1931,1035941172583776318),(1932,6862891425688883683386),(1933,10604257310),(1934,62266763741812899168116753),(1935,927810250299105334),(1936,69519064361983850234699835),(1937,136904701403248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577883 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c3f589fb0fed 0x3c43f484b10cb2 0x80c044815b01ae 0x27cc39181410fbe) (w 0x80e56484e70fce 0x314c3fb8ac50fd1 0x1fbc0a087df0cae 0x1fac78781610e8e)) (q (w 0x320c09d815702aa 0x1f7c3f382030222 0x139c56481410e42 0x2dfc06b8a9c8407) (w 0x11ce258844713f6 0x28c5e28e5d14b5 0x306449f8c7912a2 0x3bc3c58a4903de))) (q (q (w 0x1ae43998c831316 0x24cc3f780fd08e6 0x195c29e87f7042a 0x19643f587fb09ea) (w 0x1f7c56487e70406 0x320a239c4e70282 0x19644c5897f146a 0xc1453f82708e43)) (q (w 0x31e454084df1b4a 0x41c52481ef0ca2 0xc7c29f8cc101d2 0x57452287e10e8e) (w 0x1c8c0b2809d02c6 0x195c10a893308e6 0x1f9c39081550ff6 0x2b2410181410fbe)))) (q (q (q (w 0x8a4504420389ce 0x80c0a8834288e7 0x22ba273cd3b0407 0x14fe313886d1e42) (w 0x1c861b4836b0831 0xf9e20c83e7082d 0x346a3e0c56113a5 0x17b419947d584ca)) (q (w 0x13d408f8d431c32 0x1f5e257852c8667 0x22d23edc2610bcd 0x161c2f347e994b2) (w 0x252e16082b890db 0x19024a6c54b16bd 0x7c0474973895e 0x23e0da88fe803f))) (q (q (w 0x10c20dac3fb1d65 0x172404b44318c4a 0x1afe00986be812f 0x3b6a478c34511e1) (w 0x16ec202468d8d1a 0x1e4e7428792880b 0x288a47fca8f0405 0xbbc64949a18c32)) (q (w 0x28763158efe938f 0x2aba179cce705e5 0x3a1459d45e18bc2 0xe8674183a09447) (w 0x1ed2518c36f1815 0xd2410f47b58a9a 0xf5605c83d48693 0x34ea1a3c3470579))))) (q (q (q (q (w 0xdbc5a74a358c46 0x2e0d0800a9493 0x12520d0c17d0d49 0x15040e346a58c46) (w 0x150631385c4838f 0x7a133cb7b04cd 0x2b246ce401f800e 0xcee19d8d9a8b8b)) (q (w 0x2c6a52cc66b1775 0x12346d346898d12 0xe7612d839c94b7 0xffa01cc6910071) (w 0x1a4429543ff8cd6 0xcf619e8ade8a57 0x13a348c21513e5 0x1a1c2b8404f96f6))) (q (q (w 0x174e0cd85d28ae3 0x296a05bc0b70f0d 0x1bc01b46878c46 0x27ce2bd8a4e8f0f) (w 0x24ac57682671499 0x2936533876884cf 0x1e4a52dc4411439 0x15641ca80071c4e)) (q (w 0x1282533cc0f1632 0x111c4d04a898bf6 0xda547c7770f06 0x3af43c24a9d958e) (w 0x14b45238e0c955f 0x2c6e28b870a958f 0x1d3a4f9cd6313e5 0x1c3c3ac874f8d06)))) (q (q (q (w 0x189c3ba4759915e 0x371450447758ef6 0x14fc4064b3b8a5a 0x13d4398453f8c4e) (w 0x14b449284b11c1a 0x234c6324627891a 0x31343c14b4f8452 0x2d7e38e87770f0a)) (q (w 0x33ca02ac055029d 0x34ea0ddc1bb039a 0x75464541cd8c3e 0x2e9c3c24b9798c2) (w 0x47c4014ba78ed6 0x221a5ddc77310b6 0x2bfc3874bbd977a 0x2bfc587892295ff))) (q (q (w 0x34ec4f1896d15b2 0x2f1606c834692db 0x302e004800f0121 0x1a0c60ccc971119) (w 0x30643a14c2b9b0a 0x22ba3a1c86b117a 0x29343c14b5796ae 0x318677987de949b)) (q (w 0x1fd441582cb1175 0x322e1da843c98cb 0x32363ef86291019 0x2074396830f1375) (w 0x324e56987e71006 0x2e343bf83370f05 0x1c743be830f144a 0x1e14620876b0eda)))))) (q (q (q (q (q (w 0x1bda64bca070eee 0x32c63b6877f04a2 0x2dbc39f4ba7974e 0x13d44354cc18ff6) (w 0x1d2418f88169ac3 0x358442d49a99352 0x340e68188209ac3 0x8c26b9c25b1e11)) (q (w 0x4d44a24187830e 0x54c6da4d9b8272 0xf4c66688209b3b 0x3c40778ab5128a) (w 0xdc4c5808d15a6 0x4146d24da782a6 0x12c42578727105e 0x369c40f852d0952))) (q (q (w 0x367473685b71056 0xdc20d8ad31316 0x2574416472782a6 0x369e32c8c7a903f) (w 0x31ea6dac08d1552 0x36d409d808d1596 0x369e0468da69597 0x35c0a98655103d)) (q (w 0x68c32c87fd1316 0x26e43f089611b4e 0x2345658d9b128a 0x1f824dcc139103f) (w 0x20a441887270862 0x26e440f8d5d0caa 0x16e44134431842a 0x41c4c5481f9056)))) (q (q (q (w 0x2b2e2668c149373 0x2c5e24088c9162d 0x366e415841f1039 0x149a6d3c41f1021) (w 0x96c4364db5883e 0x37161e0852c90db 0x156c01a81f90341 0xeac0a340359a86)) (q (w 0x2f5c7408c3a828f 0x6e411841a1871e 0x13bc11d8b3083f3 0x30a41db87750b8a) (w 0x11f474e84870ca2 0x1dc43bc83870902 0x195478d86570a76 0x15ec58b8c108903))) (q (q (w 0x1dc650685e68b8b 0x1dd640885b7101d 0x1de641487e90fe5 0x1d223f4c5c10eb5) (w 0x347c40381151a6e 0x1fa63f48750941b 0x2c5e6998b6907e9 0x2082598c3db06e5)) (q (w 0x345a5b4c7310592 0x36c43f54c118b82 0x176621185d89877 0x251c20b80431d11) (w 0x3d405f4d1f91ca 0x24940a38a089a6f 0xc340a0893906a2 0x317c27b8d82828f))))) (q (q (q (q (w 0x249cca090a5a 0x34ec62fc6250cae 0x35ee2818d7a9b07 0x1bfa609c5eb1825) (w 0x1704341843b1b06 0x26426c1c6fd0792 0x12c4486870900b2 0x106c6698a0910da)) (q (w 0x97c0b286f3124a 0x50437d83430dfe 0x1a0c1fd870d1b06 0x31b2384cd7b0a06) (w 0x195c38a470d83d2 0x3b1437f86fd0c4a 0x1c245688ad3175e 0x8d40ee86989af7))) (q (q (w 0x2bb20eec2c3058e 0x20c211ac92b07e2 0x3782660cad31982 0x86411f4d839c66) (w 0x1a0c330421983c6 0x203c29a880c8cc3 0x285650a87f29b63 0x8c463c802d1c59)) (q (w 0xebc0534de1811a 0x39c0768944814f 0x2c7e5848b1e81db 0x14b2701c4af0925) (w 0xba595cdad1656 0x1f5c417402f83b2 0x12bc53741d995a6 0x2c560438b1494df)))) (q (q (q (w 0x14b2681c6551a05 0xfec2734e078842 0x149e681852689cf 0x292a716c4af198d) (w 0xef45c44a4b8a06 0x397e25784909cb7 0x2882740c6570a79 0x14fc0354a218046)) (q (w 0x39ce5eb8e728a7f 0x3a82741c683116d 0x2c1a74ec007010a 0x7d45278007190e) (w 0x97c6548ec7040a 0x1040254eb39322 0x1d458483d100a2 0x2c261f986f480a3))) (q (q (w 0x2822567c197159d 0x16dc3ad465f8cbe 0x1a0c2e786669d73 0x1e14668877e8b9f) (w 0x15ec2e98a4e99a3 0x174e2f58ddd1cce 0x153c241848d0d55 0xb5407e8ec70c5e)) (q (w 0x1aec0ed862f1952 0x1faa16ac2c10ba6 0x198c2cb84dd0caa 0x2b416a87f90c66) (w 0x1adc2e9800104fe 0xb0434c86a30fea 0xa3c119824d04a2 0x350c577835103c2))))))) (q (q (q (q (q (q (w 0xdc3f6878905ea 0x35dc0a0830f024e 0x1a146bb82b10d0a 0x3bc3754127861e) (w 0x2a9c6b6424d81e2 0x189432a800084ff 0xd461e4843a85ab 0xb546f2861f116a)) (q (w 0x328472e8a648877 0x3c45c88c0f127e 0x5740af8e0089bb 0x19a4434843b0ec2) (w 0x8ec20b443b8c3e 0x285c334843b072a 0xb5431586b91216 0x195c40a423b8c3e))) (q (q (w 0x1894000861f0476 0x93463386ea8477 0x2f1a21dc0890106 0x411d85590bfa) (w 0x242c31586b90c4a 0x19a450b83f28b2f 0x242c11d843b10d2 0x18ac35c86250002)) (q (w 0x101a2e9c2d50c3e 0x1bac22f84a70712 0x174c38b8071049a 0xf2402f86710b2e) (w 0x242c11d843b10d2 0x18ac35c86250002 0xb546f2861f116a 0x8ee30f878300e3)))) (q (q (q (w 0x93638882511051 0x864762815f0e95 0x19a41368261006e 0x2bda203c2330cea) (w 0x19a4293443b8a66 0x106c1a786250002 0xb042cf85a716da 0x19c412f85f71ad2)) (q (w 0x8cc25486250002 0xda293c5330792 0x10ee33a85270876 0x5e409181210305) (w 0xb456a825f02b6 0x159c2b28e9911c2 0x15ec5bd84070876 0x18ac35c84c907f6))) (q (q (w 0x19a41a0852c880f 0x10ec1368cc08877 0x8cc26484a9080e 0x1c431586b907f6) (w 0x10ee61b8828880f 0x38cc6e782651a2d 0x12a420388b70876 0x189400080710af6)) (q (w 0x8cc5778820880f 0x373c1328df88877 0x1954446843b1c66 0x4038857b080e) (w 0x373c3ea44078c4a 0x207221dc57b1c66 0x216c435843b186e 0x301221dc4a90caa))))) (q (q (q (q (w 0x149e5bd8b4b1292 0x217c2cbc2351809 0x165a21dcb7b0876 0x149c21d840719ce) (w 0x431586b90c52 0x101e0388b7b0c4a 0x8d41c385f717a9 0x2a245ea443b96f6)) (q (w 0xed65c58387076a 0x360c2fd8bcd0569 0x74c2bd838316a6 0x95c5f545979b4a) (w 0x74c2cb85671d32 0x15342bd83831b4a 0x2e4c5a9854d0876 0x18ac35c8071080e))) (q (q (w 0x2d4a038c6250002 0x8d46028b93076a 0xed62bd8b7b19ce 0x101e5f58a9709c1) (w 0x101c12b85f71d31 0x2d4c1c1854d03a6 0x3884414443b9b4a 0x325c649806f1b66)) (q (w 0x43388cc10caa 0x19d401b82ef0c4a 0x165c6e78d828b2f 0x18a429384c90466) (w 0x1c41da843b0af6 0x18ac35c86250002 0x165c5fe85668b2f 0x189400083b50af6)))) (q (q (q (w 0x1c022cbc62b0d72 0x353c2e9c8211e3a 0x195433a866906aa 0x35a41608655192e) (w 0x97c74784070c1a 0x165c130825b04ae 0x8cc21d84c90a4e 0x18ac35c8629076a)) (q (w 0x1c417786250002 0x2c642ef87ca8877 0xac2293c3951722 0x286c6f542b1861e) (w 0x379430f88b50792 0x10ec3c18de5023e 0x314a2cbc0710c3e 0x2c646078c350052))) (q (q (w 0x1a161f383868c67 0x2daa2cbc2d50b2d 0x187c2cb8869173e 0xb546f2862b0d72) (w 0x36b2355c43b1bd6 0x21a41ca8e75078a 0x1aac22084510b2e 0x18ac35c82d51bca)) (q (w 0x1c43c186250002 0x187c21d88a110a6 0xdc10c882680e3 0x19a412b82650b2f) (w 0x8cc03886290cea 0x194461486008d57 0x1dec3d980368d77 0x248c041808515b2)))))) (q (q (q (q (q (w 0x14432a841515fe 0x433a842f07a2 0x1c444788410c4a 0x128a3d9c0310c52) (w 0x1f2e228860b0d76 0x1f56602853b1842 0x431586b90f66 0x210c44882ef0c4a)) (q (w 0x1ece038890b0c52 0x1f5642188910fa9 0x2242208b2b0ef5 0x28841cb8c531556) (w 0x12a431488910cd2 0xa12544c62b0d72 0x2a24472428588be 0x193a544c62b0d72))) (q (q (w 0xa14698858713c2 0x9a41198596850b 0x1914698891910da 0x19d433482850c1a) (w 0x1b5429d8ad9115e 0x10bc32a89231512 0x4177890b0faa 0x1c431586b90c4a)) (q (w 0x14da2cbc6290f66 0x22bc21788430d56 0x18a43ea8ad90702 0x18ac35c82ef1216) (w 0x14de03886250002 0x34c4355c5871515 0x14dc14285970c1a 0x19544918a890daa)))) (q (q (q (w 0x1ecc3ea842f0a76 0x431586b90c52 0x1c448582ef0c4a 0x19545bc8922850b) (w 0x445784a90cd2 0x1d6229bc6290c4a 0x18a4430816f02d6 0x165c15888268b2f)) (q (w 0x1c431488af050a 0x47c32a89228b2f 0x4314877b0b2e 0x39022cbc0710c4a) (w 0x248c27a8b7f02ba 0x3ac5e6850d0882 0x18ac35c84c90b2e 0x1894000890b115e))) (q (q (w 0x3aa22cbc0710c52 0x18a445786750cd2 0x165e03885971bee 0x218427a851b15b1) (w 0x1c431488af050a 0x146c0b08e408a37 0xb544918597104e 0x2b6228dc0710c52)) (q (w 0x13d428d877b1a4a 0x218445782d51246 0x1c63148071050a 0xdf426084511445) (w 0x2ba470b88ae850b 0x18a4430892300e2 0xe3c72d451b85aa 0x14dc4ab864d06f6))))) (q (q (q (q (w 0x242c038862b0d72 0x27d228dc51b05aa 0x248c0388ae90cd2 0x146c30188af05aa) (w 0x249228dcad90c52 0x3bc58245378cd2 0x299c2cbc5fd0312 0x23a40448083011a)) (q (w 0x371233ac3951292 0x19d403884a90cd2 0x146c0a8823b0982 0x18ac35c86250002) (w 0x57c23946758c52 0x195425486690cea 0x1802239c6250002 0x20c2cb4287850e))) (q (q (w 0x165e2a38e270112 0x1a1233ac94914cd 0x1c2a342c3951292 0x2a0c60f875502be) (w 0x1d66187841f144a 0x234c11481611a05 0x1d6631280010eb2 0x21449f89d90d09)) (q (w 0x8a46b0815f1d12 0x280c3a847b38d66 0x19a449f83c102be 0x106c038862b0d72) (w 0x1f544df8a2a8fab 0x1d643d98537085a 0x33dc03886290b52 0x16042398c3f0d66)))) (q (q (q (w 0x146c32a81510476 0x18ac35c86250002 0x2dac22886848a6f 0x7ac2b082308eb3) (w 0x18344b1800b056a 0x128c25086bb179a 0x1aee040854d188e 0x1d6443283c91dde)) (q (w 0x221c37284f50102 0x33dc03886290a6e 0x19542c08c3f0d66 0x1ae4312800105de) (w 0x8ec239851b0c56 0xa940a7453782a2 0x58428782e50f67 0x1d8c091805302ba))) (q (q (w 0xde443586511b02 0x24d435d87590bf2 0x14dc45e888d1286 0x30fc35980710c52) (w 0xe1c6238655042a 0x16042a682ef0f96 0x33dc28d81510476 0x431586b908e6)) (q (w 0x234c43140538c4a 0x372c37680810eb2 0x30fc31480531162 0x16040388cf70d66) (w 0x1ae431280010caa 0x8ec239851b0c56 0x1574250405382a2 0x8ec02985fd0bee)))))))) (q (q (q (q (q (q (q (w 0x4239851b02a2 0x14e31586b90c4a 0xcb6195832d0029 0x54c19c87451519) (w 0x1ec47f8ad086f3 0xd0c49687f300be 0x24b441f81530672 0xb9a287c343151a)) (q (w 0x8c401581ef1742 0x2b5415a45378ada 0x264a359c5650abb 0x3ac51b86b3144a) (w 0xc7c27c854f0cde 0x14dc0db87f3154a 0x17ac29e850f02b2 0x54c19c87e506f2))) (q (q (w 0xd0c10183fb151a 0x146435c450f925a 0x13e43f983c90a1e 0xce41018379154a) (w 0x254568437982a6 0xd0c101866f02be 0x56a1bcc379012b 0xf241c5867915ce)) (q (w 0x80a1c5c3430406 0x25455284f91dca 0x143e0a983390222 0xe2c35c8eef035d) (w 0x143c3f983c902b6 0xde43f8820307f6 0x13e41a181530672 0x3a820d7c095154a)))) (q (q (q (w 0xe2e1a18159000e 0x1fdc28c8c6f0d71 0xe2c3f983c90cae 0x80c55284f9035e) (w 0xde40a983390686 0x106c5484095812a 0x382404a8a8c835f 0xfcc37d40959e1e)) (q (w 0x13540b081670452 0x25410183430cde 0xe2e1ac890c86f3 0x3c40ad81611731) (w 0x8146b18b668a1f 0x1d242108d7a8d67 0x20340b081670f62 0x15bc5fc88110af6))) (q (q (w 0x25435c880f0406 0x1aee1a180590282 0x59c10483011759 0x94c10183fb0bc6) (w 0xc046da88108603 0x26f427a8e3d0d76 0xb7c02c809d05b2 0x5041bc83430cde)) (q (w 0x35ea04ec0950406 0x1d24694816713fa 0xd0c10184d51ca6 0x203c04e809506f2) (w 0x58419a43018282 0xcd61a189bd1a22 0x107c36f8c0d06b9 0xc0419a880f0406))))) (q (q (q (q (w 0x50404a8379013a 0x97c6e489908603 0xde40a083011022 0x3aca180c09d012a) (w 0x34a446943358af6 0xc0419a881102c2 0xd0c10184d5013a 0x2760a08379012a)) (q (w 0x5943a48dff067d 0x2541a1814102c2 0x1c24388409d813a 0x2541a181670406) (w 0x8a4101866f07e6 0x135404a834302c2 0x59c101866f1612 0x2541a181610452))) (q (q (w 0x1034645409589aa 0x26c32b853d0aca 0x6540f48c6d1d8e 0x178c2f38a4f07e2) (w 0x302c01f8a268603 0x31b40b280250122 0x66c0f483230456 0xe2c16b89b0804b)) (q (w 0x38cc5e1433599ce 0x161c62c8025066a 0x961808025066a 0x32a41708a530669) (w 0x1e045078594867f 0xde632b877d133a 0x1d1c4b486890ff1 0x1ae448383791a82)))) (q (q (q (w 0x41408681a31c3e 0x2fd41158b670582 0x8a40b2830103d2 0xcfc62c84d502d6) (w 0x2d9c17d8990867f 0xcfc19a8e3303ae 0x961808095004a 0x1cac42980d9073d)) (q (w 0x27dc5af83690fca 0x195c29e81290606 0x1bac5fd8d6a867f 0x2c3c5fd872c86f3) (w 0x313439b86f30e3e 0x1f0a1bcc4d506f2 0x25cc32086b90952 0x1656626873b0c0a))) (q (q (w 0x1aee58c839519dd 0x1aec35c8c6913f5 0x1cf43fc88bf01b2 0x13541bc8cd30b2a) (w 0xde6733853d18b2 0xde43c18c4d0e39 0x195c19f830503de 0xbb41758c5b1536)) (q (w 0xc944c882c103ae 0x1354180809502e2 0x1bbc669433f804a 0xc0462c833f195a) (w 0x3b2a012c02509aa 0xe2c763899103d2 0x339c0128ca90af6 0x313455c40258602)))))) (q (q (q (q (q (w 0x12a43e18e76867f 0x111c5888d3b0d72 0x1e0c37588bf16ca 0x399c04a833f0ec2) (w 0x316462d80770cae 0x5b42b78ce71d96 0x940b789c102ce 0x1de18081d70582)) (q (w 0x7a4176857b16cd 0xc04012816f00ee 0x316404d8ba480ef 0xc1c1c585871942) (w 0x5b411480771322 0x339c26a8301004a 0x316c0e88b06804b 0x1de5b3820503ea))) (q (q (w 0x106c26a82291249 0x316472982110bca 0x316449243019322 0xc1c6f784d50452) (w 0x26c4195822918b2 0x1dc7198ce70602 0x13544c880251b92 0x7d40038d2680ef)) (q (w 0x32a42bd86b31d8e 0x944c88dc900ee 0x2543418ac680ef 0x143c471830190e6) (w 0x14fa19fc4d516b6 0x34ec2ab8d2f050a 0x1354471868312da 0x3c32142c57b012a)))) (q (q (q (w 0xa1462986830a2e 0x89c0068b29067e 0x940e78cdd037a 0x179420d81eb05c2) (w 0x3b2c2bd8b670412 0x53a142c07719ce 0x2cfc21e80d307de 0x21c55b814302e2)) (q (w 0xa1a069c09b0012 0x12020a1c36d002e 0x32422c848b0a2e 0x196c0a18c4b17ae) (w 0x13540488171085e 0x339c76582e1004a 0x106c29d807705b2 0x129418040c98136))) (q (q (w 0x2340ac88e31d0e 0xa1463d80d30192 0x82410385e50836 0xb645b386b303d6) (w 0xb84765864b0c8e 0x339c26a857b0b0a 0x34ea03bc077004a 0x16dc0a085cb1d76)) (q (w 0x34ea064c815116a 0x21437540d39cee 0x5c60008f008287 0x1b5a142c095175d) (w 0x25446042878266 0x50440986591112 0x3a4219fc5770603 0x170c4594379895e))))) (q (q (q (q (w 0xfbe18080011a76 0xcfa22cc3990dad 0xfbc3ec44819c8a 0x22428743ef9c8a) (w 0x14fe3eb88788a1f 0x23022bbc30106a5 0x1c522cac659109a 0x254c70388b91646)) (q (w 0x1ace72283ef10ce 0x327c359824f1441 0x21c078802910f2 0x1ace2d58e4507de) (w 0x1b7e1178b2314d1 0x3bc43c8c9f0b29 0x16ae35986d70b56 0x12bc0828da5117d))) (q (q (w 0x22e472e8879029a 0x14f425488ab0b6e 0x469d83ef1166 0x16ac2ca8e450602) (w 0x391418081708b2b 0x3ea2cac59502e3 0x22ac2db88b90a4e 0x310a2d5c8b30a7a)) (q (w 0x24fc5c888b90836 0x14f407d8e9d0a4e 0x7bc5a885ab0466 0x1654003800f07de) (w 0xc040008f011c8a 0x39c77d45959c8a 0x2e7445f8b8d0e76 0x2304444882d09ea)))) (q (q (q (w 0xc1432c83071bd2 0x1b5c52f8ee9016a 0x22ac2db8eeb1172 0xc04427833f10de) (w 0x16ae4598e4507de 0x15fc0db825b1dc5 0x9612f80248d67 0x1384379c221149d)) (q (w 0x21e477c88bf0af6 0x196444486bb09ea 0x22ac2db88b91182 0x22cc29e8e4510de) (w 0x16541f785ab03d2 0x472283011a76 0x16dc35988b88b2b 0x14f4459886f12ee))) (q (q (w 0x25da2d5c3ef03d2 0x16dc45c86b304ae 0xfbc29e88b310de 0xc5c51783ee8df7) (w 0x23043af87810226 0xc5c2bb47099026 0x16dc45945778466 0x20b412f88b90e57)) (q (w 0xfbc384833f0aee 0x204c3af8e451182 0x150c35a86e2867f 0xcc026859303ce) (w 0x140c0a4866703f6 0x85403f87150e56 0x34ec18b811305ea 0xfbc18080011c8a))))))) (q (q (q (q (q (q (w 0x34ec43788c10ebe 0xc040008e450f02 0x1d7a019c813067e 0x76c519404d9dae) (w 0xfbc18b830105ea 0x10546488e948293 0x2346358261086e 0x12bc14a41e787de)) (q (w 0xcdc07588bf10f2 0x22ac1a5875f02f2 0x79c0a481111316 0x204c3af8e45009a) (w 0xfbc019808d1182 0x2ab420b41499172 0x8bc02689250836 0x39140a4882d04be))) (q (q (w 0x22e401983ef011a 0x391418080011a76 0x526281868c8067 0xc5c019850318a9) (w 0xce46088130ebe 0x197a0f3c5bb148d 0x22fc39d89c9097a 0x26443fb8ecb05ba)) (q (w 0xbd4183830f105a 0x7ee72283ef113a 0x22ca16ec6f91059 0x25d445c842d1562) (w 0xd2c1f7823304be 0x477088b2867f 0xd1a2bbce450602 0xbac06c892b1d82)))) (q (q (q (w 0x394c0b582c10e76 0x1e040fd819b032a 0x5c41778001011a 0x22e419f87f707de) (w 0x24ac17541718aee 0x66c729816b0412 0x8bc11681b703f6 0x22e419f83ef02e2)) (q (w 0x37cc3af41718aee 0x444d417182e2 0x5c40fdce450602 0x22aa0b8c8c105ba) (w 0x38c3fb42dd8b56 0x22fc16d8da4867f 0x15de2548c9f095e 0x164e107857b1491))) (q (q (w 0x16ae20c80490cf9 0x267c34a8049194d 0x1a362bd8d6e8cbf 0x1ad61178cdd082d) (w 0x104474483eb11b1 0x1b5a371ccdd190e 0x1be61f78bfb0632 0x21e42bb804d16ed)) (q (w 0x22e412f8527105a 0x21bc45585b70df6 0xfbc0a2853d1166 0x2dbc416404d8902) (w 0x16dc45c825f0fee 0x120472283ef1166 0x1d7c0ae873b0466 0x116433e404d809a))))) (q (q (q (q (w 0x2344c5813b0266 0x16544bf886f1156 0xca22cc48107de 0xa1c4c5470985de) (w 0xa1e1f78595195a 0x20b235ac6b50bcd 0x4446808161145a 0xa1c40981710e12)) (q (w 0x68c4558bfb0fee 0x25bc04681db045e 0x12041f783010002 0x1204437873b009a) (w 0x1164019886e809b 0x136240804d02ba 0x2140248ab501f5 0xf0a143cbfb001e))) (q (q (w 0x53c5fb81070206 0x7d40618205040e 0x1d7c44482870dae 0x204c0b88113023e) (w 0x1e04427889d0b2a 0x21bc4558bfb009a 0x22cc2db88b907de 0x17a2081c1db0902)) (q (w 0x22245fb857d0866 0x824103811f029e 0x204c0fa8171040a 0x81e0ed884f113a) (w 0x1aec45f84f51df5 0x1964460868d1112 0x1e0472280c3040e 0x22cc2db88b9009a)))) (q (q (q (w 0x22ac5fd86d70a7a 0x81e1f7848110de 0x1343c08ec91111 0x1be41bc88788867) (w 0x110428188bf0866 0x31405f88c10d1a 0x16dc45c82dd0506 0x2fec36b81031166)) (q (w 0xfbc240886f1156 0x5c2062c2070ebe 0x1d7c06288130226 0x76c0268781040e) (w 0x3bf42bb8494818b 0x10643fb88790712 0x2140248af9123e 0x40c062800f160e))) (q (q (w 0xfbc000884f113a 0x22ac437804d0f02 0x120445985b71172 0x10645ec8878818b) (w 0x2140248287123e 0x1e041f78001113a 0x1204455886f009a 0x81e722824e8207)) (q (w 0x105c1c487ad0fed 0x93e240873b10de 0xe242b48a9f0fed 0x22fc12782271682) (w 0x464f820715da 0x14f402687811c8a 0x1cec45985b71172 0x81e1f784811156)))))) (q (q (q (q (q (w 0x1be43fb80d7073d 0xe542b986bb117e 0x1cec081820710f2 0x22ac29e8301018a) (w 0x16dc45c83ef10de 0xd72062c4811166 0x20b445f810393e6 0xaf416082c9059e)) (q (w 0x1e04180800101b2 0x10342b24207809a 0x14fa127caed0af6 0x227420d8bd712e2) (w 0xca143ce45109e 0xb041ae890d065a 0x22746dd8d41105a 0xce026878107de))) (q (q (w 0xcc43c86e30bc9 0x1b5c0d1884f113a 0x15bc1f787f717f6 0x93c45f82870d66) (w 0x1fdc103873b0a7a 0x2d4436b822d0346 0x22ac1f7822b17f6 0x21bc45985b71172)) (q (w 0x12bc28f40338902 0x2e442b288790712 0x1343c080010066 0x8b412788bf0fee) (w 0x22cc2db88b907de 0x120429e886f1156 0x1e5a062c0c50067 0xb7444488c10aee)))) (q (q (q (w 0x76c0b88813027a 0x1b5c3e288790066 0x4441f786bf17f6 0x16dc45c81fb018a) (w 0x120443784811166 0x12a42bb84388067 0xcc45586fb10de 0x120445985b71172)) (q (w 0x247c1128b18818b 0x89454a849482e3 0x21e419f80c50002 0x14f4437859502e2) (w 0x1e04019889d07de 0x7ee24088ab009a 0x81e24a88f90a59 0x5c443c833f03f6))) (q (q (w 0x444e8595018a 0x1343c08e4507de 0xcc455886f0a7a 0xc3c46040018902) (w 0x8cc0268781067a 0x16dc45c825f105a 0xcc1f784811166 0x26ea000c0011026)) (q (w 0x2d9a019c34b15a6 0x19fc31e404d8bba 0x195400040c58c0a 0x372466d8a4e83f7) (w 0xdf40d0428784be 0xb761ca8d1e8343 0xc0618786391ad9 0xcb625482b5171d))))) (q (q (q (q (w 0x1e820eec1dd14c5 0x3c4219fc4f109e6 0x1a0c39f43798696 0x1bf403387e687df) (w 0x10e629786fc8867 0x1fd222cc2c11aa9 0x222a240c73901ba 0x12cc445451f93f6)) (q (w 0x125424b84470e62 0x120478a44b38712 0x15de3418e308a7f 0x6ac13e827703c9) (w 0x19a415e82bb034a 0x17ac32d41e58cde 0x9f634187bc84ef 0x22ba2bec6570001))) (q (q (w 0x1a0c42a45958d06 0x18e634188a28bd3 0xea436d828f0d45 0xf6429a82bf0392) (w 0x79474c88af035a 0x19ac33480010a7a 0x77c0be82150cde 0x18e431785cb1d06)) (q (w 0x316434186571bce 0x3a620e4c5770bd2 0x1c620efcc591d02 0xc8413e41e58d06) (w 0xea634187fa851f 0xe2432b8c2f0001 0x13242b78995094a 0x19ac39f82e1125e)))) (q (q (q (w 0x1a0c62c85cb15a6 0x38c35c80d901ae 0x3a0c6f383a90392 0x252c1ae41c98aee) (w 0x19fe32b85768cb7 0x19bc33482f90cb5 0x16540d6827315a6 0x8541d4853d1d32)) (q (w 0x196e6f38c590aee 0x196a351ca5d0b29 0xa3a32dc5770cae 0x2232147cad30646) (w 0x19fc32c80011a5a 0x5941f785770752 0x7245698f1b0d06 0x193c2b783d88daf))) (q (q (w 0xd6c132827d0542 0x196c32b800115a6 0xea462c85950aee 0x136a36dce831bce) (w 0x4dc4a18a571856 0x195c088813302aa 0x8a436b86b9060a 0x76c32c888d02c2)) (q (w 0x1a0c0e48f1b0aee 0x9a436d41c995a6 0x196e6f38ad30cb6 0x15dc147867f1811) (w 0x19fe62c8ad31bce 0x19fc0e481df0cb5 0x72610a8de70aee 0x35a42ca88f10751))))))))) (q (q (q (q (q (q (q (q (w 0x316413e82d90542 0x2b4c13282690466 0x2bf20efcde70392 0x19a435142698b4e) (w 0xd7416083a90cde 0x77e1398ad303be 0x8540ef85ff1d31 0x9f20efcc591bce)) (q (w 0x9b46c38e950422 0x1bc0328d8503ca 0x1965698c591e36 0x9f2108c683102d) (w 0x31645698e331ac6 0x9cc2ad821084db 0x7240ef82f9060e 0x2b4c70d8c5883bf))) (q (q (w 0x1a0c4cb888c8aef 0x2e1432845ff9b0a 0x1c8465f465b8bf2 0x316402f80691b0a) (w 0x182c13e8069843e 0x19ac32d86010c1a 0x6b40ef81c90cde 0x273c2a7853b0752)) (q (w 0x87e62c8dc90b0a 0x9f467b8cbf1445 0x183430585f90c8a 0x196e2468c590b0a) (w 0x724337866b00d1 0x17fc741406983ca 0x2c7c0c945ff8452 0x9f42ff850f17ae)))) (q (q (q (w 0xdb4220845f00d2 0x1944300849b08f6 0x19546e4821f0cb6 0x6b462c81df139e) (w 0xa3c2a7853b0752 0x5841ab83590aee 0x796569816703ca 0x7240f285790001)) (q (w 0xa3c10883a9060e 0x79656981650aee 0x16542bd8c0d04d9 0x14f20f2cc5903ca) (w 0x87e2bd8e991b9e 0x85410f88f10b29 0x316416c835d0466 0xea40e48ad303ca))) (q (q (w 0x11444ee86b884db 0x19bc334860100d2 0x2b4c13283a903be 0x1a41ec800080d3) (w 0x594160864707de 0x6b4132816706ba 0x161c29d859504fa 0x3a0c2b785490af6)) (q (w 0x79456983a918b2 0x279c2d041df84da 0x14d41abce830cd6 0x3a6413e859504ca) (w 0x8542f5853d1812 0x2b4c62c8e830392 0x128a1ecc1df04da 0x35c06e86b90bf2))))) (q (q (q (q (w 0x1a432482bd0752 0xd740b282c107de 0x9f40ce826502ce 0x153c0d685770a76) (w 0xea462c866f0cd2 0x413681e515a6 0x14cc1ab406987b2 0x1a42ca8e991b06)) (q (w 0x2b4c62c81c9042a 0xfba034c1df04da 0xd7416082e1178a 0x6b40348f1b0cd2) (w 0x77e5698c590752 0x23c20f2c6830ec5 0xea40e481df0466 0x360c13485e283bf))) (q (q (w 0x19ac2bd8e99043e 0x1941a4426995a6 0x16540ef81ad0cd6 0x7247418c5904d2) (w 0x1a478d83a9042a 0x84457181e480cb 0xc1c56983210656 0x9a42ca81df00ca)) (q (w 0x3a0c62c80691e36 0x39ca032c2150392 0x1a62c5837d0772 0x379a0d6c36f1085) (w 0xa6c1ae406580ca 0x77e341888c8393 0x3c6a134c68310ad 0xb6413e426d82ca)))) (q (q (q (w 0x2b4a16fcad305be 0x97c6f3426d84da 0x19bc03280370657 0x17dc2c9435795a6) (w 0x2b5c48d864d05be 0x2bb421e83fd13a2 0xdbe62c857b046a 0x25bc1b78ca91d8d)) (q (w 0x8b478d816702b2 0x19401b83571bce 0xdbe62c8ad30cde 0x19bc0328bc1006d) (w 0xb0408143b995a6 0x2b2c1f780d9057a 0x19a41dc857b046a 0x68c673836f18b2))) (q (q (w 0x19401b825f0456 0x9a41d48ad30cde 0x6c40bf41039bce 0x110428e417f8352) (w 0x5fc32a860103be 0x2c5c00082f704e6 0x17a40ed8669068e 0x7a410881f70c72)) (q (w 0x178c32382c11d06 0x824495853b0b2a 0xb841f780d904be 0xdc08182051322) (w 0xea4569866f00ca 0x8420bfcc591bce 0x36416081e91a66 0x8144c882e107de)))))) (q (q (q (q (q (w 0x19bc03280370206 0x6a662c83a915a6 0x47c0d481fb03bd 0xdc0f4821102fe) (w 0x379c081866f00ca 0x29d45ed827c82ff 0x6a662c8de715a6 0xea408181db0af1)) (q (w 0x9f6654828e8363 0x6a400081b10422 0x5fc16f835d060e 0x19401b8ad304be) (w 0x5fe62c8de70cde 0xdc569825f04f9 0x6c662c866f00ca 0x9f60d885790421))) (q (q (w 0xc1c10281a90002 0x379c1d4810303b6 0xfbc33486ca8353 0x9ec160817f04da) (w 0xb7c1d481e90422 0xdc56981a91322 0x379c081866f00ca 0x9c651428f98b2)) (q (w 0x35c0d184a5045e 0xa3c35c8d330572 0xb041d4866904f6 0x844495844b0bca) (w 0xb644a682df03d2 0x264412f81031a22 0x19401b8de70352 0x9e62c8ad30cde)))) (q (q (q (w 0x30fc4f68c731895 0x40bf8f1b04d2 0x253449582df004e 0x6a4688899105b2) (w 0x19401b825f0206 0x31646f38ad30cde 0x9a4706852884d3 0x19540ef822900ee)) (q (w 0x178c20d80270002 0x344416c894d0bca 0x9b40b081a91322 0x379c12f817f1e36) (w 0x19bc032803715a6 0x2642013c10318b2 0x2b4c102820919b2 0x31643378065006e))) (q (q (w 0x3aca013c0270206 0xb7c1ae84830362 0x19bc0328037004e 0x379c0bfcc5915a6) (w 0x8420d4c15104da 0x79418381b115c6 0x3c6c16f816b06ba 0x6a46f3802702fe)) (q (w 0x2b4c08181db18b2 0xb7c759417f86ae 0x97c01383b50cae 0x19401b817f1bce) (w 0x5fe62c8ad30cde 0xea41ae830704f9 0x3164569802705be 0x5fc000810303b6))))) (q (q (q (q (w 0x19401b832b1bce 0xda013c66f15a6 0x3a5a032c0271b2e 0x3b8445a4103804e) (w 0x8ac12f817f9176 0x1fe431582bd0346 0x26ac0c341a9804e 0x3ba46ea89908363)) (q (w 0x77c77088ba83bf 0x18ac0d482c1116a 0x31d20d4c0270ff2 0x1f141ca86eb008e) (w 0x1ae418181a883bf 0x6e448241a983be 0x1fe478181a90116 0x7962df88b48353))) (q (q (w 0x9c1fd82031a76 0x9a62a78bef0423 0x1f1443d8ac50af9 0x1d844458269115a) (w 0x9a60888129027a 0x111c056831b0d2d 0x125c1a982c70586 0xd1c0d4882f057e)) (q (w 0x241c0d1838901c6 0x1d8411884190ff2 0x214023887b1116 0x77c3c1813f025a) (w 0x227c7758e6b0dd6 0xfec10182ef0f6e 0x9c42989f70466 0xfec1018a328353)))) (q (q (q (w 0x9c6ea882f060e 0x333c5d58b6483bf 0xafc32c88c31116 0x33fc11587610346) (w 0xcf432b82330002 0x1fe40ef808d0f06 0xc1c1fd82031142 0x77e0138dd5105e)) (q (w 0x22ec15f82571509 0xfec1018d3b0b6e 0x1fe41418cf9004e 0x77c1828273116a) (w 0xfec10188530362 0x77c18282730ff2 0x22c4938d668363 0x3bac10888ac83bf))) (q (q (w 0x27dc11281a918f2 0x6a642981b104d2 0x6a46b381430461 0x29820a1c1b104d2) (w 0xfec1018853164e 0x9c11581d504b6 0x744527817e8353 0x65454081a9044a)) (q (w 0x5fe01383fb0406 0x38720d4c02709cd 0x1cf40b8897117ae 0x35c07180d910f6) (w 0x6a42db88bb0286 0x5fc42988a10ff2 0x195c29e88b50cb2 0x50a0b8c211115a))))))) (q (q (q (q (q (q (w 0x1e0c046815b01ae 0x5c6134817f02e2 0x29920d8c1df0dd5 0x77e2b284170bbe) (w 0x35c071897f0f05 0xe5443d87f90286 0x5fc29e8b5103be 0x5c40d880851d3a)) (q (w 0x399a0a1c6590cae 0x50e0a181718cae 0xa120bfc0271a75 0x50c06941b1804e) (w 0x9c445809502e2 0x84678187f881a7 0x22d402f88ff1601 0x846108807b0e2e))) (q (q (w 0x1fe411d86591bc5 0x21a40a88211116a 0x2e02134c027011a 0x5c40bf426d804e) (w 0x22b213ece770422 0x38c3fc428599c6 0x21ec58c8284851f 0x1e0c10888b5051e)) (q (w 0x9f40a1822704d2 0x9c32b853d02e2 0x111c54a8496850b 0x196458c887b1116) (w 0x5c42df88ad0002 0x89c32b853d116a 0x34ec13e82850286 0x5c6013821102e2)))) (q (q (q (w 0x35da108c9a51cd1 0xe0c2034285804e 0x9c657428f841e 0xcae013869c85bf) (w 0x5044eb809d102d 0xd1e0138b82813b 0xfd21a9c43317e5 0xb0c01a4357861e)) (q (w 0xfca01ac1c504f6 0x2fdc71541c5804e 0x9c65b436f87a6 0xee667887568753) (w 0x7321ecce130c81 0x116c00041cd804e 0xfce306800087df 0x1842219c6010001))) (q (q (w 0x17ac29e444b8bd6 0x120e2fe800088b7 0x2273c5f70001 0x9c1aa450f8bf6) (w 0xa2e2f5828a86ab 0x282228ec0270a59 0x9c321452d804e 0x15de013863c8a7b)) (q (w 0x22bcc0270c7d 0x1154000445188a2 0x11862f5846088ab 0x11a2232c5eb08c9) (w 0x117c00044698bd6 0x161e2fc800088bf 0x175a2c9c0270ccd 0x9c3314595804e))))) (q (q (q (q (w 0x17a601389248baf 0x184a146c5eb0519 0x17ac14445f78bd6 0x17e630580008513) (w 0x24ea2edc0270bb5 0x17ac4c645fb804e 0x17fe01389b48bfb 0x237a300c5eb147d)) (q (w 0x17ac5e9460b804e 0x18465c980008c1b 0x2ce2309c0271791 0x9c56e4639804e) (w 0xa6601382988c7b 0x2fb21fec5eb07f9 0x17ac262463f8bd6 0x190e0138c1a898b))) (q (q (w 0xa5a323c5eb0cb9 0x17ac3da4297804e 0x19562f58a928c93 0x2fa232bc5eb1a0d) (w 0x9c11f465b8bd6 0x19760138858847f 0x1512331c0271621 0x9c4674545804e)) (q (w 0x80601382008ccf 0x2442334c0271969 0x9c5b1466b804e 0x19fe2f58dd88cdf) (w 0x1f1a288c0270a21 0x9c6b546838bd6 0x1a762f589168d2f 0x295a351c0271405)))) (q (q (q (w 0x17ac73346cb8bd6 0x1b6e2f58be68daf 0x21c1c3830001 0x17ac70946e3987e) (w 0x1be62f58c088dd7 0x28d237dc5eb1ab1 0x17ac6184709804e 0x1cae53a80008e2b)) (q (w 0x185226fc5eb09bd 0x9c35646158bd6 0x1cee0138bb88d5b 0x315a19dc0270675) (w 0x9c2a0473d804e 0x1d160138dbc8a83 0x3be23abcdcf0001 0x9c2474759804e))) (q (q (w 0x189e0138626891f 0x2b1a133c2670001 0x17ac238475f804e 0x1e060138f1688e3) (w 0x119a3d0c0271675 0x9c49c44678bd6 0x1dc601387708f5b 0x51a2ecc0270bb1)) (q (w 0x9c3bc4147804e 0x1ec60138ccc8ef3 0x22e2c5eb0b89 0x143400045978b2e) (w 0x1ed62f58ee68a1b 0x8621dac3b50001 0x9c7034219804e 0x81e01382068f87)))))) (q (q (q (q (q (w 0xc023e3c02712c9 0x17ac73e4027804e 0x614780008603 0x1c02147c5eb07b1) (w 0x23dc40843d99b32 0x5c0048ed28bd7 0x23448f4701801e 0x97c4f989908f97)) (q (w 0x262401682fe8fab 0x2b323ebc0f10012 0x1f5a3eccabd012a 0xce40a947d7810e) (w 0x243452a8dc882a7 0x27a219cc25f19ce 0x23421e47f7832a 0xa1c1f8891507fa))) (q (q (w 0x59c67385e70bc6 0xce44c887f702ca 0x7a45b3480d84be 0x97c673857b1d96) (w 0x8a43778e8c9027 0x15f440688130cb2 0x59c0b283391322 0xce612f8cad02c2)) (q (w 0x1bbe3f580950ff5 0x2344c58e9d1949 0x19ba406c7d714fa 0xce440686590452) (w 0x1a5a337c16502c2 0x1a0c32c816702ca 0x15f419c845b0cde 0x1a5e312817e8cdf)))) (q (q (q (w 0x17a2416c9c502fd 0xf040b086590452 0x22da41fc33902ce 0x5fa426c885012a) (w 0x274c768484f96ae 0xe5451589490d0a 0x59c2a785810cae 0x15f440680ef08b6)) (q (w 0x20fc53e808d1316 0xce63eb83390cde 0x19be31281b11285 0x1e74376897b1906) (w 0x4cc3eb81371cca 0x5fa19cc57d0672 0x18a40bf480d9bba 0x15f242cc6d5107f))) (q (q (w 0x1e743768c830cde 0x4cc09b897b1cca 0x54c136466f8fae 0x1f5c732879d0672) (w 0x34a433c7d70dda 0xaa406a486f998a 0x2fc08484850296 0x1cbc06940d58946)) (q (w 0x20a40a981790992 0x33746db886e81a7 0x82c11580d30f26 0x3bc0ad807b1a2e) (w 0xce4414857d0cde 0x3bc417d8307116e 0x5e2069c659110a 0xa8c66a88b512d6))))) (q (q (q (q (w 0x1ec778875b01a6 0x20a432c888502b6 0x114c32388b70672 0x19bc07782f901aa) (w 0xbec2be845b172e 0xc9c1948d1681a7 0x15f422d8b9701a6 0x262c0a9878105f6)) (q (w 0xce4337886701de 0xce40a9878081a7 0x35633780ef1316 0x9a416586050af1) (w 0x15bc29188b109c2 0x116c03d8711164e 0x22d2084c8b70afa 0x3374378865b0c9e))) (q (q (w 0xae425384a30582 0xc141398283017a 0x54c08481a3044e 0xce4414815b002e) (w 0x19bc077898b10c6 0x25e206ac57d01aa 0x262c00b8b2711c2 0x19bc077815b00f6)) (q (w 0x4262be845b17aa 0x34e43380d301a9 0x3564e2857b11c5 0x15e2242c15302fe) (w 0x9b440e8dc10dd6 0x54c2b7848504d2 0x3bc2be815b1316 0x238a242c3390cde)))) (q (q (q (w 0x3bc4c589c50212 0xce40a9817f0cde 0x34e0698867090a 0x34a084c4a90a79) (w 0x13d40e240d398be 0x24cc32c87fb0fd6 0x56c03d86fd042a 0x34c3c580ef0cde)) (q (w 0x12a474840d38fae 0xaac19386510e96 0xb041828a7f17d6 0x2e6c15f82bd04e6) (w 0x2094410883109ea 0x25fc06b862515be 0xce43ec857d1502 0x32b411986590cde))) (q (q (w 0x2040f782310346 0x2b7c3f0448581a6 0x196419c87d9090a 0x12160698cad0466) (w 0x1f9a291c50902fd 0x2b3c37e8e5d038a 0xc7c27a874702be 0xce43f087eb0ff6)) (q (w 0x20463c8cad0cb2 0x289c2be845b0fae 0x3c3378485060e 0xafa323c0d303de) (w 0xc1413986470c4a 0x1f640d18485060e 0x35c32c857d0462 0x34c0f7808112fe)))))))) (q (q (q (q (q (q (w 0x38a4069c3390cde 0x2ad402387268673 0x85419c8509127e 0x14c04088291062) (w 0x148a023c0d30ffa 0x2a340238ab30f96 0x34c3fe8053104a 0xce620d85e8808f)) (q (w 0x60a091c12312f9 0x1216543898112fa 0x2ad4732804912dd 0x17044074523811a) (w 0x29ec4be46479006 0x54c1aa82330d7e 0xd5232dc1a30c4a 0x196c583866f8466))) (q (q (w 0xd2c714465b82a6 0xb2439c85bb01a6 0xb24396897d01d6 0x25f4075834b0cb6) (w 0x3ac4ae87248dd7 0x1c9e312815301ae 0x18941a581531059 0x5fc4978e768faf)) (q (w 0x1143eb8e6f02f2 0x68c393815b0246 0x2e4416082cb0592 0x54c040865b0ace) (w 0x1c9e06986250696 0x8c458c80450dd5 0x9ec2bd82bf0346 0x1c7c39280810e4e)))) (q (q (q (w 0x35c6c982c9154e 0x24041a580eb01de 0x1e3a375c62501a6 0x364c375865b1a66) (w 0x34c1a580ef01ae 0x1bae0228cbc8cb7 0x218a38fc4cf0e11 0x1c9e47188610fa2)) (q (w 0x1f5e5998d230b41 0xd7404a83451331 0x34c49687c90dde 0x222a3e4c34300b2) (w 0x169c3eb4825895e 0x321c52747d783b6 0x2186003825f160e 0x22bc4308d79104d))) (q (q (w 0x16cc2d085351b62 0x1f5c32c81f503e2 0x377410481db0b4e 0x169c0ed872711c6) (w 0x1c5638a8a228b43 0x73632c884d0399 0x221445b8b9f0e29 0xe041bd85a10cb2)) (q (w 0x194238ac20913fe 0x198445a8603130a 0x12a464e8dcb095e 0x221438a8875168a) (w 0x8242a58659116e 0x229c2d381db0e4e 0xe0423247158b42 0x8242da89ff09da))))) (q (q (q (q (w 0x203a393c045001e 0x16846f68715050a 0x73445a45a191c6 0x354422d87f31d32) (w 0x16cc42681ef006e 0x7362d0820904ee 0x27aa38ac0c7029d 0x181401288290596)) (q (w 0x159c270856f116a 0x22dc2d9888508b6 0x7cc0fa87f30c4a 0x1f5e2d081cd0412) (w 0x181438a8ef10cc1 0x60c346894d116a 0x1f5c11081b70372 0x27fc2d988b707ee))) (q (q (w 0x7cc18182fb0b6a 0x169c44281cd03ea 0x73642385a10412 0x22d23ebc2c11a19) (w 0x22dc12f868d1342 0x2d0c414482784f6 0x11043f9827b104e 0x16cc45b804509da)) (q (w 0x7d40f8880f0b6a 0x8240ed81cd0cb2 0x1a320e6c5a10c12 0x2052413c4e10442) (w 0x213636b8e771af2 0xd2c630830f0bad 0x1bce37985668697 0x2134302834b0af1)))) (q (q (q (w 0x3ab40bf434b8dae 0xd2e36b89010696 0x213640b8ead0509 0x1f5e2bc87d70bad) (w 0x2682433c6d702fd 0x170473b87e704f6 0x18143eb486f90ce 0x1b5c43788150ffa)) (q (w 0x1d241838bde8faf 0x2a3440a81611322 0x1f5c0a08a0700b2 0x1bcc2b7834b109a) (w 0x13b422088270dae 0x9dc2da85b30e4e 0x168422d86090b4e 0x8240f88045039a))) (q (q (w 0x200c599880680b3 0x346068814e8697 0x1f2401b8d5102fd 0x3a640dd86d705ce) (w 0x196400385a108b6 0x16cc2e581ef05f6 0xda02cc20900b2 0x1f320ddc6790b86)) (q (w 0x18263ee8037012a 0x219a33cc22705cd 0x168422d81f3104e 0x1c9e10480590b66) (w 0x39dc3028e6313d5 0x7343938ead0b82 0x1bcc2b788270dae 0x16cc2d0845b03e6)))))) (q (q (q (q (w 0x1dc2393c20900b2 0x1dc67568e770c0a 0x15e447e86051831 0x2ccc44547cd8cb2) (w 0x1dc42d187cd10d2 0x169c393835d0582 0xfc432c81cd03b6 0x17742b788270dae)) (q (w 0x168422d81f30de6 0x7d417d89ff0b66 0x1ae20e6c20900b2 0x1f243ec81670cd6) (w 0x61438a81cd0686 0x15fc2ee894d163a 0xfdc2e588270de6 0x16d44ff85b306ee))) (q (q (w 0x7cc181865905f6 0x116c2d0805903ea 0xd2c40740598412 0x2074762874a839b) (w 0x2ccc3a8434b9052 0x164c2bfc4f91de2 0x1bac0e6834b1352 0x253415185b5054a)) (q (w 0x8240fa81f1039e 0x76c02c857d03f6 0x36e45a3434b8b4e 0x157c21984411752) (w 0xb5c143857f160e 0x7341a5886104be 0x7ec2d981db0b4e 0xa6c4ff83810c2e)))) (q (q (q (w 0x7d42da82a50dd6 0x7c40e7894d0546 0x73e02c857d0412 0x73c45b8b3310d5) (w 0xa120e7c1db0b4e 0xd2e49088071bca 0x1642be81fb039e 0x15f40fd834a839f)) (q (w 0x2740bf434b80b2 0x257a2afc57d03f6 0x157e2af8af51a0a 0xc1c18789910a11) (w 0x191c75684f50b26 0x7c40ed85a70abe 0x73c104857d0b66 0x20720e7c34b00b2))) (q (q (w 0x353c599886b069e 0x30343d941cd839a 0x323a1a5c57b1ad2 0x21840de87e11aca) (w 0x1f9c76287470696 0x16d403887fb0fe6 0x7d401d8045000e 0x7c4436894d07e6)) (w 0x73c4ff83f10afa 0xee02c82090b66 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,616566985868173859837609050226),(2,15089733908562725388294),(5,8412526041763293757582),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(15,7674777888649368551563),(18,8892199941072168656987),(19,9187451394952520015931),(23,128102769434758),(25,35738154885145),(26,19109802622433807865576990167013924910),(27,11677450286),(28,4353940556536221253688),(29,8744684526477796663355),(32,114363102224523),(35,69823399047483876339875895),(38,8892398124748231794858),(39,1121528813870080169),(40,936862535705043083),(41,788217353950683191),(42,66497856833785376934101137),(44,130305953718387),(46,40047192331988312521137636160897663115),(50,1080977171944489022),(52,5030634339232965340198051218210984),(53,14362820694),(54,117570471193471488694116358),(56,132499137585207),(57,842269349196734603),(59,616566985941803188153041789019),(60,1040445877024596103),(62,562982392705753130),(71,16174530623),(74,8389353535),(75,360331405596942367),(76,4612167953620597694495),(78,14631256127),(79,72543260780689007853240461),(83,136128400686889749762659555718424179056646),(85,1040445326933483655),(91,118761685672083),(98,4612231018861204144216),(100,9150422798818159280241),(102,73752592536779443454320793),(104,66498779238556251163148428),(105,118210050777247),(106,136904835711087),(109,117658348617751),(118,7932964726946336424000),(122,117658348617879),(124,1026919683100868776),(129,136353804042302),(132,977347647512576056),(140,4612203964823819771933),(145,788217356501565579),(147,37782990628574276027105297),(152,707150362641645626),(160,516155),(161,9150517408498885935224),(163,247615815586190175594157940762),(164,68727060275217),(166,117657945956491),(169,12885418039),(184,1116995523670302840),(191,7919747134),(193,873790146729820294),(194,873792345753075846),(195,62569069307998211073687698),(196,124804368777350),(198,14905419600110310195234),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(208,72846193315466752160186507),(211,2089335797133173826439968242941962),(212,13892501614),(214,15570853990),(215,132498466873425),(216,563014831788744783),(217,10847144907794660253702),(218,16107036751),(221,11677851755),(222,126455112851590),(223,126455515504774),(225,1213336651434709854225462877293230616804341222807568832172872042143816),(226,6174662673),(227,277330306866150144393750085666),(228,869298094323687600),(230,4422075382927551745830170852196394),(231,136355348332715),(236,1116998266543276096),(238,528137343345048567517703436395255072866338),(239,614088083290492036487918715022),(242,136347495817319),(243,563014832191299646),(248,102266259734699),(249,95669055742090),(250,102266125508746),(252,1040427732599685255),(253,1794162),(255,716158662817660982),(256,20771540470983943131799324541116284994),(257,639039),(259,7637591622539933310998),(263,1121528813870252205),(264,1080969474289352734),(268,37782879758955350617096239),(269,4058549434985549742094),(270,594267439220752335483579973646),(271,9187564043224099496110),(276,14631010397),(282,1121528813870227632),(284,213862125977699),(285,136347428249630),(287,64878367170607),(292,123616834470152191827386402),(293,508967236334567438),(294,864770300876505137),(295,75264524642109966758838415),(298,842269349196734606),(307,75264524642091272980537458),(308,9150427329908194795640),(310,64878367334462),(315,14631256179),(318,9150512904899258343544),(319,9150449835259665588283),(320,11289920815357093109778),(322,7919747131),(323,9150670555626436157592),(324,102266662445171),(325,98968060182643),(326,102266595065971),(327,614080523629902323574029008952),(330,68725382848541),(331,20605488398416545376658199142807961666),(332,20771621605574722358532351492748804162),(344,4612221982521132769306),(346,9187523502581048737944),(354,123617129618052973334986786),(358,914281307998478367),(360,8855477601807164031120),(362,14697816119),(363,8892199941622327533721),(366,8523368657784785199298),(367,37783027522077269000945690),(371,8523413693231168536710),(372,136352328261784),(374,136351858401432),(376,75264524642109967430238414),(377,1085489020795371696),(378,32989308600346),(379,32438948806682),(383,968382784086392978),(384,127006881923187),(388,1012669107979486760398422941730),(396,8523382168583599734931),(398,15053106169082238533698),(405,64876488146991),(406,8560154033698865094743),(407,7084337941660231131200),(408,105565801365660),(409,4612203982416341590047),(410,596745436506224711679658492057),(411,75264524642054433703206971),(412,1712220),(413,1116971876787650607),(414,35738154827807),(415,14315123812294747291714),(416,113259362353233),(417,1294399),(419,60478978506807),(420,4058495388490882342926),(424,481935193209790493),(425,62264992867892623007203359),(426,35738289111088),(427,4612203968122623287322),(439,564566854351322172346376364171),(441,14794739153262386675778),(444,64878568546351),(449,9187564043225642999922),(450,136904567341208),(453,8412584596256037658792),(454,12027736550504451858438),(462,72846304045474638944657577),(463,571996609764109536384212213782),(464,8486466158589753508040),(468,64878770217019),(474,9187564043225575850098),(475,8412710711340798935190),(476,3651259630811455218102576257654844),(477,1080983221607956624),(479,131957033476281),(480,131955220938833),(481,8892371093803075444872),(483,563016481593057340),(486,517963990832963654),(490,8117553794013985955987),(491,119860459298954),(492,1116998270368292880),(498,136349642924089),(499,113813212414094),(503,120410953375858),(505,136905640812658),(506,517946946456313882),(508,113808983597131),(510,136903225057395),(511,499950142280556570),(512,495439944778072134),(513,495439944778072078),(514,508950193299922958),(515,75264524642111064458494120),(536,8080606254972510920768),(537,1099002567986659442),(538,132505044328590),(540,79172421222454),(541,9187564043219132440631),(548,12470404365078758055954),(549,136355885252723),(550,12470512453668838203410),(552,118211795902578),(554,120410819158130),(556,833213763510747167),(557,1859699),(559,118211661160562),(560,981902380739747955),(561,981902380739747986),(562,963886882650996851),(563,1103501769634365555),(564,981902380672106611),(568,981904029939548275),(569,977368538300244023),(571,297137347494716231541116469282),(576,1080947480969535511),(577,15235440754),(578,64986219916900675764797586),(583,37782990556528776818679839),(584,531473140380483654),(585,531473140380483606),(586,531473140380385302),(587,531472590289027094),(601,614084153285206366998653231126),(607,2434136767347830231678982132613144),(610,9187460451637516640371),(614,9187505488733100589209),(615,14563532854),(619,414381199336292426),(620,4243142982560129671199),(621,50583642390554),(622,5030609578316005951336709367120011),(623,134702188085363),(624,1121528813870399654),(625,75264192533101615365374007),(627,16443531378),(628,12483674175),(629,7342335629320457478166),(644,113262583472192),(645,14832844956),(646,986407080079573106),(647,134705409843314),(648,6107562013),(649,119304461451351),(650,64878769987646),(651,68725584298015),(652,517964540790104138),(653,126451823632439),(654,720976),(655,74961444137018329305636886),(656,4058639521273291726862),(657,571993285550394749589646360710),(659,8892371099301170503857),(660,6174736464),(661,4612231004564197179423),(662,753752),(663,7584022545),(664,481918149437308975),(667,38386042712949807095311728490096812174),(668,222109000056931),(669,1884387),(670,545000433077911608),(671,72543592641904260642701399),(672,56630687948862),(673,13429734148749316948012),(674,66528373153880),(678,16711983320),(683,8892357580805304238225),(684,127008760782983),(685,32989308665898),(686,616564264862611905650470617239),(696,544997684231733304),(697,9187564043226314367183),(698,13282160193960348811304),(699,545000433883349080),(700,545000433883349048),(702,1532018),(704,1121523315976626377),(707,16443400306),(708,1040455772025503878),(709,1117020816129196200),(710,9150666051479267508390),(713,68726725247036),(714,508967238281003056),(715,571996912696964135681015406706),(722,4058765635257266298927),(725,981898531509198990),(727,13282155690358707970088),(728,4612231019409416134716),(729,16108069036),(730,15906611372),(738,616566985868173862585851461747),(743,4612194986214350618673),(745,65894058092325958830260255),(746,65428526039113),(747,68727262249020),(748,4169459615996299452433),(749,508967238012370992),(752,9150670557827942711496),(756,753744),(757,8855301948774091194429),(761,4353954082180255375410),(763,136355884990579),(764,136905641074802),(765,6174670879),(766,1116998268691046464),(767,35737886392351),(768,1121523865061326963),(771,13724918087124272185396),(772,14631157806),(773,5906235423),(774,8043753311868605218931),(776,9187564043225643262066),(777,891353402645471220991630442568),(778,134704335847539),(781,1117019164310954048),(787,119856968687696),(790,117572463712091412198244406),(792,1085495067505336465),(793,69823878815974173573497000),(795,132506722107595),(796,544999332425162777),(797,36574175502943134731976752),(798,66528171900990),(799,9187519000082476769395),(800,545000433883217976),(801,6174761048),(803,113262180819002),(804,1121523865396904051),(810,9150395803062139527283),(811,1121523313761656947),(813,4685796232327512740683547532599351),(814,1116979573369045022),(815,569518312424582741827056156806),(816,68727262249052),(817,6107627549),(818,657601420891758683),(819,35737886384145),(820,35737819226129),(821,1117005967755706455),(822,596756620066319953411897024646),(823,97311141642296),(825,74962256293718159898493070),(826,69823804979456633566773350),(827,562982392370028573),(828,571996610354788214841436921990),(829,68727060684829),(830,981898531508961418),(831,8412526040113757479027),(832,563014832191496254),(833,74962256293718162583183475),(834,571993285735001815661434486886),(835,8043492048106313932870),(836,68727597629469),(837,66524816007216),(838,1121528813869990059),(839,508966136822898735),(840,10268172335),(841,14351864145614343323654),(842,8486466158039661658246),(843,63229301080119),(844,14315123789751604543522),(845,15089887040847405711394),(846,9150666050922062151730),(849,563009333223710749),(850,517962341498273814),(851,14499591248083033849922),(852,869293696008290350),(853,1121528812863619241),(854,292766415130451997),(855,3186983),(856,14905428604010761609222),(857,8892371099300633370793),(858,8892267506061763010702),(859,3186995),(860,1753174),(861,571996610502402717420214378634),(862,80273610948675),(863,96768768565387),(864,837766299459616934),(865,3318099),(866,14942313105852063088706),(867,15052993570294320398402),(869,8043748803866770071667),(870,3187027),(872,711649014735487006),(873,64878769872943),(874,1035908187906162790),(875,16643973235),(876,1040455772629491847),(877,103915862507635),(879,8892118864732729049230),(881,972895727683526770),(882,1080944184179867760),(884,702641815480746012),(886,80273610948714),(887,14630248502),(888,544971292731129894),(889,72846340961487379489980587),(892,1121528811319795827),(893,9187564043225643245683),(896,75264155693711646371971219),(899,126457662529583),(900,63229301284926),(902,1085470326278955150),(906,66497856869814173953056908),(911,977344346896973878),(912,13893132430),(917,1121515067424546930),(919,544971293200973879),(921,8412683685342639022215),(925,35738087784477),(926,5839126553),(929,1080983771161788430),(930,4243233072146943696958),(935,68724778573841),(939,1121523863517569138),(940,8120926295),(943,7895891075569617076286),(946,414381198463688735),(947,1044962121035858055),(954,131953878491194),(956,1116998267818197040),(960,126457662586942),(963,783669770032766991),(965,80273610948662),(967,837749804301860922),(969,972895730300936330),(971,8389353560),(972,396364600662482975),(974,927821796849270862),(975,16108011631),(976,113260167823448),(977,981864992377716826),(978,517964540790104090),(980,72846488427326089177825432),(982,981897978934591576),(984,8389353552),(986,116010557792371),(988,12483674158),(990,98967590600828),(992,594281647309348241084620341390),(993,5906227217),(994,1040449725315375251),(995,64878367195183),(997,69823878766430177478303894),(999,1121523315976560841),(1000,4243246592293017018410),(1001,6241566749),(1002,9187564043224099520687),(1004,14631305279),(1005,1085495067505189009),(1012,113260167553052),(1019,132503567728809),(1026,963872582959571002),(1030,126451555614782),(1033,75264524651099022729617583),(1039,1080990367291924544),(1042,1117012560395837527),(1043,9187564043226314039467),(1046,131955220725822),(1055,60480052248631),(1063,126452159594558),(1068,69518621698681123973349431),(1072,8892366577556916633739),(1075,136347160264766),(1078,1121528812326477993),(1081,15436791927),(1122,8855432564711244300430),(1123,1080969473349263407),(1124,1026942225639678146),(1125,113813011112078),(1126,131956831797359),(1128,1117019161626460249),(1129,7584055375),(1130,1117024659184681049),(1131,571996609764109536384279568406),(1132,8412692696941886718105),(1133,9150670557827942441133),(1134,1121523314097250473),(1136,11879637135),(1137,15436726383),(1138,972895730972352647),(1139,69823436044572409724002442),(1140,8412692695292820635790),(1141,121510666264714),(1142,8412670175645416308881),(1143,68916594069877852527411339),(1145,544997681681326127),(1146,1080983767806247005),(1149,563016481593212990),(1153,131956831281259),(1154,842269348727054478),(1155,16644751479),(1156,15436030071),(1157,16644882551),(1158,68915893012529460567990440),(1159,977345996164481046),(1161,8043712770668483002454),(1166,968383331963191431),(1167,8523422700980246069390),(1168,119860592762970),(1169,126458467901530),(1171,8043712753078981705863),(1172,562985691509096479),(1173,1121528814205984944),(1175,1121523864993988761),(1176,119859653050432),(1177,716150961068228654),(1178,5866722219609308495918),(1179,4612203982418153283610),(1182,68727060783121),(1183,968388282986913931),(1184,4612231018861204095058),(1186,864771402066083904),(1187,1040449725382910154),(1188,125908511481958),(1190,130304208887976),(1191,981890280272363584),(1192,932356186829086879),(1193,7584022607),(1194,7600896314770914394139),(1196,119861129699418),(1197,15052993573043837698114),(1199,136353267245134),(1200,117660630048832),(1203,14362312823),(1204,136353803870262),(1205,1121530462063755417),(1207,932341891634380959),(1209,545000433883209784),(1213,842260551895662682),(1215,842269348257251467),(1216,14430003350),(1217,8412584591307564245134),(1218,9187505471138766872729),(1219,7084234334675854352448),(1220,6899870504772298784910),(1221,932341340804694166),(1223,136352327721024),(1224,1085473625686343855),(1225,1121524407836917814),(1226,1121524408642306150),(1229,1116978473857392668),(1231,1035945575462789254),(1232,563016481592983602),(1233,851282595967000742),(1234,131951999442974),(1235,113260301770782),(1236,102265050898493),(1237,6161743979463571816470),(1238,7637794315864481456267),(1239,864793938631483456),(1240,8412526042313250930856),(1241,85769021038653),(1243,941365585442832528),(1244,8006819269330750095513),(1246,837768498281513023),(1247,788217355763310608),(1249,932347939015483531),(1250,16107815023),(1251,8855085706165807865899),(1252,66528238559257),(1253,9150670557827942449320),(1254,16107036775),(1255,16711983288),(1256,132505715417264),(1257,8855414550312466382990),(1258,16107552879),(1260,131955691233424),(1261,6936818043812565958807),(1263,1040445877024571527),(1265,126457662595150),(1266,563012083009732650),(1271,4612231017210325770269),(1272,4612203982418153299997),(1275,7158129430352400441490),(1276,869297544769175725),(1277,517963990832963606),(1279,15906472108),(1280,932356186828955783),(1282,33249407921889691792883726),(1283,12483543103),(1285,4612194984014454849553),(1286,8043618172539943247899),(1287,1116979576859156510),(1288,837768498281513018),(1289,1116998267818156087),(1290,126451555524662),(1291,136354072559709),(1292,932353987067363466),(1293,68725584248858),(1294,391858252256043039),(1295,563012083009683516),(1296,114363102060679),(1298,563012083009675324),(1299,6936818043812565958802),(1300,6973711525362110013470),(1301,7158124910807975280774),(1304,8560329705974532849870),(1308,72846488431799445993537592),(1309,1116976274834137143),(1310,517972787932512298),(1312,864790096045736000),(1313,8892199940523017183388),(1314,842260551761551502),(1315,68727396483134),(1316,8560329705974331482318),(1317,563012083009462301),(1318,1116998271307816990),(1319,132506721845420),(1320,6936818044362321772691),(1321,1085473625619234989),(1324,37783212007540648862769202),(1325,950307354829053983),(1327,873796744135131270),(1331,69823878815974173909311662),(1333,1116999922856960055),(1334,4353949569234174959671),(1335,14026743895),(1336,463901001410535438),(1337,4353683833214512390169),(1339,1080978823225868465),(1340,8486290489062865330310),(1342,113812541137055),(1343,103915594293390),(1344,96218677321870),(1345,563012080190840849),(1351,614084151772451754113384202270),(1354,127008760971335),(1355,124806650757288),(1356,282280555275775397087943393298),(1357,1085473625216540847),(1358,6420219099265995505678),(1360,1080959577744744497),(1361,1080943079768596527),(1363,136352327991353),(1364,932336942758183047),(1367,711647914283884559),(1370,1040449725315760270),(1371,932341891634348167),(1373,7084252354570109820987),(1375,4612194984014454988817),(1376,8080606258271045804187),(1377,936862535503962271),(1380,10603716638),(1383,1080969475833340048),(1386,119310837670039),(1388,15436013674),(1389,4611978784842115702810),(1391,35738289143856),(1392,127007620407462),(1394,544971293200973880),(1397,563012083009732682),(1398,1121528813870252208),(1399,68723839295536),(1400,132505110650929),(1401,981897978933854239),(1402,16643973226),(1404,571997214079711165617330774162),(1405,37783396506510983476994098),(1409,531472589483401241),(1410,1040449725517127830),(1411,96768768655499),(1413,7969961829221736317074),(1414,8486488679886492393677),(1415,481935193209561105),(1417,1080983771161509969),(1418,1040428282691182727),(1419,58337164568266199873568790),(1420,1040455773166624934),(1421,8043429003208551555088),(1422,1040455770549117063),(1424,50033282474013),(1426,36574359866792833389576223),(1427,1044962120163614886),(1430,4612095881731566354463),(1431,114363102478471),(1432,14795212040019890470978),(1434,932356186828890247),(1435,8043712772873949134986),(1438,3948013091778883608607),(1439,117112015798416),(1440,4353827965996116467737),(1443,50583642456138),(1444,2515308503280075497729613917339700),(1445,9187564043225576104141),(1446,680108420758126662),(1447,8855419053359653683279),(1448,932341891634380939),(1449,1121530463808970968),(1450,35738154917936),(1451,15436054647),(1452,35738087718941),(1453,8043712770123626700938),(1454,64877025058838),(1456,1121530461929537689),(1458,562999986703556637),(1459,1049465168827113642),(1460,8043645190834743615543),(1461,1040450275608510671),(1464,48383880863775),(1465,4353949547791886106646),(1466,4353683833214512390166),(1467,6174736449),(1469,136905372786883),(1470,35738289143864),(1471,50583642456090),(1475,8523377664984039940300),(1476,981899081869263046),(1477,132506722107596),(1479,136349643120727),(1480,1044962122311327951),(1482,119861331779735),(1483,1040455770481967273),(1484,981886983818403975),(1486,75264524642036289949384764),(1487,14563647579),(1489,86869405491230),(1491,8855301948774225674270),(1496,837765749099683982),(1497,8892375593004656107687),(1498,1085481873164476589),(1499,1044962121573064870),(1501,8043708259925788049435),(1502,8855419053358713798687),(1503,1121528813870399686),(1507,118211594018951),(1509,1121523865262686420),(1510,972895731106177177),(1511,35737819283481),(1512,118761684885575),(1515,8892357580805304344770),(1518,8855148803289835233310),(1520,981886983817895994),(1521,101713214709819),(1522,1040450275608019079),(1525,1026919682631073959),(1528,132506654998729),(1530,869297544769167533),(1531,8412710713539151020189),(1532,563012083009781839),(1533,1040445325188653191),(1535,126458199400534),(1536,47757883100083163761082398),(1537,16617155297192223428673112734328700945),(1538,9187505488733838868674),(1539,119302380855327),(1541,927828394523099279),(1542,136904768463029),(1543,8523413693780991524998),(1544,810742502201876559),(1545,1121528812863561843),(1546,1121523865061171353),(1547,4243043903368260165654),(1548,119855089573963),(1550,8486479672687237652682),(1551,8389263389),(1552,75264524628591471295561922),(1553,35667554925223303713710150),(1554,136354006221005),(1555,563016481592795165),(1558,111611974123661),(1561,4612194984014454841361),(1564,116009685147786),(1565,981886976972283931),(1566,1026942225639629000),(1568,119857371389982),(1570,13825335350),(1571,1121523315976298665),(1572,136353335009399),(1573,69520392757271530147299462),(1574,68727597654041),(1575,65894168840374084862853258),(1576,65894353330339971014918343),(1581,9150670554525783654568),(1582,98967590600758),(1583,12550332471),(1584,1116998273186873401),(1585,16107036726),(1586,1117024661869035577),(1588,136353804386393),(1590,1085463729074946190),(1592,986375739837407374),(1593,118761685573767),(1594,932356186829086859),(1595,8892371089404827590823),(1596,1035924132972314758),(1597,837765749099577482),(1598,936862535235526815),(1599,1035945575462789271),(1600,8080547694432385982598),(1601,842260551895662646),(1602,869298643206905910),(1603,128108541042822),(1604,62128581705807),(1606,126456320417850),(1607,1067455378080784550),(1610,571997215002192502084613578894),(1612,963883580156223566),(1613,927827290380312637),(1614,117657945587801),(1616,128104850071694),(1620,136905372336297),(1621,1121514518809747640),(1622,842269899086880907),(1624,8855301933380122583070),(1625,131955220422710),(1628,563012080190840879),(1629,927828388281180175),(1633,119311374590104),(1634,563016481593065532),(1635,8120893520),(1636,563013731270271036),(1637,517963990765748250),(1640,8855148782952561377310),(1643,539799891323714469535376998460),(1646,15637995687),(1647,869282146840879158),(1648,66195846802871445708161179),(1650,563013732679901276),(1651,16175112368),(1652,8523413690482456576143),(1653,569518312424582741825109966982),(1654,896281202871910422),(1657,132506654736553),(1658,932341339932188702),(1659,14497112150),(1661,896281202939060246),(1662,963836848563445846),(1663,68915745429563624255717533),(1668,1116961434917298230),(1669,711653963477475462),(1671,4464503913093844484121),(1672,1121502422705234089),(1673,9187577554575019221164),(1674,74960485050441682538389526),(1675,98967590600810),(1676,1026919682631098536),(1677,927840490828922958),(1678,15435948079),(1679,69823436044572960352682178),(1680,9187564043226314031272),(1682,3948017612972643278879),(1685,96768767647783),(1689,517946396499173398),(1690,102258205646891),(1691,529901811987425069342819254419),(1692,3947868970543292342289),(1694,544998782938046534),(1695,1085495067438088337),(1696,391843957598109727),(1698,7932973744041330139274),(1699,1121523315305357481),(1700,9187311814154826997899),(1701,8855365002466603892790),(1702,270248416590946333),(1704,13825335343),(1705,1085463728873529489),(1706,391843957598208031),(1707,14942425704639981224002),(1709,8117553800061904306330),(1710,986402681496264843),(1711,1085487920612253835),(1713,1121528813870096557),(1716,1121530463808970936),(1718,68723839295544),(1720,8560329705974331457736),(1721,8892357563211104788655),(1722,1080983764786307162),(1726,563016478237351991),(1727,58639802126322834567553158),(1728,62128514523165),(1729,8892371099849449701553),(1732,131948509593679),(1733,837748703111946294),(1734,113259899117592),(1735,4243161012903638130719),(1736,896279553872953431),(1737,1040455773166362759),(1738,7600900817820719300686),(1741,1080977173152145472),(1742,105561036013632),(1743,119856431865872),(1744,1080949679992610877),(1745,15052993575241854238749),(1746,1121528813870317752),(1747,1080966170586767418),(1748,68727597654103),(1749,75264524642109967228846280),(1750,409872651033993247),(1751,6107627574),(1759,1080977168656080974),(1761,9150395803062139101241),(1763,1080962878159519856),(1765,14630600797),(1766,7158178969948368552070),(1768,65894353240215193989414934),(1769,1049407440238239823),(1771,111608819572762),(1773,914281307998478365),(1774,15436013683),(1775,1080990361922691111),(1776,8486484172436359430303),(1778,136354072551514),(1781,16644014199),(1784,136351925067834),(1786,136355548946544),(1788,981883686357368922),(1789,1117005967486820430),(1790,9150566947541339070491),(1793,545000431937011734),(1794,136349911810141),(1796,12886327342),(1797,131951865233501),(1798,117657945735257),(1799,58034896418086111723847830),(1800,54408008319293133406470192),(1802,563012083009323025),(1803,68727060783183),(1804,414381199000559647),(1806,72846304009446391815987376),(1807,1040450275608486038),(1809,1117012018358452376),(1810,702630268930703439),(1814,8120885328),(1815,66499000698579723998519450),(1817,132506654875817),(1818,72845824349060080711811248),(1819,72541305124040277894774815),(1820,1080981568514555993),(1821,4464503914743111925791),(1823,851283145722814606),(1825,544998782938046486),(1827,15436054639),(1828,117656066662489),(1829,126456320352314),(1830,126454307086364),(1831,126458467835994),(1832,981863891188031569),(1833,869295894897729693),(1834,1117024663345430617),(1835,1117010367815032890),(1836,1117012562409136157),(1839,545000431937011782),(1840,4612194984015260295227),(1841,1117005970171084857),(1842,7637740263871517638790),(1845,9150427321111833264248),(1846,126456723005504),(1847,1085463728873414795),(1848,1035908187906162799),(1850,72846193301955953345216706),(1851,136353267253359),(1852,563013729458290717),(1853,126454441304094),(1855,986402128519151755),(1856,1859771),(1858,14497276099),(1861,4243016880121228550169),(1864,8389328925),(1865,562999986166915101),(1866,1085497266461343889),(1868,1121528813870399662),(1869,752164363649351735),(1870,1035941726299480203),(1871,8855279415932480438384),(1873,8043712773423704948874),(1874,6862837375893064073265),(1875,4243142982560129671193),(1877,932332544376094855),(1878,13825441903),(1879,9150287690829337698363),(1880,6862603176618752426010),(1881,75264524637588223780389039),(1882,8892267494516890919078),(1883,118761685377159),(1884,85769491177500),(1887,8892393607397661745211),(1889,64683361205121973517738054),(1890,4612167953620597694493),(1891,1035924683063902376),(1893,75264044855604722401665196),(1895,1085494517749383337),(1898,8523382168583667310797),(1900,14362271850),(1902,64878568546366),(1903,1121502422705283248),(1908,1085494515534741673),(1909,1040445325121503367),(1910,8855279414832968810608),(1914,65893541236686135010869312),(1915,8855419042361449373723),(1922,48060446713487482973331513),(1923,4353724365611158724633),(1925,684626314170916880),(1928,105561036013615),(1929,132506520658095),(1932,6862891425688883683386),(1935,927810250299105334),(1937,136904701403248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577883 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x323440b8b9f0705 0x7c4436894d0076 0x73c4ff83f10afa 0xee02c82090b66) (w 0x344c11982c10399 0x209c2bd868d1ad2 0x7c4436894d07e6 0x16cc0e789ff07e2)) (q (w 0x1642be81fb0412 0xec3c085a703b6 0x1640fd857d013a 0x736038817e8077) (w 0xec49088070fd6 0x15f40fd85b3013a 0x244a01dc20900b2 0xe244428e4f1846))) (q (q (w 0x39b418f859280b3 0x5fc7238e4d004a 0x21b44a687150452 0x16d41fd82030b4e) (w 0xbec181818507ee 0x267c2468ddd00b2 0x293c2b7837b165e 0x15f40f984150446)) (q (w 0x10bc02081f50cb2 0x152c1c083eb1cea 0xec10489ff06ee 0x39344f78e6c813b) (w 0x73e6ee817f1c8e 0x30c2518aa70211 0x73c0a780b3015e 0x1a40b881d706ba)))) (q (q (q (w 0x12346ee8059013a 0x16d41fd8203133e 0xe0473a83f706f6 0xddc59781850a96) (w 0xbec2be86590606 0x88c527856f03ea 0x1040f983eb082a 0x82401d89ff085e)) (q (w 0x33f427c866080b3 0x15f469e875310fa 0x1814114866080d3 0x253438a8069111a) (w 0x1aec4138cf302e2 0x15f417d845b00b2 0x88c0c283030cb2 0x2cbc0fa81f30712))) (q (q (w 0xfdc0208e75082a 0xe041bb842f07d6 0x169c2a585b513fe 0x1d6201dc03b0412) (w 0xec2d9404189ee 0x35d4442403b8412 0x301459886ce80b3 0x5fa034c06b0892)) (q (w 0x254c3f3409d8f3e 0x6164ea817e8213 0x14b20e7c7090d71 0x196437741d78952) (w 0x175a0f8c1410fbe 0x1f4c29641f38b4e 0xa12104c7470952 0x388a1a5c7df0dae))))) (q (q (q (q (w 0x97c74c434f86f6 0x7c438f43f1846a 0x19643ef43f78d72 0x133c47d87f88a97) (w 0x15fe0fd87ea8abf 0x352a2d0cc0b01e5 0x16522d1c56f0af6 0x16563fd87f30b52)) (q (w 0x33744ff83eb0825 0x8bc21b8d3f1d2a 0x1c46f845b380fe 0x177627b87e88b6b) (w 0x4441fa46179242 0x1bae68e817e8d77 0x14b238fc56f0a79 0x1bac704472789de))) (q (q (w 0x201c40286628ea7 0x7ac5a847718e92 0x6540f48ec68f67 0x1d8408b888a8f93) (w 0x1f4e1aa882e8f9b 0x5fa3ebc41b0e79 0x3c423eec7f10b7e 0x8fc01b47e98376)) (q (w 0x21364d2817e900b 0x5fa437c5b70e6d 0x16ec6ce48798376 0x182a43dc7e10c4a) (w 0xa143ef487d8836 0x251c0b584d09113 0x32e43e887e10fe2 0x133c3f98d350b52)))) (q (q (q (w 0x1fec3df838106f6 0xf3c10486590fbe 0x3a644a38c248fa3 0x4ac3c5489b885e) (w 0x2c3424c836f09da 0x39d4597845b1136 0xe0428383cf085e 0x8243f787e506f6)) (q (w 0x1f94602855e9137 0x196469a489d8fde 0x227460e83c5147a 0x85444d87f30fe2) (w 0x1b1436e86129137 0xf8427d8577075a 0x1b5c684852d0a3a 0x1fb42a78e990ff2))) (q (q (w 0x116c3fa84a90fc6 0x227620d851c8c27 0x12a43fa86131136 0x301435c489b842a) (w 0x1fbc3f286230dae 0x1bbc455c4cf02fe 0x22ac0a0854a9167 0x19d46ee454b9166)) (q (w 0xe0422d86758c42 0xd3c348855e9157 0x157e3fd87bf0a96 0x1fac2a587d10211) (w 0x147420d87fb0f2e 0x184c50a46918952 0x1fc23e8c6910ff6 0x18bc3f986130386)))))) (q (q (q (q (q (w 0x355c36e87d10abe 0x1f9c20e83730d9e 0x1fac3df86911136 0x13ec3f6851d0f2e) (w 0x1fec26784a90a5a 0x70e3f1854b07b6 0x70c6ee86130ff5 0x1ae4455854a883b)) (q (w 0x107408481c30c46 0x196427441098952 0x1342084c1090dde 0x1f7c1a1815d01a6) (w 0xe041bd82090282 0x8d20e1c1090a96 0x10843fa86fd04c2 0x1e2a20ec7e7083e))) (q (q (w 0x36ba2afc12b025e 0x3b5420e46138952 0x4241fb851d0836 0x1fac6ee84a90a96) (w 0x70c267817f0c26 0x42626781c310ce 0x1182005cca10015 0xa7414441c388f6)) (q (w 0x10762dd881087ef 0x35c22a5ce390a7d 0x1bba1bfc37f0a92 0x18143204345868a) (w 0x1a462dd87f48c27 0x1182367c45b1491 0x1f6c45e447d88fa 0xd0620d8341132a)))) (q (q (q (w 0x1e2a377c7971179 0xdfa3dfc19314d6 0x12bc73b45478a8e 0x7e604381f88fa3) (w 0x1f6e20d8aed0781 0x36945a982a7080d 0xb9a153c25b04ae 0x5fa44dc673011a)) (q (w 0x21ec41548ab8b6e 0x304468d487b903a 0x1bb41e4879c9167 0x444099897b1996) (w 0x39ac1cc8b5a9173 0x13ac44548bf8276 0x56c06b862316b6 0x12cc5ad44eb917e))) (q (q (w 0x14645b485948967 0x19642db822906aa 0x165656f89b31b42 0x165421882291de9) (w 0x57c0518ac3078a 0x8cc1fd820304e2 0x15ec32c84ea8b2b 0x15bc0ea8a450b2a)) (q (w 0x26b411785671456 0x116c36c808d14fa 0x35c55382bc83ab 0x39ac6e6815b148a) (w 0x23453e87f90286 0x13ae31183fb0406 0x1c242cac9fb00b1 0x21be4378738917f))))) (q (q (q (q (w 0x6dc311890f0569 0x4cc522815b01ae 0x23062b08389011a 0x5344dc81050ca5) (w 0x2304732897f026e 0x116c36c856109d6 0x2b3a0eac1d50346 0x31f465685df0146)) (q (w 0x16dc2e788b689d7 0x2c2758a189183 0x116c0ea85650a92 0x1964259400b811a) (w 0x18bc52281d58c46 0x4cc0ad800f01ae 0x12ce35c800b011a 0x31da275c45b0db1))) (q (q (w 0x1740ef83d10812 0x58c0ae845b04e2 0x25fc09b8a81029a 0x39946e689ad195a) (w 0x2c31784b309d6 0x2e35c808d14fa 0x12ce4bf81650299 0xd740ea83851d95)) (q (w 0x38320eac4b30d72 0x22fc64e8e3919ca 0xe1468c82af0c06 0x97c110835b0b1a) (w 0x80c17d81d504b2 0x35c52286b907f6 0x56c22d80af14be 0x1964114813314fa)))) (q (q (q (w 0x12cc2758e6502c2 0xc120eac08d0016 0x297c0ea822d06b2 0x13ac732813302b6) (w 0x29f4046800b0966 0x371c50588948017 0x1aa468d89830032 0x97412c82330642)) (q (w 0x14dc4c441d584be 0xd6622d800d0372 0x3da1adc8b902b5 0x8841ad815514a2) (w 0x12cc2a382e717d6 0x116c0b282590d72 0x55600581d506b2 0x1ae41e086590c4d))) (q (q (w 0x756005816502ce 0x59c63486590f59 0x754346833502c2 0x554117822d036e) (w 0x19e418241558016 0x116c67989b11536 0x339c043800b02ae 0x38cc48641d584be)) (q (w 0x75612f8ce703aa 0x195c0db845b1135 0x2a5c1bf4359810e 0x75400583591362) (w 0x108c70843598642 0x1aa468d80191b8e 0xc841ac823304b2 0x5540ea807b0016))))))) (q (q (q (q (q (q (w 0x55c0e483048033 0x6dc113822517d6 0x21c22d854705ce 0x6600581550032) (w 0x24d432c8afb0f45 0x2c22d82e682ab 0xa0c0aa4157810e 0x188c45c830504e6)) (q (w 0x1bb455f8f2282ab 0x26fc197879d0306 0xc141348283126a 0x20404388b902aa) (w 0x17620aac6b9044e 0x3c8c42b87050b52 0x2da20eac835108e 0x35c07282bd13f6))) (q (q (w 0x70c0ea8183017e 0x303432885a30952 0x188c0d188b9138a 0x19643ec82a90d72) (w 0xa8c1558d69053a 0xa8c1558d6910f6 0x96666b883083ab 0x3ab449085dd1989)) (q (w 0x75413e817f060e 0x55467f86590fb2 0x1ae4311854717d6 0x1ec0ab81b7044a) (w 0x6400580870102 0x2a9c52287be80f7 0x55632c87d8810f 0x8cc0e78adf0a11)))) (q (q (q (w 0x2c0aa83071c7e 0x7560aa870882af 0x17bc22386591241 0x3ab4302858f0c46) (w 0x3ab430285d71cee 0x1f4432042699cee 0x284c73b86050c46 0x75475682690fe6)) (q (w 0x1e2a0eac6b90016 0x1fe2134c1a3057a 0x35c42b78579057a 0xabc301844b06fa) (w 0x291414180af05d2 0xd6c04380d704d2 0x116c0aa86b90c46 0x19aa043c1b90346))) (q (q (w 0x25fc0a6815d02c6 0x73a043c6b9010e 0x3c1455341cf82aa 0x26cc2e08c9a84d3) (w 0x56c134835484fb 0x39dc284827d024a 0x8bc0f78233039e 0x21e0aa80870462)) (q (w 0x1c244e2839d1165 0x55c22d81d5010e 0x55435c807b0016 0xbc4609407b8032) (w 0x73c4e280879b56 0x64005807b08b6 0x6632c86088017 0x2aec418400b8016))))) (q (q (q (q (w 0x97c57641259352 0x55e789889882ab 0x196444080951149 0x5fc0e7c1411016) (w 0xb044e78dc283ab 0x6643378a4084d3 0x339c0e7819d033e 0x67c0cc8a4104d2)) (q (w 0x6ec44a41cf833a 0x9f631287ee84d3 0xa7616584af0071 0x225444c85b703a9) (w 0x7ec44041d5839e 0x73c44c8a1f09ea 0x66452087bd061e 0x2254405819d033e))) (q (q (w 0x15f20e7c1d504fa 0x73e0ea81cf04fa 0x13d444c84a91911 0x220421d854d10be) (w 0x228444889491016 0x18a42be81fb10e2 0x1fbc312862b0c3e 0x67c0ce81990f7a)) (q (w 0x6744de817f03ab 0x6ea13ec199033e 0x225413e85b702ae 0x3c4c0e74157839e) (w 0x73c134817e839f 0x1964440809503aa 0x6740cc87bd02ae 0x2e7c2a64095833e)))) (q (q (q (w 0x25444c8ce50caa 0x15f4440889509ea 0x6643de81570cb2 0x106204ac19f033a) (w 0x23bc73a415799da 0x104a0ccc0950342 0x176a0cec07511da 0x1bac01b419f8ade)) (q (w 0x67604a819c8343 0x230a0e7caa115bd 0xcec0ec41d59c92 0x26a43fe41d9806e) (w 0x139420c4125824a 0x2e407d80230056 0xac0038ea284d3 0x118c1c080fb0046))) (q (q (w 0x17a2134c0b904d2 0xb242ff427d9b3e 0x1fec38c88310482 0x377404e42e78e7e) (w 0xfec1018c391632 0x39d41f7845b05d3 0x9a41b6849f089e 0x19d40bf42f1812a)) (q (w 0x39d41788c7513aa 0x127c1b683fb0406 0x9a41f7845b089e 0xf4c17442f1812a) (w 0x9a41f7845b05e2 0xcbe738817e85d3 0x80c1748bd71442 0x113c05c836d07f6)))))) (q (q (q (q (q (w 0xf4c61c8b191bba 0x9a41f7845b05e2 0x20fc3bd42e9812a 0xfec1018e7b0ed2) (w 0x239c570868485e3 0x126c68f854f1872 0x2e4219dc36d093e 0x153c34283bd0906)) (q (w 0x15aa1acc36d08a2 0xdc5ee8a9d033e 0x1dfc1ac805f19ea 0x11445eb88ed134a) (w 0x106c05c83fb0406 0xbc424f849b1a3e 0x67e04a826906da 0xd6620d8cd10ef9))) (q (q (w 0x16ac1ac852716a1 0xa42b78c0f19ea 0x116c58c85650f26 0xdb41788d1f033e) (w 0x9a424f849b0172 0x36b440b419f85d2 0x36b43ef42f1911a 0x16ac5a843598fd6)) (q (w 0x116c6078527010a 0x2142d58c7886b7 0xd6e3c9835b037e 0x2f840bf8dad00b1) (w 0xd661ac85fb0c4a 0x25aa0dfcc0f037d 0x1cc34180111a92 0xa40df8e9d036e)))) (q (q (q (w 0xf140b48359012a 0xd6c4ec80750832 0xa40798b890836 0x11041fd82030f26) (w 0x116c05c8467033e 0x126c24f860d0702 0x8c2014c2e904d2 0x80c0d080850b56)) (q (w 0x3774174849f07f6 0x116c13480291632 0x1e3c29a8a6c80e7 0x2cd43c586ed0daa) (w 0x2e4220807307ae 0x126c24f860d0702 0xa458c8ddd05d2 0xcba039c45b04d2))) (q (q (w 0x2cd46ee83fb0406 0x116c0148b190172 0x127c306838107ae 0x1d617482690936) (w 0x1cc03a8e9d0341 0x116c0148b191bba 0xa613483fb0406 0x386449140738afa)) (q (w 0xce468f4075991a 0x1d61b6844100ea 0x208417085870ca1 0x23b44468d9f1506) (w 0x248c4438de51a3e 0xdb42288199100e 0x2e400380f300ea 0xba40cf802900e6))))) (q (q (q (q (w 0x254134849b093e 0xbdc15b86fc837f 0x19c42ed89c7048a 0x22c415b8b3c848b) (w 0x2edc2b782450fea 0x2ad402f821d0346 0x47c33883fb0406 0x31d401b84f516ae)) (q (w 0xfec1018dad078a 0x91627a8816843b 0x36b410e83c50339 0x66422081bf048a) (w 0x1cc03a836d08a2 0x127c174819f0052 0x2d5a0cec2690936 0x106c16e892309ea))) (q (q (w 0x1cc1b68075033a 0x126c24f82e9033e 0x36b43ba407584d2 0x31d41e2817f00b2) (w 0x66422083fb0406 0x1d40c2845106da 0xba41fd820300e6 0xa42288199033e)) (q (w 0x1ce1b68269093e 0x216203ac51b1919 0xfec101878b1ce2 0x664011867c8333) (w 0xcec174849f0172 0x9a4014845100e6 0x118c23281fa8053 0x1d2c60f883080e7)))) (q (q (q (w 0xf9c27283d68333 0x3dc0a680890056 0x148a0cec0290172 0x2e4460783bd14ee) (w 0x6fe5e7873e833f 0x8761c083cf08c5 0x105c5eb819f0139 0xfec101815907ce)) (q (w 0xa407880b906da 0x18342418095093e 0x674272849b093e 0xef4326890a813b) (w 0x105c1c38bd7033e 0x2e41b6815907ce 0x1834241858701e2 0x254014849b093e))) (q (q (w 0x2760ce809d09ca 0x1b5c16e8b53033d 0x15ec0cf41599bba 0xdb416e8b9109ba) (w 0x20c24d80f10172 0x31e40d0419f8052 0x20c0248159033e 0x11fc22883d708b6)) (q (w 0x80c272809d0702 0x3c405c836d07f6 0x2760ce849b0052 0x80c4398c790ea5) (w 0xf5c024808307f6 0x676328890682b3 0x337426b8b8b00b1 0x8a424181df0812)))))))) (q (q (q (q (q (q (q (w 0x8c41e284410ca2 0x1244b780831502 0x22d20cfc47f07ae 0x1844442875b0082) (w 0x6a40cf89d50376 0x5740828159033a 0x2e5435c80e902ca 0x874231847f08d2)) (q (w 0x2e4014809d01d6 0x1bb431588788083 0x1041e98e650f16 0x27407580e90d72) (w 0xa405c83fb0406 0x106401185888083 0x110406b8ced013b 0x55a0acc6b908b6))) (q (q (w 0x35c35c8159011a 0x7ec02080290882 0x127c4a88c0e82af 0xa40ab815981e2) (w 0x55e0fd845b0082 0x1064465849f18fd 0x1ae20cec029011a 0x35c1c4849f092e)) (q (w 0x6740d0419f8882 0x1041fd820302ae 0x37740ac86b882af 0x7ec22d81570c46) (w 0x10520abc0410052 0x1e2c27a80830672 0x67c4ac862b0ff6 0x2e424f802b0d72)))) (q (q (q (w 0x55e0ab80410052 0x106401180830311 0x55c4a880b9013a 0x1e2a011c0290082) (w 0x8c36a85c7107e 0x55c4a880370172 0xfec10180290082 0x55c04184188047)) (q (w 0x8a04ec0290082 0x104014809d1402 0x19743b6402382ae 0x127426188e88053) (w 0x145c4574041812a 0x1fea04ec77b1106 0x55e3b487eb0a2e 0x1c5a0acc53b0865))) (q (q (w 0x5ac079419d961e 0x34cc403419f800e 0x22146e586428343 0x77e04a83868353) (w 0x2be210ec09511b1 0x2544744245812a 0x5604a801484d3 0x3082008c0950021)) (q (w 0x25460242e9812a 0xcee04a88c8865f 0x13321acc09517ed 0x254399435b812a) (w 0xdf604a891e86db 0x2f5a07cc09501f1 0x25461e437f812a 0xe1e04a89b0870b))))) (q (q (q (q (w 0xeda1cec0951219 0x25468c43b7812a 0xfbe04a867e877b 0x2612209c0951ce9) (w 0x2542ab4423812a 0x112e04a8eca8877 0x23b2231c09519fd 0x2545f54465812a)) (q (w 0x11fe04a8a6688cf 0x3252241c0951ae5 0x2542e2449b812a 0x127e04a8632893b) (w 0xe2a203c095080d 0x254000438b812a 0xdbe04a836e8003 0x1f2a259c0950e01))) (q (q (w 0x25403444cd812a 0x25604a82a680d3 0x6f2153c0710509 0x316a26bcca90d1a) (w 0x29c08044dd8fee 0x2132053c3e101fe 0x1e145d18777004a 0x1dac564857d0cb2)) (q (w 0xd941b3894089cb 0x187c2be885509d7 0x3484012883a8a37 0x38cc2be845b0cb2) (w 0x146e28d885110aa 0xd8c3dc81bb0b49 0x20ea29bc7ff06ce 0x397c42845479b5a)))) (q (q (q (w 0x2344b7822f09ae 0x152612f836506c2 0x1dbc2a6c0e316b9 0x1ffc03885490aaf) (w 0x17941f5821c8a93 0x387a16ec2dd128e 0x21421f5cb6b0046 0xf3c22d832f073e)) (q (w 0x342c41d84ed03f6 0x8c0838dad0e52 0xd941af836301ae 0x1dbc1f583950282) (w 0x1af418c883a820f 0x41c1be80851b5a 0x41e1b283630ede 0x148e26680ef0a45))) (q (q (w 0xd7c1f582f3020d 0x1ffc2a488370a46 0x20ca083c25f17f6 0x1c429b810704da) (w 0x41e28d87ff0282 0x7362e081cd0ffd 0x54c0e68c5f04d9 0x38220e6c833020e)) (q (w 0xcbc1f5451b8fd2 0x20dc2b5cb4b0a93 0xd7c30f862b10a2 0x13ae27588508af3) (w 0x1dbc046870d0015 0x7342bc848d0a9a 0x13aa2a6c2150afa 0x21542a688370ae6)))))) (q (q (q (q (q (w 0x15f422d81cd0af2 0x7342bc81070a36 0x1d34590883a89d7 0x2ec40ae81b91902) (w 0x35c06e898b0e52 0x2343ff836506be 0x2d740e684eb0a6e 0x15e42ab81cd0af2)) (q (w 0x3b542a3451b839a 0xd7c1b1821d085e 0x21421afc3eb06ca 0x91c1da81c70a7a) (w 0x1c0c13a827b0466 0x1e5403f8f07179e 0x14dc2a785cb06e2 0xb241f584a90af2))) (q (q (w 0x146c41b835f0e52 0x20640e684eb0ffe 0x21f420b41c7820e 0xfac2548395038e) (w 0x71e0e6851b106e 0x8cc0758bcf0e51 0x1dbc1b68523099a 0x14dc28d8837038e)) (q (w 0x734083881909d6 0x6bc2cf4107908a 0xd8c1b085550802 0x210431485bf06ce) (w 0x20fa0d7c845020e 0x210442285bf0406 0x2baa083c1af020e 0x41c424836706c6)))) (q (q (q (w 0x8ba083c84510aa 0x13d429541af84b6 0x7362778528838f 0x1f8a013c4a9004d) (w 0xc346a64107820e 0xfac19d894686bf 0xd8e24c8c5086c3 0x77a0d7c1b7035d)) (q (w 0x28ac3c34365889e 0xd9e02f879d0da2 0xd921b8c4bd0a59 0x36ba1b2c3b71302) (w 0x13c45a443b792d2 0xde2275c10709e6 0x8021bcc21513aa 0x1e5c1d584ab0c0e))) (q (q (w 0xeae08384f50bd2 0x153c1f584c10d09 0x1bfc3a787488a37 0x50440b816702c2) (w 0x32a2294c08f0406 0x80c1fd866b04be 0x34c35c816102ce 0x15f2295c08f0a52)) (q (w 0x85417684dd00f6 0xff421e407b81a6 0x1f242f382350afa 0x264403d844b1026) (w 0x14a40b3852b0716 0x80c1fd825f02ca 0xd14304407b811e 0x1ec2748659011f))))) (q (q (q (q (w 0x80c0b08f1880f7 0x205c503807b1022 0xd160a0865905db 0x23a0a0c14105d9) (w 0xd140a0834301a6 0xf041a28626811f 0xd0c35c816702ca 0x1ec10183fb011e)) (q (w 0x66069801880f7 0x1ee03d815303e1 0x1ec2a0408f8e8a 0x54e03d817e8283) (w 0x3c2a0f8c07b068d 0x1ec3af87a10842 0xbb6257860a8407 0xd0e5768b3f0c01))) (q (q (w 0xaea1a2c07b1019 0x12a438f42bb80f6 0x137659b8ab4887b 0x13a61f584c90d05) (w 0x14a64e283190f3d 0x1dfc295c1191179 0x4f409588110eba 0x54a09ac7f5026a)) (q (w 0x4d40fd45378b8e 0x150616a87f4826b 0x18ac23986e310ed 0x153603d87088a8f) (w 0x1dfc13981691c6d 0x21940da81528aaf 0x73427641b58a82 0xcbc2aa83cf075a)))) (q (q (q (w 0x1a7425480690712 0x225c05284a3094e 0x17d4236848d09aa 0xc6445485350be2) (w 0x6d429482731162 0x5c52f80bd026a 0x15040fd8009001e 0x38dc3bf4069820e)) (q (w 0x2b3c4d586c0839b 0x66c3bf80e300fe 0x155c39c452980f6 0x8b41198271179e) (w 0x65c0cd81f50a52 0xdc4c587f50512 0x7ec2a0882b047e 0x3c00b8a5f04e6))) (q (q (w 0x6d445888110012 0x22f40348877026a 0x38c103419780f6 0x1e7c1c483008a53) (w 0x14a4470817f1682 0x7340b587391c72 0x150409a898b0efe 0x1fd445e887703f6)) (q (w 0xa6c402807b06ba 0x1a40cb83f70512 0x150440881b51162 0x5c52f827303f6) (w 0x1a603d8009001e 0x20442a0823f1161 0x22a20cbc07b006e 0x14cc2a981a30ad2))))))) (q (q (q (q (q (q (w 0x43c2fa82bf005e 0x287424983890952 0x1504004807b01c6 0x21dc059844103f6) (w 0x4d44c5877f08ba 0x38e4249402f8172 0x116401741cd90ee 0x38c2208541039a)) (q (w 0x2e409a898b0efe 0x1e7a017c45d10ee 0x115c017807f0936 0x26ac63d402f802e) (w 0x9ec017817e8173 0x1fd40fd85411022 0x612017c65900f6 0xbe03d802f0a82))) (q (q (w 0x262c04680d70171 0x65c09a8541001e 0x1ec0fd881104f6 0xf3c1ad86508173) (w 0x1f3c301835909da 0x31940bf879f14b2 0x20ac18788b10582 0x34cc03d8811117a)) (q (w 0x616408827b08b6 0x35c0c28c170e71 0x20ac0fd8541002e 0x6164088135005e) (w 0x1ce40e6c2c91d15 0x20ac0c280bf0186 0x2e43bf881103f6 0x61609a802f00d2)))) (q (q (q (w 0x3644088d3303f5 0x1a405f80c30e72 0x2e43bf8135005e 0x371c0a58d10847f) (w 0xb0416788bb1ca6 0x31c0618739047e 0x1a40178135017e 0x31e2034c197030a)) (q (w 0xcbc25984a1081e 0xd640fa84ed079e 0xb3c45d8cab1ca6 0x5c004873901ea) (w 0x2e409a802f001e 0xb040348197030a 0x35c699818502d6 0xbe40881fb00d2))) (q (q (w 0x2042034c79f02a5 0x1dfc017875d0a56 0x19643fa81fb0172 0x300a05cc1b5005f) (w 0x14b42f482c30636 0x1ebc33381cf0cd2 0x41c3898037112e 0x5743ae88f500f6)) (q (w 0x59441580b902c6 0x17a209ac8770fea 0x58c0ae83c111ea 0x2e409a814b9316) (w 0x2e40a5413581ca 0x1ec032814b81ca 0x189426486e280cb 0x20420c2c1510476))))) (q (q (q (q (w 0x18c522869303ba 0x377c538805f00c2 0x1b8c70f88a9119a 0x39444b87af014a) (w 0x41c03d87f5006e 0x1324632866680c3 0x58c3898aa100c2 0x52c01b818500ca)) (q (w 0x59441587f5026a 0x2e447a406180f6 0x2042031c0610242 0x1964ea862b050a) (w 0x14b425483f50dc5 0x204408881650bd6 0x48403180091d3e 0x4d63fa887700c2))) (q (q (w 0x17a420d8ddb1585 0x3a7c408888700ca 0x1fd43ae80b90012 0x1840318121026a) (w 0x1ec4e2834680c3 0x19603d882c80c7 0x1fd40318877030a 0x38e424a406180c2)) (q (w 0x21dc240806390ee 0x27145ad8389072a 0x19c403080b9001e 0x1860bf89d50f3e) (w 0x18942a3412180f6 0x182090c7f50242 0x1ec090881118be 0x1ec39740618fea)))) (q (q (q (w 0x4d618780328243 0x1e7c142414b9022 0x65e13d82ba830b 0x22f20dac6251022) (w 0xeaa0e7c88709ea 0x1b8437385430316 0xf7414c86c50b22 0x12ac45e8a1b02fe)) (q (w 0x73c29685fb095a 0x21dc3158887112e 0x2e403d81070c5e 0x5fe030877f0fea) (w 0x3954331816b0eb9 0x62e05c888702fe 0x14b43cb829109d5 0x182c6aa83a50c82))) (q (q (w 0x31940e7c62b0f32 0x77645d87f5112e 0x62c39c82cf039d 0x5fc45d8e5503ba) (w 0x2e4443889710ee 0x5fe3fa80610efe 0x1e5c14883ad09d5 0xaec320853d0a5a)) (q (w 0x39c251418b8c16 0x2a641ee84da847f 0x12ec27a8b7f0bf6 0x39c39c88bd096e) (w 0x225c05284a90946 0x1234030877f110e 0x1bbc05c817f08be 0xd520bfc0b9110e)))))) (q (q (q (q (q (w 0x1ec56f428980f6 0xaf603d82bc8603 0x18ea18dc07b16f9 0x1ec15c434780f6) (w 0xafe03d82be8573 0x23ea1aac07b15c9 0x1ec28a43ab80f6 0xf7603d8a38875b)) (q (w 0xdca002c1070009 0x41c3624373820e 0x116608386c687ef 0x1a4a240c1070d4d) (w 0x1ec31e44b3820e 0xa660838298896f 0xda25dc07b1739 0x41c14b403780f6))) (q (q (w 0x69e08381a6852f 0x343a26dc07b11ad 0x41c6ab44eb80f6 0xc76083831c8a2b) (w 0x368a036c10700d9 0x41c1004529820e 0x9b603d826c8403 0xe7a01cc07b0071)) (q (w 0x1ec76e439f80f6 0x12fe08384be8a57 0x1a02299c10712b5 0x1ec523453580f6) (w 0x123e03d848e8a83 0x1e022a1c07b0ebd 0x41c0a3454780f6 0x154e03d8778828f)))) (q (q (q (w 0x1f1a0f3c07b03cd 0x1ec195455580f6 0xcfe083833e8657 0x1f7214ec07b0539) (w 0x1ec0ec455780f6 0x15a603d87d283b3 0x2812081c07b0205 0x1ec427457980f6)) (q (w 0x163603d88aa8b0f 0x1a5a053c107014d 0x1ec1b3410780f6 0x1ee03d886686cf) (w 0x1b940428379006d 0x37d41be8b0508be 0x164604286e48b1f 0x28322cfc2ef00d5))) (q (q (w 0x3c0cf45a382a2 0x16962dd85d8833f 0xafa2e2c61d12e5 0x360c29d45d78c56) (w 0xa7630e829c8a77 0x17661f584711609 0x1aa2eecd1d02a5 0x1c34a45eb8a9a)) (q (w 0x6540de45ef87a6 0x2ad40038a788c0f 0x3932304c08507a6 0x18767258e6d16b2) (w 0x15a430e8cc50b0d 0x122432482af0582 0xcc4277833b090e 0xef41b784ed024a))))) (q (q (q (q (w 0x96c2ef8861089e 0xa3420a88cb06fe 0x7ac74e81fb001e 0x2ad4009860918f2) (w 0x8cc042800707a6 0x2ad40fd8ddd00d2 0x1a2146c08507a6 0xa345838cdd149e)) (q (w 0x7ec6ee8c7903d6 0xf4c55a8c75000e 0x362c3f0428d810a 0x283c73c43318fea) (w 0x12263b687850e82 0x15a63a38c1f0ff5 0x2dca2c3c9a502a5 0x1dd4631860981c6))) (q (q (w 0x357c0ba461d8c46 0x8c40d184890c3a 0x4940a98045010a 0x7ec14686b90c46) (w 0x122609f812f0272 0x3b0a30ec61d1349 0x122404a84a906b6 0x1c34a8c750712)) (q (w 0x1afc0a9861d085e 0x8c40d180130c46 0x4fc09c81fb008a 0x21420a828d0d72) (w 0x2dcc631448987a6 0x318a30ec1530eea 0x54c314c9a501c6 0x97c35c86230c3a)))) (q (q (q (w 0x1afc11881a30912 0x11409f813903f6 0x13b2022c28d010a 0x3c4ec88c500e6) (w 0xf4c0428489882a 0x327230ec045051a 0x150c24a80630b6e 0x18740b3816f01b6)) (q (w 0x105420d8c750712 0x2141e981fb0c46 0x293a031c28d0d72 0x2c1c3d9854399ba) (w 0xf4c63a806304be 0x150e2a18b0680c7 0x38c13d89a10f05 0x125c4b48e5703aa))) (q (q (w 0x1bec35c86230922 0x8c23d898b0923 0x1bcc02e836f0882 0x31d41c485430bbe) (w 0xdfc0fd845b0cb2 0x232c1468695082a 0xf4c0228d5f000e 0x1eca02ec013010a)) (q (w 0x12a02ec05d04ae 0x27a0f5c1eb041a 0x2140f5804b1502 0x27e19d8d5a8097) (w 0x19cc2c180a304e1 0x7ac02582210ace 0xa340038695082a 0x1141e981fb08b6))))))))) (q (q (q (q (q (q (q (q (w 0x12e02e8063010a 0x57c06d832d0d49 0x43a0f5c6b902d2 0x3ec0b980cf0142) (w 0x2840b183e48143 0x66418d82c10ca6 0x119404f81eb024a 0x196420a841b0712)) (q (w 0x31d466e806303f6 0x3c5838245036e 0x8b4003828d0d2a 0x2141e980450096) (w 0x11602e861d0026 0x1222025c54d0d71 0x18e246805d87a6 0x2ad4050c34503f5))) (q (q (w 0x27541e980630d72 0x36940ec4063808a 0x3ac08286b90bde 0x106c0228e7f02f2) (w 0x49420a837f013e 0x18c32c88cb06b2 0xd12067c01307a6 0x3ec55a81059a3a)) (q (w 0x17bc5a981d881f7 0x33c07d83650d72 0x1c1ac8487024a 0x232c0228037001e) (w 0x7ec32c842f0836 0x18c20a837f013e 0x22d2067c01307a6 0x1fcc414880f1afa)))) (q (q (q (w 0x12442f740fb916e 0x1104011844f1cfe 0x7ec04f80cf09da 0x10541c4837f0cb2) (w 0x4c1e980630832 0x377428d86b88047 0x1772031c6231892 0x11401b80cf956a)) (q (w 0xf4c465841900c6 0x1242087c01303f6 0x17403985ef013e 0x19640078441021e) (w 0xf4c20c8389082a 0x1d6a02ec01303f6 0x1fcc407877d0232 0x54c039c1bb116e))) (q (q (w 0x11402e836f021f 0x232c20c80630cb2 0x17600981fb07a6 0x39fc0b280cf01ed) (w 0x232c20c806300ba 0x3c003802303f6 0x4c022803707a6 0x106403181528047)) (q (w 0x8c6af89d507a6 0xf4c4658013008a 0x177401b402383f6 0x18e439805d808a) (w 0x116c60786750bb9 0x11401b8007089e 0xd8408240cf83f6 0x4c0fd80cf09da))))) (q (q (q (q (w 0x33e022803707a6 0x18a07bc7f71485 0x296c1b74063819e 0x6ec03987f30efa) (w 0x16241c883890a9a 0x19640fd845b00c6 0x20c0228013000e 0x8e06786b90046)) (q (w 0x174031cddd03f5 0x4bc022810e80bb 0x7ec3118139027e 0xf4c02e8ab50d72) (w 0x179a011c023007e 0xfe28e841b0e3e 0xaea02ec62102a5 0x1ce16586410bda))) (q (q (w 0xd0a041cead02a5 0xa22067c57b012a 0x35440a941058466 0x4661608288821f) (w 0x1894097c9cd02a5 0xb2406c81b48273 0x36b42ce82f682c7 0x4e609c88a882e7)) (q (w 0x4e427489c50a55 0x58c39c845b0c4a 0x204413d8d5500d6 0x13cc2f68b7e8273) (w 0x12cc1b98281023a 0x30434f86a10d6e 0xecc00e80a908f2 0xaf4148810101fe)))) (q (q (q (w 0x36453989c90a7a 0xb3c39640a9897a 0x25bc3a840c190d2 0x3fe3ad81bb0b82) (w 0x2fa08eceb90eb9 0x38c15f41638386 0x6d60718e428333 0x31ea0dbce2d10a5)) (q (w 0xe7a0e1c1f50c0e 0x189406e845b19f6 0x68c38f856683b3 0xb3c22d8625057a) (w 0xa063098eac83d7 0x34c2b38e9b102d 0xeac29e87850ade 0xc640c140d38c4a))) (q (q (w 0x34c14080451632 0x7ac06b80d91302 0xb3c312845b1b26 0x11da022c1d90d72) (w 0xa244a982930762 0xcbc5a940d38602 0x16ec44341d9846a 0xb2c3fd41eb90b6)) (q (w 0x207473182888503 0xa461878354851b 0x20743788d2b05ed 0xa4e3f3827b10d2) (w 0x8ac16081a30571 0xbdc18381db06ba 0x5d215cc27b07ea 0x48412c4175866a)))))) (q (q (q (q (q (w 0xa06140828884b3 0x2eda135c26b1d9d 0x54a196c2bd0346 0x68c15f43358476) (w 0xd0e153876a8677 0x1061be804107d5 0x129a1aac39303bd 0x54a1b2c4a508e2)) (q (w 0x31ec01b436f80ea 0x117409584ec86e7 0xec625483ea873f 0xda1d9c537006d) (w 0x32446143d39aa6 0x11c62dd84b68193 0x56223bc90b02a5 0xda0acc4510bf2))) (q (q (w 0x1a6c22c445180fe 0x121e737803688f3 0x313a130c261006d 0x1e600380790732) (w 0x12bc45a82e11b49 0x354468e83eb10ea 0x5ac71244898952 0x369445b88631162)) (q (w 0x124626482e107d6 0x125e56c8ed915ea 0x54a259c1fb1109 0x125c0a9453781aa) (w 0x15f475980368acf 0x12442b38d1d0f3e 0x9401b449185c2 0x3acc4fc81748b07)))) (q (q (q (w 0x1be40b7825f02d6 0xfac68e879f006e 0x132460a82e101aa 0x125c0b2849102a6) (w 0x35425b88b481ab 0x124608982b882eb 0x944424589901e 0x1624012c659116e)) (q (w 0xdc12f816b0eb6 0x1fcc68e879f0b13 0x5d424b81650efa 0x35442c489c48b3b) (w 0x1fcc0ba859d07d6 0x5d624b81650efa 0x97c0b584910eb5 0x125c0b2877d0fe6))) (q (q (w 0x11fc19588628923 0x116c24b8491006e 0x218a195c1750986 0x116c45884e912a6) (w 0x203c32c81a88987 0x5d425484c30656 0x10840b787108657 0x1982261c8630a3a)) (q (w 0x19642d386051b96 0x130c21785e1116e 0x87425480d5116a 0xcac0ba84c7108e) (w 0x125c24883b282eb 0x5d4407832b114e 0x5d44e684b682eb 0x35445a832b114e))))) (q (q (q (q (w 0x14b40fd8dca82eb 0x3b1c01d89ca8657 0xcaa1d9c16b01ee 0x5d42be432b82ea) (w 0xdc12f83b28923 0xcac24881530912 0x229a06ac0d5092e 0x35606a8497025e)) (q (w 0x22da097c0e70311 0x22141f584a90f2e 0x5ac30b40d581aa 0x47c06a886307fe) (w 0x1df42b381fb110a 0x15f4407817502ca 0x173433040d582ea 0x203a0bac2850a2e))) (q (q (w 0x22dc0ba832b8afa 0x372c6d286031162 0x12bc45a82e10ca2 0x5943be81a90952) (w 0x221406a8875092e 0x17ec29a820082eb 0x22d417086510c06 0x12a425584af095a)) (q (w 0x224c0d488b71b96 0x1df406a8875092e 0x5d60ba88a702ca 0x454100c16b0eb5) (w 0x5943be8dcb16fe 0x21d44428175088e 0xe2435240d581aa 0x5d620d8525082e)))) (q (q (q (w 0x14cc24a83a50a39 0x8021d9c4ff063a 0x203c13d88b70cee 0x19640b2877d0fe6) (w 0x35606a81fb01aa 0x80622e80ef0945 0x1c6398eb718f5 0x1bb4011853687ff)) (q (w 0x1894585844f1796 0x33a244c7f303f6 0x12464e288e302da 0x97c20784090d69) (w 0xfac1ac879f073e 0x12840a98491071e 0x19dc3ad848908ba 0x22dc31288470efa))) (q (q (w 0x1fcc0fd880f04f6 0x12f445a865907fe 0x12a406a8c9d0e6e 0x33c0de86de871f) (w 0x79c458825f01ee 0x584040886302ce 0xe3c10086ed0046 0x196431288b707fe)) (q (w 0x327425e88b503f6 0x35439b87f30952 0x59c3e187108103 0x6f601188630102) (w 0x97c37d8c4b0a85 0x143425289531162 0x218c04088471616 0x1c0de80f30046))))))) (q (q (q (q (q (q (w 0x7ea0dec0d5001e 0x229c2bd81550d9e 0x2044a981411162 0x6f40a0c87510c6) (w 0x11464341bd8046 0x97c0fd8b07050e 0x1cdc3f98d89000e 0x8c431808101aa)) (q (w 0x6f60de81e7916a 0x97c1f88c4b10c1 0x7ec22d89531162 0x1c0408847065e) (w 0x6f40118863001e 0x8c0a041bd83ce 0xaea0dec1bd03ce 0x1e7c75981e78582))) (q (q (w 0x93c116420181ba 0x8aa15dc25f104e 0x21d406e8ed90676 0xcee3f980d50e6e) (w 0x7d410281e706b9 0x37476c81bd0676 0x9ec06a873710ea 0x79e3f98659101e)) (q (w 0x974102c52f0e21 0x80415d88b103ce 0x1964407827b0a9a 0x21d476c80810282) (w 0x116c3f980d50e6e 0x814458414183f6 0x1c420f3c25f04ba 0x10b4100c75b02da)))) (q (q (q (w 0x22dc458851d1d22 0x103425042058102 0xdfc1ff844f0386 0xec2f185e50c96) (w 0x19642b98eb31d8e 0x7ec37c825f08b6 0x1f0c74882008677 0x22dc102833b10c6)) (q (w 0x5040de8081108e 0x15c401f88b08283 0x1cdc16781e7114e 0x22d457a87f301aa) (w 0x7ec02280810282 0x1cdc0a088b50102 0x7ea040c7f301aa 0x2040d44141808a))) (q (q (w 0x178c4a68ec68353 0x9dc03b83b50e56 0x97c6548025116e 0x194012c8b5110a) (w 0x35464e8737097a 0x6f604081a90952 0x940de83eb00d1 0x6a42548c9d097a)) (q (w 0x9604080d50e6e 0x107c1e2894710c5 0x22c428b87650836 0x372c02980710efa) (w 0x3b642be880f116e 0x2214012862515b2 0x372a012c7f30102 0x14b428e841b1daa))))) (q (q (q (q (w 0x211c1f585490952 0x20456c85dc8103 0x54a040c025006e 0x2bb20d4c0811db2) (w 0x3a6410f853b0fae 0xdc0d489d51a3a 0x1cdc0408875004a 0xdc087808181aa)) (q (w 0x6a63f982d5004a 0x1fcc31280710655 0x107c6e585e8837b 0x20443181bd1162) (w 0x2046a881530352 0x29a040c025006e 0xaf4663852d003a 0x7625e82cf0202))) (q (q (w 0xfdc36e85af02a5 0xebc1f084750396 0x331c29689c90a7a 0x224c25e82cf0202) (w 0x22d457a8025006e 0x1fcc06a87370102 0x3640b0877c814f 0x1cdc3f9875b014e)) (q (w 0xdc445a40a781aa 0x35606a87370102 0x29c06a8503116d 0x154c578853c814f) (w 0x147420d862f014e 0x29c41480391162 0xa5444640d58c4a 0xda080c7551042)))) (q (q (q (w 0x7a401b41a984ae 0x72e5f18da4837b 0x1faa0f3c8dd006d 0x2d520d0c9fb0342) (w 0x51405441e98616 0x1e3440487710ed6 0x15442ba40a98fbe 0xfdc14b86dd0ba2)) (q (w 0x14b43cb844309e6 0x2c0c30583a50926 0xb4c3f687eb0ed2 0x15140c54145859e) (w 0x8064f887468317 0x222c45a808f10d1 0x269c1d58784840b 0xa5e4d38152843f))) (q (q (w 0x201a039c0730925 0x31b401b42d393f6 0xc2e436803685ab 0xd2195c2c10209) (w 0x9245774035869a 0xcee07180728493 0xd366e880730a3d 0x395425785b71169)) (q (w 0x227c19f8b7e86e3 0x12bc2568447023e 0x16521c7c59f104a 0x22b21d5c3710c52) (w 0x16fc3f941e583ca 0xfc612b87c8875f 0x10363f9808f0fd5 0x1bf2100c2010fd5)))))) (q (q (q (q (q (w 0x16e43f8440f9c2a 0x1dd40a944438fea 0x12263b8881488eb 0x22da0e7c2cb039d) (w 0x1fd2248c8bd0b6e 0x125e3f387470cf6 0x1fd20f8c1f100d5 0x1e62255c7f30b1a)) (q (w 0x8b401b44ad895e 0x130e2a2889e845b 0x3ac2263c5b51875 0x16c2286c81709ea) (w 0x1fe46f5830f09ea 0x131c286851f931e 0x54a263c1530b6a 0x230a263c4c71bca))) (q (q (w 0x47c41787f906ae 0x131c2e080fa8a1b 0x14966be888c898f 0x21aa1d8c3b100d5) (w 0x200c43487e71afa 0x36442084535903a 0x36b428e83c50836 0x8cc1464537888e)) (q (w 0x2eec6a880370526 0xa3626381511006 0x364217821d0e49 0xe5429384db1c3a) (w 0x1f7c40a880107d6 0x205472b80728527 0x3184149806b01c6 0xa3433887fd0fbe)))) (q (q (q (w 0x182a039c45b00f6 0x3874149c41b0952 0x14ee22d83eb0a4e 0x1fe445a827b02e5) (w 0x14da0b9c447023e 0x14ec0358173095e 0x1ce03d828d00e6 0x2c620b9ce570f2d)) (q (w 0x12b43f9428d8306 0x131c29a44ad916a 0x5ce0b98816898f 0x1d9229acb9f102d) (w 0x110458280e70cca 0xf441e2808b1b5a 0x2e1c4a38417069e 0x12a443e839507d6))) (q (q (w 0x131c1f5853507d6 0x7540e787fa87a3 0x285c50d81cf9146 0x47c20883c50eca) (w 0x73e0e788c28a77 0x47c50b82df091d 0x35f44b487968a7b 0x12b40e7830f0a7a)) (q (w 0x20ba256c53b0712 0x12b625688311b52 0x131c1e8817300d6 0x145c0e7453b80e6) (w 0x73c176882e839f 0x1ac29d81cf8836 0x4ba176c07307a2 0x36b42208b05178e))))) (q (q (q (q (w 0xe041a783c508fe 0x2e1c4a3801f082e 0x7e1ca83eb02a2 0x10bc10e851705cd) (w 0xdc00f841b086e 0x131c1f5853507d6 0x73c256412f85da 0x1cc097806b02e6)) (q (w 0x29ac6b64073898e 0x206c40087e510ae 0x18140f9407380e6 0x2e42097c30f1d7e) (w 0x1faa0b9c3eb087a 0x201c410888b0a4a 0xeb4408407380e6 0xa120e7c6d71006))) (q (q (w 0x7ce36b88bb0b76 0x1cc3fa8c650271 0x1cc0f984710273 0xa26128828883e7) (w 0x7cc3f3835710d5 0x73e03981cf023e 0x1b5c0e781eb02a5 0xfac72b41cf80e6)) (q (w 0x14bc38b41eb8952 0xfac03541f38952 0xbb625484af05cf 0x318401c434f8072) (w 0xfac254828506af 0x4e436b81cf0096 0xd5e0f58356875b 0x363c2fa8239071d)))) (q (q (q (w 0x9ec36b806b088e 0x14341ab42398ff2 0xe3e0e786d70272 0x10b41f58e2d00d5) (w 0xf4616583d90212 0xa741d8c3b10071 0x1b5c1e882890dfa 0x2c840b487468513)) (q (w 0xf94020806b088e 0x35c0cb43d18596 0x65e1f5837d0212 0x65c03584af0071) (w 0xe3c144807f07a2 0xeb42de803706ae 0x4e636b81cf0272 0x1fac14e82cb0761))) (q (q (w 0x1cc09c888b110e 0x20a209cc6d7039e 0x73e14281978b6e 0x4e42fe882b0ffa) (w 0x37d40a9413980e6 0x176a144c073138a 0x17ea069c41f01a6 0x257c1abc41f142e)) (q (w 0xc6c1848458871f 0x13cc31a84b9068e 0x19c42fd860b09e2 0xe3c30f87ed0f12) (w 0x37944af8df1083e 0xa26039828900ca 0x10426e800f01e5 0x1e603f807906fa)))))))) (q (q (q (q (q (q (w 0x37d40f9861f0871 0xa4c00f41f38952 0x31240a881f300f2 0x37c46f2890707d6) (w 0x14ca00fc28900e6 0x25a401c41f38d36 0x7c03984748527 0x35c045858e8613)) (q (w 0x12a403c818b13a6 0x22ec0a883eb072a 0x62e1bc80370fea 0x62c0358e5503b9) (w 0xa2409c807318ca 0xea445a4139803e 0xb2c63182848317 0xfac254803903bb))) (q (q (w 0x77414e82928073 0x4e40c5803900d6 0xc2400f828900e6 0x4e604585908073) (w 0x7c01c80590a55 0x263c0e7401f80e6 0x1cc00f87fd1056 0xe60d18d40803f)) (q (w 0x34a039caef0501 0x16ec29540d38b76 0x34e0f480d28317 0x1f9a0e7c1250241) (w 0x271403d41dd8d22 0xb2c4948eac83d3 0x1ec73b8647188a 0xa2628481528503)))) (q (q (q (w 0x5ca140c2810bfa 0x18641f581090596 0x31606288168527 0xc6406b80e71a29) (w 0x8c58c8d930306 0x7ca073c7f910a6 0x17a42c983e30b5a 0x91c2d9871683e7)) (q (w 0x14b20fbc23303ee 0x7dc34d83b303e6 0x38c45a87b7113e 0xb0c16388c3061e) (w 0x230c18783010ff2 0x39c03580e31a66 0x205445a87f90376 0xa0403d867108b6))) (q (q (w 0x184c40b40e7803e 0x1ec33881eb18c2 0x1fca0fbc0e70502 0x29bc097429d89b2) (w 0xa4c03582cb0ff6 0x116c14080e703ee 0xa4419d87fa825f 0xa4c035812f095e)) (q (w 0x19c422d80e703ee 0x22ea073c28100f6 0x1b92097c8b50b6e 0xa74017c5b7005e) (w 0x1ac36c812f0596 0x318c341877513aa 0x8c22d807b01ce 0x12da073c01f0502))))) (q (q (q (q (w 0x3b4553412f8b6e 0x20bc01181730632 0xb1429440ed8bfa 0xe941fa87590626) (w 0x44c26c87990c16 0x102c2f24173895e 0x95c10984ed040e 0x5a40ef805b08ae)) (q (w 0x13bc18e814f0746 0xc1c18a82c50a5a 0x38c257881b0046 0x5cc3a580c30256) (w 0x2962061c7911046 0x296a0fbc60504f6 0x141c20984ed0712 0x2a9a103c381079e))) (q (q (w 0x4ac10385fd0186 0x208c41781730e96 0x355440d87e10f22 0x3b4035883103ee) (w 0x1ec0dd86d9128a 0x8c22d87e104f6 0x20bc3fe801f0502 0x20aa061c0e71052)) (q (w 0x20bc41480c3025e 0x7e00f81fb01ce 0x1b0c299844d0925 0x140427e818d0d36) (w 0x9d40a382c703c2 0xd7c35682f504f2 0x30e0718113061a 0x322073c07f0935)))) (q (q (q (w 0x1fca076cc650596 0xebc3f8412f8aae 0x5ce0718e02828f 0x47c036887f0d31) (w 0x7866be8146831b 0x11da0fbc81f02a5 0x7c7254213803e 0x391c10942578426)) (q (w 0x7840f24275803e 0x95c13a8213003e 0x145c1fc876483c3 0x39b4142421389ea) (w 0x7c0f0861b0ffa 0x63558000803f 0x7861f982db0c9d 0xb8c6b484e71b55))) (q (q (w 0x5dc26481e1080e 0x5441078bf10002 0xed212bc01f0af6 0x9d66d282c1020a) (w 0x2d4c13a84e71491 0x7c13b82570af6 0x9dc12b841b180e 0xfcc08c864e84af)) (q (w 0x2bb41358233080e 0x7c13b857b041e 0xcac133411984ae 0x46421d85f90c9e) (w 0x15ec5bd827704ae 0xfbc0a94119803e 0x99e083810884af 0x1f7a135c33f0a59)))))) (q (q (q (q (q (w 0x369c4014275820e 0xa064ac818a84f3 0x107c45e82b102a5 0x47c1584293823e) (w 0x9e4149815310d6 0x1002149ccb31626 0x12a460c82f117a2 0x62a14ec5170c16)) (q (w 0x21ac28b829d12ce 0xa761498517117a 0xc3c01985d5097d 0x17a427f84fb16e2) (w 0x18bc0c588850b52 0x201c443887f003e 0x221c14087eb091a 0xa4c14e885b111a))) (q (q (w 0xec2f240338232 0x62e64681528233 0x2d5a140c92302a5 0xa1456c89e30132) (w 0xce01982810316 0x76419786150945 0x72c3fd4099846a 0x7c08381cb8212)) (q (w 0x132407941d984ea 0x3400b89811d0a 0xcc0ec80a084eb 0x94612880d283b3) (w 0x128c1ea816901e5 0xa061ac81df089e 0xa041c08dd30c01 0x16046c987f30ad2)))) (q (q (q (w 0x1bf465c803708b6 0x1fec3fa8cb304a2 0x1f9c3ef87890212 0x153c0ec80330c5e) (w 0x41c0a8801f04ea 0x1eac4f287ba83b3 0x17aa0bec17d0302 0x60601980a103b2)) (q (w 0x604019c1fb0065 0x128422f80f283b3 0x8a42fd4251894a 0xe240b582508503) (w 0x9460a8827d080a 0x9440338b1b155d 0x5441e08bbd0502 0xa046928b1280cf))) (q (q (w 0x94033816d0452 0x30cc5de402587fe 0x19e1e0827d0102 0x19c0b68151169d) (w 0x9401b806f0e86 0xc540c6402580e2 0x1d0c17b853100fa 0x5ec15b81ab034a)) (q (w 0x1c403781e30692 0x14743cb8b1280cf 0xdc28e89530682 0x1c42a7808100ce) (w 0xa62012c0250952 0x1094214852d1b7e 0x21ac432851709ea 0x18bc012885b10ba))))) (q (q (q (w 0x9e42f4402580e2 0x351c5088263076a 0x71437f8b9f0e56 0x205c40384f51006) (w 0x19c012815280cf 0xd5c6fa402583e2 0x942da861f12be 0x12a4000402582a6)) (q (w 0x55c3cb841b1966 0x19e0a887eb0ff6 0x3494037c4f51bd5 0x1f9c3f58067014e) (w 0x1f7c14280250fbe 0x19e0838025804a 0x10842bd86310df9 0x1f63f3841b1966))) (w 0x13dc3a3816d06a5 0x1fac1a5807d0bf6 0x12c02500ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9187564043225643221106),(2,1841990940500246534),(5,69823362131476081516896302),(8,98967590600843),(10,98967590600851),(12,118210050646062),(14,2454463746116298256393563432730634),(15,136352328269855),(17,14698537099),(18,69823509791008610797338655),(19,9187041549244286115899),(20,1116998271307841566),(23,72543629783103033427484779),(25,62266764097609917201391647),(26,2332739577933814432211241909231662),(27,1425454),(28,752148970285228063),(29,1941675),(31,8892123343590794133560),(32,1040449725315358862),(34,571994493295375012531790077977),(35,69823399047483876339875895),(37,14362239086),(38,8892398124748231794858),(39,1121528813870080169),(40,936862535705043083),(41,788217353950683191),(42,66497856833785376934101137),(44,131956025974874),(46,7718420583),(48,131952066846832),(49,15436832887),(50,16107815030),(52,16108011638),(53,14362820694),(54,14351832620417824284678),(55,136347428560987),(56,132499137585207),(57,66524816039984),(58,126456320417847),(59,616566985941803188153041789019),(60,571994192540046989974786261137),(61,16643940462),(62,9187518993483929624630),(64,16711688298),(65,13825441910),(67,75264524642109967228846195),(71,517972787127312463),(74,9187564043225642967215),(75,360331405596942367),(76,5050916748231600545349192463335539),(78,1035947771666677840),(79,66196695470210570413162650),(80,15436832878),(83,1581162),(84,36225803781355590642779247844702748697),(85,1040445326933483655),(91,118761685672083),(92,131956093378672),(96,9150512885651294593079),(97,1315899153253075620729065250325596237035986973),(98,56219515255634079263686714),(100,1116994970223296625),(102,73752592536779443454320793),(103,616566985868119811142307676275),(104,66498779238556251163148428),(105,297139765346386990395373781026),(106,4464630038074881409079),(109,117658348617751),(115,69823546711526053099462801),(118,614090802119112952811155300407),(122,117658348617879),(123,8892199940522480312476),(124,98968060395688),(125,136352328269930),(127,6494019613304059453468),(128,981890282352754776),(129,16644751470),(130,11878801464),(131,7718420535),(132,14563565622),(135,13825392687),(140,132505111232683),(142,131951865225244),(144,66524816048183),(145,788217356501565579),(146,105565599793213),(147,37782990628574276027105297),(151,15436005430),(152,707150362641645626),(154,562985691509088281),(156,8855369496720516964464),(160,69823546544845580772237337),(161,9150517408498885935224),(162,296752478662438842578157411478330805526550),(163,15435948086),(164,68727060275217),(165,72542411928684700870565913),(166,117657945956491),(169,966766),(170,9187564043225106227375),(171,119857371283510),(172,9187514494833447551090),(177,4422102624257213091369524367876211),(184,1116995523670302840),(185,4464643538428000395295),(186,62567150558339083581136918),(190,925731),(191,1080944732324888602),(192,62266764097610466957205535),(193,873790146729820294),(194,131956831338555),(195,62569069307998211073687698),(196,124804368777350),(197,126456320344122),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(203,105560700477504),(204,4353823444802960932895),(206,74958714018891022446747679),(207,869281600038428811),(208,65893319875755051472846870),(211,255045873156951779398740230154),(212,132503030833198),(214,15570853990),(215,1085494515534733454),(216,563014831788744783),(217,10847144907794660253702),(218,4464630029828477083679),(219,136352528785488),(221,11677851755),(222,102815948431406),(223,684615317443764272),(225,69520097604860550063407238),(226,6174662673),(227,4612231004014441365535),(228,869298094323687600),(229,75264524642048934333079606),(230,4243043903368260214809),(231,7084387479605186404407),(234,136353804157017),(235,1777756),(236,7600923351758754291743),(238,131955220668470),(239,116561924391106),(240,1121523862712033394),(242,136354877866095),(243,1121523314097201198),(244,136355549659251),(245,9150625505885796638778),(248,117660227321911),(249,20771357899582717677696830400331317282),(250,102266125508746),(251,1080990367291981888),(252,1040427732599824519),(253,1794162),(255,716158662817660982),(256,65892213116161468580413471),(257,4340945733631358471150140641697871),(258,9150566958536456036439),(259,40047435733292931257496566101455593503),(260,14563901494),(263,1121528813870252205),(264,1080969474289352734),(265,7637591626388425105439),(268,37782879758955350617096239),(269,4058549434985549742094),(270,977399330331181209),(271,927828392778031134),(276,14631010397),(278,96768432914478),(282,1121528813870227632),(284,337596333789352299861293688515151094308895),(285,136347428249630),(287,972895731106128019),(290,69822624230189585816412306),(292,1012672735236718578388376649762),(293,508967236334567438),(294,864770300876505137),(295,75264524642109966758838415),(298,842269349196734606),(299,810742502201909358),(300,65893541421349664530595895),(304,132503030603822),(307,14563565678),(308,977397681265098894),(309,1747451637108768840),(310,7919722575),(314,136903627661470),(315,14631256179),(319,9150449835259665588283),(322,7919747131),(323,9150670555626436157592),(324,113262583529536),(325,98968060182643),(326,571996610391686217032166097030),(327,614080523629902323574029008952),(328,563016478237351992),(330,68725382848541),(331,113260301828126),(332,2535598340524258100406781188079688),(339,132498533605431),(346,9187523502581048737944),(348,477898054357111743575000277018),(349,75264524642109966758977711),(350,531455546046595094),(351,531454995955236886),(358,914281307998478367),(360,8855477601807164031120),(361,65893319875755051472863254),(362,1085462629361762350),(363,8892199941622327533721),(366,596756922334672851566291452057),(367,37783027522077269000945690),(371,1040450275071443030),(372,9187564032779678744770),(374,1040445325859299417),(377,1085489020795371696),(378,32989308600346),(379,32438948806682),(383,968382784086392978),(384,4362567728),(389,1121528812326428718),(396,8523382168583599734931),(397,4362567736),(406,574474001627531454080950394902),(407,1121515618656944322),(408,1080969476168613942),(409,4612203982416341590047),(410,136346824269854),(411,75264524642054433703206971),(412,1712220),(414,35738154827807),(417,8892168399927495811102),(418,15435980910),(421,1116994969887686710),(422,41210489964522357731604262963634429974),(423,571990866923744539916821340216),(424,481935193209790493),(426,8523364152535621886146),(428,995415927595483293),(429,1121515617918664857),(431,292766414727798813),(432,8523391175782854901954),(433,65894464010804413272228039),(434,8043748798918967836787),(435,62266837758503016538882063),(438,968387731083485319),(439,126456320344119),(440,9150666042125700505687),(441,837760799686606894),(447,1085484072456282306),(449,9187564043225642999922),(450,121510599155912),(451,810744701695393960),(453,869298644482121896),(454,12027736550504451858438),(462,7121294495597609738408),(463,8117553798961654112403),(464,8486466158589753508040),(469,614090803078469767427206799447),(473,123315045818190341060878358),(474,9187564043225575850098),(475,136353803886646),(476,3651259630811455218102576257654844),(477,1080983221607956624),(478,98967590625448),(479,131957033476281),(480,131955220938833),(481,8892371093803075444872),(483,563016481593057340),(486,517963990832963654),(489,1085460979356147758),(490,8117553794013985955987),(491,119860459298954),(494,8892393607397393309752),(499,113813212414094),(501,127008090284239),(504,1085493966584275117),(507,1824012830304206920),(510,136903225057395),(511,972895729495695495),(513,495439944778072078),(515,9187564043223227007144),(518,981847946524483638),(519,5313225305311360237616),(526,1080966172600033338),(529,1121498023584948377),(536,8080606254972510920768),(537,1099002567986659442),(538,132505044328590),(545,131956831281206),(548,12470404365078758055954),(549,9187347845152077373612),(552,113809185431598),(554,120410819158130),(556,1837523629186318408),(557,1859699),(560,981902380739747955),(561,6973711529761297465501),(562,954878033860771985),(563,98967590600871),(564,981902380672106611),(569,977368538300244023),(570,131953878548538),(571,16644882542),(572,247613398103517349159771635746),(574,995415378779332723),(575,8523413693781327339694),(576,1769969634775760968),(577,1085466478256726191),(578,64986219916900675764797586),(579,1085460978416574510),(580,9150566962938932068410),(583,4612181464420016676895),(584,16107143279),(585,531473140380483606),(586,531473140380385302),(587,1080977170736586806),(589,69823546711526053099217038),(590,75264524642107217510154355),(591,8523413693780991525032),(597,16107094070),(601,7651278938),(603,8121114734),(605,9187564043217320550460),(607,297135835857889432578000748568),(609,136347361517656),(610,9187460451637516640371),(614,8523364149784896331926),(615,14563532854),(619,9187564012986053222534),(621,69823804902845401987997718),(623,134702188085363),(624,1121528813870399654),(625,75264192533101615365374007),(626,869290945953611806),(628,72544072590571531473723507),(629,544983387358937113),(644,113262583472192),(645,14832844956),(647,134705409843314),(648,6107562013),(649,119304461451351),(650,1824026575273435208),(651,68725584298015),(652,517964540790104138),(653,75264155635160452699799694),(654,720976),(655,9150449817115441979446),(656,4058639521273291726862),(657,69823399115038421580767366),(659,8892371099301170503857),(662,753752),(667,62566154326069963429208095),(668,222109000056931),(670,41210489744147269668117054142210859039),(671,72543592641904260642701399),(672,8389574766),(673,8892226956622619312267),(675,15436726390),(676,9187518998432672481474),(677,72543592921147778706309207),(678,7718420567),(682,7919722543),(684,127008760782983),(685,32989308665898),(686,616564264862611905650470617239),(687,986374640459890742),(693,9187564043225576104130),(699,545000433883349080),(700,4058765613814977445902),(702,1532018),(703,7651147830),(704,1121523315976626377),(705,8892199941068812935214),(707,131951999500318),(709,1117020816129196200),(710,7919771755),(715,571996912696964135681015406706),(720,62265509565910860868739206),(721,981886983817388059),(722,508966136822898705),(725,981898531509198990),(738,66528238821432),(743,4612194986214350618673),(745,65894058092325958830260255),(747,391843407506751510),(748,69823509831548701609443443),(750,15436005423),(756,753744),(757,117660227362926),(761,4353954082180255375410),(763,136355884990579),(764,136905641074802),(765,6174670879),(767,35737886392351),(768,1121523865061326963),(772,35667554821614120716255263),(773,5906235423),(774,8043753311868605218931),(776,9187564043225643262066),(777,4612231018861204013112),(787,119856968687696),(788,1080950779437309975),(790,117572463712091412198244406),(792,1085495067505336465),(795,132506722107595),(796,544999332425162777),(799,9187519000082476769395),(800,545000433883217976),(803,113262180819002),(811,1121523313761656947),(813,4685796232327512740683547532599351),(815,569518312424582741827056156806),(822,596756620066319953411897024646),(827,562982392370028573),(830,981898531508961418),(833,74962256293718162583183475),(835,8043492048106313932870),(836,68727597629469),(837,66524816007216),(838,1121528813869990059),(839,508966136822898735),(844,14315123789751604543522),(845,15089887040847405711394),(849,563009333223710749),(855,3186983),(856,14905428604010761609222),(857,8892371099300633370793),(858,8892267506061763010702),(860,1753174),(861,698121168188039223),(869,8043748803866770071667),(870,3187027),(872,711649014735487006),(873,64878769872943),(874,1035908187906162790),(875,16643973235),(876,1040455772629491847),(877,103915862507635),(879,8892118864732729049230),(882,1080944184179867760),(884,702641815480746012),(886,80273610948714),(893,9187564043225643245683),(899,126457662529583),(906,66497856869814173953056908),(912,13893132430),(915,1810520),(925,35738087784477),(926,5839126553),(939,1121523863517569138),(940,8120926295),(947,1044962121035858055),(954,131953878491194),(965,80273610948662),(967,837749804301860922),(969,972895730300936330),(971,8389353560),(972,396364600662482975),(974,927821796849270862),(975,16108011631),(976,113260167823448),(978,517964540790104090),(980,72846488427326089177825432),(982,981897978934591576),(984,8389353552),(986,116010557792371),(990,98967590600828),(992,594281647309348241084620341390),(994,1040449725315375251),(998,9150566931048664883227),(999,1121523315976560841),(1000,1117005964735357015),(1002,9187564043224099520687),(1005,9187518993482789290065),(1042,1117012560395837527),(1043,9187564043226314039467),(1079,131951596789784),(1081,15436791927),(1092,102262501130294),(1102,1712216),(1120,508967786962714673),(1122,8855432564711244300430),(1123,1080969473349263407),(1128,1117019161626460249),(1129,7584055375),(1130,1117024659184681049),(1133,9150670557827942441133),(1137,15436726383),(1138,972895730972352647),(1141,121510666264714),(1145,544997681681326127),(1146,1080983767806247005),(1153,131956831281259),(1154,842269348727054478),(1156,15436030071),(1157,16644882551),(1166,968383331963191431),(1168,119860592762970),(1171,8043712753078981705863),(1173,1121528814205984944),(1175,1121523864993988761),(1176,119859653050432),(1177,716150961068228654),(1179,4612203982418153283610),(1182,68727060783121),(1183,968388282986913931),(1187,1040449725382910154),(1191,981890280272363584),(1194,7600896314770914394139),(1200,117660630048832),(1204,136353803870262),(1207,932341891634380959),(1213,842260551895662682),(1216,14430003350),(1219,7084234334675854352448),(1221,932341340804694166),(1224,1085473625686343855),(1225,1121524407836917814),(1229,1116978473857392668),(1233,851282595967000742),(1234,131951999442974),(1235,113260301770782),(1239,864793938631483456),(1241,85769021038653),(1243,941365585442832528),(1249,932347939015483531),(1250,16107815023),(1256,132505715417264),(1257,8855414550312466382990),(1258,16107552879),(1261,6936818043812565958807),(1263,1040445877024571527),(1275,7158129430352400441490),(1287,1116979576859156510),(1289,1116998267818156087),(1293,68725584248858),(1294,391858252256043039),(1298,563012083009675324),(1299,6936818043812565958802),(1300,6973711525362110013470),(1304,8560329705974532849870),(1309,1116976274834137143),(1312,864790096045736000),(1317,563012083009462301),(1318,1116998271307816990),(1319,132506721845420),(1321,1085473625619234989),(1327,873796744135131270),(1335,14026743895),(1342,113812541137055),(1343,103915594293390),(1351,614084151772451754113384202270),(1354,127008760971335),(1356,282280555275775397087943393298),(1357,1085473625216540847),(1361,1080943079768596527),(1363,136352327991353),(1364,932336942758183047),(1370,1040449725315760270),(1371,932341891634348167),(1376,8080606258271045804187),(1377,936862535503962271),(1383,1080969475833340048),(1386,119310837670039),(1389,4611978784842115702810),(1397,563012083009732682),(1398,1121528813870252208),(1399,68723839295536),(1401,981897978933854239),(1410,1040449725517127830),(1415,481935193209561105),(1418,1040428282691182727),(1419,58337164568266199873568790),(1420,1040455773166624934),(1422,1040455770549117063),(1424,50033282474013),(1426,36574359866792833389576223),(1427,1044962120163614886),(1430,4612095881731566354463),(1443,50583642456138),(1445,9187564043225576104141),(1446,680108420758126662),(1449,1121530463808970968),(1453,8043712770123626700938),(1456,1121530461929537689),(1458,562999986703556637),(1459,1049465168827113642),(1466,4353683833214512390166),(1467,6174736449),(1469,136905372786883),(1471,50583642456090),(1477,132506722107596),(1479,136349643120727),(1480,1044962122311327951),(1483,1040455770481967273),(1484,981886983818403975),(1487,14563647579),(1489,86869405491230),(1491,8855301948774225674270),(1496,837765749099683982),(1497,8892375593004656107687),(1498,1085481873164476589),(1503,1121528813870399686),(1507,118211594018951),(1509,1121523865262686420),(1510,972895731106177177),(1511,35737819283481),(1522,1040450275608019079),(1530,869297544769167533),(1532,563012083009781839),(1535,126458199400534),(1536,47757883100083163761082398),(1541,927828394523099279),(1542,136904768463029),(1543,8523413693780991524998),(1551,8389263389),(1555,563016481592795165),(1558,111611974123661),(1561,4612194984014454841361),(1565,981886976972283931),(1568,119857371389982),(1570,13825335350),(1571,1121523315976298665),(1574,68727597654041),(1582,98967590600758),(1584,1116998273186873401),(1585,16107036726),(1588,136353804386393),(1590,1085463729074946190),(1592,986375739837407374),(1594,932356186829086859),(1596,1035924132972314758),(1598,936862535235526815),(1600,8080547694432385982598),(1601,842260551895662646),(1602,869298643206905910),(1606,126456320417850),(1607,1067455378080784550),(1612,963883580156223566),(1613,927827290380312637),(1620,136905372336297),(1624,8855301933380122583070),(1629,927828388281180175),(1633,119311374590104),(1636,563013731270271036),(1646,15637995687),(1647,869282146840879158),(1648,66195846802871445708161179),(1652,8523413690482456576143),(1653,569518312424582741825109966982),(1659,14497112150),(1668,1116961434917298230),(1675,98967590600810),(1678,15435948079),(1680,9187564043226314031272),(1690,102258205646891),(1691,529901811987425069342819254419),(1692,3947868970543292342289),(1696,391843957598109727),(1698,7932973744041330139274),(1699,1121523315305357481),(1704,13825335343),(1706,391843957598208031),(1710,986402681496264843),(1713,1121528813870096557),(1716,1121530463808970936),(1718,68723839295544),(1726,563016478237351991),(1727,58639802126322834567553158),(1728,62128514523165),(1734,113259899117592),(1737,1040455773166362759),(1738,7600900817820719300686),(1741,1080977173152145472),(1746,1121528813870317752),(1749,75264524642109967228846280),(1750,409872651033993247),(1763,1080962878159519856),(1765,14630600797),(1766,7158178969948368552070),(1771,111608819572762),(1774,15436013683),(1776,8486484172436359430303),(1778,136354072551514),(1784,136351925067834),(1788,981883686357368922),(1789,1117005967486820430),(1790,9150566947541339070491),(1794,136349911810141),(1797,131951865233501),(1799,58034896418086111723847830),(1803,68727060783183),(1806,72846304009446391815987376),(1814,8120885328),(1815,66499000698579723998519450),(1817,132506654875817),(1818,72845824349060080711811248),(1820,1080981568514555993),(1821,4464503914743111925791),(1827,15436054639),(1829,126456320352314),(1830,126454307086364),(1831,126458467835994),(1832,981863891188031569),(1836,1117012562409136157),(1840,4612194984015260295227),(1842,7637740263871517638790),(1846,126456723005504),(1848,1035908187906162799),(1851,136353267253359),(1853,126454441304094),(1856,1859771),(1864,8389328925),(1865,562999986166915101),(1866,1085497266461343889),(1868,1121528813870399662),(1870,1035941726299480203),(1873,8043712773423704948874),(1874,6862837375893064073265),(1875,4243142982560129671193),(1877,932332544376094855),(1878,13825441903),(1879,9150287690829337698363),(1881,75264524637588223780389039),(1882,8892267494516890919078),(1890,4612167953620597694493),(1891,1035924683063902376),(1903,1121502422705283248),(1908,1085494515534741673),(1909,1040445325121503367),(1910,8855279414832968810608),(1915,8855419042361449373723),(1923,4353724365611158724633),(1928,105561036013615),(1935,927810250299105334),(1937,136904701403248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577883 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c252844f06a9 0x41c0fd802480cf 0x264a0c6c34b02f7 0x2f2c3fd856f17f2) (w 0x19c1c0854f0fe6 0x17ea0d2c7e70fca 0xfb40a741ab8a06 0x2bc1cf83d504a3)) (q (w 0x32141ac819f0f16 0x16040d587470abe 0x54422d83ff0ff6 0x4246a3807d0fca) (w 0xe3400d80f2833f 0x12fc22e86c901fa 0xe9c1ef84a10902 0x11bc04b84030712))) (q (q (w 0xdc65d85e90a3a 0x54424681a5033e 0x1fb43f380250a9e 0x63403e862f0212) (w 0x940fd85eb02f6 0x960c4828c8037 0x17aa03ec7210a35 0x41c04bc10907d6)) (q (w 0x1bc29640fd8036 0xa14037c3eb0952 0x6c08181fb0fd6 0x2d820bdc7df01fa) (w 0x3f40fd418d8bf2 0x1f7c24787fa833f 0x6960cf87eb00d6 0x182c316842904d5)))) (q (q (q (w 0x1fac5a582850fea 0xfac0fd85490952 0x5ec31781a5091a 0x153c3f287ed0fbe) (w 0x37920bdc0fd0036 0x67c081815300de 0x7c40bd406f8036 0x2bac28a85388207)) (q (w 0x21fc443888d0852 0x2a64052802482f7 0x22f42208429178e 0x1e5c2788dad1146) (w 0xf14021808102f6 0x1474296841b128e 0x12340cf80fd0a9e 0x2d2c1ed83eb0952))) (q (q (w 0x1bc13a854907ce 0x6c081839502a2 0x201c3cb88168087 0x40c1f584a90086) (w 0x1fea00dc01b033e 0x179c2b785771a12 0x6ec12f851d0836 0x6c33887f318c6)) (q (w 0x1ad2021c9690ff2 0x318c0dd825f14de 0xfdc358406f8fe6 0x11141d2802107c2) (w 0x130c24a851d0a5a 0x268c4c840a58926 0x6ec052837104be 0x1ac33880a70b86))))) (q (q (q (q (w 0xb0430481c10346 0x6c338854f1aaa 0x10c13d806b01c6 0x3f60d186088087) (w 0x15da021c04303f5 0x68c2b782bf0bda 0x38b420d8eb50bce 0x19c425780e30926)) (q (w 0x1dd412f87df0207 0x1ac00d880f0376 0x10e021881503f6 0x8c18c89810049) (w 0x9ec0628814804b 0x364c01280d7057e 0x68c2b781d1093e 0x19c422d8b191722))) (q (q (w 0x10c1f584cf0952 0x39da012c1fb0036 0x354401b825f0206 0x9400d89c5188a) (w 0x18240e080a48087 0x29613d80e316ea 0x2712021c04300d5 0x200a062c01b004a)) (q (w 0x8740334103883a 0x309c0b5875082f7 0x21a406c872d10d6 0x354401b419f8fce) (w 0x940d5c01b034b 0x1cb40b589548383 0x70412f8045162e 0x3140a881fb033e)))) (q (q (q (w 0x11601288690fce 0x11643ce80310009 0x2f9425183db08ba 0x35c06f80e102f6) (w 0x163cd883510ba 0x97c0b58955162d 0x12e425a80050382 0x21a402284a91bf6)) (q (w 0x940fd80430fce 0x29a002c0c502a2 0x1440140318b82 0x1600d80250062) (w 0x9644381b51175 0x29441284af0471 0x318c01285b70b7a 0xeea012c67100d6))) (q (q (w 0xfac55a894700fe 0x9422d86828063 0x1dd4002801b0a9e 0xdc43cb40258036) (w 0x1403580590922 0x5fc09c40438036 0x47c2db89d3008b 0x275402c80a700f2)) (q (w 0x54402183eb072a 0x1dd401280050036 0x14dc3f540258036 0x10e03587df12d2) (w 0x5ac39882cf0341 0x37f42d1811f095e 0x296071825f162e 0x294062c1bb014d)))))) (q (q (q (q (q (w 0x6c00280250086 0x7ac16940a580d6 0x1ac02180e3014a 0x227470e4043800a) (w 0x12a422d8527014b 0xb7426940df87d6 0x2c144c0847b06fe 0x37a0bdc3eb13a2)) (q (w 0x10e0218025000a 0x1faa06fc0c50035 0x67e002817f876e 0xe2420d8e350821) (w 0x97c00287990c16 0x3aba06fc02501be 0x2e3c0ea853d02d6 0x29c06f8825095e))) (q (q (w 0x37e0358005033e 0x5ac39281450151 0x1f7c0f5848901c6 0x1ac06f8815100e) (w 0x1400d867102a2 0x97c05240438086 0x10c1f584a9018a 0x96002801b004a)) (q (w 0xb7a021cc4d0e59 0x5ac3a880a5862e 0x47c2e084f50086 0x39dc32380a71d5a) (w 0x1400d80251242 0x20436c802e800b 0x1400d89d508b6 0x9dc00d89c50046)))) (q (q (q (w 0x116c15d8e98804b 0x10e5bd856a805f 0x2a6002802f0049 0x26c2d040c58356) (w 0x21c6c9832f00ce 0x116c11a868d18da 0x97c0aa82e10896 0x2dec0a880c50faa)) (q (w 0x9dc0548005004a 0x19e4ea801a804b 0x2042db80450425 0x1dd40fd8059023e) (w 0x9400280670922 0x11600d89c50036 0x55a033c1bb0101 0x24ac20d8c8f0072))) (q (q (w 0x97c0aa81fb0582 0x10c03580670faa 0x114012801b02a2 0x145c4904039800a) (w 0x5540fd841b1d5a 0x940228039034a 0xd12002c01b000a 0x1e7c050401b8f3e)) (q (w 0x140c24025800a 0x109414c87968073 0x13d42d481570852 0x1fb405381510ff6) (w 0x188401287eb0fea 0x1401c89090fe2 0x17c42368448804b 0xdbc01240398bea))))) (q (q (q (q (w 0xd12012c0050f3e 0x141b74045800a 0xb0475981e480cf 0x1e9c4478b75003a) (w 0x9ec6ee80d9000a 0x39340b587350236 0x1142df80050226 0x97c15c8025014e)) (q (w 0x4bc0028ddd004a 0x13200ec0051bba 0x106c2f285e70076 0x19c2df81fb013a) (w 0x97c053800502a2 0x178a022c01d004a 0x1fec76380770076 0x1fac0a9890b1952))) (q (q (w 0x74022814703f6 0x76012825f000a 0x1160a3805d0fe1 0x13621b807f0d69) (w 0x30ea02ec1bb00cd 0x1740dd80050142 0x109c215847880cf 0x8dc11e846b0622)) (q (w 0x1e5c5bf82f50f62 0xdc0f186fd1a72 0x1de27a87890fda 0x32ec21b8dd70829) (w 0xf2c0d3407f80be 0xbdc50d8579015a 0x2dfc17a81fd0622 0x13d403b807f0436)))) (q (q (q (w 0x54c03187eb0ff6 0x1743f887ed00ce 0x7401b81bb03c6 0x940028151014e) (w 0x74725818a803b 0x110c0a94005800a 0x964c88036803b 0x1e1202ec8e306dd)) (q (w 0x1ddc37b877f127a 0x42431182e680cf 0x54c03181fb00ef 0x37ec060828e80ff) (w 0x2c52040c62510d2 0x117411f409d84be 0x2a670b87ea8143 0x2b625483eb11a1))) (q (q (w 0x1a8a060c4c500f9 0x142c340c58a06 0x2b0c01b40d98c4a 0x44e36c86e481bf) (w 0x2354341853f00d5 0x3042a5806a8237 0x18408980230236 0x275448185b7011a)) (q (w 0x16a406240c188b6 0x29c06081068237 0x1472060c0d902ca 0x30403240d998d2) (w 0x46c3bf40c18c4a 0x5b40fd80668237 0x1dac3c2811b0e82 0x30cc3a84067800a))))))) (q (q (q (q (q (q (w 0x11cc02983eb006e 0x1ac3a487630dea 0x52437f411b8c56 0x7ec4464145902e) (w 0xf0460f886b1b02 0x46c0a2847307d6 0x5840a9862b00d6 0x29c1b7806702ce)) (q (w 0x714432411b8182 0x1c4c705847307d6 0x18ac035811b1022 0x19c0b3816102a6) (w 0x19e05380c106de 0x47408b80a50921 0x7ec0b0805911ea 0x19c2db89a50eea))) (q (q (w 0x19e05380c1000a 0xdc052c08d0dbd 0x1e841018c988183 0x1d473d81528237) (w 0x97c4b74145800a 0x97c04686b48293 0x3dc21a858a82a3 0x55e12f808d050e)) (q (w 0x2aa40168ac11731 0x2940a4815709ae 0x5841b781bb04be 0x29c033814502ca) (w 0x3dc763405d80ba 0x76c0f1803704be 0x2b60568c68814b 0x3de03380050685)))) (q (q (q (w 0x1dda0a2ce910e81 0x5ac38e8c4d0282 0x1e143c182ed028a 0x29c07b81bb00ba) (w 0xb843134141800a 0x1f540fd806b0836 0x504017804302aa 0x17405380f70376)) (q (w 0x1dac038829700ce 0x101a017c067000a 0x1ac3ab83b504ca 0x15ec0a9862b0c4a) (w 0x19c7198005066a 0x106c06c40f780ba 0x5240a885230d1a 0x6ec04e825f02ca))) (q (q (w 0x19c01780a701ee 0x1a2473b40d980ba 0x307a0a0cead1bf6 0x3ab43a881410fb6) (w 0x17040dd825f01b2 0x5940b3816101ee 0x19c053805d005e 0x17612e8036805f)) (q (w 0xda033c08b006d 0x854049408b8372 0x36611580368127 0xda07bc22f006d) (w 0x97c01b414184b6 0x5461188036828b 0xda0aac1ef006d 0x89401b4157844e))))) (q (q (q (q (w 0x216042803682db 0xda046c08d006d 0x88401b41858446 0x67e12980368317) (w 0xda0d0c21504dd 0x8544ea41a59386 0x6ae53f8036834f 0xda0dac245006d)) (q (w 0x24fc01b41b998f2 0x7061b680368377 0xda0e2cb5b006d 0x85460741d591b6) (w 0x7be53e803683c7 0xda0f8c905006d 0xe1c01b41fd93ee 0x84e5fa80368407))) (q (q (w 0xda10dc98b006d 0x19b401b422198fa 0x8961ce80368447 0xda113c2151a41) (w 0x2a6c01b422b99c2 0x8c612a8036845f 0x3a6211acc75006d 0x383c01b4237842a)) (q (w 0x8f66bf80368473 0xda11fcc47006d 0x2d9c01b42459b26 0x956225803684a7) (w 0xda12dc463006d 0x3b1c01b425d85ae 0x98e774803684bf 0x11fa132ceeb006d)))) (q (q (q (w 0x10c401b426b842a 0x61e0c3803684df 0xda13ac483006d 0x85424f4279972e) (w 0x9f63598036842b 0xda140c38b006d 0x14c01b4285963a 0xa1e6f0803680a7)) (q (w 0xda146ce9d006d 0x5c401b428f956e 0x50e0a1803682e3 0xda149cdcd006d) (w 0x25401b4299890a 0xa762668036812b 0xda158c6d9006d 0xfc401b42b78cb6))) (q (q (w 0xaee41380368573 0xda023c047006d 0x399401b41f983f2 0x48e0918036858b) (w 0xda167cbb1006d 0x148c01b42d789ca 0x6be0d7803685bb 0xda170c543006d)) (q (w 0x70c01b40cf819e 0x13602680368387 0xda09cc139006d 0x1e401b41498292) (w 0x44e089803680f3 0xda018c031006d 0x27401b40ab8156 0xde0738036813b)))))) (q (q (q (q (q (w 0x1fa073c02f0fe5 0x337c60f407f805e 0xbd2171c1610e8e 0x1d1c08b8317014a) (w 0x1fec17187f502c2 0x1f7c002876901ce 0xfac35c40a5805e 0x29474884a90962)) (q (w 0x1d1c3fd807f0fd6 0x1da40b2872302c2 0x1fe203fc02f000a 0x27435c84d700de) (w 0x24cc0608149028a 0x318c0a385c307d6 0x5841fd807f099e 0xbc002876902ca))) (q (q (w 0x89c067406f81ce 0x38cc22d82090dae 0x150424b806303f6 0x1bc62281610ff6) (w 0xbc002876902ce 0x18c1a887ea80c7 0x1d1c073806f0fce 0xbc3ef876902c2)) (q (w 0x68c2eb4005800a 0x18e5268d6c805f 0x1be002807503ed 0x1fe165873b0ec5) (w 0x37439e81750eb1 0x2dda04ec15d0e7e 0xb2475340a58952 0x3762e78aee8183)))) (q (q (q (w 0x1e5a073ce390f2d 0x261a013c4f5004e 0x1320a4c74b02ba 0xd4577404d84c2) (w 0x5d6137876c806b 0x1e92091c14d0245 0x28720fbc88b0f9a 0x12a43434209888e)) (q (w 0x1a3c40142278ca6 0x15241b5803084df 0xb8e1e681008063 0xcda173c005174d) (w 0x1bec25142f189ea 0x1d8a17bc4c901d6 0x40c0ec430986be 0x282081c0050ffa))) (q (q (w 0x189403440a18992 0xc460ae8122861b 0x2344d28f0710dd 0x1f3c31284e900fa) (w 0x472189c45b138a 0x20aa18ac7751642 0xecc4604197832e 0x16dc44982490602)) (q (w 0xc6c161862502fa 0x2e4089417d861e 0x1640be81138046 0xc4c35c8629165a) (w 0xc3422d89a5003e 0x1dd413d8491138a 0x5f60028107032e 0x57408e850301b9))))) (q (q (q (q (w 0xb2418785b70e6e 0x111c18a42499ada 0x1ce4089815d00b2 0x1ae4164845b0492) (w 0x5f46b680ed0626 0x65c31289c50922 0x41c3ba827b000a 0x69c0a9417d861a)) (q (w 0x5f6312817d0493 0x2f3a186c5a50dfd 0x9a439284511d4a 0xfac1ca84c90982) (w 0x204400287fd0206 0x323431586b91be2 0xf9c018431388ea 0x201a018c08d072a))) (q (q (w 0xc5e512831583f6 0xc5c092815f0619 0xc4c3b580311006 0x16a400287fd02fa) (w 0x37c44078811102e 0x11d4646862b0d72 0x1ff403a86d2861b 0x1e5c4034313800a)) (q (w 0xfac18bc1fb0952 0x40c369862b0d72 0xc3440b817d0626 0x40e00287fd1022) (w 0xfac1c0859704d5 0x323435c826f0a92 0x40c3b586d30c56 0x205c47985a9102a)))) (q (q (q (w 0x1ff4407880102fa 0x40e1868811000a 0x9ae002801f0669 0x27140ec426f8f3e) (w 0x13241f5430d800a 0x5d417689308627 0x1400f8319905e 0x8ec1a780c8863b)) (q (w 0x162064c005003e 0x9ac17681fb0f2e 0x3b406488bd1176 0x7c11d817d063a) (w 0x9aa064c26f000a 0x922064c0c9138a 0x324002801f0476 0x132c22a80cc8193))) (q (q (w 0xde01b85f90a0a 0xfac0fd84a9129d 0x7ec3d88820819b 0x54c4b080cd1b36) (w 0x5f40cb883100de 0x1d4034406f800a 0x336248815280d3 0x332076c1350e6d)) (q (w 0x4d6081806f1ada 0x636228818d0935 0xb040c6824d15dd 0x211c4e28005026a) (w 0x1a406681530b6e 0x5f408180c900de 0xc3c6e580dc826b 0x4d407640dd8b6e)))))))) (q (q (q (q (q (q (q (w 0x3340a985b701ba 0xb4206ec10300de 0x22c4ef8037079e 0x4e4372811d0156) (w 0x135405c80230186 0x22c442588970f5e 0xde4e283130d72 0x16477b84f505bd)) (q (w 0x1a4064817d006e 0x1bc08180cd061e 0xde06e88b102a6 0xdc055c14b0e71) (w 0xde06e80cd00de 0x8c0c4808b06e5 0x45c16f40b98226 0x30e187875d1c16))) (q (q (w 0x164061815d01cd 0x18404680310172 0x37445880370efe 0x40c0668153138a) (w 0xc6034806f0192 0x39444a382cd0e15 0x12a428e841b085a 0xe541f581fb00f2)) (q (w 0x1bc0be800503b2 0x18ac35c867100d2 0xde081803100a6 0xe540fd807905cd) (w 0x18ac35c806902fa 0x186081803100a6 0x1dcc46981fb1881 0x14c0be803700c2)))) (q (q (q (w 0x2aa01bc0310206 0x1dfc0ec80618626 0x18ac35c8037117a 0x1a4018867100a6) (w 0x1bc0648103000a 0x6fa01bc2490063 0x34c43540538626 0x18bc08187bb00a6)) (q (w 0x90c034854f0192 0x18ac35c803100de 0x40c1218aef006e 0x32201bc03100de) (w 0x14e45e806f00c2 0x1d7476281fb110d 0x2194186877f02be 0x3c4431586b900a6))) (q (q (w 0x22f445882191546 0x5f40028069006e 0xc40d3806f0206 0x234167821a8063) (w 0x14e1c881de806f 0x8c63882b10589 0xadc14e4061811a 0x1d8472c81f680d3)) (q (w 0x1be22d815d00c2 0x147368d6d1c8d 0x224c01a40799c96 0x166c2ad40359a3a) (w 0x7cc24a40ab84f6 0x8419980390766 0x1abc36681b30006 0x2bba001c6990d36))))) (q (q (q (q (w 0xacc0014021848e 0x1b456d400384f6 0x1a6400182bf01c2 0x223c38780ab0042) (w 0x347401a85bf0f4e 0xb1c161827b061e 0xdcc6ae8e4e8007 0xf1431b8cdd1d26)) (q (w 0x17a420d80df0442 0x1cdc0ae8e4d0a06 0xc73d808d0592 0x392c018804d00f2) (w 0x1d472380051cda 0x86a010c8e31a3a 0x12436a40358d76 0x3a407282230372))) (q (q (w 0x16fc39a803501d6 0xc73d808d0042 0xc3c02680790592 0x39b468e8e4b11c6) (w 0xc4002836f1c8e 0x46412f400380ea 0x35f40f240218616 0x392c0028e6d1c8e)) (q (w 0xc0fd403586de 0x8cc654825e8073 0x47c17a81db15de 0x391c18780391c9e) (w 0xd40028e6d1c96 0xe6018836f1a3a 0x70c0ac837f0375 0x9cc10d802b0cbe)))) (q (q (q (w 0xc3c17a855b0222 0x147368e4b1c8e 0xa1c2d581db03de 0x34740fd88e3011a) (w 0xc01a803106de 0xe1b780391cf6 0xc400282a70ff9 0xe63cb8314806b)) (q (w 0x205c1da83170129 0x54c31580710d72 0x41c018826b0006 0x143c5e682e48093) (w 0x36945a9838303a6 0x7643b58317076a 0x1c435c88170086 0xd400281530c56))) (q (q (w 0xc4024823708b6 0x1ae201ac26b0006 0x11c61388210292 0x20bc3b685c302ea) (w 0x1ff441485091062 0x1400f80350006 0x31840f58612808f 0xc3238817102a)) (q (w 0x12600280350ce2 0x1fc046809d0d71 0x3ab4461878500d2 0x1a473b406d88b6) (w 0xc6b68a4d0596 0x116c002801f006a 0x28ec0378e7680d3 0x1ae46b68a4d0596)))))) (q (q (q (q (q (w 0xd4001806d00d2 0x1240238005003e 0x22d4509829080d3 0x12403485c3116e) (w 0x11e01a8005008e 0xd400183190a11 0x205a024c005003e 0xc32381eb0072)) (q (w 0x6fa01cc047006a 0x70416e80410466 0x5740e74047811a 0x5341b94069800a) (w 0x1cfc27581a3006e 0x23402386b900d2 0xc75688c30f0a 0x124002801f006a))) (q (q (w 0x1400f8062806f 0x11e0248039006e 0x88455385df0659 0x70416e804101ae) (w 0x19c4046829d072a 0x1046be8e768083 0xa5418781f28083 0x266c44f87b71c0a)) (q (w 0xb2c16182c71426 0x1ae413f815d1ada 0x12401c80370082 0x140188003006a) (w 0x170c07d4037808e 0xde0028035006e 0x116c13d802f09c1 0x10c35c876d01c6)))) (q (q (q (w 0xe60458766805f 0x145c20d85130001 0x10602186b909ea 0xbc02081fb1041) (w 0x143fe88310eda 0xc0188037006a 0x10622b8e2e805f 0x1e3c10382e91716)) (q (w 0x1ae426a80230262 0x12742bd85650086 0xdc791845b0f9e 0x11e00180310b96) (w 0x111c28c859909c5 0xb4c40384a909ea 0x205c3b580e3008e 0x10c35c8035101e))) (q (q (w 0xc400180370af6 0x116c07e84e0808f 0x106020837e8093 0x18e2bd8bb315d9) (w 0x8c368812b0081 0x1243c282f10eee 0x1ae401a8671008e 0x159401780390086)) (q (w 0x3c8c3e7849d0af6 0x116c27080630b96 0x8e0188003006e 0x205c3a485030975) (w 0x49401b80030062 0xc243c24041800a 0xb041ad8da4808f 0x3c8c33b831b0e36))))) (q (q (q (q (w 0x140c19b40498b96 0x11c06080490e82 0x8c092804104f6 0x116c2708063085e) (w 0xdc02186b9000a 0x8e01780030062 0x2e2c20381e11985 0x15ec10780010616)) (q (w 0x132c00281768003 0x8c000837f0c22 0xdc7918043009a 0x8e00180310b96) (w 0xbe2648169019d 0x33c37481b5090d 0x1324050802f05b6 0x21c0458d8d125e))) (q (q (w 0x3c8c22d81cd09c2 0xc01b857b0b96 0x1428489a70062 0x140c0fd80350c8e) (w 0x191c17883371242 0x140118ead0a12 0xdc01a80030062 0x1344204809e8047)) (q (w 0x1846408063056a 0x116c13b84e10aca 0x10c2e58f23000a 0xc0d7857b0072) (w 0xc401b808d086a 0x7142b18372805f 0x5e201cc08d0006 0xa6c21980390246)))) (q (q (q (w 0x132c23d8d6905ca 0x41bf86110bf2 0x1340d7802f03f6 0x3c8c0028043011a) (w 0xc01b80310b96 0xe7c4db86368003 0xbdc1e982390532 0x22c6408393056e)) (q (w 0x13842b280870576 0x248427781fb08b6 0x142432382f1066e 0x1401180011d5a) (w 0x15ec2e58f23006a 0x60188003006e 0x22dc178845b0965 0x170c11b8829101e))) (q (q (w 0xdc01a80050002 0x74000c0030062 0x39843fd40039bba 0x1fd40fd87eb0fe6) (w 0x400287e10fbe 0x12a001c003003b 0xc08483eb18c6 0x9c3fd40038002)) (q (w 0x15241bd807c8047 0x40028330805f 0xe001801c8063 0x11200ecceb0cf9) (w 0x7ec61d40358002 0x1bf401a87fb024e 0x143f08003009a 0x40a387f30fbe))))))) (q (q (q (q (q (q (w 0x7d411982e0806f 0x1f843fc81d500e6 0xe600087df000a 0x1f7c3fd80270fd5) (w 0xec01c80050fc2 0x7ec143808d0b56 0x401b8769006a 0xe245a640278006)) (q (w 0xc440ff81c50436 0x1fac2238b210e8e 0x1fec5538290806f 0x1ac03b803700c2) (w 0xac43fc810907d6 0x1f7c0e5801f0ed2 0x400280030fc2 0x15fa00fc45b004e))) (q (q (w 0x1e5a01bc7fb05e2 0x43fc87fb05da 0x7ec3f587fb05e2 0x1f843ef8027003e) (w 0x7e0018001000a 0x43f885c708ed 0x44444027803e 0x404b80268073)) (q (w 0x7a013c01f0b86 0x147c3f540418aaa 0x9c020804583f6 0x400287df0fe6) (w 0x1062e18344804f 0x7ec1878c3b05e9 0x143f080410ff6 0x1fcc00f8d350fbe)))) (q (q (q (w 0x116c11b40418002 0x1f8400f8041006e 0x9c00087df000a 0x9e00087690006) (w 0x119420b805100a5 0x3143a340378026 0x1bf474a85a702be 0x1fec57782330482)) (q (w 0x400287e10fbe 0xe0018027003e 0x1f843b481dd0065 0x1da40ee8180803f) (w 0xc00080050fc2 0x4002801e804f 0x1f8200fc0270006 0x125a013c001000a))) (q (q (w 0x43fd803102be 0x1f7a00fc01f0006 0x72c01340318002 0x7e00f80010062) (w 0x9e3fc8c45096d 0x1ea018c0030002 0x7c01a40338b92 0x1c1c1a2401f8062)) (q (w 0xd600f81fa8063 0xe400080031889 0x400287df008a 0x143f08023003e) (w 0x401a87eb0fbe 0x2001c2ef0003 0xa0c00040058cb2 0x8e1908000803f))))) (q (q (q (q (w 0x201ac3270001 0x4f40004039827e 0x11609d80008083 0x2023c1370001) (w 0x4b4000404985fa 0x14e181800080a3 0x2030c1330001 0x4a40004063864a)) (q (w 0x1ae182800080d3 0x2036c57d0001 0x6f4000406f85f6 0x1ce0aa800080e3) (w 0x203ac3230001 0x7b4000407785f2 0x1f6194800080f3 0x203fc0030261))) (q (q (w 0x694000408792f6 0x2764d78000812f 0x204fcc830001 0xbfc00040a183e2) (w 0x2e64ed80008157 0x2060ca270001 0x84c00040c3964e 0x3261128000818b)) (q (w 0x2066ce810001 0x8c400040cf8456 0x376514800081a7 0x206fca530001) (w 0x8f400040e19b2a 0x13e027800081cb 0x2073c25b0001 0xa0400040e99dda)))) (q (q (q (w 0x3b62c1800081d7 0x207dc28d0001 0x50c00040fd82e2 0x44e14980008207) (w 0x208bc2b90001 0x2c00040198032 0xe00182d68003 0x8cc520868b18b9)) (q (w 0xa3a005c141028a 0x1b2033c067124e 0x6c03641198c0a 0x1cdc2df80ac8037) (w 0x47e1cb8e70815b 0xf74089845306fd 0x351401d86cb0946 0x94c527412383ca))) (q (q (w 0x2b40918105022e 0x19045ff84a9097a 0x181473682cb0b8a 0x7947278e4701da) (w 0x6c0a9890b01f6 0x242c097890b000a 0x32401240ad80da 0x3260a28ca904aa)) (q (w 0x82091c06900d5 0x393c72384f50672 0xd438a811e824b 0x4542238e4d17fe) (w 0x286c5a383e90222 0x10541e283d7185a 0x13d41de81850cfa 0x2dc091411f9c9e)))))) (q (q (q (q (q (w 0x49205bc8e51ce2 0x45c0648e6d020a 0x14440738e4c8247 0xdfc30780cb055e) (w 0x84738801f0836 0x45c65480670406 0x47a010ce4f01f6 0xa7c13a406781f6)) (q (w 0xfa4088806b029e 0x111c1eb8c2d16fe 0x161405b86b90742 0xc1c18f86531c9a) (w 0x17a420d80670602 0xb0401082330282 0x13407d84a90246 0x45c0648e6d00da))) (q (q (w 0x1e5c7278e4709ea 0xd1473d8e4f1c8e 0x1400d80ad00da 0x238c1a2806c8037) (w 0x1a40c9401b8036 0x1144069402180a2 0xac050821a80cf 0x3ec0e2801d005a)) (q (w 0x6c00c8005011a 0x21c0d8879c803b 0x151a016c061008e 0x6c00c8873003a) (w 0x1b6c0e4828a8037 0x20840d88830803b 0x1fea043c829103a 0x1fac3f987e70362)))) (q (q (q (w 0x1b5c1d581528143 0x1422d86830d72 0x2b60f4806d0036 0x1d423340b780da) (w 0x82463140cb8046 0x18a42eb40d380b2 0x34da07dc15318c6 0x16c068836108fa)) (q (w 0x1ea4217837f07ae 0x1cc038801b009a 0x202026c03b000a 0x29c0a98c450b82) (w 0xa14089804d0dae 0x8bc152803b0bca 0xef4075835d04ba 0x2dc00d8e33028a))) (q (q (w 0x16aa026c45b00e2 0x16e1ca8b1902ae 0x20607b85610b55 0x1794040815719d1) (w 0x40208bc071149e 0x1ae41148519104a 0xf5c1f683e90e2a 0x30c2ef8415078a)) (q (w 0x16c08b81850316 0x1cc002803b00de 0x1c413e83bd009a 0x2dc22d82b10226) (w 0x39dc0a941178036 0x48e20687e6823f 0x49641883c71041 0x71c3f541278242))))) (q (q (q (q (w 0x49609281270ff6 0x2482041c6d70105 0xf7420d807b0f62 0xec14482cb0106) (w 0x13408b80b7000a 0x1b5c013811f0dae 0x6c44454027822e 0xee46188b510d2)) (q (w 0x20a4410808f1039 0x26cc1368c9a809b 0x2a9c26d408384b2 0x10bc0bd821d01ae) (w 0x149c70e81090196 0x40c1ca83eb1632 0x23e00d845b04c6 0xa408f83070249))) (q (q (w 0x3ac18386d7011e 0x2902014c01b04c6 0x37401a8233067a 0x23e183807d01ce) (w 0x1d2c410809d16c9 0x48406ec0051062 0x39c10087fa81cf 0x13e466440e7800a)) (q (w 0x1ddc3c28a0f0e82 0x40c10241178eda 0x1ae4047811701ce 0x1418380eb0052) (w 0x6c05b826300d6 0x2ed40ef4029804e 0x302c24583c306fe 0x5ac0b7810d0a16)))) (q (q (q (w 0x3e42fb82eb0216 0xd7400280bd0162 0x74075822f045a 0x6c05b8263028a) (w 0x297c0bd401d804e 0x6c1228527012e 0x2441798054817b 0x3c05882d50946)) (q (w 0x1ed407c82750172 0x15600d82630516 0x2dd2048c5d31051 0x41417080ab01ae) (w 0x2c3c37e40ab8596 0x2ac3f987e70fd6 0x21a2048c4870122 0x24445a888b033a))) (q (q (w 0x1e0a048c4870dae 0x7c0c98091043e 0x1dc13980550336 0x7400280bd048a) (w 0x116c014801b004e 0x20c01d4055816e 0x2f402a80870142 0x74002845b0dae)) (q (w 0x5ca02ac0b70052 0x5fa03bc7e1013a 0x1ae436b80771c76 0x40c13a80d90346) (w 0x68c0cc817e80ef 0x1b5c03b801f030e 0x1e1203bc6b904e6 0x1ae41398077151e))))))))) (q (q (q (q (q (q (q (w 0x1d0418f811680ef 0x48a041c76d0f0a 0x283c2f94091964a 0x81402680910eee) (w 0x1402a86b900ee 0x1b5c0148273003a 0x760368027016e 0x54c248893700b1)) (q (w 0xa6029801c804f 0x38c1a687a51049 0x1ae436b822902fe 0x3ab43e88294809b) (w 0x2ec25340558a12 0x6440054077816a 0x10401c80cf0326 0x1d1a01cc01b04ca))) (q (q (w 0x35043fd87eb126e 0x1ddc07687848083 0x10601282c10082 0x124020804d0105) (w 0x3940d187c50d72 0x99408880d903fa 0x2b408180390036 0x1712020c01d0052)) (q (w 0x1ae40268a0f149a 0x6a400585270042 0x40c01c8041028a 0x2b400e811104ca) (w 0x2e22d801b0052 0xfa01cc09b0c61 0x12a401c80870596 0x36403b84a30ac2)))) (q (q (q (w 0x7f405d80b5045a 0x36c26d403f8036 0xe40b782c10ac2 0x36413180eb004a) (w 0xa5a012c22d01fa 0x1ae401280871c76 0x3f460580a1007e 0x36411681fd0346)) (q (w 0x1b5c014801d0036 0x14005845b015a 0x21c345803a803b 0x8cc0a286d70142) (w 0x2b40058005003a 0x89c35c400b80da 0x3d40b182b4803b 0xe2400e8423054a))) (q (q (w 0x7c03980810cfa 0x8fc1de806f1dbe 0x2c002805b00e2 0x118200ec45b0036) (w 0x7c15780bf0c1e 0x188c0698152804b 0xe2431185870053 0x740ab80398ada)) (q (w 0x116c002805b0d72 0x2cc157401d8036 0x7c25284a70c8a 0x8fc1de85650096) (w 0x2c037807108b6 0x126405f403b8036 0x193c32982ad1462 0xef400f803b0ac2))))) (q (q (q (q (w 0x6c005845b047e 0x1834025403b80e2 0x271400285650c8a 0x8fc1de860f003a) (w 0x2c038801b08b6 0x158456a8652807f 0xec05782af007e 0x8fc1de806f003e)) (q (w 0x2c038801b08b6 0x153201dc01d138a 0xefc252403f938a 0xd8c30040418aca) (w 0x2fc22980410ac2 0xefc3c940418c7e 0x15842ae40498aca 0xfc35c80410092))) (q (q (w 0x1cc01d8423054a 0x1bc76f8005003e 0x6c22d823f077a 0xee00e800b00e2) (w 0x1063128af31745 0x18943fa824b0fcd 0x3dc1c4805f00ca 0x744e2803b0ada)) (q (w 0x7600d845b0226 0x2b3a01dc03f0d71 0x9407a816b02d2 0x9441eb4025818e) (w 0x28c05f841508fa 0xb642118acf01ea 0x1400f80c7004a 0x454013402580de)))) (q (q (q (w 0x1260018210807f 0x269401fc623007d 0x942a68059023a 0xef40898073000a) (w 0x1ae422d8071047e 0x740c2800b005e 0x3c7c3f5401d8036 0x19431287f50ff6)) (q (w 0xbe0208064804b 0x7600e80050049 0x6c15882450075 0x76029801d08b6) (w 0x962ec84e901e5 0x642026c063011d 0x37e2029c1ab010a 0x371c68b87bd0772))) (q (q (w 0x304183804d00a6 0x1400e80cd04f2 0xe1406840538036 0x158411a8269007a) (w 0x137c14d864f0ca2 0x1f3c13c804d00d6 0xf60428151019a 0x137c32787c10ca1)) (q (w 0x8c16c805d00d6 0x294245405b82a2 0xfc08e405d8552 0x12a40a98101007f) (w 0x174035829f0916 0x142c114804901ba 0xdc30786b90c46 0x21401e805b04e2)))))) (q (q (q (q (q (w 0x14c0cd8193012e 0x33413c802508d2 0x1400e801b0016 0x2e43da8b04806f) (w 0x79c00a807d00d6 0x3504255403d872a 0x67c16080d90346 0xe35c8003018a)) (q (w 0x1e146588c010ef9 0x68c07d40498efe 0x1fea02dc0d900a7 0x1763fa87f3081e) (w 0x5b42b683890051 0x8340a788eb118a 0x188c001804900b6 0x134035827300ce))) (q (q (w 0x2c435c845b04f2 0x9e400a804d00d6 0x6c005803d08b6 0xdc0078005003a) (w 0xa611481d68007 0x16201ec01b07d6 0x32c1088153007e 0x9cc02d403f8c46)) (q (w 0x188c06c803f00d6 0x188c0298150807f 0x1240b680388093 0xfc105806b04e6) (w 0x9e400a803d0d72 0xc00d801d08b6 0x1942001c037000a 0xd415182ab0052)))) (q (q (q (w 0xdc001801f00d6 0xe002801d0016 0x7e060807d04ad 0x12a402b8727029d) (w 0x1f400584a3065e 0x2e43da80b10096 0x7c00a807d00d6 0x6c22d89c504f2)) (q (w 0x54a00ac003003a 0x54017401f8082 0x194200ac003000a 0x1ac150829b04ce) (w 0x544e2800b006a 0xc0178003003a 0x18942c64003800a 0x144074878b0dda))) (q (q (w 0x9200ac00300d2 0x9c08e40258f8a 0x1ae431181530c46 0x116c0028015004a) (w 0x5600181110036 0xd9c1e48a950a41 0x3840c186d10dda 0x6c034805100fe)) (q (w 0x5422d89c5003e 0x1562001c003000a 0xc0458151019a 0xe036801b003a) (w 0x26405c80b503f9 0xb541fe824f1b56 0x101c1078d630352 0x1b422d82bb009e))))) (q (q (q (q (w 0xa6c6b440158036 0xb8c35c401d8542 0x1ac01087ad0086 0x25413084a9003a) (w 0x66c6068a4f0192 0xaec1c4808b002a 0x116c0028bbf0186 0x2c001806d0af6)) (q (w 0x59417540038036 0x86c0d580b88017 0x7e40c8401d811a 0x184023801b00e2) (w 0x6401d401f8006 0x66c038801f003a 0x6c00180190002 0x2c06f402180da))) (q (q (w 0x66c00a81950006 0x57407f400b8042 0x181431c8d8d00aa 0x1ae425b8c451d5a) (w 0xb5407e819b003a 0x6400080710352 0x66c00f80150016 0xc00c801b0002)) (q (w 0x1774000c06d0042 0x8c76f40039bba 0x17fc10b82bc8017 0x18940878000802b) (w 0x189412480008033 0x2e440e882148037 0x284c00a401d9632 0x18940a985c31052)))) (q (q (q (w 0x1ae4071801b046e 0xc00c845b003a 0x155405340158002 0x5400086250033) (w 0x1df42e18106802b 0x2a200ac001002a 0x1f9c3fd87f5000a 0x6c11b80328037)) (q (w 0xc00087e708b6 0x15543f9401b802a 0x6c1f586b90c46 0x400180150212) (w 0x561cd83648007 0x1fec3fa8a4b0fe5 0x54c31287e10e8e 0x1e2a00dc00302be))) (q (q (w 0x24c0ad80ef020e 0x17200fc0030002 0x446381530c4a 0x1433e401b8036) (w 0x40d3801a8043 0x8e11b80008037 0x1ec00d845b068a 0x3c448e8364804b)) (q (w 0x82004c0050012 0x1c0448eab0056 0x1840228014800f 0x8c03d401581e2) (w 0xe642178ea28043 0x3544012402793be 0x78c68e40298002 0xa4012800108b6))))))) (q (q (q (q (q (w 0x22d425780d48057 0x34743f980231426 0x6c01586b908b6 0x1c00080250b86) (w 0x1bb2003c0290006 0x8e0018061008e 0x8c04480271a39 0xa40038047008a)) (q (w 0xc00080250b86 0x2c1de40078036 0x6e03c86570342 0x8e0cd80750181) (w 0x8c0d0800b0021 0x7c03d86570036 0xc0008d5102ce 0x354422d8021000e))) (q (q (w 0x46a883450002 0x56c0b380928017 0x4005800f01de 0x354402580070006) (w 0x24001400b8002 0x354408d40098016 0x188c0b3816502c2 0xc00080090d72)) (q (w 0xb40534009800e 0x64c0c886250f7a 0x11c003809f031e 0x2e001800900c2) (w 0x2400080150061 0x43a001c00b0006 0x400186b90c46 0x116c00e83448007)))) (q (q (q (w 0x1c00080a70b86 0x6400040038006 0x1c00186b90c46 0xe006800180da) (w 0x2003c3750001 0x4c000400986d2 0x3600b80008017 0x2007c36b0001)) (q (w 0x1534036401186ee 0x56310806c8027 0x215a00bc62300d9 0x1441e8cf7173e) (w 0x1704002c0130002 0x4e0008835108e 0x210c2e3801502a5 0x40098839003a))) (q (q (w 0x170c4234019819a 0x6400b81530002 0x2420c8012802f 0x242084019801e) (w 0x1142004c00f0026 0x3e00c8013002e 0x15da00bc41b0011 0x15bc42988570232)) (q (w 0xfac5c88b7b0952 0x4c21f81531ce2 0x2c06680090002 0x44007800d0006) (w 0x1b5c0364013800e 0x540d688430af6 0x4004843f0026 0x4e0038011001e))))) (q (w 0x147388b7b036d 0x5c21f80131072 0x34001800b0002 0x240088007001e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h48 h80 h91 h95 h112 h117 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577883 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4052,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),(R Z1979 u167 167),(R Z2962 u123 123)⟩,⟨⟨Z340,Z4126,Z340,Z340⟩,Z1260,(R u98 Z2154 98),(R u63 Z3266 63)⟩,⟨(R (R Z590 u16 16) u140 140),(R u125 Z1492 125),(R u48 Z2344 48),Z3903⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2681,Z3978⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1156,(R u48 Z2020 48),(R u63 Z3029 63)⟩,⟨⟨(R u80 Z397 80),Z4150,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3417⟩,⟨Z645,Z1527,(R u63 Z2402 63),Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),Z1796,(R (R Z2722 u61 61) u181 181),Z3996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,Z2064,(R Z3094 u188 188)⟩,⟨⟨(R Z484 u2 2),(R Z4166 u126 126),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1394,Z2252,Z3633⟩,⟨Z669,(R u63 Z1568 63),(R u34 (R u18 Z2557 18) 34),Z3940⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R u63 Z2820 63),Z4018⟩⟩,⟨⟨⟨Z303,Z4108,Z303,Z303⟩,Z1218,Z2111,(R (R Z3198 u61 61) u190 190)⟩,⟨Z529,Z1439,(R u125 Z2310 125),Z3816⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1663 1) 34),Z2630,Z3959⟩,⟨Z1032,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),(R Z4035 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z1985,Z2990⟩,⟨⟨Z344,Z4130,Z344,Z344⟩,(R Z1283 u91 91),(R u98 Z2161 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u80 Z604 80),Z1501,(R (R Z2376 u112 112) u126 126),Z3907⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2696,(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4074 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),(R u48 Z2028 48),(R u63 Z3036 63)⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1331 82),Z2223,Z3493⟩,⟨Z650,Z1534,(R (R u48 (R Z2457 u16 16) 48) u176 176),Z3926⟩,⟨Z926,(R u34 Z1802 34),Z2755,Z4006⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,Z2086,Z3113⟩,⟨Z492,Z1400,Z2259,Z3644⟩,⟨(R (R Z695 u16 16) u142 142),(R u63 Z1573 63),(R u98 (R u82 Z2583 82) 98),Z3945⟩,⟨(R u18 Z985 18),Z1866,(R u63 Z2826 63),Z4022⟩⟩,⟨⟨⟨Z310,Z4112,Z310,Z310⟩,Z1226,Z2116,(R u63 Z3233 63)⟩,⟨Z543,(R Z1443 u91 91),(R u125 Z2321 125),Z3850⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1689 65) 98),(R Z2643 u119 119),(R Z3964 u91 91)⟩,⟨Z1051,(R u98 Z1936 98),(R Z2911 u128 128),(R Z4039 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4061,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R Z3012 u126 126)⟩,⟨⟨Z348,Z4142,Z348,Z348⟩,(R u18 Z1297 18),(R Z2191 u171 171),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z618,Z1507,(R u63 (R u48 Z2385 48) 63),(R Z3913 u117 117)⟩,⟨(R u82 Z902 82),Z1778,Z2703,Z3987⟩⟩,⟨⟨⟨Z194,(R Z4078 u126 126),Z194,Z194⟩,(R (R Z1181 u95 95) u119 119),Z2041,Z3074⟩,⟨⟨(R u65 Z440 65),(R Z4158 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1345,(R u48 Z2230 48),Z3505⟩,⟨Z654,(R Z1549 u126 126),(R (R u48 (R Z2461 u16 16) 48) u176 176),Z3930⟩,⟨Z937,(R u34 Z1813 34),Z2795,Z4010⟩⟩,⟨⟨⟨Z277,Z4099,Z277,Z277⟩,Z1202,Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨Z504,Z1413,(R Z2271 u112 112),Z3704⟩,⟨Z724,(R (R Z1629 u16 16) u160 160),Z2600,Z3949⟩,⟨(R u82 Z1000 82),Z1882,Z2865,Z4027⟩⟩,⟨⟨⟨Z328,Z4117,Z328,Z328⟩,Z1234,(R u34 Z2131 34),(R u63 Z3241 63)⟩,⟨Z556,(R (R Z1469 u61 61) u157 157),(R u48 Z2330 48),Z3868⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 Z1714 34),Z2652,Z3968⟩,⟨(R Z1071 u117 117),(R u98 Z1943 98),(R (R Z2934 u61 61) u185 185),(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4065,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1151 u151 151),(R (R Z2010 u111 111) u119 119),(R u63 Z3019 63)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4146,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u18 Z1306 18),Z2198,Z3327⟩,⟨Z630,Z1513,(R u63 Z2394 63),(R Z3917 u126 126)⟩,⟨(R u82 Z909 82),Z1791,Z2712,Z3992⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1186,Z2053,Z3087⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1363 u155 155),(R u48 Z2240 48),Z3559⟩,⟨Z659,(R u63 Z1560 63),Z2512,Z3936⟩,⟨Z962,(R u98 Z1828 98),(R u63 Z2811 63),Z4014⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4103,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1213,Z2100,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z518,Z1433,(R (R Z2299 u61 61) u173 173),Z3773⟩,⟨(R u80 Z755 80),(R u80 Z1646 80),(R Z2619 u179 179),Z3955⟩,⟨(R u82 Z1012 82),(R Z1904 u117 117),(R Z2883 u184 184),Z4031⟩⟩,⟨⟨⟨Z333,Z4121,Z333,Z333⟩,Z1247,(R u34 Z2137 34),(R u63 Z3245 63)⟩,⟨(R Z563 u91 91),(R u125 Z1480 125),Z2339,Z3899⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1732 98),Z2673,Z3974⟩,⟨(R u18 Z1077 18),Z1955,(R u125 Z2944 125),(R Z4048 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1103 82),(R Z1982 u167 167),Z2965⟩,⟨⟨Z341,Z4127,Z341,Z341⟩,Z1267,(R u98 Z2157 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u80 Z596 80),(R u125 Z1493 125),(R u48 Z2345 48),Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2682,Z3979⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2021,(R u63 Z3030 63)⟩,⟨⟨(R u80 Z399 80),(R Z4151 u126 126),(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z646,Z1528,(R u48 Z2440 48),(R Z3923 u91 91)⟩,⟨Z917,Z1799,(R (R Z2724 u61 61) u181 181),Z3998⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4092,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,Z2065,(R Z3096 u188 188)⟩,⟨⟨Z486,(R Z4167 u126 126),Z486,Z486⟩,Z1395,Z2253,Z3637⟩,⟨Z670,(R u63 Z1569 63),(R u34 (R u18 Z2560 18) 34),Z3942⟩,⟨(R u18 Z974 18),Z1850,(R u63 Z2821 63),Z4019⟩⟩,⟨⟨⟨Z306,(R Z4109 u117 117),Z306,Z306⟩,Z1222,Z2112,(R (R Z3199 u61 61) u190 190)⟩,⟨Z531,Z1440,(R u125 Z2312 125),Z3817⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1666 1) 34),Z2636,(R Z3960 u126 126)⟩,⟨Z1038,(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),Z1988,Z2994⟩,⟨⟨Z345,Z4131,Z345,Z345⟩,(R Z1285 u91 91),Z2166,(R u63 Z3271 63)⟩,⟨(R u80 Z608 80),Z1502,(R (R Z2378 u112 112) u126 126),Z3908⟩,⟨(R u18 Z894 18),Z1763,Z2697,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2029 48),(R u63 Z3037 63)⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1332 82),(R u48 Z2224 48),Z3495⟩,⟨Z651,Z1538,(R (R u48 (R Z2458 u16 16) 48) u176 176),Z3927⟩,⟨Z934,(R u34 Z1810 34),Z2761,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z244,Z4096,Z244,Z244⟩,Z1198,Z2088,Z3117⟩,⟨Z495,Z1401,Z2265,Z3661⟩,⟨(R u80 Z709 80),Z1606,(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨(R u18 Z986 18),Z1872,Z2859,Z4023⟩⟩,⟨⟨⟨Z314,(R Z4113 u126 126),Z314,Z314⟩,Z1227,(R u34 Z2119 34),(R u63 Z3234 63)⟩,⟨Z545,(R Z1444 u91 91),(R u125 Z2322 125),Z3852⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2645 u119 119) u123 123),Z3965⟩,⟨Z1052,(R u98 Z1937 98),Z2912,(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4062,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1121 82),(R Z2006 u111 111),(R Z3013 u126 126)⟩,⟨⟨Z349,(R Z4143 u117 117),Z349,Z349⟩,(R u18 Z1299 18),(R Z2193 u171 171),Z3317⟩,⟨Z621,Z1508,(R u63 (R u48 Z2388 48) 63),Z3914⟩,⟨(R u82 Z903 82),Z1780,Z2704,Z3988⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4079,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1182,Z2043,Z3075⟩,⟨⟨(R u65 Z441 65),(R Z4159 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1349,Z2233,Z3521⟩,⟨Z656,(R Z1550 u126 126),Z2488,Z3933⟩,⟨Z940,(R u34 Z1815 34),(R (R Z2801 u117 117) u126 126),Z4011⟩⟩,⟨⟨⟨Z282,Z4100,Z282,Z282⟩,Z1210,Z2094,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1414,(R Z2275 u112 112),Z3726⟩,⟨Z736,(R (R Z1630 u16 16) u160 160),Z2606,Z3950⟩,⟨(R u82 Z1007 82),Z1893,Z2869,Z4028⟩⟩,⟨⟨⟨Z329,Z4118,Z329,Z329⟩,Z1235,(R u34 Z2132 34),(R u63 Z3242 63)⟩,⟨(R Z559 u91 91),(R (R Z1470 u61 61) u157 157),(R u48 Z2331 48),Z3895⟩,⟨(R (R u80 Z826 80) u112 112),(R u34 (R Z1729 u2 2) 34),Z2653,Z3969⟩,⟨(R Z1072 u117 117),(R u98 Z1948 98),(R (R Z2935 u61 61) u185 185),(R (R Z4045 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4066,Z88,Z88⟩,(R Z1153 u151 151),Z2011,(R u63 Z3023 63)⟩,⟨⟨(R u80 Z388 80),Z4147,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u82 Z1316 82),Z2200,Z3328⟩,⟨Z632,Z1514,(R u63 Z2396 63),Z3918⟩,⟨(R u82 Z910 82),Z1792,Z2713,Z3993⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4083,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1187,Z2056,Z3091⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1364 u155 155),(R u48 Z2241 48),Z3582⟩,⟨Z660,(R u63 Z1562 63),(R Z2537 u117 117),Z3937⟩,⟨(R Z964 u91 91),(R u98 Z1836 98),(R u63 Z2814 63),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4104,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,Z2102,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z519,Z1436,(R (R Z2300 u61 61) u173 173),Z3794⟩,⟨(R (R Z776 u95 95) u111 111),(R u80 Z1649 80),(R Z2620 u179 179),(R Z3956 u117 117)⟩,⟨Z1023,Z1905,(R Z2884 u184 184),Z4032⟩⟩,⟨⟨⟨Z334,Z4122,Z334,Z334⟩,Z1248,(R u98 Z2145 98),(R u63 Z3246 63)⟩,⟨(R Z564 u91 91),(R u125 Z1482 125),(R u48 Z2341 48),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2678,Z3975⟩,⟨(R u18 Z1082 18),Z1958,Z2946,(R (R Z4049 u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4054,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R Z1983 u167 167),Z2966⟩,⟨⟨Z342,(R Z4128 u117 117),Z342,Z342⟩,Z1271,(R u98 Z2158 98),(R u63 Z3268 63)⟩,⟨(R u80 Z597 80),(R Z1494 u95 95),Z2362,Z3905⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2690,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1161,(R u48 Z2025 48),(R u63 Z3031 63)⟩,⟨⟨Z406,(R Z4152 u126 126),Z406,Z406⟩,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z647,Z1529,(R u48 Z2446 48),Z3924⟩,⟨Z922,(R u34 Z1800 34),(R (R Z2726 u61 61) u181 181),Z4004⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4093 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,Z2067,Z3111⟩,⟨Z488,Z1398,Z2257,Z3639⟩,⟨Z671,(R u63 Z1571 63),(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨(R u18 Z981 18),Z1852,(R u63 Z2823 63),Z4020⟩⟩,⟨⟨⟨Z308,Z4110,Z308,Z308⟩,Z1223,Z2114,(R (R Z3200 u61 61) u190 190)⟩,⟨Z539,(R Z1441 u91 91),(R u125 Z2319 125),Z3823⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3962⟩,⟨Z1039,(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128),(R Z4037 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1114 82),Z1991,Z2995⟩,⟨⟨Z346,(R Z4132 u126 126),Z346,Z346⟩,(R Z1287 u91 91),Z2170,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u80 Z610 80),Z1503,(R (R Z2379 u112 112) u126 126),Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),Z1770,Z2699,Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2031 48),Z3042⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1334 82),(R u48 Z2228 48),Z3496⟩,⟨Z652,Z1540,(R (R u48 (R Z2459 u16 16) 48) u176 176),Z3928⟩,⟨Z935,(R u34 Z1811 34),Z2762,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z262,Z4097,Z262,Z262⟩,Z1199,Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨Z498,Z1403,Z2269,Z3697⟩,⟨(R u80 Z712 80),Z1617,(R u98 (R u82 Z2587 82) 98),Z3947⟩,⟨(R u82 Z997 82),Z1874,Z2862,Z4024⟩⟩,⟨⟨⟨Z317,Z4114,Z317,Z317⟩,Z1228,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨Z547,(R Z1445 u91 91),(R Z2324 u111 111),Z3854⟩,⟨(R u80 Z817 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2646 u119 119) u123 123),Z3966⟩,⟨Z1057,(R u98 Z1938 98),Z2922,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R (R Z2008 u111 111) u119 119),(R Z3016 u126 126)⟩,⟨⟨Z353,(R Z4144 u117 117),Z353,Z353⟩,(R u18 Z1302 18),(R Z2195 u171 171),Z3318⟩,⟨Z622,Z1509,(R u63 (R u48 Z2390 48) 63),Z3915⟩,⟨(R u82 Z906 82),Z1789,Z2706,Z3989⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4080,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1184,Z2044,Z3081⟩,⟨⟨(R u65 Z443 65),(R Z4160 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1350,(R u48 Z2235 48),Z3525⟩,⟨Z657,(R Z1551 u126 126),Z2499,Z3934⟩,⟨Z949,(R u98 Z1826 98),(R (R Z2804 u117 117) u126 126),Z4012⟩⟩,⟨⟨⟨Z287,(R Z4101 u126 126),Z287,Z287⟩,Z1211,Z2096,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z511 u66 66),Z1418,Z2276,Z3756⟩,⟨(R u80 Z751 80),(R (R Z1631 u16 16) u160 160),(R Z2615 u179 179),Z3951⟩,⟨(R u82 Z1009 82),(R Z1901 u117 117),(R Z2880 u184 184),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z330,(R Z4119 u117 117),Z330,Z330⟩,Z1236,(R u34 Z2134 34),(R u63 Z3243 63)⟩,⟨(R Z561 u91 91),(R (R Z1471 u61 61) u157 157),(R u48 Z2332 48),Z3896⟩,⟨(R (R u80 Z827 80) u112 112),(R u98 Z1730 98),Z2670,Z3970⟩,⟨(R Z1074 u117 117),(R u98 Z1949 98),(R (R Z2938 u61 61) u185 185),(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),(R u48 Z2016 48),(R u63 Z3024 63)⟩,⟨⟨(R u80 Z394 80),Z4148,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u82 Z1319 82),Z2205,Z3380⟩,⟨Z633,Z1515,(R u63 Z2398 63),Z3919⟩,⟨(R u82 Z912 82),Z1794,Z2716,Z3994⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4084,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1188,(R Z2059 u112 112),(R Z3092 u188 188)⟩,⟨⟨(R u65 Z452 65),(R Z4164 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1366 u155 155),(R u48 Z2242 48),Z3613⟩,⟨Z663,(R u63 Z1563 63),(R Z2539 u117 117),Z3938⟩,⟨(R Z967 u91 91),(R u98 Z1837 98),(R u63 Z2815 63),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4106,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1216,Z2103,Z3194⟩,⟨Z522,Z1437,(R (R Z2302 u61 61) u173 173),Z3799⟩,⟨(R u80 Z804 80),(R (R Z1654 u95 95) u128 128),Z2623,Z3957⟩,⟨Z1025,(R u34 Z1906 34),Z2898,(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z335,(R Z4123 u126 126),Z335,Z335⟩,Z1251,(R u98 Z2148 98),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z565,(R u125 Z1483 125),(R u48 Z2342 48),(R Z3901 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2679,(R Z3976 u117 117)⟩,⟨(R u18 Z1087 18),Z1959,(R u125 Z2955 125),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),(R Z1984 u167 167),Z2989⟩,⟨⟨Z343,Z4129,Z343,Z343⟩,(R Z1282 u91 91),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨(R u80 Z598 80),Z1500,Z2364,Z3906⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),Z2691,Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,(R u48 Z2026 48),(R u63 Z3035 63)⟩,⟨⟨(R u1 Z411 1),(R Z4153 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z648,Z1532,(R (R u48 Z2456 48) u176 176),Z3925⟩,⟨Z924,(R u34 Z1801 34),Z2753,Z4005⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4094 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,Z2076,Z3112⟩,⟨Z491,Z1399,Z2258,Z3641⟩,⟨(R (R Z694 u16 16) u142 142),(R u63 Z1572 63),(R u98 (R u82 Z2577 82) 98),(R Z3944 u91 91)⟩,⟨(R u18 Z983 18),Z1860,(R u63 Z2824 63),Z4021⟩⟩,⟨⟨⟨Z309,Z4111,Z309,Z309⟩,Z1224,Z2115,(R (R Z3201 u61 61) u190 190)⟩,⟨Z542,(R Z1442 u91 91),Z2320,Z3848⟩,⟨(R u80 Z811 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3963⟩,⟨Z1046,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),Z1997,Z3007⟩,⟨⟨Z347,Z4141,Z347,Z347⟩,(R u18 Z1290 18),Z2173,(R u63 Z3273 63)⟩,⟨Z615,Z1504,(R (R Z2381 u112 112) u126 126),Z3912⟩,⟨(R u82 Z901 82),Z1777,Z2701,Z3986⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4077,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2040,Z3071⟩,⟨⟨(R u65 Z434 65),(R Z4157 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1337,(R u48 Z2229 48),Z3498⟩,⟨Z653,(R Z1548 u126 126),(R (R u48 (R Z2460 u16 16) 48) u176 176),Z3929⟩,⟨Z936,(R u34 Z1812 34),Z2776,Z4009⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4098,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1200,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨Z501,Z1404,(R Z2270 u112 112),Z3703⟩,⟨Z722,(R Z1628 u160 160),Z2594,Z3948⟩,⟨(R u82 Z998 82),Z1880,Z2863,Z4026⟩⟩,⟨⟨⟨Z320,Z4116,Z320,Z320⟩,Z1231,(R u34 Z2128 34),(R u63 Z3236 63)⟩,⟨Z551,Z1447,Z2329,Z3866⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1695 65) 98),Z2647,Z3967⟩,⟨Z1063,(R u98 Z1942 98),(R (R Z2933 u61 61) u185 185),(R Z4043 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4064 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1136,(R (R Z2009 u111 111) u119 119),(R Z3017 u126 126)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4145,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,(R u18 Z1303 18),(R Z2196 u171 171),Z3324⟩,⟨Z628,Z1510,(R u63 (R u48 Z2392 48) 63),Z3916⟩,⟨(R u82 Z907 82),Z1790,Z2710,Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4081,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1185,Z2047,Z3085⟩,⟨⟨(R u65 Z446 65),(R (R Z4161 u117 117) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1356,(R u48 Z2236 48),Z3553⟩,⟨Z658,(R u63 Z1557 63),Z2511,(R Z3935 u117 117)⟩,⟨Z950,(R u98 Z1827 98),(R u63 Z2808 63),Z4013⟩⟩,⟨⟨⟨Z293,(R Z4102 u126 126),Z293,Z293⟩,Z1212,Z2097,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z512,Z1432,(R (R Z2297 u61 61) u173 173),Z3765⟩,⟨(R u80 Z752 80),(R u80 Z1644 80),(R Z2616 u179 179),Z3954⟩,⟨(R u82 Z1011 82),(R Z1903 u117 117),(R Z2881 u184 184),Z4030⟩⟩,⟨⟨⟨Z332,Z4120,Z332,Z332⟩,Z1239,(R u34 Z2135 34),(R u63 Z3244 63)⟩,⟨(R Z562 u91 91),(R (R Z1473 u61 61) u157 157),(R u48 Z2333 48),Z3897⟩,⟨(R (R u80 Z828 80) u112 112),(R u98 Z1731 98),Z2671,Z3971⟩,⟨Z1076,(R u98 Z1950 98),(R u125 Z2943 125),(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1155 u151 151),(R u48 Z2019 48),(R u63 Z3025 63)⟩,⟨⟨Z395,Z4149,Z395,Z395⟩,(R u82 Z1322 82),Z2211,Z3412⟩,⟨Z634,Z1516,(R u63 Z2401 63),Z3921⟩,⟨(R u82 Z914 82),Z1795,(R (R Z2721 u61 61) u181 181),Z3995⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,(R Z2063 u112 112),(R Z3093 u188 188)⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R Z1367 u155 155),Z2247,Z3632⟩,⟨Z664,(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),(R Z3939 u126 126)⟩,⟨(R Z969 u91 91),(R u98 Z1839 98),(R u63 Z2817 63),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z300,Z4107,Z300,Z300⟩,Z1217,Z2106,Z3196⟩,⟨Z524,Z1438,(R u125 Z2308 125),Z3800⟩,⟨(R u80 Z805 80),Z1659,Z2624,Z3958⟩,⟨Z1027,(R u34 Z1910 34),Z2904,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z336,Z4125,Z336,Z336⟩,Z1259,(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨(R (R Z588 u16 16) u140 140),(R u125 Z1491 125),(R u48 Z2343 48),Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2680,Z3977⟩,⟨(R u18 Z1088 18),Z1961,(R u125 Z2956 125),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
