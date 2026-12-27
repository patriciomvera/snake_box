import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 11677384750) (lf 155659) (lf 155659)) (lf 106113677861009) (lf 47834057990151) (lf 549497984988561450)) (node (node (lf 43433863553039) (lf 15435874382) (lf 43433863553039) (lf 43433863553039)) (lf 102816082649227) (lf 53331750412361) (lf 136905641238713)) (node (lf 47830836387863) (lf 102816485367955) (lf 14430027926) (lf 3162419)) (node (lf 3394471143134332141588) (lf 12685107379) (lf 53332555800609) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 12885426230) (lf 11208351879) (lf 11208351879)) (lf 1482915) (lf 14027399367) (lf 1080994217999302828)) (node (node (lf 783705509597364358) (lf 126458467762266) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685025453) (lf 1080987069898653896) (lf 8255135803)) (node (lf 963857191810515078) (lf 12416622771) (lf 103972048137830297584173128) (lf 3277139)) (node (lf 8117414157133615939724) (lf 4094074909) (lf 133606435250403) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 127004935774343) (lf 129206375243915) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 16107044965) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 118211795902611) (lf 1056863)) (node (lf 828750302635278472) (lf 1515577) (lf 120960977551514) (lf 3187075)) (node (lf 53328528793629) (lf 105565599940766) (lf 56631426072614) (lf 10604027934))) (node (node (node (lf 13624500363) (lf 126456722931776) (lf 13624500363) (lf 13624500363)) (lf 12416589993) (lf 14832771277) (lf 2007157)) (node (lf 12013756563) (lf 132503030849705) (lf 16443416787) (lf 3285391)) (node (lf 120407060603019) (lf 136901614280857) (lf 1008927827197329612) (lf 128652524994576)) (node (lf 53330676293649) (lf 581699) (lf 136904835915977) (lf 1335374)))) (node (node (node (node (lf 1335431) (lf 11677581358) (lf 1335431) (lf 1335431)) (lf 7084274890716363292816) (lf 127007083520135) (lf 129758144512170)) (node (node (lf 25840603750407) (lf 16643981390) (lf 25840603750407) (lf 25840603750407)) (lf 6862972516324592599178) (lf 62127843434513) (lf 136905574121656)) (node (lf 30238650327047) (lf 837768498751226002) (lf 53332287348809) (lf 3178821)) (node (lf 86322065875085) (lf 12550758555) (lf 4722803383716452892704) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 14630469686) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 14027399305) (lf 576522881958805552)) (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 1080987069898621072) (lf 8255283261)) (node (lf 3246879176145877778452) (lf 12685090997) (lf 67626072694859) (lf 3318163)) (node (lf 88521357615255) (lf 103916399665309) (lf 827491) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 1035923583015338118) (lf 128656552321162) (lf 549502933931933746)) (node (node (lf 7674638256168252850312) (lf 16643981413) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 133605092909203) (lf 1056881)) (node (lf 32437673631771) (lf 35737953558569) (lf 6241869853) (lf 86871082516496)) (node (lf 35736342749201) (lf 35737953509409) (lf 1044962122311188646) (lf 131951999451166))) (node (node (node (lf 9887797121271134789642) (lf 136352327729216) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15637881001) (lf 14832738445) (lf 136905641320629)) (node (lf 15944596496403) (lf 106114751733905) (lf 16443416725) (lf 3244301)) (node (lf 102815008776331) (lf 136901614182553) (lf 1008927826794610844) (lf 85772107743256)) (node (lf 123705863954589) (lf 11953940565911115726914) (lf 132506789159081) (lf 15033172003)))) (node (node (node (node (lf 89070240874630) (lf 11677769774) (lf 89070240874630) (lf 89070240874630)) (lf 811043) (lf 126457260597382) (lf 7584194667)) (node (node (lf 81605370651179753903570950) (lf 15369683030) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4094009387) (lf 101553901350691461298487368) (lf 1007723)) (node (lf 118207768879251) (lf 1089973376418857106) (lf 48934106505241) (lf 3293509)) (node (lf 121508719763613) (lf 35738222026781) (lf 15101296800) (lf 10469425180))) (node (node (node (lf 40133852274697) (lf 15435874358) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 50033081294923) (lf 132507057660081)) (node (node (lf 2951695242168969052172) (lf 128657893703776) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 26391433527334) (lf 63228026200147) (lf 8657805373)) (node (lf 101715631349911) (lf 16443220149) (lf 4501428942383386017818) (lf 3211625)) (node (lf 10671579287) (lf 864795044787683500) (lf 1876195) (lf 10603642910))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 6241787981) (lf 134706483716275)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 62126769446957) (lf 1744981) (lf 8658034785)) (node (lf 32437673615371) (lf 66524279136297) (lf 6241820701) (lf 102264245534736)) (node (lf 35736342732825) (lf 576496490189815840) (lf 66528037642343) (lf 11678277678))) (node (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 423382350740144198) (lf 1103514964915290292)) (node (lf 117108257235091) (lf 7084346957107568115856) (lf 423386749323591750) (lf 3195173)) (node (lf 120409073868939) (lf 1531963) (lf 6510338079) (lf 10200989720)) (node (lf 123705863954577) (lf 1745101) (lf 9150666052578913616040) (lf 15704342563)))) (node (node (node (node (lf 10134560903) (lf 131953073193006) (lf 10134560903) (lf 10134560903)) (lf 1859747) (lf 5973352521) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 133055269191766) (lf 96216999387271) (lf 96216999387271)) (lf 11879686315) (lf 132506252353737) (lf 8255332443)) (node (lf 118208171532435) (lf 7852171315) (lf 66526426865689) (lf 3178833)) (node (lf 121508719730829) (lf 4094124061) (lf 1859683) (lf 117658213859356))) (node (node (node (lf 92919001391241) (lf 16643981366) (lf 92919001391241) (lf 92919001391241)) (lf 30239724199943) (lf 99740291179273090748661770) (lf 1085497268139327664)) (node (node (lf 114908697059465) (lf 15435874405) (lf 114908697059465) (lf 114908697059465)) (lf 97318524510375) (lf 102158438002440724053245970) (lf 576527829761228860)) (node (lf 6789122479188201341064) (lf 30790016974886) (lf 120410684874907) (lf 3277173)) (node (lf 1318945) (lf 1581215) (lf 1892455) (lf 10603839518))) (node (node (node (lf 11476787339) (lf 119859653066816) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 14027432139) (lf 134156727894194)) (node (node (lf 14161191059) (lf 136355146301546) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 7852466261) (lf 8657838145)) (node (lf 120407194837147) (lf 66524816023577) (lf 121510733455517) (lf 119856431841296)) (node (lf 53330676293661) (lf 12953526433) (lf 108807751488355205353373736) (lf 12483584058))) (node (node (node (lf 918828892453707914) (lf 14630469710) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204361732267) (lf 1712209) (lf 576527280542384216)) (node (lf 954862087519248530) (lf 32439284441139) (lf 118211661586583) (lf 3326245)) (node (lf 8043618172539877081226) (lf 549472143847866410) (lf 6376054863) (lf 117657945423896)) (node (lf 123705863938201) (lf 1630279) (lf 59930564976683) (lf 16241279011))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102266258800686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 56630151012359) (lf 130307900334283)) (node (node (lf 25840603750411) (lf 15704342606) (lf 25840603750411) (lf 25840603750411)) (lf 129205167055019) (lf 44535523123217) (lf 16712106216)) (node (lf 47832447000599) (lf 133603213615283) (lf 118211594469526) (lf 3277107)) (node (lf 3394471143134332141580) (lf 12685107371) (lf 4722803383716721393744) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 548918) (lf 13355835527) (lf 13355835527)) (lf 1417385) (lf 15638012103) (lf 1974385)) (node (node (lf 783713206245908618) (lf 128657491050586) (lf 783713206245908618) (lf 783713206245908618)) (lf 15906250925) (lf 1008921229187940496) (lf 8255348829)) (node (lf 1253401) (lf 12685058227) (lf 103972048106303450790821912) (lf 3293523)) (node (lf 8117414155484147122316) (lf 4094009373) (lf 1053968771944571042) (lf 128653330300956))) (node (node (node (lf 900812294652502150) (lf 119859250413626) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338427527) (lf 129207314768011) (lf 67627817787443)) (node (node (lf 7674566190327676371080) (lf 16108003440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622125) (lf 133605361361107) (lf 1007711)) (node (lf 828750302635262088) (lf 35737953558581) (lf 120410617757850) (lf 3219847)) (node (lf 18144022437905) (lf 1581121) (lf 128108608643271) (lf 15369224222))) (node (node (node (lf 7453250302387237781643) (lf 128655746220096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653513) (lf 15906513101) (lf 8121131123)) (node (lf 14161240211) (lf 106114751766673) (lf 14295916693) (lf 3293443)) (node (lf 120409073885339) (lf 106115288604825) (lf 1008927827197329564) (lf 131951059927056)) (node (lf 87046201075363972785569808) (lf 614467) (lf 136904835915945) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (lf 319523) (lf 127008023044231) (lf 129758144315562)) (node (node (lf 43432789794823) (lf 119861129461846) (lf 43432789794823) (lf 43432789794823)) (lf 8633913991695816810658) (lf 62128917192781) (lf 16712007864)) (node (lf 47832447049751) (lf 1089973376486105250) (lf 66526963769431) (lf 3195205)) (node (lf 103914386186389) (lf 102816351084699) (lf 123709890896033) (lf 86871887822876))) (node (node (node (lf 7305658333200028598407) (lf 15033172022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876141) (lf 15638012041) (lf 576522881690370096)) (node (node (lf 44531361882121) (lf 15033213024) (lf 44531361882121) (lf 44531361882121)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 8255152189)) (node (lf 3246879176145877778440) (lf 12416622741) (lf 4501428942933745877066) (lf 3162467)) (node (lf 10805829787) (lf 103916399599773) (lf 860261) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 1679437) (lf 549502933931802674)) (node (node (lf 7674638256168252833928) (lf 16644874360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 133605361344659) (lf 1056865)) (node (lf 50029859676187) (lf 35737953558553) (lf 6510321749) (lf 10939924496)) (node (lf 53328528793617) (lf 576496490458316848) (lf 127558852591782) (lf 133051511095326))) (node (node (node (lf 86321394720907) (lf 639043) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 15906480269) (lf 134706483601589)) (node (lf 29139004497941) (lf 132504104607913) (lf 1098999269653364884) (lf 3211535)) (node (lf 120407194820747) (lf 864792845361676440) (lf 6510338139) (lf 86871619387416)) (node (lf 88521357598865) (lf 1679561) (lf 136904835670185) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 1646665) (lf 7584194637)) (node (node (lf 87420906365067) (lf 126458199326806) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 132506252353741) (lf 1007707)) (node (lf 87421443301511) (lf 1482805) (lf 66526426882073) (lf 3342661)) (node (lf 103914386137229) (lf 4362575931) (lf 123709823778976) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 15704342582) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 58829979639883) (lf 132506789224625)) (node (node (lf 79724190736521) (lf 131956428636256) (lf 79724190736521) (lf 79724190736521)) (lf 26391433527310) (lf 63228026216531) (lf 576527830298230876)) (node (lf 101715094462601) (lf 16443154581) (lf 121510733439179) (lf 3309929)) (node (lf 10671579279) (lf 851282596235411612) (lf 1908965) (lf 102265185058846))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 7315529805) (lf 134706483585203)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 5973385299) (lf 8658034753)) (node (lf 50031738740763) (lf 66524279136281) (lf 123709890978005) (lf 105562780467216)) (node (lf 53328528777241) (lf 12953559225) (lf 62129454243913) (lf 442403))) (node (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 32438747488267) (lf 423382350740144142) (lf 1117027413064843444)) (node (lf 99516339658901) (lf 8855301943827497320616) (lf 423386749323591702) (lf 3227941)) (node (lf 6862900449933387776138) (lf 33539064487979) (lf 6376087639) (lf 102264782405656)) (node (lf 123708011454623) (lf 1876173) (lf 1925227) (lf 15704809578)))) (node (node (node (node (lf 11208302727) (lf 133052584837166) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 7047094345) (lf 132507057627309)) (node (node (lf 96217938927759) (lf 136353804124246) (lf 96217938927759) (lf 96217938927759)) (lf 12684992683) (lf 123709085524113) (lf 8255332411)) (node (lf 118208171532423) (lf 4094107701) (lf 66526963769417) (lf 3211601)) (node (lf 6936696433977169445004) (lf 4362575925) (lf 63229100089443) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (lf 56628540203047) (lf 99740291233316286277107722) (lf 132506990543024)) (node (node (lf 114910844559503) (lf 15436914790) (lf 114910844559503) (lf 114910844559503)) (lf 11879702699) (lf 102158438020455122562727954) (lf 549502933462122556)) (node (lf 720660063086346376) (lf 30790016974870) (lf 120960977617098) (lf 3309941)) (node (lf 18144022470681) (lf 1532079) (lf 57181517660230) (lf 117658348077086))) (node (node (node (lf 13624270987) (lf 123158187999296) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 14832738507) (lf 134156727763122)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 97318524526737) (lf 5973385237) (lf 3162371)) (node (lf 102814874558611) (lf 94300641405253634983526424) (lf 121510733389981) (lf 123154966773776)) (node (lf 35736342700049) (lf 12953460897) (lf 136905372803303) (lf 12885426211))) (node (node (node (lf 1171471) (lf 15033172046) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 53331750412365) (lf 576527280542384184)) (node (lf 1237015) (lf 32439284424723) (lf 14430126278) (lf 3162411)) (node (lf 1286173) (lf 549472143847866394) (lf 6376054815) (lf 119856968712216)) (node (lf 106113677893777) (lf 47834058006599) (lf 549498535348551754) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 123708011454617) (lf 127008023060679) (lf 130307900137643)) (node (node (lf 43432789794827) (lf 16107044942) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 62128917192783) (lf 136905574121656)) (node (lf 30238650327059) (lf 133602810945683) (lf 53332287348821) (lf 3211577)) (node (lf 88521223397525) (lf 12550824107) (lf 4722803383716721393696) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 639030) (lf 11208417415) (lf 11208417415)) (lf 1482921) (lf 13490512009) (lf 576522881959002192)) (node (node (lf 783713206245908614) (lf 131956025983066) (lf 783713206245908614) (lf 783713206245908614)) (lf 12684992653) (lf 1080978823225868432) (lf 8255348797)) (node (lf 2066179465188917542920) (lf 12148170901) (lf 103972048137830297449857048) (lf 3277145)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 1089997568963535010) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 783718705347707014) (lf 128657491853515) (lf 63228563054643)) (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189365777) (lf 133605361377491) (lf 8590934110)) (node (lf 1269787) (lf 31339772813337) (lf 1810525) (lf 83572547584016)) (node (lf 35736342749209) (lf 35738222010417) (lf 127558852821190) (lf 126454441230366))) (node (node (node (lf 15944059559947) (lf 131954281152576) (lf 15944059559947) (lf 15944059559947)) (lf 15637815465) (lf 14027432077) (lf 112434528969722038816768052)) (node (lf 14161436819) (lf 132504104607917) (lf 16443482325) (lf 3326211)) (node (lf 102815008776339) (lf 136902151184553) (lf 1008927827197264028) (lf 133050571571216)) (node (lf 88521357631641) (lf 680003) (lf 136905372803273) (lf 14362632278)))) (node (node (node (node (lf 1335435) (lf 119858445107246) (lf 1335435) (lf 1335435)) (lf 352291) (lf 126458200129735) (lf 129207784521898)) (node (node (lf 43433863536647) (lf 123159664394326) (lf 43433863536647) (lf 43433863536647)) (lf 8633859947400709554314) (lf 62128917192777) (lf 136905574121656)) (node (lf 47832446984199) (lf 1089970077883973778) (lf 53332287348761) (lf 3227973)) (node (lf 121506572230805) (lf 846779546229620890) (lf 15101296848) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 827446) (lf 13745036271623) (lf 13745036271623)) (lf 1876149) (lf 1044949476249747592) (lf 132507057856721)) (node (node (lf 44533509398537) (lf 15369764960) (lf 44533509398537) (lf 44533509398537)) (lf 1433647) (lf 1728595) (lf 8658001981)) (node (lf 84122774184073) (lf 16443187381) (lf 4501428942933745877018) (lf 3309923)) (node (lf 10805829783) (lf 106115557138589) (lf 893029) (lf 10940039198))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 5436448843) (lf 549502383035138098)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 981902380739747986) (lf 1056833)) (node (lf 50031738724379) (lf 66524816023607) (lf 6510321741) (lf 95667175669776)) (node (lf 53330676293663) (lf 576496490458316832) (lf 127008761233574) (lf 136350046027806))) (node (node (node (lf 95118293049483) (lf 14362001475) (lf 95118293049483) (lf 95118293049483)) (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 136905641074869)) (node (lf 46731190542357) (lf 132503030800529) (lf 1761367) (lf 3178785)) (node (lf 120409073901723) (lf 1116998273120764072) (lf 6510338135) (lf 10939990040)) (node (lf 106113677910169) (lf 1745097) (lf 8855486620552901755048) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 126455514972206) (lf 1543626759) (lf 1543626759)) (lf 1400995) (lf 5436416071) (lf 132507057873101)) (node (node (lf 96216999387275) (lf 128657222615126) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 123709085556881) (lf 1007675)) (node (lf 118208171548823) (lf 3825639475) (lf 66526963769429) (lf 3162443)) (node (lf 121506572181645) (lf 4094124085) (lf 15101198496) (lf 105563585773596))) (node (node (node (lf 92919001325703) (lf 16107044918) (lf 92919001325703) (lf 92919001325703)) (lf 56628003282983) (lf 50033081278475) (lf 132506990739664)) (node (node (lf 97316511015053) (lf 133055940280416) (lf 97316511015053) (lf 97316511015053)) (lf 26391433494542) (lf 50033618214931) (lf 576527830298230844)) (node (lf 101715631349909) (lf 9002857885867424759956) (lf 121510733439131) (lf 3342697)) (node (lf 10671546511) (lf 1581243) (lf 1941733) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 12885540928) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 5436448781) (lf 133605898215603)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 6241820755) (lf 8657969249)) (node (lf 87421711769747) (lf 35737953542169) (lf 123709890977997) (lf 9664315408)) (node (lf 35736342732817) (lf 12953559201) (lf 108807456308923179341512744) (lf 1335350))) (node (node (node (lf 112711552966797) (lf 16643981379) (lf 112711552966797) (lf 112711552966797)) (lf 58827831894059) (lf 423382350740111374) (lf 2039929)) (node (lf 117108525703317) (lf 8855234388183685070992) (lf 423386749323493398) (lf 3260709)) (node (lf 8043618172539944263826) (lf 67624059232307) (lf 6376087631) (lf 105563317338136)) (node (lf 88521223381137) (lf 1876181) (lf 59930565173323) (lf 16107044899)))) (node (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 5436416009) (lf 1080994218402152620)) (node (node (lf 96217938911371) (lf 123159932829786) (lf 96217938911371) (lf 96217938911371)) (lf 11611234445) (lf 132505178546321) (lf 8255266907)) (node (lf 711652314142883974) (lf 3825639445) (lf 53332287234073) (lf 3244369)) (node (lf 8117288054694580748428) (lf 4362575917) (lf 106994141352965631956762658) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 12482797626) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196615) (lf 129207314784459) (lf 132506722107568)) (node (node (lf 97316510998665) (lf 15704342629) (lf 97316510998665) (lf 97316510998665)) (lf 11879702695) (lf 120410953392339) (lf 576524531226345532)) (node (lf 828750302635278484) (lf 30790016876566) (lf 990912328639266970) (lf 3342709)) (node (lf 18144022470673) (lf 1532063) (lf 57181517660198) (lf 119857371365406))) (node (node (node (lf 11476885643) (lf 12885729344) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 15906480331) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 7852499029) (lf 3187075)) (node (lf 120407060603027) (lf 106115288703129) (lf 123709890928797) (lf 15369109520)) (node (lf 53328528744465) (lf 106115288670369) (lf 132506789404873) (lf 12886237248))) (node (node (node (lf 25840603766799) (lf 827470) (lf 25840603766799) (lf 25840603766799)) (lf 129205167038635) (lf 62127843434573) (lf 576527280542253112)) (node (lf 17044108140551) (lf 63225878470707) (lf 118211594469526) (lf 3244331)) (node (lf 2213753419977885646860) (lf 549472143847800858) (lf 6375989279) (lf 123155503644696)) (node (lf 123705863938193) (lf 56630151028807) (lf 549498535348551722) (lf 16643981347))))) (node (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 118210990497927) (lf 129758144512202)) (node (node (lf 43433863536651) (lf 16241279054) (lf 43433863536651) (lf 43433863536651)) (lf 129205167022219) (lf 53331750412305) (lf 16712106168)) (node (lf 47832446984211) (lf 133603213598867) (lf 48934106603545) (lf 3350935)) (node (lf 121506840682651) (lf 12550824091) (lf 4722803383716721328160) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 14362001462) (lf 13355901063) (lf 13355901063)) (lf 1876137) (lf 15638077641) (lf 576522881959002160)) (node (node (lf 783713206178758790) (lf 133055537627226) (lf 783713206178758790) (lf 783713206178758790)) (lf 15906349229) (lf 1080987069898653840) (lf 8255283293)) (node (lf 3246771085906328846344) (lf 16443154611) (lf 1794139) (lf 3293529)) (node (lf 1302559) (lf 106115557187741) (lf 1089999767986790562) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 1035923583082487970) (lf 119860459298954) (lf 549502933931933778)) (node (node (lf 7674638256168252850316) (lf 16242221170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 120410953375891) (lf 1056889)) (node (lf 17044376608779) (lf 66524279136309) (lf 6510321755) (lf 85771570872336)) (node (lf 53328528793625) (lf 35738222010401) (lf 127558852821158) (lf 128653464518686))) (node (node (node (lf 24740957921293) (lf 133053792796736) (lf 24740957921293) (lf 24740957921293)) (lf 12416524425) (lf 15906611405) (lf 136905641320661)) (node (lf 7748434236364146507923) (lf 132503030833297) (lf 14832803989) (lf 3350935)) (node (lf 120407194820755) (lf 136902151184537) (lf 995415378645057692) (lf 136349106503696)) (node (lf 88521357631633) (lf 811075) (lf 136905372803241) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 123156980039726) (lf 1335443) (lf 1335443)) (lf 417827) (lf 117661167575174) (lf 1941613)) (node (node (lf 43433863667727) (lf 14362124374) (lf 43433863667727) (lf 43433863667727)) (lf 3288703019) (lf 62128917192721) (lf 1007731)) (node (lf 87421443301523) (lf 8929061900174174208146) (lf 66526426882121) (lf 3260741)) (node (lf 103914386186381) (lf 1548349) (lf 123709823778976) (lf 95667980976156))) (node (node (node (lf 22541666230281) (lf 1876022) (lf 22541666230281) (lf 22541666230281)) (lf 1026919682631073954) (lf 1663051) (lf 132507057856689)) (node (node (lf 1771031555610981269512) (lf 126458870415456) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 26941189349415) (lf 50033618231379) (lf 8657936445)) (node (lf 101715094462613) (lf 12685058197) (lf 4501428942933745811482) (lf 3342691)) (node (lf 10805829775) (lf 106115557073053) (lf 958565) (lf 95668115193886))) (node (node (node (lf 2730307288387953983499) (lf 131953878499386) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 3825541159) (lf 6241755211) (lf 134706483716307)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 62125695688721) (lf 1089990970819895442) (lf 8658034801)) (node (lf 32437673615379) (lf 31339772715033) (lf 6510321693) (lf 9664118800)) (node (lf 18143888220177) (lf 576496490458251296) (lf 1908841) (lf 11677319203))) (node (node (node (lf 112710479093899) (lf 15704342595) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 44535523139655) (lf 1117027414004498644)) (node (lf 86321931657363) (lf 132504104607889) (lf 48934106587207) (lf 3178789)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 6510338127) (lf 95667712540696)) (node (lf 123705863954585) (lf 1876169) (lf 9150634525732254580904) (lf 15436374118)))) (node (node (node (node (lf 2582715319200744800263) (lf 128654538260526) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1466531) (lf 7047028807) (lf 132507057873069)) (node (node (lf 87420906365063) (lf 131955757547606) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 132505178579089) (lf 8255332459)) (node (lf 118207768879239) (lf 4094074931) (lf 53332287332377) (lf 3244363)) (node (lf 121508719730837) (lf 33539064438813) (lf 123709823778976) (lf 10469621788))) (node (node (node (lf 110511187370119) (lf 16241279030) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 99739700883462732043010058) (lf 132506990739632)) (node (node (lf 97316511015049) (lf 136354475212896) (lf 97316511015049) (lf 97316511015049)) (lf 25841342136334) (lf 63228026183699) (lf 576527830298099772)) (node (lf 101715094446217) (lf 31339772796967) (lf 121510733373595) (lf 3285391)) (node (lf 720663361889681550) (lf 1581231) (lf 2007269) (lf 10603749406))) (node (node (node (lf 10403045515) (lf 117660629778496) (lf 10403045515) (lf 10403045515)) (lf 7046897705) (lf 7315628109) (lf 134156727894226)) (node (node (lf 12013707411) (lf 133056611369066) (lf 12013707411) (lf 12013707411)) (lf 91882494649641645356941328) (lf 6241853525) (lf 8657969217)) (node (lf 87421711769739) (lf 66524816023605) (lf 123709890977949) (lf 117657408552976)) (node (lf 53328528777233) (lf 12953526449) (lf 108807751456828358694338600) (lf 12482723875))) (node (node (node (lf 918828891648401546) (lf 14362001486) (lf 918828891648401546) (lf 918828891648401546)) (lf 90068884532266470469812234) (lf 423381800648753166) (lf 66527500640313)) (node (lf 954862087250813074) (lf 1466419) (lf 423386199232135190) (lf 3309861)) (node (lf 8043618172539944263818) (lf 67623924949035) (lf 6376087583) (lf 10201186328)) (node (lf 106113677893785) (lf 125358554317000) (lf 67627280851019) (lf 16107462768)))) (node (node (node (node (lf 10134610055) (lf 12482723894) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 7047159881) (lf 1067481769849749676)) (node (node (lf 96217938911367) (lf 15369715802) (lf 96217938911367) (lf 96217938911367)) (lf 15906218155) (lf 132506252353681) (lf 8255266875)) (node (lf 963853893275631750) (lf 7852236853) (lf 66526963769369) (lf 3162451)) (node (lf 8117414157133615939732) (lf 4362575901) (lf 106994141370980030466244642) (lf 15369207836))) (node (node (node (lf 110512261243017) (lf 12482887738) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 120410282221707) (lf 1085497268139327664)) (node (node (lf 114910844559501) (lf 15705350250) (lf 114910844559501) (lf 114910844559501)) (lf 11745452199) (lf 133605092925651) (lf 1056891)) (node (lf 828746454143238280) (lf 30239925518358) (lf 120960977617050) (lf 3252619)) (node (lf 35736342749213) (lf 1433759) (lf 57181517430822) (lf 123155906297886))) (node (node (node (lf 13624369291) (lf 15369502784) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 13758980237) (lf 133605831098546)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 14832804051) (lf 3195139)) (node (lf 102814874558603) (lf 136902151184565) (lf 123709890863261) (lf 126453501706256)) (node (lf 53330676293657) (lf 869298094524989600) (lf 132506789404841) (lf 639011))) (node (node (node (lf 43432789811215) (lf 1876046) (lf 43432789811215) (lf 43432789811215)) (lf 129204227498123) (lf 44535523155985) (lf 576527279736946744)) (node (lf 30238650343447) (lf 92487031319405306755432466) (lf 14430126230) (lf 3244337)) (node (lf 3394345040695296950284) (lf 549471593488007194) (lf 1843297) (lf 15369175064)) (node (lf 123708011454621) (lf 56630687948871) (lf 549498535348355114) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2012470c4c509f5 0x1d4a471c2cf05aa 0x238e471874d059a 0x2396242856f08e1) (w 0x18aa473c3f909f5 0x1f415948e991c6 0x23b616583d091d7 0x22da477c23b0b81)) (q (w 0xf3a478c8af0ba2 0xb541e848f38722 0x19ea47bc34b11eb 0x16842e248f9869a) (w 0x23f62e8867891f7 0x162247fc35907a1 0xce2480c1cd0ae2 0x97c2f84339869a))) (q (q (w 0x241623683f69207 0x181a483c23b0561 0xb341e849098c9e 0x1ebc14187b29217) (w 0x243e2e78678921b 0x210a488c1170a01 0x23a2489c69d0d3e 0x9d415948e98ba2)) (q (w 0x7340e4875a922b 0x162433b862a922f 0xc1c008491987a2 0x1d04380491b842e) (w 0xf2e1c983ca8e03 0xac248ec32d0ce5 0x1084280491f859a 0x248e2e885be9243)))) (q (q (q (w 0x1042492c5d10cfd 0xc8418449278842 0x24ae1c983cc9253 0x24b61dc83b70f5d) (w 0x42497c1f90f7d 0xd9c34649318fca 0x24ce2d985b71196 0x161a49ac4990b29)) (q (w 0x15cc3de49378ae2 0x5740b080109273 0x24f634988429277 0x24fe3ec893b1085) (w 0x57c3f3c7e70021 0x24fe49f816302b6 0x424a0c7dd0021 0x1f6400847eb8fd6))) (q (q (w 0xfa437387128fb3 0x15e444549438df2 0x15e444649458aea 0x15b442b49478ade) (w 0x2c0ba494990b6 0x15ec43b417582ee 0x15e43dd41778f72 0x420bbc1770afa)) (q (w 0x423f6c3f70fda 0x424a5c16702d6 0xd3444d47d58faa 0x20e24a6c857104e) (w 0x253e41588270a16 0x22da4a8c3670285 0x254e415885b069a 0x86c38287430de1))))) (q (q (q (q (w 0x255634786b68e0b 0x1bd417f86e10e05 0x22443f2822e8dc3 0x1f9638483e88e07) (w 0x1b9e10d86e70df1 0xc761f4831d0e26 0x20ea37cc0df0a7d 0x16dc32c4957877a)) (q (w 0xef440f49598b62 0x21142b6884092b7 0xa0e141860a92bb 0x18224afc0e10021) (w 0x15b42c349618b42 0x1b34363886892c7 0x225c2ed889292cb 0x1b2c36388b692cf))) (q (q (w 0x1b3c36a88b692d3 0x25b6364878492d7 0xcbc273819701f1 0x25be23a8808865f) (w 0x244c42686a11145 0x20242be87ae9227 0x24e649c87ba92e3 0x24e42bd85771115)) (q (w 0x25ce34786c49273 0x1e8a4bac39f0f1d 0x15f44444977873e 0x1c141ad49798f9a) (w 0x1c163e8801086b7 0x6723f0c7e10021 0x16dc32b497b8ab6 0x130427f497d8b62)))) (q (q (q (w 0x96412f863c92ff 0x18dc21385ee9303 0x1b4446e49838c76 0x1a124b5c96b1166) (w 0x20724c2c5b30b6e 0x22724c3c80b0a16 0x182a4c4c79d0a92 0x18824c5c29b054e)) (q (w 0xf324c6c5b508c6 0x9d41be498f873e 0x8a41b749918732 0x1f415b49938446) (w 0xbf41bd49958476 0x14c02c80c0932f 0x266e30786369333 0x267630885d10c49))) (q (q (w 0x267e111822906d9 0x91a4d0c26105e1 0xe7c4aa424784b6 0x8ec45049a38a9e) (w 0x1b044d149a59052 0x269e30886b29347 0x10b24d4c2fd0c91 0x16d430f49ab84d2)) (q (w 0x2676360899c935b 0xada4d7c3990d71 0x15d444e49b184de 0x1d0436d49b390f6) (w 0x86c00186ef136b 0x26e607f833c936f 0xad24ddc2c10c75 0x7b43bb49bd8582)))))) (q (q (q (q (q (w 0xd3443149bf90aa 0xb2c15949c191b2 0x1b7436d80029387 0x1b7630886b88db7) (w 0xcf24e2c6630c95 0xb041e749c786a6 0x272e360892a9393 0xbdc19d49cd8696)) (q (w 0x2746118833c939f 0x1e224e9c2c107a1 0x20724eac34b069a 0x20124ebc85304ea) (w 0x1e5a4ecc801069a 0x198c2b788551346 0x22d42b788869347 0x20ac2b7882493b7))) (q (q (w 0x22dc2b7888893bb 0x27860b6853e93bf 0x26cc2b5856f10f1 0x278e11d833c9367) (w 0x1daa4f2c3530cf9 0x8ec15b49e786a6 0x27ae1cc86b693d3 0x25264a4834b0ef1)) (q (w 0x169610c85b10b49 0x27b602e805f0c19 0x254c1a981ed0ef9 0x109c25141ed916e) (w 0x18324f7c6370c76 0x21da4f8c05900b6 0x1ee24f9c87b0ada 0x1efa4fac56f0ae2)))) (q (q (q (w 0x27d64fa887b0afa 0x27de36083910799 0x18a24fcc34d0f69 0xb3c15949fb8c1e) (w 0x251e4a389f293fb 0xcea4f9c23b0569 0x28061a989ff81fe 0x14fa501c2fd0675)) (q (w 0x15bc3f04a0582de 0xba40604a078fd6 0x22bc2b788809413 0xd4c2b789be9417) (w 0x7b64ef81ed069a 0x1c5238fc7410e3d 0x1b0447a47158e82 0x20641658762937f))) (q (q (w 0x283e15682cd141b 0xac2506c8e31419 0xd4c4344a1184ea 0x285626285429427) (w 0x150250bc6110c51 0x15541fb4a198aaa 0x28762aa853a9437 0x19ea50fc3990f29)) (q (w 0x154c2c64a218ba2 0x198c34188689447 0x131c27f4a258cc2 0x28a62b78854944f) (w 0x18d431d82650bdd 0x28b627f88569457 0xfda517c1e90b25 0x163428084590842))))) (q (q (q (q (w 0x215c27f84bd0a66 0x15d42bc885b10b2 0x26ea518c85f0ade 0x116c29f49bb8c1e) (w 0x28c651888549467 0x215251ac60f0d65 0x140451bc8570af2 0x28a6514885a9473)) (q (w 0x216451dc57510a9 0x28fe26f83f6947b 0x1a0c345832d0ce1 0x1ed42be88549483) (w 0x291607184fe9487 0x163450dc5531435 0x215c4a58407148f 0x21542be85790f6a))) (q (q (w 0x216451c87dd10be 0x1b0c36089ea8fbb 0x28544338a2512ae 0x155c3ca85451462) (w 0xfdc5218a390846 0x28dc42f85530aaa 0x1f742a087dd10b2 0x1f7651d8a3110b2)) (q (w 0x21642a081ab0b21 0x255e04082b29297 0x28c442a85751295 0x15cc516494b9486) (w 0xfdc26f855310b2 0x1f74210894b08c2 0x1f765148a3910be 0x192e36182fd0c95)))) (q (q (q (w 0x165432584271449 0x219c1de81ad1076 0x154c1fb84ad098a 0x208442f8a290aaa) (w 0x1f7442a857d0f6a 0x1f740d685949297 0x1ed44a584fb0842 0x15541fb88550afa)) (q (w 0x252e514885f0aa6 0x1ed44f5c1ad0b21 0x252c51488550afa 0x173c34547dd8fba) (w 0x8ec4e3494b8682 0x1a1c13485ec938f 0x1f7451e4a258d06 0x9142e347dd946e))) (q (q (w 0x1db63b680109453 0x28b643f8575113d 0xfa400189b50e11 0x3a4018802d0e13) (w 0x73c094812b01da 0xbe417d89b6936b 0x28de19886729463 0x28e603683af0335)) (q (w 0x28ee44485751151 0x28f627f84df0b21 0xfda10ec21d0021 0x16dc5204a438932) (w 0x109c1fb4a498d06 0x20a42ba88249497 0x1ddc2ba877a949b 0x29462cc8658949f))))))) (q (q (q (q (q (q (w 0x294e2ca84610b21 0x251443c857310ed 0x295616782b4928b 0x295e448857910fd) (w 0x22524a1c9430435 0x1d5252cc8830af2 0x202a52dc7570af2 0x221252ec8090af2)) (q (w 0xcfa52fc8970af2 0x1b041e84a618476 0x202c2b9880c94c7 0x20041a5876e8ae7) (w 0x299e2a486b894cb 0xfda2d1c5b10b45 0x22c201ec227007a 0x203a534c8830ade))) (q (q (w 0x1592535c8090ade 0x16222b1c56307e2 0x131427f4565891e 0x29be272865694db) (w 0x2022538c4c30a7e 0x29ce2d0881507fe 0x161253ac5570a7d 0x29de36186bf0a1a)) (q (w 0x29e634182690d0d 0x86a53dc07d0e9d 0xc6432186e18dc2 0x190e51985428633) (w 0x15ac519c6cb0d89 0x10c421a870894fb 0x109c21085ca94ff 0x2a0e2d086569503)))) (q (q (q (w 0x1122542c14906f9 0x2a1e29f853b00be 0xf324c7c6cd131d 0x7f42524a898da6) (w 0xfc41f6858d0b22 0x187e233861e9517 0x18da546c6d70d89 0x12142394a8f85d6)) (q (w 0x1a4430885fa9523 0x7421280428bf7 0x2a4e2ed863c8087 0x1c2254ac1530a5d) (w 0x290a257c4b5095e 0x52c29747098926 0x187a521c69d0866 0x2a5e31e86350546))) (q (q (w 0x2a661fb84bd088d 0x2a6e3a281bd0ed1 0x189254ec8e307a1 0x17c2246c5d3091a) (w 0x19ac333822f0c2e 0x2a7e24384728ba7 0x8ba550c47908e1 0x29e451283210c2e)) (q (w 0x42c27a4aa38d0e 0x2a9e34986c4954b 0x171a554c06b00c5 0x12042c44aab8bbe) (w 0x2abe2a38584955b 0x1e3a558c5cf0b75 0x1ad42a4838f0346 0xffc27a4ab38d66))))) (q (q (q (q (w 0x2ade2a386b2956b 0xfa255cc54f0b09 0x1a5436247138e26 0x2af601981389577) (w 0x2aaa55fcaa51001 0x2b0611786210482 0x1714561c0290b8d 0x19ac56082230ba6)) (q (w 0x2b161f885a10cae 0x2064563c5d10b75 0x19843078ab69593 0x16642dd4ab78d26) (w 0x2b2656488149597 0xe4c566c1df0799 0x2b464968804959f 0x200a569c62d0d05))) (q (q (w 0x1b1256ac8050726 0x2b663498ad78aea 0x202256dc2871235 0x2b764068ad995b2) (w 0x1d343d7807f12dd 0x163410181ef08f2 0xdea56fc8090b22 0x5c440186950732)) (q (w 0x51417b80e10022 0x196c3e8893b0f1e 0x2b742a1853b09ca 0x2b7620884fa9277) (w 0x2032570c3bd0f5d 0x1a4c5594ae3954e 0x2b9602a805f1567 0x14fa573c57315c5)))) (q (q (q (w 0x2b74573844312be 0x1f4432b865f09ca 0x11c249dc93b0c06 0x11e43124ae987fe) (w 0x13ec01384fe95d7 0x2bbe49d8ae715db 0x1ebc49683bd15a9 0x2bc655d880295ab)) (q (w 0x203c2b68af3870e 0x1394576865b1016 0x24ec2a1853b0aa6 0x29745794af595de) (w 0x180c32f8a7115da 0x24ee49d8aef15ea 0x2a22577c51313c9 0xe2c1444af392ea))) (q (q (w 0x2bde56d830895eb 0x4457b8ae50c19 0x2b1430784ff01ba 0x19ac33087d11026) (w 0x195c32f84e509d2 0x28a2572c93b0b42 0x174e2d082230ba6 0x8bc2ef840f0b89)) (q (w 0x203457285d30c42 0x1f444098ac507e2 0x24ec2d086570cd6 0x14ec02f895e8ba7) (w 0x197c27285d314e2 0x24ec2d08ac50cae 0x2a8a2e9c8130fa2 0x199c32b865b0b42)))))) (q (q (q (q (q (w 0x1f442e986c7103a 0x2bb456e45d39026 0x257e33086b29277 0x2064514c6c90d89) (w 0x18542b586931547 0x2b1640985d307ee 0x189256ec4850c51 0x16344074ae58b9e)) (q (w 0xfdc2338463158a 0x1632562c5d31026 0xfdc57bc46308ce 0x2bee08084f495f3) (w 0x203257ac05d15e9 0x119c22e8ac50a76 0x174e40985d307ee 0x2892562c1530a59))) (q (q (w 0x2b5c4044afd89c2 0x13c256bc6930d96 0x2b5c4074aff87fe 0x2c0e2b684f09603) (w 0xfdc30a856d1545 0x131440588130986 0x203c2e98b01101a 0x153c0e085869547)) (q (w 0x5b40b187af0f1e 0x121455186951006 0x1314405856d1012 0x11742a086151032) (w 0x130c1fb86cb08ce 0x204c2e98b01101a 0x12fc57c4aa3901e 0x2bdc57e83f695f3)))) (q (q (q (w 0x2bf640985d31546 0x138426f8ad30b19 0x204c57e861507ee 0x1dba57ecaa30ba6) (w 0x12243124b018406 0x2c1e57b8aa2960b 0x18342a4842f0a55 0x137c2c64b098f1e)) (q (w 0x2a8c583881307ee 0x20642e88aeb0ba6 0x2bf440e86c70c1e 0x12fc5734aa3902a) (w 0x2a8c30a83f70986 0x204c57e881d0d8e 0x12142c14aa38ba6 0x183257ec80915d7))) (q (q (w 0x1884295829f085e 0x96c3454b0787e2 0x24a2585c5e30b8e 0x19a432c8687070a) (w 0x204c3e88b0b045e 0xfdc22e86190c1a 0xfdc30c822e961b 0x1a1c587c4e10cd2)) (q (w 0x1832588c5a11616 0x2bd42a04b138512 0x117423386190c1a 0x2bd62d084c307ee) (w 0x2c32386c70d07d1 0x3944098aa30b42 0x2adc32c8b070ba6 0x1684256856b0a8e))))) (q (q (q (q (w 0x204c2e986931546 0xaa40d18b08956f 0x137c1c383850702 0x1334184822f09c6) (w 0x2c3c32c80e50642 0x2be45858b110ae6 0x149c3498ab7101e 0x174c55185a1095a)) (q (w 0x4255bc7d11026 0x178c02e85c70482 0x119c587860d0a82 0x2bd41fb865908ba) (w 0x2adc40684c30996 0x16842e988130fa2 0x15ac57e4ab79546 0x102c1224afd8a8e))) (q (q (w 0x2c1e2f885c50b8e 0x8943e883850611 0x13244af8659160e 0x1a4c2a38afd130e) (w 0x1f441fb845d0c1a 0x16842e9860f1026 0x257e55b88191546 0x2bf62e38029081d)) (q (w 0x88c2f88b078b8a 0x18942e78b069613 0x20643078809090a 0x16842e9895f097e) (w 0x240c2e6495f9546 0x198455949038b8a 0x38c07280d90cb2 0xfdc266846708d6)))) (q (q (q (w 0x16842e9860f1026 0x2c0a559c5271546 0x2034262880b130e 0xfe42e984ad12be) (w 0x2a8c2d08ab71206 0x204c57c495f9026 0x203c5598af98ba6 0x2c243104ab392be)) (q (w 0x203c57c8ab307e2 0x2a8c40985a112be 0x17c4561495f956e 0x19cc02e82250022) (w 0x119c32c860d0a82 0x132c1fb8af508ba 0x240c4af880d0986 0x174c40987d1156e))) (q (q (w 0x1a0a4afcaa30b42 0x111c5894ab38bb6 0x103c12285cc956f 0x8bc1818ab7000a) (w 0x19642d08b070bbe 0xfdc26184bf09c2 0x1f444af86170c2a 0x2a8c2d085d31026)) (q (w 0x2ade270868292bf 0x206430a85db07ee 0x257c363881d0d92 0x174e2e988131546) (w 0x161a4afc1450a59 0x10bc3054aa38a8e 0x2bd64c788049587 0x2be6401815306fd)))))))) (q (q (q (q (q (q (q (w 0x2c0e405856d154d 0x258a584c0330185 0x200c0b687af0382 0x202424286c50d2a) (w 0x14ec2a2855b0f1e 0x2c0c4068643087a 0x206440983f70ada 0x297455349639016)) (q (w 0x2c0e40c86c91276 0x203450ec43d1439 0xfdc4b1880f1606 0x2064364893b1026) (w 0x1c4638883e892c7 0x195c32f83270ce5 0x2c360f98a529607 0x2c3e1ac81d10799))) (q (q (w 0x2b460e381df15a1 0x16ec2e082510bb1 0x110414c828884a3 0x197c3038609070a) (w 0x24ec40583ff1596 0x124c31a863b0b9e 0x1f444048ad7101e 0x204c1fb88150ba6)) (q (w 0x1fc2394ad792c6 0x2c4e36686c49623 0x18ea58ac6d10b05 0x17423082890532) (w 0x2c5e321853b0712 0x2c5a58cc07f08e9 0x203421e860b0fa2 0x204c1fb896315ae)))) (q (q (q (w 0x42c19d49638ba6 0x2c5e0b8854295af 0x1642558cab10d05 0x2ac258dc68707b2) (w 0x24ec405880907fe 0xe2c5784b1d902a 0x2392578c60b0a86 0x166458e4b1f87fe)) (q (w 0x2c764b186670cae 0x16ea54ac6a11529 0x28ac40c4b2187fe 0x261c58a88fd08f2) (w 0x174c40985471276 0x198458e881d102a 0x2a865508a2a91fb 0x202c1ff88e51032))) (q (q (w 0x14ec21788091276 0x174c40988fd101a 0x258c2728815163a 0x20141ac8af291fb) (w 0x129410182070ede 0x6e42c683f11516 0x2b7c1044a8b8b22 0x14fc1da83bd02c6)) (q (w 0x1a4c34a880d1006 0xffc545849f0d8a 0x164449d880b1012 0x207447e880f0b1a) (w 0x258c2728815163a 0x258e49d8a5c91fb 0xe1457c48fd91fa 0x1892545c2f704de))))) (q (q (q (q (w 0x2b541bc46138c26 0x9bc1c28a8b1006 0x13aa545c69305ee 0x2a845644adf81ea) (w 0x204c1ff8af1085e 0x24ec4058815103a 0x174c553880d1012 0x195c2cc865b163a)) (q (w 0x111a47ec96311fa 0x258e304860700c2 0x2c7440e86c711f9 0x3841c5830891fb) (w 0x1843e884470a7e 0x197c19383f109ca 0x11642c64aa18cae 0xfdc579c45b15e3))) (q (q (w 0x168430388131542 0x2be62e988fd12c2 0x20745838987121d 0x29c4070801115da) (w 0x199c32f86610fa2 0xfc403084470cae 0x2a2c40647d1901e 0x181c3e88960921f)) (q (w 0x2be447e85d30b42 0xfdc21e890e8fa3 0x197c30388130fa2 0x174c47e89610b42) (w 0x243e2ed86348fa3 0x116458186c91032 0x2a2e4098aa107ee 0x1f42550c6cb101d)))) (q (q (q (w 0x16844b086071516 0xf423e8c5d311fa 0x8642d148fd8696 0xc3e10b830e8b47) (w 0x922122c2130489 0x16dc33742498426 0x19c62db86708cdf 0xc322d3c2190b4d)) (q (w 0x854144430d842e 0xa2e10a828a8513 0xc42146c2150519 0x85c1854311842e) (w 0xc2610b83088617 0x19ca48ec5b71239 0x16cc2f646738b6e 0x17c62d985f08bdb))) (q (q (w 0x1872310c5b50c41 0x16cc2f7461d8b6a 0x24a610b89288bdf 0x91a506c3c31419) (w 0x139451b42478426 0x17562d585d4946f 0x10ea480c6d91201 0xf8c21c443b87c6)) (q (w 0x10de1f184368873 0x175a13bc20d04ed 0x16ac2ec45d78b56 0x19962d786648bb3) (w 0x12ea17fc20f05fd 0xf9425c44bb87ca 0x1676108859c8973 0x25fa2cfc2110b3d)))))) (q (q (q (q (q (w 0x8144a8497f8222 0x7b60f689f492a3 0x26422b2c6d50ac9 0x1a4c53e49918d2a) (w 0xc662d7831894fb 0x29fa2d7c56d09e9 0x1a4c2954a7f87c6 0x2be636c85849517)) (q (w 0x2aba58ac56f0b11 0xf94257456b8ad6 0x2abe2be8b18895f 0x246258cc6cd12e5) (w 0x25c44b749198da6 0x2b060048ac092df 0xa371c6e30005 0x1b7c00146e58dca))) (q (q (w 0x1b7e377821a8007 0x86a377c6f10435 0x1bd410d46f18de6 0x86e37b821a8de7) (w 0xfa237ac70b07d1 0x1d0439543e98e1e 0x1bee3a086fa8def 0x1bba001c7430005)) (q (w 0x1d0c37a46ef8e86 0x1bc639f86f08deb 0x1bca385c73f0e19 0x1cdc1f446f38e6e) (w 0x1c36394872287d3 0x1b8a387c7290e4d 0x1ca438846e38e52 0x1b9638386e48e23)))) (q (q (q (w 0x42109c2130021 0x86400842218442 0x85610a80108433 0x4210bc2170021) (w 0x1eb4008421f843e 0x1c8e3f780108e0f 0x42393c7fb0021 0x1e3400847298fee)) (q (w 0x1cde3ff80108e57 0x4239fc7f30021 0x2411740118e96 0x36006822e8013) (w 0x1672007c00f045d 0xf9c2cf422f87ce 0x8be2d4822e87cf 0x169a1f3c5a907cd))) (q (q (w 0x16dc51b459d8b62 0xf2e36683ca8b3f 0xc622d3c56f1521 0x15dc54a4319841e) (w 0x1d0636788e88b53 0x2a922b5c6cb0ad5 0x16d456047438af6 0xffc08184f68e97)) (q (w 0xd9c404876f1002 0x1b3440e88050d0e 0x15cc2568ae70d8e 0x205425f880b0986) (w 0x204c3e883f709c2 0x1eb62ba88088f1b 0x1fbe1ed86cd1009 0x124c31d87f38b2a))))) (q (q (q (q (w 0x174c56c86c91032 0x2b523fbc80d0f1a 0xdf423a874d00fe 0xa742368479092a) (w 0xe2440182890d2a 0x1504137805d028a 0x202421e860b0aaa 0x202c3038a7314ba)) (q (w 0x174c3fb84c5087a 0x111a14ec78d0fa2 0x2bcc03083f70986 0x181c40987d112c2) (w 0xa7614e85d30b42 0x39410b840b0999 0x20242198ae88f1b 0x168c32b47f788f2))) (q (q (w 0x15cc3fb47fb853a 0x163440a880d1016 0xfdc3fd84e51276 0x1fee14e88171026) (w 0x202c14e87f7102d 0x205440983f7097e 0x15cc26f880d0b1a 0x204c1fb87fb097e)) (q (w 0x130c2a98a868ae7 0xa7440983f70ae6 0x3400482168ae7 0x1ffe34e86c48ff7) (w 0x20343d6829d102e 0x28de219852a91d3 0x2002539c4670c75 0x8143d7876f13fe)))) (q (q (q (w 0xbdc3668805161a 0x2074343834114a6 0xa742d186590d8e 0x1962548c57311d2) (w 0x200a54ac4cd01ca 0xe4c1e74aa5876a 0x2b56363881c9583 0xdf429785f90d75)) (q (w 0x5342fcc3990d3a 0x205c2a2855f0f1e 0x2b6640186c10cc2 0x1e3c0a985490bf1) (w 0x164c0f981ff0f5e 0x124c1da880315b2 0x1b243668819100a 0x19842b9829d102e))) (q (q (w 0x203454888e90d82 0x1554578853a8bf3 0x2a4608584f291d3 0x6ac56ccaaf0f5d) (w 0x1d342a0880907fe 0x163423c849508b2 0x202c2aa881514a6 0x15cc2fc88e9098a)) (q (w 0x17e636488188ae7 0x137c5374ae78926 0x1964270865e94df 0x2bc621985fa95d3) (w 0x205c58ec7ff1019 0x154c40687ad1647 0x205c5438b1c964b 0xa7440983f7164a))))))) (q (q (q (q (q (q (w 0x18f415189ac963b 0xd641e64b278c6a 0x2c742618b229653 0x2c7614e881307ee) (w 0x15d425f8a871019 0x2c9458e880914ba 0x2c7640983f7053a 0x1b9a591c6910d89)) (q (w 0x25d41e74b25873a 0xe645334b2b91c6 0x2cb63338ab294cf 0x23fa597c5491485) (w 0x2c42598c76f11c6 0xe7c1e74b118912 0x2cd64e9863a9667 0x3400780090e09))) (q (q (w 0x2ce6256865a966f 0x294259dc2310b95 0x176c54b4a5185ee 0x176c4e4863c967b) (w 0xa7459188169393 0x2cfe1ed863c9647 0x116429d4b418bb6 0x1eb63d6880c9687)) (q (w 0x1c1408d840b0a05 0x14ec21f897102ce 0x155452e84c50c86 0x15cc58e8b230f5a) (w 0x2b522fcc5f9163b 0x204c1fb85f9165a 0x20722fcc573163a 0x1b2440c86c7167a)))) (q (q (q (w 0x2b9c2b9829d1026 0x2c7214ecb1d0bf2 0x1fbc31e4b238d92 0x207459188190bb6) (w 0x2b9c2b985930d8e 0xa7614e8b1d0bf2 0x1b123f7c59b0c8d 0x12dc53f4ae78d32)) (q (w 0x1a64296852f096f 0x15d43fb4a7f8aea 0x166432347f79012 0x2a2e2198a8a963b) (w 0xfdc2a98ae71019 0x1eb414e881b1026 0x2c8e40983f70aa6 0x258c40587f7102d))) (q (q (w 0x166c59047f79276 0xd7c1b28b369643 0x5342964b459026 0x2d261cf86b6968f) (w 0x20125a5c0ff1405 0x2cc60ff81f91662 0x18345a6c29f0c41 0x16643308646969f)) (q (w 0x2d4638887328c8f 0x263a57fcaff1029 0x14b25a9c78f13b2 0x17525aac14b0a92) (w 0x13c2377c6ef0e62 0x36c3824b57895a 0x17c5acc4ff15da 0x12f45adc53b0a7e))))) (q (q (q (q (w 0x2d7e1a083d096bb 0xa744b9c9731035 0x2d8e1ac89be96c3 0x20125b2c43308e1) (w 0x2d744064a9d953a 0xfdc4048a5d0aea 0x2c8e5918b611026 0x2cc60fe81b91661)) (q (w 0x6940d080d501ed 0x201448087ae81ef 0x2cde4098b3696c3 0x13fa5b3c2570ba9) (w 0x37c2674b69822a 0x10145b5c50109f6 0x10142ee85c496db 0x2dc6256852c96df))) (q (q (w 0x14025b9c4050b89 0x16845b74b75880a 0x108c210863496df 0x18ec213863696ef) (w 0x2dee08a850096f3 0x181a5bec5a11605 0x113c2384b7f8b42 0x33c25d444f88a2)) (q (w 0x23ea067c4f109ea 0xfa25c0c5d30bba 0x12b439087d10826 0x201c40884f1019e) (w 0x130c3e84b839036 0x1c125c2c81307ee 0x2d9c33e4b878812 0x10f430346798cf2)))) (q (q (q (w 0xeb40064b678c2a 0x11c4024843a9713 0x117c061404988ea 0x2d6e2628b5a88bf) (w 0x2e125c5c6e70e69 0x17745bf8b8d887a 0x2d5a5c7c8fb1702 0x5842b44b9187f2)) (q (w 0x101427d4b93942a 0x2df41f687d0972b 0x2e543e84b979026 0xfac1f68b929733) (w 0x2e4e26287d10886 0x28524d3c663134d 0x110c2a04b9b82c2 0x2e1a5cfc171173b))) (q (q (w 0x2dfc30685d3050e 0x2e1c5c24ba18b42 0x200c5d0843d0886 0x2e3c5cb86950996) (w 0xa7c1f58620970f 0x16845bf860d0ba6 0x2e861938308971f 0x197c29f865701c2)) (q (w 0x25c0db4ba38b42 0x1e3c3a6811302b2 0x2b440ec81e10ede 0x24b440287af0372) (w 0x12b44008a910b12 0x1743064ad19746 0x2b4438284430a82 0x12142d08ba30996)))))) (q (q (q (q (q (w 0xed41de8b608e0b 0x2e1c40c84850e0a 0x25cc4c3880b0d8a 0x2dfc5c08b8e8e0b) (w 0x202c5cb85331722 0x108c2e34ad1930e 0x2b443824b618b9a 0x12142c4470592e6)) (q (w 0x1c14348881695a3 0xd041e647058d8a 0x2e1e47288189703 0x1eba5c8c6951005) (w 0xffc29f816d157e 0x261c3828b91102a 0x2c520b6c6c51016 0x1ebc0e68b3508f2))) (q (q (w 0xed41de880513b2 0x20744098b030c06 0x2bac40c87d107da 0x58c2a189870a8a) (w 0x1f441f583ed0ad2 0x5b44b98691102e 0x1b1434a88030afe 0x1c1440a83ff16ae)) (q (w 0x20320b6c9871016 0x1b140b687058d26 0x2dfc22d896282db 0x102c28049878b42) (w 0x2afe20383f693b3 0x2c560b68b5b12e5 0x28543018b7709f5 0xfb4581856902c6)))) (q (q (q (w 0x1a4440b87d107d6 0x2cd6262857f1026 0x2c0c2cc88e71591 0x205c3e88b9907da) (w 0x131440e88130d22 0x1a544018973166a 0x1c140b686c5162a 0x3bc073416d8d8a)) (q (w 0x239e384858c8e0b 0x2b26223800b0999 0x2c3a58acb2b1009 0x2c524bac78f12ea) (w 0x1d343c7880503aa 0x2c3c4ba8b00961f 0x184440b4975900a 0x2c5647d88149603))) (q (q (w 0x205431488fb1601 0x109c210874111c6 0x1d0614e84790936 0x184a4bacb3112e9) (w 0x124c591447d88fa 0x2daa309c58d0932 0x2db2580c3ed0842 0x25d42c74b2b87da)) (q (w 0x207430988190e82 0x184e0b6880f12e6 0x24d440c87410b29 0x203c4b9829d103a) (w 0x155c5a9474182da 0x1d040dc8805103a 0x5b60b6880f0c26 0x184e1f585dd164d))))) (q (q (q (q (w 0x2a920b6c16d15c5 0x5b60b686c50d2a 0x5040a180d301f1 0xfb42f28a408e83) (w 0x156c2ac83f692eb 0x18342338b4c954b 0x46c4ec4ae38c0e 0x2cd624285869663)) (q (w 0x12602487150fc9 0x171c2e280290489 0xfda5a9cb0b169b 0x1741444b578bca) (w 0x2db6303860d0c32 0x29025b9c5e116e5 0x176c5598b9189ca 0x2e8e51f893a9733))) (q (q (w 0x2cda5d2c6150c69 0xd9c3454ba784c2 0x2eae2ed8b529753 0x1724012825b0489) (w 0x109c5204bad8a02 0x96c1b54baf87da 0x2ece19886709763 0xda45dac0390281)) (q (w 0x2ee614c82f0976f 0x2eee1f683f11645 0x19c25dec5a50c0d 0x2efe51285ed044a) (w 0x2e9225bc4b1096d 0x108c27d4ba58e12 0x16845a94bc18fa2 0x2f062628bc09787)))) (q (q (q (w 0x2e362f08b8d171d 0xfda5e2c4cb0cbd 0x2dfc57f4bc788c2 0x174c5c284ad087a) (w 0x196a57fc80d0fa2 0x2cda5e4c6690606 0xffc58a4bcb86c2 0x11f40244b1587f2)) (q (w 0xffc57585090a0a 0x188c2428b8d102a 0x202c2e788071022 0x11f640b880d1782) (w 0x1dbc13e8bcb0d0d 0x10f4286860b0c9e 0x2bfc3e885d316ce 0x202c2f385e5170a))) (q (q (w 0x18922e9c80d1782 0x2064242847d0d4e 0x1a4440b85cf0ba6 0x2e1a23ec6951006) (w 0x197c217860316ee 0x2d6448d83f9142a 0x2e4c57687d109f6 0x174e4078b5b098a)) (q (w 0x2b823e8c0710181 0x20142428587039a 0x2bac286876f1752 0x1a5440185d31016) (w 0x11f44068691102e 0x25cc4078aa70d8a 0x185c5d34ae182da 0x2b62575c6350c7a))))))))) (q (q (q (q (q (q (q (q (w 0x18dc173874d077a 0x1dbc1b48b370c2e 0x2bac23c85830a1a 0x2064341868b0cd2) (w 0x174c4058b1515c2 0x200c3488817101a 0x2a9c362847d0d2a 0x174e0b68973101e)) (q (w 0x10bc2468b8f1029 0x201c40888e50092 0x1a9c2428623102e 0x202c58a854d0a96) (w 0x20342e9854516b6 0x1b1423e8691102e 0x25cc0b6880f154e 0x2e0c28480488d4f))) (q (q (w 0x1a2c3348aeb08f2 0x2c5435388190d06 0x152c2a68b5b1016 0x205c23e85d30a8a) (w 0x2a9c40686c50d22 0x25cc32088071022 0x195a024c80f02da 0xed457a447d952a)) (q (w 0x263c1018a648ba7 0x6e41da8805161e 0x16342ab85950f1e 0x1244b9829d084e) (w 0x1a4c34a880d1006 0x16845b946a78d8a 0x29960dc83d0902f 0x6e42ab85d30f1d)))) (q (q (q (w 0x174e1a085950b1a 0x2a7254ac3b5161d 0x155c2c881b903fe 0xd042e9849b152a) (w 0x25cc14e86a70d16 0x203434a880302da 0x174e02486c50d26 0x1a2c3348aeb164d)) (q (w 0x206438485e50d06 0xfac5dd88130ba6 0x5b40248973053a 0x5b6213858c8093) (w 0x1a1a2e9c29f0511 0x2d1459b86a78cda 0x13841fb480385ca 0x126024880892e7))) (q (q (w 0x39a54acaa50a81 0x198c4aa40f181e2 0xb4416986e692ab 0x1c4439d866485a3) (w 0x195a26cc31f09b2 0x2a7625f873b8cce 0x136635c84d90d65 0x2b66265816f0a85)) (q (w 0x13fa570c5e5164d 0x176c5e14aeb8992 0x2bfe06e892895eb 0xc22587c2610c79) (w 0x177c5474b158646 0x2d6e22d8a3e96b3 0x178c5c1c3690d15 0x2e1e1d6819a970b))))) (q (q (q (q (w 0xfda5c6ca3516ed 0x1fcc0244b8f89ca 0x12cc49d880a8fe7 0x1e3c26f814b0a5a) (w 0x7fc2a283f70f5e 0x16542c68af703e6 0x15cc40d87f30c76 0x1afc40985db0bca)) (q (w 0x1b1c40e86c91032 0x15ce02486cd100a 0x2bdc0ff866d0acd 0x2cdc2ca858d0d1a) (w 0x18f417282eb168a 0x2a8440685730c6a 0x1b1c40e86c91032 0x15ce02486cd100a))) (q (q (w 0x2abc20183fd14fd 0x1ebc3c785490296 0x1f3c40881f303fe 0xff602486cd100a) (w 0xff42c884df0fed 0x18b42ed88150b4a 0x134423c8809101a 0x1b1c40e88130e12)) (q (w 0x17e440d849f0e9a 0x2a842b984990926 0x1f3e02486c91032 0x185c40a859d16a5) (w 0x200c2c8863707fa 0x1a0c1b28b4509ca 0x201436488190d16 0x1b1c40e84d10d9a)))) (q (q (q (w 0x1d343e7881b0092 0x124c24f84990bf2 0x20642b984790e12 0x202440688130d92) (w 0x1a2a1fec0491542 0x3ec19d457387b2 0x1a1a3e7c4ff0bf3 0x17942b947f387b2)) (q (w 0x1b3440c881d100a 0x15541fb86c90d8e 0x203c2c685950aa6 0xff402488130d96) (w 0x20241ff896e8fef 0x20462ed85729007 0x2d744058803102a 0x16440f987af00fe))) (q (q (w 0x1c2424f85530e9a 0x1b344078819100a 0x12440986cb0d92 0x1fdc23c880907fa) (w 0xd961b2868a87fb 0x12602483fd15a9 0x240a1fec5990b79 0x254c33d474d8b42)) (q (w 0x19cc11486208fef 0x9406f82129007 0x1b7c37d8276900b 0x115426d831c9027) (w 0x60c0c08253052e 0x5560aa87d4852f 0x20da18ec26f0565 0x153c57c48158cb6)))))) (q (q (q (q (q (w 0x25be3088832903b 0x1dc253fc3591071 0x20e44a7851f022a 0x16843064aa18afe) (w 0x5560ab815495ab 0x205633086631029 0x2be6286856d0b11 0x1b7259bc695103d)) (q (w 0x23c15946dd8d22 0x2d7616683ce968b 0xd5e1ab839b0799 0x2e4e16182c70dbd) (w 0x2e9e2af855d07ed 0xb1c10d4bbb8b1a 0x343ea4bc18586 0x15925e1c82f001e))) (q (q (w 0x245e145658396 0x1504071853a9787 0x2f3611f85c69797 0x1b125e1c82f1785) (w 0x98c0214bcf8db2 0x2f0a021c0c3018e 0x6925e8c3af075a 0x2d3a06ac1a101aa)) (q (w 0x2f125a7cb7f0b42 0x19625e2c7d51236 0x16125e9c3030cd2 0xa9403b4bd58d96) (w 0x14ba152c19d033e 0xd8c5e14bd78866 0xe643c54bd986ba 0x2f7613a85fc97b7)))) (q (q (q (w 0x1a0a300c5990c01 0x2efc5204b919722 0x2f7e16a862a977f 0x2f8627d88050a01) (w 0x27442e64be38b9a 0x2f961a989b893a3 0x22b455283990f39 0xd2c1e64be79366)) (q (w 0x192a5f5c6c117d3 0xe445f5464b8cc6 0x2fb61a5833a97d7 0x2f1a5f7c0dd042d) (w 0x2f1e2a1854109be 0x2fc632f8ba10cad 0x197a5f4c39117d1 0xbf445a8bf3898a))) (q (q (w 0xc9c32f4bf585ee 0x197a5fbc4c50cae 0x2fe62628bf70612 0x27d40b58167140d) (w 0xb545604bfb9366 0x2ffe118833e97fb 0x27d2600c6c111f9 0x97c1224c03877e)) (q (w 0x2faa602c5c50b9a 0x7544794beb83a2 0x301e077813c91e7 0x298a4dfc1db137d) (w 0x30261a582cb03b6 0x1faa605c4270d15 0x251c04b8093144e 0x2772606c9f5036a))))) (q (q (q (q (w 0x203c606875b1812 0x8c2804c099806 0x27d40da8947181f 0x108c52089529823) (w 0x1e745528b7b0796 0xf0c45686c111e6 0x27d41de8845128e 0x137c601880f0596)) (q (w 0x16c50a85410a86 0x30243be8c110142 0x300c4d98c0d0eb6 0x280c4ed40a1928e) (w 0xef442284c511e7 0x4543be834b01f6 0x30264fa89dd128e 0xef442288f313b9))) (q (q (w 0x18045fc48f393ea 0x110c534827511e6 0xd2c6048543085e 0x45408c877d140e) (w 0x2840db80fb0236 0x300c40789b30d86 0xef442289dd128e 0x2fd41bd40a193ea)) (q (w 0x102c50588ef0b32 0x203c361850307f2 0x18064ee89471806 0x8ec457840b0b99) (w 0x265c4ed480f8462 0x1e741c88601098a 0x5140ac8bfb0362 0xef44ee88450142)))) (q (q (q (w 0x251c4d989f50d86 0x18342e986068143 0x2841dc885a8ba7 0x6cc4fa40a193ea) (w 0x15b460788768367 0xfda300c0a10ade 0x183423385a516ea 0x270c13a8a690c16)) (q (w 0x16c02c87550a82 0x12f426387e10126 0x21dc43f807b1366 0x1f7460188090ada) (w 0x6cc1de883f0772 0x1804050856f13ea 0x21dc4d984ff098a 0x6d4050856d0ade))) (q (q (w 0x4643b641b393ea 0xee43ee41b58ef2 0x4f425e80f88c03 0xd041a5876d16d2) (w 0x23cc0ec89f691e7 0x1f543ec872b0442 0x140400e814091e7 0x27dc1a0834b0eee)) (q (w 0x277441f879703b2 0xef4050856f11e6 0x26cc0db816b02b2 0x27d40d983b90fba) (w 0x13a419980f891e7 0x25344a4813d0d0e 0x6dc0ac83b90682 0x2842b688271366))))))) (q (q (q (q (q (q (w 0xfe42e0494993ea 0x7644a489f69417 0x1f74479895d0f32 0x6dc1dc83bd02b2) (w 0x2842b689b313ea 0x13ec4a348f38366 0x27de20283f69293 0x252422185a309ca)) (q (w 0x2fe432d853f0c86 0xbf44ed84c5142a 0x1f7441f8bed05ee 0x27743bb83b9077a) (w 0x46c43f87e117f6 0x23cc07d8947022a 0x2842b789b313ea 0x25261188a8091e7))) (q (q (w 0x209c3bc81df1399 0x46408787dd12ba 0x59c0db83b9077a 0x26cc4fa81b311e6) (w 0x1d42050c0a10ada 0x173c31341b3859e 0x23ce37d86de8adb 0x2824aec2cd11f9)) (q (w 0x8ec2df49cd835a 0x2fd62cd85bc9503 0x2fee43f856f1159 0x2ef2604c921178d) (w 0x277c14c828b1392 0x11a44d1863b00c6 0x2a941fb839308ce 0x26cc0dc8c030d82)))) (q (q (q (w 0x1f7405081ab17f6 0x15bc41f89db0772 0x14024d1c9f5077a 0x1a2c0f649c98846) (w 0xb0453181ed8682 0x6e44d189c90c7a 0x28541dc87dd13ba 0x30242a184bd0a82)) (q (w 0x26cc5fd80a10356 0xb0447e49a393ea 0x2724488863d0eee 0xb0456049db880e) (w 0x277e1fb84670c76 0x22144d18a0713b6 0x6e4360856f107e 0xee43ee89dd077a))) (q (q (w 0x30242a184bd0a82 0x2fec4fa80a10356 0x1b044ef49a39366 0x1f745fd80a10372) (w 0x27d41de88450772 0x27740f680a093b7 0x18f416081ed87a2 0x268c45989db1392)) (q (w 0x15042a184bd1812 0x2fec4d981b90d82 0xee43ee80a10356 0x1b040f649a393ea) (w 0xee43ee80a10372 0x203c50841ed93ea 0x10f4503859d14d2 0x7b44e483f7087e))))) (q (q (q (q (w 0x211425e8c0314d6 0x2fec27f84c5077a 0x203e4fa89dd1366 0x79c3be8be90f39) (w 0x203c165875b03d6 0x29ac0dc86c1108a 0x1f744ee83bd1806 0x203e4fa80a10772)) (q (w 0x79c3bb8be90f2d 0x6e4165875503d6 0x1ddc0f2879693b7 0xf3c1a589df8722) (w 0x15bc41f89db07a2 0x6e436089a3101e 0x27741de8c0314d6 0x27d405083b90fba))) (q (q (w 0x25744ef83ce9347 0x15bc41f82cd0372 0x2844ee83bd0d82 0x27d41dc87dd1346) (w 0xf3a4edcc0314d6 0x7b42a089c917ce 0xb344ed8845101e 0xef40d587dd1346)) (q (w 0x6e44fa86c10772 0x300c53589b30142 0x1a1a0f6c9b3144e 0x27340f6480f8682) (w 0x8c2e641ed93ea 0xc7430549a38042 0x273611d8a0a9367 0x2844fa81af03d9)))) (q (q (q (w 0x14005811e8143 0x2860508946823f 0x171a0d7c23b115d 0xe541bc41ed8bb6) (w 0x76c600439585f2 0x1bd438d8490928f 0x277616583ce93b7 0x2824efc663114d)) (q (w 0x1b0c3f749f58b22 0x23fe36088fe8fdf 0x26de0328067136d 0x1832503c5e50c69) (w 0x2f7a505c60908ba 0x1d22508c6d70912 0x1d52534c081011e 0x29ae53487b900fa))) (q (q (w 0x1d525dec9710091 0x1b2c315848f090a 0x2f9e244862a97bf 0x20aa5f4c56b10b1) (w 0x1b5456841af835e 0x2fee1cf8b5c95a3 0x1e7442d8c018d92 0xb3415a4c039166)) (q (w 0x1ed40e587529813 0x10f450c4c0d90b6 0x1f240a487a49433 0x185c3044c11909e) (w 0x142078c049827 0x2a7426183bb088e 0x282c6098a2507ee 0x1fec494827d0c1a)))))) (q (q (q (q (q (w 0x16cc53c86870642 0x196432b80e50d06 0x1ee458f87be953b 0x30563dd87c90f8a) (w 0x6e406589171819 0x68c36c8c02982f 0x2834015812f07a2 0x225a60cc3410146)) (q (w 0xf44166883515ae 0x32c0fa8c030d96 0x91c5de83411832 0x2c7c42d4247982e) (w 0x2194430885510ae 0x85c1b58c15048e 0xef41dd83b50b1a 0x11f429c85330886))) (q (q (w 0x195c072892905ee 0x91e21786590642 0x219442d88e317bd 0x300e36683d097bf) (w 0x2f7e60b8bdf141a 0x2f7c3de8a7d0f7d 0xdac09885950196 0xef41dd83b51392)) (q (w 0x109c21585cf0682 0x10ac2138247098a 0x2a741f685e10846 0x182415382a90546) (w 0x24a413e8c130c1a 0x29e434383210ff6 0x195c07286830b66 0xffc23b42478cb2)))) (q (q (q (w 0x215253ec885119e 0x18943138485059a 0x215404787b4953b 0x34004872697bf) (w 0x243ec4c15918e 0x305e0078849001a 0x306629a84df099d 0x1f0c004800d0e0d)) (q (w 0xf9a60dc7c3001e 0x3c4a04c1d8dee 0x307e42f8009001a 0x308632c8ae91239) (w 0x18f44d6c4631359 0x121c2c34c238c6e 0x5940b48940984b 0x5a65b0840e82cb))) (q (q (w 0x215a613c5a10b99 0x171a614c86107fe 0x137c2664c2b8b42 0xde01b813a985b) (w 0x30be243848f1109 0x260e11586171305 0x18f22f7c9c90bdd 0x190c2244c318e12)) (q (w 0x153c3cd44498a86 0x198c4434c338a8e 0x30de3318764986b 0x30e62c88a530acd) (w 0x12ba61dc3ff1049 0x2ce2218c4350862 0xfb42b344358cc2 0x30cc4c44b3987d6))))) (q (q (q (q (w 0x30ce59c85909313 0x47261ec5990bf9 0xfda61fc4ff15da 0x306a24ac4950936) (w 0x9e46094c41853e 0x110c0b085409887 0x311e23c8594988b 0x129e25383eb0951)) (q (w 0x1f0c3498a1b0f79 0x3126537858c8953 0x171c2e284211301 0xec09d4c4b8bd2) (w 0x1652627c201189b 0x1c243094c51840e 0x1b641e8461387da 0x315657483f698a7))) (q (q (w 0x1ecc3de8b670606 0x1a5434987c70f96 0x315e3e186910d1e 0x5ca62cc5db0c6d) (w 0x1a845a34c5b80be 0x2b3636c8acc968f 0xfda326c4b30c99 0x1c2084c5d893a)) (q (w 0x91a62fc4cf16d6 0x151c3de4c618b42 0x3196363867c98c7 0x8fc184800b0ba5) (w 0x19a456d8c1b18cf 0x31a62d086570cbe 0x171a635cb0b1835 0xe3c0d14c6d8bc6)))) (q (q (q (w 0x319c2e34c6f8f16 0xa7c56d8c1b0bbe 0x16845bf860d169e 0x31c62f88b4c98cf) (w 0x198409f89e70cf5 0x1f3436785a10cae 0x177c134826b0f92 0xa2411f85c70b9e)) (q (w 0x279e03085a11836 0x108c639c4ff081d 0x279c1118279169a 0xc1406b80dd0f62) (w 0x279e2d0800701ca 0x111c1f8878d1605 0x168403087c30f1b 0x2f6e0d18bda98eb))) (q (q (w 0x130c32b866b0611 0x102463a843d07ee 0x16843e189e70e0e 0x29c41fb49e780c2) (w 0x1e342d087c3087a 0x279c48d838b0812 0xe2e03085a10f86 0x1e3620780070999)) (q (w 0x279e20584c90e0d 0x31d61fb843d0f19 0x10244b184cb0e0d 0x2ba44f38c7507d6) (w 0x1814030838b0cbe 0x1c1a1c5c5a10f86 0x2b2463bc4cb0886 0x10142048b031593)))))))) (q (q (q (q (q (q (q (w 0xe2c50587c307da 0x3746394c798b42 0x304c2f84c73800e 0x102c3a58b070446) (w 0x195c3358c730e0e 0x2ba430484430986 0xe2c5058c7907ee 0x31ba639c5a10f86)) (q (w 0x1a4c35986b50a92 0x195c33084e90d8e 0x15402f840f097e 0x31cc3de8447000a) (w 0x183c63c83f714de 0x1f0c1c586091416 0x319a1c5c7cd0b42 0x2ba425f86570cd6))) (q (q (w 0x31c2633c5a107e2 0xc2432c4c6f844a 0xfdc30a8c6f0ce6 0xa14143840f18ce) (w 0x2dfc3e180050016 0x31be2d0838b0c1a 0x102c4f38c671605 0x319e1c585a10f86)) (q (w 0x1e362d0878d1605 0xd4c3df8acf0f69 0x4fc3b58c49076e 0xc943d982890f62) (w 0x1b1c31683030642 0x2dfc14f8b4f0e96 0x168457483f10c1a 0x103c00e80270f1a)))) (q (q (q (w 0x1f0c6378c67160e 0x1e361c587cd0b42 0x130c32b866b0e95 0x2c143a44acf87e2) (w 0x17c43678265018a 0x2d9c23584630f92 0x268c00e8acf07ee 0x1f0c583840f0b9e)) (q (w 0xa7c30787cd0f72 0x16841c5860d16fe 0x174633446b8f1a 0x18343c6846b142a) (w 0x312235c5a10716 0xadc1588a6b0582 0x27c414280530f5e 0x10841c5860d04de))) (q (q (w 0x11ac5b08231084a 0x132c58140538b42 0x144c4f287b08717 0x201406c813f0ed6) (w 0x1984581891d0d8e 0x14c383838b08fa 0x10242128b610f76 0x1f3423583ed080a)) (q (w 0x31aa029c5a10f86 0x2b245bf860d053e 0x199c2d083eb0812 0x310206cc0530cd2) (w 0x2c1c5058b7f0bc6 0x279c06c83f718ea 0x19a433385a10f86 0xa463440d980a6))))) (q (q (q (q (w 0xa7c60d85e30b8e 0xa602985a116fe 0xfe42c688e50f7d 0x117448787c90f72) (w 0xa4217845908b6 0x199c3e183f71416 0xa62d080530cd2 0x1acc35a854517b5)) (q (w 0x1b2430782a9054e 0x310c13c87c90c12 0x1a542d08223169a 0x38406b87b318d6) (w 0x178420487071236 0x19a406c865f0052 0xa602985a10cc2 0x91a06cc0e50611))) (q (q (w 0xa602985a10052 0x17841c5c3bb16a5 0xc2456d8a0b07ee 0x16843e186670cd2) (w 0x14c014800b000a 0x11ae02985a1048e 0x282c1fb84051591 0xa400287c30c1a)) (q (w 0x16842358ae90cbe 0x1e362c680a088fb 0x19a423e827f18d5 0x14c014846b0cb2) (w 0x17741fb40298b42 0xfac5a740538c2a 0x301213fc0530be2 0xa42d08005050a)))) (q (q (q (w 0x394121870688d7 0x2f4c32b86590512 0x90c144447d8cd2 0x196407283030e0e) (w 0x19ac13f48e58cae 0x181460d847d11ca 0x173412f87c3053e 0x11ac01488fb0b42)) (q (w 0xed447c87b484ff 0x198447d85cf0512 0x23943d887cd0d8e 0x1734235822908fa) (w 0x67a47cc5a10052 0x15142a3878b125e 0x1a54298852b029a 0x1eec49c8aef0ed6))) (q (q (w 0x31dc26480e30f7a 0xab4121890d0e0e 0x12b436387b111f2 0x19ac19883331606) (w 0x11f447287cd0cc2 0x16842e687c30452 0x2dfc217846b0052 0x1c602433384fe)) (q (w 0x9e427084cd08fb 0x23ec12f83331836 0x2f842d080290b9a 0x19cc2f083f7087a) (w 0x1f0c06c865915d2 0x9f413f8b7f08d6 0x173412f83331836 0x36601488fb0b42)))))) (q (q (q (q (q (w 0x197a13fc47d0611 0x9e413e827f01b2 0x173412f83331836 0x36601488fb0b42) (w 0x9fe11483bb0611 0x3143a482cf0c4d 0x9fc3d78c051346 0x109c21586730cb2)) (q (w 0x97c2e785f107da 0x183c01488fb0b9a 0xa8c11487c90d92 0x182450586210552) (w 0x91a13fc5a101b2 0x23ec2f083f70cce 0x168406c8a0b0052 0x274213fc27f0f86))) (q (q (w 0x4fc3b583530206 0x173460280250036 0x68a199c7bb0f62 0x90c383805500be) (w 0x1ef4533878b0666 0x195c3d984bf0986 0xc0c1918321064a 0x2ba433586c718ae)) (q (w 0x14c3e68c1b14de 0x9fc2ed85dd1826 0x23ec2e6825f0f86 0x1824307860d0052) (w 0x2ba20d1c5a101b2 0x304c0298c1b060a 0x23ec2e6825f0f86 0x168406c86090052)))) (q (q (q (w 0x199c3a6427f8346 0x17841fb433387da 0x195c1998b0308d7 0xa447d87c301ca) (w 0x68c2d080d91416 0x178440141a384fe 0x68c32c8ae907ee 0x3643048a0b04fe)) (q (w 0x1f0c2d0802911f6 0xc401789428053 0x36634a87b28063 0x68e36586cd10b5) (w 0x1dca13fc1f30b29 0x17c2199c8530a26 0x144c3be447d884e 0x143445b45318a16))) (q (q (w 0x1de2298c5310f12 0xfda3d7c88d0a3e 0x109c5c7480394a6 0x23962ca8a530b22) (w 0xc9c32980e5061d 0xfb41f884a4861f 0x23e65c88a410b1a 0x14c629887af1135)) (q (w 0x1ebe27d84231275 0x306a486c4290081 0x29aa497c3af075a 0x3745d049d1893e) (w 0x2ba425f84ff0cae 0xa601487ca93cb 0x18a24f3c5e71845 0x108c34549f185aa))))) (q (q (q (q (w 0x7843df4a6789f6 0x2f0a48bc9170e92 0x2092564c2eb05ca 0x18aa567c835090a) (w 0x11e4529882b0daa 0x2f0c17184aa95b7 0xfdc272866d0b22 0x109c319883515b6)) (q (w 0x1a1c1ed82c1105e 0xf5c34582650b9e 0x2b6e3658aba8957 0x12ac2ca80a11056) (w 0x12ae1da881f07b6 0x2bbe17182e91785 0x2092582c5570b21 0x1b1c55d4b8f8afa))) (q (q (w 0x2f6e0a489909743 0xbd2620c6c70d89 0xdea621c709092a 0x315e34a83990292) (w 0x2092633c0f30285 0x16444154c69811e 0x31ae1dc87b10396 0x1b1c34a8b8f0d89)) (q (w 0x12ac41c83b5103e 0x1642255c3b90f62 0x319a637c68709ca 0x6c40cd4c7186c2) (w 0x3cc633813b0652 0x43c08987d48363 0x31d62728bb298e7 0x187a60cc0e31831)))) (q (q (q (w 0x245c606461f8b6a 0x2b063668ac0922f 0x1fea50bc6c9142d 0x1a541ca47fb801e) (w 0x25563638954872b 0x2a4236ec6c90db9 0x15d45214a918af6 0x2d562bb8b549487)) (q (w 0x25d2606c575165d 0x284024497587de 0xd5e363835698ef 0x2cd263cc571179d) (w 0x16d40294b358daa 0x2f7634f8bdc80a7 0x269a581c97d1605 0x1b5c5fe46978d2e))) (q (q (w 0x23962d988e4934f 0x260a40ec1d91039 0x88c4f349838446 0x6c60f281b093cf) (w 0x1ada0f2c57d1621 0x1b445944b118d9a 0x2a7636a8a9c9653 0x2ad22bdc57b15f5)) (q (w 0x140524ab58af2 0x1b5424640a38146 0x12363498b54814b 0x1a5a57dc56f1669) (w 0x15bc56846978d9e 0x2cd636b895c95a3 0x1ffa5aac68f1881 0x77c59447ff8aea))))))) (q (q (q (q (q (q (w 0x2ff63668aba9653 0x305a620c6d71215 0x19cc32c4c179092 0xe7c5884c7b95d2) (w 0x23ec2d08afc98fb 0x31fe1cc895495fb 0x258a640c459088d 0x16c41f98c838b6a)) (q (w 0x16cc2da8636990b 0x32260e98794990f 0x322e2e38b610be1 0x1cdc39489250e45) (w 0x181c0308288991b 0xa641444c8f8c12 0x32464b08b7f00c2 0x21ea2ebcb8b0bad))) (q (q (w 0x18825c5c75b0912 0x237a649c6091416 0x1cda64ac8d10ba2 0x232c004800d001e) (w 0x5a60b485cc992f 0x32662ce86550a85 0x231a64dc489142d 0x305264ec8cb0cc6)) (q (w 0x3400787370cc6 0x86239bcc9d0012 0x16c4004800d001e 0x84e0078212993f) (w 0x236a650c4e10ce1 0x13945df4ca38cc6 0x329e2628656994b 0x1502654c4c515d9)))) (q (q (q (w 0x1940c14cab82c6 0xe7c36e404b8096 0x32be2218b16995b 0x1ada658c2cf0e91) (w 0x1f3221ac52d086a 0xffc3dc4cb392aa 0x32de34986b6996b 0x184436486630d69)) (q (w 0x1740308a149973 0x32f61cf89dc9977 0x1dcc256864b0f11 0xef427d88f90ee2) (w 0x126424a88e10f0e 0x15f43b58421084e 0x1dfc2aa855307ee 0x293c3bb85790ef2))) (q (q (w 0x18343c14cbf8142 0x14cc13782750b4a 0x2044e18405098a 0x6b43a2850109fe) (w 0x1dbc3b9877503e2 0xefc1de83b90b2a 0x154c1fb857d0ed6 0x15e43bc877f0aaa)) (q (w 0x32fc0508a4f0eee 0x13b408d81b49387 0x34007876c836b 0x32fe3bf80090efe) (w 0x330600780090429 0x330e440823b1049 0x2f72662c1490f35 0x176c5a64bdd8b36))))) (q (q (q (q (w 0x332603e82b4998f 0x17fe34f82750bfd 0x22725a8cb510bb1 0x265a665c87b0866) (w 0x54c66249978d36 0x333621985a8998b 0x1de251fca3f15d9 0x1b12667c10b01fe)) (q (w 0x243f54cd18da2 0x1da669c00d001e 0x1de0d2819f00a2 0x33560a681530f15) (w 0x15de2ba85770f71 0x333c3b88101104d 0x70c0e3875a99af 0x46006801099b3))) (q (q (w 0x1c8a456c8ad19a5 0x22ec006800f0012 0x30560078c148e47 0x334e41c823b11a5) (w 0x238266dc42311c1 0x170c3d74cdd8842 0x336c1fb8a6f11c2 0x337e262853f0c86)) (q (w 0xcf2670c57d08ed 0x42c19f4ce38216 0x339e5f784fe99cb 0xce42de866114a1) (w 0x9bc1584a518cf6 0x23c1ff8ce099d3 0xd2c0e283cc99d7 0x141b0811c99db)))) (q (q (q (w 0x23c43d4cef8016 0x33ce04782b499e3 0x67c0cd80730ac1 0x33de2ed868a99eb) (w 0x7bc34388e50d15 0x16dc2d9868299f3 0x283c471886499f7 0x20cc11d88cc941f)) (q (w 0xbca67ec2b5122a 0x2c1844cff84c2 0x340e06e84fe9a03 0x1652682c3ff08e9) (w 0x1f43dd4d0783de 0x342e2a587109a13 0x2c92686c6a50cf5 0x11c13b4b258736))) (q (q (w 0x15342a587129a1f 0xac468782b49a23 0x2ab628d8aac9a1f 0xf32685c54d1a15) (w 0x56c4984d13929a 0x345e035819a9a2b 0x5a268cc15f0431 0x10bc2d349a39346)) (q (w 0x224c2d08aaa9a37 0x1b6a555c2310476 0x176c342415182a2 0xd04343894c9a3b) (w 0x8fe11f8c6c9a3f 0xe4c636c6cd0799 0x1a540bb86c49a43 0x215a691c8570d9a)))))) (q (q (q (q (q (w 0x26ec1e74d2597fa 0x127c31d49bb8d72 0x348e69188409a4f 0x182a4cdc5cf1335) (w 0x1252694c615087a 0x34ae2ca85910aba 0x6fc44687570f32 0x22440dc81cd0392)) (q (w 0x197c57484cc9a5b 0x34c61a68d209a5f 0x1c22699c3bf1a45 0x7fc2c84d35965a) (w 0x5243cc85571a6f 0x34ee34a837a9a73 0x34e60a98d391115 0x34f6334835f0d0d))) (q (q (w 0x1652699c3b71a65 0x15c45514d3f892a 0x21da551c6cb0ae3 0x1b5c1e84d4195f6) (w 0xda42f3868c9a87 0x165e24f85968d1b 0x30c26a2cd1310ad 0xb345604d478bca)) (q (w 0x184421985fe9a93 0x259c5968c308bff 0x352e4498891112e 0x34960508d251081) (w 0x16f42e084170bb1 0x176616683ca882f 0x16526a6cb990b19 0x1d5c0f88d4f893e)))) (q (q (q (w 0x354616682cb112e 0x348c692880b0796 0x25344208d3310ae 0x355623383f69aa7) (w 0xd041a58cf90ef1 0x34946a98d510796 0x202c41388571a46 0x2d3267cc8411a66)) (q (w 0x18be2d08c910c5e 0x21040508adb1119 0x53e0a7815095b7 0x265a0a8c1ff0b29) (w 0x2e82648c3990292 0x210444d8ba182ee 0xb0411d8d4a9a47 0x1b1436482b3056e))) (q (q (w 0x23c43b4d25904e 0x1eec34a8d251aa3 0x7fc2ab89f49a4b 0x34960bb8d249aa7) (w 0x1cd46abc3e7082d 0xb246a586e70e5e 0x1f8c44782b50582 0x28c26acc6750c82)) (q (w 0x9c413982390466 0x314624f8c509ab7 0x225c6ad8d590eae 0x21b417c86c50d92) (w 0x1a5441387e3111e 0x34ea6acc27504e2 0x200a6accd591a72 0x2ea40a086670856))))) (q (q (q (w 0x3ec66b83670d0e 0x2aac3174d5d9122 0x8ec44b88931a96 0x3574362833f0d92) (w 0xe641b9879903fe 0x1eec34a88271ab2 0x348c6928275112a 0x202c4208cf915b6)) (q (w 0x202c6a881771a66 0x1c221b9cd330f76 0x4f42c8859509ce 0x224407d8cd706ce) (w 0x8ec5d588928c5f 0xbf4405862f067e 0x19240ff8599104e 0xdec1cc86ad0f32))) (q (w 0x2aec36488971a72 0x226c44c82fd0d2a 0xdee3dd88271742 0x34e43cc8399132d) (w 0x22641bd89391aa6 0x21043dd8adb06e6 0xee467c8d33104e 0x37399f2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(20,1058472916629209118),(24,16617053857904990317674203731435069449),(27,7416311777694326096007),(30,954875282531164297),(33,62871485144761566481203340),(36,11677712430),(37,27808061132981099225554955),(41,8892398125847945208020),(59,544755279439118145865691332752),(80,1835103),(81,95668115996815),(82,508966138433773641),(103,836881924411169340971496931398),(106,8117414157133615882380),(108,102265185591326),(120,64383048328715367900954771),(123,544757697290793403921059741836),(143,117657945956491),(167,117570471193471488694116358),(168,123709018349725),(170,716158662817660982),(178,7084391984856363483200),(180,1040455773099180166),(182,128108205932745),(186,981886983952629915),(187,14362591327),(209,15033958529),(215,1035951066040360999),(216,6678437513345541177480),(217,6862837375892594237487),(218,7932816107608877383704),(242,508950193568473105),(246,1121528813870399654),(265,68915413320611904489603206),(266,94018043199622),(267,98416089710726),(268,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(279,194621209362531),(287,1121523315976298665),(290,95668787273862),(291,1121530463943221474),(292,126455515504774),(296,891353100192596835057327996998),(315,10994736881380184383498),(319,123709018349727),(321,1062978718233223343),(324,837765199746654346),(325,1053944579064430763),(326,1053937981860438154),(331,9135411188751258165245873797788206449078548275226),(334,1094498417932353582),(338,544755278406032920444406988938),(360,123616834470152191827386402),(383,11289920815357093109778),(388,102266662445202),(389,133053390684339),(390,133052988022930),(391,134704335896755),(392,133053390676114),(396,37178785752499914044407826),(398,94011465785358),(407,121508719665298),(409,9150422813659485626426),(412,544971292731129894),(427,66524815990816),(429,2434136757675242939008448914014232),(434,136904768495785),(441,14362820694),(453,1121523866068074683),(458,32439284441130),(485,35738087784496),(499,194621209395299),(500,14794739153262386675778),(510,124801549918246),(523,108807751488354105707266086),(536,2028466291749516073564784185065478),(538,4929066279031469165008113487020058),(539,12175256455500821782538),(540,12175328513094859710474),(541,12175328519691929477130),(548,1053962723422060682),(551,423389497565749318),(559,62871706699349633019265160),(565,9187528014429429596364),(574,1117024664621293736),(582,50033282244637),(586,1026944424327389329),(595,131956429430928),(596,8302030238648714092574),(597,12953460790),(599,2028466291749516060052333485178886),(603,2332724719933924086383570313297926),(604,12470512451469814947858),(605,12470512453668838203410),(620,174244845024627648672153992428910467940418),(664,1117015867252736089),(689,123160135155868),(690,4169401061505165942801),(693,53332421574688),(694,1049409089505689648),(696,4722803382066648186911),(697,136904768495777),(699,10603978843),(701,396364600662286361),(715,1085491220019675281),(718,16242262243),(719,136355885326525),(721,15705358563),(722,16242229475),(723,508960089509019662),(724,414381198463688735),(727,436897548205604886),(745,8670987639222433071242),(746,13282160193960348811304),(747,2434149150677748454006948261855266),(748,508942495980650543),(758,1080992019110232232),(759,9150634525731381903510),(760,1117024664621220008),(764,83016886444082),(765,62129588420682),(767,4169446095851568455727),(768,10671087680),(777,8892384612849704247497),(782,131957302050988),(783,130307833176236),(784,131957301805228),(801,120410617782426),(803,1103506711463747666),(805,4464630032027164827703),(806,4501523521824455581746),(818,13724918087124272185396),(823,136355885498580),(824,134706416484532),(825,136355885252788),(828,891355518376336011034943488072),(838,1121530463808463001),(843,544998784414605404),(851,136903493353653),(877,14351864145614343323654),(878,62129588371516),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(887,2271889873848535090615370251567138),(888,14647165183078376472610),(889,14794739135668052885538),(890,14499591248083033849922),(891,3187043),(892,990912324880752787),(893,3186987),(896,3186995),(897,963869287847886934),(898,63475173277808086433841299),(899,711649014735487006),(900,1085492869623087313),(901,14647165200672710262850),(902,3318099),(903,3318105),(904,14942313105852063088706),(905,15052993570294320398402),(906,3187019),(911,3187027),(913,1035926881885814886),(915,1089951383434608754),(916,1080944184179867760),(917,702641815480746012),(923,9150675030637351862389),(925,1121529913046376658),(927,1053922586415644778),(928,64079857652130375701569672),(929,396364600662482975),(933,71637378225854510466957447),(934,614091710584585833374241325254),(950,684627416971264024),(966,14765654111),(982,119858445148206),(983,128108541436114),(999,968389372364120114),(1000,53199119357155448965939336),(1002,80273610948662),(1004,837749804301860922),(1006,12885680192),(1008,80273610948686),(1010,14315123807345938333762),(1011,981864992377716826),(1013,1008886590141939808),(1014,7822338331537795268742),(1015,4280162597888548659282),(1017,136905573802145),(1019,614085966415573287168759365728),(1021,1026919683100868776),(1023,70375925571663),(1025,1026944424327315616),(1026,116009685147786),(1031,16712106041),(1032,1121528813870129313),(1033,2150183023526277184971203076702218),(1034,945853786403807286),(1035,9187573052624927908041),(1038,436900846807556125),(1110,1008905284121591904),(1136,133605361377478),(1137,864786795631353905),(1138,134705812611232),(1139,1085492869623152852),(1140,123709756686541),(1141,216198623455862801),(1142,4722659247634904252433),(1143,463924642386993199),(1144,9150621011627119288416),(1145,11031603344631304355874),(1146,4722875425365424341009),(1147,38689795484593006445797393),(1148,75264561576133810768846992),(1149,1094503917638443206),(1150,4722659247085215547417),(1151,4464539943539661078553),(1152,436897547735801887),(1153,74962256293719262832951494),(1154,584376615431939793531317059724),(1155,463901001410535466),(1156,9039999100585275711690),(1157,4722875425365424463904),(1158,941344690761965702),(1159,1121528814205984976),(1160,118210788794503),(1161,128657491705979),(1162,481917598943272974),(1163,1008911880251637793),(1164,299615645240557872449226932256),(1165,1094477525801844870),(1166,136355885252793),(1167,508942495175229478),(1168,118211527385238),(1169,544997684231585830),(1170,4722911480553876947000),(1171,126457864577158),(1172,102266997989522),(1173,576496490391207968),(1174,12952387614),(1175,7121294485151041167390),(1176,963850593868234838),(1177,125907034644600),(1178,132506252288160),(1179,4722803382616404000799),(1181,126458267320520),(1182,119859250683962),(1183,707150362641645626),(1184,864771402066083904),(1185,2028448957264014187371642338213922),(1186,14631485535),(1187,3505174138220385083409),(1188,127007620407335),(1189,16710967353),(1190,1117010368217661497),(1191,1117015867252219958),(1192,9187491964736656015496),(1193,1117015865775882297),(1194,66528171753532),(1195,355810761995796497),(1196,16309330098),(1197,10670784566),(1198,38689795484593007452487705),(1199,5719040153687721467986),(1200,1094504467595583658),(1201,1062978719844090060),(1202,16644571265),(1203,9187528005075795230806),(1204,16644833409),(1205,136355549806721),(1206,131951596937240),(1207,128650444644406),(1208,95668115595310),(1209,1103507267192979656),(1210,136905439977673),(1211,1053928081825734717),(1212,136350046027871),(1213,66196252509633430609363084),(1214,16309330130),(1215,118211795427475),(1216,132505111175335),(1217,9150670557278186635437),(1218,16711983288),(1219,8966180598543021744346),(1220,123159933321309),(1221,129206173802669),(1222,131957301846188),(1223,35737886261277),(1224,481917598876016666),(1225,136351858401432),(1226,3800277003005015089169),(1227,517946946456313882),(1228,6494024117452704669832),(1229,132502963200105),(1230,4464621031426389434448),(1231,136352328261805),(1232,7084382987553988771984),(1233,1040455773099180175),(1234,1035947767102824487),(1235,508942495980453905),(1236,4501528034770401321015),(1237,7674750867052342616200),(1238,130307833077932),(1239,4722915981403986812957),(1240,94011398602766),(1241,8707921659757236445198),(1242,136127569817955574348880391086603411529738),(1243,16616688715103144019930474951534026758),(1244,252231818252902425),(1245,596749967801089225824544456736),(1246,97309933486094),(1247,4169392038360845066257),(1248,9150639008432972570679),(1249,121506236194840),(1250,549505682710872114),(1251,4464575966839054737430),(1252,128107534688406),(1253,427877702687981600),(1254,896272957272678447),(1255,98410049232918),(1256,8892344068353730928655),(1257,797207507151290400),(1258,1116976274834137143),(1259,9150422825756194070571),(1260,127008022642823),(1261,2271877492634163252127011237855298),(1262,4722659249833927507985),(1263,1089990964712218714),(1264,990912328639144095),(1265,463901551636111382),(1266,1094498968695120058),(1267,1121528814071316649),(1268,463901001343385614),(1269,123709823377559),(1270,129207784136843),(1271,8892393616199057277072),(1272,4722875449006535221265),(1273,463901001410535438),(1274,14765260895),(1275,8523422700980582056135),(1276,7084261359569871495198),(1277,1067423488014942256),(1278,508932599234830350),(1279,252231819058208793),(1280,544965794837291033),(1281,517946396499173398),(1282,990912328639144083),(1283,1121528814205796553),(1284,58336906516558436010918024),(1285,129207784546474),(1286,1080959577744744497),(1287,8855301942176215605295),(1288,508963937799643153),(1289,9150449786876590481433),(1290,1094495120404332698),(1291,62129588273200),(1292,1058469622188712090),(1293,1026944424931451080),(1294,1058469622188753101),(1295,864776894657568827),(1296,4722911482203815600184),(1297,123709756711120),(1298,9187577558973267345608),(1299,120410952876179),(1300,8188207198),(1301,74962293209726508034818248),(1302,15369715807),(1303,1013430876397363357),(1304,16616688732438838669006218255830958086),(1305,8188076126),(1306,1067423488619216988),(1307,36876185524866912287866959),(1308,58337054090517623562469515),(1309,136354072559711),(1310,1013428127953846422),(1311,8412710711340396249223),(1312,1121529363693338836),(1313,3948017612972643049501),(1314,118207903088787),(1315,1026944424797143240),(1316,136905439903956),(1317,1049464071731683532),(1318,14630510646),(1319,119856968753176),(1320,4928942482911256400385919865511974),(1321,15101173920),(1322,508932598966394894),(1323,15369683039),(1324,128657222615135),(1325,117657408626704),(1326,117659421892654),(1327,131955757547615),(1328,463901001544753174),(1329,427877702486589472),(1330,725149913113362480),(1331,1121514518809747640),(1332,711647911263723535),(1333,86871082655759),(1334,133605361377430),(1335,133605831188693),(1336,1094498968963555482),(1337,1085489020191482032),(1338,1013430326775750810),(1339,4538335941879778246681),(1340,16712106153),(1341,648548036309671951),(1342,72544035183606498027192334),(1343,1116928445541433369),(1344,468430990793433135),(1345,1099011915513651410),(1346,4501275802401184669725),(1347,1053963273782313164),(1348,544971293066723360),(1349,3948026620722459328591),(1350,67077793366081),(1351,1085497268139204777),(1352,396364601467789343),(1353,1121528813870252208),(1354,8412701696994047139994),(1355,8892384613399460028624),(1356,68916704768357243251392650),(1357,5756068777307792465944),(1358,7084058690442968703023),(1359,3579091732100301332494),(1360,9150301215920327696438),(1361,436899197002973215),(1362,1026942225773822109),(1363,8590704731),(1364,61057026490673648194666635),(1366,38690090776634817505730592),(1367,360331405596811281),(1368,1121530454546858054),(1369,136905574195431),(1370,463919145969901590),(1371,136904768659667),(1372,4722803383716452499485),(1373,8590704699),(1374,55616491349509745386070151),(1375,8412683688093364576391),(1376,35738087718944),(1377,129758144053323),(1378,36875705900513246224801823),(1379,544997684231815238),(1380,1085473625149415478),(1381,124801549918278),(1382,436884902009831449),(1383,131947905556534),(1384,508960090113040416),(1385,1121530463809020113),(1386,1094503917571096746),(1387,391843957598208031),(1388,1094495119531794579),(1390,4722875449007676186672),(1391,9003002017000365203609),(1392,9187564044874373759177),(1393,1080993118353596618),(1394,1049409089505689680),(1395,70376462467163),(1396,133605831123122),(1397,133605092409491),(1398,14430126215),(1399,869293696008462390),(1400,508965588342366287),(1401,15101173963),(1402,9187573055923731357870),(1403,15906644173),(1404,4722803379867624931353),(1405,508960090381475872),(1406,8966176093294126874824),(1407,102266997989527),(1408,1089990971021205705),(1409,1117026313418997970),(1410,123709756276893),(1411,1044962122311319752),(1412,62870046267194771252543623),(1413,136904701657257),(1414,123708817023135),(1415,1085495067505270953),(1416,549502932388159548),(1417,8188051521),(1418,103916332540050),(1419,986403780672577675),(1420,7718289473),(1421,1121530462735139009),(1422,1022384193407967314),(1423,4169428084752130891850),(1424,4243233079294843084879),(1425,8301953677456122576942),(1426,15089887047995372142626),(1427,1085496168627699916),(1428,544988885588344857),(1429,1089998118048161993),(1430,1121529914053157077),(1431,3948026620171897790493),(1432,127008022716551),(1433,576496489652813853),(1434,4169256924873861890073),(1435,12483256374),(1436,121510666248348),(1437,127558852591655),(1438,75264524655623515829674192),(1439,1085495067505336481),(1440,9187564043225106227361),(1441,990912328639324365),(1442,355810761995796511),(1443,3468402267056396263453),(1444,4722915985802033373213),(1445,4243016880121228550169),(1446,1044962122310992040),(1447,8966198612941531087050),(1448,2434166482744992868098160277864488),(1449,1121523866068074670),(1450,8121114718),(1451,9187564044325960188108),(1452,1085497268072095913),(1453,1026942225236975816),(1454,4722875425365692899360),(1455,833236304170188832),(1456,127008761258150),(1457,36574175435380891769315345),(1458,3948026620171965292614),(1459,1085496717980950733),(1460,118211594150041),(1461,1089990971021230278),(1462,71032730754029767500349595),(1463,8966203116541158547657),(1464,7785075489943191248922),(1465,1121523315976626377),(1466,127008023060630),(1467,132506990485703),(1468,132506990485680),(1469,118210788843673),(1470,74962366992199753001500882),(1471,1094504467595583690),(1472,833236304170287136),(1473,136904768299161),(1474,136904701190297),(1475,58337349238422802915295372),(1476,68915893012521213693763723),(1477,1008885488952279121),(1478,72845197119185741794934876),(1479,6375784479),(1480,1121529363693338845),(1481,117269494144196338226946082),(1482,127008023134409),(1483,74962366992199751793229870),(1484,9187568552323835527389),(1485,8966104026352293486731),(1486,1058466873409224843),(1487,1058466873409495179),(1489,8486529216131899162824),(1490,72846451646456524242059469),(1491,1026944424931295389),(1492,136904768495769),(1494,70126220951342272520593582),(1495,1121529363424747721),(1496,864792845361668248),(1497,134706416484541),(1498,6789163015433339715729),(1499,9187239745015581425809),(1500,7084346957107501006992),(1501,1026944424058880157),(1502,11678236718),(1503,75264561576132711257112776),(1504,122105197422654854925770786),(1505,98967590600758),(1506,73450582456301171074187318),(1507,8412701700842472407194),(1508,1121529911972421813),(1509,120960977551507),(1510,1044962122311000233),(1511,67076719624257),(1512,869298643206905910),(1513,1121529913046163637),(1514,436900847076180000),(1515,36876185524866912287842330),(1516,869296444452053046),(1517,481917598876033053),(1518,4243237584543737667631),(1519,864777994169081871),(1520,118210788909194),(1521,1040455773166551178),(1522,544965794031984665),(1523,4722875446807444717585),(1524,8043645160598039691296),(1525,3505174140419878133785),(1526,292764215704494102),(1527,98416425255046),(1528,1094498968359354514),(1529,1094498968963571890),(1530,517972787999858726),(1531,1094498968963571893),(1532,8966135553749580988562),(1533,4722875425364820361245),(1534,6308765755),(1535,91812912316438),(1536,508942495175147549),(1537,35737886392352),(1538,1040455772025503878),(1539,6789122481387425939603),(1540,508942495175196686),(1541,136903225057464),(1542,481935193209561117),(1543,118207567487111),(1544,8855274911783164182555),(1545,1085496717980573866),(1546,8929251051358054056050),(1547,837768498281513018),(1548,133055739748507),(1549,810742502202261534),(1550,213862662881379),(1551,864790096045736000),(1552,1117026313418776754),(1553,1085496168627437740),(1554,38689205319407381053177873),(1555,1094503917571063974),(1556,8486466149785069477952),(1557,1094503917638443174),(1558,995415378779332754),(1559,131947905556497),(1560,8892375604000980631728),(1561,1013429776415981724),(1562,133049028091982),(1563,1089950282781990928),(1564,1013429777154179228),(1565,56630687883318),(1566,1022384192871030826),(1567,968389379210018962),(1568,508942495779250208),(1569,564568667813847565138505597096),(1570,1058466873409249419),(1571,15100805201),(1572,1094498969366208720),(1573,1085494518957547689),(1574,7416311777694326096017),(1575,7416460396482029322385),(1576,132506252222609),(1577,436884901741330464),(1578,8966144564796388343986),(1579,32438948716573),(1580,1121528814205984944),(1581,7490215850328657715346),(1582,8892357580805304320145),(1583,73148498570861901959028936),(1584,1121530463943221479),(1585,981871586695684126),(1586,66528238829624),(1587,6789217058629136621704),(1588,29689968320527),(1589,8117436675124839587857),(1590,35738154893344),(1591,1121520016569073824),(1592,9187293788211378331784),(1593,716156463526002742),(1594,134706416558269),(1595,15033810990),(1596,67076719386655),(1597,1117026313418735794),(1598,549502932388159517),(1599,544998783004925981),(1600,119860794843274),(1601,1058471821681836236),(1602,15772459226),(1603,16175112368),(1604,7084252339176946802713),(1605,9150666051479267508390),(1606,5030631862443092946351995080081464),(1607,8707921672960638042284),(1608,517946396431867933),(1609,1080993118353195178),(1610,9150675058121249792105),(1611,1116991675178483832),(1612,8634098664021563957402),(1613,508965587066945553),(1614,136355684065397),(1615,124806650757288),(1616,134706416476340),(1617,1090003059340124272),(1618,616568195199875894981846343880),(1619,1099011914909573335),(1620,133605361377415),(1621,990912328102273181),(1622,508965587939500061),(1623,1058466323049701515),(1624,5829819707764255350814),(1625,9150296692529155244062),(1626,711625371812421662),(1627,576524530152595516),(1628,4501550552769545199676),(1629,1094495120404078731),(1630,4722659242686095269905),(1631,810742502202212376),(1632,8412526040113959207050),(1633,126449072070695),(1634,981870484633411611),(1635,9187564043226314031272),(1636,216198623187427345),(1637,1008926170479853643),(1638,3948017612972643278879),(1639,963853886832238615),(1640,67078330261598),(1641,1117019159478525991),(1642,711654509138894875),(1643,117657944973335),(1644,1008885483583037465),(1645,1094502817254269129),(1646,1094495120404390089),(1647,8966167083895043580058),(1648,355825057190371342),(1649,391843957598109727),(1650,391843407506751519),(1651,968389380619190406),(1652,94011465785382),(1653,3800421135787424604191),(1654,4722659249834464370713),(1655,9187311814154826997899),(1656,1008859096243494927),(1657,355810761995763743),(1658,4543799557155107736773363735101585),(1659,136905372786872),(1661,2040037),(1662,8634112086849180000270),(1663,8855301948225745174700),(1664,102266662445195),(1665,118211594313875),(1666,3800452665383265624078),(1667,123709018071193),(1668,7895918079570966880271),(1669,14942313113000029519938),(1670,4722920492151245086776),(1671,90068884532268669761585190),(1672,15052993577442286829634),(1673,614082944101024231350946201632),(1674,64684431138816591129526358),(1675,56825417187140972093513867),(1676,8375664068916520566918),(1677,914292853273387022),(1678,1121530463808970936),(1679,1098995969708179513),(1680,35738087784480),(1683,1085497267669303441),(1684,1085496717511073962),(1685,1026944420837302417),(1686,963817603619627039),(1687,8966135553199758000274),(1688,544971292999606304),(1690,75264598474125008059506897),(1691,123709823656093),(1693,32989308665882),(1694,136905506693301),(1695,1026944424326987921),(1696,7895715423638069624864),(1697,508942495779258400),(1698,74961296887332059491041312),(1699,75264524628598618456662192),(1700,508942495980576800),(1702,75264561580636860640403664),(1703,132506251952273),(1706,1067478470845169864),(1707,7302543955134396352404759356178470),(1709,2028404386284037923464322595741730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e04480830dc5 0x1a1a044ccd70f75 0xdd419c437b86ce 0xa64151860a86eb) (w 0x18f430d8b568c5f 0x125c62e461b8c76 0x1c0a356c61b0c93 0x18f2371c2ed05ce)) (q (w 0x18aa49cc5dd093a 0xd644e54aab8ba2 0x2d5e5c0868a95b7 0x16425c0c5e907ed) (w 0x7a42c84ba18406 0x317638485949757 0xd341e64cf98aba 0x1a4434988a29a47))) (q (q (w 0x34ce34788a69a4b 0x34e61d483ab1785 0x19926a5c3f90b95 0x114c35c86bd0d1e) (w 0x2f0437387110e7a 0x1af616183490686 0x13da21ac6930869 0x1aca1f2c3e107ca)) (q (w 0xb2c475445388a6 0x32de2a38cb68e7b 0x2f0230cc6190c15 0x1a4c6994d518686) (w 0x1a4434788d69a67 0x35661cf87969aa7 0x91a6aec3ff11dd 0x1a2a6afc6530caa)))) (q (q (q (w 0x14242d74d618bd6 0x9f430c43fb87f6 0x20c42ed88348c33 0x359621580409ac7) (w 0x30bc3aa84850ec5 0x359e36488b2985f 0x35a63a7834b0e89 0xfda6b5c2ed0c79)) (q (w 0x2cd446d4d6d80e6 0x31a663487b09adf 0x29fe4ea8a7f0ee1 0x27564ea8a130ee9) (w 0x1daa509c2311a95 0x35c62768cd70206 0x33026b9c27d1825 0xbb43fd4cc1801a))) (q (q (w 0xd344854d7585ce 0x30564638c149217 0x1d4a56ec2cd15b9 0x22626bbc8550102) (w 0x348c3e64d798d1e 0xffc5404d238f62 0xc6606883189af7 0x35f643c814d0f2d)) (q (w 0x3452629c1cd18a5 0x11e40614d1582be 0x360603881a09aff 0x3026c1c50b0ad5) (w 0x3c0084d858072 0x153c3d340118012 0x362619387fa9b0f 0x23626c5c695109d))))) (q (q (q (q (w 0x8ec67949d793ae 0x363e2ef863c9b1b 0xf326c8ccd319e5 0x3cc09e4d519aa2) (w 0x242e369890a9b27 0x36560af815b0fd5 0x2d726cbc06b0185 0x185c1554d998dae)) (q (w 0x2c426cdc07104fa 0x332c4584d9d8cc2 0x368601c81389b3f 0x1d1a6d1c23102d1) (w 0x14b26d2c1d903c2 0x1a1a25bc52f096e 0x36a61b08da78cd2 0x19fa6d5c69111a9))) (q (q (w 0x36b636c834d0a16 0x2e4a6d7c6931149 0xea460d4b938dee 0x18444424db18756) (w 0xea43814db39106 0x20941a688889b6b 0x36e607a81429b6f 0x34004800f0e55)) (q (w 0xd841b48c1a9b77 0x2400787289b7b 0xbf43264dbf801a 0x230443889428c9b) (w 0xa9c61149438fea 0x282c1fb4dc18c6e 0x1a1633486849b87 0x25026e2c1c10f29)))) (q (q (q (w 0xa646604dc782be 0x1e4a6e5c2651b93 0xffc3a14dcd8382 0x10cc0f247438a16) (w 0x213c510885283cb 0x142c2d74dcf9096 0xb9464f45af87fe 0x374e1228c8a9ba3)) (q (w 0x34ba658ccb10f91 0x2f6c3e64d2f8ff6 0x21326eac8530f52 0x9d446a4dd78d2a) (w 0x34943624dd9909e 0x377634887c69bb7 0x1eca6efc485142d 0x1f226f0c83f011e))) (q (q (w 0x6cc4274de3942e 0x221416787548367 0x24f634a893c9bcb 0x16d46474de78d8a) (w 0x37ae34a8c169bd3 0x37b634a868f10a1 0x12e26f7c6930eb1 0x1a4c45044b98e3e)) (q (w 0x37ce2d28b669be3 0x2a8a6fac4430439 0x1a844284aa38396 0x71c3ba4df78d32) (w 0x1a6c4534df9839a 0x1daa6fbcdf71086 0x1dca6fdc1cd03be 0x207a6fec77b0d42)))))) (q (q (q (q (q (w 0x34ba6ffc8290d42 0x1f9a697c00f193e 0x3806007800d0012 0x380e0e381c10ed1) (w 0x380c3b581d30f15 0x36fe4618dbe9c07 0x2f5a702c3ff119d 0x227c700469d8d3a)) (q (w 0x2a762e78a9c97af 0x2dfa008c75d0021 0x1d42700cad5053e 0x153c3d44e0780fa) (w 0xb8c1778dbe9c13 0x72c0ee876a9c17 0x1d240e387449c1b 0x2043ac4e0d9c1a))) (q (q (w 0x22943ac8a5510f2 0x383e6d986b894ab 0x38460fd82e307bd 0x375a709c3ad1829) (w 0xeb45eb4dd78d22 0xffc2bd4e15875e 0x38461d78e109c2f 0x2e2270cc4610ac1)) (q (w 0x375446c4b89875e 0x221c24387649bab 0xe9c0fd83de9c37 0x387e143860c9c3b) (w 0x84e00680090425 0x388641f86a110f1 0x308a0fdc1fb033d 0x388e11182eb0bbe)))) (q (q (q (w 0x38960fb8b8907bd 0x31a713c3b307bd 0x1e7c6dd4e29814e 0xe9c0fb83de9b77) (w 0x38b62568b469c57 0x38be3b380811111 0x6d2507c2ad141d 0x16cc66f41b5822a)) (q (w 0x382e1748e0a99bf 0x3412309c3ef0c25 0x15d45b24d058af2 0x2e961f98ba496cb) (w 0x366a2b7c56f1559 0x1a544d74aad85ce 0x2ebe1f78bae935f 0x1b122ebc5ab0bad))) (q (q (w 0xfb46a34d9b8d3e 0x356e1078d5a9a8f 0x2772718c1f51a55 0x72447649dd8392) (w 0x193634c864c9c67 0x28c271ac6d10cf9 0x8ac30d4a31841e 0x1ab611586ac8c37)) (q (w 0x1b1265bc6cb196d 0x1a6425b4e378afa 0x1a661a686bc896f 0x2ab22b7c6d10add) (w 0x15d434e46bd8756 0x2ab636b8adc8d3b 0x32e2356c2e70d59 0x15d425b4add8d22))))) (q (q (q (q (w 0x1a663668698896f 0x2a7a65cc29f1981 0x38e63a8883f0102 0x1f1271dc6111161) (w 0xffc41f4cb5996a 0xb3c64d4e3d9096 0x1e1c34d87729c7f 0x1d4435087589c83)) (q (w 0x2a161cc8a849c87 0x1daa722c1c30e8d 0x6ec3d24a9b9536 0xeb44564e478f92) (w 0x392e1d683de9c93 0x391654d81bb1c89 0x21b2726c4891a09 0xa9c64943e587ca))) (q (q (w 0x210428588449c9f 0x165448681429083 0x391e7238784921b 0x1652728c1bb0f39) (w 0x24ea729cc3319ba 0x131429d4e55898a 0x1ee42448de29caf 0x32c63e38cb10e92)) (q (w 0xfda51eca3d0929 0x12b449d4b95972a 0x21445ed88d69bc7 0x73c3a44bdb8f4e) (w 0x2a6e7228a9b0f16 0x22c2420c84110a5 0x1a7234fc8450d3e 0xba41ef4e45829a)))) (q (q (q (w 0x324e10a8c929cb3 0x1ed272dc4851a09 0x1d4a72ecdf91bf6 0x77c3b941dd83ba) (w 0x139432d4e5f9076 0x345e0fa8d169cc3 0x7043ca815b1b8d 0x1dd20b2c1650f6a)) (q (w 0x1a843f341dd83ba 0x7d409c47e78fb2 0x37143da4dc781de 0x398e0fa819a9b8b) (w 0x399641d86a110b1 0x37140ec81cd0f15 0x21540e687b89b8b 0x21840e687c49ccf))) (q (q (w 0x39ae0e687069cd3 0x5966e2816502b6 0x214a735ce6b1281 0x85c63d4e6d8d2a) (w 0x2152737c2190442 0x139448e4c299852 0x17a401e842c9ce3 0x38f634a8e3c807b)) (q (w 0x197a739c54f0f29 0x378273ac0e101c6 0x77c3a24e778d2a 0x57c0b24e7983c2) (w 0x29bc2b041659b8a 0x1e540eb87529cf7 0x239c5df41d79b4a 0x15f443c4da58142))))))) (q (q (q (q (q (q (w 0x21fa2bbc5770f7a 0x2afa73ec7c30afa 0x2afe5768501097a 0x39fe3e2857d1101) (w 0x3a063e4857d1109 0x1dda31fc9bd0c7d 0x298a4dec76b0afa 0x15d44404a63941a)) (q (w 0x15d44424e839142 0x15d43ac4e85914a 0x30d42ba89de9d0f 0x16c41158de893bf) (w 0x1b0c63e8792986b 0x3a261c98b109bd3 0x1c1e383857d0fc1 0x28926f4ce891bd1))) (q (q (w 0x12fc27f4e898cce 0x3a3627c85429d17 0x221a747c43f0a75 0x15f44414e918afa) (w 0x3a443e54e938f8e 0x26764ce8e929d23 0x2efc74ac4bd1275 0x11e44ce8979175e)) (q (w 0x39fc73e80a10b1a 0x1b04359499d9d02 0x1b0c6f44e978d86 0x3a66271813a9bd3) (w 0x15e444488ff0eed 0x3a6e5d784a491ff 0x3a762d985b50c69 0x3a7e21f81710a81)))) (q (q (q (w 0x210a3f7c4ad0fdd 0x20fa750c83f0aea 0x32c42be8de5122a 0x32c65358e931d02) (w 0x3a7c38384c71409 0x20fc2be87b2940b 0x2a1a74fc3931bcb 0x2c745714e8f9d1e)) (q (w 0x3a1e7438754963b 0x3a8e3cb85750f35 0x277c5884ea5931e 0x1d542be87489d4f) (w 0x2a1c221853a8afb 0x2e3e5c787b09d53 0xfac502840b1205 0x39fa481ce7d02ee))) (q (q (w 0x2d0c5434a059442 0x32c41db8bbc9687 0x1c2474089a70fba 0x2d0c25e84950afa) (w 0xdc40508e7d02ee 0x1e3405085910372 0x101421385c4934f 0x1c240bb890307ee)) (q (w 0x23e2481ce7d0142 0x18444ce890315ca 0x167474984790d82 0x12f424a87091d02) (w 0x1e3473e81771686 0x23e64d38de50142 0x14fc75480db0e0d 0x12f457684ff1207))))) (q (q (q (q (w 0x5dc05084930e12 0x2874481499d9cfa 0x5dc0508aed09fe 0x26f410287dc9207) (w 0x2e3c0508353069a 0x25c453589fc934f 0x2bdc305828304de 0x15f62be80a108b2)) (q (w 0x108440285cb1409 0x15f41fb8abf084e 0x192c6f28b9f0e0e 0x1b044bc8663134e) (w 0x3a042c88b8f1d22 0x125426384ad133a 0x5dc47c8903097a 0x15f6050878d1cfa))) (q (q (w 0xbf43ee8bed1379 0x37940ff81f901f6 0x8541c4817313b2 0x28645df860b00ba) (w 0x3a6c5d7845915ee 0x131c25e84950afa 0x2842c8899d1206 0x2e3c7488e7d02ee)) (q (w 0x280a2bec8f90f1a 0x2884740464b81f6 0x15f62be857691f3 0x25c62628b430f19) (w 0x2224cec1770afa 0x131448140899ae2 0x15dc0bb899d0afa 0x19843088e968afb)))) (q (q (q (w 0x25e44ba86871d02 0x15140508595134e 0x3a02481c3410afa 0x151405086130d2e) (w 0x2c9a4cece930afa 0x2842be85550f5e 0x151434b8e810fde 0x3a4c73f857d0cc6)) (q (w 0x39f42a983f7133a 0x1a5e050857d0aaa 0xbcc1e583bb1bc9 0x8a403c80c50582) (w 0xf643ee820906d6 0x15f405085570aaa 0x4c408e8005003e 0x131c74b86610d0e))) (q (q (w 0x272421585eb0c22 0x290474085e10f5e 0x165434b897912ea 0x3a4c4818e910a8a) (w 0x155473e855307ee 0x2b8a03cc57d0142 0x1a2c29985e10b4a 0x269c4bc897514ce)) (q (w 0x154c2aa83f70b2a 0x1e473e80a10afa 0x6c12242f38682 0x172c2168981057a) (w 0x2c7400dc5dd0c7a 0x101427d84ad0a66 0x2e3427d46978d86 0x181a3f7c6c30d82)))))) (q (q (q (q (q (w 0x1b043f78533146a 0xfdc33185450d86 0x2842aa8e7d0aa6 0x39fc2d288f90afa) (w 0x15541fb86c10d2e 0xbcc03c8e7d0aa6 0x3a442be80a10cc6 0x16942998ae285e7)) (q (w 0x25d452085e10f5e 0x15541fb82f312f2 0x39f4050857d0aa6 0x4c461f407980f2) (w 0x2fcc58180dd14ce 0x15541fb8e5309fe 0x155c262897d0aa6 0xf2a179c0a10afa))) (q (q (w 0x32bc4bc8de5134e 0x30fc38381310d16 0xf6c50a87dd01b6 0x2ddc31e86030582) (w 0x394c66d8ca909fe 0x101417985a30aae 0x154c2aa83f711c2 0x13144be80a10afa)) (q (w 0x3a7c588469780f2 0x2ef41db87dd0776 0xd04330833d0476 0x2b1c4bc8a670d06) (w 0xbcc2cc86971d02 0x13fc07d85450d86 0x39fc1fc8cdb171e 0x15541fb88e1080a)))) (q (q (q (w 0x25f4050857d0aa6 0xf7a03cc079098a 0x894114832f1886 0x1f743a08143076e) (w 0xd041a9834d1386 0xfdc214858b0aae 0xbce05085530aaa 0x1b0c58e899d1d21)) (q (w 0x198c27d84ad0afa 0x198c1798a051d22 0x13ec4bc84c70a66 0x2e3c74886c1175e) (w 0xfdc21087091d02 0x2842be85530aaa 0xfda179c0791cfa 0xbcc2628cdd12fa))) (q (q (w 0x15f42a9855500f2 0x289203cc1770142 0x2bfc32d4177994a 0x15f627f868705e7) (w 0x15da34bc1f91671 0x6ae0d5807980f2 0x7543a245778a82 0x1d060e8898e8e0f)) (q (w 0x36cc30885751145 0xee403c47ef9d0a 0x1e413f80a091f3 0x2846838a7e84ff) (w 0x240e13f87dd00f2 0x2c424bcc1a90a7d 0x1e7c653839f193a 0x155c1fb85b10b6e))))) (q (q (q (q (w 0x1e342a285550aa6 0x9fc3ee80a10d86 0x1e44bc84fe8f1b 0x6e40f48ea492f3) (w 0x2eec0dc8ea49303 0x29341a680a10b2a 0x28b413f87dd1476 0x130c543478d8f1a)) (q (w 0x291c4a2499d87e2 0x1e36050878d14ae 0x20fa47fc2d511fd 0x76c3a349a797d6) (w 0x29fc4c749bd83a2 0x1e405081b903de 0x280e1df807893fb 0x1da2502c11915d5))) (q (q (w 0x31f43a347078e0e 0x324a50ec6c3186e 0xef41b94a21843e 0x29061de8078946b) (w 0x1e420281ad0a01 0x2844c08078957f 0x221c2ba88a6958f 0x1f7456385948aeb)) (q (w 0x240e050890304fe 0x272250eca1d0ecd 0x298a563c079035a 0x29fc0f881b9077e) (w 0x298e050807903de 0x1f741f78ac7152e 0x1e34050858d04fe 0x2b8c4e9863c95cb)))) (q (q (q (w 0x13fc53685330b4a 0x6e43608ac7035a 0x1f7403c81ef14fe 0x2842c68abf04fe) (w 0x9fe4818ae50f1a 0x28823c6c40709f9 0x5ac5ce49038432 0x28413f85949443)) (q (w 0x1e642bc879684ff 0x20944a38776958f 0xdcc52e85790596 0x296c3ee83bd077e) (w 0x2840f781f103e6 0x28213fc27f00f2 0x238213fc27f0b2a 0x3674341494793ee))) (q (q (w 0x4ac075803095cb 0x15e441240318252 0x15e43bc4129904e 0x284441a4b1d8eee) (w 0x269a508c8250e9e 0x269e09483730af2 0x2e365638b1d077a 0x7cc3ee81b9131d)) (q (w 0x1e3a5c7c0a100f2 0x2e3c360874711da 0x1f740f881e90372 0x1e3e050807903e6) (w 0x1a1c3c886611691 0x280c3c783410696 0x1f740f486c30d82 0x7bc0f989c30a8a)))))))) (q (q (q (q (q (q (q (w 0x9fe050827f00f2 0x1e4c4268cad109d 0x28413f858c8f1f 0x171c12c89e684ff) (w 0x1652501ccc70bb6 0x31f213fc0a104fe 0x2fac7504b498d86 0x293c1dc83bd0fba)) (q (w 0xfdc75184df16d2 0x28b44a28079174e 0x9fc23080a1149a 0x3a0c4a4833c971f) (w 0x251449080fb138e 0x2526526835304fe 0x293c4a483bf0f59 0x1e45c7842116f6))) (q (q (w 0x1eb651d827f128a 0x173c74287ef0c49 0x139449d86831566 0x11e436083f709be) (w 0x1eb413f8461145a 0x1fbc3594625928a 0x126421386830cc2 0x1b042a287ad0c4a)) (q (w 0x189613f80a10d86 0x2843d6c1ef0b21 0x12fc49d47ef80f2 0x1a2a4e3cb2d1293) (w 0x2c2c2ed866d06d6 0xd2c4c04b8f9566 0x1e42c881f30fba 0x189405087ef149e)))) (q (q (q (w 0x7cc2c84625949a 0x2d8a4c0c0790142 0x2e9c2c84b6383b6 0x1c2425e8b42973b) (w 0x284312827f0b16 0x2e7c4fe87a4973f 0x2e7e050807903d2 0x7a45cf89fd0f3d)) (q (w 0x2d0a4fec0790142 0x28466e84c51436 0x16425a1c62504fe 0x2eee24c8b9f9436) (w 0x1e925dfc27f0142 0x2842a285571692 0x237465189f517d7 0x27f43128b43177e))) (q (q (w 0x155c5a4879e93fb 0x21225dfc0a10a8a 0x1dfc0ed8adb1482 0x32743ae8bbf0fde) (w 0x232c4618ca7093e 0x2844fe85b10b6e 0x13ea465c62504fe 0x232c30049fd8842)) (q (w 0x188c53148cb80f2 0x26fc50e4a639196 0x10845bd89c314fe 0x154c2ab8a1b092a) (w 0x9fc03c80a10a8a 0x27d45a188cb0c4a 0x27d603c860114c6 0x2c8c5ee8b4d1175))))) (q (q (q (q (w 0x18441de83bf1092 0x16cc45f8ca7182a 0x89c2db822b07e6 0x27d411685b107de) (w 0x1e405086c11196 0x33745d748cb8c4a 0x28467d827f1436 0x12945c783f693eb)) (q (w 0x13fc0d4853d15e6 0x1fbc67d827f1276 0x27d42c881f11302 0x16420d4c0a100f2) (w 0x33ec1fb84590aee 0x9fc5d781a9097a 0x18944fa89710b3a 0x18020d4c0a11196))) (q (q (w 0x295c3848a5f195a 0x6a45638a590aa6 0x189403c85450aae 0x2e3229ec27f0142) (w 0x16443ee81e903de 0x14f403c80a11302 0x272c3a841a98352 0x267229ec9bf137a)) (q (w 0x2a0c49d45779436 0x13946f489df0c4b 0x12643848ba709be 0x9fc05085450352) (w 0x1892465ca2d128a 0x30cc2b384df09ca 0x1184050858b0352 0x3a1a312c94504fe)))) (q (q (q (w 0x18945d3849b16c6 0x3a9c516827f0142 0x1b0c1c988cb1d0a 0x28ec3008ea10a8a) (w 0x23fc1b948cb80f2 0x337452f8a5b137a 0x9fc50d8709092a 0x2842ab85531386)) (q (w 0x16dc6538a5691ff 0x2faa47fc8ff0b62 0x154c38488dd1946 0x2b1a4b8c27f0142) (w 0x14f44b849a7934e 0x29fc4e1827f092a 0x14f605085530aae 0x23fc29e8c9d1bd1))) (q (q (w 0x270c46585570a8a 0x14f603c86010142 0x1f74213839315c9 0x1b0c31288f9174e) (w 0x28b4050827f0a8a 0x203c26f87ce8c4b 0x2c0417e88e507ee 0x3a8431285751722)) (q (w 0x162c4a28a2d149a 0x15d613f84610142 0x1a0c3ee86611691 0x9fc21380790772) (w 0x27d452b8ac71436 0x151429e85750aae 0xd2c495453d8142 0x26042c887dd0372)))))) (q (q (q (q (q (w 0x1b045278a4d1d42 0x2822bac53d0142 0xfda312c0791756 0x28455f81ab1432) (w 0x272a0d5c4bd0352 0x1e4a361c1b914fe 0x6e453f86c3131e 0x1644050807903d2)) (q (w 0x1e4300853d0142 0x13144bc85908c03 0xd2c3a046c38142 0x4a403c83b90fba) (w 0x2c743618625158e 0x4a62ba853d0d86 0x25e40d584bd1b49 0x28413f8591175e))) (q (q (w 0x1f740f489a68357 0x1e40d589810b22 0x33ec0d58b1d0142 0x14f42ba86010252) (w 0x31ea094c079077a 0x137c5b441ab8612 0x7bc13f87090b22 0x200a29ec0a100f2)) (q (w 0x9fc5b48921097e 0x4540508a2d03de 0x12922bac079128a 0x15d45808a53147a) (w 0x251451681150a7a 0x1e409481ef04fe 0x1fbc094453d8142 0x16c42da86068aeb)))) (q (q (q (w 0x2da449085331436 0x1e405081150aea 0x6a60d4812904fe 0x9fa2bac1d5079d) (w 0x28403c81ef1776 0x2b1c2ba8a5a8c03 0x16442a98557092a 0x2840f7827f0d82)) (q (w 0xdcc2bc883f0726 0x297c1df8a5d059a 0x6a40948a570c02 0x1e41dc87dd0a7a) (w 0x50419580f880f3 0x290403c40a18276 0x3e64de870680f3 0x2082094c0790d89))) (q (q (w 0x116c22241a993aa 0x207c4f9884a84ff 0x213460687928a7b 0x15d63d98843107e) (w 0x15e6011801f0a01 0x18061c986cd1375 0x1a72312ca7f0799 0x1b2446e46c199aa)) (q (w 0x6fc3a346c38d8e 0x333445f47078392 0x1c2444f887f0f86 0x1f3e03c8ac48e83) (w 0x20ec3b988f70ea1 0x6e40ff81f903fa 0x1fbe4b281288fbb 0x3a7454b8ba70bca))))) (q (q (q (q (w 0x1f3a401c58b03fe 0x200c2ca480f895a 0x200e2ae85450e82 0x1efa312c3930c49) (w 0x16a64588ccb0b52 0x38343be8cd90f7d 0x20cc6c688cc90ff 0x399c43d48cb8f8e)) (q (w 0x22c40e6886291cb 0x23e60e6885891ef 0x21ec42a81e10ea9 0x161e03c858691ff) (w 0x1f1a47cc8f90f79 0xb3448a494591ee 0x1ef40df879a92e3 0x1dd40dd87b492f3))) (q (q (w 0x7143b449818f2a 0x1e436186c4934f 0x26f603c8a289377 0x24ea4dfc0790b09) (w 0x7a449a49c39c5a 0x1e455349cb974e 0x119c537856693ab 0x27524efc9870b42)) (q (w 0x21e41dc88550d9a 0x28661b88de693eb 0x39143ca4a1d80f2 0x2874366885910c6) (w 0x308a4fac9f50a8a 0x8ac2d9849f05e2 0x7a44e58595044e 0x27d61dc83bf13ea)))) (q (q (q (w 0x182c31d85e71771 0x2bdc22d8ba51456 0x159c2c581f107e6 0x277c49d84df1872) (w 0x28a61dc83bf1672 0x8b42d88cfb0355 0x28144fa8a291396 0x378c24641ab86e2)) (q (w 0xd046db868b0bb6 0x2ef24fac1bf1a42 0x27d442a83b71322 0x1ee43cb8d7d1106) (w 0x6fc69849f590f2 0x1f1c3d188d91066 0x6e43004a058d82 0x28144e387411872))) (q (q (w 0x2ce44fa8371127a 0x218a300c1ab0a8a 0x27d466a86010d3a 0x18062a281ab1672) (w 0x2642502c0791625 0x281442c4a2d998a 0xdc449e86011477 0x236436389d48c03)) (q (w 0x2dc449d46c18d82 0x33ec4e38741167a 0xdc449e8cd50d82 0x6ac2a28b3913ea) (w 0x28b43cd46c180f2 0x2ef436087bd1146 0x18060d58601076e 0x18ec1ed82bb0781))))))) (q (q (q (q (q (q (w 0x162c57b845b0c16 0x24ec26f8c390ace 0xdc459c860113be 0x24f440146018356) (w 0x1b3431246c186e2 0x1d06334836a8c4b 0x351c341868b05c2 0x3a745d386250bca)) (q (w 0x320a170c58b03f2 0x6e417046258b62 0x1a0c130874085c3 0x25943d78a671a8e) (w 0x1ed43e786c5095a 0x7e45b7854505c2 0x28ec03c8ba7126a 0xdc41e0855f0c4a))) (q (q (w 0x6ac3608371127a 0x2e9c49a81ff0c02 0x18042af86c10c4a 0xfb42b041ab8356) (w 0x68c50e42e187d6 0x1e461246018356 0x1df40ed875a8c4b 0xee430046c19cf2)) (q (w 0x1d0647c889c8c03 0x261c2d084671cf5 0x179c30b8c1a9007 0x24ea4fac63d0c76) (w 0xdc449e8545101e 0x29ca407c80305c2 0x2cb470c4a2d88c2 0x1b2c2d44a3b967a)))) (q (q (q (w 0x18040d58545143a 0x11842338a2a8b53 0x290626f893a9457 0x18bc5164a4d8ac2) (w 0x369c64f4a4f88b6 0x181c17582e507ba 0x1efa1eec467145a 0x1b2c30081ab101e)) (q (w 0x28b22d4c5a9143a 0x1e4519460185de 0x22743658a1c901f 0x2e520d5c1ab0b52) (w 0x1e454545a992fa 0x1e43618a189467 0xb3c4f94a578356 0x33ec235868294b3))) (q (q (w 0x1652235c55d0abe 0x39143d24a5b8372 0x33ec5124a5d91aa 0x1b24366886494bf) (w 0x29ce0d58a1d14c7 0x1014605864f1759 0x11ac2d485950bc2 0x15742af81ff174e)) (q (w 0x1a0c2e186569517 0x2a9e0e38afa952f 0x2a2e1db8cfb1515 0x151454589df14b9) (w 0x22cc4428a5714e6 0x6ac50e86cb0d92 0x2ce44e187a494bb 0x270e03c81ab0a8a))))) (q (q (q (q (w 0x12b41dc87cf0f91 0x2e9c2ca842109f6 0x22cc52e89c303fe 0x33ec50e86cb0d92) (w 0xdc449e854514e6 0x13ea4e1ca570356 0x137c2728a1d952e 0x29762bc8b0894af)) (q (w 0x270c45286c91431 0x16520d5c0790356 0x28660fe89c38936 0x22ca4d3c1bf134d) (w 0x2044f94a739c76 0x14b603c852c9517 0x2a5e24d82030b29 0x21543dc81c90ea9))) (q (q (w 0x2b162038910957f 0x16c411385b31699 0x2b6e2308634958f 0x216c3ce81bf0f7d) (w 0x37432f4ae59b8a 0x2bea580c4ff17e2 0x4ea584c8a511f2 0x1f2258ec0ef0222)) (q (w 0x1f3a591c7b9090a 0x216a3e7c4ad0d42 0x30120eec6c103ba 0x10145b08501004a) (w 0x81c4e146c18b42 0xc244948c669387 0x2d2669287ee9687 0x1e2a3c7c78f1075)))) (q (q (q (w 0x26044d3876b03a2 0x2134578884e9303 0x28ac5d149a7907e 0x12343d94b63990a) (w 0x1fbe34987ee96e3 0x2d740df83bd0f79 0x119c22d8283053a 0x2d8c52088a50ace)) (q (w 0x21641cf8b4913be 0x25943f788430f36 0x2dee2b18b390356 0x2dec0d583b90ae9) (w 0x26ea2bacb7b076a 0x277c59c8b630d26 0x81c61c49bb8aea 0xa0c14e823b14aa))) (q (q (w 0x26ec42188a11052 0x29042b3846708b6 0x2dec2ba89df16c6 0x15d62b18b390356) (w 0x210c41f8a371099 0x376a4ddc0791a4a 0x12343da4a3780f2 0x12b41de86cd0f2a)) (q (w 0x2dee366885896c7 0x15144dd8a3716c6 0x2cf449d84ad0356 0x2ce467d89c70e12) (w 0x1e4a4ddc5750ac6 0x1ee251bc84316e2 0x28da3cbc797091a 0x12b44dd83b9076a)))))) (q (q (q (q (q (w 0x271c3848b3d1276 0x158c67d8b390356 0xeec3c749bb8aea 0x1e3e1de878e946f) (w 0x21546d98d590d71 0x326c3a34b3d94c6 0x1d4a3a3c7a30f4a 0x218c3da886503ca)) (q (w 0x283c59e87471666 0x3564676474794c6 0x21543bb87b9104a 0x1e141a58834967b) (w 0xe7c5ae898f16c7 0x1e944ae876896bb 0x1ed24aecb5d0f22 0x25743ca8863181a))) (q (q (w 0x1d1c1018a63167a 0x151451b829d0f1e 0x26ec6928b390356 0x22923a3c5630372) (w 0x1e6c42c88a3195a 0x1d1e4dd85450e8e 0x1e3e67d8a571d11 0x213c3d981e50ea1)) (q (w 0x1f220f2c83f109a 0x257603c88d5165e 0x1d620f2c3b503c9 0x21e445188a51c7e) (w 0x81c1db829d03ca 0x159c61c8747161a 0x2ce40d589bb0f1e 0x1ed20f2c5630aea)))) (q (q (q (w 0x27a23a3cb451666 0x1e2c3c887a1011e 0xaca3a3cb3d0e8e 0x1b343a3478f97be) (w 0xa743a3c2030f1e 0xb0431782bb05e2 0x182c51685e704de 0x2d6c5148ba507ba)) (q (w 0x159c2338cfb1276 0x277c5208c390372 0x158c2ba8b3903ca 0x1d7c11d874e853b) (w 0x21844f4882087bb 0x242452f456397be 0x2d6c2b38467053a 0x7944ef893b1482))) (q (q (w 0x79659c857519f6 0x28ea14ecd03187d 0xeec421456799f6 0x1e3e26f8e608aeb) (w 0x184c1fb83bb1091 0x1eca484c55d0abe 0x20ec69283bf18f2 0x6ac0f28909108a)) (q (w 0x2b1c1fb49098776 0x26ee2ae855f0c26 0x1b1603c81a30d89 0x277e42a86250ea5) (w 0x34940f289bb0d89 0xef447249099212 0x2e9c3848ae09453 0x14aa51bc55f19f6))))) (q (q (q (q (w 0x10cc6f1852b80f2 0x1b1669286c49477 0x2f7c43089f31041 0x2d2451b86c494af) (w 0x24242d18a6f03ca 0x214c36387fe8d8b 0xed40d5883f109a 0x159a51bc6c51213)) (q (w 0x7fc62e45679376 0x15843008e389377 0x12421989bb108a 0x1e4424883f109a) (w 0x2b86365887a8c03 0x168c53783b50c01 0x28dc0d583b70ace 0x210a2b3c6c503ca))) (q (q (w 0x6ac2b38601876a 0x29ac18e45678d8a 0x56c10c431d941e 0x5960b28d948d8b) (w 0x2e9a51bc48511a9 0x16a467d864f16e6 0x11ae2ae855f08d6 0x8bc39782d1142d)) (q (w 0x1b74242839b0bf6 0x20ec42788450866 0x1f5c41f884d108e 0x2bc445942d18b72) (w 0x2bb448d45a99162 0xeec16845fb8cbe 0x159c0d586410a8a 0xb460f28b4908d6)))) (q (q (q (w 0x2c0ad828d0719 0x2bc664f8b85187e 0x4bc0888d190335 0x2bc4111836b0262) (w 0x1394328856108d2 0x170c1de8a1d0d16 0x2f2427f8aed09f6 0x11ac1688599134e)) (q (w 0x2d240d5856703ca 0x1b160af86c4943b 0x11dc23a8433146d 0x33bc2804a3780f2) (w 0x29e434385c3193e 0xe341de827b0d06 0x257a578c6c50432 0xdaa4afc0790a8a))) (q (q (w 0xa3453c86870452 0x276408b895f071a 0x19543278af1000a 0x349450e84ad0992) (w 0x2d241688599134e 0xa360d5856703ca 0x277a32ac1a31c1d 0x11840658a0f07a2)) (q (w 0xd0467f82670ac2 0x397453c868b09ca 0x15142cc85a90346 0xef45c280790092) (w 0x6ac4d386550bc6 0xe3c2a285991a4a 0xea464f81910332 0x16644d3828d0756))))))))) (q (q (q (q (q (q (q (q (w 0x6ac2b381e508d6 0x377a0ccc2d11692 0x213c4228049059a 0x1e441f884d1076) (w 0x36cc54e8b5284cf 0x11ac43d8809110a 0xb342b68b52851b 0x68c42d88b314e6)) (q (w 0x1ca22b6c0790092 0x57c0ad816515f6 0x132410a838c82cb 0x28da2d4c5fb1236) (w 0x3413d806300f6 0x2c2c1fc81650b52 0x11a41de856d180a 0x11ac133828d17a6))) (q (q (w 0x2f8a0b2c3f30a8a 0x5960b280050816 0x1a0409e8aa70ed9 0x36c40068dbf001e) (w 0x197c32c84f9115a 0x2d4c1c08c051616 0x15b61d58bd3077a 0x245f085e30b91)) (q (w 0x6442b680050816 0xa340b281970756 0x11ac1338bd307e6 0x66453785610a8a) (w 0x6ac5a4846b05a2 0x5962b3827f03ca 0x22741dd8aad1019 0x22943088b4908d6)))) (q (q (q (w 0x21e442188591146 0x159c0f281ab02ca 0x6ac300890902cb 0x37842d3419982ca) (w 0xedc63b83b9107e 0x213442788450866 0x180423583b5107e 0x7940d581650332)) (q (w 0x28cc42641658ace 0x23520ccc545107e 0x2d22133c8cb059a 0x2c0c2568199076a) (w 0x6ac0b285a314de 0xb344f988288333 0xeec3de880d011e 0x22941da8859077a))) (q (q (w 0x66443c88431142 0x6660b285670356 0x20fc42686c90ffd 0x17e44e4427f909e) (w 0x1a1c34182f70682 0x209435986610cb2 0xa362d18db314c6 0x1652133c26710c5)) (q (w 0x13ec0fc82d18842 0x14ac256865f053a 0x1241de82670866 0x2e9c14685a30776) (w 0x6640d5827f19f6 0x794692856702ca 0x9fc1da80790a8a 0x1612146c1ab0ace))))) (q (q (q (q (w 0x220405284d91452 0x21f44358db3110a 0x29603c8a6310f6 0x159c0d583bb04fd) (w 0xef451d826689b3 0x136403c80491a4a 0x19d43208545014a 0x6ac692819904fe)) (q (w 0xa342b0844b05c2 0x159c0b285a314de 0x159c0d5827f076a 0x6660d58575014b) (w 0xef44f9808f0f79 0x21e442c82cd1052 0xed445081ab1086 0x210c4528199101a))) (q (q (w 0x6ac2b38165014a 0x214c3638de6814b 0xa0a0b2c0790356 0x1fba0ccc46708b6) (w 0x1f120b2c165076a 0x23c60442678392 0xa0e1a68a5084ff 0xa361f983f50ac1)) (q (w 0x136603c8b131075 0xedc02481b31515 0x13644e189bb0ea2 0x20fc49e884b103e) (w 0x2e9c235855d0356 0x136603c81e519f6 0x1a2c0fe86171341 0x179449a8a071a8e)))) (q (q (q (w 0xe32295ccfb0e12 0x6440c381fd063a 0x57c1d5838c830f 0x258c2238621053e) (w 0x1a0c27d864f15c6 0x61c2ca84270842 0x14ac1de80490abe 0xeec2ae8cfb174e)) (q (w 0x1e40f280a509b2 0x13ec34b82d0830f 0xef40c38d5f053a 0x59426c8cfb174e) (w 0x13641da81e5014a 0xb04674418782ca 0x119c516860b0323 0x68c6f342d188b6))) (q (q (w 0x33d218ec079030e 0x158c1a0832b14ca 0x330433486870346 0x9bc1c183891772) (w 0x182c16083bd0bce 0xa3451686350c32 0x12422d846708c2 0xa3603c85610332)) (q (w 0xe0e467823b1069 0x181c49d864f14bd 0x119c0b281e5051a 0x29042b0831d08b6) (w 0x2940c382e11006 0x24f4407884482cb 0x359a0c3c1870356 0xed40c3428d8d96)))))) (q (q (q (q (q (w 0x139452f416582ca 0x1ef47198758830f 0x2e9c49a89cb03fa 0x286452a431d913e) (w 0x2034450823b063a 0x7945d383bb0d82 0x6ac421889f014a 0x20a442c834d0d8e)) (q (w 0xef4584431d82ca 0x151452085611456 0x6ac4218879113e 0x2274052880305c2) (w 0x594454831d02ca 0x5940d58843076a 0x229413f87bc863b 0x2034295823b077a))) (q (q (w 0x11ac5d383bb1142 0x227c05281e50aba 0x20a40d5884310f2 0x7960b28859063a) (w 0x23e455686a9079d 0x9fe42c82cd077a 0x4a413f82d11149 0x210c0cc880d0476)) (q (w 0x200c44e88a1149a 0x2945bd81e505c2 0x59441481ab10f2 0x6ac0b28843076a) (w 0x666097819a814b 0x6ae3ca8a4310c5 0x79624d81f10b29 0x1d220f8c07919a1)))) (q (q (q (w 0x1f3213fc78b03aa 0x1ec2168c8b7039a 0x26e2170c82b039a 0x1c1c13f431d8476) (w 0x24ec5208c5e84ff 0x1e42784389814a 0x136603c858888d7 0x160a278c0790a5d)) (q (w 0x1e427a452b80f2 0x13de03c84f689eb 0x2462279c07909e5 0x1e4239452f80f2) (w 0x11d603c847488e7 0x11da238c07908e1 0x1e458c447780f2 0x158603c8b548abf))) (q (q (w 0x2b9a067c079019d 0x1e4227456380f2 0x12603c8048889f 0x2ff22b3c07914f9) (w 0x1e440e456d80f2 0x160e03c8b468aeb 0x10d22c2c0791b35 0x1e455d443580f2)) (q (w 0x16a603c8bd48b13 0x2a322e4c079179d 0x1e454f45f980f2 0x180603c8ab88bf7) (w 0x15921f2c07907c9 0x1b34433407980f2 0x2ad45a088d08acb 0x8143c38101110e))))) (q (q (q (q (w 0x1b3443381f30f96 0xffc6a688d08c23 0x103c2e54619918e 0x234411885db12ea) (w 0x4c0168251002e 0x188c606843107ce 0x1fc3fc88c50cea 0x40427b84ed110e)) (q (w 0x17942f98b268863 0x450d85550876 0x10c445384bb0a76 0x1cc439086f70e2a) (w 0x11fc37a83e90fca 0x13dc23a842f095a 0x1444283861908ee 0x1fc43988c5118e))) (q (q (w 0x40444382070eca 0x7cc3e582050f0e 0x10c630886cd10ce 0x2e6423fca1b0711) (w 0x22642c689750a23 0x1f2a218c431118e 0x10c42ca45558772 0x10c40a887a68863)) (q (w 0x2e720a8c6cd10ce 0x1592218c499118e 0xd92218c43103fe 0xd7c35343658bce) (w 0x185c1378ac28acb 0x5245ed837d08e6 0x21443e58c150732 0xee41b285651036)))) (q (q (q (w 0x1e9c35f83b7076a 0x231c38486cd10ce 0x544218888708f2 0x20403f892c8863) (w 0x1d9436688670862 0x5464438151093e 0x22666b80890f61 0x2082218c6cd10ad)) (q (w 0x1b343ba46118d9a 0x195636688608c33 0x11aa34bc6cd10bd 0x40c27a46a7895a) (w 0x1b0625684f28d67 0x186a38ac6cd1aed 0x33ec473472185ca 0x19a41308d2e8eb3))) (q (q (w 0x179415186830d16 0x1fbe67d8d47140e 0x13da3ffc6cd10a9 0x1b343da4803895a) (w 0x203608586109013 0x20763ac86671635 0x4d4275c80309d5 0xcac27541358412)) (q (w 0x4d40fc836b09d7 0x29e4404880d07fe 0x4d62c886670d0e 0x18441b5810309d5) (w 0x29e409a81ef0c32 0x19541ff849f0d0e 0x207421887ff165a 0xfb44e386670b1a))))))) (q (q (q (q (q (q (w 0x4d60a887590b22 0x20243ff86cd0355 0x199c6aa41ab96f6 0x29ba275c6830c6a) (w 0x1d1c5dc47599596 0x182c13782bb0092 0x116c51682c10356 0xffc3ac83f715ee)) (q (w 0x6e421885450ffe 0x54409a8697174e 0x179c2e785950caa 0x4d434b84eb0bb6) (w 0x35ec3ff41ab82a2 0x6ac1df86110092 0x13ac2e785db0caa 0x10c434b813502a2))) (q (q (w 0x5440b281510fde 0x19520b2cb7b026a 0x199c34185cf0eb2 0x2cb4218865507fe) (w 0x126438489c70ffe 0x1a5c09a815102ca 0x6ae1ff84f682cb 0x98415186cd183d)) (q (w 0x126434b8d47140e 0x1794341868b0cd2 0x54434b81651436 0x2b5c3dc4165826a) (w 0x20c2275c877104a 0x1d1e44987c515ae 0x5942f285731269 0x1fbe51683f68eb3)))) (q (q (q (w 0x1d1a401c0a51a5d 0x1244e884eb1a0a 0x185c31d8479076e 0xdcc1a082f70772) (w 0x29bc343865b0b46 0xb943338b2d09be 0x34f440180a5076a 0x5440b28cfb06ca)) (q (w 0xb9451683f7026a 0x1d641b28cfb1006 0x54409a81651a7a 0x1d6467d81351436) (w 0x31bc5d98686826b 0x18cc2ca415187aa 0x11cc66144eb87b6 0x1824217826f056e))) (q (q (w 0x11e43168a870a76 0x16341f884e114d6 0xf7c1038a1b11ce 0x25d4343868b09d6) (w 0xedc024898502a2 0x4d432085a50772 0x321c6a38b9e82a3 0x542275c3d907ae)) (q (w 0x11ca0a8c4eb19ee 0x245446644eb885e 0x18b44b147479096 0x12cc3cb47598926) (w 0x160a3cbc87710f2 0x1e2c3d984b30a92 0x265c41445838f7a 0x160c662879b0732))))) (q (q (q (q (w 0x5440f981ff026a 0x2acc32385c49007 0x176c04484f707f2 0x7cc10284ed0d7e) (w 0x1e82323c1350966 0x13b43cb83ff091a 0x12cc32384f70966 0x7fc09a81510b06)) (q (w 0x200c421464783e6 0x12343b4479782a2 0x1e5c25986470202 0x8140ff81f30b06) (w 0xdcc2c1c151026a 0x13841c488e68c8f 0x33ec34586870bb6 0x191c27f83d912ea))) (q (q (w 0xe2609a864102a2 0x37c26784e10fe5 0xe2409a864102a2 0x25d440884108713) (w 0x4d43208aed09f6 0x122208c58306e6 0xe242084583876e 0x104668487568713)) (q (w 0x36fa1c4c3b50711 0x257445246478d92 0x1e5e36487a5110a 0x22d23f9c34f0679) (w 0xefc02448038b2a 0x33dc1968ca0901b 0x15142c348119566 0x227e035819c903b)))) (q (q (q (w 0x1c4a451c3bb0091 0xdaa28bc5170a3a 0xee4433436b865a 0x232e4c787a68a3b) (w 0x122c2c384570c51 0x1a1c2f289728917 0x23c23a48f98d16 0x128622c84a09213)) (q (w 0x243e48782a31525 0x4a22ebc2570bad 0x24661de89159bda 0x24b60e687cb0db2) (w 0x30a4afc4790a55 0x25ce09680f50c92 0xeb40c78a091829 0x1b54094418f875e))) (q (q (w 0x1476496851c9343 0x30470882e91829 0x269e096812f01e6 0x219c17789a111b5) (w 0xe40998e249343 0x5846fb89a10182 0x231c035805702be 0x26863b2878710ce)) (q (w 0x50c4ddc35d1829 0x30417189c785d2 0x1c44e349c9934e 0x26ea4e3c7a70312) (w 0x271c1ef89bb86c6 0x640c789c900e2 0x36c4d08727003e 0x1e9c3b2878710ce)))))) (q (q (q (q (q (w 0x305401c8142831f 0x26ec1ef83ad0326 0x319c60a49a180e2 0x26ec4d082e9017a) (w 0x36124d0c7a700e2 0xebc1d68c1505d2 0x1e9c4d089a70336 0x235c2ff88a69343)) (q (w 0x206c443860b0a82 0x16402d88db131a 0xcbc3938649012a 0x32c0a180d301ea) (w 0x50a069c01f118e 0x305401c80d30326 0x38741ef8851075a 0x3cc5c340d39376))) (q (q (w 0x34c05a82e9182a 0xebc0cc8e10816b 0x63c4d080b500e2 0x7043c387650f4e) (w 0x14743e581c70396 0x2d649688670372 0x237c1da8ded03e1 0x3052069ce1106ce)) (q (w 0x34c4dd80f3176a 0x66c01c8e12831f 0x34c4dd818f0272 0x64c72c8c14831f) (w 0x30520ccc9bb01e6 0x4e401c80bd1c96 0x34c4dd818f0332 0x72c0e087650f4e)))) (q (q (q (w 0x219c0dc83b90f96 0x19fa069c0b5125a 0x22642e5850b192a 0x1c9c2bc80230042) (w 0x304065805708fa 0x236c1a0813701de 0x15c053418f91be 0x142c4af81a7018e)) (q (w 0x4ec01984ff1132 0x1b440d285451832 0x63c32480ca8333 0x1b440cc813701ea) (w 0xebc708836711be 0x231c11182e300e2 0x368460a418f876e 0x6664dd83ad0316))) (q (q (w 0xf7c1748d931829 0x1e9c0c789bb0332 0x6e40e581c10eca 0x34c05a892d10ce) (w 0x2d649688670aaa 0x2d43c381c70aa9 0xad205ac92d10ce 0x6f42aa40d39ab6)) (q (w 0x2d452d88b4831f 0x2e9c0c787a68333 0x66424f87650b22 0x22d40dc88c7126a) (w 0x37b44de418f816a 0x63e0c788db076a 0x63c0ccca0510cd 0x7543d385571a66))))) (q (q (q (q (w 0x63c43380b5116a 0x24643e5451d8eca 0x231c71887a7037e 0x219c36680b5116a) (w 0x22d228ec51d031e 0x6e428e80b50b22 0x231c2ae8d3e8a3b 0x1d9405a88b50372)) (q (w 0x1e1c0e887a703b6 0x16440c788670a3a 0x2d605a88b50372 0x63e03581570339) (w 0x338228ec2250be1 0x15762178555811e 0x10bc2fb89b311ad 0x11cc3148e370c1e))) (q (q (w 0xf341268b248bef 0x11e423845ff87a2 0x229e0e187748cff 0x11260b780df0891) (w 0x278246bc48908e9 0x116c22349198986 0x18640f78808925b 0x13dc0d181030216)) (q (w 0x19541ff85950c22 0x1ffc32086971732 0x10c45bd84b30b1a 0x68c4b28a6302ca) (w 0x18644ba8a1a8c33 0x59432086970b1a 0x18664b28a630346 0x1224afc6cd10c5)))) (q (q (q (w 0x2b4c4b1498d856a 0x2e6450d84e50b4a 0x124c4b281650c82 0x298c30c87090932) (w 0x1d4a4d0c1a30d2e 0x11d43ff49a78d9a 0x18424d9c61908f2 0x172c1a0823119c6)) (q (w 0x10c44b285db19ee 0x269c03f89b307f2 0x68c5318619093e 0x26cc1ff86550ffe) (w 0x269c3ff843100fe 0x68c5318619093e 0x172c3368bb08c23 0x19542ed8ab319ee))) (q (q (w 0x10c44b283f907fe 0x298c30c87090ffe 0x122336c1a30d2e 0x26cc38ac3bf0e2a) (w 0x184440481ef0cda 0x16445318619093e 0x2dea308c1a31342 0x2c8432a466d96ca)) (q (w 0x25940b285cf0bb6 0x68c53187ff0862 0x2a1a4d0c61112be 0x124c4b28a1b156e) (w 0x186434b87090932 0x268430881a314c6 0x186423c87ff0cda 0x1952336c61112be)))))))) (q (q (q (q (q (q (q (w 0x268433683ff160e 0x186424c86110b3a 0x259453181650c82 0x10c63ff84310346) (w 0x298c0d1849f0e29 0x10cc239807f1012 0x1ffc24f89a708f2 0x25d449d84bd16f6)) (q (w 0x298c38481650c82 0x259421881a30d2e 0x18444b1895e8c23 0x24ec25e84e115a6) (w 0x59432089750b4a 0x1c2424989650862 0x13860d1869714c6 0xfe455781ad1011))) (q (q (w 0x138440884ff09f6 0x259421881650c82 0x1ffc24f89a708f2 0x2902270c1a314c6) (w 0x1c2427085911732 0x190421889750d2e 0x298c4b281a302ca 0x1384288858c89c3)) (q (w 0x594320843112ea 0x68c53189650d2e 0xda41b08cc082cb 0x1a2c2f38b0e8347) (w 0x6a653f81a88863 0x2aba1c8c391132d 0x179c5c144e187fe 0x163423c84728a23)))) (q (q (q (w 0x1846219869d0a8a 0x14f230cc1650251 0x11644b1453d99fa 0x10842e246558c0e) (w 0xd3467145c5960e 0x1a5e6db88548cdb 0x161a34ec5611131 0x11e41de87bb039a)) (q (w 0x7642c347158db2 0x15144488aa50f32 0x1eea36cc6d907da 0x1ffe6968373077a) (w 0x215c404c3b506e5 0x24d45ce47ff8ffe 0x225c37180ca92bf 0x62400f813a92cb))) (q (q (w 0x268601980cb0192 0x24de00f8d7f126d 0x151c49b8b5f0281 0x58c44587ff0312) (w 0x50a49bcd150066 0xcc3ff893716be 0xdcc51a87bb1a2a 0x5944488e31111a)) (q (w 0x11e42b8493790ae 0x59449b82c11342 0x58c44587bb0ffe 0x22341b98d15146a) (w 0xdcc1da88911c62 0x24de48588968ae3 0x38c24d0c3ab1b69 0x7d42b849a79122))))) (q (q (q (q (w 0x198c22987129367 0xbfc28d85150d1e 0x151438089bf0b0e 0xa540cf86df0dce) (w 0x3341e6838f062e 0x226c19d83d10242 0xd041b480fb003e 0x1f8c44781430276)) (q (w 0xdc441387ff10da 0xed442b81650496 0x192449b445386e6 0x32c405889b0a37) (w 0x1ac04a836904c2 0x2244090821d0282 0xed442b88270ffe 0x114c07780f506e6))) (q (q (w 0x269c44680391366 0x10b46b6493783ea 0x9a444d851b0196 0x202c0a0836904c2) (w 0x24dc04c801f0046 0x1ffc448845301ea 0x269c44681f5104e 0xdcc1da88570072)) (q (w 0x125c06540999366 0x1a2c4a6445380e6 0x202c42b87ff1882 0x20740cf451b84ca) (w 0x32423c83cd071e 0x1ffc0a1834104c2 0xe44d3888d03ea 0xdcc1da885702ca)))) (q (q (q (w 0xaa49bc0991366 0x1cc10e83f70842 0x98412d80c100d6 0x3d401c81f5025e) (w 0x1cc52549bb81de 0x146a4e3c0c104da 0x48401289c705be 0x192444b89bb0282)) (q (w 0xdcc1da81f51122 0x3bc07a80990072 0x9c216451b926e 0x1cc0a0821d07ee) (w 0x30c130826500d6 0x3d4077851b0192 0x7d44488099126e 0xdca04cca350072))) (q (q (w 0x350444b451b8776 0x30c4ddc649126f 0x18c22d83f70076 0x3bc2a2893104f6) (w 0x1c40cd81a101ea 0x268444687ff1122 0x269c2b883730132 0x1c5406449c783ea)) (q (w 0x31c44a683d10582 0x67c2a2888d0ffe 0x3cc1da885702ca 0x7d44d385710e06) (w 0x271c1b980991342 0xcd409980e68e2b 0xec1fb84e509be 0x1ac49883010e2a)))))) (q (q (q (q (q (w 0x3cc0cf819b08d2 0x268444889c70e06 0x7d42b883730132 0x11e44e980c888d3) (w 0xd041ae88570b0e 0x226c36885450ffe 0xcc038870318e2 0x15c40cd819f08d2)) (q (w 0xdcc04c89a103ea 0x1c0c63389a7111a 0x2644d0819b00e2 0xcc0fa857106e6) (w 0x151449b46d188d2 0x1c0c03881a112e6 0x1ffc44886d101e6 0xdcc04c89a1111a))) (q (q (w 0x1b460fa89a70ae2 0x68406185451375 0x3d4079870300e2 0x4ec0fa87ff1122) (w 0x223423480330da2 0x15c41b980991342 0x1a72234c1f5134e 0x1b7c38082ff0c82)) (q (w 0xcec19e8295049a 0x226c4a683d1079a 0xc4c638816510ae 0x1c40598703076a) (w 0x48406680ef0336 0x223c07d801f1a2a 0xdc441387ff0fc6 0x2644d08a3503ea)))) (q (q (q (w 0x4ea126c46906e6 0x26840fa819b0166 0x93423483730132 0x11e42428964849b) (w 0x15c63ff8586852b 0x225c05b803b0fdd 0x21dc2b88485052a 0x6842a283b502ca)) (q (w 0x3d4079870300e2 0x268423489b3049a 0x7d44d3888d0132 0xf3a04cc3731122) (w 0x2643bc424d9aa2 0x11a659a8778852b 0x1a122b8c48f0b0d 0xdac345469d86be))) (q (q (w 0x1a44094436b8d06 0x1c564ea888a8da3 0x1de2234c7ff08d1 0x1a3c09447ef91fa) (w 0x1e641a5829490ef 0x215c2348826852b 0x1e62234c80b1012 0x1ffc234809917f6)) (q (w 0x202c404885702ca 0x209c3ff87ee88d3 0x155c59987988fdf 0x15c444686931116) (w 0x11a409487570a8a 0x202c3ff8857059a 0x2fea445c80902ca 0x7e42c848fd8ffe))))) (q (q (q (q (w 0x1fbc47e87991263 0x5944058857059a 0x148a445c88b1012 0x107c1f487250a5e) (w 0x18a431584d708ae 0x223403c848f0ae2 0x1d5c3f781231116 0x59442b82cd08d2)) (q (w 0x223c51a87bb1012 0x1e640587ff10da 0x1e222bc3b510ad 0x1bba03cc3730776) (w 0x7e44af425584aa 0x123e1a68a8888d3 0xf3c1e8839f0529 0x2b3214ac8270ffe))) (q (q (w 0x1de41a58517164a 0x15342a787990132 0x209c43687e3111e 0x135e6bc81288133) (w 0x135c291c3b502c9 0xe1c29f44d786e6 0x38c266452f8ca6 0x344a29ac4df0a6a)) (q (w 0x225c29187ff0bce 0x15c642b837300f2 0x1e6442b87ff131d 0xdcc2b88d1f1342) (w 0x35122b8c809071e 0x20241b985230ffe 0x116430d46ef871e 0x1c0c1fb82a11316)))) (q (q (q (w 0x1bbc2f385e50cce 0x1e444b8891112a 0x1b442b8833109ae 0x4a22b8c3730a46) (w 0x148c3ff83cd1a1a 0x215c44d85cf06e6 0x91a377c809129a 0x1194155479987fa)) (q (w 0xfdc13e86170c36 0x224433486670e06 0x173c1b984d70f32 0x225c2f285e70ae2) (w 0x1bbc4b388270476 0x1b4444a457180f2 0xdcc29185710c37 0x2f4a2b8c3731146))) (q (q (w 0x8ec1fe479987fa 0xff4609861a87fb 0x8ec3cc87031b92 0x209c4b383bb1016) (w 0xdcc29184d71122 0x225c2b882650b9e 0x1b421fec6ef00f2 0x15c644a83730a46)) (q (w 0x135c44985a11699 0x1b462b8851b07fa 0x894114829505e1 0x146c16083730a46) (w 0xad2178c80910ae 0xb0411d83bd0822 0x171a371c8970dc6 0x224c36885a104b2))))))) (q (q (q (w 0x15c62b883fd09ae 0xdcc03c82f10dc5 0x146c40588270ae2 0xa5451a841085e3) (w 0x209c1b9852313e6 0x1c5436c8918852b 0x11e4324849f111a 0x104629188910c7a)) (q (w 0x1ffc48080990b0d 0x1eec44683730a46 0x18f42088479093e 0xa5416582c70eae) (w 0x135c03c889706e6 0xdcc22b82f107fa 0x16842108c548133 0x185c30d429591f6))) (q (q (w 0x225c31b83730a46 0x104617883fd00f2 0x104461185a10b89 0xbc404c88930c7a) (w 0x1e444b84d707fa 0x1e41dd880a80f3 0x1b1c3e6407986e6 0xbc650888208133)) (q (w 0x10da1feca0f0569 0x14243894411889a 0x1b1c09444378a0a 0x135e365860088af) (w 0x219c43308e5 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(13,1085494517749588166),(20,1058472916629209118),(24,9135366580454382876364234625415968725275754283025),(27,7416311777694326096007),(30,596751179678757247349001887889),(33,62871485144761566481203340),(36,1425454),(37,27808061132981099225554955),(41,8892398125847945208020),(59,544755279439118145865691332752),(60,1753174),(65,122406174417886809864421391),(68,117658348617751),(76,136350046101534),(80,64078972100324597892792456),(81,95668115996815),(82,133605495619799),(90,16241279009),(103,102158438020457321854566470),(105,2028404386284037923464872620023822),(106,8117414157133615882380),(108,102265185591326),(120,64383048328715367900954771),(123,544757697290793403921059741836),(124,702645114417717281),(143,117657945956491),(148,1048698),(154,1121528813466951794),(167,117570471193471488694116358),(168,9187564039927309541505),(170,716158662817660982),(178,1572993),(180,1040455773099180166),(182,128108205932745),(186,981886983952629915),(187,75264561576132711257186504),(195,9187559539076595622088),(199,66496823753066854013345931),(200,97318255058982),(204,133053792862322),(209,9187505471138766872729),(212,136352327991353),(213,463918595878543382),(215,1035951066040360999),(216,6678437513345541177480),(217,8855274904080005603375),(218,968361341193633816),(235,864776900026572833),(238,1008911879848984609),(242,123708548309137),(246,1121528813870399654),(248,8188272737),(253,66498041368780108440174737),(265,1026919682631073959),(266,94018043199622),(267,98416089710726),(268,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(279,194621209362531),(287,1121523315976298665),(290,95668787273862),(291,1121530463943221474),(292,126455515504774),(294,8194410422750875745966592671105056),(296,891353100192596835057327996998),(298,2271889873848535090615370587144226),(307,8486213898726973644817),(315,10994736881380184383498),(319,711654512695713825),(321,601677549183502978562734350374),(324,837765199746654346),(325,1053944579064430763),(326,16107962497),(330,601709892044926880138495885490),(331,9135411188751258165245873797788206449078548275226),(334,968389380619354264),(338,544755278406032920444406988938),(360,9150593953745940783137),(368,1008893182312103969),(376,1080969473349713974),(377,9003105598140916899991),(383,11289920815357093109778),(388,102266662445202),(389,133053390684339),(390,133052988022930),(391,134704335896755),(392,133053390676114),(396,37178785865093753489162280),(398,3800281511003024515097),(407,121508719665298),(409,9150422813659485626426),(412,544971292731129894),(427,66524815990816),(429,2434136757675242939008448914014232),(434,136905372475561),(437,1121523863450353816),(441,14362820694),(442,37178933357983199677308966),(445,136905573802137),(449,1080990361922691111),(452,9187564039925564448897),(453,1121523866068074683),(456,4243043903368260198426),(458,32439284441130),(485,35738087784496),(494,1035907082286850064),(498,14361845782),(499,194621209395299),(500,14794739153262386675778),(509,436896997912944662),(510,8855301925677031538702),(520,12175256457150223441930),(523,108807751488354105707266086),(536,1121528813937361065),(537,481935193277063182),(538,73448811158990298909474842),(539,123314123386405015691821122),(540,12175328513094859710474),(541,12175328519691929477130),(548,8634062617628936134794),(551,51132592922694),(553,72845344589573134576918664),(555,999545),(559,62871706699349633019265160),(564,1085492869622636697),(565,48384350765126),(568,43985767317574),(569,43985767317518),(570,43985767284750),(571,43435675926542),(574,1117024664621293736),(575,8486529218331325161672),(581,4722875442959019802656),(582,50033282244637),(583,544971293066715168),(586,1026944424327389329),(592,1080987069898645704),(595,131956429430928),(596,8302030238648714092574),(597,12953460790),(599,2028466291749516060052333485178886),(603,2332724720236450689190755142156294),(604,14352080346988189212690),(605,12470512453668838203410),(619,53332219789341),(620,576514084523606048),(624,3800421136337515831313),(629,111605799575566),(632,549489738181591066),(633,48384350765078),(634,48384350666774),(635,47834259308566),(648,136905372278937),(651,123314123386405014953541657),(654,1117024664621220021),(657,1532033),(661,576514084792107088),(662,549489738181656602),(663,9039999091788108751027),(664,1117015867252736089),(666,121510397894811),(670,8634112156668168364046),(682,355825057190502431),(686,914274159763513375),(687,942145),(688,991347),(689,8590876763),(690,136903493427381),(691,8855473044873370222606),(693,53332421574688),(694,532539),(695,544988886527975456),(697,136904768495777),(698,53332220059677),(699,73450877644759643230740680),(700,14429577351),(701,396364600662286361),(702,9187577560621528006842),(705,1581102),(706,8590811195),(707,576514084792041504),(708,1048635),(715,1085491220019675281),(718,16242262243),(719,136355885326525),(721,15705358563),(722,16242229475),(723,508960089509019662),(724,53332488683552),(727,4464575989931483717654),(740,8188076097),(745,8670987639222433071242),(746,13282160193960348811304),(747,297137347494716231541116469282),(748,508942495980650543),(758,1080992019110232232),(759,9150634525731381903510),(760,1117024664621220008),(763,40211743303207456632460107328354770958),(764,8188207169),(765,436892599530430478),(767,1012673641451310312507706720288),(776,8301516768362507747342),(777,1085496168560730313),(780,1572986),(782,131957302050988),(783,130307833176236),(784,131957301805228),(786,4722803382616336891921),(791,129206173704365),(799,72846488539933664598081550),(801,120410617782426),(803,1080962878159519873),(804,1085492868750647441),(805,680106769611423799),(806,4243192539750297198647),(810,1062978719844090065),(818,13724918087124272185396),(822,4464503914743111925791),(823,136355885498580),(824,134706416484532),(825,136355885252788),(828,891355518376336011034943488072),(831,114904267309126),(834,1121529913448792245),(838,1121530463808463001),(843,136352327385145),(844,9135411181945610826827106039788705323514941792290),(846,1121529913448865973),(847,1053965470590263392),(851,116004383023174),(854,1121528812594897041),(857,396364600662482969),(862,8892389092256384262289),(864,116004383023126),(865,16644964481),(866,1022419930287661190),(877,14351864145614343323654),(878,62129588371516),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(882,15089733908562725388294),(883,15089887040847405711394),(888,14647165183078376472610),(889,14794739135668052885538),(890,14499591248083033849922),(891,3187043),(892,990912324880752787),(893,3186987),(896,3186995),(898,63475173277808086433841299),(899,702640711069343775),(900,1085492869623087313),(901,14647165200672710262850),(902,3318099),(903,3318105),(904,14942313105852063088706),(905,15052993570294320398402),(911,3187027),(912,9187564032779745763501),(913,1035926881885814886),(915,1089951383434608754),(916,1080944184179867760),(917,702641815480746012),(923,9150675030637351862389),(925,1121529913046376658),(926,292759817121161233),(927,1053922586415644778),(928,8265123235304366096417),(929,36573806509518714615291935),(931,70730646787455322119593998),(933,71637378225854510466957447),(934,614091710584585833374241325254),(940,72846451650959024357851345),(950,684627416971264024),(966,968389382095683719),(967,133605495578802),(971,8855491117550761377921),(982,123709823377561),(983,128108541436114),(999,950310105017442335),(1000,53199119357155448965939336),(1002,80273610948662),(1004,837749804301860922),(1006,557129238669591931213530480695),(1008,80273610948686),(1010,14315123807345938333762),(1011,8043618165941666365563),(1013,1008886590141939808),(1014,7822338331537795268742),(1017,247720522044088342),(1019,614085966415573287168759365728),(1021,1026919683100868776),(1023,14362001441),(1025,1089985469771300960),(1026,116009685147786),(1030,1302574),(1031,999521),(1032,1121529364297343187),(1033,2150183023526277184971203076702218),(1034,945853786403807286),(1035,9187573052624927908041),(1038,995365892903272480),(1056,9150593984536695742522),(1083,1048691),(1087,1008893188151312417),(1103,66496823744058005491163275),(1105,1531950),(1107,7084234306634415071249),(1110,1008905284121591904),(1125,8928926755893818097696),(1131,508950193299922958),(1136,133605361377478),(1137,864786795631353905),(1138,1008911880251097121),(1139,1085492869623152852),(1140,123709756686541),(1141,216198623455862801),(1142,4722659247634904252433),(1143,463924642386993199),(1144,9150621011627119288416),(1145,11031603344631304355874),(1146,4722875425365424341009),(1147,8634085138372831223839),(1148,9187564041576040202424),(1149,1094503917638443206),(1151,1008911879311573025),(1153,1080993112984207494),(1154,584376615431939793531317059724),(1155,463901001410535466),(1156,360331405596942367),(1157,4464621008333423632416),(1158,557128634464950065476003823750),(1159,1121528813870252205),(1160,118210788794503),(1161,128657491705979),(1162,16241868928),(1163,1008911880251637793),(1165,1094477525801844870),(1166,136355885252793),(1167,508942495175229478),(1168,118211527385238),(1169,544997684231585830),(1170,4722911480553876947000),(1171,126457864577158),(1172,102266997989522),(1173,576496490391207968),(1174,121510666264714),(1175,7121294485151041167390),(1176,123709823361177),(1177,125907034644600),(1178,132506252288160),(1180,1085494517279621265),(1181,126458267320520),(1182,14631256187),(1183,707150362641645626),(1184,864771402066083904),(1185,594245071879327059109264850984),(1186,8634085138376321482785),(1187,73450766964291902170104012),(1188,1094501167718375624),(1189,16710967353),(1191,1117015867252219958),(1192,9187491964736656015496),(1193,1117015865775882297),(1194,66528171753532),(1195,355810761995796497),(1196,16309330098),(1197,10670784566),(1198,72544182964734566435774493),(1199,1085492869622661277),(1200,1094504467595583658),(1201,1062978719844090060),(1204,16644833409),(1205,136355549806721),(1206,131951596937240),(1207,128650444644406),(1208,4169446081556575019022),(1210,136905439977673),(1211,1053928081825734717),(1212,8043492070646436339745),(1213,66196252509633430609363084),(1214,16309330130),(1215,118211795427475),(1216,864778000343957537),(1217,9150670557278186635437),(1218,16711983288),(1219,8966180598543021744346),(1220,123159933321309),(1221,129206173802669),(1222,95660733153294),(1223,35737886261277),(1224,481917598876016666),(1225,136351858401432),(1226,3800277003005015089169),(1227,517946946456313882),(1228,6494024117452704669832),(1229,132502963200105),(1230,1094503367077224661),(1231,136352328261805),(1233,1040455773099180175),(1234,1035947767102824487),(1236,4501528034770401321015),(1237,7674750867052342616200),(1238,130307833077932),(1239,576520132105822237),(1240,94011398602766),(1242,136127569817955574348880391086603411529738),(1243,16616688715103144019930474951534026758),(1244,252231818252902425),(1246,999537),(1247,576514084792107040),(1248,9150639008432972570679),(1249,123708548587665),(1250,549505682710872114),(1254,896272957272678447),(1255,98410049232918),(1256,8892344068353730928655),(1257,797207507151290400),(1258,1048667),(1259,9150639005139001606187),(1260,127008022642823),(1261,2271877492634163252127011237855298),(1262,4722659249833927499793),(1265,463901551636111382),(1266,1094498968695120058),(1267,1121528814071316649),(1268,463901001343385614),(1269,123709823377559),(1270,129207784136843),(1271,8892393616199057277072),(1272,4722875449006535221265),(1273,463901001410535438),(1274,616566986015657720641381187614),(1275,8523422700980582056135),(1276,7084261359569871495198),(1277,1067423488014942256),(1278,118211594559689),(1279,252231819058208793),(1280,544965794837291033),(1281,9187564044875917443246),(1282,999489),(1283,1121528814205796553),(1285,129207784546474),(1286,1080959577744744497),(1287,1080969473349263407),(1289,127558851551271),(1290,1094495120404332698),(1291,62129588273200),(1293,1026944424931451080),(1295,864776894657568827),(1296,1058466873409265803),(1297,123709756711120),(1298,9187577558973267345608),(1299,120410952876179),(1301,74962293182703810289180872),(1302,132505983885488),(1303,1013430876397363357),(1304,2028404386284037923462673126735878),(1308,58337054090517623562469515),(1310,68917073721255861844885649),(1311,8412710711340396249223),(1314,118207903088787),(1315,1026944424797143240),(1316,136905439903956),(1317,1049464071731683532),(1319,1085496717645291693),(1321,15101173920),(1323,8486367051900562833455),(1324,4169428061659701846030),(1326,64987437370481044064665735),(1328,463901001544753174),(1331,1121514518809747640),(1332,711647911263723535),(1333,86871082655759),(1334,133605361377430),(1335,133605831188693),(1336,1094498968963555482),(1338,1013430326775750810),(1339,4538335941879778246681),(1340,16712106153),(1341,648548036309671951),(1343,136349642924089),(1344,468430990793433135),(1345,1099011915513651410),(1346,549471592951046173),(1347,1053963273782313164),(1351,1085497268139204777),(1352,396364601467789343),(1353,1121528813870252208),(1354,8412701696994047139994),(1355,123708548259985),(1356,68916704768357243251392650),(1357,711654513233231905),(1360,9150301215920327696438),(1361,436899197002965009),(1362,1026942225773822109),(1363,4169401060405050335257),(1364,61057026490673648194666635),(1365,4722911480553876881456),(1367,360331405596811281),(1368,1121530454546858054),(1369,136905574195431),(1374,55616491349509745386070151),(1375,864777999538044961),(1376,35738087718944),(1378,118210990121095),(1379,15504023726),(1380,1085473625149415478),(1381,124801549918278),(1383,131947905556534),(1384,508960090113040416),(1386,1094503917571096746),(1387,391843957598208031),(1388,1094495119531794579),(1389,1085497268139434189),(1390,544998784414605372),(1391,9003002017000365203609),(1392,15033442382),(1393,1080993118353596618),(1394,1008911880251736097),(1396,133605831123122),(1397,133605092409491),(1398,14430126215),(1399,869293696008462390),(1401,15101173963),(1402,9187573055923731357870),(1403,15906644173),(1404,4722803379867624931353),(1405,508960090381475872),(1406,8966176093294126874824),(1407,102266997989527),(1408,1094498968695095482),(1409,1117026313418997970),(1410,123709756276893),(1413,136904701657257),(1416,549502932388159548),(1418,103916332540050),(1419,986403780672577675),(1422,7932820613957418115208),(1423,4169428084752130891850),(1425,1080950778497736734),(1426,15089887047995372142626),(1427,1085496168627699916),(1428,544988885588344857),(1429,1089998118048161993),(1430,1121529914053157077),(1432,127008022716551),(1435,12483256374),(1436,121510666248348),(1437,127558852591655),(1439,1085495067505336481),(1441,56221655267120906954227848),(1445,4243016880121228550169),(1446,1044962122310992040),(1447,8966198612941531087050),(1448,2434166482744992868098160277864488),(1451,9187523454194013405216),(1452,1085497268072095913),(1456,127008761258150),(1457,1080947480969355321),(1458,481935193277063238),(1459,1085496717980950733),(1460,118211594150041),(1461,1089990971021230278),(1462,71032730754029767500349595),(1463,8966203116541158547657),(1466,127008023060630),(1467,132506990485703),(1468,132506990485680),(1470,74962366992199753001500882),(1471,1094504467595583690),(1472,8892380107599735521449),(1474,136904701190297),(1476,8412584596254762442891),(1477,1008885488952279121),(1481,107295856132375647535620130),(1483,74962366992199751793229870),(1484,9187568552323835527389),(1485,8966104026352293486731),(1487,1026944424797077664),(1488,123709823328401),(1491,1026944424931295389),(1492,136904768495769),(1495,136905439715529),(1497,134706416484541),(1499,9187239745015581425809),(1504,122105197422654854925770786),(1505,98967590600758),(1506,73450582456301171074187318),(1507,8412701700842472407194),(1509,120960977551507),(1510,1044962122311000233),(1512,869298643206905910),(1513,1121529913046163637),(1515,981883686357368922),(1516,869296444452053046),(1519,864777994169081871),(1520,118210788909194),(1522,544965794031984665),(1523,4722875446807444717585),(1524,8043645160598039691296),(1527,98416425255046),(1528,1094498968359354514),(1529,1094498968963571890),(1530,517972787999858726),(1531,1094498968963571893),(1532,8966135553749580988562),(1535,91812912316438),(1536,508942495175147549),(1537,35737886392352),(1538,1040455772025503878),(1539,6789122481387425939603),(1540,508942495175196686),(1541,136903225057464),(1543,118207567487111),(1544,8855274911783164182555),(1545,1085496717980573866),(1546,1089970077414260850),(1547,837768498281513018),(1548,133055739748507),(1549,810742502202261534),(1550,213862662881379),(1551,864790096045736000),(1552,1117026313418776754),(1555,1094503917571063974),(1556,1035945574924869696),(1557,1094503917638443174),(1558,995415378779332754),(1559,131951059804241),(1560,8892375604000980631728),(1561,1013429776415981724),(1562,129207985717422),(1564,1013429777154179228),(1565,56630687883318),(1566,1022384192871030826),(1567,968389379210018962),(1568,508942495779250208),(1570,1058466873409249419),(1571,15100805201),(1572,1094498969366208720),(1573,1085494518957547689),(1574,7416311777694326096017),(1575,7416460396482029322385),(1576,132506252222609),(1577,436884901741330463),(1579,32438948716573),(1580,1121528814205984944),(1581,7490215850328657715346),(1584,1121530463943221479),(1585,981871586695684126),(1586,66528238829624),(1587,6789217058629136621704),(1588,86865042857999),(1589,8117436675124839587857),(1590,35738154893344),(1591,1121520016569073824),(1592,9187293788211378331784),(1593,716156463526002742),(1594,134706416558269),(1597,1117026313418735794),(1599,544998783004925981),(1600,119860794843274),(1603,16175112368),(1604,7084252339176946802713),(1605,9150666051479267508390),(1606,5030631862443092946351995080081464),(1607,8707921672960638042284),(1608,517946396431867933),(1611,1116991675178483832),(1612,8634098664021563957402),(1613,508965587066945553),(1615,124806650757288),(1616,134706416476340),(1619,1099011914909573335),(1620,133605361377415),(1621,990912328102273181),(1623,1058466323049701515),(1625,9150296692529155244062),(1626,1035914781552861214),(1627,63778184716348),(1628,1067478468093370536),(1629,1094495120404078731),(1630,4722659242686095269905),(1631,810742502202212376),(1632,1026919682631098536),(1633,126449072070695),(1634,981870484633411611),(1636,216198623187427345),(1639,963853886832238615),(1641,1117019159478525991),(1642,711654509138894875),(1643,117657944973335),(1645,1094502817254269129),(1646,1094495120404390089),(1647,1094502817254269082),(1648,355825057190371342),(1649,391843957598109727),(1650,391843407506751519),(1651,968389380619190406),(1653,3800421135787424604191),(1654,4722659249834464370713),(1656,1008859096243494927),(1657,355810761995763743),(1659,136905372786872),(1660,8892357587952934846621),(1661,2040037),(1663,8855301948225745174700),(1664,102266662445195),(1666,463918595744325646),(1667,123709018071193),(1669,14942313113000029519938),(1671,90068884532268669761585190),(1672,15052993577442286829634),(1675,56825306493165181198278795),(1677,914292853273387022),(1678,1121530463808970936),(1680,35738087784480),(1681,74959230563730791508213790),(1682,15705260155),(1683,1085497267669303441),(1684,1085496717511073962),(1685,1026944420837302417),(1688,544971292999606304),(1689,16242131067),(1690,75264598474125008059506897),(1691,123709823656093),(1692,851283145185796150),(1693,32989308665882),(1694,136905506693301),(1695,1026944424326987921),(1697,508942495779258400),(1699,9187564041576979701936),(1700,508942495980576800),(1701,127558852329543),(1703,132506251952273),(1705,16242262139),(1707,7302543955134396352404759356178470),(1708,85767141990461),(1709,247607957310063223079140941863),(1710,3800470679781707800623),(1711,1121529913650340019),(1712,136902688047273),(1713,1121524407836917814),(1714,1049431081818857606),(1716,684626312560058384),(1717,1085495067505139857),(1719,599235518769451343822939488281),(1721,1085496717980688557),(1722,8892357563211104788625),(1725,3837386685927263756335),(1728,66497856833787026402918545),(1729,544988887333396512),(1731,1089956879381831773),(1732,1103507265045233832),(1733,131953878589552),(1735,1085494517749383337),(1736,74961886858856304440893471),(1737,6789217058629136621718),(1739,62870046285209169762017416),(1740,508942496047685664),(1743,1053965472737525835),(1745,1040455773098917927),(1748,136905506594969),(1749,131957099815024),(1750,4464580493531110973495),(1751,131956026073200),(1756,7859141725703172726920),(1757,810742502202245148),(1758,9187311809207024689182),(1759,1080962878159519856),(1760,1085496168627544240),(1761,8670996659617572389034),(1763,55616380669045303061651592),(1764,1026919682966642856),(1765,1049464069583937707),(1766,6862891410292029530143),(1767,614090803521065507914061922360),(1768,8892353066758370107560),(1769,74962256293718159831400582),(1770,74962034730089907481411631),(1771,15704998011),(1772,8855491099955487432747),(1774,128653464657950),(1776,837756396002205711),(1781,837768498281513083),(1782,16241868923),(1783,119856432111632),(1784,126458467934310),(1785,8929309628393672368333),(1786,8670956114573656211590),(1788,864774697848676383),(1789,711652310518341665),(1790,981886983549706264),(1791,119859250683958),(1792,1094503917571096749),(1793,711654513232846881),(1794,8855473044873370263623),(1795,6862837345655286128655),(1796,1116978477548707933),(1797,869293696008462448),(1800,869295894763380881),(1802,8043649714780571410522),(1803,3800425643785433899033),(1805,1089950282312065105),(1806,7121285486749087408273),(1807,1058470170803527819),(1808,119859250683982),(1809,1085496168560468137),(1810,564558995374124356240726499467),(1811,477901077003981430194294751388),(1812,4219177005047552725026214029377670),(1813,7121285486749087408281),(1815,1116971880478531599),(1816,1026944420635943057),(1817,4722659247634904244241),(1818,544999333096521784),(1819,70376932106271),(1822,1035930177131700295),(1823,508965587066937361),(1824,1089973374606598168),(1825,981886983012835344),(1827,8855148809893817745441),(1828,67706967192906584519057504),(1830,4169428079254035374094),(1831,8855504637700055998634),(1832,8264843959342521901081),(1833,8966131047949990625436),(1834,1094501167986827464),(1835,1094495670428688586),(1837,4169428084752130891790),(1838,864778000075071521),(1839,7084387477404552478753),(1841,56825306493165181198278796),(1842,981890284366291008),(1844,8486367051903113371681),(1845,58034269170230913495998497),(1846,136351925100664),(1847,1117026308049682566),(1848,136355885326521),(1849,864776896872423488),(1850,133605830647955),(1851,837756400364281871),(1860,75264598469620858676224200),(1861,133605092925590),(1862,8080642289268698595479),(1863,1053963273782313099),(1866,1035948325248606408),(1868,7859263322892843270280),(1869,9187568551772603121808),(1876,990912328639283339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x672284c9551071 0x1a5435c451b88ca 0x126450d45718726 0x286c27888a48b8b) (w 0x186e1dc81648c03 0x1d8c03e83b71031 0x186c3e48595040e 0x16ea368c16508f2)) (q (w 0x22ca36cc72d07ce 0x11344a146e3988e 0x4ac02784190a32 0xacc1cb80ad1462) (w 0x8cc6ad89b706fa 0xcf411c82f905f6 0x30441a980ff1402 0xed441a8819109e))) (q (q (w 0x23043fa8871076e 0x14fa027c7a50f92 0x2372056c53b18b6 0x6e436886bf009e) (w 0x81c3b181f303fe 0x22cc37182050f0a 0x13540bf404f82ca 0x94c057412b81da)) (q (w 0x3b44a18031005e 0x60c0bf83a10746 0xbe46087f510e2 0xc61cc83b5109d) (w 0x1e940dc80af8306 0x16321cbc16503fe 0x1f240a383970a8a 0x7fc3d2806503e6)))) (q (q (q (w 0x11e40b282070ec6 0x15ea0a3c8b30dc6 0x49a1cbc419082a 0x60220ac1010a0e) (w 0xc62a880ed0062 0x8143c281ff0f4a 0x233a26ac1650372 0x3a42f086e50806)) (q (w 0xd0450d81270d16 0xbc4da88a50156 0x14042a280fb09e2 0x1fd444b85210b1a) (w 0x1d8c35f84791186 0x1e140ff87a5040e 0x1c4c0a38675040a 0x33841fc83e90e4a))) (q (q (w 0x135437a871b0922 0x6e44608871009e 0x59437181f30f92 0x291a201c8b30da2) (w 0x123434588a50bc2 0x49c09284ef0682 0x5f2092c1011186 0x494055817f0d62)) (q (w 0x10042b386db01d2 0x1c6c2488ce10806 0x1fd443886f50fca 0x81c3b184791182) (w 0x8143c281ff0f4a 0x1f2436881b9028e 0x13c26a816503e6 0x1802092c8b30dc6))))) (q (q (q (q (w 0x230c209858d0a8a 0x1154057414788f2 0x1afc0a3812508a2 0x1b8c0ff87a50372) (w 0x1052057c1651166 0x1b6c385802d01da 0x1b7a092c7190e3a 0x30420a3c3a10746)) (q (w 0x7cc057817d876a 0x22cc0b286e303fe 0x7fc0f9817c815f 0x5f60b288b30dc6) (w 0x8ec442846f0b7d 0x178441a8819119e 0x2bc2b983b70b9e 0xe8602781650dc6))) (q (q (w 0xf9c2f98a470f2d 0x1c44398872d04a2 0x21c42bd85070dea 0x1f2445988c31182) (w 0x104e23f858c8807 0x230c3208403112e 0x100e46786751166 0x10ec398859b04a1)) (q (w 0x13dc28384b30dea 0x104c44b81010af6 0x120c237840311b6 0x11e446188c110e2) (w 0x1e14103876303fe 0x11340278675040a 0x1b8c0f987c9015e 0x233c1d088b302ca)))) (q (q (q (w 0x49425a848c84a3 0x49a092c3970922 0x3b409584d30156 0x1aec25c81468157) (w 0x49c2fa824f01d2 0x10742df85bb136a 0x2ac4ed841b0832 0x13ec27f83f901f6)) (q (w 0x14b40bb84ad0c82 0x163451285450cc2 0x104421c8125112e 0x1fd443888cf04a2) (w 0x1afc23c88c31182 0x7fc3d282070ec6 0x113402782050f0a 0x1f240dc817d015e))) (q (q (w 0x22cc0b286e303e6 0x120c44240ab8742 0x236c2d08da281d3 0x2574009802d002e) (w 0x23043fa84af0966 0x1f2444b81010f4a 0x49452388a4824b 0x230c44b810109ee)) (q (w 0x250a080c7c91166 0x49c033824f01d6 0x1c94290802f136a 0x3f4016801707d2) (w 0x14b446d84b70962 0x151450d88a5014a 0x11bc08084ed0b1a 0xe8405580e9110a)))))) (q (q (q (q (q (w 0x230c46087f510e2 0x81c3b186bf08f2 0x8143c281ff0f4a 0x2bc226804f0cea) (w 0x1f2436881b902fa 0x22cc0b286e303e6 0x3a4018870a805f 0x81c3b188c110e2)) (q (w 0x8143c281ff0f4a 0x6e40be80af089a 0x59438b88b30dc6 0xacc16489428063) (w 0x206407580ed0746 0x15141db804b02fe 0x11e444284830b1a 0x5f422682050f0a))) (q (q (w 0x2bc02686d10372 0x1e94018802f00ca 0x1b8c103876303fe 0x2162017c8b302ca) (w 0xd3441d403192f2 0x37e442d404b90a6 0x19628986b2809f 0x12ea033c07d14b1)) (q (w 0x2ae27a84f709a6 0x24aa057c50b137d 0x5941de8851016a 0xee44338837069a) (w 0x1ad426e866481d3 0x2262075c3930ae2 0x173c47c8d7b0f5e 0x18dc4688497110e)))) (q (q (q (w 0x3ac3078c590c76 0xd041a186f30e72 0xb1c16587651256 0x231456082c10586) (w 0x12405a88c70ff2 0x5944288837077e 0x3a446f83b910ce 0x236a074c3bd1bda)) (q (w 0x214405a80e91a92 0x219c1df8049077a 0x31c460a40e98772 0x3b608584f681d7) (w 0x1b1c46d813511bd 0x1b2c71b40fd8d92 0x38da080c0e90f96 0x1f2c08088b501fa))) (q (q (w 0x214207ec88701d2 0x181a080c0fd0d2a 0x116422f412593f6 0x4ae06d86f8824f) (w 0x2b420a3c3b50201 0x3a43e541778a16 0x5fe0fa8c4c82fb 0x17da127c5cf1b59)) (q (w 0x161a128c6bf011e 0xd2c4ff43978d7e 0xe8e0ad819a8743 0x23b21f4c5d11501) (w 0x80406544038d7e 0x1efc0e2804e8823 0x1e1a027ce5d0efa 0x34cc09444138d1e))))) (q (q (q (q (w 0x1d7c1cf89dc882b 0x10760b288610f42 0x1efa21cc4410c15 0x57c44f443b98c6) (w 0x11460dc8ae5122e 0x117e6178b8b1165 0x4a2237c4270941 0x1a5442544839bae)) (q (w 0x125e350889c8923 0x1ab2250ccfb1a7d 0x34d448744af965a 0x106c2eb44b18456) (w 0x12d636488848837 0x222225bc6c7192d 0x2e0461844b98d8e 0x13564ee87608977))) (q (q (w 0x32e226ec3b510c5 0x142c71a44ed8b6a 0xba41b183de89df 0x1ed40de87528a0f) (w 0x375a13fc27f0f2a 0x1a4439f4513876a 0x218c64d88548a33 0x14b634888f68a43)) (q (w 0x141a1c4c38902c9 0xfbc6a345078402 0x5460a881648aa3 0x122a0c7c1e7031d) (w 0x2c224448b8daa 0x100e0e484028893 0x28aa2b3c3ed1d11 0x1b5c47a457187d6)))) (q (q (q (w 0x9562d582548af7 0xf22fac6cf1555 0x82c2ff403d87da 0xa0e36982828bef) (w 0xf3a1e2c3c50d31 0x27122ffc3c302ca 0x1b3c49246018d1e 0xfd61fa85668ccb)) (q (w 0x15ea1f9c3f30ae1 0x127401e45678392 0x15c636685f6807b 0x1c1c50785210ea5) (w 0x260449a8a971b56 0x16440248b051436 0x6e46a983bb12b2 0x375c1de8ddd0a5a))) (q (q (w 0x1352290cd250a26 0x1e0c45f8a1b152e 0x13522bdc83319da 0x33b43c1857b1742) (w 0x115438844d59066 0x26fc2c384db0832 0xd0c10d81810306 0xf3c16182c7079a)) (q (w 0x12426a88b10a9e 0x21bc45e87f10776 0x20cc0b187a3073e 0x148435f8863028a) (w 0x6063488d251bae 0x1afc27983190cf9 0xd8c1ae80088307 0x375c1da81808633))))))) (q (q (q (q (q (q (w 0x1356348883288ab 0x9bc159808f1105 0xe341c785fe89b7 0x11546eb852109b6) (w 0x12bc4d644db8d22 0x1752257cc591526 0x60c39a867b0a1e 0x338c56b85710d4a)) (q (w 0x12bc46c834d079a 0xdc46a986bf0b72 0x22f426a810b1bae 0x12be6d5869110c6) (w 0x12b407683ff1105 0x12bc2d188cd0cbe 0xb0426a85211aa6 0x136c16682c3058e))) (q (q (w 0x375c1da869110c6 0x375c39e84dc895f 0x136e34884af0ec2 0xe3c1da89dd10c5) (w 0x1d8426d826f071a 0x11546eb86bf095e 0x11566eb88a30d22 0x190c29f84e5128d)) (q (w 0x168c4ac85130302 0x3494262865b17e6 0x6066a9845500f2 0x377222ac69111b1) (w 0x6066eb8181077a 0x4fa257c9f90f61 0x1b1c4544185830a 0x1376363876689b7)))) (q (q (q (w 0x1f243e28cb51245 0x214a287c7bb0f9a 0x1b1c3d445138d8e 0x1e920a6c4db029a) (w 0x20472645218d92 0x15ee34a88448ae3 0x11122eace3d0b75 0x397c422444588b2)) (q (w 0x380c728877c8bef 0x1a6631089628cfb 0x195431d8dcb0c69 0x20a2358ca0b0c2a) (w 0x3fc41446b38d26 0x1440d246bb8ef6 0x102028c17902ea 0x5d609f813d0402))) (q (q (w 0xa22366c69310b1 0xc1c32f46d19a02 0x10b448246d38992 0x1b5e02b81788dab) (w 0x1efa36dc6cb1b3d 0x68457246e38d96 0x23c43fb46ef8372 0x1bce4b588b3116e)) (q (w 0x2fc2168c2d110d1 0x12bc3e646f5819a 0x12e025881e895f 0x20d4432834d11b9) (w 0x1c0e50287748df3 0x1ef2383c1111b8d 0x12bc6a1470b93aa 0x33c43df47158f6a))))) (q (q (q (q (w 0x1c5616687148e2f 0x1c663e4808f1109 0x39a38dc6931139 0xe7c3c940e78222) (w 0x1a4c4d2471d8726 0x1cc634987bc8e4b 0x1832028c051033d 0x2502276c60709da)) (q (w 0x221239cc16b02ce 0x42c3e2473d9c0a 0x185c6f547579062 0x1a2c50382610ec3) (w 0x17941f785c50aa2 0x23fa2a8cdd7127a 0x38f42bd839708e2 0x10bc23c8cdd06e6))) (q (q (w 0xa8c31789610c6a 0x9846f58dc905ce 0x24f42f283ef1bda 0x1a542fb42a39bae) (w 0x1241df80d885cf 0x37aa1cbc08100fe 0xfb4356849d1ad6 0x189441f43ef8bca)) (q (w 0x127635f86950ea2 0xa8c1b4876116f1 0x179424e82e70d16 0xa8e1f7857b1bae) (w 0xee45d4887f0939 0x15442bd83ef0546 0x1a0a151c5e50a8a 0x1794151849d8cd2)))) (q (q (q (w 0x119c56d42a39bda 0x286c55286670ad2 0x24f46f68cfb0d06 0xfdc5278dea8aa3) (w 0x375c6f686670cd2 0x18962a885e70b66 0x6e41e88a770ee9 0x17402c8373036e)) (q (w 0x68c1e08cbb023e 0xb041eb82bb0512 0x1afc5168a4f1a52 0x16cc50d857b0a8a) (w 0x24f46f68dd70aa2 0x1e202ec3410546 0x166457f84ff0baa 0xfdc261873b0cb6))) (q (q (w 0x12442e7868700ba 0x24f42a885b30bb6 0x1761518ded0c4a 0x1e7442d81d50eb5) (w 0x1a543b9411f83ae 0x2ac25686f483af 0x2b2c6f6864109ee 0x37b432086d90e1a)) (q (w 0x2ae49e85270d22 0x122144c4d30a49 0x211a151c3bf1502 0x2ac24842bb8d2a) (w 0xdcc59b810b1c7a 0x38f459b82a301b2 0x178466d849106e6 0x2ae49e8ded0b9e)))))) (q (q (q (q (q (w 0x16642d085bb0921 0x121442a42a39bae 0x23841b9452590ca 0xfe447d85519c7a) (w 0x16ce6eb893d1bda 0x20fa2ddc4431735 0x2ac34545d58d2a 0x15ec57d8d8a8157)) (q (w 0xee406c46258baa 0x18940ec81c11076 0x1a544248aa50f26 0x24f402e85450af6) (w 0xd9c0eb46258156 0x25c04989028db3 0x56409780ef036e 0x24f41fc85508deb))) (q (q (w 0x151457d85d48aa3 0x1c362bd805d1b16 0x74c36cc6d91075 0x24c3e841d383b2) (w 0x44c08782a10fb2 0x1bd4038813b0336 0xd843a88deb0076 0x20ec17381e106d2)) (q (w 0x1e4c55281590772 0x17438681b903a6 0x1a544248dd7127a 0x1b620e9c6250af6) (w 0x20fa37ac1cd038e 0x1746c5854515f6 0x18940e980d90dea 0x1220e9c6950af6)))) (q (q (q (w 0x18961db89c31c0e 0x189437ac98f1075 0x173c2d9462581b2 0x1afc2ea88d717ce) (w 0x270c02487510366 0x18944c7883b076e 0x155c3c9805d1b16 0x74c50d80ab0682)) (q (w 0x189634a8849127a 0x165421385b311ad 0x7cc37a470d8baa 0x7943a887930e1a) (w 0x7943a885d5072e 0x155c02e8d8b0c4a 0x74c50d80ab0682 0x17634a8849127a))) (q (q (w 0x1d440ea81cf0db1 0x2ac02e81b90942 0x155c2a98a1b0f26 0x24f434a884903a6) (w 0x179424e83ee80bb 0x2c2c27640ab9bda 0x8ac6f541d38b42 0xa8a0f2c22d044e)) (q (w 0x19a412342a38b9e 0x12762428d8a87df 0x197a312c6950ea1 0x14fc5f780db0432) (w 0x1314576844309fe 0x2c7c2bd46d99cae 0x10bc36c83730b1a 0x375c248805d0baa))))) (q (q (q (q (w 0x10bc33f8ded127a 0x16846f685510baa 0x281a37acdd71bda 0xfdc37a8d8b0cfe) (w 0x10bc0f2865b0cce 0x154430185d5087a 0x37b449e8dd70b42 0x1bd615186828cff)) (q (w 0x16842a8867f0ca2 0x127233fcdd71bda 0x1634312857b0156 0x11c423b8479072e) (w 0x2ae2ea842f00ba 0xdcc71e85e10b65 0x17449e8dd70db2 0x2ae1fb80ab1bda))) (q (q (w 0x37b40f2867f0e76 0x127649e8dd7087a 0x79424e84c30155 0x24f46eb843d1bda) (w 0x2ac353853a8157 0x1b641b9857b0a1a 0x37b402e893d1bae 0x1a543c9449d83ae)) (q (w 0x19fe33383f68b67 0x18942ea839711ad 0x130c47384951b16 0x79424e858d0a76) (w 0x2ac6f6805d127a 0x16841f781d2872f 0x375c36c83731c7a 0x2ac6f6805d127a)))) (q (q (q (w 0x17341218214893b 0x2b545a789ed16da 0x17362d088fb0bb6 0x2ac2a08bcb0aa2) (w 0x24f46eb839707f2 0x3621cbcded00ba 0x8846f5455181da 0x19a419286588d4f)) (q (w 0x74013813f1bd6 0x174c10a81a3047e 0x380456a85cd13da 0x7946eb8ded0b42) (w 0x24f45e58541072e 0x188200ec05d0156 0x9e14f81a311f2 0x79420683eb0c0e))) (q (q (w 0x14ec1cb8dd70db2 0x24f46f6805d0156 0x17b4342413f803a 0xaa11fcded1bd6) (w 0x502015c113013e 0x5cc27b80fb030a 0x8fc11e80350056 0x9c0d183eb16ce)) (q (w 0x4fc30385d3053e 0x375c36c837303ca 0x2f2c24e83971bda 0x2ac29d84ad0a82) (w 0x9e00e893d00ba 0x193c24e82a30d11 0x24f402e80ab0a76 0x3574024402b9bda)))))))) (q (q (q (q (q (q (q (w 0xac0d18b3704f2 0xdcc0f280270b32 0xe5c6f68dd70db2 0x12442ea893d00ba) (w 0x7ac09d401d803a 0x127437a40278066 0x174055853b0c9e 0x743068ded127a)) (q (w 0x1a9a00ec0ab1bae 0x2f2c00e821d043e 0x7602e80ab127a 0x1b641b98551166d) (w 0x12b424e8ded1bae 0x150400e816b0a76 0x76055893d00ba 0x17da015c3ef09d9))) (q (q (w 0x39946fe81df092e 0x2a4461d8756806b 0x11ac65a84f308d6 0x13642408d1080bb) (w 0x106414b409f937e 0x4fe07783a28157 0x27ca0b9c0330fa1 0x4d404c41858582)) (q (w 0x1f0c50d87bd13aa 0xed43d941a38c82 0x1b24254812883d7 0x33544cb423d8f92) (w 0x1ef41da87b30732 0x1f0c5d3878b1436 0x1f2a11fc7b10f96 0x68c11f87b50abe)))) (q (q (q (w 0x34143aa41a3847a 0xcac09d423d8ebe 0x33543c9423f8282 0x52e66288430296) (w 0x9e641081c90e9d 0xa5e3e481bf0f49 0xff214fc48913e1 0xe2429042a394d6)) (q (w 0x354c1818180864b 0xe5e2d08e748657 0x16842028be116c1 0x12fc6738ae88747) (w 0x10365b386b087fb 0x1e72235ce231ba1 0x2e9c517449d83a2 0x13ce34a883a8953))) (q (q (w 0x21642a8c16513a9 0x173607688208abf 0x17322f6c1650b11 0x286a2e6c7b51852) (w 0x17b441d45f7952e 0x2a5c0c384948bdb 0x7440ea87810ebe 0x1e820c3c6231176)) (q (w 0x193e2ca81b91802 0x1e8432781871801 0x6e45ab41878aae 0x61c46789350bca) (w 0x155c50d87a1073e 0x61e1e181651176 0x1f22327c26b1ac9 0x1a1643287630392))))) (q (q (q (q (w 0x229a13cc2790f61 0x1a9e42f875308d2 0x7243a2875d08d1 0x7c2353c6a7038a) (w 0x44c0db46b18d26 0xe7c3d046f5812e 0x1a1c27483f68e1b 0x119c0d044e99816)) (q (w 0x2112155c0750556 0x1a4c3bd4467892e 0x1f0c0df879e892f 0x2a5c5cf41bf90be) (w 0x171c1348c8a8ebb 0x10ac13585f08ec3 0x1e5e350879a8857 0x18223ccc5610f51))) (q (q (w 0x167c32d479f9c9e 0x24c0db459f962a 0x2d846e147af82ae 0x2fc23ddc23104de) (w 0x11da3e1cc0509f2 0x327c0f647e387f2 0x199c2be47ef8426 0x1fde1fb857d897e)) (q (w 0x2522218c5e70861 0x2522404c7090932 0x27f449d480b87da 0x79e0f387ae9033) (w 0x3a179c2f30d11 0x2c02413c3ad075e 0x1b4a428c4fb0b86 0x214627d88510b86)))) (q (q (q (w 0x164461c84e50d05 0x215e0fe8d2a8d07 0x21662c885c50b29 0x3052080c3bb0201) (w 0x34c475485f8626 0x38d43528b2881a7 0x1e1c1ac851f0332 0x23420ccc14710ce)) (q (w 0xd2c2ed80ff13c6 0x3a441b836b0f96 0x51c433881b0862 0x2bec44340e98f0e) (w 0x161c23c80e911b6 0x219c3c381df02ca 0x3a60cc88df028e 0x31643018cab1b0d))) (q (q (w 0x8c411d88d103da 0x26e40be41ed8a8a 0xd644e981ec86b3 0xd2c0ef81651036) (w 0x354c46f814710ce 0x3a407e8837003a 0x35bc3c3819911be 0x1e1c0ef881b106e)) (q (w 0x3f2074c14710ce 0x20da074c0e91a66 0x23b443381998696 0x1d940ed881b02ca) (w 0x7b60a388670f0e 0x200a1acc1fd1195 0x2d424f835901d2 0x51c43380e9116a)))))) (q (q (q (q (q (w 0x310446d40e983da 0x219c05a881b01d2 0x219c3c38199028e 0x32f43d340e9828e) (w 0x51c0b2886708d2 0x231c42c82030eca 0x3f469980b501d2 0x30043d341999036)) (q (w 0x34cc05a855703db 0x51c433819911b6 0x7b21acc0fd1036 0x2d41ac859103f2) (w 0x219c0cc88db01d2 0x9420ccc81b028e 0xb340cc88b5090a 0x221c40d814710ce))) (q (q (w 0x9460ca814283db 0x51c0b281ed0251 0x206c4f4883683db 0x1694306826f11a2) (w 0x221c04780fd1aa6 0x244439343599036 0x2a6449d436b81d2 0x1c9c463836b080e)) (q (w 0x1f8c27e436b898e 0x110c675889906d6 0x221c0478359085e 0x16945b388d11036) (w 0x236c07e8d331aa6 0x110c70f435983da 0x226408b81110e4e 0xd6407d8ded0b5e)))) (q (q (q (w 0x22d407488d10b4a 0x3f46a98d330332 0x95433d4359910e 0xf4435283170586) (w 0x1fe41a6833b079a 0x16e407e81ed02ca 0x22d440d856f06b2 0x219c0cc80b5110e)) (q (w 0x3ec18bc837028e 0xfdc1438d2886d7 0x131c25e84050e4e 0x37b427f850113b2) (w 0x22646998d53118e 0x3f41b588370216 0xd6418b81ed11b6 0xd662758542862f))) (q (q (w 0x11cc217881d0a75 0x263c05583ce86d7 0x1e9c2a789bf073e 0x21cc3fc814502c6) (w 0x2d445a8165118a 0x34cc0a388670332 0x3f418b88df003a 0x1a3442f8bc08157)) (q (w 0x134427283cf0e22 0x1fe43d38569073e 0x59440d88c510e6 0x51c4338199016a) (w 0xec07543cd81d2 0xf340fa8aa50a22 0x190c5cc85a51ae6 0x11ec24080ab0a7e))))) (q (q (q (q (w 0x206c463808f06d6 0x51c05a88b502ca 0x3f46a9801d1a66 0xc5c46f80e90332) (w 0x2ae44381ed11b6 0x25d44088df307ed 0x237c4638899097a 0xffc40888d081d3)) (q (w 0x20dc69980e901da 0xc5c46f80fd1aa6 0x2ac25681ed11b6 0x1aac1e740ab910e) (w 0x1d9409482cb0b0e 0x66445a80b50156 0x206c0a3816510ce 0x2ac0cc88b51c36))) (q (q (w 0x107c33b8b508157 0x2ac0be40b584ae 0x8142c840ab8202 0x3ae102859481d3) (w 0x115a07ec4790865 0x4063c487830d22 0x2b620a3c6c70f11 0x2ddc61f8b030c06)) (q (w 0x1b6450d84c50aa6 0x1a3c055849711c2 0x1e243bf83bd08ae 0x115c3c441018202) (w 0x2062080c10103ae 0x5f62c688e7097e 0xe240ccc4130251 0x4043bf859102fa)))) (q (q (q (w 0x6b60d6876a83db 0x155c05485730411 0x1dd2104c1a7014a 0x8243a28207131e) (w 0x2942ab87690372 0x2941a08a6d035a 0x17944ba89350d16 0x4043bf81ed08fe)) (q (w 0x6b647080a48203 0x6b45b5801b1435 0x6e2c684fb09be 0x2e643c486c70ac5) (w 0x286c3bd80a50156 0x1dfc2c6801b080a 0x1b1c0cc401b8202 0xed43ba41998f12))) (q (q (w 0x1adc1cc839f0ee6 0x228c3b941ad8a92 0x1dd43b58d211c66 0x6b43b48d3703d2) (w 0x6e400d849f0e8a 0x19842c883890b22 0x33dc5598b990682 0x104c080877f0332)) (q (w 0x3aa4095876c8333 0x286c25e84ff15da 0x1dfc38481990ef6 0x4ae00d84930932) (w 0x1e0c2bb8b650ef5 0x30fa0ccc7770efe 0x279453789eb0da6 0x13ec1fc81990b42))))))) (q (q (q (q (q (q (w 0x126409584bf09fe 0x40400d84790e12 0x35243c2401b8efe 0xef43b987750036) (w 0x286a080c3bf0ede 0x666052812b99ba 0x27ac2ca89150efe 0x59408081b9036e)) (q (w 0x37f43814101877a 0x4061de810102d6 0x173c15a8a1311ad 0x1dc44f987810c56) (w 0x1ddc3b78a0d0912 0x1ec049809d0e8a 0x59400d87850202 0x29b46fe409d8eea))) (q (q (w 0x17e43c241019c82 0x6d408087750036 0x4a204ec3bd013a 0x75c381410183ae) (w 0x26046cc88a2835b 0x1dd400d87850aae 0x4a204ec1ad013a 0x2760b2809d092e)) (q (w 0x1da42ab84971379 0x6c3c2809d073e 0x1b643c1409d8eea 0x18643488413092e) (w 0x3a6a04ec3b5013a 0x26f43c241ad88c2 0x6d604e801d0036 0x1e14367809d0201)))) (q (q (q (w 0x6e0da87890036 0x1df204ecc270155 0x1cc02141b58b92 0xef40eb81b48087) (w 0x4020dac77d1bf6 0x251a080c6cb076a 0x2aa0f6c55b0ab2 0x4043be420997e6)) (q (w 0x2092080c1b50eea 0x1df203fc74f00fe 0x94c15a42578d96 0x1e8a129c23319c6) (w 0x1f1c45f846918ae 0xc5e36588b10c36 0x11fc19f810300f1 0x8ec2c88cf91866))) (q (q (w 0xc5c5018783119a 0x190417e88590b3a 0x20cc15681350712 0x235436588b1117e) (w 0x40c36389d68207 0x5941da82ad109a 0x1b2c42241038d92 0xf360818275062f)) (q (w 0x11fc24684b300f1 0x2ce432087931732 0x164409a884319f2 0x144c364884f10b2) (w 0xf341dc87b31092 0x5941da810304ea 0x8b411384b6879f 0x11fc0cc8b9887a3))))) (q (q (q (q (w 0x1b243b1441399f6 0x10c63648834883f 0x2302219c6cb1159 0x1b243e444578d92) (w 0x148c3648dd8891b 0xf341c485128967 0x12cc1e7810304ea 0x9d636588ae8207)) (q (w 0x5944b48205028d 0x5941da8102879b 0xf3e365875a8207 0x20aa259c6cb1161) (w 0x16dc6c444d18d96 0x280c483872289fb 0xc845648c9f096e 0xbac1608103055a))) (q (q (w 0x20e228fc16505ca 0x23ac26e453b8d8e 0xee434381030132 0xbbc17284fd0a3e) (w 0x147e160816505d6 0x123416088eb083d 0x31bc69f81650772 0x5941ed83d7130a)) (q (w 0x6a1edc6c3051a 0x40c1ed454981fe 0x52c1bf43db8a3e 0x5941dc83b50d7e) (w 0x147e3078c3c8297 0x14ea2bbcce500f1 0x7cc04c83cd13fe 0x27fc26843cd82ca)))) (q (q (q (w 0xbdc1a0836704ae 0x5941dc86e312d2 0x3474328859c8b6f 0xc3c27f45c99406) (w 0x3ec08580790d0e 0x16dc2e4827514c2 0xa341da82f7055a 0xee437184d112d2)) (q (w 0x16522dbc165061f 0x23c25c45c98712 0x17264e885c90132 0x1724246808f0969) (w 0x17265d3814a896b 0x184c2c686039436 0xee404c8c8705ee 0x18360b283b50a26))) (q (q (w 0xc2c18480e51605 0x187c301822907da 0x18ec30685a30b1a 0xee404c8c8705ee) (w 0x180e0b283b50a26 0xee404c85c50b91 0x12640b283b50a26 0x172669b81648933)) (q (w 0x2a1c4ce80e50621 0x1c2424c85c90296 0x26428986030926 0x5941dc83b505ee) (w 0xc84185414b990e 0xe2409a83df0c82 0x52e0b283b50296 0x12661598c570365)))))) (q (q (q (q (q (w 0x5940ff8207064a 0x1e2192c48d0d86 0x2bfc07284ff15ae 0xc941ef83411252) (w 0x12d40a58431091a 0xf6c1da83b90b6e 0x52e17b810302ca 0x302c5d3851b07ed)) (q (w 0x1f424c43258b2a 0xc9429084a1083e 0xed4361848d18de 0x5941e983d50772) (w 0x38407280d712fa 0x5941da8b150616 0x52c19182f70206 0xf6e36488ce864b))) (q (q (w 0x4d432083b50615 0xc940a5832302ca 0xe941bc85128a37 0x40c0b286bf096e) (w 0x52c191838f05ee 0x165c15243798a36 0x7fc5818a6f07e2 0x2c07080e501ae)) (q (w 0x88c1918b150766 0xed40b28e230b46 0xc940b283790296 0xee404c40d78a36) (w 0x35c291830a81cb 0x594187814b0646 0x280c34e859c81af 0x266c2fe414b8bb6)))) (q (q (q (w 0x1afc055859b17ea 0x134411d84b30206 0x1e45f986da854b 0x1f45708d0508e6) (w 0x1ab439083cf08f2 0x2ba44f386690866 0x25a406b81650cb2 0x16e42d1861b0dc6)) (q (w 0xb0448340d7854a 0x35e268810301ae 0x52c235851f0c6d 0x59435f85db1406) (w 0x52c06b82748297 0xab408184b312d2 0x13744ca809881af 0x5941c481f30a76))) (q (q (w 0xa9636388d28297 0xe24185c6c71ba9 0xee406b83b503fe 0xed4185430f82ca) (w 0x1722185c1650772 0x184c643830b174e 0x14ec4f480d7054a 0xee406b84b50206)) (q (w 0x40c15b430b82ca 0x54c3088cc2864b 0xde6419881f0f62 0x16446488cf90f41) (w 0xde411d87c51096 0x16745018325134a 0xc2c09a81510c82 0xee464384b5061e))))) (q (q (q (q (w 0x35c1568165076a 0x1f1403e87468617 0x280c18582c10772 0x35c09a86410b3a) (w 0xf741da82ad02ca 0x4d4320859d1406 0xc2c17782ad01ae 0x8ec25540d782ca)) (q (w 0xac40b2830b01ae 0x35e081830b0582 0x2aa158cd0500f1 0xb044ab430f8cbe) (w 0xc2c17784dd0206 0x35c25c80d702ca 0x5941778d2681af 0xc9636488d48617))) (q (q (w 0x12b42cc8645061d 0x107c03e848c86f3 0x12ce1dc87b088d7 0x1afc4758a850365) (w 0x7fc290841f0206 0xa3410381f3091a 0x5941da816501ae 0x30444c8884e896b)) (q (w 0x8ac323451b834e 0x146a28fc22d044e 0x12341da83250d92 0x34ac29081650772) (w 0x35c14684b50a3e 0x16546378a4a896b 0x5941b38ba914a6 0xbf411785fc8a37)))) (q (q (q (w 0x53c1be837f0d5e 0xe5437386df0e5e 0x1fd4438823b0472 0xb3c16281b3056e) (w 0x107c23588eb0592 0xed41dc848d096a 0x35c2188457064a 0x35e0b286bf0206)) (q (w 0x2ac63086811855 0xdfc1c782fd07be 0xe0c36f814f06fa 0xadc1ca82310472) (w 0x1fd406b81650d7e 0x105c1ed410390e2 0x1cd43cf83e70b42 0x2ac37383df0e5e))) (q (q (w 0xcf417e82f90682 0x40c13782af067e 0xb3c16281b30fea 0x35c2f982c10592) (w 0x115c21883b50cea 0xee4246846b083e 0x112c034410382ca 0x1bc460586e9094a)) (q (w 0xcec1a083450b2a 0xbc6ad80b118ae 0x115c2bf86c910e2 0x11ac15a8233041a) (w 0x40c475827304e2 0xee424680ff0386 0xbe20f843102ca 0xad2034c6c9109d))))))))) (q (q (q (q (q (q (q (q (w 0x86c37f808305ae 0x9c419e834f0de2 0xdf417d82f91ab6 0xe6462b87f510e2) (w 0x5941e186bf0d92 0x34ac290814901fe 0x2a406b82ad186a 0x115c1dc848d005e)) (q (w 0x5941da80690862 0x20e11987f2805f 0x1a0a017c02f12d9 0x2e642d285950eb2) (w 0x5442c88cf90c82 0xab461a802f026a 0xbe0b283b501ae 0x2c6017838912d9))) (q (q (w 0x2dfc2cc89a90155 0x1afc57b8af30c0e 0x139474d858c8207 0x198408187f707ee) (w 0x15cc03486870bc2 0x59410383b507b2 0x1eec19f41038712 0xab406b8ac70932)) (q (w 0x9cc0098a30826b 0xe641fc837d180a 0x197c16284ad09ee 0x199c09a82f701a6) (w 0x324405585a1048e 0x1a403c83e50292 0x3fc04183b50206 0x107c2358521091a)))) (q (q (q (w 0xab435f8ac708ae 0x7cc0ff820701ae 0x2c4017838902ca 0xbf41da80688107) (w 0x1cbc39a841707ce 0xcfc19e83150dce 0xad43fa82c9058a 0xf6c07f823b0d92)) (q (w 0x115c20f846b091a 0x20c06b85f302ca 0x5940f982070cea 0x10c4058802f0712) (w 0x1372017c02f0712 0x59416082ef1992 0x12fc03c40698d86 0x28c405584010cb6))) (q (q (w 0xcfc191833105fa 0xf8413988c907be 0x2abc15b8be50682 0x332416482c51372) (w 0x1c244e884b909ba 0x1a42ca8479093e 0xee4289809901fe 0x14ec1168165076a)) (q (w 0x20e01786c3028e 0x100456a817d00f1 0x9dc17e8a310156 0x2abc239842f009a) (w 0x17cc23c858b0972 0x81c26e853b0d86 0x5940f9809904de 0x29466d8a1a8163))))) (q (q (q (q (w 0xa941fc8c2681a7 0xb42de8245002e 0x28c405583e70026 0x148c289827305fa) (w 0x1cbc058863d0b9e 0x232437886e70dfa 0xcfc19e835310ea 0xb2416282b7041a)) (q (w 0x332403e80ff00d2 0x81c0f984dd0132 0x1b0c29d81470106 0x35c2f982ad02ca) (w 0x4e189822d005e 0xee42898b4b0131 0x5e29d8165076a 0x261c055402d8156))) (q (q (w 0x14ec1a9801680d3 0xb2041c02f028e 0xbc0a3853b06a6 0xed42d08c8e8163) (w 0x8ec15280b10207 0x35c114802f0a76 0x144a058c165055a 0xa540164135876a)) (q (w 0x35c30a822d0c5a 0x16441e6858d05ee 0x14ec1a9823b054a 0x53e058802f028e) (w 0x30ac2d08a6f00a5 0xd4c058814f005a 0xa940a380d70462 0xbc009853b0476)))) (q (q (q (w 0x2c662b8098805b 0x1ea429183b90a26 0xcdc2c88935174e 0x51c1168165002e) (w 0xbc01680130a76 0x2646488134829f 0x53c0ff81f30f52 0xbc016853b02ca)) (q (w 0x18b46248052826b 0x4d40558c2b0b42 0x8ec152823101ae 0x4d601780130a76) (w 0x1ea20a7c3b5191d 0x5940ff81f30162 0xf7c31985928163 0x1ea41a083ad174e))) (q (q (w 0xbc0b28c9113fe 0x59407282fd045a 0x2c401781470a76 0x17741da851305fa) (w 0x8ec15281030156 0x59415682290a76 0x11d2072c02f01ae 0x8ec15282311a96)) (q (w 0x38bc25c84790a76 0xc2c00980e50c6a 0x4e016802f026a 0x1b0a016c4eb0c15) (w 0x2c2009c02f0026 0x380405582fd0106 0x14ec1ef8473085e 0xdbc1da85131306)))))) (q (q (q (q (q (w 0x18ec25c808108f2 0xc2c26e816505ca 0x35c00984b70c2e 0x262a041c02f0d86) (w 0xb9431d847909d6 0x20436180d70c2e 0x12e4041816509ba 0x1b0c25b86170616)) (q (w 0x4e01780d70026 0x8ec15b826f0059 0x12e453582a508f2 0x35c5ac830b0c76) (w 0x4c0b286c305d6 0x204a016c02f0a76 0x1ff4162804d05fa 0xadc19f83451192))) (q (q (w 0x17cc4dc8be51992 0x592026c0ff01ae 0x1b1c464408398a2 0xf544af83b28163) (w 0x89c1118225076a 0xbc361801302ca 0xa942d08c2081cb 0x27fc27080ab05ee)) (q (w 0x11e41a084b9002e 0x14ec0b2859507be 0x20c26e861b0132 0x2cec02640178d86) (w 0x2abc23980ab07f2 0x177c23c84b915fa 0x12ec1f6824b1b1e 0x14ec113802d0c2a)))) (q (q (q (w 0x137430d809900fa 0x4c36182eb0106 0x59406b802f028e 0x1cd46488d56805b) (w 0x1b9c3d485130dee 0xd141a983b50dbe 0x332419e820d058a 0xb4152823b0296)) (q (w 0x17cc03c801703fe 0x3fc05886230496 0x39430d80990a76 0xbac04184dd028e) (w 0x35c361801302ca 0xbf46ab4017805e 0x1b9c28986f70e6a 0xd141a983b50dbe))) (q (q (w 0xcf419f82c5041a 0x59411d8cc9056e 0x1b0c31180d70be6 0x1f429d80ff0162) (w 0x37c120811c805b 0xfe428084fb0b96 0x177c23c84b9155e 0x5c01682a51b1e)) (q (w 0x20c26e861b0132 0x594361814705d6 0x4e009824b005e 0x5e00980e902c9) (w 0x30e451f84e71219 0x2ac326807914a6 0x24d423481030b32 0xab425b835d029e))))) (q (q (q (q (w 0x148c289830b0a76 0x81442c84db16b2 0x35c361801302ca 0x13ec03c402d802e) (w 0x181c2cc85c30c9a 0x13c4055842f0a76 0x2e9c4c384df029a 0x18ec31b8b790e12)) (q (w 0x5c2a2802d05ca 0x81435f885909b6 0x594291851301ae 0xf4200bc0130d86) (w 0x64486402d8456 0x12dc1ae813d0286 0x389a00cc165040a 0x139c00c822506c6))) (q (q (w 0x3ac1fb849f0c62 0xed449a84690b22 0xb400b86170c2a 0x35c0b28013040a) (w 0xac425c40178d86 0xa9423f847913a2 0x24d461a80e901d6 0x81415683b50772)) (q (w 0x35c36181650026 0x24cc28d4017802e 0x4c10280170cea 0x5e146801382ca) (w 0x8a469e85a5029d 0x116433f85a48033 0xf7c14d898b1826 0x6421982e50c76)))) (q (q (q (w 0x35c3438c350026 0x5941b283b5055a 0x15941fb402d99ee 0x185c30a802f8866) (w 0x4c1b285e5005a 0xab40b283b5186a 0x4c5d4828d01ae 0xba016c16506ce)) (q (w 0x16641378a0b1826 0x1f411d85bd056e 0x1b8c26883cf04ea 0x5c1b28cf70bca) (w 0xb41008ba90b9e 0x30d41dc801306ce 0x35c1568165076a 0x166447c830e802f))) (q (q (w 0x16f41a082f705fa 0x173c11d833d067e 0x185c62c863704ea 0x35c1568c3505ca) (w 0x1b8c07f83b5062e 0x95c0b284d10772 0xfda00bc013002e 0xb669e856512ea)) (q (w 0xbe009808f15c1 0x30d401680170865 0xed41b282ad01ae 0x182a00bc01302ca) (w 0x1c8422c802f1362 0x16e411d80190866 0xee43718365055a 0xfc4009816509a2))))))) (q (q (q (q (q (q (w 0x6606b80170c2a 0x9d457a85db1491 0xab400b83f10032 0x4c146801301ae) (w 0x333a009c01312d2 0x4c2c140178a92 0x66094801382ca 0x1c0c0891b1aa5)) (q (w 0x2bac055402d8016 0x1d740528ba0805f 0x1f60098588809b 0x6fc3ae89d50061) (w 0x6e4572827f1302 0x4c4ea40318026 0x26634887828107 0x2332058c6911105))) (q (q (w 0x6d43ba40d78d22 0x1d7c0e4886081bf 0x3a6009862a81cb 0x40e3a481c50e89) (w 0x40c0ed81c90ed5 0x16843ac8afc8207 0x83c105833e8253 0x51e0098e36826b)) (q (w 0x52e5be866b1505 0x2aa04ac0951551 0x16841f7414d92c2 0x5460098876829f) (w 0x2aa0b2c4c50155 0xc1405541bf8606 0x83e33480aa8403 0x2aa10dc6590155)))) (q (q (q (w 0x196c05542278cae 0x8b632e80aa8457 0x19ba117c5a10155 0x190433842338c82) (w 0x92e48d80aa8473 0x2aa12bc6410b39 0x190418642718ca2 0x9d632084ce84e7)) (q (w 0x19ea146c01309b1 0x12fc05542a58026 0xb2626180aa855f 0x2aa16bc4cb0155) (w 0x194c05542f98992 0xc0e009862885f7 0x189a182c0130d71 0x4c35a430b8026))) (q (q (w 0xc4e0098586861b 0x1ada18ac0130a55 0x190418843178026 0xc9633380aa8623) (w 0x2aa183c3070155 0x19042d24337942a 0xdbe53880aa86cb 0x2aa1becb030155)) (q (w 0x2cb4055437f96fa 0xe565b780aa8713 0x19e21e6c8fb0155 0x2e5c05543cf8026) (w 0xf5653780aa87a3 0x158a1eccae90155 0x205c05543db8026 0x100657a80aa87cb))))) (q (q (q (q (w 0x2caa20bcb7f0155 0x2384055441f8c82 0x10ce3208bae8863 0x2aa225c74d0155) (w 0x2fdc055445797f2 0x91e12380aa88d7 0x2aa239cb4f0155 0x19045d9448d97a6)) (q (w 0x12d65e280aa8933 0x306225bc64118e9 0x318405544b98c82 0x12fe0098be68977) (w 0x2aa261cc490155 0x2bf405544c598f6 0x132e65480aa8993 0x1cda267cca70155))) (q (q (w 0x279405544d18c82 0x136e5f880aa89b3 0x2aa26eccbb0155 0x337405544e199be) (w 0x13c653680aa89d7 0x2aa289c0130b09 0x2aa21ac013086a 0x4c691451b95aa)) (q (w 0x148600989dc8a3f 0x373a291c0131c65 0x4c646452b8026 0x15263208dec8a77) (w 0x2aa2b1ce550155 0x4c4d745659ca6 0xfd61fa80aa8ae7 0x2aa2c1ce6f0155)))) (q (q (q (w 0x395c05540a5814a 0x161e4a380aa8b0b 0x2aa141c2830155 0x4c3ee45899abe) (w 0x164e69e80aa8b17 0x2aa2cdc6411941 0x30ac0554295852a 0x16860098af88b3b)) (q (w 0x2aa126c0130499 0x14bc05545a58d3a 0x2be00980ae8a5f 0x354a258c4b10155) (w 0x4c24145b78c82 0x17264ac80aa8907 0x2aa2fec73b0155 0x74c05546038db2))) (q (q (w 0xfbe1f780aa83a7 0x27a14fc013053d 0x190420a409f8026 0x4c38544158026) (w 0x16ee2dd80aa8c0f 0x2aa306c6d30155 0xe8c055402b8056 0xe5e1cb80aa8747)) (q (w 0x2aa2cfc59f0155 0x202405546118f86 0xbce17980aa8c27 0x2aa2bec57d0155) (w 0x3a2c05543fd87fa 0x49600981248c37 0x2aa30fc80b0155 0x4c1b5462790a2)))))) (q (q (q (q (q (w 0x5f60be80aa8027 0x2aa1b5c78f0155 0x664055412b8256 0x6b632081ac8333) (w 0x2aa314c7f70155 0x34c05541ed83da 0x13602680aa81a7 0x2aa315cda90155)) (q (w 0x52c05541298252 0x2ae0a780aa8297 0x2e820a7c8e31319 0x183c18245f78bee) (w 0xb7c16d800c8c5b 0xb7e23c831285b7 0x18c606a81790341 0x106e181841b0615))) (q (q (w 0x18ce3d181c10f8d 0x12ca186c60f0619 0xee441046358382 0xe644ad46418f62) (w 0x191e25583de8c8b 0x191a326c1e91609 0x7343b8882106ce 0x32dc4144651838e)) (q (w 0x10441fb8459152a 0x19840c5819301ea 0x1a2c53c81430bd6 0x7043c88bd10072) (w 0xf7c1dc838f0f62 0x10460dc882f06ce 0x11660e381df0c81 0x6dc061806b18e5)))) (q (q (q (w 0x195e0f888388ca7 0x20aa32ccdff0031 0x20a231ac7910c6a 0x20bc3ae865b8106) (w 0x6f43a7865d8372 0x1e4431a81bb0ee2 0x196a31ac3b90f62 0x1d3c0e887710bee)) (q (w 0x20840ec882b03aa 0x18d641787910c6a 0x2082128c2510b1d 0x4e463982e10956) (w 0xb8441041398372 0x3cc0c48aef0ca6 0x32403582510272 0x4e631a81b90186))) (q (q (w 0x1f5441086f505c1 0x64c0c480ef07be 0x64e31a806b0372 0x2fe05f81b90286) (w 0x20bc05f8db90929 0x50a05fc6350372 0xef41d844ab8372 0x13a432b46538542)) (q (w 0x6e441781a108c2 0x31cc0a046578c6a 0xef459b865702ae 0x2bbc41082e10ca6) (w 0x38c441584ab01e6 0x20bc09c80bf0182 0x1f5205fc6350372 0x50209cc093012e))))) (q (q (q (q (w 0x196a329c1b9003e 0x194c3ea805b0a82 0x20841ef81970316 0x2ec077813905c2) (w 0x6e431a8e31017e 0x7c3ea40bb905e 0x50a0c5c05701b6 0xb8205dc1b90176)) (q (w 0x2bbc41086539c62 0x64a32bc635105e 0x18d40dc80cb04a2 0x195a05dc4ab0176) (w 0x4e405d863501e6 0x18d405f84ab01de 0x30c3248cfe8177 0x2cdc00c40bf8182))) (q (q (w 0x62437a87d48327 0x6e4639813b01de 0x2084329863500d6 0x18d4417807117b2) (w 0x20bc69542518176 0xec2255c6350372 0xef40d88e630542 0x31cc04981570182)) (q (w 0x6e41e184ab05c2 0x2ec09782510c6a 0x3040c5819a8363 0xd741b18aef17a2) (w 0x62e09786350372 0x20821d8cd2b05c1 0x94405d818b0362 0xc0c317896e8317)))) (q (q (q (w 0x1ebc0db81591902 0x12545e1883505c2 0xb0413084790c92 0x2ec41780c10186) (w 0x4ec07a823f04a2 0x6c631a81b90316 0x20bc0d881390761 0x6e40c5813b01de)) (q (w 0x2cdc0f841b18c6a 0x2ec1b38839076a 0x2bbc06584951056 0x94411f81b11042) (w 0x62c09d80f5105e 0xaaa05dc6350372 0x3bc1fb87d500b2 0x6e4417819b01ea))) (q (q (w 0x43c603418b8c6a 0x20841b682e10272 0x6e4114818b17a2 0x43c09e418b8c6a) (w 0xeb441082e10272 0x2f0c0798e630652 0x62e31a81b90316 0x13fc40a894f18c9)) (q (w 0x3845e883df0682 0x1f5441080db01c6 0x62c0aa805705c2 0xec31a81b91072) (w 0x2cc05b80390066 0x25c441a40e38176 0xa9c4c5863b1066 0x2f0c1b0813c8317)))))))) (q (q (q (q (q (q (w 0x674552892d0316 0x3bc400895b1cc6 0x26c0498155021e 0x104441082e10272) (w 0x6e4417882b01c6 0xe4019803b0c6a 0x2cc05b80b900f6 0x18d44178e310176)) (q (w 0xa8423080c68127 0xcc41928bc307ee 0x2c54417822b0b3e 0x12dc34385088137) (w 0x15145528c2d0136 0x31cc087818f00d6 0x6dc099812d022a 0x34e441082e102aa))) (q (q (w 0x6e4417838f17a2 0xe4019803b0c6a 0x26e32e80930176 0x6dc0968d1718e5) (w 0xcc31a81b902aa 0x2de04d80930176 0xb8441081330c8d 0x26c0dc865d016e)) (q (w 0x253c18a40b98176 0xb8c06384ff08f2 0x24c25c813d17b2 0x1ec432882e11042) (w 0x151432e882b016e 0x26c31a819b0172 0x38449440e38372 0x13941ea822b0d8a)))) (q (q (q (w 0xb8c063846107ee 0x18d40dc882f17b2 0x18d40cd853502ea 0xcc07180a50372) (w 0x208404d80930072 0x2a9432e80b705c2 0x2ec01d882f0c6a 0x2f6409e40938172)) (q (w 0x18d40dc809300e2 0x197405b82e11042 0x2bbc1ef40938172 0x18d40dc80f3026e) (w 0x2f45ec83de8173 0x2e404981a500e2 0x26c05b82e11042 0x18d40dc80bb0cba))) (q (q (w 0x1d3c0dc8c6a8127 0x1eb4415409b8126 0x208413c80b783c2 0x26e049874f0136) (w 0x50c1a083cb12b5 0x20d4683842905aa 0x7844158469174e 0x6e4417882104f2)) (q (w 0x26c049874f0c6a 0x20cc2b083cc8173 0xb3c2fa8a171062 0x254441c83b71002) (w 0x129421384210852 0x1d3c05c8835094e 0x26c23084790126 0x20ac0e584b28137))))) (q (q (q (q (w 0x18d404d84690177 0x20bc05c80930e9e 0x26c07580ba8137 0x26e049874f0172) (w 0x20c42e585cf01d1 0x20d403c84891c9a 0xb2c41584690a02 0x841dc882103c2)) (q (w 0x204639882f0046 0xefc40080930e9e 0x18d404d80ef0faa 0x2dc4104021904a) (w 0x840db83b9031a 0x24c3a781b918e6 0xa7a010c6350136 0x16402d860b0c1e))) (q (q (w 0x20e44aa837e8047 0x165452984e90a8a 0x8c0db812f0b22 0x1e42668e4d1062) (w 0x20404d80ef01ea 0x20cc0ab8b050726 0x20ac23488351c7e 0x20bc1dc882103c2)) (q (w 0x6e431a83bf1002 0x24c3a783bd103e 0x16544908ba68047 0x20ac01181150b22) (w 0x20bc1dc882103c2 0x24c3a786350372 0x8aa010c8250042 0x140448e84cd07b6)))) (q (q (q (w 0x10844148367025e 0x65c5d385570c8e 0xed418485910b2a 0x3bc07980f50372) (w 0x72c41582790136 0x24c3a780210f62 0x1902010c82f0c6a 0x126c3a781c303b6)) (q (w 0x20bc2c88595174e 0x843b886350372 0x8c22c882a8047 0x300a010c0210ee2) (w 0x20bc42b40238682 0x16442ab865a8103 0x208204dc1e90127 0x83c2d28d1d0046))) (q (q (w 0x30c416082591786 0x358c1c484b10b96 0x20bc1fc83ff1062 0x8e03c86230042) (w 0x29205bc01d0031 0xe240be40b98aae 0x2d3205dc0b911ce 0xeec40040bd8776)) (q (w 0x1d3c0c98523018f 0x7e40ff81a91042 0x26c3d880810126 0x20a42ab8caa81c3) (w 0x11dc27b842f0a52 0x1e404480190326 0x209403f80bb0046 0x20404d87b1105e)))))) (q (q (q (q (w 0x544070809303f2 0x300c4a582f08047 0x208416a802101c2 0x8c41a809303fe) (w 0x32aa011c0810e9e 0x5144cb407f887a 0x24e33082a48103 0x399423381e11c85)) (q (w 0x1e4c0ec88448137 0xd8c00640bb9076 0x45c3f540e186ba 0x144fb8c0481c7) (w 0x43e0ef849c81d7 0x37c0878c8910b5 0x4e670187be821f 0x13c20aac69b1379))) (q (q (w 0x115c06ec20901ba 0x1d3c6ba80c482af 0x20bc2428487106a 0x2082062c0210626) (w 0x30fc0f986451622 0xdf434585950262 0x20ac011879109aa 0x209402d8055018a)) (q (w 0x132c21887d5084a 0x190c1fb854509d6 0x13841b7853f066e 0x133c330846b02ca) (w 0x168c0ab8209060e 0x14bc26740c5905e 0x3120bac1570412 0x132c2c387d5195e)))) (q (q (q (w 0xc1c0b284f10c86 0x31641781570412 0x55c0b884cb0969 0x62c1ea80c48317) (w 0x36c27840c582ea 0x14fc02f84cb0faa 0x15ca02fc1650b0a 0x207c3c8860b0c1e)) (q (w 0x1f5465785bb09ba 0x17c2a2853701b6 0x36e0b284f10996 0x22c04286e50a2d) (w 0x11c423b85a908f6 0x8441187d3105a 0x20941fc805f0a8a 0x1dc4066842f0862))) (q (q (w 0x86408c87b10222 0x36c19b8443018a 0xc5a042c4cb09e2 0xeec40f8b370732) (w 0x8c3c885551002 0x1ec433080851056 0x8645f781190456 0x36c19b842f0886)) (w 0x17c2a280c502ca 0x13c421883f90996 0x85904a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(9,66196436693305054948753422),(11,1013393482733314071),(12,122),(13,123709487775768),(14,16711630971),(16,442401),(17,15100780598),(19,5866753748655930482823),(20,1058472916629209118),(21,9187537018878160076914),(22,128655411011707),(23,118207567519858),(24,105563720744993),(26,67707889543628764386123809),(27,7416311777694326096007),(30,8892249488366194991249),(33,515045021133498247701884706958),(36,1425454),(37,1116998273186873401),(38,68917073721228923340202098),(39,1008911880251703329),(40,4462669911486872350414054800654482),(41,8892398125847945208020),(46,1035914781620101202),(47,990912328974090294),(50,544983388365709337),(51,4169428061659701960721),(52,8707921675711766282354),(59,544755279439118145865691332752),(60,1753174),(62,59),(63,8670960626971792859293),(64,698121168188039223),(65,91),(66,1058466323384647734),(68,117658348617751),(73,134698295427128),(74,61057211016662830317445259),(76,128653062004760),(77,67707889543628763849252897),(78,1058472919313989746),(79,123314123386404465399054368),(80,64078972100324597892792456),(81,95668115996815),(82,121510666362994),(85,1121525515335147634),(86,66499000698567076326113426),(87,544988887400505376),(88,15704481870),(90,277330306792439746886575341625),(91,2039994),(92,1013431426622922866),(93,8265006138415385100321),(94,1044962122311098536),(95,310372747068464913259505458817844649230472),(98,1017933926738313270),(99,12549799982),(103,102158438020457321854566470),(105,8597209682773582471282),(106,8117414157133615882380),(107,128658296496230),(108,102265185591326),(110,1017933926738583666),(111,1008911879848075288),(112,8412584594056007590027),(113,67707778687504694805348448),(114,8486367044206531452959),(115,64987511238522682488291475),(116,62129386946608),(117,571997215260460432664879808651),(118,391858252256043039),(120,64383048328715367900954771),(123,544757697290793403921059741836),(124,702645114417717281),(126,941311152100073486),(128,123155503128600),(129,711652313672458273),(135,1008911880117485601),(143,1008911880117420065),(146,8670987639217533354032),(147,7564079388915934544008),(148,4888642616122284800380874824155250),(149,68917073748282960858718322),(154,3691274262),(156,8264852999535111446558),(159,56826413324833400894414988),(163,8187928607),(165,74962071826278524663537778),(166,1062978720179241074),(167,7084333429812051099662),(168,115),(170,7718445115),(171,1017933926738903154),(178,120410953375858),(180,1040455773099180166),(182,128108205932745),(185,435807185773817442327222927495),(187,4464621025927757422624),(190,72846267160999739034099826),(191,7416298266895443984529),(192,15704932475),(193,20439334824658866588895419905951989782),(194,797193762584780814),(195,616563661100777467167625453615),(200,97318255058982),(201,1523766),(204,8412728729038178885746),(209,1013431425616298014),(212,136352327991353),(213,463918595878543382),(214,9187559534127987425395),(215,1035951066040360999),(217,8855274904080005603375),(218,1008889883777048600),(223,102816485367922),(233,9187537021626939244658),(235,102264782938136),(238,1008911879848984609),(242,15369453691),(243,716158662482206859),(245,106113475756062),(246,69823878793458374996631666),(253,66498041368780108440174737),(256,99517816004722),(260,1017933926738837618),(265,1026919682631073959),(266,94018043199622),(267,98416089710726),(268,124804368777350),(269,134155586650226),(270,92918531571846),(271,95117554827398),(272,99515601338502),(275,134155586912370),(277,134154512908402),(278,1099002567986659442),(279,129208120270962),(281,136355885252723),(284,134704402956403),(286,8486150840086859743246),(287,815239503753166984),(290,95668787273862),(291,1121530463406276722),(292,126455515504774),(293,842271545871089778),(294,1000285777286424603647468126240),(295,8596727727235715833911),(297,3209981192646242328590),(298,277330306866150144393750085666),(299,15705333875),(307,8486213898726973644817),(312,134705409581170),(313,98968060182643),(314,981901281160478835),(315,10994736881380184383498),(319,864778000343892001),(321,36574212369422328770519078),(324,103972048137830297382748184),(325,1053944579064430763),(326,53332220182560),(330,581901944685089075376231432306),(331,8855148809891133005857),(334,968389380619354264),(337,8855301933380122566694),(343,118211795902578),(344,963826950475472910),(349,12483256421),(356,120410819158130),(360,9150593972440189042721),(363,120410684416114),(365,8412526042863006523531),(367,114905475416096),(371,8265006138415117197345),(377,75264635327069211141005426),(380,118211661160562),(381,134704335839346),(383,11289920815357093109778),(386,67077457805372),(388,102266662445202),(389,62129655578672),(390,130300316123196),(391,124258908258418),(392,102266595065971),(393,53332488618016),(395,67077994676284),(396,8412584594056007590023),(398,3800281511003024515097),(402,136905641074802),(405,128655411290235),(407,121508719665298),(409,9150422813659485626426),(411,986406529451376754),(412,544971292731129894),(427,66524815990816),(428,8080619744874296107022),(429,2434136757675242939008448914014232),(434,15436898419),(437,121510330515570),(439,1017933926604423282),(441,14362820694),(442,37178933357983199677308966),(444,97863179329587),(445,136905573802137),(446,1117016966630621298),(447,74962071826278524797993074),(449,1080990361922691111),(453,1121523866068074683),(456,4243043903368260198426),(458,8892389116448459006066),(459,1058472916428152946),(464,292764215704543257),(465,8671010164368401842290),(482,1115162497796095071634168217734132794015473698),(486,1058473471284658290),(487,108807788399861599707005000),(488,74962071826268626642419758),(490,124259646742642),(492,124259109585010),(494,1035907082286850064),(498,9187537021627811831922),(499,194621209395299),(500,4464621029225151258671),(503,1121525514999603314),(505,1117025214175879373),(506,1121528264047370354),(509,436896997912944662),(510,8338896712343852466290),(512,9187564045425672831090),(513,4538191806897808728081),(518,8892389114799929794740),(521,75264524615085620752687304),(522,1785971),(523,1062978720179503218),(525,2434168959531839468935591106019362),(526,69520318880206195565912095),(527,1040451375120064627),(533,136355549880457),(536,120410953269362),(537,136903225057395),(538,6567554351181762887706),(539,123314123386405015691821122),(540,1062978718434410635),(541,1008926173902381086),(546,128657491894475),(548,1053962721878532243),(549,614090803705735665615608791154),(551,51132592922694),(552,554663635604321152065554440225),(553,72845344589573134576918664),(554,136355146326136),(555,8338914727845094899826),(559,131956428898385),(563,1008926175781675104),(564,1085492869622636697),(565,1017933926738862194),(567,1080992018707652811),(569,8855495628300301713522),(570,43985767284750),(574,1117024664621293736),(575,8486529218331325161672),(577,1917114),(581,508960089374588960),(582,1121520564580032626),(583,544971293066715168),(584,126456320450662),(586,1026944424327389329),(587,119856968982552),(588,134704403030131),(592,1121520016501768337),(595,131956429430928),(596,8412728721890346262685),(599,1116998271307816990),(600,9187564043226246914162),(603,134705007009907),(605,1121530463406317682),(607,508963937799503889),(609,1017937225139748978),(610,1117016964482875506),(612,8671014676764995158130),(613,120410952753266),(615,1099002568590942322),(616,9150395803062139527283),(618,15704481846),(619,53332219789341),(620,1017931727581429874),(621,1017928976990093426),(624,1049459124130234482),(628,9187505484335053996181),(629,986406529921523826),(630,1058470170803470504),(631,544999333096513592),(632,120410952876146),(633,105565599522880),(634,48384350666774),(635,47834259308566),(638,134702188298408),(643,869298093518168209),(647,74962256289207962059456542),(648,136905372278937),(649,876603),(651,123314123386405014953541657),(652,1053922586415644795),(653,1058472919582457970),(654,1117024664621220021),(655,9150296665039216836638),(656,292766964282286097),(657,292764765259030545),(658,1080969470195408960),(661,74962256289192566078259256),(662,8634085138373972074527),(664,1117015867252736089),(666,121510397894811),(669,614090803520885369427733446712),(670,8634112156668168364046),(676,12483256435),(680,1572955),(682,355825057190502431),(686,914274159763513375),(687,14631305280),(688,991347),(689,1035948325248499826),(690,8302003217600840171634),(691,508942495779119121),(693,53332421574688),(694,532539),(695,544988886527975456),(696,4169428079254035619857),(698,53332220059677),(699,963800560182804511),(700,14429577351),(701,123157785567328),(702,1121514519010951282),(705,1116972981198831730),(707,69823878784448976517693554),(708,1121525513992953970),(709,68008940267284170283630647),(713,136902151151730),(715,1085491220019675281),(717,134704335847539),(718,1058473471284396146),(720,436896997979717657),(721,15705358563),(723,508960089509019662),(724,53332488683552),(727,4464575989931483717654),(729,102265051373596),(731,15704481907),(733,8670956121169920614514),(738,8892357587952935330001),(740,15369388146),(742,69521130699082720946569280),(745,8670987639222433071242),(746,12483256398),(747,297137347494716231541116469282),(748,508942495980650543),(758,12886425664),(759,9150634525731381903510),(760,1117024664621220008),(762,544997684231667760),(763,1026944424796692625),(764,8188207169),(765,436892599530430478),(766,1121520566325100658),(767,35738154827808),(768,66528171671602),(769,1058466873409724530),(771,14631026718),(774,1017931725836279922),(776,4685796232327918636607165634232434),(777,72846267160999738698506354),(780,1572986),(781,118211795402866),(782,131957302050988),(783,126458267345010),(784,131957301805228),(786,102264246067216),(787,8597223188074167689330),(788,75264044954694361174982770),(789,136901345615986),(790,130300315926588),(791,129206173704365),(792,4462669911486872350414054800588938),(793,8633787881006215995425),(799,72846488539933664598081550),(801,120410617782426),(804,1085492868750647441),(805,680106769611423799),(806,123709756268701),(807,128102769434758),(810,1062978719844090065),(812,14631256118),(813,1785910),(818,544997684231733304),(822,4464503914743111925791),(825,136355885252788),(830,8264852999535111446559),(834,8855301933380123099169),(843,136352327385145),(844,8855495625552462184620),(847,1053965470590263392),(851,72846082531392026856136735),(854,1121528812594897041),(856,8120967259),(857,14630740022),(861,981868287690530839),(862,8892389092256384262289),(864,116004383023126),(870,119859653337152),(872,6862999541770848927915),(874,39216931959250222094769221038484062344),(875,8043618172539877081231),(878,62129588371516),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(882,15089733908562725388294),(883,15089887040847405711394),(887,554663635604325655665584472097),(888,14647165183078376472610),(889,74962256289213461899935840),(890,5903674260600472608903),(892,1117024661869035577),(893,3186987),(896,3186995),(898,63475173277808086433841299),(899,64986551913254707258335368),(902,1035913683047817277),(903,3318105),(905,15052993570294320398402),(906,614076293754570188337744969758),(907,1008893184392421391),(908,1080950779504091151),(909,123159933050976),(910,102265050898493),(911,3187027),(913,1035926881885814886),(914,1035947769317416999),(916,1080944184179867760),(917,702641815480746012),(920,119857371635742),(924,8080538682834816122944),(926,1080990361923018823),(927,1053922586415644778),(928,8265123235304366096417),(929,36573806509518714615291935),(933,71637378225854510466957447),(939,1035914782559625239),(940,72846451650959024357851345),(944,9150666051479267647654),(966,968389382095683719),(971,981870488928608284),(972,136349911769116),(975,1080993118353334442),(982,123709823377561),(999,950310105017442335),(1000,53199119357155448965939336),(1002,80273610948662),(1004,837749804301860922),(1008,80273610948686),(1010,14315123807345938333762),(1011,8043618165941666365563),(1013,1008886590141939808),(1014,7822338331537795268742),(1015,75264524642111064458494120),(1021,1026919683100868776),(1023,14362001441),(1026,116009685147786),(1030,1302574),(1031,999521),(1036,126458267320529),(1043,8412584596254762442899),(1056,9150593984536695742522),(1067,125359426347153),(1068,1085492869623144608),(1087,1008893188151312417),(1105,1531950),(1110,1008905284121591904),(1138,1008911880251097121),(1139,1085492869623152852),(1140,123709756686541),(1143,463924642386993199),(1144,9150621011627119288416),(1145,11031603344631304355874),(1153,1080993112984207494),(1156,360331405596942367),(1157,4464621008333423632416),(1161,128657491705979),(1163,1008911880251637793),(1166,136355885252793),(1167,508942495175229478),(1168,118211527385238),(1171,126457864577158),(1172,102266997989522),(1175,7121294485151041167390),(1176,123709823361177),(1180,1085494517279621265),(1181,126458267320520),(1182,14631256187),(1183,707150362641645626),(1184,864771402066083904),(1186,8634085138376321482785),(1191,1117015867252219958),(1193,1117015865775882297),(1194,66528171753532),(1201,1062978719844090060),(1211,1053928081825734717),(1213,66196252509633430609363084),(1215,118211795427475),(1216,864778000343957537),(1220,123159933321309),(1221,129206173802669),(1223,35737886261277),(1224,481917598876016666),(1225,136351858401432),(1227,517946946456313882),(1228,6494024117452704669832),(1231,136352328261805),(1233,1040455773099180175),(1234,1035947767102824487),(1237,7674750867052342616200),(1244,252231818252902425),(1246,999537),(1248,9150639008432972570679),(1249,123708548587665),(1254,896272957272678447),(1255,98410049232918),(1260,127008022642823),(1265,463901551636111382),(1268,463901001343385614),(1270,129207784136843),(1271,8892393616199057277072),(1273,463901001410535438),(1274,616566986015657720641381187614),(1281,9187564044875917443246),(1282,999489),(1285,129207784546474),(1287,1080969473349263407),(1291,62129588273200),(1293,1026944424931451080),(1295,864776894657568827),(1296,1058466873409265803),(1297,123709756711120),(1299,120410952876179),(1302,132505983885488),(1308,58337054090517623562469515),(1310,68917073721255861844885649),(1314,118207903088787),(1321,15101173920),(1323,8486367051900562833455),(1326,64987437370481044064665735),(1328,463901001544753174),(1331,1121514518809747640),(1332,711647911263723535),(1333,86871082655759),(1338,1013430326775750810),(1339,4538335941879778246681),(1340,16712106153),(1341,648548036309671951),(1343,136349642924089),(1351,1085497268139204777),(1354,8412701696994047139994),(1357,711654513233231905),(1360,9150301215920327696438),(1361,436899197002965009),(1362,1026942225773822109),(1363,4169401060405050335257),(1368,1121530454546858054),(1369,136905574195431),(1374,55616491349509745386070151),(1375,864777999538044961),(1378,118210990121095),(1383,131947905556534),(1384,508960090113040416),(1387,391843957598208031),(1390,544998784414605372),(1391,9003002017000365203609),(1393,1080993118353596618),(1394,1008911880251736097),(1398,14430126215),(1401,15101173963),(1403,15906644173),(1405,508960090381475872),(1407,102266997989527),(1410,123709756276893),(1413,136904701657257),(1418,103916332540050),(1419,986403780672577675),(1422,7932820613957418115208),(1425,1080950778497736734),(1426,15089887047995372142626),(1427,1085496168627699916),(1432,127008022716551),(1435,12483256374),(1439,1085495067505336481),(1441,56221655267120906954227848),(1446,1044962122310992040),(1456,127008761258150),(1457,1080947480969355321),(1459,1085496717980950733),(1460,118211594150041),(1466,127008023060630),(1468,132506990485680),(1474,136904701190297),(1476,8412584596254762442891),(1481,107295856132375647535620130),(1491,1026944424931295389),(1492,136904768495769),(1499,9187239745015581425809),(1505,98967590600758),(1507,8412701700842472407194),(1510,1044962122311000233),(1515,981883686357368922),(1519,864777994169081871),(1522,544965794031984665),(1524,8043645160598039691296),(1535,91812912316438),(1536,508942495175147549),(1537,35737886392352),(1538,1040455772025503878),(1540,508942495175196686),(1541,136903225057464),(1543,118207567487111),(1545,1085496717980573866),(1547,837768498281513018),(1549,810742502202261534),(1550,213862662881379),(1551,864790096045736000),(1556,1035945574924869696),(1558,995415378779332754),(1560,8892375604000980631728),(1568,508942495779250208),(1570,1058466873409249419),(1573,1085494518957547689),(1575,7416460396482029322385),(1577,436884901741330463),(1579,32438948716573),(1586,66528238829624),(1587,6789217058629136621704),(1588,86865042857999),(1590,35738154893344),(1599,544998783004925981),(1600,119860794843274),(1605,9150666051479267508390),(1611,1116991675178483832),(1612,8634098664021563957402),(1615,124806650757288),(1621,990912328102273181),(1623,1058466323049701515),(1625,9150296692529155244062),(1631,810742502202212376),(1632,1026919682631098536),(1633,126449072070695),(1636,216198623187427345),(1641,1117019159478525991),(1643,117657944973335),(1649,391843957598109727),(1653,3800421135787424604191),(1657,355810761995763743),(1666,463918595744325646),(1669,14942313113000029519938),(1671,90068884532268669761585190),(1677,914292853273387022),(1680,35738087784480),(1682,15705260155),(1684,1085496717511073962),(1685,1026944420837302417),(1688,544971292999606304),(1693,32989308665882),(1700,508942495980576800),(1703,132506251952273),(1708,85767141990461),(1710,3800470679781707800623),(1712,136902688047273),(1716,684626312560058384),(1721,1085496717980688557),(1725,3837386685927263756335),(1728,66497856833787026402918545),(1729,544988887333396512),(1733,131953878589552),(1736,74961886858856304440893471),(1737,6789217058629136621718),(1739,62870046285209169762017416),(1740,508942496047685664),(1749,131957099815024),(1750,4464580493531110973495),(1751,131956026073200),(1757,810742502202245148),(1758,9187311809207024689182),(1759,1080962878159519856),(1760,1085496168627544240),(1764,1026919682966642856),(1766,6862891410292029530143),(1769,74962256293718159831400582),(1771,15704998011),(1774,128653464657950),(1776,837756396002205711),(1781,837768498281513083),(1783,119856432111632),(1784,126458467934310),(1786,8670956114573656211590),(1791,119859250683958),(1796,1116978477548707933),(1797,869293696008462448),(1800,869295894763380881),(1802,8043649714780571410522),(1803,3800425643785433899033),(1806,7121285486749087408273),(1807,1058470170803527819),(1808,119859250683982),(1810,564558995374124356240726499467),(1812,4219177005047552725026214029377670),(1813,7121285486749087408281),(1816,1026944420635943057),(1818,544999333096521784),(1822,1035930177131700295),(1827,8855148809893817745441),(1828,67706967192906584519057504),(1837,4169428084752130891790),(1841,56825306493165181198278796),(1842,981890284366291008),(1844,8486367051903113371681),(1845,58034269170230913495998497),(1846,136351925100664),(1848,136355885326521),(1849,864776896872423488),(1851,837756400364281871),(1862,8080642289268698595479),(1863,1053963273782313099),(1866,1035948325248606408),(1868,7859263322892843270280),(1876,990912328639283339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6426a8545062d 0x168c2028aa50f22 0x17c4178431018a 0x1ec455085a88117) (w 0x8ac17982f718ae 0x8440f808b0cc2 0x170c278854502ca 0x286c4158aa50f22)) (q (w 0x10c406285a3080a 0x17e042805f105e 0x2c5c2178555018d 0xef422487b10faa) (w 0x132c0b2808500be 0x2094278843107f2 0x2162cc8ab080bf 0x2222045c733079d))) (q (q (w 0x31643c887b1b06 0x1f62063c48501d1 0x287a06dc16702d6 0xe3c56e40e98e3a) (w 0x5d6149827682cf 0x18220c5c153132d 0x22fc2da85b1070a 0x1a3c0f286910b92)) (q (w 0x39ac3f5418d8032 0x676166830a831f 0x620d8c1cd10c9 0x1a4400c41db9bba) (w 0x3a438e883a83cb 0x7a634f801881d3 0x24f400c41f1876a 0x1ecc0e3877283e7)))) (q (q (q (w 0x1f2438a87b483f3 0x83e2998c2c83ff 0x1d7a128c51f0f69 0x1f1445788a11546) (w 0x19cc5a1822a84f3 0x66c273812d01e6 0xe9c0f9429f8342 0x7dc037897b0336)) (q (w 0x12f45528ea88543 0x98c1fb8e2b03e6 0x4cc09082a1007e 0x98e0c68005023a) (w 0xcd2150c18d1711 0x8ce21883110466 0xbd2152c2750149 0x66c036806b076e))) (q (q (w 0x4cc1318e250542 0x634002811d03ee 0x50c51c80e084c7 0x1408e81f704c6) (w 0x10540524263831a 0x95c075853c8557 0x168a075c18d0092 0xed407584570b0e)) (q (w 0x18c22d82ab0886 0x12405181a114d6 0xb6403682991c22 0x6340fb83df0582) (w 0x1545d4829e84af 0x7dc0b28337076a 0x10fc6fa80ea80ab 0x6542a040eb800a))))) (q (q (q (q (w 0x129c746842c8533 0xa640d08557154a 0x4b402a83b501d6 0x99428382c101ea) (w 0xf7c079800d05ba 0x1560c681f7025e 0xfe400c84751c41 0x117c1da83f7085a)) (q (w 0x6842c8806f094e 0x29ac02a8415014a 0x141c13282dd0092 0x4841ef8257001a) (w 0x3cc096812f03ee 0x1408e826301ea 0x311449e4055831a 0xa2c03140eb8302))) (q (q (w 0x6212bcc45087e 0xe9c58a83a701d6 0x1561318055032e 0x3ae0af816103e5) (w 0x98e09782ab00a1 0x152145c18d10ad 0x179c345405581d6 0xabc01f83f681d7)) (q (w 0xa54124881904da 0xe42514295831a 0x311420f403f807e 0x3d40cb824907ee) (w 0xa5401f814304da 0x2a3c6e0863d0c2a 0xf7c1db8469000a 0x6340fb836305d6)))) (q (q (q (w 0x24ec2718142807f 0x9e20cbc18d07ee 0x11e4137865913d2 0x1104622846d0c16) (w 0x92603783f30c2a 0x131420a816104ad 0x29ac1248a2d0b46 0x65c03784530146)) (q (w 0xfc2ef85e904d6 0xbac1da830901d6 0x7dc112822306c6 0x6341db84690092) (w 0x143278c66807f 0x140208c6680df 0x13ec11982a48083 0xfb403b8143084a))) (q (q (w 0x1bc345804107d6 0xbbc172800d01e6 0xa840fb8e25076a 0x5841314041831a) (w 0x3841da806d0336 0xfc1508041025e 0x48408e81f700aa 0x6201fc18d000a)) (q (w 0x29402840418a92 0xed449480410412 0x37ac00c40558432 0x7dc02a83a7075e) (w 0x4bc01f811706ba 0x8ac29a819a80ab 0x15644f7891d0552 0xaa44f7406d945a)))))) (q (q (q (q (q (w 0x104036406f80ea 0x1bc0cd81a502f2 0xed43e88aff08d2 0x48400f8319075e) (w 0x4bc0fb803f00aa 0xf5c0c683670266 0x1560c6840c803f 0xdfa036c18d07ed)) (q (w 0x634007406f831a 0x360c6800c801f 0x2a92004c18d0011 0x6342254075831a) (w 0x28e0c68bc680ef 0x1252075c18d0ff5 0x6344734121831a 0x5e60c68c308267))) (q (q (w 0x33020cbc18d1c61 0x63451e41f7831a 0x9260c68a948467 0x2e9a12bc18d1435) (w 0x6343244263831a 0x9b60c6847e84d7 0x372213cc18d08d1 0x6342e24295831a)) (q (w 0x84e0c682128533 0x1b5214fc18d0631 0x63469542a9831a 0xb3e0c687ee8557) (w 0x184a16ac18d104d 0x63425442d9831a 0xb860c6885885bb 0x17da172c18d09d1)))) (q (q (q (w 0x6340be42eb831a 0x34e0c680d282fb 0x18a2026c18d0099 0x6340f642f1831a) (w 0x6660c6819883db 0x52a095c18d0255 0x63416d414b831a 0x2fe0c680be85b7)) (q (w 0x67a070c18d01c1 0x180a0c6c07502ba 0x2d9c267806d09ca 0x15520cfc22f072a) (w 0xbce43583e307c2 0xbd61dd86951079 0x1a1a049c5cf0125 0xbcc3db4303864a))) (q (q (w 0x20f2179c3bd100e 0x6417a82f300fa 0x8bc1dd815685e7 0xc1e21e85d285eb) (w 0x111a188c0a50b19 0xc9c1c284ed1416 0x97c113830f09b6 0x8bc0038005079a)) (q (w 0x1d6403b4315813a 0xfb41ec84c30b12 0x18ea18cc3cd045e 0x282c24980530322) (w 0x13341d1806d00ee 0xf3411883150632 0x1240028007045e 0x1b2029c09d0486))))) (q (q (q (q (w 0x1784015832515e6 0x97c1178053048e 0x5b2029c09d079a 0x1364505806d014a) (w 0xf3404e83bb057e 0x1de029822f180a 0x2c26d83190999 0xafc28d8a0b088e)) (q (w 0x8bc602809d0776 0x1ba029c07700a6 0x2c26684db0716 0x1b42118405088e) (w 0x14c1178a0b0a36 0x1dc19284ba80ef 0x111c002840e82db 0x14c505851b055e))) (q (q (w 0x646117807707da 0x155434b833b1049 0xed41de80fb0052 0x103c26d83d109fe) (w 0x13f43a585df179a 0x10bc0a683f91826 0xfb40298a0b0a36 0x89c03b83d905ee)) (q (w 0x5b40c8814b045e 0x17c405e84da844f 0x53411386210446 0x8bc03b83ed1416) (w 0x111a03bc19102da 0x282c28d80770016 0x1a42c64077845e 0x130a034c22f0caa)))) (q (q (q (w 0xe1426c40bd845e 0xf6423980bd0252 0x181411783ed07e2 0x2d3205ec07700d2) (w 0x4a6184822f044a 0x2f40348af700d9 0x96415c8b4c82db 0x2d84211847302f2)) (q (w 0x1814029822f07d6 0x5b405e807700d2 0x1a6135863a80a7 0x1b9a03bc5570b1d) (w 0x10f403640bd858e 0x646090858e82db 0x3c2113c6971881 0x70c3da40f18982))) (q (q (w 0x40e08187750ea6 0x2fa20e1c56b1055 0x1312121c85b0a16 0x14c6924259845e) (w 0x1674049821a84bf 0xbdc1188181045e 0x3492049c33b067a 0x2dd4036421b89e2)) (q (w 0xbe41fe806e8573 0x4a218ac22f0016 0x374a094c3090a3a 0xa1409484c5044a) (w 0xabc15c83eb1416 0xc54481822f09b6 0x186c15c412993b2 0x117470f8128850b))))))) (q (q (q (q (q (q (w 0xa1411786151206 0x18420b89d9062a 0x282c4ec8315042a 0x74a030c22f050a) (w 0x8bc142844107de 0x88c368406180c2 0x167410082bf048a 0xbe43068627061e)) (q (w 0x282c4ec8061042a 0x2212030c22f050a 0xfb474a4129844e 0x102c04e41d38932) (w 0x952012c9d9004a 0x1ca2100c2c3063e 0x1f220b7c16f02e2 0x13fa10ac1cd077a))) (q (q (w 0x46403042238222 0x21946d78a04844f 0xa160cc859084ab 0x1292017c111005d) (w 0x294c60583250242 0x8141b3837b0b2a 0x39e17c80e68573 0x1f9215fc2f30dc9)) (q (w 0xbcc389431585e6 0xe17980028633 0xf1218fc2f31a15 0xbcc28b432785e6) (w 0xcd617984368653 0x2d204fc2f3013d 0x155445140b585e6 0xef43e484fb07f2)))) (q (q (q (w 0x5bc2a1842f110a 0x620b7c1650996 0x85443242f38126 0x5bc12a42159166) (w 0x69c33e416f876a 0xfe005803e84ab 0x2d209cc2550271 0xa9461640b58b56)) (q (w 0xa960e385a084ab 0x9fa1b6c50d1c2d 0x14fa1bdc9170d4e 0x7bc170437f82ca) (w 0x22cc0cb878483df 0xa5c34281cd038a 0x4ea14bc8650f92 0x8bc26d43858072))) (q (q (w 0x6c60d887c88713 0xe2e41d81cd0f65 0x4a0a1c3690285 0x18540364393890a) (w 0x38e08880e2872b 0xe8e08b8033047d 0x1eca1d3c95505a1 0xed406c43b19b9a)) (q (w 0xee40e383c38032 0xdc61b88040838f 0x13ac2dd84cb1c51 0x55c0f680750b46) (w 0x3de2be80f7014a 0x4020f6c9931c21 0x8aa080c57f038e 0x1df20e3c32d0642))))) (q (q (q (q (w 0x158442943218036 0x1ea40e78766865b 0x10cc20981ac878b 0xf3e2bd80188797) (w 0x640e3816508cd 0x22b41d683df06e2 0x71e1da884503da 0xdc4456807101ed)) (q (w 0xed4422835f07a6 0x384472440f7838e 0x6e407b81c787be 0x3de08083b9076e) (w 0xf3a0f6c10103e1 0xcf20f8c1011c3a 0xdc42ce835f835e 0xf441da884487a3))) (q (q (w 0x7c41a0826904b6 0x1efc07f80f703da 0xee408083210042 0x3de14583b70092) (w 0x7a20f6c35f0091 0x21141b881ed004a 0x22dc0aa859283e3 0x22cc0f8826986a6)) (q (w 0x211445687bf01fe 0xba4171828b076a 0xee41db80f705de 0x7c601081010642) (w 0x22cc19082690041 0x272134c101108a 0x7a40a5806109f2 0x9a41b8859303da)))) (q (q (q (w 0xed442281f1048a 0xa2c3df88ad01fe 0x3dc17782e905c6 0xee408083210042) (w 0x8bc5a6409d876e 0x16444e181a281ef 0x7a669280188347 0x95c3cd86931379)) (q (w 0x6e40d181bb0b22 0xc8404e81391386 0x391a080c3b90202 0x27409c81011a9e) (w 0x2e204ec3b90372 0x21fc54d810182a2 0x21fc2c883b9013a 0x2760dc83b9013a))) (q (q (w 0x1d42080c1010b21 0x6f43b38c7f076a 0x1f3463f81ea8273 0x16541e587990272) (w 0x6e408085910a8a 0x4e414285948273 0x54402641398372 0x1360dc809d0272)) (q (w 0x50408b803f0439 0x27401c83630e0e 0x24843f641398372 0x324070829f00e6) (w 0x4dc09787d10182 0x3861ef805101ea 0x68431880d500ae 0xd745eb805780e2)))))) (q (q (q (q (q (w 0x15a06ace1507be 0x71c1ae88ad075e 0x27402680d50a8e 0x15e2a281390372) (w 0x1fac01985790fa1 0x15e410f40d5915a 0x9ac3b0853a8347 0x69407a81370196)) (q (w 0x192c09d41a58682 0x55c0d280b30312 0x327c14f8c170426 0xd741b383410346) (w 0x2ce0b0815d07be 0x69664f804102ad 0x87a0ddc09d06ba 0x160405981bb02e6))) (q (q (w 0x1340ae816101aa 0x15c2a281390042 0x2740dc83df06ba 0x3241db80a68167) (w 0xa7c03685010842 0x1ac07a8137025e 0x6840fd807300e2 0x6e404e83df0166)) (q (w 0x134463240a78a8a 0x2ce1a08367192e 0x1a1c17e8601192d 0x14fa06ac4ad0b36) (w 0x160405980d50102 0x327c60b88ad02ae 0x29c1c783ad075e 0x274010854500ae)))) (q (q (q (w 0x74a02bc139009a 0x144c39f8903059e 0x20600483670d0e 0x55c0408955192d) (w 0xa8416a8c9f182e 0x2741c783ad075e 0x692040c0570272 0x2041ef835d0272)) (q (w 0x1f42053c09d0372 0x2ce10f80330346 0x1d409b89210195 0xfc0b081a10336) (w 0x27405380710166 0x29e0dc808107be 0x4440778c4f0319 0x6e404e8081014e))) (q (q (w 0x1c45228e628103 0x29e08880ef001e 0x14427f84df04a9 0x1b5c6c08c9e80a3) (w 0x9d412a80e1098a 0xd9c02880f509fe 0xf7c1ae80a71252 0x1f9c4de8dbe80a3)) (q (w 0x45c01f801f043e 0xf7c1ae80a700a2 0x20409c81b9013a 0x54c0c58434803f) (w 0xb5470a8b15182e 0xe3c1d683af125e 0x8402b8081003e 0x2af200fc3b50272))))) (q (q (q (q (w 0x44409e4051822e 0xfc09e405781e6 0x3cc02880570442 0x5540ab403f86ba) (w 0xc3a028cc9f182e 0x3ac64f85470f9e 0x22b40288bd702aa 0xfc60b8e0b1836)) (q (w 0x6e404e804d076a 0x7e00f82e30272 0x36ec60d81c11159 0x28474c84fe807f) (w 0xbf417c822a80a3 0xe643398d3b05ee 0xd9c010897f0292 0x2740dc82e307be))) (q (q (w 0x15e0e083b5108a 0x5940568e710455 0x34ec17e8083113a 0x52402b89290732) (w 0x840e083b5108a 0xfc17183df06ce 0x6e4026801f0a0e 0x1f43c9403f813a)) (q (w 0xfc00f83b500af 0x2061e9803f8786 0x1a1c2e1859b09f5 0x18241b28cb31752) (w 0x13c2050c5130f8e 0x19841158b150222 0x20c3de831702ca 0xec42a780a1071e)))) (q (q (q (w 0xe9414d82a701b2 0x1efc01f838f013a 0x20400f878b009a 0x2041da83b28103) (w 0x22c2040c03f003e 0x7c1d940a18c66 0x264405040a7807e 0x299c17840a18f3a)) (q (w 0x16f40b2843d11e2 0x22bc0d78083113a 0x262c3cf814d0b32 0x29c14d82a70142) (w 0x5241db804907a6 0x7c3ce88b3108a 0x544040803f009a 0x2840e080568143))) (q (q (w 0x15e1da8081003e 0x136427d85c31275 0x2de431d826b055e 0x54401f82a70c6e) (w 0xecc02b83b505de 0xfe00f803f076a 0x24f4135862d0c75 0x8ac0b282af1312)) (q (w 0xe3c198832302a2 0xbbc1ef804d003e 0xfc0dc809d06ba 0x1f240e087a4807f) (w 0x13401f89bd1166 0x70406c403f803e 0x7c01f85b30af6 0xf3a00fc3b5009a)))))))) (q (q (q (q (q (q (q (w 0x36201fc04d076a 0xfc00c86250396 0xda00fc01f076a 0xee400f4037822e) (w 0x86410b84c4803f 0x13608d8c0e807f 0x56400f809b0031 0x6dc1de801f023e)) (q (w 0x15e0dc811b009a 0x2b143d68b3104d9 0x49c31784828103 0x62403680bf0182) (w 0x9c0a080511d32 0x6dc003801f16d2 0x20402b8033158a 0x46c02683bd077e))) (q (q (w 0x119406040278372 0x18410d40578192 0x27613185908103 0x1652050c5b70031) (w 0x101c16e40a78466 0x140ac85011902 0x73c3ca40ad8236 0x6c05680f90ea6)) (q (w 0x6dc013801f03ba 0xd9400280a10ba6 0x1341de83bf1662 0x111a056c1b90236) (w 0x5642808c810086 0x174c05680a7021e 0x6dc1df83bd0142 0x7c0dc8365009a)))) (q (q (q (w 0x2cc4013811b000a 0x56401a80188087 0x29c013801f021e 0x46c04b83bd036e) (w 0x10c14240358372 0x6e400f802703ba 0x16540ee4043806a 0x10c00f8027006a)) (q (w 0x101c4d540278372 0x1cc038806d0012 0x10e0dc8a5c806b 0x6e40218595122d) (w 0x13a021c027003e 0x6e4021804d8b2a 0x132021c027003e 0x136013801f0372))) (q (q (w 0x163c1318195006d 0x4ec07a8034806f 0x245c01983a30282 0x10c0268117006e) (w 0xd6013801f0372 0x6e401a859515c9 0x22ba01ac027003e 0xe2c42240379cd2)) (q (w 0x260414581028087 0x9fa04bc04f009b 0x7c0dc8917013a 0x27601a8429004e) (w 0xcc027828b1301 0x276013801f013a 0x286013801f0099 0x155c13182550f19))))) (q (q (q (q (w 0x4ec00380f50b22 0x2740dc80a1022e 0x6e4050811700a2 0x2512003c09d000e) (w 0x49c23c8a170c16 0x98414a82c108c6 0x1b402b83a30282 0x9ac14b8579158a)) (q (w 0x27408b813b01ea 0x245c01a8ae5009e 0x9c00381b9003e 0x25140b381a0800f) (w 0x6e40358c4502c2 0x9fa013c91715ca 0x289a01ac98105d6 0x25541e240518232))) (q (q (w 0xb840958121035a 0x16442ca85450aa6 0x45453a801b0372 0x7c53a80e909fe) (w 0x841c8815680af 0x1ce406d82190e56 0x15c0a2816b02b2 0x15e0288007003e)) (q (w 0x36c39583910041 0x5140b581590e72 0x5940288007003e 0xbac008409d80ae) (w 0x8740ea81d1197e 0x1c3958221043e 0x1084051401180a2 0x6dc02d85010b2a)))) (q (q (q (w 0x4842ca40a1822a 0x4405080f90147 0x28c3a940118372 0x2504050801b039e) (w 0x1c00f80110f2a 0x27458281b900a2 0x460dc8057097a 0x22ca028c1b90555)) (q (w 0x7c04b40578362 0x1ec4f98048812f 0x32c06182c105b6 0x27603580f3025a) (w 0xe406582610281 0x46008893c8143 0x7c17380970032 0x1e5c05d40978032))) (q (q (w 0x26c01787e703ce 0x13c4732846703b2 0x45400c8007003e 0x4400c8549012e) (w 0x155c30140118032 0x7c018893d1bae 0x10a04bc0110032 0x442a480970d2a)) (q (w 0x365a008c01f0032 0x63c01d84eb00b6 0xdfc19b822300ea 0x1c0dc816302ca) (w 0x7c48b8ae5009e 0x2940d040438022 0x6e40af806b00eb 0x3bc07340978022)))))) (q (q (q (q (q (w 0x1c0c7824b02b6 0x7c572804f0022 0xa5c2fa80368137 0x9ac16082d104b2) (w 0x2fc060847905ca 0x28e48b81b90186 0xdc135809d0141 0x16c305851b0c42)) (q (w 0x8403581b90146 0x3401c80a508a2 0x10c04b83ab0752 0x2b941dd8917009e) (w 0x4404d8287003e 0xdc0c280ca8147 0x18c28d846300f6 0x12405184410c16))) (q (q (w 0xa1c03581b90776 0x3401c815f0042 0x26c04b83ab0752 0x13c0088ae50086) (w 0x25c1c0801f122e 0x2b9404d89170086 0x114204bc011003e 0x13c04b80f5014a)) (q (w 0x2b9404d80110086 0x101401b4097803e 0x99403689f30552 0x6e4065846d0582) (w 0x1ec04a80490042 0x3401c845101ea 0x29437783ab0752 0x1ac0af804300c6)))) (q (q (q (w 0x13c0088ae50136 0x187407e801f122e 0x1ec04b89450e82 0x29437783ab11ca) (w 0x1ac0af804300c6 0x2b9400889170136 0xbb40654063803e 0x3401c806304d6)) (q (w 0x11441d583a901ea 0x13c0dc80a50dde 0x1ac008815f0086 0x7c48b8ae50136) (w 0x3cc1d4819a80c7 0xe3c21d86dc80f7 0x29415986ef011e 0xb04176821511ca))) (q (q (w 0x12400680391332 0x10c137827b0502 0x1ac03d8097128a 0x2b9404d815f122e) (w 0x6e4008801f009e 0xe422280c2812b 0x341d580748147 0x254031805b0146)) (q (w 0x57c035809700f6 0x440dc80430136 0x7c48b8ae5009e 0x16e139838c8087) (w 0x4fc0c7815f04f6 0x6e411480710756 0x2b940278011000e 0x18e021801f122e))))) (q (q (q (q (w 0x6e4008807b00b5 0x1c6176845280b7 0x2b744a2830d0871 0x29e416840758cc6) (w 0x1c410a804300ea 0x18c006804f0072 0x7c0dc8ae5122e 0x1a3c1f882390022)) (q (w 0x3d422840718086 0x2b9402784b70472 0x50c2a283a680eb 0x13c01c81b908a2) (w 0x27401b4095922e 0x8421084050142 0x1c404a80f500da 0x18c006805b071e))) (q (q (w 0x1ec48b80430016 0x440278ae502be 0x1bca04bc01f0372 0x25543a0841f0a8e) (w 0x10c33a8663004e 0x9e008801f042a 0xb441b485eb0d11 0x1b404b803d004e)) (q (w 0x1d404a80f5065e 0x245c02d838f00e2 0x1ec006800b0086 0x7c0278ae502be) (w 0x2e03181b90022 0xbb423c8a170429 0x26644a280c30582 0xe4005828700b2)))) (q (q (q (w 0x6e40af807b001a 0x245c572804f0022 0x3a005c063003e 0x444077807b070a) (w 0x6e4005818f02b6 0x2b940278011000e 0x2e031801f122e 0x1b4007830101e1)) (q (w 0x444077817f0072 0x1cc0c78b1d02b6 0x245c031800b00d6 0x7c0dc804f15ca) (w 0x144003c011000e 0x9fa005c01f0062 0x6e4003800b0202 0x1e00883bd003e))) (q (q (w 0x244a005c3b50905 0xde2007c019076a 0x8ec6ae833f05ee 0x7e35284ee8023) (w 0xc52013c2c90bf9 0x152c24080cf0e3e 0xe62d4828d089e 0x15aa01ec3611b25)) (q (w 0xada021c8431082 0x2112028c20d0416 0x42c0c940438086 0x2094416803880b3) (w 0xf9c15f872e8073 0x18e349887880b7 0x70a035c3c919c5 0x15341894071929e))))))) (q (q (q (q (q (q (w 0xca404f407388f6 0x1cc1aa86e700eb 0x2561b8832c80f7 0x22a04bcd4911b9) (w 0x15bc05786a3063e 0x12c02c82f28117 0x7cc0cf8373103e 0x49204dc853012a)) (q (w 0x69c6f082cd1a36 0x2104146409d890a 0x121404e804905ea 0x7cc422809b109e) (w 0x26e03e8095045e 0x26c41f86971a41 0x3a4247409b8bda 0x2b8c107806e813b))) (q (q (w 0x5e2050c22f0aa6 0x154c2ee8b61057a 0xe5c1c440a384ae 0x29e117836f0592) (w 0x8bc09980a30781 0x162c2c740a3814e 0x1d44090848f01d2 0x213c40f804b0ace)) (q (w 0xb5c050856d10a6 0x55c05380a300de 0x69c0f98151045e 0xf3a04dc5ed0136) (w 0x2b604d80a3839a 0x6e40d3859706f5 0x1a1431289bc815f 0xd42ab80af0392)))) (q (q (q (w 0x7cc0d3809b015a 0x155c0dc80a70322 0x69c04d80ad006a 0xd62f6804103e6) (w 0x15bc18c8515013d 0x121c009409b80e6 0x85c10c8208813f 0x2be01a8482815b)) (q (w 0x2ce105891f0fe9 0x2ee08581ab1111 0x2fe1878e8f042d 0x30657d85450c05) (w 0x6471a86a5091d 0x30e42988451082 0x334065c4cb0b05 0xe7411b85bb0dc2))) (q (q (w 0xcf419d80e90736 0x212c3eb884718da 0x55c2d1804b103e 0x33605781f30082) (w 0x334067c0fb09e1 0xcca066c1f30082 0x8dc0c1852b04f2 0xcf4074839d0d4a)) (q (w 0x42c56b801918da 0x12c06683730186 0x2bc429884b103e 0x28c025c5ed00fa) (w 0x18940cb81d68147 0x640d380a30062 0x12e02581c9038a 0x17b2051c5af10c1))))) (q (q (q (q (w 0x185c109404b8096 0x167402a89631616 0x1562ed80ab045e 0x2ae1a482d31805) (w 0x1b2057cae30a81 0x14c00740c38bc2 0x270c12b400f882a 0x8bc24140cd8b22)) (q (w 0x356007804102ae 0x282066c2070199 0x1dcc102859105c2 0x24c1be835305ae) (w 0x375c736822f014e 0xdcc08580190d2a 0x64c007804101aa 0x20400c400f816e))) (q (q (w 0x10407d810b06e6 0xadc1bb833e81ab 0x1b4002830681b7 0x36c1188b6102d2) (w 0x2c11780a702ae 0x8bc6eb40058092 0x2b44045400b82ae 0x211400583731082)) (q (w 0x23c002884710a6 0x16e40a383b70092 0x3540f98041001e 0x142ea8018800b) (w 0xb82002c193016e 0x312c07b400b840a 0x11bc064408b8bba 0x322c124803304ca)))) (q (q (q (w 0x2d840b489a30b8e 0xc3c40281408067 0xcfc19e82f70682 0x1b45b0803b0462) (w 0x3261178443087a 0x1b2045c22f0115 0x35611780a716ce 0x8bc08580c9015d)) (q (w 0x174c29c83888193 0x29c06489ed072e 0x8400387ff0372 0x21140fc81cb0ea2) (w 0x120c1178005034e 0x3260f9807d0082 0x210c02a86b110a5 0x324177893901aa))) (q (q (w 0x72c3a880410906 0xedc03e8005108a 0xb5c0508590800b 0x3c002405580de) (w 0x39b42d785d4800b 0x16a007c01d0922 0x17941ca405b8422 0x16602c83728193)) (q (w 0x16434d80cf1279 0x39dc11d80da80b3 0x1402f81a70922 0x33e00c80490d36) (w 0x38844d2808f01b5 0xdca06dc6a11bfe 0x1406d80cf001e 0x641db804900b2)))))) (q (q (q (q (q (w 0x13c449e400f879e 0x3ec08583730a92 0x1660078019103e 0xcfc13b800105fd) (w 0xd4436f86fb0e02 0xcf415b828f068e 0x12411d8de119e6 0x20fc02c8549076e)) (q (w 0x212c3eb8847034e 0x74429881f000a 0x375c2f9800f0032 0xbac49e400f8032) (w 0x33cc5f281b30ee6 0x20fc1db80490476 0x207c00c801d10a6 0x1a5400780051096))) (q (q (w 0xb6418840498032 0x34c59f856480b3 0x180c2b182990172 0x2cdc03283728173) (w 0xdcc7368e3d03ae 0x3c002800b0172 0x10400c801d0092 0x162418019127a)) (q (w 0x5404880030dd5 0x2e26382228007 0xee4007c0d90031 0x1cf44774005800a) (w 0x761568400802b 0x174a020c2ad1699 0xab46024049855a 0x2461568a0280cb)))) (q (q (q (w 0x53a05cc2ad0c21 0xab407b40cf855a 0x22e156808a81a7 0x16f206cc0070ffd) (w 0x1b206dc6ed183a 0x12c00740e18bca 0x12e406800f800a 0x17b2073cc411b15)) (q (w 0xe7405e40e9800a 0x123c60183570136 0xd3400787d7101a 0x642ea82bb01d2) (w 0x8ec1ba848e8137 0x64248809b101a 0x211204dc0e9001e 0x26e074809b1a62))) (q (q (w 0x79c3ec82d70e09 0xcf417b80fb0d2a 0x8ec0ac86f50672 0x124449e85b30c4a) (w 0x6d440680190a92 0xd340ec81e103be 0x26c0dc800f01d2 0x39b400c409b879e)) (q (w 0x13ca04dc09b017b 0x193404e40ef800a 0x1400c893d01de 0xfa204ec00f0136) (w 0x642488d8b1c7a 0x12e025809d01b2 0xb2c2ca849f0ebd 0x75c0e885b281e3))))) (q (q (q (q (w 0x24f407781ef0c9a 0x3c04e804b0032 0x3e05b80bd0136 0xf601e8bb71835) (w 0x91a00ac015119d 0x384345404b810a 0x141405a40858606 0xc0c30a80688137)) (q (w 0x2b7a04ec755010a 0x38619282c906d6 0x9ac03480c90c79 0x21940bb885480d3) (w 0xc4a064c86910b6 0x89c05c40ef864e 0x2e6117802500c2 0x3ce27a83f900c9))) (q (q (w 0x32207ac0fb0226 0x39c00c40c9800a 0x2e403c80c9069a 0xd404a8029101a) (w 0x21a2064c005001e 0x20340648853012e 0x3c04a80350052 0xc2412c4097800a)) (q (w 0x177416b8041044a 0x8bc05380d500de 0x1401a8029101a 0x2e412180788193) (w 0x1401a8029101a 0x2e402140d58192 0x1401a8029101a 0x25c06a8d310192)))) (q (q (q (w 0x17fa021c00f012a 0x20c45440d581de 0x25c064804301cf 0x1632021c00f012a) (w 0x102412083cd08fa 0x160c21e806d16c2 0xb5c0508a210092 0x14c05380c900de)) (q (w 0xa440680b90086 0x3c1178005006a 0x173c2ce4043812a 0x97402040498462) (w 0x106117842b0b3a 0x8fc4cf825b0425 0x28607a80978282 0x37c050824f0b39))) (q (q (w 0x6e411781df0a16 0x22ca050c04101b2 0xd3405088450bb2 0xa440680e90086) (w 0x3c04a8005006a 0x3240f94005817a 0x160078095000a 0x14c05380c900a9)) (q (w 0x10c0dc8007000a 0x1605b800f012a 0x120a007c60f0835 0xb2429f4005800a) (w 0x59440c858c806b 0x15603980748087 0x64a01cc3ff0071 0x1ce1da8005800a))))))))) (q (q (q (q (q (q (q (q (w 0x1203ac1bf0009 0x92c002409584fa 0x29e0b880048143 0x1205bc1630009) (w 0x1f413b40b9871a 0x3264518004817b 0x1206fc3bd0009 0xeac00240e9870e)) (q (w 0x3d603e893e81df 0x1207bcb170009 0x32bc00240f9891a 0x40603e8d0e81fb) (w 0x12087c6bd0009 0x387c00241119956 0x45603e86e08227 0x1208ccd730009))) (q (q (w 0x1834002411b8656 0xb60168004823f 0x1203ec07d02e9 0x5bc002407f80fe) (w 0x11ac576803e800b 0x199201fc16501ba 0x1f143e684af0a16 0xf5474740dd8f92)) (q (w 0x133c0b2803f0ce6 0x2ec469412588d6 0x1744a7850b0f9a 0xe7c2ff40bb80f2) (w 0x21543a18860824f 0x22a2095c8691042 0x154c01a412d8d26 0x8c0938790806b)))) (q (q (q (w 0x1a444e041279042 0x594533893a825f 0x3ec27880888267 0x1654098829c826f) (w 0x13c410481330332 0x2a6a021c04302ca 0x2c1401880cd0572 0x1c441440cd8372)) (q (w 0x4c62e6807880e3 0x2222099c90b0191 0x4ce0998cd319e6 0x40614888f30201) (w 0x1f614988f300f9 0x3662008c01109ed 0xb34055891f0202 0x83405987da8157))) (q (q (w 0x35628280d48167 0x10bc2a281110f21 0x20942d38afb0a9e 0x1ec5928c6c8203) (w 0x1ee02a82c3058e 0x16ac2d6819d1181 0x1e2417587668223 0x25407780b88273)) (q (w 0x24604880c88173 0x2192077c3ff0021 0x215443087530ae2 0x18408f811c8277) (w 0x8bc079411d845e 0x3ce03c81510192 0x218208ec0250239 0x1dd43da8821063a))))) (q (q (q (q (w 0x1dd429282a4827b 0x1ec601413f90b6 0x22143c288c10fea 0x5320a0cc411166) (w 0x9bc148831b001e 0x33cc15985ff0416 0xb342dc8151011e 0xd2c412400f8192)) (q (w 0x3c5b141438eee 0x32409f81410286 0x54408e80790052 0x32433a801d009e) (w 0x50409f414582a2 0x21a209fc04f00f2 0x5060a8882105e6 0xfb400485df0991))) (q (q (w 0x8bc08c837d0296 0x3cc09f80098d82 0x3240a281a90a62 0x47404480790052) (w 0x17840b6413f82a2 0x9c58580d30056 0x14c0a2c22f0192 0x24c41a414982a2)) (q (w 0x51c60182cd11ba 0x50409481510192 0x4a60a880290192 0x2dc2ab836f0321) (w 0x8bc0dc80310206 0x3aa081c15100a6 0x1b42ef83d900ea 0x4645b3808b0992)))) (q (q (q (w 0x5240d481030252 0x474044813f00a6 0x1d60a880c9045e 0x32403a8c410279) (w 0x40e0a88005009e 0x39cc2af80b706fd 0x21543ba8aa70a8a 0x54400287b510b6)) (q (w 0x1c9406081ae823b 0xb340a880c919e6 0x54400280190192 0xd2c3d840c18286) (w 0x474060813f8ed6 0x30602780750206 0xadc14786e700a9 0xd3c1a2823b14ae))) (q (q (w 0x1dd45ef8861027a 0x217442d882110aa 0x1ea02ac04f0fb6 0x6bc11d87811172) (w 0x1dc2081cc03067a 0x40c416882b00f6 0x1460478c0300a2 0x3fc00c84f1092d)) (q (w 0x1aea07fc0fb02a2 0x54407f805f0106 0x1d3a041c0c900a2 0x32416082cb00d2) (w 0x209466189b880d3 0x20e06480830eee 0x3243e087ab00f5 0x1dac3dc87bf1806)))))) (q (q (q (q (q (w 0x34a4036407b8106 0x59415b8a6704de 0xd2c3c084970476 0x20e1a081510192) (w 0x51c041805f0d65 0x3240478a7f02a2 0x1ec0a1861f027e 0x15402781510182)) (q (w 0x29da03dc0c900ea 0x1ddc5028c6d0d56 0x146064805110f6 0x1443d889e30f89) (w 0x3bc3c040518192 0x20c2041c0c90696 0x20c415877106da 0x2240288143027e))) (q (q (w 0x13c02a807b00f2 0x2f2027c0750192 0xcfc37e81150002 0x295c15b828f0de2) (w 0xd3c00b83450476 0x1dd45ef8861027a 0x1ed43ed885d1042 0x1e42000c0c902a2)) (q (w 0x3c2028c023131e 0x8ec1ee870d03fa 0x31b4028833d0706 0x14662085231806) (w 0x5c66b805f0cb5 0x40a880c900a2 0x1462f98075009e 0x3ec04484f10c0d)))) (q (q (q (w 0x1ec43e2823b067a 0x1d4064815100a2 0x20c00d877880a3 0x127c511401b8696) (w 0x20a441a8d6900d2 0x49c34982cd0596 0x29fc06481470036 0x5c09b865a8037)) (q (w 0x1440a181510036 0x13c2f980750002 0x17cc0008051027e 0x13c026804f00ea) (w 0x5e043805a8003 0x400dc1e510c5 0x26417b83a0809b 0x13e0a384d50302))) (q (q (w 0x402780b11409 0x37c00081db009a 0xfac2f184c88003 0x3e404a869903ee) (w 0x54402c404d845e 0x1a2c19280c2809f 0x1e42028c1510d0e 0x15641a80231802)) (q (w 0x115202cc2711565 0x23c1c940758126 0x3243e28881115e 0x20e07780c880f7) (w 0x512000c0730001 0x3f4050408982a2 0x8bc0b28209004a 0x142c704409382a2))))) (q (q (q (q (w 0x254c34b8ad115f6 0xf6204cc1290df2 0x15d205ec36f01d2 0x20843c8882b129e) (w 0x54401480990216 0x1b204cc09300f2 0x2f40648b670116 0xa8a045c151045e)) (q (w 0x8c4402809703ea 0x110c21e806d16c2 0x26403780b7015e 0x22405e808b0082) (w 0x40a880c9045e 0x151457d87e08133 0x1430180fd01c6 0x132c0b284f10016))) (q (q (w 0x22ca057c1510002 0x216c0d787171812 0xf9c1a18b928183 0x230400a8ce3056a) (w 0x219438c87f50706 0x12b41c940158f92 0x3245ef88550262 0xc2c3548d9881c7)) (q (w 0x314c1a0868b0b9e 0x32400c80e3059a 0xc7c57d40e98132 0xfec6ae83e70e5a) (w 0x3a43e087c50f72 0x3240a885f30182 0x3a604c80af00f2 0x2c8c68280171ab9)))) (q (q (q (w 0x41c08687bf0f72 0x544074810b0eae 0x1e404c80c90be6 0x54400a4017815e) (w 0x156c03f40158192 0x17cc00b801480ff 0x5e04c80af00f2 0x20ac41a8c690201)) (q (w 0x2b200bc0c9002e 0x132c0b2800b01fa 0x42056c1510002 0x32442a88611852) (w 0x3544c740118216 0x1e84386854f09ae 0xfec09a80831172 0x34a2057c10b0192))) (q (q (w 0x27404282ed052a 0x148463687550682 0x3240a880af1ab2 0x1c8a04ec0ad00f2) (w 0x338c11d83dd021e 0x2141a083690a46 0x40a880c900fe 0xa22057c0ad00f2)) (q (w 0x13d4484870f0832 0xe7c1ff824d01da 0x1fa43ce88af10f6 0x44057809d1156) (w 0x409180c90216 0x27605680790cea 0x17fc16082df13e9 0x4315839f0a9e))))))) (q (q (q (q (q (q (w 0x121c1ac40af82a2 0x43c2c48a6b0e92 0x2141b48c1b0172 0x2bc3c580b700fe) (w 0x2743da87bf0f72 0x5c00081510c56 0x12a04ec0990192 0x17fa025c151064a)) (q (w 0x12e1cf804b00d2 0x43c2c4809f0e9d 0x2141b48bc30172 0x12c3c880b700fe) (w 0x20944188c6907fe 0x18ac04e88211056 0x32400b80ad00f2 0x5e04c800102a2))) (q (q (w 0x166408b89cd0a05 0x3f403d803f0b06 0x5440b28005005e 0x26406480170002) (w 0x1a5c1a68d90807f 0x30407182cd18a6 0x3743df404b8192 0xfc03c80150096)) (q (w 0xfe00b80990be6 0x20c46348acf0561 0xfc415805f104a 0xfe04c81510192) (w 0x32a025c95319c5 0x5440b2802f01fa 0x28c434405f8002 0x804632406990aa)))) (q (q (q (w 0x142c2478dad18a6 0x4d41fd88d3069a 0x26c27a407b8216 0x8ec1ff8d7b067a) (w 0x12b4009847b00f6 0x42c064808f0176 0x7c636401380f2 0x1a400986971112)) (q (w 0x1e408580190c46 0x26400b803f00be 0x4c4a9835e8027 0x17c03c80c90216) (w 0x942009c099002e 0x1efc3e68019003e 0x17c03c8013095e 0xe44184013802e))) (q (q (w 0x4c415894f104a 0x149c0a8805f00f2 0x175a009c0170132 0x17fc1598d050522) (w 0x12141fd80c7026a 0xd0c166810b011e 0x2c9419a85a8802f 0x1f7c2458d990d56)) (q (w 0x314c1a4801710fa 0x440608019059a 0x19d406485f3002a 0x24079401780f2) (w 0x44a004c07902a2 0x1104015401f8886 0x47c5c2806d1206 0x8bc00083e5004a))))) (q (q (q (q (w 0x30c069402b82a2 0x3240268b0b1416 0x8bc12383250056 0x17fa015c01302a2) (w 0xb340a38afb0d56 0xe403180188073 0x544002855f0192 0xfe38d89bc8073)) (q (w 0x181c0a880050072 0xe400b865a8073 0x5e01580130c0e 0x8bc012811f1205) (w 0x2cc055402b82a2 0xb3462981110686 0x32438d87251b5e 0xe741ad40398c32))) (q (q (w 0x17fc60182350736 0x409180c9056a 0x1a6009855e809b 0x44c1fc855d00c5) (w 0x9401580650032 0xae0a8822f0192 0x32403dc90b0259 0x4c00b80690bf2)) (q (w 0x544014802b00e2 0x4a2034c013002e 0x1a441a86f90216 0x5c009802b00f2) (w 0x4ca015c1510052 0xe42af4069859a 0x5c01581ff0cb6 0x5e00985f30192)))) (q (q (q (w 0x760a8801d0191 0x182c6f7842f0bf5 0x2f5c04a86170d5a 0x18c34980c9011e) (w 0x7430f85110e36 0x640a880010c56 0x2d2015c013002e 0x13d42df844d09a6)) (q (w 0xcf46758d0501da 0x37c4031808f07fe 0x1e408580190e4a 0x7406486230056) (w 0x4c32d8013002e 0x1672015c0130c0e 0x3417b85df17fe 0x160c27c814b061e))) (q (q (w 0x9408f80fb00ca 0x8bc08c80c900c2 0x142c004400d82a2 0x5c009871b025a) (w 0x312004c0790056 0x1e40858009028e 0xac00b8013001a 0x1702004c0130cb6)) (q (w 0xfe42c1804500b6 0x17cc0368501158a 0x360a880010c36 0x185431c85cf0505) (w 0x37c41768151001a 0x186c1358109020a 0x37bc0a8833d01f6 0x324392834d0806)))))) (q (q (q (q (q (w 0x32430a863e804b 0x9ac01285ef001a 0x3ec08281090c36 0x100c047833d1bde) (w 0xbc3928df100c6 0x39c1a6800102a2 0x20a2006c6190192 0x16bc03140258aa2)) (q (w 0x6438d812d1be2 0x9400680790216 0x2400b80130abe 0x2600986070056) (w 0x2b403c80111041 0x1072006c0090292 0xbac06481871262 0xa8c06440118002))) (q (q (w 0x4e004800105d6 0xd041378d290109 0x4c5358ce3056e 0x54406480110476) (w 0x2400082eb0292 0x29ec165804c8023 0x1f4c41688310e9e 0x19d4064800d0022)) (q (w 0x2400082eb0292 0x1282006c0ad00f2 0xb346648def0406 0x1c940a883f51b5e) (w 0x460a480c90002 0x20a009c149009d 0x1e403180178216 0x5246f880110026)))) (q (q (q (w 0x3400c86cd0d66 0x1a400a400d8012 0x12425f40118192 0x3243a98a0f019e) (w 0x4175886502a2 0x22c0648bdf10aa 0x3c37c40138012 0x42c094834d0d2e)) (q (w 0x22c0098055001a 0x24064809300f2 0xb140688114801f 0x295c19f8253068e) (w 0x4c43a9810b19c6 0x2f7c02f82eb00f2 0x1f6c004800102a2 0x8ec006886910ba))) (q (q (w 0x324410800f10c2 0xad416581388027 0x29ac20e823b0cda 0x48c008827905d6) (w 0x1d3a008c0c90002 0x1e441cf82eb0a42 0x406480110046 0x3c009805f00f2)) (q (w 0x3e00680090be6 0x1ec00240118abe 0x324052817d140a 0x19b4096400582a2) (w 0x1403c80190e4a 0x54400780530192 0x196c008800d0012 0x9e43c54005801e))))) (q (q (q (q (w 0x15c42ff87c9073e 0x1d2416580010f72 0x2b417580790192 0x54401487c50002) (w 0x181c00287b50012 0x2242af4005800a 0x1bc40280968013 0x2dc00f80bd0066)) (q (w 0x324020822f0002 0x1ac43a0400d82a2 0x1c0dc800d001f 0x2416889170062) (w 0x3a008c85b000a 0x2416880110116 0x396a004c85b000a 0x36406488e517be))) (q (q (w 0x14004803710b6 0x14443158c1e801f 0x15c087800102a2 0x1448b8031001e) (w 0x1409580d8801f 0x2642d8009001e 0x73414b8089007d 0x3e00e80050012)) (q (w 0x6e402b800d007d 0x3c00389170062 0x360028009039a 0x34045871b0031) (w 0x360028009039a 0xb3406487170569 0x3400481cd035e 0x22b2007c0c9000a)))) (q (q (q (w 0x40a885110c56 0xc40078057021e 0x1400481cd122e 0x73400681af0096) (w 0x36401080c90012 0x358460d4009800a 0x2e4036803b18ce 0x403f80b701c2)) (q (w 0xbdc05c8dbd02a2 0x1f1411d8001067e 0x54401480b70192 0x41c02d8d5c801b) (w 0x3414043808d001a 0x3640dc85f31646 0x32401080290f8a 0x360a880050062))) (q (q (w 0x43c288862b1835 0xc400088e5001a 0x1efc002891702a2 0x41c02d400d8012) (w 0x3240418d5d011a 0x1f4182400f82a2 0x461a48343078e 0x4419e81070005)) (q (w 0x247c4f98047001e 0x32411d80d9059a 0x20c07d803c8007 0x54401487c50002) (w 0xc3e487b9021e 0x17cc00687310876 0x245c05480310372 0x1eac00280d90042)))))))) (q (q (q (q (q (w 0xa43e287b50f82 0x8b2001c1510012 0x357433084ad0b32 0x5440648c6500ba) (w 0x1ed4472833905ee 0x54401487c50476 0x142c25780c90042 0x1406c800305a2)) (q (w 0x99a001c0090f7e 0x4ec23c823d1a0a 0xaac2ca8abf14d2 0x3640dc80c90292) (w 0xc4000800304f2 0x34140724009800a 0x4841e68abf14d2 0x1dc213842108f2))) (q (q (w 0x2dc03f803500da 0xc06c81b90192 0x360a880050062 0x8ec2e880db03c5) (w 0x2194430886900ce 0x409181510192 0x14c6f88018801f 0x460a88003001a)) (q (w 0x364047806b13e5 0x65c55f40138476 0x32400780110026 0x9e4004800d00a6) (w 0x84001857f0002 0x140a8803102f6 0x8ec287400d8be6 0x2400680290f8a)))) (q (q (q (w 0xc4010800304f2 0x5440648005000e 0x1a4440740038002 0x1642d800310c6) (w 0x106a003c15100b1 0xb342ff839d0d52 0x300c1a186910fe2 0x16e433a8dab059a)) (q (w 0x2812004ca050192 0x2404880070302 0x3dc22d8568800f 0x2c10480a1017e) (w 0x9c00084cb02ca 0x1a44055400982a2 0x31041a181110166 0x32406b8dab0476))) (q (q (w 0x2c9a005c0070032 0x3d4321892709c2 0x132c0b284310012 0x260a885a30a4e) (w 0x6406b80170161 0x1c005800900f2 0x62002c003000a 0xc002800789aa)) (q (w 0x2812004c55f000b 0x1400480031a4a 0x2600181e8800b 0x16001800503b5) (w 0x2e22a890b1b55 0x171c1fc855d1931 0xbdc19f82310b96 0x146405880a709c2))))) (q (q (q (q (w 0x32404080fb022e 0xb40c081510002 0x1e40978ad6801b 0x18640c082f7001a) (w 0xc0038003000a 0x346928618801b 0x4bc4e7400d8006 0x6c502810b0302)) (q (w 0x5440928079000e 0x1400680030b46 0xc0ed40058012 0xc2964005800a) (w 0xc0ed8619000a 0x1e3488862800b 0x1a1c02882fb11d1 0x12c45078c030682))) (q (q (w 0x3245c282eb01d6 0x25da004c1510002 0x31b400582790d22 0x40648009025e) (w 0x34940c0811b000a 0x26001800709aa 0x5442d180431a49 0x60417b80050aee)) (q (w 0x135400480d70476 0x1e2005c0c90006 0x2c22a81250cda 0x242d180d70476) (w 0x32469284d5000e 0xc6ee800302a2 0x97c00c40078c32 0x40188279019a)))) (q (q (w 0x60a88007000a 0x640a8812f00e9 0x400180070042 0x1c01080d90216) (w 0x35c17b8a608003 0x42c00180c90302 0x400380d90042 0x37c00181db0032)) (w 0xe6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h59 h62 h91 h95 h97 h103 h108 h126 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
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
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4017 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,Z820,Z1764,(R (R Z2726 u55 55) u181 181)⟩,⟨⟨Z310,(R Z4108 u103 103),Z310,Z310⟩,Z1063,Z2016,Z3112⟩,⟨Z519,Z1267,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3553⟩,⟨(R Z694 u142 142),(R u95 Z1474 95),Z2448,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4035 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z903 82),(R u98 Z1826 98),(R Z2805 u126 126)⟩,⟨⟨(R Z349 u103 103),Z4127,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1113 82),(R Z2058 u103 103),(R u63 Z3140 63)⟩,⟨(R Z564 u91 91),(R u82 Z1316 82),Z2244,Z3703⟩,⟨Z721,(R u62 Z1519 62),Z2525,Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,Z953,Z1888,Z2912⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,Z1182,Z2094,(R u63 Z3235 63)⟩,⟨(R Z616 u108 108),Z1394,(R (R Z2326 u111 111) u125 125),Z3866⟩,⟨Z781,(R u95 (R Z1600 u91 91) 95),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3973⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4073,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1007 82),(R u98 Z1942 98),Z2965⟩,⟨(R u65 Z449 65),Z1215,(R u98 Z2151 98),Z3324⟩,⟨Z653,Z1436,(R Z2376 u126 126),Z3913⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),Z2681,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z824,Z1782,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z317,(R Z4112 u103 103),Z317,Z317⟩,Z1070,Z2021,(R (R Z3121 u108 108) u123 123)⟩,⟨Z529,(R Z1282 u91 91),Z2228,Z3632⟩,⟨Z702,(R u95 Z1487 95),(R Z2460 u176 176),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),(R u98 Z1838 98),(R (R Z2883 u55 55) u184 184)⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,(R u82 Z1121 82),(R Z2062 u103 103),(R u62 Z3186 62)⟩,⟨(R Z588 u140 140),(R u82 Z1325 82),Z2293,Z3756⟩,⟨Z751,Z1532,(R u34 (R u18 Z2551 18) 34),Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z969 u91 91),(R (R Z1901 u97 97) u103 103),(R (R Z2934 u59 59) u185 185)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1188,Z2106,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z621,Z1399,(R u62 Z2339 62),Z3897⟩,⟨Z785,Z1623,(R Z2644 u123 123),Z3977⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4077,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1011 82),(R u98 Z1949 98),Z2995⟩,⟨Z460,Z1225,(R u98 Z2163 98),Z3375⟩,⟨Z658,Z1440,(R Z2381 u126 126),Z3918⟩,⟨Z807,(R u34 (R Z1729 u2 2) 34),Z2692,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4026,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1795 u97 97) u103 103),(R u62 Z2755 62)⟩,⟨⟨Z322,Z4117,Z322,Z322⟩,(R u18 Z1081 18),Z2032,(R u63 (R u62 Z3126 62) 63)⟩,⟨Z542,(R Z1287 u91 91),Z2232,Z3639⟩,⟨Z713,Z1503,(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z159,(R Z4044 u91 91),Z159,Z159⟩,Z917,Z1854,Z2901⟩,⟨⟨(R Z377 u136 136),Z4136,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2070,(R u62 Z3193 62)⟩,⟨Z597,(R u82 Z1332 82),(R Z2302 u173 173),Z3794⟩,⟨(R u95 Z762 95),(R Z1548 u126 126),(R u98 (R u82 Z2577 82) 98),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),(R u34 Z1916 34),Z2947⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1197,Z2117,(R u63 Z3270 63)⟩,⟨Z632,Z1403,(R u62 Z2348 62),Z3902⟩,⟨Z789,(R (R Z1631 u31 31) u160 160),Z2652,Z3982⟩⟩,⟨⟨⟨Z287,Z4095,Z287,Z287⟩,Z1025,(R (R Z1979 u55 55) u167 167),(R Z3016 u126 126)⟩,⟨Z489,Z1229,(R (R Z2191 u59 59) u171 171),Z3489⟩,⟨Z664,Z1447,(R u63 Z2392 63),(R Z3923 u91 91)⟩,⟨Z812,(R u98 Z1739 98),Z2699,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2789⟩,⟨⟨Z332,Z4121,Z332,Z332⟩,(R u82 Z1103 82),Z2054,(R u63 Z3136 63)⟩,⟨Z551,(R u18 Z1297 18),Z2239,Z3689⟩,⟨Z717,(R u62 Z1510 62),Z2488,Z3950⟩⟩,⟨⟨⟨Z184,(R Z4048 u91 91),Z184,Z184⟩,Z934,Z1875,(R Z2908 u119 119)⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,Z1156,Z2088,(R (R u62 Z3201 62) u190 190)⟩,⟨Z612,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2320,Z3847⟩,⟨Z777,(R u127 (R u95 Z1589 95) 127),Z2594,(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4069,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1210,(R u34 Z2131 34),(R u63 Z3274 63)⟩,⟨Z648,Z1413,Z2362,Z3908⟩,⟨Z793,(R u95 Z1638 95),Z2673,Z3986⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4104 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1053,Z2011,(R (R Z3092 u59 59) u188 188)⟩,⟨(R Z510 u66 66),Z1236,Z2211,Z3496⟩,⟨Z670,(R (R Z1469 u31 31) u157 157),(R u63 Z2399 63),Z3929⟩,⟨Z816,Z1746,Z2710,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4018,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,Z1765,Z2732⟩,⟨⟨Z314,(R Z4109 u103 103),Z314,Z314⟩,Z1064,Z2018,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z522,Z1268,(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨(R Z695 u142 142),(R u95 Z1475 95),(R Z2456 u176 176),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z906 82),(R u98 Z1828 98),Z2859⟩,⟨⟨(R Z350 u103 103),Z4128,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u82 Z1115 82),(R Z2059 u103 103),(R u62 Z3183 62)⟩,⟨Z565,(R u82 Z1319 82),Z2247,Z3704⟩,⟨Z722,(R u62 Z1520 62),(R Z2537 u97 97),Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4055,(R Z191 u66 66),(R Z191 u66 66)⟩,Z962,Z1898,Z2919⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,Z1184,Z2096,(R u63 Z3239 63)⟩,⟨(R Z617 u108 108),Z1395,(R (R Z2328 u111 111) u125 125),Z3868⟩,⟨Z782,Z1606,Z2623,Z3974⟩⟩,⟨⟨⟨Z244,Z4074,Z244,Z244⟩,(R u82 Z1008 82),(R u98 Z1943 98),(R u62 Z2966 62)⟩,⟨(R u65 Z450 65),Z1222,(R u98 Z2152 98),Z3325⟩,⟨Z654,Z1437,(R Z2378 u126 126),Z3914⟩,⟨Z803,(R u34 (R u1 Z1666 1) 34),Z2682,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),Z1792,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z318,Z4114,Z318,Z318⟩,Z1071,Z2025,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z531,(R Z1283 u91 91),Z2229,Z3633⟩,⟨Z703,Z1490,Z2476,Z3940⟩⟩,⟨⟨⟨Z139,(R Z4041 u91 91),Z139,Z139⟩,(R u82 Z912 82),(R u98 Z1841 98),(R (R Z2884 u55 55) u184 184)⟩,⟨⟨Z366,Z4133,Z366,Z366⟩,Z1126,Z2063,(R u62 Z3187 62)⟩,⟨(R Z590 u140 140),(R u82 Z1328 82),(R Z2297 u173 173),Z3765⟩,⟨(R u95 Z753 95),Z1534,(R u34 (R u18 Z2557 18) 34),Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,Z1905,(R (R Z2935 u59 59) u185 185)⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,Z1190,Z2109,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z622,Z1400,(R u62 Z2341 62),Z3899⟩,⟨Z786,(R (R Z1628 u31 31) u160 160),(R (R Z2645 u119 119) u123 123),Z3978⟩⟩,⟨⟨⟨Z275,(R Z4079 u103 103),Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1950 98),Z3001⟩,⟨Z471,Z1226,(R Z2166 u108 108),Z3384⟩,⟨Z659,(R Z1441 u91 91),(R u63 Z2385 63),Z3919⟩,⟨Z808,(R u98 Z1735 98),Z2693,Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u82 (R u65 Z859 65) 82),Z1799,(R u62 Z2767 62)⟩,⟨⟨Z328,Z4118,Z328,Z328⟩,(R u18 Z1083 18),Z2051,(R u63 (R u62 Z3127 62) 63)⟩,⟨Z543,Z1288,Z2233,Z3641⟩,⟨Z714,(R u62 Z1504 62),(R (R Z2485 u111 111) u128 128),Z3945⟩⟩,⟨⟨⟨Z172,(R Z4045 u91 91),Z172,Z172⟩,Z922,Z1866,Z2904⟩,⟨⟨Z380,Z4137,Z380,Z380⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2076,(R (R u62 Z3198 62) u190 190)⟩,⟨Z599,(R u82 Z1334 82),Z2307,Z3799⟩,⟨(R u95 Z764 95),(R Z1551 u126 126),(R u98 (R u82 Z2583 82) 98),Z3965⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),(R u34 Z1917 34),Z2948⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨Z634,Z1404,Z2356,Z3903⟩,⟨Z790,(R u95 Z1633 95),Z2653,(R Z3983 u91 91)⟩⟩,⟨⟨⟨Z288,Z4097,Z288,Z288⟩,Z1037,(R (R Z1982 u55 55) u167 167),(R Z3017 u126 126)⟩,⟨Z497,Z1230,(R (R Z2193 u59 59) u171 171),Z3491⟩,⟨Z665,Z1452,(R u63 Z2394 63),Z3924⟩,⟨Z813,(R u98 Z1740 98),Z2700,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2795⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,(R u82 Z1107 82),Z2055,(R u63 Z3137 63)⟩,⟨Z556,(R u18 Z1299 18),Z2240,Z3690⟩,⟨Z718,(R u62 Z1513 62),Z2499,Z3951⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,Z935,Z1877,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z389,Z4142,Z389,Z389⟩,(R u95 Z1157 95),Z2089,(R (R u62 Z3202 62) u190 190)⟩,⟨(R Z613 u108 108),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3848⟩,⟨Z778,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3970⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1211,(R u34 Z2132 34),Z3317⟩,⟨Z650,Z1418,Z2364,Z3909⟩,⟨Z794,(R u95 Z1640 95),Z2678,Z3987⟩⟩,⟨⟨⟨Z300,(R Z4105 u103 103),Z300,Z300⟩,Z1057,Z2013,(R (R Z3093 u59 59) u188 188)⟩,⟨Z512,Z1247,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3517⟩,⟨Z671,(R (R Z1470 u31 31) u157 157),(R u63 Z2401 63),Z3930⟩,⟨Z817,Z1751,(R (R Z2721 u55 55) u181 181),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,Z822,Z1780,Z2736⟩,⟨⟨Z315,(R Z4110 u103 103),Z315,Z315⟩,Z1065,Z2019,(R (R Z3119 u123 123) u128 128)⟩,⟨Z524,Z1271,Z2224,Z3582⟩,⟨Z698,(R u95 Z1484 95),(R Z2458 u176 176),Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4038 u91 91) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z907 82),(R u98 Z1829 98),(R (R Z2880 u55 55) u184 184)⟩,⟨⟨(R Z351 u103 103),Z4129,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1119 82),(R Z2060 u103 103),(R u62 Z3184 62)⟩,⟨(R Z586 u140 140),(R u82 Z1322 82),Z2249,Z3729⟩,⟨Z723,Z1528,(R Z2538 u97 97),Z3957⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,(R Z964 u91 91),(R (R Z1899 u97 97) u103 103),Z2932⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,Z1185,Z2102,(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u191 191)⟩,⟨Z618,Z1397,Z2329,Z3895⟩,⟨Z783,Z1617,(R (R Z2641 u119 119) u123 123),Z3975⟩⟩,⟨⟨⟨Z249,Z4075,Z249,Z249⟩,(R u82 Z1009 82),(R u98 Z1944 98),Z2989⟩,⟨(R u65 Z452 65),Z1223,(R u98 Z2160 98),Z3327⟩,⟨Z656,Z1438,(R Z2379 u126 126),Z3915⟩,⟨Z804,(R u34 (R u1 Z1668 1) 34),Z2690,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4024,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1793 u97 97) u103 103),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z319,Z4115,Z319,Z319⟩,Z1072,Z2028,(R (R Z3123 u108 108) u128 128)⟩,⟨Z532,(R Z1285 u91 91),Z2230,Z3635⟩,⟨Z704,(R Z1498 u125 125),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3942⟩⟩,⟨⟨⟨Z146,(R Z4042 u91 91),Z146,Z146⟩,(R u82 Z914 82),(R Z1850 u108 108),Z2897⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,Z1129,Z2064,(R u62 Z3190 62)⟩,⟨Z593,(R u82 Z1329 82),(R Z2299 u173 173),Z3773⟩,⟨(R u95 Z756 95),Z1538,(R u34 (R u18 Z2560 18) 34),Z3962⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),(R u34 Z1906 34),(R (R Z2938 u59 59) u185 185)⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,Z1191,(R Z2112 u97 97),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z628,Z1401,(R u62 Z2343 62),Z3900⟩,⟨Z787,(R (R Z1629 u31 31) u160 160),(R (R Z2646 u119 119) u123 123),Z3979⟩⟩,⟨⟨⟨Z281,Z4081,Z281,Z281⟩,Z1021,Z1955,Z3007⟩,⟨Z472,Z1227,Z2170,Z3469⟩,⟨Z660,(R Z1442 u91 91),(R u63 Z2388 63),Z3921⟩,⟨Z809,(R u98 Z1736 98),Z2696,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z2782⟩,⟨⟨Z329,Z4119,Z329,Z329⟩,(R u18 Z1087 18),Z2052,(R u63 (R u62 Z3128 62) 63)⟩,⟨Z545,(R u18 Z1290 18),Z2235,Z3661⟩,⟨Z715,(R u62 Z1507 62),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3946⟩⟩,⟨⟨⟨Z175,(R Z4046 u91 91),Z175,Z175⟩,Z924,Z1867,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z382,Z4138,Z382,Z382⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2077,(R (R u62 Z3199 62) u190 190)⟩,⟨Z603,Z1337,Z2309,Z3800⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1583 95) 127),(R u98 (R u82 Z2586 82) 98),Z3966⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4067 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),(R u34 Z1918 34),Z2958⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨Z645,Z1406,Z2357,(R Z3906 u103 103)⟩,⟨Z791,(R u95 Z1635 95),Z2670,(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z293,Z4099,Z293,Z293⟩,Z1038,(R (R Z1983 u55 55) u167 167),Z3071⟩,⟨Z498,Z1231,(R (R Z2195 u59 59) u171 171),Z3493⟩,⟨Z667,Z1454,(R u63 Z2396 63),Z3925⟩,⟨Z814,(R u98 Z1742 98),Z2706,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),(R u34 Z1812 34),(R Z2801 u126 126)⟩,⟨⟨Z340,Z4124,Z340,Z340⟩,(R u82 Z1108 82),Z2056,(R u63 Z3138 63)⟩,⟨(R Z559 u91 91),(R u18 Z1302 18),Z2241,Z3691⟩,⟨Z719,(R u62 Z1515 62),Z2512,Z3952⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,Z949,Z1886,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z391,Z4143,Z391,Z391⟩,(R u95 Z1160 95),Z2091,(R (R u62 Z3203 62) u190 190)⟩,⟨(R Z614 u108 108),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2324 u111 111),Z3849⟩,⟨Z779,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3971⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4071,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R u34 Z2134 34),Z3318⟩,⟨Z651,Z1432,Z2368,Z3911⟩,⟨Z795,Z1649,Z2679,Z3988⟩⟩,⟨⟨⟨Z308,(R Z4106 u103 103),Z308,Z308⟩,Z1058,Z2014,(R (R Z3094 u59 59) u188 188)⟩,⟨Z517,Z1248,(R (R Z2218 u108 108) u111 111),Z3521⟩,⟨(R Z692 u142 142),(R (R Z1471 u31 31) u157 157),(R u63 Z2402 63),Z3931⟩,⟨Z818,Z1752,(R (R Z2722 u55 55) u181 181),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,Z1781,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z316,(R Z4111 u103 103),Z316,Z316⟩,Z1069,Z2020,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z528,Z1280,Z2227,Z3613⟩,⟨Z701,(R u95 Z1485 95),(R Z2459 u176 176),Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4039 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z909 82),(R u98 Z1837 98),(R (R Z2881 u55 55) u184 184)⟩,⟨⟨(R Z352 u103 103),Z4130,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1120 82),(R Z2061 u103 103),(R u62 Z3185 62)⟩,⟨(R Z587 u140 140),(R u82 Z1323 82),Z2276,Z3730⟩,⟨Z724,Z1529,(R Z2539 u97 97),Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z965 u91 91),(R (R Z1900 u97 97) u103 103),(R (R Z2933 u59 59) u185 185)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1187,Z2103,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z620,Z1398,(R u62 Z2332 62),Z3896⟩,⟨Z784,Z1618,(R (R Z2642 u119 119) u123 123),Z3976⟩⟩,⟨⟨⟨Z261,Z4076,Z261,Z261⟩,(R u82 Z1010 82),(R u98 Z1948 98),Z2994⟩,⟨Z455,Z1224,(R u98 Z2161 98),Z3328⟩,⟨Z657,Z1439,(R Z2380 u126 126),Z3916⟩,⟨Z805,(R u34 (R u1 Z1669 1) 34),Z2691,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1794 u97 97) u103 103),Z2753⟩,⟨⟨Z320,Z4116,Z320,Z320⟩,(R u18 Z1077 18),Z2031,(R u63 (R u62 Z3125 62) 63)⟩,⟨Z539,Z1286,Z2231,Z3637⟩,⟨Z705,Z1500,(R (R Z2483 u108 108) u111 111),Z3943⟩⟩,⟨⟨⟨Z158,(R Z4043 u91 91),Z158,Z158⟩,(R u82 (R Z916 u66 66) 82),Z1852,Z2898⟩,⟨⟨(R Z374 u136 136),Z4135,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1130,Z2065,(R u62 Z3192 62)⟩,⟨Z594,(R u82 Z1331 82),(R Z2300 u173 173),Z3774⟩,⟨(R u95 Z758 95),Z1540,(R u34 (R u18 Z2561 18) 34),Z3963⟩⟩,⟨⟨⟨(R Z218 u133 133),Z4061,(R Z218 u133 133),(R Z218 u133 133)⟩,(R u18 Z972 18),(R u34 Z1910 34),Z2946⟩,⟨⟨(R u1 Z421 1),Z4154,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1192,(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨Z630,Z1402,(R u62 Z2345 62),(R Z3901 u91 91)⟩,⟨Z788,(R (R Z1630 u31 31) u160 160),Z2647,Z3981⟩⟩,⟨⟨⟨Z282,Z4093,Z282,Z282⟩,Z1023,Z1959,(R Z3012 u126 126)⟩,⟨Z486,Z1228,Z2172,Z3488⟩,⟨Z663,(R Z1444 u91 91),(R u63 Z2390 63),Z3922⟩,⟨Z810,(R u98 Z1737 98),Z2697,Z4006⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4029,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2783⟩,⟨⟨Z331,Z4120,Z331,Z331⟩,(R u18 Z1088 18),Z2053,(R u63 Z3135 63)⟩,⟨Z547,(R u18 Z1293 18),Z2236,Z3665⟩,⟨Z716,Z1508,(R (R Z2487 u108 108) u128 128),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z176,(R Z4047 u91 91),Z176,Z176⟩,Z926,Z1874,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z385,Z4139,Z385,Z385⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2083,(R (R u62 Z3200 62) u190 190)⟩,⟨Z605,Z1343,Z2311,Z3823⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1588 95) 127),(R u98 (R u82 Z2587 82) 98),Z3967⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4068,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1208,(R u34 Z2128 34),(R u63 Z3273 63)⟩,⟨Z646,Z1407,Z2359,Z3907⟩,⟨Z792,(R u95 Z1637 95),Z2671,Z3985⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4103 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1048,(R (R Z1984 u55 55) u167 167),Z3091⟩,⟨(R Z509 u66 66),Z1235,(R (R Z2196 u59 59) u171 171),Z3495⟩,⟨Z668,Z1465,(R u63 Z2398 63),(R Z3928 u103 103)⟩,⟨Z815,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2708,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4034 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z902 82),(R u34 Z1813 34),(R Z2804 u126 126)⟩,⟨⟨Z343,Z4126,Z343,Z343⟩,(R u82 Z1109 82),Z2057,(R u63 Z3139 63)⟩,⟨(R Z562 u91 91),(R u18 Z1306 18),Z2242,Z3697⟩,⟨Z720,(R u62 Z1516 62),Z2513,Z3954⟩⟩,⟨⟨⟨Z187,(R Z4053 u103 103),Z187,Z187⟩,Z950,Z1887,(R Z2911 u128 128)⟩,⟨⟨Z395,Z4144,Z395,Z395⟩,(R u95 Z1166 95),Z2093,(R u63 Z3232 63)⟩,⟨(R Z615 u108 108),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z780,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3972⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4072,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u98 Z2148 98),Z3319⟩,⟨Z652,Z1433,Z2370,Z3912⟩,⟨Z796,(R Z1658 u128 128),Z2680,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z309,(R Z4107 u103 103),Z309,Z309⟩,Z1059,Z2015,(R (R Z3096 u59 59) u188 188)⟩,⟨Z518,Z1260,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3547⟩,⟨(R Z693 u142 142),(R (R Z1473 u31 31) u157 157),Z2435,Z3933⟩,⟨Z819,Z1763,(R (R Z2724 u55 55) u181 181),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
