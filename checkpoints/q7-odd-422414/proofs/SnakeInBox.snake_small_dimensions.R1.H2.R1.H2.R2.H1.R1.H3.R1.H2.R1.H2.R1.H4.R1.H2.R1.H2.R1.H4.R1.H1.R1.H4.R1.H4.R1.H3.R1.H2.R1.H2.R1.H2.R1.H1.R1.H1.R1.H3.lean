import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456051843126) (lf 90119) (lf 90119)) (lf 7084274890716363292816) (lf 869298094524989600) (lf 15839543498)) (node (node (lf 918828891648401546) (lf 16241279088) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 14027432139) (lf 4722911482203211497528)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 16443416787) (lf 3342675)) (node (lf 8043618172539944263826) (lf 33539064487979) (lf 6510338127) (lf 126454307012636))) (node (node (node (lf 9597689991) (lf 113262583201856) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 127007486189767) (lf 62129856913489)) (node (lf 87420906365063) (lf 15906218125) (lf 114363102478534) (lf 1999036)) (node (lf 100615582834835) (lf 12685090997) (lf 66526963769431) (lf 3342709)) (node (lf 846763051944411276) (lf 12550758555) (lf 123709622460577) (lf 126454441230366))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427527) (lf 14027399367) (lf 549502933931933746)) (node (lf 44533509398537) (lf 35737416622125) (lf 114912858316945) (lf 8657838145)) (node (lf 119309428007061) (lf 35737953558581) (lf 136903761928345) (lf 119856431841296)) (node (lf 35736342749209) (lf 12953559221) (lf 61029942616135) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 123159932829786) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 120410416455883) (lf 136905641320661)) (node (lf 7674638256168252850316) (lf 864788446912544936) (lf 102158438020455122562727954) (lf 3309863)) (node (lf 87421711769739) (lf 106115288719513) (lf 14698561738) (lf 119856968712216)) (node (lf 88521357631633) (lf 1433759) (lf 62129454243913) (lf 11677646894)))) (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 417827) (lf 811075) (lf 1941613)) (node (lf 43432789811215) (lf 3020251149) (lf 14027432077) (lf 136905574121688)) (node (lf 117108525703317) (lf 8929061900174174208146) (lf 16443416725) (lf 3162467)) (node (lf 88521223397517) (lf 549472143847866410) (lf 6376087583) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 12885729344) (lf 10134610055) (lf 10134610055)) (lf 30239724199943) (lf 113263121064070) (lf 62129454063665)) (node (lf 113811198713999) (lf 61026184060967) (lf 1712209) (lf 1056891)) (node (lf 100615985488007) (lf 16443154581) (lf 66526426882073) (lf 3277179)) (node (lf 10805829787) (lf 35738222026797) (lf 15101198496) (lf 11677319203))) (node (node (node (lf 900812294115631238) (lf 13825253454) (lf 900812294115631238) (lf 900812294115631238)) (lf 8486322021408760414342) (lf 14564335817) (lf 134706483585203)) (node (lf 97316511015053) (lf 62125695688745) (lf 123709085556881) (lf 3293443)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 1117012018828214424) (lf 133050571571216)) (node (lf 53330676293663) (lf 12685058205) (lf 495453140528414758) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 14698537163) (lf 16712114389)) (node (lf 3422740499) (lf 864788446778294416) (lf 133605361344659) (lf 3277117)) (node (lf 102814874558603) (lf 136901614297241) (lf 120410617757850) (lf 10201464856)) (node (lf 123705863954577) (lf 292766964886405152) (lf 108807456308923179341512744) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 1745101) (lf 15906480301)) (node (lf 43433863536651) (lf 12684992683) (lf 61028331806791) (lf 1121530463204868280)) (node (lf 30238650343447) (lf 7852171315) (lf 423386749323591750) (lf 3211625)) (node (lf 103914386186381) (lf 12685107379) (lf 1843297) (lf 102265185058846))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 88859811120682653817520134) (lf 1646665) (lf 4722875450107657584688)) (node (lf 96217938911367) (lf 495422350444249102) (lf 62128917192783) (lf 1007711)) (node (lf 819742003801809030) (lf 30790016974870) (lf 66526963769369) (lf 86871082516496)) (node (lf 10671546511) (lf 35738221977629) (lf 13060808269526108487714) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 136353267253326) (lf 5033287691) (lf 5033287691)) (lf 3825541159) (lf 14564270217) (lf 134156727763122)) (node (lf 114909770817679) (lf 62126769446957) (lf 1008921229322190992) (lf 3178789)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 67626206978123) (lf 10939990040)) (node (lf 35736342732817) (lf 1581239) (lf 128108608643239) (lf 16241680498))) (node (node (node (lf 24740957921293) (lf 133055940280416) (lf 24740957921293) (lf 24740957921293)) (lf 32438747488267) (lf 981897982156300426) (lf 1117027414004367540)) (node (lf 12013707411) (lf 32439284424723) (lf 1744981) (lf 3227973)) (node (lf 120407194820755) (lf 106115288604825) (lf 51133398294557) (lf 95667980976156)) (node (lf 123705863938201) (lf 576496490189815840) (lf 128108608430249) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 12483166266) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 56630151028807) (lf 7449927759)) (node (lf 43433863667727) (lf 11879686285) (lf 4058707078566841466894) (lf 1702428286762303546)) (node (lf 47830836371475) (lf 12416622771) (lf 1777753) (lf 3285391)) (node (lf 6936696433977169445004) (lf 103916399648923) (lf 4722803383716721393744) (lf 10603905054))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (lf 100616656707719) (lf 5973352521) (lf 64329148555315)) (node (lf 6420178585566483398790) (lf 11745452175) (lf 53331750395921) (lf 8658034785)) (node (lf 84122774184073) (lf 12282388647) (lf 136903762026649) (lf 105562780467216)) (node (lf 18144022470673) (lf 12685107381) (lf 860261) (lf 13825064995))) (node (node (node (lf 9597722763) (lf 15435874390) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 50033081294923) (lf 66528306159701)) (node (lf 114910844690577) (lf 97318524526737) (lf 50033618231379) (lf 3309861)) (node (lf 50031738724379) (lf 66524816023577) (lf 4501428942933745877018) (lf 105563317338136)) (node (lf 53328528744465) (lf 1532079) (lf 127558852591782) (lf 102266258800686))) (node (node (node (lf 112710479126669) (lf 16643981413) (lf 112710479126669) (lf 112710479126669)) (lf 11611234443) (lf 6241787981) (lf 576527280542384216)) (node (lf 14161207443) (lf 133602945179827) (lf 6241853525) (lf 3162439)) (node (lf 120409073868947) (lf 7084382990303170461848) (lf 12839352759550854397980) (lf 113260167282716)) (node (lf 106113677861009) (lf 12953526449) (lf 15906660555) (lf 12214517814))))) (node (node (node (node (node (lf 155659) (lf 12214730806) (lf 155659) (lf 155659)) (lf 8265006124671624773776) (lf 581699) (lf 15839543466)) (node (node (lf 918828892453707914) (lf 16643981424) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 15906480331) (lf 136905641238745)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 14295916693) (lf 3277145)) (node (lf 8043618172539944263818) (lf 67624059232307) (lf 6510338079) (lf 10469900316))) (node (node (node (lf 10134560903) (lf 12885606464) (lf 10134560903) (lf 10134560903)) (lf 98967590600866) (lf 113812943986823) (lf 62129856913457)) (node (lf 96216999387271) (lf 1433647) (lf 114363102478478) (lf 1933500)) (node (lf 87421443301511) (lf 12416622741) (lf 53332287348761) (lf 3252619)) (node (lf 846764701413179532) (lf 846779546229620890) (lf 15101264080) (lf 10604118046))) (node (node (node (lf 110511187435657) (lf 13825130574) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298439) (lf 14564270279) (lf 549502933931802674)) (node (lf 2951695242168969052172) (lf 26941189365777) (lf 123709085573321) (lf 3162371)) (node (lf 101715631349897) (lf 31339772813337) (lf 1117015867454554312) (lf 123154966773776)) (node (lf 53328528793625) (lf 106115557073053) (lf 61029808365639) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 13893214411) (lf 136905641320629)) (node (lf 7674638256168252850312) (lf 797232803100295312) (lf 133605361361107) (lf 3162411)) (node (lf 120407194837147) (lf 136902151184567) (lf 14698561690) (lf 123155503644696)) (node (lf 123705863954589) (lf 864793395251757214) (lf 62129454243881) (lf 119858445107246)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 811043) (lf 11953940565911115726914) (lf 1639370194458083372)) (node (lf 43433863553039) (lf 7315234859) (lf 15906480269) (lf 136905574121656)) (node (lf 954862087250813074) (lf 1482805) (lf 1098997070630109332) (lf 3260771)) (node (lf 103914654638235) (lf 549472143847866394) (lf 6376054863) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 56628540203047) (lf 1035941177416278150) (lf 4722875450107926216784)) (node (lf 96217938911371) (lf 61026049810471) (lf 53331750412365) (lf 1056879)) (node (lf 711652314142883974) (lf 9002857885867424759956) (lf 66526963769429) (lf 3342715)) (node (lf 10805829783) (lf 35738222026781) (lf 123709555343520) (lf 11678277678))) (node (node (node (lf 900812294652502150) (lf 126457662455886) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486322024707295297670) (lf 15638077641) (lf 133605898215603)) (node (lf 114908697059469) (lf 35737416622097) (lf 123709085524113) (lf 3326211)) (node (lf 7969822190145161576596) (lf 66524816023607) (lf 1117015867454455960) (lf 136349106503696)) (node (lf 18143888220177) (lf 12684992669) (lf 495453140528185382) (lf 917539))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 8560118009301034123400) (lf 120410416439435) (lf 16712114357)) (node (lf 5570453523) (lf 1466419) (lf 119860996235410) (lf 3350935)) (node (lf 120407060603019) (lf 106115288703129) (lf 53332555817045) (lf 133051108442136)) (node (lf 123708011454623) (lf 576496490458316848) (lf 108807751456828358694338600) (lf 11677859886)))) (node (node (node (node (lf 89070240874630) (lf 123157785346106) (lf 89070240874630) (lf 89070240874630)) (lf 1859747) (lf 14228750536) (lf 7584211047)) (node (lf 25840603750407) (lf 11611234445) (lf 61028197556295) (lf 8255332443)) (node (lf 47830836387863) (lf 4094107701) (lf 423386749323591702) (lf 3309929)) (node (lf 103914654638229) (lf 12685107371) (lf 53332555800609) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 13825065027) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 5436416071) (lf 1990771)) (node (lf 113810124955783) (lf 495421800352890894) (lf 53331750412305) (lf 909407)) (node (lf 819742003734659206) (lf 30790016876566) (lf 103972048106303450790821912) (lf 95667175669776)) (node (lf 720663361889681550) (lf 35738221912093) (lf 16309346531) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 14630469718) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 15638012041) (lf 1099011914909499570)) (node (lf 97316510998665) (lf 35737416572945) (lf 1008921229322158224) (lf 3195173)) (node (lf 1269787) (lf 35737953542169) (lf 67626072694859) (lf 95667712540696)) (node (lf 53328528777233) (lf 1581231) (lf 127008828350631) (lf 16643981347))) (node (node (node (lf 86321394720907) (lf 136354475212896) (lf 86321394720907) (lf 86321394720907)) (lf 10994520700901422022666) (lf 1679437) (lf 2039929)) (node (lf 14161191059) (lf 63225878470707) (lf 5973385299) (lf 3260741)) (node (lf 102815008776331) (lf 136902151184553) (lf 51133398229021) (lf 100066027552796)) (node (lf 106113677893777) (lf 12953559225) (lf 136904835670185) (lf 105565330604086)))) (node (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 56630687948871) (lf 7449927727)) (node (lf 87420906365067) (lf 15906250925) (lf 4058707078016750108686) (lf 16443613373)) (node (lf 30238650327047) (lf 12685058227) (lf 53332287348821) (lf 3309935)) (node (lf 720662262378037388) (lf 103916399583387) (lf 4722803383716721393696) (lf 119857371365406))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 127005875314855) (lf 7047094345) (lf 67627683438643)) (node (lf 7600842263877932630150) (lf 11745419407) (lf 62128917192777) (lf 8658034753)) (node (lf 101715094462613) (lf 12282388631) (lf 136904298930377) (lf 9664225296)) (node (lf 35736342749213) (lf 12685107373) (lf 893029) (lf 13825761358))) (node (node (node (lf 10403029131) (lf 917590) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 50033081278475) (lf 13724904574675183108148)) (node (lf 6493974569610265067656) (lf 97318524493969) (lf 63227757764691) (lf 3326245)) (node (lf 50029859659795) (lf 66524279021593) (lf 4501428942933745811482) (lf 10201096216)) (node (lf 53330676293657) (lf 1532063) (lf 127008761233574) (lf 105564793733166))) (node (node (node (lf 112711552868493) (lf 15435956326) (lf 112711552868493) (lf 112711552868493)) (lf 12550791339) (lf 7315529805) (lf 576527280542384184)) (node (lf 12013756563) (lf 133603213615283) (lf 7852466261) (lf 3162443)) (node (lf 120409073868939) (lf 9150449853405433594024) (lf 12839366271999003951132) (lf 10469687324)) (node (lf 123705863905425) (lf 12953526433) (lf 15906660523) (lf 119858981978166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053121708086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 614467) (lf 15839346858)) (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 3288703019) (lf 13758980237) (lf 136905641238713)) (node (lf 117108257235091) (lf 8929061901273753084066) (lf 16443449557) (lf 3244381)) (node (lf 8043618172539877081226) (lf 67624059232299) (lf 6376087639) (lf 133051376877596))) (node (node (node (lf 11208302727) (lf 119859653066816) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 127007083520135) (lf 62129856716849)) (node (lf 113809185431687) (lf 61026184060971) (lf 114363102445710) (lf 16376496316)) (node (lf 100615985504407) (lf 16443187381) (lf 66526426882121) (lf 3187075)) (node (lf 1302559) (lf 1548349) (lf 123709555343520) (lf 133051511095326))) (node (node (node (lf 110512261177481) (lf 119860592590926) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 15638012103) (lf 549502383035138098)) (node (lf 2951695242168969052168) (lf 62125695688749) (lf 114912858284177) (lf 3187075)) (node (lf 119307817394313) (lf 66524279136309) (lf 1008925627771322520) (lf 126453501706256)) (node (lf 35736342749201) (lf 12953559213) (lf 61029808136231) (lf 15033720928))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 113813212455051) (lf 16443662549)) (node (lf 7674638256168252833928) (lf 864788446912544912) (lf 120410819158163) (lf 3309867)) (node (lf 102814874558611) (lf 101717107875993) (lf 14698496154) (lf 10201374744)) (node (lf 88521357598865) (lf 1581121) (lf 66528037642313) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 1368227) (lf 1679561) (lf 1941709)) (node (lf 25840603750411) (lf 7315365933) (lf 1062963875027697804) (lf 136905573990584)) (node (lf 954862087519248530) (lf 3825639475) (lf 48934106587207) (lf 3309923)) (node (lf 86322065875085) (lf 549472143847800858) (lf 6376054815) (lf 95668115193886))) (node (node (node (lf 13355835527) (lf 12885819456) (lf 13355835527) (lf 13355835527)) (lf 56628003266567) (lf 126457260597382) (lf 4722875450107926216752)) (node (lf 113810124955787) (lf 495422350444281894) (lf 53331750412361) (lf 1056863)) (node (lf 819742003801809042) (lf 1499191) (lf 66526426865689) (lf 83572547584016)) (node (lf 10805829775) (lf 33539064504349) (lf 1859683) (lf 12214255651))) (node (node (node (lf 1138699) (lf 13825343566) (lf 1138699) (lf 1138699)) (lf 1384489) (lf 14027399305) (lf 134156727894226)) (node (lf 88520417992841) (lf 62126769446959) (lf 1008921229322191048) (lf 3350935)) (node (lf 7969822186296669536392) (lf 31339772715033) (lf 1794139) (lf 85772107743256)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 495452590436827174) (lf 1335408))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1400875) (lf 13893197963) (lf 136905641074869)) (node (lf 10134659219) (lf 32439284441139) (lf 133055135768722) (lf 3178821)) (node (lf 120409073885339) (lf 136902151184565) (lf 53332555817037) (lf 136349643374616)) (node (lf 88521223381137) (lf 576496490458316832) (lf 136904835915977) (lf 133052584837166)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 1630279) (lf 7584211023)) (node (lf 43432789794823) (lf 15906218155) (lf 4058707078566841499718) (lf 8255332411)) (node (lf 47832447000599) (lf 7852204085) (lf 423386749323493398) (lf 3342697)) (node (lf 103914654638221) (lf 12685107355) (lf 53332555735073) (lf 10603749406))) (node (node (node (lf 7305658333200028598407) (lf 704579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218610196615) (lf 5973286983) (lf 67627817787475)) (node (lf 113811198697607) (lf 11879702699) (lf 62127843434513) (lf 70376932360286)) (node (lf 1253401) (lf 30239925518358) (lf 136904298930389) (lf 100065222246416)) (node (lf 1318945) (lf 11658617006051033448476) (lf 133056343859362) (lf 12885426211))) (node (node (node (lf 5033517067) (lf 15033172054) (lf 5033517067) (lf 5033517067)) (lf 7046832169) (lf 8560262142083443769480) (lf 133605831098546)) (node (lf 114908697043081) (lf 62126769446953) (lf 1008921229187940496) (lf 3227941)) (node (lf 32437673631771) (lf 66524816023605) (lf 4501428942933745877066) (lf 100065759117336)) (node (lf 53330676293661) (lf 1581215) (lf 127558852821190) (lf 16644333688))) (node (node (node (lf 112709673787531) (lf 917605) (lf 112709673787531) (lf 112709673787531)) (lf 11745468587) (lf 5436448843) (lf 66528305946681)) (node (lf 10403111059) (lf 63225610002451) (lf 6241820755) (lf 3293509)) (node (lf 120407194820747) (lf 136902151184537) (lf 53332555767837) (lf 102265050841116)) (node (lf 123705863938193) (lf 12953559217) (lf 128108541313192) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 47834057990151) (lf 7449731119)) (node (lf 96216999387275) (lf 12684992653) (lf 114912858300615) (lf 1999084)) (node (lf 47832447049751) (lf 12148170901) (lf 48934106603545) (lf 3277173)) (node (lf 846764701413228692) (lf 12550824107) (lf 4722803383716721328160) (lf 123155906297886))) (node (node (node (lf 92919001325703) (lf 917571) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 7047159881) (lf 67627683307571)) (node (lf 7600842271574514024582) (lf 792729753094504590) (lf 62128917192721) (lf 8657969249)) (node (lf 119307817394325) (lf 828762948696850582) (lf 123709622395033) (lf 113259361976336)) (node (lf 53328528793629) (lf 12685107357) (lf 958565) (lf 704547))) (node (node (node (lf 11476770955) (lf 16241279062) (lf 11476770955) (lf 11476770955)) (lf 11342766217) (lf 12175202411205714526218) (lf 13724918087123332661300)) (node (lf 7674566190327676371080) (lf 106114751766673) (lf 63228026216531) (lf 3162407)) (node (lf 50031738740763) (lf 101717107974297) (lf 4501428942383386017818) (lf 113259898847256)) (node (lf 53330676293649) (lf 1499311) (lf 1908841) (lf 11677491246))) (node (node (node (lf 112711552966797) (lf 133056342933606) (lf 112711552966797) (lf 112711552966797)) (lf 11745452171) (lf 7315628109) (lf 576527280542253112)) (node (lf 14161240211) (lf 133602810945683) (lf 7852499029) (lf 3244363)) (node (lf 6862900449933387776138) (lf 9150449853405299277976) (lf 6510338139) (lf 119857237147676)) (node (lf 123708011454617) (lf 12953460897) (lf 15906463915) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 352291) (lf 680003) (lf 15168258218)) (node (lf 25840603766799) (lf 4094009387) (lf 15906513101) (lf 136905641107641)) (node (lf 99516339658901) (lf 8929043885775664726162) (lf 14564368533) (lf 3318163)) (node (lf 1286173) (lf 67623924949035) (lf 6376087631) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 127007486173319) (lf 70926084153393)) (node (lf 113810124972175) (lf 26941189316623) (lf 113813011087502) (lf 16376496316)) (node (lf 100615582834823) (lf 16443220149) (lf 48934106505241) (lf 3219847)) (node (lf 18144022421519) (lf 35738222026805) (lf 15101264032) (lf 136350046027806))) (node (node (node (lf 110512261243017) (lf 123159127523406) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 13490512009) (lf 134706483716307)) (node (lf 79724190736521) (lf 35737416622121) (lf 123709085573265) (lf 3285391)) (node (lf 6789122479188201341064) (lf 35737953558569) (lf 1117015867454554264) (lf 9664593936)) (node (lf 53328528793617) (lf 12953559197) (lf 495453140528414790) (lf 15435874339))) (node (node (node (lf 11476885643) (lf 14630649946) (lf 11476885643) (lf 11476885643)) (lf 15637881001) (lf 14698520779) (lf 16443662517)) (node (lf 1204243) (lf 864788446912512144) (lf 133604958691475) (lf 3277107)) (node (lf 120407060603027) (lf 136901614297257) (lf 120410617757850) (lf 126454038577176)) (node (lf 123705863954585) (lf 35738222010417) (lf 66528037642281) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 12482953274) (lf 1335435) (lf 1335435)) (lf 1400995) (lf 1745097) (lf 1941677)) (node (lf 43432789794827) (lf 11879686315) (lf 1695823) (lf 136904768684216)) (node (lf 1237015) (lf 4094074931) (lf 48934106488855) (lf 3342691)) (node (lf 103914386186389) (lf 549471593488007194) (lf 6375989279) (lf 100066161770526))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 88859811084653856798556166) (lf 126457663250566) (lf 4722875450107926020144)) (node (lf 113811198697611) (lf 495422350444281870) (lf 44535523123217) (lf 1007727)) (node (lf 819738705199775878) (lf 30790016974886) (lf 66526963769417) (lf 85771570872336)) (node (lf 10671579279) (lf 33539064438813) (lf 13060754226330580041762) (lf 12215148598))) (node (node (node (lf 2885804043) (lf 133054732320846) (lf 2885804043) (lf 2885804043)) (lf 3288670247) (lf 15638143177) (lf 134156727894194)) (node (lf 97317584773263) (lf 62125695688721) (lf 941365585509941392) (lf 3293449)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 67626206978131) (lf 86871619387416)) (node (lf 53328528777241) (lf 1581243) (lf 128108608643271) (lf 16241279011))) (node (node (node (lf 15944059559947) (lf 15033303136) (lf 15944059559947) (lf 15944059559947)) (lf 32438747504683) (lf 14698504331) (lf 16443416757)) (node (lf 10403094675) (lf 63225610018867) (lf 133055538421906) (lf 3195205)) (node (lf 102815008776339) (lf 136901614280857) (lf 53332555816989) (lf 86871887822876)) (node (lf 106113677893785) (lf 576496490458251296) (lf 136904835915945) (lf 136351119769646)))) (node (node (node (node (lf 2617319431) (lf 126456320278586) (lf 2617319431) (lf 2617319431)) (lf 1384611) (lf 47834058006599) (lf 7584210991)) (node (lf 43433863536647) (lf 12685025453) (lf 4058707078566841499662) (lf 8255135803)) (node (lf 30238650327059) (lf 7852236853) (lf 423386199232135190) (lf 3244397)) (node (lf 103914386137229) (lf 103916399648939) (lf 53332287299617) (lf 113260301500446))) (node (node (node (lf 9740205152083657170950) (lf 14630469699) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005338443943) (lf 7047028807) (lf 67627817787443)) (node (lf 113811198828687) (lf 11745452199) (lf 62128917192781) (lf 8658034801)) (node (lf 3246879176145877778440) (lf 12416639155) (lf 123709622493337) (lf 102264245534736)) (node (lf 18144022470681) (lf 12953559227) (lf 827491) (lf 12886237248))) (node (node (node (lf 2730307288387953983499) (lf 827478) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 7046897705) (lf 1663051) (lf 2007157)) (node (lf 114910844559501) (lf 62126769446929) (lf 1728595) (lf 3260709)) (node (lf 50029859676187) (lf 66524816023593) (lf 3468402267056396386330) (lf 102264782405656)) (node (lf 35736342700049) (lf 1532087) (lf 127558852821158) (lf 100067235512366))) (node (node (node (lf 95118293082253) (lf 16241279077) (lf 95118293082253) (lf 95118293082253)) (lf 12550774955) (lf 6241755211) (lf 66527500640313)) (node (lf 12013723795) (lf 92487031319405306755432466) (lf 7852433491) (lf 3342661)) (node (lf 120409073901723) (lf 136901614182553) (lf 53332555702301) (lf 105563585773596)) (node (lf 123708011454621) (lf 12953559201) (lf 136355079848104) (lf 113261912113206)))) (node (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (lf 1482921) (lf 98531217785703672605851654) (lf 13503521126143398363182)) (node (lf 113809185431691) (lf 15906349229) (lf 113813078204559) (lf 16376496316)) (node (lf 87421443301523) (lf 16443154611) (lf 53332287348809) (lf 3309941)) (node (lf 846764701413228684) (lf 12550824091) (lf 4722803383716452892704) (lf 10604027934))) (node (node (node (lf 110512261111943) (lf 16241279043) (lf 110512261111943) (lf 110512261111943)) (lf 127005875364007) (lf 5973286921) (lf 549502933931933778)) (node (lf 1187857) (lf 1450033) (lf 123709085573325) (lf 8657969217)) (node (lf 101715094446217) (lf 1515577) (lf 136904298930329) (lf 9664380944)) (node (lf 18144022437905) (lf 106115557138589) (lf 1892455) (lf 1335382))) (node (node (node (lf 13624254603) (lf 16643981398) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 12175256454401242972170) (lf 16712114419)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 50033618214931) (lf 3211559)) (node (lf 87421711769747) (lf 136901614297269) (lf 120410684874907) (lf 10201251864)) (node (lf 88521357631641) (lf 1499295) (lf 66528037642343) (lf 113261375242286))) (node (node (node (lf 774704907479523466) (lf 136354877866086) (lf 774704907479523466) (lf 774704907479523466)) (lf 12550758539) (lf 7315496973) (lf 576527279736946744)) (node (lf 14161436819) (lf 133602945163411) (lf 14564368595) (lf 3342667)) (node (lf 8043492070650799079562) (lf 1531963) (lf 6510338135) (lf 123155772080156)) (node (lf 123708011454609) (lf 106115557171361) (lf 15235375275) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221e16782d70fb5 0x221c39982cd0e71 0x18542c08494910f 0x185442548898962) (w 0x1124209488b8c26 0x129c22084a2911b 0x22464438630911f 0x224e43d86170fd1)) (q (w 0x224c309861b0fd5 0x225604382ae9127 0x173244bc2cb07e1 0x177c43948998456) (w 0xeac1f7489b90da 0x227e03180b8913b 0x2a4450c4c10945 0x229616b83f09147))) (q (q (w 0x16cc2ea48a78692 0x22ae2ef86789153 0x167a456c35907e1 0x22c60e488af8b06) (w 0x22ce432815d102d 0x1d1245ac6970d69 0x1ad245bc87b097a 0xd2c19748b98c26)) (q (w 0x22f623485609177 0x223245fc25f0bed 0x2306252888d8902 0x230e26084c50825) (w 0x1c5a462c4150a21 0x182c36a87178e46 0x182c38b86f08dab 0x8ac156460b8816)))) (q (q (q (w 0x231e32386008e2f 0xb341f848c98ac2 0x219c2b787829197 0x233e1d58782919b) (w 0x214a468c5dd0cf1 0x2182469c57d0afe 0x234e46988550b0a 0x2242460c8c1094d)) (q (w 0x7143a148918bbe 0x19dc31848d58392 0x4a33bc3f10b3e 0xab246bc2110602) (w 0x177c2e548d9859a 0x23762ef867e91b7 0x1a7a46fc3190605 0x2232470c291052a))) (q (q (w 0x158c2d385a909fe 0x1c8c37848e38aca 0x1942472c40b0e0a 0xef440448e78cbe) (w 0xf4c3c648e9878e 0x1efc00948eb87aa 0x1f5c05b87f691db 0x23c61b2814691df)) (q (w 0x1672479c3c70f25 0x16143cd48f58b06 0x59c0b5801291ef 0x4a47cc7b31022) (w 0x5940b487c38f86 0x4a47cc8f902da 0x1f1400947b78f6e 0x1ece3d980128f8b))))) (q (q (q (q (w 0x1b6c20586cd0ded 0x104c25f85a891f7 0x23f62d3853d0a6e 0x211247fc4610ac9) (w 0x162c429490191fa 0x2b442349038b0e 0x2b400949058f8a 0x24142bf87bf1086)) (q (w 0x16042c58854920b 0x208a482c905120f 0x602484c8270afe 0x104a0c0c183001a) (w 0x242e4108183897e 0x24363cb858d1085 0x243e3c9858d1045 0x24342c7858b0f31))) (q (q (w 0x16a44468560921b 0x244e17983349223 0x217a3d7c7af0025 0x245641187f90696) (w 0x1ff43fc8521100d 0x209c1a58872922f 0x1b1c37349198ffa 0x88a17bc6d705ee)) (q (w 0x1bb420546c78f7e 0x1e8c30a87968dcf 0x85436686da8f7f 0x1b6e23585648d9b) (w 0x1a3248dc0f90ac5 0x15fc3ce491d8cbe 0x15fc407491f8b1a 0x2b43db49219026)))) (q (q (q (w 0x1b5410a49239042 0x249632f864e8dab 0x1562493c5b30c05 0x197c344492989ba) (w 0x1adc35f88309257 0x1adc35e8872925b 0x1ff435c8806925f 0x24ce24c87de9263)) (q (w 0x24d63c6858d0fc1 0x24de3ef858f0f19 0x214a47bc8f70f31 0x23de47b858d0b12) (w 0x24e63d086190f2d 0x24ee40b83ab0f01 0x24f63c283ab1035 0x24fe3ed861d1041))) (q (q (w 0x25063d3858d10bd 0x4a4a1c7ab0025 0x160c3cc47bb8f76 0x91a48fc91f10aa) (w 0x1ae44414247841a 0x1812497c92f10de 0x14843f7494580d2 0xa7c30249478fc2)) (q (w 0x104426a49498522 0x454199494b881e 0x253e21384a4929b 0x19f24a8c6ad112d) (w 0xbcc1c549538a52 0x874110837a92ab 0x1fec115886492af 0x256e298867c92b3)))))) (q (q (q (q (q (w 0x12924aec2f30c81 0x1c94361495f8952 0x85400286d112c3 0x25962ee867a92c7) (w 0x1224b3c1110665 0x1b0c002445188a2 0x110421646c38d8a 0x25a625e862e8d8b)) (q (w 0x12924adc35112b5 0x12a4317496b8062 0x25be1a8833292db 0xcca4b8c1710f89) (w 0x1b1425149738692 0xe941f646c5894e 0x25de112833292eb 0x25e61a4834b0ed9))) (q (q (w 0x25ee3eb834b0fb5 0x19f24bec22b0665 0x8ac159497f86a2 0x24241a4875e9303) (w 0x16d610985b49307 0x261603380690c0d 0x181a4c3c469094d 0x210a4c4c06300ca)) (q (w 0x11a44c5c8470afe 0xfc24c6c90711a6 0x195c320498f8696 0x264e32b869c9323) (w 0x1ab44cac3ab07d9 0x2666179832e932f 0x195c4cdc3a50d41 0x267e1668630933b)))) (q (q (q (w 0x19124d0c34b0f25 0x182431749a385e6 0x269e16782ae934b 0x19c2483c9071315) (w 0x8ac158498b8a0a 0x26ae08883309353 0xbcc19849ad86a2 0x26c60878332935f)) (q (w 0x158a4d9c6570d41 0xc9c34e49b582f2 0x182434e49b78d46 0x26ee26b86449373) (w 0x36a4dec50109d9 0xe941f749bf85be 0x1bee39286fa9383 0x2de05980b71285))) (q (q (w 0x22924e1c4690ad1 0xedc35049c58d5a 0x272633486a0938f 0x272e223844504d5) (w 0x27363f582cb0e8d 0x27324e7c2a3059a 0x1ab446e49cd910e 0x274e443862e93a3)) (q (w 0x12924eac3511061 0x130c48549d78842 0x184251490b9042 0x19ea4edc56513b3) (w 0x2cc49149dd8bbe 0x88417449239042 0x277e1e686a285d3 0x208a4f0c5050825))))) (q (q (q (q (w 0x208a4f1c8250b0a 0x279e41089e58b16 0x27a64f3846913c5 0x104a4f5c1e30b51) (w 0x110c20949ed8a76 0xdf610e837c93df 0x129c48584e51245 0x162c2b088210942)) (q (w 0x24244f48823121e 0x3f42b049e393c6 0xb403087b713e3 0x20944f189e90946) (w 0x27a4412856513ce 0x16a40d684a293c7 0x1e4c2c3882113d2 0xb924f1c9e30b12))) (q (q (w 0x169a172c2e7043a 0x158427f82e78352 0x208c2c288250aca 0x27944f189e91216) (w 0x1722484c909121e 0xbcc321490f8456 0x6ae0d585a68c87 0x1a3a4f1c5dd0b95)) (q (w 0x18b24f2c33f0bba 0x99c2fa49e78bbe 0x6aa4f4c6890d1a 0x130c0c141ab89fe) (w 0x1d463a8801293e7 0x102c00289610dd9 0xbb417889628ddb 0x1acc2ef890e92c3)))) (q (q (q (w 0x85e10b801293eb 0x240c42285851085 0x27de16782b09207 0x169a47dc8fb0429) (w 0x1a8a4fcc5a90892 0x141434e49fb874a 0x1cfc2c5873c93fb 0x1f7c2c587e093ff)) (q (w 0x216c2c5884c9403 0x281611583349407 0x281e3f085850fc5 0x28263af85850ec1) (w 0x10a2022c0450825 0x12f42cf4a0b8886 0x283e2338564941b 0xfb2508c4e30ac5))) (q (q (w 0x11a42504a138d52 0x1a24133868c942b 0x28660438734942f 0xbdc10a4a1b8fae) (w 0x2876188863705ef 0x5f250fc6b10a25 0x16d2510c0fb0732 0x13242d44a238ba6)) (q (w 0x116c3764a2583fe 0x11042ec4a2788b2 0x16cc3264a298896 0x28b60aa838c9457) (w 0x28be350829f0d39 0x1a74190829f0445 0xfb2518c68d142e 0x7d42674a338d76))))))) (q (q (q (q (q (q (w 0x103c2d18a358b4e 0x1afc35a4a378822 0x28ee32b86789473 0x28f630a84b1092d) (w 0x12e01384470095 0x1bb251fc15d0ab5 0x104a26fc4df09b2 0x27b2376c53d0a6e)) (q (w 0x12cc2cf49ed8a6a 0x177c298867e9483 0x44c29185149487 0x276603489d8948b) (w 0xfc2523c61d0d69 0xd6433f4a49910e 0x293630686009497 0x7745064a4f88c6))) (q (q (w 0x18aa528c7db0e66 0x18aa2f0c5e10976 0x45428a4a538962 0x295e35b87ea94ab) (w 0x166a52cc11d0a29 0x29763b88a5b8ade 0x91a52fc4ad0b3d 0xef43b84a6184b2)) (q (w 0x102a531c6a10ade 0x199432646f78dee 0x1faa533c5b314cb 0x177c2e348ab9156) (w 0x1fa43f5889314d3 0x29b647587da94d7 0x1f62537c1fd11f9 0x9fc46b4a71916a)))) (q (q (q (w 0x29d644986b494e7 0x1fa253bc5f914c9 0x12a431548ab9156 0x105425484a094f3) (w 0x128c01684a094f7 0x29fe254859894fb 0x2a06350839114e1 0x281c33286511126)) (q (w 0x29de53b85610fc6 0x29aa4bfc52912fd 0x1c1c20a870d0b62 0x102c05286f5094a) (w 0x12ec25e84b70e66 0x1f9c3d487dd0952 0x1ea65338a768e1b 0x27a435e89ed0fc9))) (q (q (w 0x198432685b30fd6 0x10443d48a570fde 0x299e053878c8f53 0x29f42164a778e66) (w 0xf443ed4a838942 0x2a1e258862e950b 0x1d4c544c1130a29 0x2a3630684129517)) (q (w 0x5742ac47a98f52 0x2a460e4878c951f 0x2a4e27f850113d1 0x2a563d4860d0826) (w 0x2a0a529c6bd14a5 0x177c52987df14f2 0x224c35e8a950fde 0x1f943f486090fd6))))) (q (q (q (q (w 0x2a4e54987a8952f 0x4c315870d0fd5 0x177c52987df08da 0x224c35e8a930fde) (w 0x182431987ab0fd6 0x120c20984e709e2 0x1e32386c7e90f52 0x2a5a549c733038e)) (q (w 0x1442386c7e50e1a 0x138c5464a978afe 0x121c2d14a998fc6 0x168c28c85109537) (w 0x2a7e25a862a953b 0x1552550c5290a21 0x13fc2d14aa388ae 0x1ea4386860d0826))) (q (q (w 0x1fac44985df14f2 0x2a543f78a570c12 0x1c1c38f470d8fd2 0x29e6205865b0dea) (w 0x17bc2eb825b0d1d 0x2a9619b864e952b 0x2a9e2f7823b0bad 0x2aa633182f90c9d)) (q (w 0x104c27f8a310d41 0x1ea4518c60d0cbe 0x1bc42054aab8f56 0x299e53384a28de3) (w 0x2ab62eb80330851 0x109c2ed4aaf8baa 0x175445f85da9563 0x1f844a38a96917f)))) (q (q (q (w 0x22fc20a87a909ae 0x2a5e38685b31556 0x1f6c263888707dd 0xe941fb81b50fbe) (w 0x1a842d185a70c2a 0x13fc280864f1502 0x153450387a9151a 0x1fac2d98a970fca)) (q (w 0x1c363d48a990e1a 0x1fba540c02b0949 0x1eac3868a571462 0x7f43a9470d8f52) (w 0x1ea63eb897b06a2 0x29b2518c65f0d39 0x28c254bc1c703ba 0x119c2b04a998e1a))) (q (q (w 0x2ace0de859e9557 0x2a0a55aca970e65 0x104c4f98ab788c6 0x2aee12f85f49573) (w 0x193237ac6f50815 0x177c35b85ad1476 0x297251dc7eb0fd2 0x1a8c47583c7038e)) (q (w 0x2a0c260873314a2 0x29aa528c6b708c6 0x29443ef841b1476 0x1fac3f4870d128e) (w 0x281c3f087e30fde 0x1adc33c4a3b9556 0x29763f78a518bbe 0x12a426481fd1121)))))) (q (q (q (q (q (w 0x14a42d185a70ea6 0x1fbc35b8a5d0a32 0x1f9434e86570fc2 0x104c3f4870d1476) (w 0x22463f58a991126 0x28ee0e181db14d9 0x77453b4a5d8b36 0x22424b4a778392)) (q (w 0x2afe0448498957b 0x2222560c11d0661 0x1a5c51f4ac38836 0x1a5c0ac855a947f) (w 0x22463328890958b 0x2246448870d0d39 0x180c300806b08e1 0x2b26332869c958f))) (q (q (w 0xa02565c11d0fad 0x2aba566c3970522 0x1a8a567c5a30d06 0x1954300806b159a) (w 0x1c3444889270b66 0x55c2ac47ab8f56 0x22ae45587ee9123 0x1fba568c34907e1)) (q (w 0xc22569ca310d6e 0x83412243098422 0x92e106824a848b 0xa02183c211060d) (w 0x8341244281841e 0xc1610883048493 0x237a181c2110605 0xf944e648df8422)))) (q (q (q (w 0x2de05680b6939b 0x17a2566c2111599 0x16f432d45e98b72 0x22c636088b08cb7) (w 0x117222fc40508bd 0x81c139445d880a 0x17ae2dc85ea84e7 0x138232ec5bd0cb9)) (q (w 0x81411844e1880e 0x8be102822e8463 0x16ba20fc403083d 0x82c2d845af8416) (w 0x2416482891e8b63 0x28324adc6b912b5 0x16f450e4a0d8d7a 0x2b562bf8514943b))) (q (q (w 0x166a513c405144d 0x16042cf4ad78d82 0x29062c78a4095b3 0x137a522c5831489) (w 0x184c31544df880e 0x2afe2c78abe95b7 0x2952521c6b91485 0x1aec33b4a558a46)) (q (w 0x24ce49b89328cef 0x12364c6c90009 0x1b4410a40058d96 0x1b4636982148d97) (w 0x852369c6d70429 0x1bbc20542158db2 0x102e379840a8daf 0x1a6230fc71b0c3d))))) (q (q (q (q (w 0x1cac34c46d98e52 0x1bbe39287088d33 0x1b72379c7250df1 0x1c9437146dd8e4a) (w 0x1b4639386d08dc7 0x1bc236bc7270dad 0x1c6438546f18e46 0x1b4e38c86d28df3)) (q (w 0x1b3a205c7190815 0x1c1c36446cf8e0e 0x1bd638386f48d93 0x4a002c6eb0009) (w 0x86c009420d841a 0x84e10980128437 0x4a107c20f0025 0x86400942118422))) (q (q (w 0x1bae3c580128433 0x4a383c7c90025 0x1f3400947098fa2 0x4e3ea80128e17) (w 0x88a005c00b0445 0x44111400f801e 0x88e20485ae8023 0x88a2d7c4090b61)) (q (w 0x16dc2d742238b6e 0x16c62c08a3c8b5f 0x28fa38cc2091439 0x185c46c471b8b12) (w 0x1c9603389448e47 0x2962393c1c71481 0x140434e47298b1a 0x1c343d584130e57)))) (q (q (q (w 0x1a2453587ee8f17 0x14442e385190bba 0x1eac26b864f0b5a 0x120454e45c78fd2) (w 0x1c342e386470c02 0x106c3d5878b09ae 0x2ae407f87df0c32 0x1eac50387e109d6)) (q (w 0x171e3c584110fd2 0x18043e4c6470d39 0x1eac38685c708ce 0xe7446f45c78f16) (w 0x22fc2ed868d0486 0x11c4107864f084e 0x138c27384ff0a02 0xc0a3e6c06b0826))) (q (q (w 0x3fc27547d18486 0x14644688aae8fab 0x193c32b8acf0fde 0x120420885a30faa) (w 0x249c3e6846708c6 0x1c342d986010f56 0x2b4c3f545c78b8e 0x19ea2e3c70d0b8e)) (q (w 0xfdc35047cd87ce 0x24de2718a6491a3 0x2516007800b0421 0x193a50ec359132d) (w 0x1ea433e47d58faa 0x28fe08e8512947b 0x2a0a520c1150a25 0x140432a4a5988c2)))))))) (q (q (q (q (q (q (q (w 0xd641f64a6b8c9e 0x2ae60d48562953b 0x2af2567c8871159 0x2b4e3998abd896a) (w 0x132456ec1f50b51 0x44005894295bf 0x8942ec4ae1801e 0x2b961fb86a295c7)) (q (w 0x2b2a573c3b70d45 0x1e32565c8eb07a2 0x7340e0877102c6 0x2bae1e887d695d3) (w 0x2bb60898a1f0d69 0x1e32577c6930d69 0x14a451e48919122 0x2b8251ec1fd0ea6))) (q (q (w 0x2242578c36d06e6 0x5642ac489183d6 0x2bd6089851295e7 0x1d4c3c68af78a52) (w 0x1ad257cc1f103c6 0x1a4c3ef8afb8c2a 0x2bf63f585c70fda 0x1f6c44387a907e1)) (q (w 0x1ea60da83cf07ae 0xf441fb89b31479 0x1f6c443889c9367 0x131c3d487d91366) (w 0x6d457c877115fa 0x13743f585a30b4e 0x1ea63f785c70fda 0x26ba4d9c5010d41)))) (q (q (q (w 0x27043504a3d8222 0x1a8257ec50115f3 0x1ea43f04aff877a 0x7ac57a878c8f53) (w 0x1e3426e8af69603 0x2c0e0fe875303d6 0x2c1628c8acb0a25 0x1f7c263888707d5)) (q (w 0x1a841d28aef0c2a 0x16a458287db06b2 0x14dc3a985050fd6 0x1fb420987e109ba) (w 0x2c163d487ef0b8e 0x1f6c1ac89750d41 0x23724bac1b51606 0x2c12583c7e906b2))) (q (q (w 0x14143f0875312ea 0x1fbc20987a90a6e 0x19f23d4c5c70fda 0x17a24bac3ed133a) (w 0x1442582c6d10e22 0x2bf445e4b0989ae 0x1f6c44384cf15fb 0x14a43a981fd03f6)) (q (w 0x2c2e0da87eb0826 0x2bb435a86350cf9 0x1f6c3a983590c6b 0x7a40ff81fb0f1a) (w 0x1fb43ef84cf0c2a 0x1f8458587eb0b8e 0x2be2586c5a70b46 0x6d40fe87db110e))))) (q (q (q (q (w 0x261a587c7eb098e 0x2dc2888b11882a 0x2c3c3a98af50f1a 0x22f426b850109ca) (w 0x168c3f08b0b161a 0x1faa57ac4130b4e 0xcfc1f84b0b95f6 0x276453e8942961b)) (q (w 0x2bd43f74b0f8abe 0x1ad257ac7a90fc6 0xedc3ec8b138d2a 0x2c563f586150d42) (w 0x1a841d28ae907d9 0x2c543ed4ae986b2 0x22f42b187df15d2 0x13fc29b85050ea6))) (q (q (w 0x104c3d487e315ea 0x1ea62e387ed0fde 0x1ccc3f583591389 0x7ac0f487530fb6) (w 0x169c0da893503ce 0x287650e87da95d3 0x131c39981cb07aa 0x280449a87ef0b52)) (q (w 0x6d40f58a1c95eb 0x1dc449a87ef15ea 0x1d4c0bb81630fb2 0x14dc50389350ac6) (w 0x104c3d48ae909fe 0xf1c0ce47a98fde 0x28760a9855c926b 0x2ba61ac81d707e1)))) (q (q (q (w 0x1a84307832115c1 0x285c346869d15eb 0x1ea429a8b158cd2 0x19a434e47a98826) (w 0x135c22b8560962f 0x292652487da9633 0x42a58dc3270ce1 0x2c760d1819f01de)) (q (w 0x2c6e34e8b1b0d45 0x22c43c64b1f890e 0xf441ef8b218fb6 0x2c960ea8ad69647) (w 0x1a8a593c2570bd1 0x1dc43ed8b29878e 0x150a595c1bd0392 0x27f458d4b2d8822))) (q (q (w 0x2cc62d68640965f 0x196a599c5b30c01 0xc5633c867f062a 0xbe459ac6670c9d) (w 0x14400c8004966f 0x29b259cc499092a 0x19f2536c1bd03aa 0x15e2593c679164e)) (q (w 0x117a2bcc6f10e0a 0x2cee24c849500a2 0xfb238ac6cd0e29 0xa441404b3d8392) (w 0x1dc4559878c967f 0x2ace2b1816d02ee 0x18dc2ee8ae31175 0x1f5c4bd867d0cfe)))))) (q (q (q (q (q (w 0x1a5455987d892f7 0x1592571c7eb0962 0x2d0e0bd8b4188de 0x1fbc1eb897b0fb5) (w 0x1fb434a87d9079e 0x251c57184d7118a 0x25ee58587ed0fc2 0x1fac2588b091565)) (q (w 0x1f844bd87e90836 0x1fb434a87d9128e 0x70c457497b9616 0x1b86370822e9567) (w 0x176a571c65714a1 0xc0c4a18339084a 0x193407d831f08de 0x1eac32a85630ac2))) (q (q (w 0x22c43ed4b458b66 0x58c05081b2968f 0x1d4c3b887330246 0x6d451d81d503ba) (w 0x2d2647587db0f1a 0x2c8c3eb8a3f0b3e 0x181a591cb4509ae 0x11bc5a5c56500ce)) (q (w 0x2d142748b231286 0x2c82591c4b10b66 0x2c8c590c3cf07b6 0x251c3f087eb0962) (w 0x11142eb497b92f6 0xe543514b238bb6 0x2d36258859e968b 0x1faa5a7c33f07d9)))) (q (q (q (w 0x106c2b084571112 0x2c243f0897b0fd2 0x1f844bd87e90836 0x2c843ec497b928e) (w 0x1f8c3f584b10d2e 0x25ee585894712f6 0x199c584c2fb0c9d 0x159407e84ec9643)) (q (w 0x2d4e2338aab16a3 0x14f45454b558822 0x342754a8b8a32 0x104458d4b5788e2) (w 0x27e42d487a9090e 0x2c6a5acc97b0fca 0x1ea42088b5b8c1a 0x274a5aec97b0fca))) (q (q (w 0x1f641e789d38c2a 0x12a42658afb0d2a 0x18243f685a30fd6 0x103c4bd87e51636) (w 0x12d44e94afb96ba 0x18d43c681e90e66 0x2c6c30487db06b2 0x14f43a98615081e)) (q (w 0x14644bd87e516ba 0x1fb43f78b5915f6 0x1ad434a87d9079e 0x1f843f687eb0c2a) (w 0x274e58387ea8c6b 0x1f9431a89f90b8d 0x106c5454afb92f6 0x544076810c9517))))) (q (q (q (q (w 0x14a44e94b07829e 0x2d661dd8ae093a7 0x1f6a5aec99d07d9 0x79c0f5875313a6) (w 0x1e34044893293a7 0x22a43f4841b13a6 0x185457d87ef091e 0x110422584a90fd6)) (q (w 0x18d42e384cb0e66 0x1f942d1897b0fca 0x1f6a499c7e112f6 0x6d40f481eb159e) (w 0x274c545878c93a7 0x1f843f78afb0fd6 0x171c499853d0ea6 0x274e4bd87e50c6a))) (q (q (w 0x113c4e988a90fd1 0x18d42e389330886 0xfc231ac97b0fca 0xf6c3ec4933939a) (w 0x274e258859c92f7 0x2a2e59d86fb0dcd 0x175c2ea80330489 0x2c2c34a897a959f)) (q (w 0x17524bdc7ed0f1a 0x110c5574afb8bda 0x14e42094b3b8baa 0x2acc3a94b5f8a82) (w 0x2d8628c85391567 0x1a8a5a8cb510ac1 0x1a3a5b1c60f1292 0x59c2b14b6586ea)))) (q (q (q (w 0x19ac1af868a96cf 0x2dae2338a4c96d3 0x2db630783bb0d45 0x2dbe33583b90d41) (w 0x176420a8a550fc1 0xd9c12d87530fae 0x2b842f7868f06ee 0x2dc631a8b6d16de)) (q (w 0xd9c3a98a550fad 0x115c5a84b7386ee 0x1fac3f08b151586 0x18d43f28b710fd2) (w 0x2dc63f686950fb2 0x1f8a5b9cb7315c1 0x2aca5b8cb0b16e2 0x18345b084130a82))) (q (q (w 0xedc5a34ab38a32 0x1fac2588ab30d46 0x2d12559c6350a32 0x2dc25a3ca0f0c1a) (w 0x2c2c34a87d91566 0x25ee3f687e512f6 0x2922559c48116a1 0x132c347833f15e2)) (q (w 0x1fac5a387a90896 0x2db42d385a3036a 0x1fb458586950fb2 0x29263f1897b0c6a) (w 0x2924578cb5513d9 0x25ee31a87e312f6 0x1a32524caef0fd9 0xf2c3514b6186be))))))) (q (q (q (q (q (q (w 0x1a4c5854b718c1e 0x1a3a4bdc7ed12f6 0x2dd62f78b0b86ce 0x2b825bbc041029d) (w 0x10443d44b798cd6 0xf2c57047a9881e 0x2dc43b84b7b8792 0x16cc59d4b7d8ade)) (q (w 0x2d863318b6096ff 0x2a625c0c4e90ca9 0x2dec3b84b838bda 0x2dca5c2c56f0d42) (w 0x28c4350860f0642 0x1a2c5bf87e90836 0x123c3f08a99089e 0x25ec31a865f0fca))) (q (q (w 0x2dce03b80da9533 0x28c25acc32116b1 0x197c50b868d15ea 0x2a6631a897b1532) (w 0x1932569cad30f19 0x112c2d147d58faa 0x171c29d865f0d12 0x18d631a897b1532)) (q (w 0x22f44bdc4ff16a1 0x2bd625e87ea9533 0x2a0a5bfc4dd0a21 0x22f2541c4a10886) (w 0x2cac5334b8789fe 0x14e4209860d08c6 0x1ccc51d87530a82 0x14642cd859915ea)))) (q (q (q (w 0x1f9431a87df14fe 0x11845a84a678a32 0x2e26231841295eb 0x1a325c5c2950501) (w 0x19a44f4466d8cda 0x2e3e58a8412971b 0x129a5c6c40f1719 0x27c4a14b91813e)) (q (w 0x1bec22e4b93814a 0xc4432e445d8dce 0x2e3a5cac63f0c8a 0x128422e842108e6) (w 0x15542ac845700a6 0x2e3e3ef87dd0fce 0x2e3a5cbc60f0d3d 0x13742cc851f0a36))) (q (q (w 0x18345954b998d26 0x108405384130f1a 0x146c25084a30b36 0x15545c7845709e2) (w 0x148c52e4b2b8fbe 0x2e3e53b87da94bb 0x12ec25e8b2b0e65 0x1a4c31a87eb1732)) (q (w 0x2d945c74b2b89ba 0x104c21085ed094e 0x14c22e8473162a 0x1f9c2aa855908ae) (w 0x146c3a987df0fba 0x16742cc8a5d0a3e 0x13743498b2b0952 0x299c31a87e10fda))))) (q (q (q (q (w 0x14e52488930fca 0x22f2239cb1516a1 0x11a423945558a02 0x29062918a4088e7) (w 0x1f8c31a84730fbd 0x2e4a029ca6700a6 0x128c5a8856109ca 0x29262088af488e7)) (q (w 0x53252ecb170825 0x299e2168031004e 0x128258bc71d1729 0x7420f4b2b918a) (w 0x2caa00ec5130a22 0x1f844a384dd1546 0x18d43ef80530fca 0x104a20fc7ed0d26))) (q (q (w 0x251c2cc4aa396b6 0x14c3f2841f0952 0x18c251441f8fc6 0x2d6e23686071657) (w 0x166c54b84730e65 0x251c53f86350fbe 0x14c31a87df08d2 0x2c3a029c41f0fca)) (q (w 0x11a445e856501fa 0x29dc5428244883f 0x1754252825f0056 0xb5436644738bb6) (w 0xf1c3504a7f85a2 0x139c2094a858ee2 0x10844a187ab152f 0x2a443ed4b0f884e)))) (q (q (q (w 0x2e661e883df1523 0xd8c5cdc02b0489 0xf3c1ed8a9086c7 0x6f454283e29523) (w 0x118c3004a85834a 0x11cc2108b0f0e1a 0x166c2cc84a916b6 0x11ce31a87df0b66)) (q (w 0x1e340de8b670ee1 0x2c3e5c980a709d2 0x1f925cec0fb0ac5 0x29c2239c05308e6) (w 0x29c6449859b1522 0x2c3c5cfc4690945 0x166425484bd0e66 0x1fac31a87df0b36))) (q (q (w 0x1f942398a710fc6 0x11b4251447380a6 0x29c6330864c8b33 0x2c3e27481790ad1) (w 0x183c2fc8b0915c1 0x1ad434b87d91462 0x112c25084690fc6 0x2e0c44989e9088a)) (q (w 0x1a2450b86350fbe 0x11cc28c80530cbe 0x118c45040538fde 0x14c33989469143) (w 0x1282029c7e508e6 0x103455b447388c6 0x2c262068b2c956f 0x1a82596c31b0605)))))) (q (q (q (q (q (w 0xe642b14b838636 0x199427186a10ca6 0x257e20a895e8733 0x1f925d0c427094d) (w 0x1f7c20f84a90b3e 0x90c5584ba38c6a 0x2e9e2748b66974b 0x2ea612184270bb1)) (q (w 0xd641a88aeb0fb5 0x175422788be95d7 0x1b9c379801c9757 0x18d43ee87e7003b) (w 0x12ec2cf46f389ba 0x16fc2b5856d0de6 0x1fb43f187e10fd6 0x72379c7e500a6))) (q (q (w 0x29d200ec59f0976 0x1f8c3f686930de6 0x2eb61bb868e8de7 0x2de45c24baf8bde) (w 0x1f940298baf16fa 0x2de43498a7496f3 0x14644a385230ea6 0x1f943f187e10de6)) (q (w 0x18425346f38fda 0x146458a894696f3 0x1f942348ba316a2 0x1bce37986350fbe) (w 0x104a57dc42115f5 0x97c5704bb1890e 0x1084591831f0baa 0x16cc3d586550c9a)))) (q (q (q (w 0x1eac26b801c8f57 0x1f9c2df87eb0fc2 0x15b431a87df0fba 0x1f8c0298b7d0ad6) (w 0x1faa00ec6f30fca 0x195c32f87ef14a2 0x1f9434b87d914c6 0x29d43f486f300a6)) (q (w 0xc5200ec7e3003a 0x22aa18ac6f50e3e 0x2e1238fc6570cbe 0x1bcc4a3865f142e) (w 0x14643f280530fc6 0x129200ecba3003a 0xa7c1e648ab8846 0x2dec1b7837516b2))) (q (q (w 0x285c34687530d42 0x251c291865f1462 0x1bcc00e87e10a32 0x2dc549401d8fca) (w 0x137428940b79726 0x129426e88c48de7 0x2dc4a3c7e1118b 0x1fb43f180530b26)) (q (w 0x18d43ef87e5003a 0x2d7c1b5898a94c7 0x3d40638149028e 0x1834081819d0346) (w 0x70c35186a10ea6 0x29c3ed878d078e 0x1f7c531894714ee 0x742c981b50c6a))))) (q (q (q (q (w 0x14c3f1856f0ee2 0x7455a87ed0fca 0x1cc0c240c78fca 0x4241e3819d0346) (w 0x70c0e487530fb6 0x28724a3c1b5034a 0x43c25381b308ae 0x13742888513082a)) (q (w 0x2a444a3878d0fc2 0x1a4c2c981b5016e 0x130426284130fda 0x1f8c2b78771018e) (w 0x1f7c3f2801d00a6 0x57c0d940b78c6a 0x43c56583e3018f 0x144c5658b8f128f))) (q (q (w 0x2e6454887e109ba 0x1fb42c981b5016e 0x14c3f1856f0ee2 0x18d43ef87e5003a) (w 0x2de3f2801d156a 0x38406e826316f5 0x28764ec8073033e 0x109c4a189470a29)) (q (w 0x6d42528a1d082a 0x1f845cc8a910b26 0x1f7c02987e5003a 0x13143c549478c6a) (w 0xa843d5478b8982 0x1a8c0ce81a301fa 0x2e4c3ed8103078e 0x28ec3a9894714ee)))) (q (q (q (w 0x1dc43c5801d036a 0x1f7c02987e50ade 0x29dc07142a18c6a 0x10431787db057e) (w 0x1a845c28609078e 0x28ec3a9871f0d3a 0x6d43c582a11126 0x15bc3b885950b26)) (q (w 0x1f7c3f2801d00a6 0x2dc55a87eb0c6a 0x14e3f287e3003a 0x14c31a841f0fbd) (w 0x23ac2aa8a84816f 0x250a150c4131732 0x2d242b2811f08d6 0xf8c0e481630366))) (q (q (w 0x130426282a10fb6 0x2a445cc81b5016e 0x18d43ef8a3b0ea6 0x2de3f2801d00a6) (w 0x1f6c0b381031269 0x6d405b8a771726 0x14c00e8a3b0ea6 0x1dc431a87df0fca)) (q (w 0x2ad43f2801d14da 0x1bca00ec01d0fca 0xefc0cc40538226 0x14f45748752816f) (w 0x1e32150c7ef003a 0x1d4c4628053035a 0x1ea44f985a90fc2 0x14fc00e86350fbe))))))))) (q (q (q (q (q (q (q (q (w 0xa822c9c519003a 0x1e340f48733110e 0x16a458180530fb6 0x164c3f787eb0a32) (w 0x27cc3f0853d0ea6 0x18d43ef801d0f52 0x164c00e87a91546 0x27cc2d187e30fda)) (q (w 0x7431a87df0f52 0x14ec57587ee8543 0x19fc2e3853d0ea6 0x1fac45487e90bbe) (w 0x1fbc221844f0a32 0x7415085c70a76 0x1f7c3d489f30b46 0x1a82150c01d0c6a))) (q (q (w 0x107c15045938ce2 0x1f7c00e87a913e6 0x19ac346401d8c6a 0x107e33586a08543) (w 0x1f942cac6bd0fd5 0x1c7e335868a8c6b 0x22423c5c56f0ab5 0x7fc56947ab89ba)) (q (w 0x1afc3ed86ab03d6 0x183434e47e9803a 0x27b4462c6831123 0x1fa49ac6350b46) (w 0x12345b1860500ba 0x1a3a03fc9ed0c1a 0x115c49a807f07f6 0x16a40fb81ff0fd2)))) (q (q (q (w 0x1adc3f786350fbe 0x1fe00e86bf0fb6 0x1d4c3f6805311d5 0x112429f85c70fc2) (w 0x2a6c572448d8a32 0x169c0ff87e9899e 0x1fbc35f87db091a 0x24d600e87eb0d6e)) (q (w 0x197c3eb8a3d0fd9 0xf443ec833f0ea6 0xf3c3478b650d12 0x24d422587d991d6) (w 0x1fbc3ed807f091a 0x1f8c3f586b70d7e 0x1a8203fc01d0c6a 0x165400e448d8cce))) (q (q (w 0x7435487aa8c6b 0x1faa3d5c1f70ee2 0x2c0449ac7db0d7e 0x1d4c3f685a909ba) (w 0x14fc2e384bf0fc2 0x1f8c00e853b13da 0x146431a87e500fe 0x251e52b87ee9287)) (q (w 0x168c4a1c01d1286 0x176a50ec6350fca 0x2e343468a1706c6 0x129c5ca85ad0cd2) (w 0x102c22b84150e3a 0x2c04293855d0a2e 0x1eac08984dd0ae6 0x1aa43ee87e70fc2))))) (q (q (q (q (w 0x130c2e387ed09e2 0x1d4c4f986b70fde 0x7ac3c6815703fa 0x1f6c0fb87710fc6) (w 0x7450e87eb0d7e 0x1f9403f89430b4e 0x2af43f5407f8c6a 0x7ac0ff878d0e66)) (q (w 0x115c49a801d0d56 0x14ec29a85c716a2 0x7403f87df0b52 0x744a386350fca) (w 0x27b429a8ab286c7 0xd8c22485c7128e 0x1fc00e86350fca 0x14d42e38af486c7))) (q (q (w 0x16543f2853b13da 0x1fe1b1807f003a 0x251a1b1c4bf13d9 0x1f9203fc01d00fe) (w 0x742e3c5950b46 0xdcc347473380fe 0x18d631a87e48ee3 0x169c0ff844b0fd1)) (q (w 0x1afc3ed87330fb2 0x18d400e807f0fd6 0x27ca31ac01d128e 0x16543f285c7162a) (w 0x7403f8635128e 0x1fe2d9864e803b 0x17da2cac5ad0b91 0x2022e3c44f04ca)))) (q (q (q (w 0x16cc45f4485890a 0x1cce48c867a8c6b 0x1eae01780f90419 0xaba3ecc15f0f5d) (w 0x13a42b447e384da 0x185c47747e788d2 0xd6440347e98c2a 0x250e1668676926b)) (q (w 0x23024a3c5b30c0d 0x5843ec4a1d89fe 0x148c2bf859e8fb3 0x28f616b83ee9477) (w 0x1b2a52bc2cd07dd 0x2c92531c2c1058e 0xd4c1f64a6d8ade 0xb1c10a4353874e))) (q (q (w 0x118c4514a778582 0x4400787ae950b 0x2a4e1ab86cc9523 0x283255ac6151005) (w 0x2b8639a8ad3838e 0x1acc47780a90f1e 0x129430b87d70fee 0x110c28c88030fee)) (q (w 0x2012477cab50892 0x20043c788a900a6 0x1fec40186130fd2 0x1fdc25086b308d2) (w 0x14f43aa87f91182 0x2ad43fb88ef0ffa 0x103c22784430892 0x2c54847e98a32)))))) (q (q (q (q (q (w 0x141427f864c91df 0x2b961de86a29523 0x2ba630a84730fed 0xaec2ed85f913f9) (w 0x185c3eb86131002 0x2ba420984a1094a 0x1fa440186150fee 0x2ba645887f293fb)) (q (w 0x200c30b83e10fad 0x2bd62d98a9095d7 0x104c2608ae11005 0x27f43f486b30a32) (w 0x2bac3c78ab50fee 0x2d430b87d695c3 0x18407e87af1006 0x11a445e85651182))) (q (q (w 0x2c0655a87f7170e 0x27f44f98ae10ff9 0x2012570cab50fee 0x44c4008af50de6) (w 0x200c3fc87550c26 0x2c0e35985190a6e 0x185c3eb83d315d1 0x1ff425485191006)) (q (w 0x2c043fd8ae11606 0x27f64fe8aeb0f1e 0x13aa570c0af094d 0x2dfc3fd4ae989fe) (w 0x105428c8b7e95d7 0x2c063fc86b313fa 0x2c0e40086131005 0x2baa58ac2b90945)))) (q (q (q (w 0x118c2088aeb96a2 0x10542d988050ff2 0x2d2458a86069693 0x185c3eb84630d66) (w 0x27f428c8b031006 0x2ccc5758804962b 0x2c0c3fc8b15090e 0x1acc28c841108c6)) (q (w 0x1fea4fec9fd082a 0x27f42098b871602 0x2c0a575c8050fd2 0x27f42098aeb15ea) (w 0x18cc51147e98fd2 0x288e2348a9893fb 0x1a824f8c9f10ac9 0x14143504aeb8792))) (q (q (w 0x8dc2eb4b018826 0x2d2655a87f6962b 0x103c2a547e98fd2 0x131c2d445478a8e) (w 0x2d6630b86b48a97 0x5940ce4b7b8d7a 0x1b0435a4b7d877a 0x384131804a970b)) (q (w 0xefc477404b81ba 0x3bc0d14b8f8786 0xa6c3514b95833e 0x113c209429b852e) (w 0x16cc57a8b3b1733 0x67414e80809747 0xdc44774bb38336 0x10842094bb586d6))))) (q (q (q (q (w 0x2ee60e9876e976f 0xc1a5ddc2250561 0xb5c3184bbd863e 0x25de4bb85da977f) (w 0x25425e0c35112cd 0xd241f649518692 0xeac5e2c6ad1787 0x2f261a48330978f)) (q (w 0xc0a5e5c0f70421 0x2f3632a864d063e 0xcd25e7c28712c5 0x1ab45684bd1844a) (w 0x2f561f0891e97a7 0x17542ed825f0489 0x2f660e8889c97af 0x1d0a5edc1030295))) (q (q (w 0xb344374bdd8982 0x1f140598ba097bf 0x11a42b2817502e2 0x5d44b84be1923e) (w 0x8ac5f0886c92e3 0x2f8e5ea87e511a6 0x1ff25f2c3df123d 0x104a5f1cbe517c6)) (q (w 0x11a42b24be789ca 0x29f25f5c8d317d3 0x234c4b88bed88d2 0x1ab41f74971923e) (w 0x27a44fa887297df 0x2e1c2aa85ad10da 0x9b4234860717c2 0xab44378bd50fca)))) (q (q (q (w 0x1d0c26084c50826 0x25c45ef8bef03a2 0x58c409877f0756 0x234c48f86b302ee) (w 0x2f943fe8bd50fca 0x1592359cbeb17c6 0x1acc48347e580ca 0x181c5c586008d67)) (q (w 0x1acc1ea882692e3 0x113c2ec46b3923e 0x247c059890493eb 0x2e2e1ea8908920b) (w 0x27c2482c905120d 0x234c4828bdf88d2 0x17d43454905920e 0x14e4086821f0652))) (q (q (w 0x9c211814f028e 0xca40864be1884e 0x2d7c0a5868d0a12 0x2f8425284a70902) (w 0xf5419f89151306 0x5d4476890702c6 0x15fc3fc88d30366 0x265c48f83df0d66)) (q (w 0x2424490877b03aa 0x6cc1ea83db02c6 0x1acc2bf88d3123e 0x2f1c4904997920a) (w 0x1acc0e7891f07b6 0x260a490c91f1716 0x1acc2bf891f07aa 0x28a44be88589307))))))) (q (q (q (q (q (q (w 0xe945e24b8b8fc2 0x104c2b18503033a 0x23fc48481db1716 0x1dec0b183d5094a) (w 0xc43af89831242 0x234c48f8123005e 0x2f54483810f120a 0x159247fc6b30afe)) (q (w 0x260e235892182ea 0x23b409488ff0ff1 0x234c48f89071306 0x4a64cb86b30afe) (w 0x4a40b8891b0365 0x4a6469891f120a 0xab2359c4690c0d 0xb3c39b48ff859e))) (q (q (w 0x241e37186ca920b 0x17224cbc2cd15a1 0x8ac2e54b8b8bba 0x2f1e04582b0978b) (w 0x285c19083ff06f1 0xb42ed43ff8d1a 0xb341574bd58056 0x1f8e3f1860497c3)) (q (w 0x4ba5f1c1630ac9 0x15925f2c007001a 0x1ff2469c8d3131a 0x8ac436498d87be) (w 0x4a40d488d297d7 0x28442094129923e 0x247e274856291a7 0x28225f7c9b30ac5)))) (q (q (q (w 0x79c484874112a2 0x4a40da81eb03d2 0x2f4a4a8c58511ee 0x27cc2d44a0983ae) (w 0x282447e876097a7 0x25442c289030252 0x1d042a5812897e3 0x16144818bf117e7)) (q (w 0xb2c5f94bf192a2 0x25442c2890317e2 0x25441ea882492a3 0x27d24a8c58511ee) (w 0xb2c1f749f58842 0x25441ef87fa97e3 0x16a24a8c58511ee 0x168a5f9c5a706c6))) (q (q (w 0x1bb42d54bf593da 0x281c1f088f697ef 0x1c44b1495192a2 0x183c4a2406f80de) (w 0x237c18c839d0c06 0x1a82038c68d142e 0x258e32f864f0722 0x258c46f8b990d15)) (q (w 0x193c32680ff00e2 0xeec34f40718cbe 0x237c18c89450c1e 0x1c24b1c68d142e) (w 0x3fc44889631522 0x1c632f864f0c9a 0x258e30184830c0d 0x185435f84b5177d))))) (q (q (q (q (w 0x2e6625a8abe940f 0x2efe04580990e61 0x2efc3cb80870e79 0x2fee25a863097f3) (w 0x2d325f5cbeb0ff9 0xb341584bfd8d7a 0x1e4c0e3873897ff 0x18545294c01904e)) (q (w 0x1e8c0aa878294a7 0x106c24d4c039032 0x1e4a602c84d10f6 0x1c22603c8210132) (w 0x1eca604c00f0016 0x302e008800f0016 0x44005800f0dd5 0x3c00887b6981b))) (q (q (w 0x2c43db4c0f8016 0x106c2e640ab8156 0x304621380348163 0x176a609cb230851) (w 0x106c4114c158b66 0x16cc2eb4c179056 0x306e30786029833 0x12f44264c1d84ea)) (q (w 0x290c4164c1f8966 0x1dd452d88109487 0x21ac29887609843 0x204c2b787749847) (w 0x16a424481a2984b 0x30a632f869e984f 0x116e22d845909bd 0x104a615c53f0b4d)))) (q (q (q (w 0x2aea264c4c90996 0x2aee345868d089e 0x30b6237816b0ac9 0xda617c6170c61) (w 0x85201bc43f002e 0x31414480370d9e 0x103426940378186 0x2a442d1428989a2)) (q (w 0x186c16689e6887f 0x1ac4354859e89a3 0x1e94349879a89a7 0x96c12c84008d63) (w 0x30c636083f08d9f 0x15842b1806902f9 0x30d629087989867 0x1a7a579c69715e5))) (q (q (w 0xfb261bc66b0772 0xc843504c398d82 0x30f63468c3b8cd6 0x13743224c3f8cd6) (w 0x310e1b9868a9883 0x1c2622c16d0ac5 0x22a2552c5b3154a 0x25c2623c44f0886)) (q (w 0x8ec11b8303001a 0x19543318a73181a 0x2cca624c5b30c9a 0x31362318c4b8c1a) (w 0x313e2108af50826 0x16cc3318a951819 0xbe45538c0c98a3 0x313c628864f00e2)))))) (q (q (q (q (q (w 0x118c54b4c4f8b66 0xa5413c8b330dd6 0x2a5e2108427189e 0x11b420984e70dd5) (w 0x16cc54b860712c6 0x175a54bc421084e 0x31246068c4f8bde 0x258c2318b330c22)) (q (w 0x193433086630826 0x108421385b3152e 0x1e8c35b8b588c23 0x1e443c68697152f) (w 0x11b43038a7304fa 0x139c3cd88f70dd6 0x29942d98a6b09c6 0x18443d38c4d0826))) (q (q (w 0x18462d984270842 0x303414082371825 0x299603586110b66 0x2994539c2910d45) (w 0x29962fe800905fa 0x8745acc3dd0501 0x1f5433383030bee 0x109455784710822)) (q (w 0x18440358a650dd6 0x24dc2094c498b66 0x10946248467189b 0x1ac2d98a650dd6) (w 0x29941cb86a294cb 0x2427543978bfa 0x104c2338a658852 0x2b1c27486ea9893)))) (q (q (q (w 0x29ac624840d084a 0x17f403583970caa 0x1baa1cbc6110b66 0x2d5e5ab84e908de) (w 0x17c06f8bbf0935 0x1baa5dfc4571312 0x1e345df8471173a 0x1efc6068259046e)) (q (w 0x193432a831f0c1e 0x111c591890d16ae 0x10542078441084a 0x258c30186110f2e) (w 0x31345abc5b3072e 0x2e762d9839712c6 0x2e7423880070851 0x16cc1cb896316ae))) (q (q (w 0x2a843a743978c22 0x99c26b8503029a 0x2bd433285f70c9a 0x10a40138031151a) (w 0x1e6c2c38799155e 0x18443cb84150b66 0x161e1cb8b330f4e 0x99406f8a9f0e61)) (q (w 0x1e8c3df85f70d6e 0x24dc209848b090e 0x10a42ee8bd5004e 0x1e9c3088797155e) (w 0x16cc1cb8b330c12 0xafc06f45878b0e 0x187415982ad17f2 0x262413e805d0f1a))))) (q (q (q (q (w 0xe5c303826d0f2e 0x89430884470882 0x1762d985871646 0x13a432a80fb0acd) (w 0x5344bf874e8c23 0xc0432a87ab01e6 0x8ec11b878f12e2 0x1e8c60686b704b6)) (q (w 0x181c59982950cce 0x18443ea86570b66 0x2c8c3cc805d0dd6 0x103c2218425088e) (w 0x16cc3d383970b0e 0x183c470892680bb 0x193c17c8aa7181a 0xc062d9865f00e2))) (q (q (w 0x2cdc606405d80ba 0x1c13e827917ae 0x22a42d985db04be 0x904140427980ba) (w 0x193c07f82fb0dd6 0x176c11086670c9a 0xbee13c805d0b66 0x2f5a1cbc7d10dd5)) (q (w 0x176c1cb800905fe 0x1e9c54b878c872f 0x1a5c327865f11ee 0xe5c32a84e90f36) (w 0x9dc3c8827904ea 0x176c12f82fb181a 0x161e02e88a90b66 0x2f5406f88ff0e61)))) (q (q (q (w 0x185c22584530dd6 0x197c3d185f70b0e 0x9dc3c683970c9e 0x3034147829304ea) (w 0x894136827905f6 0x22a42d985db04be 0x1c8432d427980ba 0x1d3c1a8832e851f)) (q (w 0xa8c5eb802f029a 0xa4e3c785db044a 0xafc25a80df0e61 0x1e5c3df862d0c56) (w 0x1bac4c4846d00be 0xc74149878d0482 0x193c17582f90632 0x1adc22584530cce))) (q (q (w 0x1e8c2fb8bab181a 0x1774180860f0f4e 0x17445485db04be 0x9e430186090c0e) (w 0x183c60642938b66 0x176c12f82fd05f7 0x9e4301805d1152 0xbea149c2930b66)) (q (w 0x180c149864f0cce 0x22a42ed825f04f2 0x1ad202ec5b300ba 0x2a42514279921a) (w 0x1a3c3d34293898e 0x201c294875485f7 0xe5e22585f68603 0x161e29085290ec5)))))))) (q (q (q (q (q (q (q (w 0x161c3b6852310e5 0x2154298875e8b0f 0x192407f83088c23 0x10442674649863e) (w 0x184442f478d881e 0x15bc57946118b0e 0x1d7429188428fa3 0x1dac291887091ff)) (q (w 0x2a3625485a2926f 0x1a8c02d848b0101 0x1e9254bc19d0346 0xb5c3174a9f80ba) (w 0x1cc40ee879c9543 0x199c57548d591aa 0x2d5e08381a295e7 0x1a8a52dc1bd14b5))) (q (q (w 0x2eae5af8b9d8c1a 0xfd45ce4bbf87ea 0x200c25887f69893 0x314e4e4841298a3) (w 0x15b42ad4c5587ea 0x115c34b815d09be 0x1fdc45e8a830ff6 0x2a24289841b09ae)) (q (w 0x110c2ec8801045a 0x9c462a8431089e 0x1eb41588225055e 0xf4c3eb82bf0ffe) (w 0x1fa428c83cf0fe2 0x27b43fe87f90226 0x1e3c5df87551892 0x253c108422d87aa)))) (q (q (q (w 0x67419585f501f6 0x104c28285070d16 0x23bc221804b00be 0xb7416f84a50946) (w 0x21404c8a1b0fee 0xfd41fc83fd045a 0xf543c783d30fae 0x1e2a116cc49177e)) (q (w 0x2a0c3fd84570d2e 0x106c26b87f7117a 0x14644008a890a26 0x44c1e787f102aa) (w 0x137e1ea878f0ff2 0x27ba3c5c6830d41 0x1e2c34585d90a0a 0x1f5c158822509be))) (q (q (w 0x27b43fe87e907a6 0x1e2e02f808289bf 0xb7425284a30096 0x21404c8a1b0fee) (w 0x3124116877309be 0xfd41fc83fd057e 0xf543c783d30fae 0x1fe2025cbbf0eaa)) (q (w 0x9b4302422d8b1a 0x2efe24386a289bf 0x12c2248b0107ea 0xfd41ea878f045a) (w 0x2c0635e8c2e8097 0x1f5c25485a70ffa 0xf4c1fe82bf1006 0xfe4025868f0bba))))) (q (q (q (q (w 0x1cd425e8c2e9893 0x1af43eb82bf18ab 0xa8262bc2dd1006 0x23ba62cc3f90096) (w 0x1ff462c8c5798ae 0x17741328c490b56 0xfe41fe804b0d1e 0xb7c62a404b87a6)) (q (w 0x1f5c40182bf18ae 0x249c58988049893 0xabc317826d0c12 0x185c50d8735097a) (w 0x23ba62ac6b70fae 0x200262bc2dd05be 0xafc6248c550bbe 0x312662b88030d6e))) (q (q (w 0x1b7c44684f10dad 0x5c30482310c0a 0x17942f385df08fe 0x30bc06180c50c5e) (w 0x9b42d385a90952 0x31243fe82af0562 0xff415f87ff0fea 0x1f5c30b83cf0fe2)) (q (w 0x12c40388030d6e 0xf4c1ea878f1436 0x181200bcc570e6a 0x1bb4061c481090e) (w 0xabc13685a70b52 0x71c0df87fd0eaa 0x185c1fe82bf002e 0x1e3c50d88030fae)))) (q (q (q (w 0x315c39a83d307aa 0x3160aa838a802f 0x1fda23fc10702a1 0x108450a45e58132) (w 0x1b5e3378aea8bcf 0x185c40146df8826 0x199c40286950d6a 0xf4c3eb83f50d42)) (q (w 0x8b400b83cf0fe2 0x16a449883d50f1e 0x137a498c04b07fa 0xabc24b860908ae) (w 0x104a26fc61d0c5e 0x286e24386a10cde 0xafc40186b709bd 0x12a4116804b100e))) (q (q (w 0xf4c3eb80991262 0xb8a025c3d50f1e 0x5c110821f07a6 0x137e1ea878f045a) (w 0x1314624ca1b0d45 0x8b400b83f509be 0x1fdc49883d50f1e 0x121c4f040178096)) (q (w 0x12e22486a30d42 0x137e1d581d507dd 0x24c65af836f08fd 0x315608f81230f5d) (w 0x122e245807913bd 0x12124efc1e90b51 0xf4400b405f80be 0x12161e98aca802f)))))) (q (q (q (q (q (w 0x2ed2565c0a91725 0x2354600436186c2 0x4960928c5491ab 0x28fa4a2c0111289) (w 0x16143794a3f8b1a 0x178630985e08de7 0x274a2c1c5831709 0x18545fd49d38d7a)) (q (w 0x134635b84d09727 0x117252ac57f14a9 0x103452c445d880a 0x2af62c78abc94b3) (w 0x157257bc58d15ed 0x16240294bb58b0a 0x16262c68a8880a7 0x167a544c58b0a21))) (q (q (w 0x1ec2454bfb8d72 0x122e2c68aec80f7 0x4b609680090261 0x2902098c6bd0bc1) (w 0x16145bf45e18afe 0x274e2c089d28b0b 0x2ff2520c57d14d9 0x1afc4cb4a6d8b02)) (q (w 0x2af630a8abc932f 0x5f2576c6bf1195 0xa4a5bfc0070012 0x184c5344bfd88d2) (w 0x22a42d98aac94d3 0x300620d8a88955b 0x2ed256cc4b115b1 0x1dda62ac4a308ae)))) (q (q (q (w 0x2c8c2fb4c57839e 0x1ac1404c598bae 0x17aa62dc6030c02 0xc9c34547158e2a) (w 0x1d0c25a8846864f 0x2ed626e8bb498bb 0x317e43e85df1109 0x2c00780110025)) (q (w 0x304e60985da98c3 0x318e003846d0d89 0x2c00780110425 0x319e008820c98cb) (w 0x31a63a484b5109d 0x1fe2374c6d30dd1 0x2d45d04c6b8602 0x31b60b685649743))) (q (q (w 0x1a3a637cb930e61 0x4aa638c44b0892 0x8ec609412b8a7e 0x31d630987a098e7) (w 0x166a63bc41b0f2d 0xd444a64c798a42 0x310c1b68c64929b 0xd9c6324c438d16)) (q (w 0x2c1074c7b86be 0x2c3dd4c7d8022 0x3206008800f18ff 0x320e425822b0fed) (w 0xac2642c1550ef9 0x197c3454c87810e 0x255634a89549913 0x1a7a642c15d1909))))) (q (q (q (q (w 0x148c37946858d0a 0x3236045884e9917 0x323e08e81110ebd 0x1f12648c6b90d69) (w 0x324e00780110016 0x32560ac815d0edd 0x1d5c3c88113101d 0x1d5408987f8992f)) (q (w 0x2c3834c99991e 0x302264dc00f0022 0x21c4d44c098022 0x327639b88170f22) (w 0x327e403822b10fd 0x126a650c1290d69 0x11042d14ca38b1e 0x106c04c849a994b))) (q (q (w 0x4741994ca78c36 0xab40278bce9953 0x47419a4bcf8562 0x32b616683ea9957) (w 0x32be1ac81c115d9 0xab2658c2771835 0xe946564cb384da 0x32de115894c996b)) (q (w 0x32e61a481c107d9 0x211a3b8c5ef0ee1 0x2641584cbb8132 0x13743214cbd8c3a) (w 0x273c443882c8c87 0x330613082e0997f 0x330e35f86bb1105 0x38406e826305c1)))) (q (q (q (w 0x1d9c0e087a084c7 0xdbc1bb8c80998b 0x33262828548998f 0x332e20d86190931) (w 0x27021bec22106f9 0x21c3cc4ccd8d82 0x196c53f8720999f 0x334e027827299a3)) (q (w 0xac266ac46f0c0d 0x297a669c2ad19a6 0x9045584a5f8a5e 0x335e48a83ec9563) (w 0x2a4a00dc01b045d 0xfbc46583a9074e 0xd14366422f859a 0x190442e4a93869e))) (q (q (w 0x336e591841299b3 0x12a42588a151085 0x337e0548b9e99bb 0x84a670c3a507d5) (w 0x41394ce393e2 0x13a44da4ce58462 0x339e052894e936b 0x249a305c47d0c15)) (q (w 0x2f546094ce984ea 0x33b622b85b099d7 0x28ca677c53f0d19 0x313a678c85f122a) (w 0x32e43af4c4f846e 0x2d44764cf38ff2 0x33de231860499eb 0x33e6486846911ed))))))) (q (q (q (q (q (q (w 0x2a0c460846b19e9 0x33d652c84130886 0x2b7c67dc6ed0b4d 0x215439f877b19fb) (w 0x6d40e481c50376 0x13aa67fc1c10ebe 0x238a680c65514d6 0x54c0aa877b03ee)) (q (w 0x296625f8a589a07 0x340e0ae8d0310a5 0x3416331836d0d19 0x1b0a683c2251175) (w 0x12fc376411b8236 0x21643078ce88d87 0x2592674c85b0c26 0xa640cc49658cae))) (q (q (w 0x177c03f88589a13 0x208c35f8cd680ff 0x33ee3068cfa9a17 0x216411b85b31645) (w 0x183420989dd1a1b 0x263e35d898e9a1f 0x2154688c6c107dd 0x245459e4d138756)) (q (w 0x215436086a10cbe 0x197c66b4d159046 0x197c4ad885e9a2f 0x21543af87f90cae) (w 0x346e1c183309a33 0x197c3504d1d8d6a 0x34865ce84129a3f 0x1b1c42d86131a1a)))) (q (q (q (w 0x33a435086650cce 0xe9461c885499d3 0x343624386ec9873 0x1a7461c81f119f5) (w 0x197c519885e9873 0x30e61d288231872 0x348e518860d16bd 0xcfc48a865f0d1a)) (q (w 0x343c3634c399872 0x245435d8b7110b6 0x197c332866710be 0x208c35086a30cae) (w 0x1afc1f84c399872 0x33a41d28cb89a1f 0x33a63af87f90d56 0x32e41d28d190d41))) (q (q (w 0x1fe43af88550d82 0x34964f985a29a33 0x349e1d28cf30f31 0x349c694c6bf10b5) (w 0x326468e8cf29a4f 0x33ce3fc875f0692 0x110c4fa82bb1181 0x2e9c2d18cf50a92)) (q (w 0x33cc48688f713e6 0x197c332885f0d76 0x33a468c8d270d42 0x208c61c880f0f32) (w 0x1dec689882293eb 0x197c6784c39901e 0x120c451884299d3 0x1cfc2ee8b5f14a6))))) (q (q (q (q (w 0x342c16b8c890d1a 0xf3461c832110b6 0x215434e8609053e 0x1dec41183ab1a2a) (w 0x21543608d17101e 0x203c3bd88230756 0x1dec1d58cd69147 0x1aec4fa8823101e)) (q (w 0xf341908cef10be 0x208c350869d053e 0x33a43cc89f51146 0x27d43bd88230756) (w 0x1b0426f48a3901e 0x169c02585a889bf 0xeac6948cb89873 0x208c3cc877b0ebe))) (q (q (w 0x1fe440789f51146 0x13de27b865c9147 0x216a32ec6dd0d95 0x2c4c42e49f58c2a) (w 0x335e0f888fc9627 0x30aa674c129121a 0x1aec42a885f03e2 0x2ebc3634cef8d82)) (q (w 0x21644588b710a32 0x33c642d86130c4a 0x2bac1f683ef122a 0x33c2679c6ab1046) (w 0xfb41f789150cd6 0x33c6355882319e6 0x7c447e89f51085 0x19ea4faccf110aa)))) (q (q (q (w 0x217c48a83f10c46 0x195c42d86ab1046 0x2eba678c3a50d42 0x184c42c8b9d16be) (w 0x33c433586c710b6 0x27d41d286a116e2 0x33c65af868e93eb 0x33a44fa8cef1625)) (q (w 0x228c3cc8823101e 0x3161d580c493eb 0x1e6441189f50ef6 0x228c42e82f30d2a) (w 0x21724fac80f0ff2 0x1fe440782f31146 0x1e6464c8bc89147 0x27d4411875f0ff2))) (q (q (w 0x90415e48a39146 0x1e6467f88a293eb 0x1322451c3e11046 0x2c4e2d385a90a6e) (w 0x177c30489930cf5 0x1adc4ee499393ce 0x33a634a885c9793 0x30a2677c3c50d8d)) (q (w 0x33ce34a885d0c1e 0xf8c451c3d31145 0x11a4490897099eb 0x257632b895c9243) (w 0x2662685c2cd10b5 0x45c08d4d138552 0x34562d785c88237 0x9c4114822712c1)))))) (q (q (q (q (q (w 0x1bbc1114d1784de 0x2cf63608b3c9a33 0x1b0468ecd0b07d5 0x349e4118855122a) (w 0x186c42a86c11941 0x2474691875e9943 0x342c1f5833f0692 0x349c650869510ba)) (q (w 0x228c3f087f9101e 0x328642a88230d82 0x1f84691c61710b5 0x4a435a8d2b9146) (w 0x34be42a86c11a5b 0x349e4518d270fc1 0x31361128b231899 0x88c32084f70c89))) (q (q (w 0x1b2c36686ef0e42 0x1c8669186b489ef 0x2174691c5b300e1 0x21646938d2f0d2a) (w 0x3286411880f1942 0x16cc32789650bad 0x349e697882292cb 0x21642d98d071645)) (q (w 0x183442d841309a2 0x1a8435186650c12 0x349c34a838310ba 0x228c3f087f910be) (w 0x208c4078ca1074a 0x1b0409487209a0f 0x197c42e472190aa 0x341c39086950d42)))) (q (q (q (w 0x203c4118ca1074a 0x33ba390c8a30fc2 0xf543cc4ca18782 0x217c35c8d2c99df) (w 0xb1442d4d0790aa 0x34b60468cee9a4f 0x196a697c5df10b5 0x16bc29586f90e3a)) (q (w 0x1ae42e4867b0cfe 0x196e176822b10be 0x349c4b0809319dd 0x20d415982ad1a5a) (w 0x217c1a787bd10ae 0x34bc1c3865b0456 0x215439086af0d2a 0x217c40788a30fc2))) (q (q (w 0x8ac197434f8ff2 0xd3c45187e10ff2 0x1c3c68a434f9a0e 0xab4693865b9526) (w 0x1c7611587bd10ae 0xd3c38e826f0cb5 0x1ef442b822b1a5e 0x217c45187e10ff2)) (q (w 0x203c68386950d5e 0x15940338970869f 0x2644218469128e 0x210a38ec5b30fc2) (w 0x115c234885b0b62 0x2154159826d128e 0x217434b88530d5e 0x1e6438e87e10d2a))))) (q (q (q (q (w 0xd3c42c872107aa 0x1a5c429869510ba 0x31344518d07101e 0xd3c42c85b316d6) (w 0x1a5c34a885310ba 0x216a1a7c80f1a0e 0x1f84094885516f6 0x234364471d9146)) (q (w 0x33cc3634a938126 0x2dee1b683731942 0x8ac5bd8b8b1911 0x1c469185ad10b2) (w 0x185c38e869510ba 0x1fe4407834f10b6 0xd3e39088a30fc2 0x347a38ec6650d41))) (q (q (w 0x1aec68e4721874a 0x2a4c4ef87989717 0xab2626c7bd106a 0x8ac30d83811a16) (w 0xe0611588bb1716 0x217c41189151715 0x22a25c5c8a30fc2 0x104c62385f1194a)) (q (w 0x21645b8860d0d8e 0x1f8442f89150702 0x199c33286a31146 0x208c1d5877b0d42) (w 0x21745c583a5069e 0x33be40787f905e6 0x336e2d9866519b5 0x1b2c377822319b2)))) (w 0x215c45d8225044e 0x183432b88590f7a 0xe061c086a30d42 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,12953460790),(13,10847144907794660253719),(14,11677712430),(27,9135377725378476221837874714749569226125850320910),(34,954875282531164297),(37,14564335804),(41,4243161012903637934105),(46,133606166216734),(47,111611974123661),(55,16616688715103144019930474951534026758),(56,136905506963638),(61,7564029863616033464461),(63,73753440915819464208752726),(85,7084337941660231131200),(88,4058747620859629396006),(91,58337349238422802915295372),(97,14027432106),(98,4501298320399858393117),(99,5903674262249538740366),(141,117570471175457090184601610),(146,716156463526002742),(148,1835103),(149,75263934283211826116313222),(150,100066162573463),(152,508966138433773641),(192,981886983952629915),(193,1013426478418354376),(213,1013427028307992727),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(266,14905419600110310195234),(267,92918531571846),(268,95117554827398),(269,99515601338502),(273,23757373539),(278,100061933912095),(279,67959377732548736767129122161207558176),(280,10847144912192706764806),(290,819750800968704134),(291,1035923583082487942),(292,1035927981128999046),(293,1035927981531652230),(305,515041091202301341315915432076),(313,1342104577746755594),(316,927828393247850606),(320,837765199746654346),(324,123159329751184),(327,1837532977048485940),(329,1013423729169260689),(333,1450157),(336,136903694680245),(370,105564995960976),(371,123709554942107),(372,864790646137094288),(379,2312442300355490579888528234397714),(381,8560262128886417915934),(384,9150404799260976144438),(385,837769598330101906),(386,1089973376620331187),(387,1089971177462849682),(388,1089973376486105234),(394,21270102386402460536704071311141961794),(403,1121523863249158325),(423,123157786050646),(425,4722659249284574347289),(432,869296444452053046),(433,1121520016837714127),(446,1116998273120706712),(448,2096436126563253877697333094985728277646532652),(459,136355079921832),(460,1094498968963555515),(511,75264635255000071962632344),(517,14794739153262386675778),(527,16711647413),(543,1094498969366208720),(552,977373487780929670),(557,2028466291749516073564784185065478),(558,30226244894692669982834698),(559,1486237360156401674),(569,114363102503110),(575,65288783476248604570755208),(578,106108710928407),(581,38689684907728951159545881),(582,16308994229),(612,123709286916241),(616,4464621031976145002543),(617,553996086386753568),(623,436884901942657053),(624,12470512453668838203410),(635,20273161109629445595854597023460556834),(675,136354476007576),(677,123708950970513),(682,134704872988879),(700,247616118703174372530829410332),(705,549499634188820511),(706,517963990832963654),(707,1117015863091470423),(708,396364600662286361),(713,1117025762723463348),(714,1022377595532795942),(716,114363101986955),(727,23757471843),(728,508960089509019662),(730,16242229475),(739,136355079987377),(752,436896998114123801),(754,7600878243190485016591),(755,1040451924406165705),(756,13282160193960348811304),(757,13282196222757367775272),(773,32946918352194336587268140),(776,136354475475033),(783,14905473675745324285998),(794,1117026313754443974),(801,36876517660835281210138679),(804,134704335896755),(813,164715609319996730430846755605822910545954),(814,10884029392041627942946),(822,1121515068766748853),(827,2454451369739769748374696365522976),(834,1121526065225236665),(844,1837536275583418426),(856,1089990967195295774),(857,124259512475818),(865,1013429227197423769),(866,1035941727305842822),(867,98967590600790),(868,14942159955973048975366),(869,14315123789751604543522),(870,15089887040847405711394),(871,869298093518282912),(872,14499591230488700059682),(873,14794739135668052885538),(874,32946918275615548856664098),(875,14295670941),(876,1801507478564454458),(877,120410416038027),(878,3186983),(879,112163609288861),(880,14905428604010761609222),(881,3186987),(883,14315123807345938333762),(884,11695686131284848214050),(885,711649014735487006),(886,123709622419609),(887,3187043),(888,14647165200672710262850),(889,517963990832963606),(890,14942313105852063088706),(891,15052993570294320398402),(892,3285347),(893,3187019),(899,1035908187906162790),(900,1089951383434608754),(901,80273610948720),(902,1094505015002120238),(906,2434149150677748454006948261855266),(907,4058747597217511890986),(908,37178785752499914044407826),(909,414381198463688735),(910,16309199036),(911,136904768422069),(912,16712097853),(913,508942495175229478),(914,15838961803),(915,4722803380417313628177),(916,396364600662482975),(917,15839437011),(921,5030592236878368648374384331653216),(936,684627416971264024),(952,1121523315305357481),(965,918845935957803149),(966,117112015798416),(980,1013427025824710702),(981,116009685147786),(983,819735405792378934),(985,837749804301860922),(987,864771402066083904),(989,927821796849270862),(991,113260301770782),(993,981864992377716826),(994,1008886590141939808),(996,133606502326483),(998,38690090862208707044286513),(1000,3579091738697908314141),(1002,1099011914909565140),(1004,6715331001493094449206),(1009,8707772990391998341134),(1010,120406859178123),(1011,1094495119867068563),(1012,119309226336310),(1091,864786795631353905),(1092,508960089509019718),(1093,126457662546031),(1094,119311240405195),(1095,113813011112078),(1096,1999053),(1097,15436464239),(1098,4058499894839557218321),(1099,4722659247634904252433),(1100,4058747620858488348719),(1101,9150621011627119288416),(1102,4722659249284238802973),(1103,6420237140058287759494),(1104,113813211979918),(1105,102266796630102),(1106,4722875425365424341009),(1107,38689795484593006445797393),(1108,133606233923782),(1109,936862535436583047),(1110,4722911454161906434073),(1111,4722803380417380745247),(1112,436897547735801887),(1113,8486484160886587252763),(1114,576521231751929915),(1115,1035907085978312785),(1116,576527830096863326),(1117,544971292731129894),(1118,14698561743),(1119,1117019716349132998),(1120,977397681265098894),(1121,116562259992721),(1122,136904835801293),(1123,1103515515207966922),(1124,1103515515208032458),(1125,4722875425365424463904),(1126,981870488190722141),(1127,702623118883528763),(1128,16376144033),(1129,1094495119666118810),(1130,1008911880251637793),(1131,1094477525801844870),(1132,4169459592354651783206),(1133,4464621033075656671270),(1134,4722911480553876947000),(1135,837771247731761298),(1136,16375980203),(1137,123709756276890),(1138,12876277769596593307714),(1139,136905506832562),(1140,103914385440826),(1141,12952387614),(1142,80273610948694),(1143,819754099772031030),(1144,55314591967526261657600136),(1145,851267201528234014),(1146,4722803382616404000799),(1147,14631026783),(1148,707150362641645626),(1149,2028448957264014187371642338213922),(1150,123708950970521),(1151,927825092632322126),(1152,8302016705859263610958),(1153,14631419999),(1154,6862837375892594237487),(1155,11031603344631304355874),(1156,12885680192),(1157,8301989711202151415872),(1158,13825720415),(1159,4058752127208773836847),(1160,8302021240798932779168),(1161,517946396431925270),(1162,1116998272918667321),(1163,1117015865104736310),(1164,9150593972441799458873),(1165,120406859243667),(1166,136905506881720),(1167,133605360877715),(1168,8338914723447048618143),(1169,7084265876919165763648),(1170,136905506963634),(1171,133606502359210),(1172,36876480672772091640733722),(1173,136905507012824),(1174,136352327802993),(1175,16644833409),(1176,75263159357832243644145800),(1177,6420115526370372026400),(1178,9150404751430072582169),(1179,8929233021562488823895),(1180,1035941174596984862),(1181,8486340029205837258813),(1182,8929061886975671803965),(1183,927847088032440384),(1184,136350046027871),(1185,2454451369739769748374696365514784),(1186,98968060395688),(1187,133606166577322),(1188,13557538989),(1189,123159598211216),(1190,544983387358937113),(1191,1040445877024571527),(1192,14630510679),(1193,4722911482202070384665),(1194,517946946456313882),(1195,1116998273120780461),(1196,8486484158686758821927),(1197,544999333096251417),(1198,9039454098500715241527),(1199,113808983597127),(1200,16616688732438838669006218255830958086),(1201,15168282794),(1202,73450766739082777904226360),(1203,252231818252902425),(1204,38689795687284131097870353),(1205,936862532081139847),(1206,7711315545692685828144),(1207,544965794031935510),(1208,1017924578943811722),(1209,292764214899187734),(1210,4722911466807431200800),(1211,8523413684425008275478),(1212,1116976274834137143),(1213,1089991520911253706),(1214,463901551636111382),(1215,4722911482202070376473),(1216,4058747597217444741134),(1217,120410416078987),(1218,15167873163),(1219,120410416398478),(1220,15167774859),(1221,1117027414004408500),(1222,123155973406774),(1223,544971292731113504),(1224,1103448986633388082),(1225,38690090848701209247154224),(1226,4722659249284775673885),(1227,4169256924873861890073),(1228,517946396499173414),(1229,1998909),(1230,958525),(1231,38689795687281930933903407),(1232,7084261359569871495198),(1233,4501523521823851372599),(1234,8744333213820420489264),(1235,4169459582458711384078),(1236,4058747597217511890958),(1237,252231819058208793),(1238,544965794837291033),(1239,517946396499173398),(1240,83016886444070),(1241,14295916732),(1242,133605361148051),(1243,1933493),(1244,1998957),(1245,950326599302791218),(1246,134706416476306),(1247,58336906516558436010918024),(1248,851250702679670816),(1249,120410617798810),(1250,4169392038360845123601),(1251,16376144059),(1252,16711852220),(1253,7416487435123968778406),(1254,95667175825457),(1255,79169199677487),(1256,4464621029226829250616),(1257,508960090381475872),(1258,9150449786876590481433),(1259,1040445877025054862),(1260,114363102093451),(1261,986402681496617099),(1262,4722911482203815600184),(1263,123709018071185),(1264,134704738697416),(1265,1049399193229639718),(1266,136903694032953),(1267,38690090848701209583083568),(1268,1121530463070650568),(1269,123709018071197),(1270,136904298930380),(1271,119311240364231),(1272,14698496147),(1273,123709286916303),(1274,8523188491806907154567),(1275,4169459582458442948622),(1276,15101141152),(1277,1933373),(1278,124807925784691),(1279,113259362115600),(1280,113261375381550),(1281,13825343583),(1282,463901001544753174),(1283,508963937799643153),(1284,3505174138220385083409),(1285,119310837670022),(1286,4169401061505165950993),(1287,14698520730),(1288,133605361361050),(1289,553978492321464352),(1290,120410483581126),(1291,136905573990569),(1292,6715263390866586460175),(1293,1067468024075223221),(1294,977397131509285006),(1295,553991138517336086),(1296,6973675491067398676618),(1297,133055605579983),(1298,123708817023121),(1299,2028466290842674116885172300431366),(1300,127007620407462),(1301,134156727935186),(1302,4501275802401184669725),(1303,1999021),(1304,16712098028),(1305,544971293066723360),(1306,68010047288128319113461917),(1307,1013428677710037149),(1308,549501284328915009),(1309,4722803379867624931353),(1310,4722875425365692776465),(1311,396364601467789343),(1312,436899197540114461),(1313,58032903917492130325921817),(1314,436896997308620825),(1315,576527828821598255),(1316,133055605498061),(1317,4722911475605067800601),(1318,15168282826),(1319,15168299213),(1320,544999334170386520),(1321,508966138500882511),(1322,436896997308817433),(1323,4722875425365692899360),(1324,1035951624051876045),(1325,38689205319406831901335581),(1326,136905037021384),(1327,38690090776634817505730592),(1328,1035925232752582790),(1329,117269494144196338226946082),(1330,8043735295270669844679),(1331,69521204522110359302250644),(1332,544997684231815238),(1333,133605831123122),(1334,508960090113040416),(1335,123708951240857),(1336,1121529913046376658),(1337,15839109291),(1338,1035923580397764702),(1339,122105197422654854925770786),(1340,289712427268365160154757873716),(1341,113813010128967),(1342,114363102478471),(1343,123616834470152191827386402),(1344,936862535235461255),(1345,1035947225267167434),(1346,113813212225681),(1347,38689795687284131098124336),(1348,396364601467985990),(1349,149740858701929592713018559943918014218306),(1350,15101263953),(1351,36875705900513246224801823),(1352,133605831155925),(1353,122406174417886809864421391),(1354,1121523315976634537),(1355,6936750478822166659216),(1356,1089991520911220938),(1357,130307229155533),(1358,4722911454162711740441),(1359,127004197142558),(1360,38689795687284129957158929),(1361,136355683926216),(1362,1121530463943188665),(1363,1121523315976364201),(1364,1121529913046130869),(1365,14698561741),(1366,1094502268303687880),(1367,1044962122311254216),(1368,1040455772629491847),(1369,1089991520575693005),(1370,100063007858742),(1371,126457797533901),(1372,120410617421983),(1373,1121530463070388391),(1374,508950193568473105),(1375,4058644027621698166801),(1376,391843957598208031),(1377,4169428084752130891850),(1378,3468402267055859392541),(1379,1062973771504795852),(1380,16309387477),(1381,932325396946477102),(1382,851278747542053002),(1383,8560329705972183711912),(1384,4722659247085215547417),(1385,4169401061505165942801),(1386,436897548205604886),(1387,3579091739248066830368),(1388,4722875442959758254112),(1389,4722875449008146145360),(1390,123709018054801),(1391,123708816728209),(1392,932356186829086859),(1393,1103448436743397464),(1394,15839223965),(1395,15839273147),(1396,119861331779730),(1397,16376045725),(1398,508942495779250208),(1399,576523981604765787),(1400,1121529363223503065),(1401,16308936861),(1402,133606166700245),(1403,544983389170819097),(1404,1098948682185048096),(1405,1121523315976560841),(1406,66196547869191843556491296),(1407,16376094877),(1408,4169432588351288246319),(1409,126456051916854),(1410,2271889873848535090615370251567138),(1411,534854176828936409132123234440),(1412,136354476007629),(1413,1121523865061089449),(1414,833236304170188832),(1415,1094495119531794579),(1416,120410415939655),(1417,123705796796561),(1418,1044962122311000233),(1419,120897083507512086381625426),(1420,14697521227),(1421,136355684122836),(1422,64080005226082965445083276),(1423,1117025762723635405),(1424,133605830910133),(1425,127008761258150),(1426,3579091739248066830365),(1427,891355518376336011034943488072),(1428,15839273117),(1429,936862535503929483),(1430,851282596369686674),(1431,136355684122841),(1432,1022384193407967282),(1433,133606502359242),(1434,133605830860978),(1435,133605830877365),(1436,67959012582317134502898406325194252306),(1437,1044962122311344334),(1438,436884902009831455),(1439,851282595832750218),(1440,14698102923),(1441,14698373259),(1442,15839223963),(1443,14698520763),(1444,113261912383542),(1445,124259512434827),(1446,38689795628729638756933664),(1447,833236304170287136),(1448,133055605539018),(1449,133055605539021),(1450,16242139341),(1451,6936791011218813034636),(1452,837770147548979338),(1453,124258774278283),(1454,576525078096183328),(1455,136903761952921),(1456,1121529912375042229),(1457,1654957),(1458,1121523865061171353),(1459,120410617389203),(1460,136904768413877),(1461,15168397517),(1462,1532077),(1463,16711639221),(1464,1417373),(1465,53199119357155448965939336),(1466,1121523315305275561),(1467,65288783422205408773849233),(1468,932356186828923019),(1469,9187347845148519874619),(1470,842261101785809043),(1471,837756402579759239),(1472,1094498968963268755),(1473,16376045747),(1474,549499634189058113),(1475,120411087610063),(1476,116562125742280),(1477,9150449853955188637756),(1478,136904634466517),(1479,7121294492848293650486),(1480,932356186828841099),(1481,4722875446807444717585),(1482,846764701413171340),(1483,16376103085),(1484,4169459600052776591377),(1485,819750800968704143),(1486,1679548),(1487,120410483581070),(1488,1040445326933483655),(1489,1094501717608349900),(1490,1040455772629557383),(1491,133605360902291),(1492,1044962121035997319),(1493,136903761821849),(1494,1121523865060974745),(1495,1121523315305160857),(1496,130306356682952),(1497,61661120465599488792330378),(1498,4501523517975896342554),(1499,1040448076048335047),(1500,5829873742162616893457),(1501,752161614132011022),(1502,1103514961828012178),(1503,14027432124),(1504,544965794031984665),(1505,4722659249834464378905),(1506,4058752127206894788655),(1507,4058639506978097119249),(1508,544999334170386488),(1509,98416425255046),(1510,8966135548799832473746),(1511,1226677109833320969141501487879933566155636742),(1512,91812912316438),(1513,123709286899872),(1514,127008760782983),(1515,8523413684433464967302),(1516,4722659249284238778385),(1517,65288783381671362860073107),(1518,8265082711157211136016),(1519,14698537107),(1520,4169459592354651783182),(1521,120410080534685),(1522,100065759912075),(1523,986404330562715795),(1524,14698537114),(1525,8486511180284925698087),(1526,120410483581063),(1527,120410818969754),(1528,4722659249833927507985),(1529,136904298848416),(1530,136904298856652),(1531,1013424279059169433),(1532,927828394320977935),(1533,4464548966684519170080),(1534,1013430326574571665),(1535,4169459592354651750414),(1536,463919145969926223),(1537,837756402579406875),(1538,569514681883551200008930410510),(1539,7600923336362504347663),(1540,1089970077414260850),(1541,837768498281513018),(1542,810742502202261534),(1543,864790096045736000),(1544,69823103782471361639809159),(1545,1040455772562309254),(1546,133606166544550),(1547,1035933472713662528),(1548,133606233923750),(1549,15168020650),(1550,15168037037),(1551,113256207884305),(1552,4422025854443508082237017520816160),(1553,9150566928848098377817),(1554,8264979100320718872634),(1555,8301958174457740894356),(1556,136905507045564),(1557,136904298463385),(1558,14698127499),(1559,4722875446807511826479),(1560,436884901741330464),(1561,8080619762471717273746),(1562,711635268088307742),(1563,136905036882101),(1564,15101034656),(1565,16711622837),(1566,136905573990581),(1567,16711876789),(1568,4501523521824455581746),(1569,9187577554575019221164),(1570,120410617634973),(1571,133606166700233),(1572,114912388415669),(1573,133606166601930),(1574,1002799441573009949450664296463),(1575,1121523315976298665),(1576,927841585306673206),(1577,136902889504956),(1578,515045623493308057539496787994),(1579,7084252339176946802713),(1580,1117019716348870822),(1581,1062973769357050028),(1582,8265069165717538734161),(1583,9150675058121249792105),(1584,1116991675178483832),(1585,126457729892491),(1586,124806650757288),(1587,6641602578041531351174),(1588,8929151952371149840465),(1589,1116992773347287094),(1590,120410080764061),(1591,391232578466561740325857394718),(1592,136903225057464),(1593,8523413688831578546310),(1594,1035914783298019358),(1595,7600770183740147687454),(1596,38690090776634818378260512),(1597,1121521114201645228),(1598,810742502403670154),(1599,62266321312731442619433038),(1600,927840490828922958),(1601,8486430115490425069607),(1602,981870484633411611),(1603,4058499894839288782865),(1604,136905507012792),(1605,4243188036150669549590),(1606,8929151935873978343439),(1607,83566574952471),(1608,549505682375450718),(1609,1008905284121591904),(1610,711654509138894875),(1611,837756402310529047),(1612,100065758928919),(1613,1035926881885814886),(1614,4665414770292381391469059561095215),(1615,9150620988537844391975),(1616,106115557032022),(1617,4058639521273291726862),(1618,123709555286215),(1619,31133308234819161901359135),(1620,391843957598109727),(1621,391843407506751519),(1622,4722875425365692973103),(1623,4464621008332886630425),(1624,15168135341),(1625,770176012641493030),(1626,6973445782741283438639),(1627,4464575984431777832985),(1628,4722659249834464370713),(1629,8265069139324829949967),(1630,355810761995763743),(1631,864786795630829615),(1632,864792845160399020),(1633,16644055105),(1634,8486213926217247629345),(1635,9187406391946964574286),(1636,1117027412326547608),(1637,3800452665383265624078),(1638,851233660249440288),(1639,711616023278788623),(1640,2373324208112046637570627813646370),(1641,90069032106221259437998118),(1642,124259512172683),(1643,123708950945945),(1645,1103515514872365222),(1646,8080565679139920199761),(1647,986402681496395921),(1648,851250702679736368),(1649,1022437525493465222),(1650,6044886001461046055642087851098151),(1651,1040445877024596103),(1652,133049162055739),(1653,1040455772562309263),(1654,914292853273387022),(1655,9150449853955188637747),(1656,1121523864255791257),(1657,9187325320553313255483),(1658,864793395251626070),(1659,129756265291946),(1660,13624393823),(1661,130307228696729),(1662,1013397887625928849),(1663,47283362340895),(1664,1094498968896159890),(1665,8301904075180340404251),(1666,1121529912375124149),(1668,56826044448500371395133588),(1669,47283362471983),(1670,1067476821309268121),(1671,508942495779258400),(1672,436884902009765920),(1673,34760712756848120325087279),(1675,2028404386284037923464322595741730),(1676,26106183779),(1677,4538173794149170864150),(1679,16712097980),(1680,14228717756),(1681,136905507004598),(1682,123709555376335),(1684,8657748033),(1685,102266796105814),(1687,66527500755030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0266ccc990f31 0xe941d483a719de 0x203c41189151716 0x217c45187e10ff2) (w 0x25c04889608703 0x85462684c71086 0xb1416782c90e7e 0x20d415982ad10b6)) (q (w 0xbc417687bd10ae 0x8ac4b288588123 0x216a04bc85d044a 0xf5467c42ad9326) (w 0x259642e8859128e 0x19ec36684fb051d 0x34bc15682c913a2 0x9bc35a885b12ca))) (q (q (w 0x215c04b809104da 0xbcc17682eb0f7a 0x7fc2a540918ff2 0xa3e35b885a812f) (w 0x29bc64c40918122 0xab61ea8799121a 0x25964f985190b45 0x9e2048c09110bd)) (q (w 0xd443af8a6f07aa 0x34ac0488279851e 0x228c3f087f9101e 0x2461c0885f069e) (w 0x1fe419882ad0d69 0x1fe46958279051e 0x2441c0885f069e 0x9e64d6875e8123)))) (q (q (q (w 0x2cba147c5ad1321 0xab62d485a71a1a 0x14fc1c0c1e70b4d 0x264e69483ea9323) (w 0x2e54353866b0215 0x14d46138489090e 0x16a42d389ed0a7e 0xe941d5877b03c6)) (q (w 0x1f84685899293a3 0x26443af499393a2 0x208c67a89930692 0xd3c45187f9101e) (w 0x328468f49938122 0x22444f649d186e6 0xd3c32f89d1123a 0x169a4e8c9930122))) (q (q (w 0x313629f8b8b83fa 0x1e6468189550ff1 0x1dec1d784f69943 0x30e43de885703ee) (w 0xcd4189834d0456 0x31343af8c99135e 0x19cc3cc8ca1074a 0x21741ea87f905e6)) (q (w 0x203c048899313a2 0x2461a788a30fc2 0x1aa43cc8cff07e1 0x1f8404888231a16) (w 0xfaa4c9c9151146 0x234a4e8cd0b0d52 0x2c8c5b58ba305ce 0x8ac42c85b31242))))) (q (q (q (q (w 0x228c3f087f9044a 0x1a5c429869510ba 0x24861a7880f0122 0x24844e883831175) (w 0x1fe442f89151326 0x1f8440780911046 0x6a41f149219146 0x17e44f685650b4e)) (q (w 0x24840388a310c1a 0x214c34a885d1146 0xd3c40780910d2e 0x264e04389a69243) (w 0x1fa4d3c1ff0e7e 0x217433e867f0cae 0x269c2d3851900ff 0x228c3f082eb070e))) (q (q (w 0x1a5442d86af0d52 0xd3c490885f0122 0x7f413c48a3901e 0x1a841e0830284f3) (w 0x19f403f865701f6 0x1a54490885b0d52 0x169c28c880f0122 0x228c13c807f91c6)) (q (w 0x24434b88530ff2 0x203c1a7892110be 0x2234463891084f3 0x169c2d48ac90d3a) (w 0x1a5442e81fd19f6 0x1fa451c69710a6 0xd4413c879903d6 0x1a5c42987f910be)))) (q (q (q (w 0x24449088a30ebe 0x27b203fc80f069e 0x28c448e82798c1a 0x2174490807f16f6) (w 0x203c1a780910d2a 0x1fa048c3dd00ff 0xf7c3cc434f87be 0xd3e1a787989147)) (q (w 0x231e2348b4b12e1 0x24861af83670d8d 0x269e03f83dd0fc1 0x23b2451c1c91145) (w 0x333442a49d18242 0x2e8e2d98b3696f7 0x208c5bdc2cd16f5 0x18242684c4d934e))) (q (q (w 0x21646268ca18d46 0x269c411885b10be 0x33363068cda989b 0xfbc1d286a30d42) (w 0xb3436086c70476 0x32ca66dc07f1746 0x183c62c8927044a 0x185c2d98cdb043a)) (q (w 0x166a659c85b059a 0x1964295863f09ea 0x12ec38786f70446 0x1a5433b822f096e) (w 0x31342df8cb310ba 0x20d442d8617059a 0x4a440787bd10ae 0x269c41188550d82)))))) (q (q (q (q (q (w 0x2dec42d422390be 0x214a117c9a71046 0x166c2b5844319ba 0x14645af86f70a8a) (w 0x1a2c34786cd0cd2 0x18bc2ee85e3096e 0x1824306862d0262 0xe9c68f85b518b6)) (q (w 0x20d44908d110752 0x4a440787bd10ae 0x216403f88550d82 0x4c467986b48263) (w 0x21543608129101e 0x216c16686170546 0x151422185d88263 0x1b1c3348b5f0476))) (q (q (w 0x24845b4868b0d1e 0x14ae2f68c5289eb 0x1fc351860d09ea 0x178e30786a289eb) (w 0x88c117813109ea 0x30ba098c9a71046 0x150434742238bbe 0x4c2117c3690bda)) (q (w 0x208c42a807f1146 0x13d637685a28263 0x30e22a0c2ff1701 0xd643bd875f03e2) (w 0xfbc1f883a50756 0x2443f08d0b0d76 0x4c4411880f10be 0x196663885a28123)))) (q (q (q (w 0x27245ce89ed0826 0xfbc1f883a5067e 0xf743f08d0b1a52 0x24403f81311046) (w 0x177c3e689e68123 0x27b42d341318d76 0x1f360fd8b128f7b 0x228e0f1816311c5)) (q (w 0x208c0488cff069d 0xd3e03b81a28123 0x1dca490c34b07d9 0x10542ec49a78696) (w 0x2da626b8a3e9627 0x2dee20184070a2d 0x147c28d84b90ded 0xd1c16983f08973))) (q (q (w 0x1e8c02e8c7485a7 0xed637483b49703 0x1ba62cd854f143d 0x2262626c519147d) (w 0x17449c4c538836 0x31d632580709273 0x2b52659c5f30d1d 0x287a66dc4170a3e)) (q (w 0x31e44414cdd89ae 0x1cf4258874698f3 0x14844414c1f983e 0x33be2ce859b097a) (w 0x284a679c5ef0bb1 0x29b44014cf58692 0x1e3a681c7f719f7 0x29b441045e58bca))))) (q (q (q (q (w 0x25e449a87549a0f 0x25e44ea8758926b 0x326408a874e93ab 0x31f60078c7c9a17) (w 0x3436335836f0d19 0x53267bc60d19ed 0x2e243004d1186ee 0x347608e86f29a2b)) (q (w 0x2b02693c61b1351 0xa1c1574d2b8696 0x34b61a38341076a 0x31e2697c4150b09) (w 0x232a63cc7830ade 0xb345434d318696 0x187430b884c9a67 0x1d2c1a587349a6b))) (q (q (w 0x134e25884d29a6f 0x34e6410808b0e71 0x34ee07785090219 0x34f63c1815710cd) (w 0xed253bc6f514ed 0x34fe189828704a2 0x1bda6a0c2870769 0x1e9a6a1c5770aea)) (q (w 0xe3a490c78f1242 0x47417983350556 0xe3415283ee9a8b 0x106c5e242a58d5e) (w 0x3ae07587189a8f 0x1df238cc89d0ef1 0x16e433c489d913a 0x4743fd46798b7a)))) (q (q (q (w 0x1b3425c4d4990a6 0x284e1a08a128973 0x35026a5c1c91861 0xfba6a0c341068e) (w 0x1b044654d2d9a5a 0xaa615483329a9b 0x30426a7c56f0f09 0xe409380a50486)) (q (w 0x354603b819e9823 0x25126a9c04101b5 0x240c24d55863e 0x16cc4494d57800e) (w 0x356e0ae87f09ab3 0x213a6aec6690d19 0xf2c6a84d5f8d2a 0x3586084819a9aa3))) (q (q (w 0x6726b1c107028d 0x32f26b2c1070792 0xd945bb4d67993e 0x183c1e58c2896ef) (w 0x35ae28c86f29ad3 0x53a698c6bb1a61 0x1afc52b4d6d805e 0xa9635582a49adf)) (q (w 0x1cba6b8c041028d 0x1a326b9c1d503ba 0x19fa6bac36f0cc6 0x35de360834b0a42) (w 0x1e1a6bcc6ef14c5 0xd2c42849a7934e 0xf246054d7b8fee 0x4240a54d7d8796))))))) (q (q (q (q (q (q (w 0x443854d7f8a72 0x31026c0c00f0016 0x20f447d4d8385e6 0x53a47dc7cb10ea) (w 0x10545eb4d8586f6 0x36261bb8c649b0f 0x3456209860d1a29 0x20226c5c1bd0eed)) (q (w 0x6f43ba4d8d8d2a 0x36460de87789b1f 0x205c40c89dd1039 0x106c2908ad493bb) (w 0x6f40e3872e9b27 0x365e01781489b2b 0xb8a6ccc9451a01 0x1cc26cdc21f0442))) (q (q (w 0x1e425dccd951772 0x20626cac80d0132 0x1a543d24905920a 0x1e4434b879a9b3b) (w 0x120402184cc9b3f 0x1dfa6d0c0e101b6 0x1a5c40d4da38372 0x70c3ac4da58d26)) (q (w 0x1a544344da78392 0x1d3a6d4cda51022 0x1d5a6d5c1c903b6 0x1daa6d6c7610d2e) (w 0x1fc26d7c7610d26 0x1ba26d8c7fb0d2e 0x1ba608986b50a46 0x36626d9c3c9181d)))) (q (q (q (w 0x1f0a6ccc01118ca 0x36d6008800f0016 0x21ea6dbcdaf0d69 0x14c440e4db98836) (w 0x251c14a8b329b77 0x36ee6dd87569b7b 0x36fe0f982dd0801 0x25c26e0c3bf1811)) (q (w 0x25144924dc388d2 0x2a442f985449b8b 0x16222a2cc89123a 0x13f418a4a918836) (w 0x371e52884bb08f2 0x22026dfc3c31b7d 0x9fc3034dc993a6 0x3c0058c669b97))) (q (q (w 0x2e5e1e28b9698cf 0x373640686971089 0x178a55dc65f1575 0x30944084dcf878a) (w 0x7ce0f9819c9ba3 0x177c5fd8dc70b35 0x12f41678c2e9b8f 0xcc1234dd38bbe)) (q (w 0x375e674880e9bab 0x216a6ecc20f0c0d 0x307a6edc7690a46 0x203a6eec4a9094a) (w 0x1d226efc7570a46 0xca469d4c8d991a 0x32fe1518cbe9a77 0x35f2685c32d1a15))))) (q (q (q (q (w 0x162c6654d7d877a 0x1f462be87d09997 0x297a653c58b194d 0x1adc4f345818b02) (w 0x297e30c8c5293cf 0x1c52629c6b71ba5 0x1a4c32147158b72 0x182e2dd860a8c87)) (q (w 0x33f268bc2091a2d 0x18746994cfd83da 0x15f62be8a5a9a67 0x225a52dc1c517e1) (w 0x18646a34dd3838a 0x360e3498d829a8f 0x4c26f0c6b90cf9 0x8244b041318c26))) (q (q (w 0x163e2c78a4692c3 0x31e22bfc57f19dd 0x19e418a4a478b1a 0xde1038036862b) (w 0x279a2c0c6b90b01 0x1afc69949e78c26 0xa5614a8c7c98f3 0x1e82677c69b0c9d)) (q (w 0x14a43964c7798ee 0x378e2aa878c9a67 0x1a844c586710b46 0x1d2434a87369317) (w 0x379e34a87569bcb 0x1a5c3a04de98ed6 0x21c4fb4deb8e6e 0x37b61df840093ef)))) (q (q (q (w 0x169a6f7c4a91995 0x175440b4df1965e 0x37d625a8cca9be7 0x20d26fbc0f90ca9) (w 0x14844094b7b96f6 0x18644264df9901e 0x1bca445c88b10f6 0x27c43844dfb8a42)) (q (w 0x1d0c6d1879c9bfb 0x14845284bb99772 0x1dac0db87849b47 0x205c34b88649bff) (w 0x31944a2864e9c03 0x22d44324e03972e 0x206430988169c0b 0x21bc309886c9c0f))) (q (q (w 0x36766ce87909c13 0x382e60586951811 0x21c2706c695102d 0x2062707c8130d2a) (w 0x384e4408e118d2a 0x220c42d852110dd 0x385e34a881c9c2b 0x33a46fc4e19910a)) (q (w 0x33a67078e190a42 0x100270dcdf91039 0x11bc2b04e1d85be 0x220c309887e9c3f) (w 0x388e2588cca9c43 0x1d42712c35915d9 0x1e4a713c7b706b2 0x91a714cda71b56)))))) (q (q (q (q (q (w 0x76439c4e2b84ba 0x38c0ca80de83b3 0x38b61ac8de0832b 0x38be40481db0ead) (w 0x2112718c09f18c5 0x371a719c84f0d26 0x2bb41ac87650eb6 0xd643198db68ecb)) (q (w 0x205a3b2caed0eca 0x22d46114db79c0a 0x1d966db87651b76 0x2024611c8b51049) (w 0x1d9400e4db79126 0x166604f85988ecb 0x30bc25484b11b9a 0xb345068a391bd6))) (q (q (w 0x14840484dc78bbe 0x98a6e3cdc71c0b 0x7b403982639aa2 0x212c25488b7013e) (w 0x29043c0859f0962 0x1d946e388651c0a 0x7444983d11b6e 0x357c406476587ae)) (q (w 0x357e536884a916f 0x104a3b2cb410ec9 0x98c26284c11ac2 0x1e82131c073013e) (w 0x98c3cb84b10446 0xf7c71488d50ede 0x358616681d50392 0x6d400e85911b6e)))) (q (q (q (w 0x7660ec87589b6f 0x368425882bf0445 0x98c2b2882100ca 0x1e4c0de877700e6) (w 0x20ac1ef8e2911aa 0x36dc0da801d0b22 0xf443b281b51ac2 0x1961eb801d0b22)) (q (w 0x20947028be91a0d 0x98e1e88809116a 0x1046a88db30339 0x1dc1e581988ecb) (w 0x51c1ae83650022 0x6f43bb81030eca 0x38a446a87930242 0x1edc13181b507be))) (q (q (w 0xf5c449859107a2 0x1a5c3e1426380ca 0x7b40a347658f66 0x1a5c44e47b38206) (w 0xcf471587b31842 0x36b43b282ff0242 0x37a23e1cda91bd6 0x2276713875d0fce)) (q (w 0x30860908be90f75 0x3586108820d0679 0x1f9c6d0c5b51b85 0x115409e80e28fcf) (w 0x10c123825f14c2 0x234c19e842f0202 0x213c50782ff09d2 0x2f4406873d0d2a))))) (q (q (q (q (w 0x22746108d610fce 0xd6425484b10f86 0x2bb45068c2f067e 0xf7c51c85df059a) (w 0x4061e88e05003a 0x1a54432891f10f9 0x205c3838a390d2e 0x1941eb88930202)) (q (w 0xf7c375410184c6 0x6741e48010827b 0x10be08180411aa2 0x23543b781210f66) (w 0xcfc09e83df1c52 0x177c0da85910cfe 0xf7c3d082230b2e 0xb3408081d50392))) (q (q (w 0x741e8806504c6 0x12c42cc882080cb 0x283439c859f0952 0x22f441241019c0a) (w 0x3f45a68821116a 0x98e5718650827b 0x4043db8e050279 0x1a5c53a41019012)) (q (w 0x6f43bb816b104a 0x40440483df0f26 0x362c3c9413d9126 0x308c0b881670b2f) (w 0x2024080813d0f6e 0x224c51c41019126 0xf441eb80650202 0x1f9e6e38e00827b)))) (q (q (q (w 0x24450f84d70ac1 0x1cf244ec3d1021e 0x38ac06f4b4d973e 0x192c19e4a6194c2) (w 0x1a5442786070ac2 0x2d3453084a3101a 0xcfc25484b1113a 0x177c5768a0d185e)) (q (w 0x19c02d8069059a 0x404030813d0fce 0xf44449801d07ae 0x24ec1f7489d80ca) (w 0x1f9c0b582cd113a 0x741eb8101027a 0x381403283d11126 0x1f0a3f3c3d107ae))) (q (q (w 0x2834576833f06b2 0x1f0e00e82cd1c0a 0x287c44ec4d71179 0x3d43a887bb13a2) (w 0x98c6d049d1821e 0x98c38c880c84c7 0x98e0be80fb01fa 0xf7c13181671ac1)) (q (w 0xcfc1ac84b113a2 0xb342ef8aed185e 0x3f445e8d5e84c7 0x381400e82630e0e) (w 0x4043f3813d0f86 0x98e1e883d700ca 0xf7c6cf816b0edd 0x1bac0b3876e8e33)))))))) (q (q (q (q (q (q (q (w 0x4f438c83df1b3e 0x40413181d50392 0x1961eb83d100ca 0x1ad434b8b4110cd) (w 0x1941eb88191126 0x12ac2ba8a768203 0x1f2c1f788b10b36 0x38541d58875107a)) (q (w 0x21341f6858106aa 0x1e8c3c183ab18c6 0x1a5c433817502d6 0x1644080806114ea) (w 0x20641e8882d003a 0x2202080c3d700ca 0x1a5c34a8867123e 0x4f638588190d6a))) (q (q (w 0xf342b085f90d45 0xcfc19e8247043a 0x1e0c33383ab1466 0x22040b386550ca2) (w 0x1ad434b869510ce 0x4f407d80f501fa 0x20b444981010e16 0x1941eb881907a2)) (q (w 0x4f61ef87a28203 0x19441681010392 0x9f466a406587a2 0x167c31283f08203) (w 0x202434b882484c7 0x1f0e34a880c8e33 0x1dba131c2630d69 0x165e2cb81d50392)))) (q (q (q (w 0x1f9e41081c90f2d 0x274641581c90f41 0x11460a58451028d 0x29863db81c90dd5) (w 0x219a53ac1c90e31 0x19253bc8190d2e 0x22e4441406587ba 0x207245cc06510fe)) (q (w 0x1fba5a6c69707ae 0x2d0443547ef87ba 0x2d344354c21969a 0xf5c48f8e18969b) (w 0x1946108013169a 0x2646654b4d9172 0x318c42884b10fde 0x5d43d3887f10be))) (q (q (w 0x1fba610c88300c2 0xeac1e8883114ae 0x308400981670f0e 0xf5c40e869710d6) (w 0x20c44418b4d1172 0x1e9a3f7c3d100ca 0x20c43f781c907be 0x2caa032c3d100ca)) (q (w 0x10406f47ef80d6 0x2cae1eb8da89173 0x22e63a488b90ed5 0x2e0a5a6c1ed0295) (w 0x111c0a64b83863e 0x305c41044478886 0x1a403086c49843 0x10b6223842c80d3))))) (q (q (q (q (w 0x1952223c3210799 0x1cb2611c0fb01fa 0x303a66ac1dd03b6 0x29d46cf4d5f8392) (w 0x358627f841294eb 0x35cc3bb81d30e71 0x35ce22b8ca283a7 0x24326c5c3df11ed)) (q (w 0x138c4f94da187be 0x28bc1e686a09b67 0x4a26e3c65f1b6f 0x11844f64e058b4e) (w 0x25c421385b49c4f 0x38ae0038469130e 0x169c71ac18b0d41 0x15945c3855516fe))) (q (q (w 0x4a42348a7d13e6 0x38de1eb83df121a 0x362a71cc1c10eb9 0x338c6e14e379c6e) (w 0xf742348e3707ae 0x370c03485649b87 0x36866d08e3708d2 0x362a6e1c5a30251)) (q (w 0xd641f54d8b9b42 0x23b42c686ea9b43 0x216c2c687a291db 0x38ee1ee89709c6f) (w 0x38f6208848316a1 0x362a71fc46b13b5 0x2442c68a2300ba 0x23dc48683d707a2)))) (q (q (q (w 0x1761ef81290b46 0x1e426c5c2cd0c59 0x1d3a407c80f0b1a 0x6d40eb8e050dda) (w 0x16343988afd0252 0xf4444389090122 0x38dc1eb89f307ba 0x12fc26386ad11ee)) (q (w 0x176094805d121a 0x27cc57ec4e31179 0x1761ef805c9c0b 0x1e3a5a2cb450ac9) (w 0x2a62116c05d045a 0x4a42d1890d19f2 0x1cfc2c687309533 0x24241a589c49c83))) (q (q (w 0x16344aa87a4938b 0x8b402e807f101e 0xedc4e2458d82a6 0x159435083a50b1a) (w 0x169c0da8cf90aaa 0x38dc11689411446 0x2a642638e4113e6 0x1632116c129121a)) (q (w 0x1a842b283a5072a 0x27cc116866919f2 0x23dc094890d1532 0x27c453e88ec845b) (w 0x33622c6c90d1c7e 0x36cc2c6480f9a16 0x4a44868cf9117a 0x1d72116c8f7045a)))))) (q (q (q (q (q (w 0x75c3b4458d8a52 0xf6c03f48ed8e8e 0x8b402e895111ef 0x152427f8ab9121b) (w 0x4a411685a903ce 0x85c62c49419b86 0x5d45a04951841a 0x288e0e683f0938b)) (q (w 0x2a663bd858b0ef1 0xb2c3fb8a090eb9 0xf8403f8a010b16 0x7ac4ff890907b6) (w 0x17409481e703d2 0xa6404149ff845a 0x25044fc81288107 0x6b45cf4a0993fe))) (q (q (w 0x110c0d688c09573 0x28244a0840f0b46 0xfc24a0c129045a 0x16a40944a09926a) (w 0x162c3fb49419282 0x1d7a02ec05d0ff2 0x2f0a2c5c75d0b16 0x347c02e858b074a)) (q (w 0x7ac48481b50d5a 0x2504094822d03ce 0x2d0455c890c9683 0x389c5a84ab9845a) (w 0x25042d1853513fe 0x16a44868ab90252 0xffc68f49418252 0x5cc38549ff8cbe)))) (q (q (q (w 0xf6c40c416f82de 0x8b4451812882e7 0x42e079810a9573 0x4325a0c427130d) (w 0x2f0e0a4814f0646 0xd2454c82cd1445 0x162c55c8a031402 0xf541f0890900ba)) (q (w 0x176481822d0d5a 0x223444886471499 0x169c3c684cf1222 0x1740f387cd13f2) (w 0x4a44818941045a 0xab457885a68b17 0x240c2c5805d03ce 0xb9a02ec129045a))) (q (q (w 0x11a42b289f3170e 0x8b44a0805d121a 0x7343ba405d8252 0x17435a41298eae) (w 0xb9e4ea87f2845b 0x162e0e281bb0e5d 0x1cda356c05d151d 0x7d44048757114e)) (q (w 0x1ad60da81f703e2 0x2092397c7e7108d 0x1742ce47e78392 0x1f9e3f3879a8b3b) (w 0x229e3cd81bb0ef9 0x1ddc3ac81b70f25 0x24260e0874c9207 0x166a486c05d1589))))) (q (q (q (q (w 0x7244e9459b80ba 0x28061a889769283 0x33543b181d70e85 0x288e3f388609407) (w 0x186641086191055 0x16a2526c2cf1a4d 0x6ec4844a8f83ee 0x2a661ef87f29213)) (q (w 0x2ae642284b110cd 0x16aa2acc05d0ab1 0x2bc62658ac583f6 0x20843cb81c50e79) (w 0x24b4661882c8e7b 0x1dfc0dd879c925b 0x22d2661c597104e 0x12c43d148b580ba))) (q (q (w 0x1a5c3564cd58f2e 0x2a9632f8aa48d5b 0x336635e86c11059 0x76650181d9104d) (w 0x33e642886b71099 0x342e43586b710cd 0x36ce3d386b70f45 0x370e43f86b710f5)) (q (w 0x389e18188df08fd 0x38de35b84b50e95 0x390634b8c950715 0x1dba467c8cf1059) (w 0x240c484874f039a 0x2fe465f82ae9207 0x1d1411587349213 0x33ce11b8cf29c87)))) (q (q (q (w 0x200a722c25b0bb1 0xaba723c87b0456 0x662724c2cd1b2a 0x1746484e4b8276) (w 0x1ce465f8bc69923 0x1dbc0e88730978f 0x1e0c0ea886e9c9b 0x3946698886e9c9f)) (q (w 0x394e43981c90f4d 0x39563fe81c90f1d 0x1cd272bc22b12cd 0x31946e24e599732) (w 0x396e0da89c09b8b 0x393272ecaed1031 0x174288458b8b16 0x167e02e859e8a23))) (q (q (w 0x155a2adc05d0ab5 0x17428a455780ba 0x145e02e85168a2b 0x1572289c05d0a25) (w 0x17433b455d80ba 0x125e02e84968cef 0x125224cc05d0931 0x17424d449580ba)) (q (w 0x2b5e02e8ad68937 0x2ce2506c05d1419 0x1745774b3980ba 0x2a2e02e8a8a95df) (w 0x301200ec05d0039 0x1745fd4c0580ba 0x2c9602e8b2497f7 0x1ba25c2c05d1709))))))) (q (q (q (q (q (q (w 0x17451c46e980ba 0x24a602e89289473 0x1925bdc05d16f5 0x174131406580ba) (w 0x250e02e894284c7 0x220202ec05d15a5 0xf543d24ad38d7a 0x19b61b6866c9c9b)) (q (w 0x203e64c880f0f1d 0x145264cc4d70a21 0x105428a4e5f822a 0x398e26b85129cc3) (w 0x1252732c4d70a2d 0x115c24b4e6788ae 0x145a735c5611cd3 0xf4403f4e6d89ba))) (q (q (w 0x39c61e9801c9cdf 0xcca667cccf0e7d 0xf843d2434d869a 0x39d61f0801c9ce7) (w 0x295a73bc3d90039 0xc941bc4e79874a 0x39f61e9882e9cf7 0xf8441789970fd9)) (q (w 0x20ba73fc76b07aa 0xd8c2d34e8187aa 0x3a161ee801c9d07 0x6d42d34e8794ae) (w 0x3a2e04c8e849d13 0x19225edc1ed17b5 0x1926346833d07ae 0x167a746c4810999)))) (q (q (q (w 0x2b644404e8f8952 0x3a4e6ae84129d23 0x343274ac3d71009 0x95c38a4e9796be) (w 0x115c2d8888084af 0xf6c1168da917c6 0x29c427861d010a 0x57c0d983e10fda)) (q (w 0x1e140ee87490d82 0x7243d281b503aa 0x28404d87088e2b 0x3a6e30b822c9d33) (w 0x58c6d48e9d9102 0x1fb438a8e990366 0x1d2436083db07c2 0x1e940ea878503ba))) (q (q (w 0x2e1238ac1b50392 0x3a663f688810c2e 0x36a474fc46f17c5 0x1c241ed83e11d32) (w 0x1e1438a811f0246 0x76c0ea87a50ed6 0x26fc60447158392 0x26fe1e183bf0322)) (q (w 0x3a0274cc6bd1d35 0xb7c6044e818e2a 0x4ec08380db1b7e 0x3a6444041398272) (w 0x5ac6d48e7d0fda 0xdac604413b82d2 0x3a6609c81a29cfb 0x18242ec89e710f9))))) (q (q (q (q (w 0x54444285c7165e 0x2204604836b1262 0x1e403b82bf05be 0x39f22e3c785031a) (w 0x171c200893186e2 0xc44df8e9900ee 0x1c24014802f0046 0x1dac41780f50276)) (q (w 0x1002011c7850e92 0x171e498813b878e 0xefc0f949bf80ee 0x26fc16f8c09020e) (w 0x354a0f9c78500ee 0xf0c1df8c0905be 0x1e140f981390332 0x302408380b68273))) (q (q (w 0x2de2e380c905be 0x1dc1e18e4b1b7d 0x1e140118139016e 0x71c0de876b0e92) (w 0x6d474087a50386 0x67a011c715105e 0x4ea05bc0770786 0x24c40838c0905be)) (q (w 0x1046e040c9816e 0x24c406481470332 0x387460440c9816e 0x4e64988107032e) (w 0x1040698ded1811 0x24c40648139028e 0x6f43a48785016e 0x6d41ea87a5038e)))) (q (q (q (w 0x2de0118715105e 0x63420080d3028d 0x317c33f40c98322 0xac42e85d90a42) (w 0x1841cb8709005a 0x4fc08180db01ca 0x68c4428881067e 0x36fc1ba88850d72)) (q (w 0x87416e80770786 0x63c6b88c088273 0x302209dc931077e 0x4ec20082df16ae) (w 0x1e1409c89310192 0x6d40e381bd0e92 0x2dc0118715105e 0x8e38a882f1c9a))) (q (q (w 0x8c3b581c31c99 0x68a011c715105e 0xf1c02540b781ae 0x8c43881b50b4e) (w 0x8c43881b50b52 0x4e630e822c81af 0x35e06b8dff1c99 0x213c09dc6150459)) (q (w 0x14fc58f86ec827f 0x1f342d485a70f1a 0x8c43881b511fa 0x39ca06bc0d7032f) (w 0x20bc0cb876b0382 0xb34440419981ae 0x20bc0cc87ed03e7 0x1824353419981ae)))))) (q (q (q (q (q (w 0xd641f5862f074a 0x27b435f8617110a 0x220425484c90a0a 0x2b7c0da85a90b4e) (w 0x75c3a4802310e2 0x65c3b581cd0f0a 0x66473a80d7105e 0x65c3b581c10f4a)) (q (w 0x66a06bc0d7105e 0x20ba0cbc07302c2 0x22141d283c7153a 0x14dc29a86a10ed6) (w 0x21c20ccc5050d52 0x213c0cc83eb94da 0x35c2b084691102 0x317a0ccc4ff0a32))) (q (q (w 0x12dc427831519ce 0x1d2425484b10976 0x35c41f8a0d0b3e 0x2b6442744b7910a) (w 0x66457f8da88977 0x78404041998a0a 0xfaa2e3c1a1033a 0x2234427888113d6)) (q (w 0xf6c6d48be308d2 0xfae0cc851901ae 0x36a42348e91109d 0x1a9e354851901ae) (w 0x17f4338831f0745 0x155a38acb2f0d42 0x1c2425b84d90ad6 0x2d7c38a815302ca)))) (q (q (q (w 0x21a4374876b1102 0x1abc354851901ae 0x1e9435383bd08ae 0x1a8a25bc19907d6) (w 0x13b407f83a30bfa 0x155e1de8c4502da 0xef42ab8b9d096d 0x21c442e81990d4e)) (q (w 0x125c6348880896f 0x1d24357884f0112 0x1aa45ae89528aaf 0x27b444286a786b2) (w 0x20bc3b5855708c6 0x16a40fa81f703e2 0x1e9406b885d096e 0x664446845707d6))) (q (q (w 0x155e3548974896f 0x213c04c8d2d07e1 0xb341eb84a1100a 0x110c44083cf105e) (w 0x1fb45ce84130892 0x35c3e7887707b2 0x1c561bf86af0d52 0xac41f88d3f07dd)) (q (w 0x1aa41668099055e 0xef438a49758d5e 0x12dc0c383eb0f4a 0x2d446d443eb8332) (w 0x6660cc84b707d6 0xe8c1eb8bbd0d41 0x36a40b483bd04fe 0x6641f5c00d185a))))) (q (q (q (q (w 0x1c562d188708333 0x15824adc95b0ed5 0x26465149bf9ae6 0x12a4258871493d7) (w 0x182422b87e2953b 0x2b6630a84970c5e 0x8c25886bf0b3d 0x2b5c0cc8d4e963f)) (q (w 0x185c35f8519045a 0x2d5c5c3886896af 0x8c28c8b1f109e 0x1dac1d28da08047) (w 0x14d429b86a1110a 0x1afc166802310e2 0x1e12011c8810a0a 0x2c7e351856f077a))) (q (q (w 0x24dc2908baf1109 0x2d5e28c859110ba 0x28e25aec52110b9 0x110c50a4a398c2e) (w 0x185c3744bbd8892 0x14647474d2d8d7a 0x264e30b89929a7f 0x20b20bbc1770ac9)) (q (w 0x2246fa4d4f9bea 0x44c29485149aa7 0x35ce25a84989ae3 0x145a6a7cd4f0e71) (w 0xbcc5604da1882a 0x37b63558b989b83 0x145a6ffc0530ed1 0x115c5b14e1d8226)))) (q (q (q (w 0x1622725c6a90aba 0x399c2b04e4d9842 0x39ce3558abe9ccf 0x336443786bf104d) (w 0x20ba740cd251cfb 0x39b2747c8810d7e 0xf7c1bc4e91823a 0xddc1b78c7c86f3)) (q (w 0x360435f8c0e9d33 0x25f64be801c9d43 0x23942bd4ea387c2 0x28ac74748e58a4e) (w 0x3a82752c4d709ba 0x2d8c3508ea78642 0x1a345178ea69d53 0x19a43508ea7942e))) (q (q (w 0x39f2740c92d1d02 0x3a04755c92d0a76 0x16240d687929d5b 0x60e0c18e7c9d5f) (w 0x128425184151d5d 0x146435f88230eb2 0x14d40c185a90a7e 0x39f4756892d1d02)) (q (w 0x16240d687a29d5f 0x1da425084a3082a 0x60c2d48eaf10b6 0x24b473e85350a7e) (w 0x60e7568e810a32 0x104c49685351cf9 0x60c7568e8108c6 0x206435f88088307))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c35f8776835b 0x209435f88669d03 0x1e8c35f87929d5b 0x1da435f87589d5f) (w 0x34a669488229d63 0x125a759c085092d 0x4543f94eb59a72 0x24d41734eb78eb2)) (q (w 0x20ac35f887a85cf 0x3aee26485a89d73 0xf7c4014ebd83d2 0x208435f884c9d7f) (w 0x45475f4ec18306 0x3ab40298eaf0de6 0x18345188e8f16aa 0x3ac469485190d7e))) (q (q (w 0x24b429a84130a7e 0x1bca761ce7d1d56 0x14fc28c83df1d6e 0x2d544128e8f1a52) (w 0x14d4209860d1462 0x3b0c73e8eab125a 0x3b140298eae9d8b 0x28c47478b55104a)) (q (w 0x3ac42098ec30c1a 0x3aac29f85351a52 0x3aae28c8e7d125a 0x3ac2761c1f50b4d) (w 0x60c57885ed1c9a 0x2bc67558e7d125a 0x197c5788aa513d1 0x1bcc747891d1256)))) (q (q (q (w 0x125a578c92d1d56 0x107420b851308b6 0x2243558e731c9b 0x2bc439c84b51d8b) (w 0x2bc641687b51052 0x303c2d1848116c5 0x3ae41178baf0826 0x39f425a80891996)) (q (w 0x1a343348d0d105a 0x3aac089875906d2 0x24b4578811d0fe6 0x8bc3e68738845f) (w 0x39f457881130eb2 0x1a3450b8ea8845f 0x157422b8ea895e3 0x3aa6752868d142e))) (q (q (w 0x24b43348eab0d52 0x55c2d184c9171a 0x24b47558ec31d02 0x34347504ec79cfa) (w 0x308422b8baf16c6 0x61c6f68201157a 0x694416892d0306 0x3aac2d38ec70e72)) (q (w 0x15ec2ac4ded9cfa 0x289c378815b0e0a 0x10740adc49708b2 0x149c28e8e730a1a) (w 0x37b474081f11d62 0x3aac35586a90b4e 0x1ed44148e7d19b2 0x20b425a822f103e))))) (q (q (q (q (w 0x34a476387390112 0x24b47558af0845f 0x13245d7820088b3 0x11643358669181e) (w 0x169c2d1892d16c6 0x125a293ce7d1d56 0x1aac26487390112 0x39f42d184570952)) (q (w 0x3a9c5f7457b9d56 0x24b4755857b0cd2 0x1c161178ead0aca 0x149a40fce651ccd) (w 0x149e7558e7d1d86 0x149c3c68d2309d9 0x157c07e85171842 0x168c496818309ae))) (q (q (w 0x289e6948eab1cfa 0x1e3435081fb07fd 0x289c2b0857b0cd2 0x3ab40d2892d0306) (w 0x3aac11785a70b46 0x125a382c7051cfa 0x12a435584571d16 0x289e7558e7d0b46)) (q (w 0x197c5b08a2f181d 0x149c5ba878d09da 0x27c426b85171842 0x60c3828a270ac2) (w 0x168c75681a5125a 0x34a473e8eab045e 0x24742bd8b508a4f 0x1fcc3e683690f1a)))) (q (q (q (w 0x149c089811d0eb2 0x3ab449681831a52 0x3aac73e822f0b46 0x8bc1f08eae845f) (w 0x149c75a801c8a4f 0x12a40c186ab08ae 0x3aac2d381e90b46 0x149e1178eaf1cfa)) (q (w 0x24b44ff8b611b8d 0x2d4473e8eab0b4e 0x7a43c6852702ee 0x168c2d381e303ce) (w 0x3abc73e8eab0306 0x34e473a4177845e 0x149e0c186ab0932 0x15ee11783df1d5d))) (q (q (w 0x1a740d686570c85 0x3abc74787f307b6 0x15ec0bb8825045e 0x39141bc41779a52) (w 0x110463886890cd6 0x169c26781e70bda 0x3abc49681830b46 0x3aac73e8a9b045e)) (q (w 0x149e610852686f3 0x3abc0c1817706f2 0x20b439c84b5045e 0x3abc0c1852682ef) (w 0x20b439c84b5045e 0x3aac0bb891d154a 0x7a42d34177925a 0x8bc757817706f3)))))) (q (q (q (q (q (w 0x3a820bbceab1cfa 0x3ae422d8baf1c96 0x34a420d841d082e 0x34f40448abf092e) (w 0x7c46868eaf0e8e 0x24b435581e70f9a 0x5dc35f88750f96 0x3aac2d385a30952)) (q (w 0x56a117cead1cfa 0x61c762850d0a3a 0x3abc10081130112 0x1f2c66c86ab0d52) (w 0x168c2548875107a 0x3ab473e8eab0b4e 0x105c20e822f1d62 0x56e0bb86bf0e8e))) (q (q (w 0x27fc32b86431d1d 0xf7c22c81ad1006 0x1afc496845707b6 0x169c1178ead02ee) (w 0x125a20bce7d1d56 0x105c1f0801d0116 0x1d1c2d184a90d56 0x3aac0ad81770d7e)) (q (w 0x19a4754415b9cfa 0x3b0c2648eaf1a7a 0x106c75c815b03d2 0x5dc35f892d0d52) (w 0x39f475585a70b46 0x3a9470e415b9d5a 0x13247578669171a 0x169c2d1892d03d2)))) (q (q (q (w 0x39d220bce7d1d56 0x39cc75784990116 0x1aac0ad84170e8e 0x168c25481770d7e) (w 0x3ac47568e7d1d56 0xeec750415b845e 0x8be4968b6f0d42 0x5dc35f815b10b5)) (q (w 0x3abc6e0880282b7 0x39f449681e706d2 0xfa220bc1ad067e 0x105c10083e1139a) (w 0x2db474081ad0756 0x197c7478d2916e2 0xcfc61d8ea1145e 0x13242d381b5125a))) (q (q (w 0x1afc73e8eab0b46 0x2acc26741ad82ee 0x6b448e820198e2 0x13240ad892d0306) (w 0x6b673e8eab0b46 0x168c0c183770401 0x3aac50b865f1cfa 0x3a8c7574201925a)) (q (w 0x45475c841b1ce6 0xcfc12d88030bb2 0x11042258c711616 0x34a45a884810826) (w 0x285c32f82011d62 0x24b42648747035a 0x168c25481770d7e 0x56e0ad8e7d1d56))))) (q (q (q (q (w 0x1a3450b822f088d 0x28dc33486a1145e 0x24b4755818302b6 0xf8405d415b9cfa) (w 0x60e1a489ae82ef 0x1a420d6c1e30b4d 0x2c6424d42018cd2 0x125a117c11d0a2e)) (q (w 0x5742ae43e98952 0x56e0ad8ec0882f 0x22d4412441d845a 0x18042408ac6888f) (w 0x99c5178c8088b3 0x24ac32f807106be 0x320c46c435f923a 0x1abc136827b0fbe))) (q (q (w 0x213c3018695101a 0x208464085f31616 0x2dac52e8c37109a 0x1a4c4228695101a) (w 0x180a13dc35f109e 0x1a54406827b04ee 0x2b4213dc35f109e 0x32cc640450d8382)) (q (w 0x14343ae8d0d198e 0x1fdc3ef8413059a 0x1e5c1eb83d9171a 0x20345b5884d07b6) (w 0x213c34988450d2a 0x20840ad860f06be 0xc8468f427b84f6 0x99c2da860f18ca)))) (q (q (q (w 0x16d448e892b1462 0x16cc1af427b84f6 0x1a541ec880c86bf 0x2032293c35f109e) (w 0xd7c427869516da 0x17e45a8457b84f6 0xb340ad8ce10d46 0x1a4c4228821109a)) (q (w 0x1a3c334833f109e 0x32042f78a95142e 0x1a544068b6f0af6 0x149c3ef835f109e) (w 0x11042ea427b84f6 0xd2c654435f955e 0x15ee6bd88208a4f 0x33fc04883db0f31))) (q (q (w 0xf3c737470587ca 0x542382c7051046 0x39bc04847df9982 0xf409388f08123) (w 0x1a1c192837a91b3 0x634014814886f7 0x1a1e01c80e501c6 0x19fc1f886290b3d)) (q (w 0x23c6081819a8c53 0xc9a495c3a50339 0x88417043278642 0x12f42ce4221843e) (w 0x1a2473d868e925b 0x289e1dd86c693ff 0x1fa54dc2cd0a19 0x2d7c48e4aa5879e))))))) (q (q (q (q (q (q (w 0x2afe48a8aec9567 0x1a4c42e88a11566 0x208c54d875f1472 0x2143fc8705154a) (w 0x2644218ccf0d7a 0x2bc63f088f70f32 0xb3435e870507e1 0x15842818a6696c3)) (q (w 0x261c5af888f1186 0x24544508469173e 0x208c54d875f16c2 0x1af404287f90b7e) (w 0x1e6404c8843199e 0x2bc442987e111ee 0x1d7a578c07f079e 0x79c47e4b6195a2))) (q (q (w 0x32ce1ed8cce9877 0x7ec2d5853f157d 0x2a6c421875f098e 0x32cc1ed87990132) (w 0x21541e7815b1046 0x1fe4382807f15e2 0xb3469345ab8fc2 0xf3c3f087f91046)) (q (w 0x217a2d5c5ab00fe 0x1c14576485f9a62 0x2dbc2f78a26957f 0x2afc48a8c891a3e) (w 0x208c2d5885900fe 0x2eda48acaa50fc2 0x230c25184a508c2 0x208c3498a38944f)))) (q (q (q (w 0x1a32578c7e1154a 0x1a825dbc669170e 0x2edc42f4cb3872a 0x210c5788853144e) (w 0x1fe438280850132 0x1e642d588590fc2 0x2174552882311ee 0x32cc2b2485f922a)) (q (w 0x104a513c4690aaa 0x289e51388c30bce 0x1fe63fc870516c1 0x16c430484571689) (w 0x1fe43e6885518f2 0x214c5a38a271086 0x217442f822d0d26 0x16ac42c8617122a))) (q (q (w 0x2a9441182cd02b6 0xc1a421c07f0fc2 0x378c58d485f81fe 0x26dc34e86c7175e) (w 0x168c254862f0c12 0x2db44298b550dda 0x1fc48a885d0d26 0x8b43fc85ab10b2)) (q (w 0x185c41182cd1086 0x16ae552815b0fc2 0x102c38186770a65 0x30bc27c847d087a) (w 0x17425e892d0c5e 0x1fe409a85ab10aa 0x208c16688430e7e 0x23dc3cc8aa502b6))))) (q (q (q (q (w 0x185c382883510ae 0x2afc3f0405d8fc2 0x208a02ec05d067e 0x17603f805d079e) (w 0x27ca299c6130459 0x16ae2d186a10cd2 0x172363c56f0ab5 0x4c202ec07f07b2)) (q (w 0x2c1203fc6570c12 0x2d7c348413184aa 0x17602e885a84ab 0x28ca348c3511bc1) (w 0xf3c0ad47038696 0x1f8630d822c8e7f 0x9b438bc61b0e2d 0x16262c4878e8ff3))) (q (q (w 0x210e41786931049 0x1bde28d851f0ded 0x167a42acac913e5 0x564363485782b6) (w 0x21662b7890c8d8f 0x68a47bc3e50839 0xf540ad490d81a6 0x21c1e987ea922b)) (q (w 0x1e8c2d481ff0e8e 0x289e0ad84a9122a 0x21bc552c4a90b51 0x14b423a88fa957f) (w 0x258409b80570872 0xe3415783af0182 0xbc41138d1700de 0x26b4199822905da)))) (q (q (q (w 0x206460183510222 0xf4c1e788030fd6 0x21d43e5883d07a2 0x1aa444187830f46) (w 0x7dc0da8a270d56 0x1da40ff874703d6 0x56c4378abf03fa 0x1be0dd899480af)) (q (w 0x3061dc83bb1b01 0x4de0b281690e15 0x5961ae83651b01 0x161428a8d490f35) (w 0x20741a5880882d3 0x56c1f887928453 0x219c0ae881885db 0x20bc698888486cb))) (q (q (w 0x369c41343af900a 0x1616560879c8a5b 0x22123f5c5291cbd 0x2e7c6d44a2796ba) (w 0x29360438a4c957f 0x2bc655f853310f9 0x145428b84f309c1 0x1af428c871489c3)) (q (w 0x185c08e822d0a2a 0xf54402801d0f4a 0x129420a83d107a6 0x2c16334850a8e2b) (w 0x24dc5ae8105110a 0x104c38485a310e2 0x253c210846308da 0x146438a815b15e2)))))) (q (q (q (q (q (w 0x128c1bf8abf094a 0x35c1d78880820b 0xf541ef83e1003a 0x14842cd47158ce6) (w 0x18345af8e7e957f 0x1c5444283df100a 0x1a8a38ac0d71102 0x56c38a8af19cf2)) (q (w 0xf8400e80d71102 0x2bc238ac3d5105e 0xb3430b815b134a 0xf8400e80d71102) (w 0x220454e83d5105e 0xa4430147158e2a 0x28e44404b458d46 0xf5441783e1003a))) (q (q (w 0x6bc715870896bb 0x11a44c1856513e2 0xf6c1f08b5d1b52 0x18ba0d7c715109e) (w 0x1a8c0cc8609153a 0x260e26b8da08e2b 0x11a45aec561094e 0xf74402811d16c3)) (q (w 0x72659c1af0f4a 0xf940ad8cb31d36 0x331e0ad8e9a9967 0x2bc05a8bdf0e11) (w 0x32ce6598a390fda 0x32cc1f2815b027d 0x2ebc604413f90ba 0x2e745b88b5f1a1a)))) (q (q (q (w 0xe9449e876b110a 0xfc41f783490696 0x1fb443e83dd100a 0x56c06b86170c26) (w 0x4fc43488b507ca 0x4fe1f2815b1036 0x54c0ae8be910d1 0x2d82659c1af0f4a)) (q (w 0x201442e811d0152 0x2d860d787a507ba 0x1e14582c1091609 0x146449b888509ae) (w 0x22c46bb85170ade 0x21c446184150b3a 0x35c14984a3094e 0x47405483e502b6))) (q (q (w 0x1e941ee880510ba 0x2c144614ccf835e 0x41449b88850f0a 0x22c46bb86c70a32) (w 0x1b1e0d787a50b22 0x131c25281051cc1 0x157426b86c710e2 0x2d844348ccf08ae)) (q (w 0x2a442e811d1966 0x18543128623109e 0x1d241ee880511ee 0x4fc16682d70fda) (w 0x41640d81af0f4a 0x181a09fc11d10b9 0x22022aec46d04fa 0x47428b4105820a))))) (q (q (q (q (w 0x18960fb8c388c47 0xfec32c46c7878e 0x133a32cc9f90a76 0x168c1fb81ff173a) (w 0x3b1443449378b4e 0x28945aa874918d2 0x14fc4f6885d101e 0x221432c89370a32)) (q (w 0x1f3c43b88810d6e 0x123c1e881af0f4a 0xf4c00e861d045a 0x21c4569858e926f) (w 0x740d787a5126e 0x185c440493787a6 0xf4c74e801c960b 0x32ce082882f16c3))) (q (q (w 0x264c1368cf717e9 0x742d481ff0e92 0x333e0d787a507a6 0x19a42d383ff0b55) (w 0x221466789f306c6 0x32cc53788810d6e 0x20bc49b884f07a2 0x2b4c5b043ff820a)) (q (w 0x41441783ff10e2 0xffe35782ae820b 0x2641ff838507dd 0x2eec3f649378d52) (w 0x17644d4887c95a7 0x1314427809915a6 0x20143f6844b0882 0xafc1718c091892)))) (q (q (q (w 0x262c4a5859285c7 0x87c13282df0d1e 0x164c6e782e28b27 0xfd41e883d30096) (w 0x179c42742e387f2 0x18b43178c5f0962 0x3024335866f0826 0x1a8c5ce829b0c12)) (q (w 0x22041fa82bf0d42 0x25a43a443f985c6 0xfe435182df0c12 0x220417185a910e2) (w 0x1aa415f83fd07ea 0x36a40d78d9d0d5e 0x155425d42e3820a 0xdcc44286710a62))) (q (q (w 0x183c4988c090ed6 0x100435086a3064a 0x2642588ad887eb 0xb44f8821687f3) (w 0x28545cf84691c7e 0x136026845e87fb 0x2dfc10b84bb8df6 0x13e42b289f10dce)) (q (w 0x167422b8477086a 0x12c424b84990b3e 0x30241fe884f0132 0x20fc1e383c1078a) (w 0x1a5c35780d710ee 0x36a41e987ed1b3a 0x6bc08286a91036 0x344de8e1e87fb)))))))) (q (q (q (q (q (q (q (w 0x19c40cc87708a63 0x25c4280817d0b6a 0x6bc2b2856113e2 0x87c08283d31b52) (w 0x1a8435785311cd2 0x367404c8da907fa 0x4141e987ed035e 0x7e44ad45318962)) (q (w 0x22141fc82cf0e92 0xfd42988e0b0cd6 0x36741e8880505c6 0x183c350865701ae) (w 0x1fb444083fd0d46 0x6bc3548da907a6 0xb46fe43f5820a 0x28545cf84691c7e))) (q (q (w 0x4146d483f5109e 0x13540158a2887eb 0x33dc2da8e2b014a 0x36a414089710e12) (w 0x310c67443fd820a 0x261c2e788af137a 0xff44c280610b6a 0x12a42c88d9d01ae)) (q (w 0x2d8c4f8856107ea 0x1aa46d483d30aca 0x5f21fec1af020a 0x1b9c0c386fb009a) (w 0x10d427c84770af2 0x125c24c859f0b3a 0x27c41fe884f0132 0x35c43b883f0aca)))) (q (q (q (w 0x1fb46ce86970d5e 0x1aa440d8da907a6 0xfd425481af020a 0x213c04c8496809b) (w 0x12a4026845708d2 0x6bc6ce86af07ea 0x4141e987ed1b52 0x7fc1f485a8809b)) (q (w 0x213c04c8abd0e92 0x16a21f4c45708d2 0xfd62548c6903fe 0x7fc122825d01b5) (w 0x177420a87490bb2 0x2b643158499059e 0x1fb4247809907ea 0x145c42e43f587a6))) (q (q (w 0x213c09f8987082a 0x16d4392860907ea 0x5f44c2806100b6 0x15844f88b7f09ae) (w 0x21c436383e90aca 0x1abc3548881009a 0x1fb46d481af1b3a 0xf44402810507a6)) (q (w 0x231c427404d85c6 0x35c40d87ed126e 0x4146d481af1b3a 0x4fe15f804d105e) (w 0xb8e35786a90c5d 0x27b41a485571109 0x1f3454e876b0a32 0xfa62588c6910e2))))) (q (q (q (q (w 0x11a4304884f05c6 0xf743038603100a 0x35c15f813f056a 0x2dac440804d105e) (w 0xfa209fc1051b52 0xfc21f4c84f01ae 0x17cc70543f581ae 0x2d7c52e82a10d1e)) (q (w 0xd241a5876b110a 0x180c13a83f5067e 0x220435482e30c12 0xf744028da916d6) (w 0x13441789370fda 0x35c0d781051b3a 0x269430042e39036 0x20141f482e287eb))) (q (q (w 0x35c49b87ed07ba 0x13441781af1b3a 0x4146d48b6b1102 0x2d9a1fec84f1036) (w 0xec02282170a02 0x1a741e68e0b032a 0x180c15c86a3136e 0x40409f8b6b009a)) (q (w 0x14c60828c1d1b52 0xec06f818901c5 0x15944f8817d0e12 0x4fc0828da9035e) (w 0x5f44de8aea8313 0x30242b2856113e2 0x6bc2fe82b90312 0x41460e8da90202)))) (q (q (q (w 0x4444b941898a62 0x10c36f8c088a63 0x1dac0f680e304ba 0x201415e82250a62) (w 0x15e63578eb307ba 0xa8412485f7155d 0x50c01280431812 0x38406f88b9028a)) (q (w 0x1dac24b8085057a 0x1aa449e878b1972 0x3074427813f0d5e 0xfa40c4860708ae) (w 0x36a45b583dd100a 0xb5c3a481af1b3a 0xff416687ed020a 0x15e4026882f1102))) (q (q (w 0x30740c4860708ae 0x1fb41ee880507d2 0xff416b82cd0e92 0x13441781af1b3a) (w 0x4146d48b6b1102 0x217206fc84f027e 0xaf44b082251956 0x125c042808f012a)) (q (w 0x36743578877107e 0xb54168813f1036 0x37c254845705c6 0xf8c4178881109e) (w 0x4140d7804d065a 0x11345a7826a81c3 0x12dc76184cd0896 0x26dc1d28e0b079a)))))) (q (q (q (q (q (w 0x3842fe82b70d46 0x35c17182d70e92 0x2dac440882f0d52 0x37c254884f027e) (w 0xf8c60e8da90202 0x4140d7804d065a 0x4fe2078b5081c3 0x66409f8a350999)) (q (w 0x6bc2b289f102fa 0x40407081051b52 0x1340d7832d07c6 0x37c0828da916d6) (w 0x386166893681bf 0x37c40283dd0fda 0x367406b881b109e 0x13441781af020a))) (q (q (w 0x11a45a540df9102 0x4fe08e8b5c8203 0xae4402814390ba 0x181c080897107ba) (w 0x6bc6ce80df08d2 0x338a06fc1051b52 0x20140a180b5015e 0x37c0d78d9d07ba)) (q (w 0x50e0828da908d2 0x1aa41ff838514ad 0x26943924145859a 0x38ac5cf82130952) (w 0x15944f88145010a 0x11a40a187ed059a 0x206c35786a901ae 0x13441781051b52)))) (q (q (q (w 0xaf20a1c0df1102 0x1a3c60485d104ea 0x146444282a1175e 0xfb42cf833f0696) (w 0x1dac3e688710962 0x1fb42da80d71972 0x62616b8749057e 0x59c2fd89f50e11)) (q (w 0xe9449e86a3185a 0x16d46d486a90312 0x1fb41ee880501be 0x22040a1884f01c2) (w 0x6bc6ce804d105e 0xafc40d810501ae 0x1a8c2fc85648493 0x37c0828da9074a))) (q (q (w 0x37c35482490312 0x3843f683dd100a 0x20bc4408143109e 0x35c0d78d9d009a) (w 0x2c4a0c4c81b020a 0x104c58d822f0bda 0x158c2fc84e510ba 0x1abc50785b50aca)) (q (w 0x2141ee88051b52 0x27405182130576 0x1fb416b87490312 0x22040a1884f01c2) (w 0x6bc6ce804d105e 0x37c40d810501ae 0x126421a8d428493 0x29fc258859d0b3e))))) (q (q (q (q (w 0xfb43e6834110e2 0x1e1449e8cb90ed6 0x28c109824902ce 0x1d240c48085013a) (w 0x21dc41f87cf05ae 0x37c6d486af0d52 0x3843f683dd100a 0x20bc4408143109e)) (q (w 0x35c0d78d9d009a 0xfba06fc81b020a 0x1c5449e418981ae 0x1abc3548189074a) (w 0x20bc4408143109e 0x37e06f8105009a 0x125a026c3cf0099 0x11a451b4105991a))) (q (q (w 0x1a841de8da90aca 0x148453641438a02 0x6be0d787a48313 0x1a9a124c41b1ccd) (w 0x28dc26642e38382 0x37a46dd8e2c87d3 0x1136166862e87fb 0x2a1c40644b7803a)) (q (w 0x36a435786a9117a 0x15e640c8609057e 0x1a8c06f86951366 0x14141f485a28b27) (w 0x164c70786a10aaa 0xaf22c9cda90822 0x37a22f3c0a3046a 0x29b40da81c30d0e)))) (q (q (q (w 0x367467487271bca 0x28dc47c81631c1e 0x14142b1880d07d2 0x1aa428085550cd2) (w 0x20642088da91b4a 0x1a5469085930d42 0x22fc40b43e981be 0x203454484150836)) (q (w 0x17e450b8dd719d2 0x135c27f814308d2 0x50e6d485630aca 0x13346f2803b01c9) (w 0x1aa42c885790e4e 0x37a201dc80d0822 0x1bb46eb8e1905c6 0x146401d8e0f13da))) (q (q (w 0x1044234855f0a16 0x58c6ce8da511f2 0x52201dcda90286 0x287c6f4810f007a) (w 0x285c6eb8ce90916 0x158426b84ff0b4e 0x62c0c88d9d0076 0x50c47c8163031e)) (q (w 0x369435786a90d36 0xee6be88e91b52 0x203401eca6d1031 0x33a40e48da9117a) (w 0x37c470741438b22 0x62c6ce872b0286 0xec52e88e902c6 0x30ba0a1c4111b52))))))) (q (q (w 0x17746bb42e3859a 0x50c39585628a17 0x1a541f48da90076 0x2d4c209403b81be) (w 0x206201dcda90076 0x20343d8881512ea 0x399c06d8ddc8287 0x180c20d82b50572)) (w 0x7467985b5102e 0x36a43578b1b0286 0x383c0e4803f081e 0xad64068d9d13f2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,12953460790),(13,10847144907794660253719),(14,1425454),(17,8929201529900201680943),(27,1115158413742489773173568690765327174625009678),(29,1089981073469972603),(30,6862625692967621836832),(34,954875282531164297),(37,14564335804),(38,16241926258),(41,4243161012903637934105),(43,1116963633604853841),(46,1491030),(47,111611974123661),(50,9150620989088540393569),(52,1035941724151701638),(55,4722659249284775665693),(56,136905506963638),(61,7564029863616033464461),(63,74055450753084659509764157),(65,918831641232777354),(72,1523798),(75,123708951240849),(85,7084337941660231131200),(88,4058747620859629396006),(91,63173310847861194681909393),(96,103916399558768),(97,14027432106),(98,4501298320399858393117),(99,5903674262249538740366),(100,3914960663802055172129359112839309),(107,16241279009),(111,16241868914),(112,304567404733485990960005644319),(117,37178785865093753489162280),(128,124259512475787),(130,4908853198905425678483894095659055),(133,954879131560116373),(141,117570471175457090184601610),(146,716156463526002742),(148,6862891440529069260833),(149,75263934283211826116313222),(150,100066162573463),(152,2271889873848535090615370587144226),(155,842259452384034928),(156,70376932106287),(157,70376932384847),(158,12281839646),(159,66196326485752658962866207),(161,4178636929223725559909444661534748),(162,37178638210076920007360526),(173,1572993),(178,833266547921461360),(180,65893172495472089247703110),(183,842260551895662704),(185,10671226938),(187,7600774709883522072710),(192,981886983952629915),(193,4243043903368260165654),(196,4464621025927757422624),(202,62871116281940435107168392),(203,5903674262249404506251),(204,1089990417372373106),(213,1013427028307992727),(214,123709554942109),(215,16241279006),(233,864776900026572833),(236,1008911879848984609),(249,1089933786348920879),(256,1121523865061335224),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(266,14905419600110310195234),(267,92918531571846),(268,95117554827398),(269,99515601338502),(272,105565264421038),(273,38690090848697359412887599),(276,9150449853946866901047),(278,8590934126),(279,542250985877125254390743293966),(280,10847144912192706764806),(290,819750800968704134),(291,1035923583082487942),(292,66196436751864495025553487),(293,1035927981531652230),(298,9187577554573475643545),(299,297137347494716231541116469282),(305,316949526463956654769092100128),(313,1342104577746755594),(316,136905104302297),(317,9187451439489452302414),(320,837765199746654346),(324,123159329751184),(327,1103506711463747634),(329,1013423729169260689),(330,130304208887976),(333,1450157),(336,136903694680245),(338,33550089841283958229434394),(340,4095429416182511689750),(342,1117025763595649177),(346,99564878173459795794019309471037621269328952899708619520173621276),(361,4722659247084745785361),(369,4722875446807511965743),(370,105564995960976),(371,1116998272919207993),(372,864790646137094288),(374,7084261323835139424286),(379,2312442300355490579888528234397714),(381,8560262128886417915934),(384,9150404799260976144438),(385,837769598330101906),(386,1089973376620331187),(387,1089971177462849682),(388,1089973376486105234),(394,2596448045215144054438988616368194),(403,136904768463029),(422,247720522044088342),(423,6936754982421794029713),(425,4722659249284574347289),(431,1044962122311278798),(432,869296444452053046),(433,1121520016837714127),(434,981886980864598043),(444,123709554942097),(445,9039881982802352586920),(446,1116998273120706712),(448,123709554942105),(459,136355079921832),(460,1094498968963555515),(471,614091406582004743531431059488),(474,247606446115881701997610811420),(501,133051444191355),(506,68311761869355209122775088),(508,38689795628721389735108639),(510,41210976673016114098011473740260974650),(511,553969145600098318),(517,14794739153262386675778),(523,4501415426636164587551),(526,12885901422),(527,16711647413),(534,69520577260728968090386566),(535,48362825755862776908226697),(543,1094498969366208720),(547,8043645177641946316859),(550,38689795687284129957158959),(552,455612715245090992391564951686),(556,1062973771504820430),(557,2028466291749516073564784185065478),(558,30226244894692669982834698),(559,1486237360156401674),(569,114363102503110),(575,65288783476248604570755208),(578,106108710928407),(581,38689684907728951159545881),(582,16308994229),(586,495439944778072134),(587,495439944778072078),(588,495439944778039310),(589,495439394686681102),(603,52592996028686477025738817),(604,136129065463174158265326177157794008154129),(605,1751976677145673803),(612,123709286916241),(616,4464621031976145002543),(617,4538408002222662737952),(623,436884901942657053),(624,102158438020456770957393938),(634,123709018439833),(635,20273161109629445595854597023460556834),(645,8596727727235715833911),(646,4722659247085215539225),(648,48384350765126),(649,48384350765078),(650,48384350666774),(651,47834259308566),(659,4464503914743111925791),(661,1121524415823708348),(662,8265006119717513207839),(664,292764214899236889),(665,70376932384871),(672,1094498968963309715),(674,75264598406567162405003416),(675,136354476007576),(677,123708950970513),(682,134704872988879),(683,4538444026070335684640),(684,549489738181656602),(685,549489738181591066),(686,124258706907275),(701,9150512907648506642489),(702,4722803382067185049629),(703,74958123619489625705545745),(704,544988886527975456),(705,549499634188820511),(706,67705675501939922743779378),(707,1117015863091470423),(708,55011954359957520329916441),(709,711654512695713825),(710,7600743172038122463310),(711,576527827814703135),(714,1022377595532795942),(715,864778000343506977),(716,114363102011531),(717,576514084792107040),(718,576514084792041504),(719,576514084523606048),(725,1121520016770588860),(727,23757471843),(728,508960089509019662),(730,16242229475),(739,505136361888353159748890296458),(752,436896998114123801),(753,1540269),(754,7600878300365559554063),(755,6494042137350382952583),(756,13282160193960348811304),(757,13282196222757367775272),(773,4021809089018348453932),(776,136354475475033),(780,1035941176878686272),(783,14905473675745324285998),(785,391858252256043039),(786,123708011675805),(788,316949224232501751111798423584),(794,1117026313754443974),(801,4280162589091381600311),(804,75263602214811197378969750),(812,136904298799297),(813,164715609319996730430846755605822910545954),(814,10884029392041627942946),(822,1121515068766822581),(827,299615645720186729164557385760),(828,70376865177688),(834,1121526065225236665),(835,4381515510643743258064598974210183),(840,4464634536726706446361),(844,1837536275583418426),(851,4538444025520579674137),(854,414381199000559647),(856,1089990967195295774),(857,124259512475818),(858,557129238669591931213530480695),(865,1013429227197423769),(866,1035941727305842822),(867,15101075613),(868,14942159955973048975366),(869,14315123789751604543522),(870,15089887040847405711394),(871,869298093518282912),(872,14499591230488700059682),(873,14794739135668052885538),(874,32946918275615548856664098),(875,14295670941),(876,1801507478564454458),(877,120410416038027),(878,3186983),(880,14905428604010761609222),(881,3186987),(883,14315123807345938333762),(884,316945899096174978373127495705),(885,711649014735487006),(886,123709622419609),(887,3187043),(888,14647165200672710262850),(889,517963990832963606),(890,14942313105852063088706),(891,123314123386405015691821122),(892,3285347),(897,544971293066715168),(898,704545),(899,1035908187906162790),(900,1089951383434608754),(901,80273610948720),(902,1094505015002120238),(907,463901001410535466),(908,981890284366291008),(909,414381198463688735),(910,16309199036),(911,136904768422069),(912,16712097853),(913,508942495175229478),(914,15838961803),(916,396364600662482975),(919,8265069192108837552161),(921,5030592236878368648374384331653216),(926,7600923336367873310753),(927,1532033),(936,684627416971264024),(946,8043618165941666365563),(952,1121523315305357481),(966,117112015798416),(980,1013427025824710702),(981,116009685147786),(983,819735405792378934),(985,55616380669045303061651592),(987,864771402066083904),(989,927821796849270862),(990,136904298823840),(991,113260301770782),(993,927843786075037774),(994,1008886590141939808),(996,133606502326483),(998,15100747921),(1000,436899197137412125),(1002,1099011914909565140),(1004,6715331001493094449206),(1007,4381475896865234157190266553008264),(1008,70376932302895),(1009,8707772990391998341134),(1010,120406859178123),(1011,8043645194133748531233),(1012,119309226336310),(1013,544983388365709337),(1015,114363102224523),(1020,770172164820566063),(1031,100066162573335),(1039,66192747299454316765036566),(1057,1089990969476997184),(1066,1094504466924314831),(1067,864744460675317792),(1068,436899196600541213),(1071,1089987120515678387),(1091,864786795631353905),(1092,508960089509019718),(1093,15436726383),(1094,119311240405195),(1095,113813011112078),(1096,1999053),(1097,15436464239),(1098,4058499894839557218321),(1099,4722659247634904252433),(1100,4058747620858488348719),(1101,9150621011627119288416),(1102,14698537043),(1103,6420237140058287759494),(1104,113813211979918),(1105,123709756268701),(1106,4722875425365424341009),(1107,8043492070646436339745),(1108,133606233923782),(1109,936862535436583047),(1110,4722911454161906434073),(1111,4722803380417380745247),(1112,436897547735801887),(1113,8486484160886587252763),(1114,70376126898235),(1115,1089984372004577358),(1117,544971292731129894),(1118,14698561743),(1120,977397681265098894),(1121,116562259992721),(1122,136904835801293),(1123,1017933926202032302),(1124,1103515515208032458),(1125,4722875425365424463904),(1126,981870488190722141),(1127,864776897878794299),(1128,16376144033),(1129,1094495119666118810),(1130,1008911880251637793),(1131,1094477525801844870),(1132,6752269527285920596103),(1133,4464621033075656671270),(1134,4722911480553876947000),(1135,837771247731761298),(1136,16375980203),(1137,123709756276890),(1138,16617297288917148088337256800034455577),(1139,136905506832562),(1140,103914385440826),(1141,12952387614),(1142,684626315714240545),(1143,819754099772031030),(1144,5903665253401217884300),(1145,851267201528234014),(1146,4722803382616404000799),(1147,8188182593),(1148,707150362641645626),(1149,33853022344527157685223464),(1150,123708950970521),(1151,927825092632322126),(1152,8302016705859263610958),(1153,864778000343957537),(1154,837748699420827695),(1155,11031603344631304355874),(1156,62266763971525620309286954),(1157,8301989711202151415872),(1158,56826044389951926367821961),(1159,4058752127208773836847),(1160,8302021240798932779168),(1161,517946396431925270),(1162,1302657),(1163,1117015865104736310),(1164,9150593972441799458873),(1165,120406859243667),(1166,136905506881720),(1167,133605360877715),(1168,614073271440088705760091176990),(1169,7084265876919165763648),(1170,136905506963634),(1171,133606502359210),(1172,4501523518525920698394),(1173,720662262378037309),(1174,4722875442960026304529),(1175,16644833409),(1177,6420115526370372026400),(1178,1116992773347090489),(1179,304557128347483404903075020831),(1180,1094487969752801310),(1181,8486340029205837258813),(1183,927847088032440384),(1184,4169401060405050613791),(1185,299615645720186729164557377568),(1186,98968060395688),(1187,133606166577322),(1188,13557538989),(1189,123159598211216),(1190,544983387358937113),(1191,1040445877024571527),(1192,9150625516328473149574),(1193,4722911482202070384665),(1194,517946946456313882),(1195,1116998273120780461),(1196,8486484158686758821927),(1198,9039454098500715241527),(1199,113808983597127),(1200,2028404386284037923462673126735878),(1201,15168282794),(1202,123709286899801),(1203,252231818252902425),(1205,936862532081139847),(1206,7711315545692685828144),(1207,544965794031935510),(1208,1017924578943811722),(1211,8523413684425008275478),(1212,1116976274834137143),(1213,1089991520911253706),(1214,783682963769843734),(1215,4722911482202070376473),(1216,4058747597217444741134),(1217,116011832107030),(1218,15167873163),(1219,120410416398478),(1220,15167774859),(1221,74962330053669009554309264),(1222,123155973406774),(1223,544971292731113504),(1224,136904298455193),(1225,508932599234945041),(1226,4722659249284775673885),(1227,4169256924873861890073),(1228,517946396499173414),(1229,1998909),(1230,958525),(1231,38689795687281930933903407),(1232,7084261359569871495198),(1233,4501523521823851372599),(1234,8744333213820420489264),(1235,9150404801458388541468),(1237,252231819058208793),(1238,544965794837291033),(1239,517946396499173398),(1240,83016886444070),(1242,133605361148051),(1243,1933493),(1244,1998957),(1245,950326599302791218),(1246,134706416476306),(1247,66196436751851299744768014),(1248,851250702679670816),(1249,120410617798810),(1250,14698143883),(1251,16376144059),(1252,16711852220),(1253,7416487435123968778406),(1254,95667175825457),(1255,79169199677487),(1256,8486367051903113371681),(1257,508960090381475872),(1258,1116998270905163831),(1259,1040445877025054862),(1260,114363102093451),(1261,986402681496617099),(1262,74961887156120822445719608),(1263,123709018071185),(1264,134704738697416),(1265,1049399193229639718),(1266,136903694032953),(1267,544997684567400496),(1268,1121530463070650568),(1269,4058639521273291857951),(1270,136904298930380),(1271,119311240364231),(1272,14698496147),(1273,123709286916303),(1275,4169459582458443063313),(1276,15101141152),(1277,1933373),(1278,124807925784691),(1279,75264192533143952200892568),(1280,69823804902845401920643094),(1281,1008889889078911009),(1282,463901001544753174),(1283,508963937799643153),(1284,74960116115567355575533600),(1285,119310837670022),(1286,508960090112655377),(1287,14698520730),(1288,133605361361050),(1289,4538191809097369034784),(1290,120410483581126),(1291,136905573990569),(1292,6715263390866586460175),(1293,1067468024075223221),(1294,977397131509285006),(1295,553991138517336086),(1296,6973675491067398676618),(1297,8265123235304366096417),(1298,123708817023121),(1299,1117025756146049113),(1300,127007620407462),(1301,134156727935186),(1302,4501275802401184669725),(1303,1999021),(1304,16712098028),(1305,544971293066723360),(1307,1013428677710037149),(1308,67077793128495),(1309,4722803379867624931353),(1310,4722875425365692776465),(1311,396364601467789343),(1312,436899197540114461),(1313,58032903917492130325921817),(1314,436896997308620825),(1315,5030423857687630039024528848584735),(1316,133055605498061),(1317,4722911475605067800601),(1318,4169428061659701960721),(1319,15168299213),(1320,544999334170386520),(1321,508966138500882511),(1322,436896997308817433),(1323,4722875425365692899360),(1324,1035951624051876045),(1325,4722659249833927499793),(1326,136905037021384),(1327,3800470679781707800623),(1328,58034269170230913495998497),(1329,117269494144196338226946082),(1330,8043735295270669844679),(1331,69521204522110359302250644),(1332,544997684231815238),(1333,133605831123122),(1334,508960090113040416),(1335,123708951240857),(1336,1121529913046376658),(1337,15839109291),(1338,65893541556477994853998625),(1339,119859250684016),(1340,289712427268365160154757873716),(1341,113813010128967),(1342,114363102478471),(1343,123616834470152191827386402),(1344,936862535235461255),(1345,1035947225267167434),(1346,113813212225681),(1348,396364601467985990),(1349,18278913405857555884884976448859324482),(1350,15101263953),(1351,123709018349725),(1352,3800425643785433899033),(1353,122406174417886809864421391),(1354,1121523315976634537),(1355,6936750478822166659216),(1356,105563787100214),(1357,38689795484593007452479513),(1359,127004197142558),(1360,38689795687284129957158929),(1361,136355683926216),(1362,15100805201),(1363,1121523315976364201),(1364,1121529913046130869),(1365,14698561741),(1366,1094502268303687880),(1368,1040455772629491847),(1369,1121529911569744025),(1370,100063007858742),(1371,126457797533901),(1372,981897974974726225),(1373,1121529913314574503),(1374,508950193568473105),(1375,4722911471757045719072),(1376,391843957598208031),(1377,4169428084752130891850),(1378,1013428677374058641),(1379,1062973771504795852),(1380,16309387477),(1381,932325396946477102),(1382,851278747542053002),(1383,8560329705972183711912),(1384,4722659247085215547417),(1386,436897548205604886),(1387,436899747295928352),(1388,38689795552160196069810190),(1389,4722875449008146145360),(1390,123709018054801),(1391,123708816728209),(1392,932356186829086859),(1393,1103448436743397464),(1394,15839223965),(1395,15839273147),(1396,119861331779730),(1397,16376045725),(1398,508942495779250208),(1399,70376462598235),(1400,8707439725669981216800),(1401,16308936861),(1402,133606166700245),(1403,544983389170819097),(1404,1098948682185048096),(1405,1121523315976560841),(1406,133605361361103),(1407,16376094877),(1408,4169432588351288246319),(1409,126456051916854),(1410,133048558280751),(1411,534854176828936409132123234440),(1412,136354476007629),(1413,1121523865061089449),(1414,833236304170188832),(1415,1094495119531794579),(1416,120410415939655),(1418,1044962122311000233),(1419,120897083507512086381625426),(1420,14697521227),(1421,136355684122836),(1422,64080005226082965445083276),(1423,73148719792123664969474139),(1424,133605830910133),(1425,127008761258150),(1426,436899747295928349),(1427,891355518376336011034943488072),(1428,15839273117),(1429,133055538192507),(1430,851282596369686674),(1431,136355684122841),(1432,1022384193407967282),(1433,133606502359242),(1434,133605830860978),(1435,133605830877365),(1436,8295777898883607280199393268129810),(1437,1044962122311344334),(1438,436884902009831455),(1439,851282595832750218),(1440,1040451924338524295),(1441,14698373259),(1442,15839543469),(1443,14698520763),(1444,113261912383542),(1446,65288783368158364753363089),(1448,133055605539018),(1450,16242139341),(1451,8929264556105729319001),(1452,837770147548979338),(1453,124258774278283),(1455,136903761952921),(1457,1654957),(1458,1121523865061171353),(1460,950307905725718559),(1461,15168397517),(1462,1532077),(1463,16711639221),(1464,1417373),(1465,53199119357155448965939336),(1466,1121523315305275561),(1467,65288746528717261354746001),(1468,932356186828923019),(1469,548886),(1470,842261101785809043),(1471,837756402579759239),(1472,133601266884638),(1473,1482931),(1474,67077592064065),(1475,120411087610063),(1476,116562125742280),(1477,123709555220633),(1478,136904634466517),(1479,7121294492848293650486),(1480,932356186828841099),(1481,4722875446807444717585),(1482,846764701413171340),(1483,16376144045),(1484,4169459600052776591377),(1485,819750800968704143),(1486,1679548),(1487,120410483581070),(1488,1040445326933483655),(1489,133606166421685),(1490,1040455772629557383),(1491,133605360902291),(1492,1044962121035997319),(1493,136903761821849),(1494,1121523865060974745),(1495,1121523315305160857),(1496,130306356682952),(1497,61661120465599488792330378),(1498,4501523517975896342554),(1499,1121516718034378936),(1500,1008893188419747873),(1502,120411087560905),(1503,14027432124),(1504,544965794031984665),(1505,534854175943384603354314457224),(1506,4058752127206894788655),(1507,58033752499234822752165926),(1508,544999334170386488),(1509,98416425255046),(1510,8966135548799832473746),(1511,1226677109833320969141501487879933566155636742),(1512,91812912316438),(1513,123709286899872),(1514,127008760782983),(1515,8523413684433464967302),(1516,4722659249284238778385),(1517,65288783368158364753354897),(1518,8265082711157211136016),(1519,14698537107),(1520,4169459592354651783182),(1521,120410080534685),(1522,100065759912075),(1523,986404330562715795),(1524,14698537114),(1525,8486511180284925698087),(1526,120410483581063),(1527,120410818969754),(1528,4722659249833927507985),(1529,136904298848416),(1530,136904298856652),(1531,1013424279059169433),(1532,927828394320977935),(1533,544988887132012576),(1534,1013430326574571665),(1535,4169459592354651750414),(1536,463919145969926223),(1537,837756402579406875),(1538,69520835190863183124971534),(1539,7600923336362504347663),(1540,1089970077414260850),(1541,837768498281513018),(1542,810742502202261534),(1543,864790096045736000),(1544,8523328107792261324935),(1545,1040455772562309254),(1546,133606166544550),(1547,1035933472713662528),(1548,133606233923750),(1549,15168020650),(1550,15168037037),(1551,113259362132049),(1552,1035941176878358592),(1553,133605830647955),(1554,8264979100320718872634),(1555,8301958174457740894356),(1556,136905507045564),(1557,136904298463385),(1558,14698127499),(1559,4722875446807511826479),(1560,436884901741330464),(1561,8080619762471717273746),(1562,711635268088307742),(1563,136905036882101),(1564,15101034656),(1565,123708950962329),(1566,136905573990581),(1567,16711876789),(1568,4501523521824455581746),(1570,120410617634973),(1571,133606166700233),(1573,133606166601930),(1574,977328953398583327),(1575,1121523315976298665),(1576,927841585306673206),(1577,4464621029226963132433),(1578,515045623493308057539496787994),(1579,7084252339176946802713),(1580,1117019716348870822),(1581,1062973769357050028),(1582,8265069165717538734161),(1584,1116991675178483832),(1585,126457729892491),(1586,124806650757288),(1587,98967590600871),(1588,8929151952371149840465),(1589,1116992773347287094),(1590,120410080764061),(1591,391232578466561740325857394718),(1592,136903225057464),(1593,8523413688831578546310),(1594,1121529912039489715),(1595,8486430102296889712670),(1596,4169450602749730758703),(1597,1121521114201645228),(1598,98967590625448),(1599,62266321312731442619433038),(1600,927840490828922958),(1601,8486430115490425069607),(1602,981870484633411611),(1603,4058499894839288782865),(1604,136905507012792),(1605,4243188036150669549590),(1606,8929151952371149299727),(1607,83566574952471),(1608,67078330368097),(1609,1008905284121591904),(1610,711654509138894875),(1611,837756402310529047),(1612,116004383023174),(1613,1035926881885814886),(1614,4665414770292381391469059561095215),(1615,9150620988537844391975),(1616,6936520769399022952495),(1617,4058639521273291726862),(1618,123709555286215),(1619,3800421135787424604191),(1620,391843957598109727),(1622,4722875425365692973103),(1623,4464621008332886630425),(1624,15168135341),(1626,6973445782741283438639),(1627,4464575984431777832985),(1628,4722659249834464370713),(1629,8265069139324829949967),(1630,355810761995763743),(1631,105562780344367),(1632,864792845160399020),(1633,1008911880251736097),(1634,8486213926217247629345),(1635,105561304473647),(1636,1117027412326547608),(1637,463918595744325646),(1638,1103515515275239590),(1640,2373324208112046637570627813646370),(1641,90069032106221259437998118),(1642,927828391167139870),(1643,123708950945945),(1645,436896997912944662),(1646,950327147246575638),(1647,986402681496395921),(1650,6044886001461046055642087851098151),(1651,1040445877024596103),(1652,9150675054827546828889),(1653,1040455772562309263),(1654,914292853273387022),(1655,1094505016747073714),(1656,1121523864255791257),(1657,1121523314097250473),(1658,4538191809097368862745),(1659,13893214378),(1660,136353267327054),(1661,6715051740377945391136),(1662,123705595469969),(1664,1094498968896159890),(1665,7600878266832736665632),(1666,1121529912375124149),(1667,62266763768837797078106144),(1668,56826044448500371395133588),(1669,136354072633434),(1670,136903694655641),(1671,508942495779258400),(1672,75263602025642968384438408),(1673,34760712756848120325087279),(1674,124259042713800),(1676,26106183779),(1677,4538173794149170864150),(1678,4243161012903638130719),(1679,16712097980),(1680,14228717756),(1681,136905507004598),(1682,123709555376335),(1683,463901001410535438),(1685,4464503914743112024095),(1686,279803768687320857308079317017),(1687,896279553872953431),(1688,4464621008333423632416),(1689,5608458783280471924752),(1690,13825335343),(1691,9150404794861318774800),(1693,134700644655253),(1694,981870488190181403),(1695,977396026695229472),(1696,2028401911008532970001525452849180),(1697,123314123386407213708361757),(1698,2474738731405440922702194254536730),(1699,3837386685927263756335),(1700,981884780364947479),(1701,436884901741330463),(1702,4169401045560099987488),(1703,58033752467714024413855758),(1704,779210707002671249),(1705,4169428079254035488785),(1706,134702188298408),(1707,981886983952621703),(1708,133605897912431),(1709,6863008500583537827867),(1710,136903694917816),(1711,58035080944080237218766879),(1712,119311173255368),(1713,55617266144289887205113992),(1714,815239504021635225),(1715,614087779435331775747003375647),(1716,136905506529437),(1717,977344347165614102),(1718,65288783413198209518993543),(1719,508942496047685664),(1720,544983388365512729),(1721,4169459600052776476686),(1722,1121529912375025817),(1723,4464580493531110973495),(1724,107295856132375647535620130),(1726,103915124400186),(1727,75263491412736369298186390),(1728,98967590600816),(1729,4243192539750297198647),(1730,41210449345230768672792641907717226632),(1731,8523413675636834746439),(1732,9187500967539676381337),(1733,38689795687284131567771695),(1734,864793391291850816),(1735,6862891410292029530143),(1736,7600761173241753772063),(1737,4464575989931483717654),(1738,7600896314764337471503),(1739,65288156192370657376403591),(1740,1094494568299462824),(1741,99517682008208),(1742,1089973375009251358),(1743,981886983952359454),(1745,4464634545523806445655),(1746,133053390217307),(1748,133055538217083),(1749,711652310518341665),(1750,981886983549706264),(1751,1089990966792642584),(1752,981886985562972214),(1753,136350046101534),(1754,981883686357368922),(1755,1098983874678390940),(1756,1035889492785487943),(1757,9150422813660022513722),(1758,133606166577325),(1759,869295894763380881),(1760,4243142982560129671199),(1761,136354877939814),(1762,1121529909959033000),(1764,8928737595365431828512),(1765,124258371461259),(1766,981897980947685454),(1768,8265123232005697019962),(1769,4722659247634904244241),(1770,1035937327380496551),(1771,133053390217302),(1772,1017924576259162246),(1773,83570400698457),(1774,891791900586811473),(1775,837753100084912186),(1778,1089973374069727248),(1779,837753101829955608),(1780,1089973374606598168),(1781,981886983012835344),(1783,941308952808382478),(1785,8560307172581151916090),(1786,4169428079254035374094),(1787,1094498966211584147),(1788,1008908579233275962),(1789,4464630033127280664598),(1790,8929210531053753647218),(1791,45943424400946053786558495),(1792,1035947773545898086),(1793,1099011912694661288),(1794,1094498419207708879),(1795,126456320352314),(1796,126458870489184),(1797,8929061900173704495227),(1798,1035930177131929702),(1799,1089994267609227360),(1800,102262836715632),(1801,133053390217328),(1802,136354475147353),(1803,1116994970424639603),(1804,1117025760978100344),(1805,1117015865373171770),(1807,14698561675),(1808,136354877866095),(1809,4169428084752130891790),(1810,4464621008332886638617),(1811,4381461043096104420541146531512456),(1812,864778000075071521),(1813,73148092692936738978513031),(1815,7084387477404552478753),(1816,126457729917067),(1817,1089990970416521294),(1818,134151224402075),(1819,9150233649832362909775),(1820,7600743148397011410975),(1821,1017924578943885450),(1822,133056813555917),(1823,120410483581067),(1824,5829873738865894187058),(1825,8486322008206566809616),(1827,1035927977369919527),(1828,4178636939803597603165604030046250),(1830,149740858641077413048600771859197215293454),(1831,1008892085954682913),(1832,67704310442866373541879840),(1833,9150593953745940783137),(1834,8264961087019841667105),(1835,3800281511003024515097),(1836,450653699798844146766347419679),(1837,851268848849526832),(1838,6862481561285327970336),(1840,109407313256470),(1841,116004383023126),(1845,8080619720685040295950),(1846,517963990765715478),(1848,1581102),(1850,1302574),(1851,1531950),(1852,6973445782741283364896),(1857,1121520016300826784),(1858,1499182),(1859,6752084853856768852000),(1860,15101263905),(1861,100610615795727),(1862,1008921229322182856),(1864,4243161012352741466143),(1865,1121515068162900152),(1866,133053457252406),(1867,136902889349273),(1868,1121498023584948377),(1870,1089941486756053039),(1871,120407194837131),(1883,7084369463005371957271),(1885,123709286514833),(1886,123709286506641),(1887,10671226934),(1889,123709554925713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291415cc1491bd1 0xad420a80310886 0x375c5a884ed08d2 0x367401f840f1b52) (w 0x62c0c889f91c1e 0x23e40b18167031e 0x36a401d8da5030e 0x37c34a8d7d11d2)) (q (w 0x103c00484ec807f 0x112465c82b8856b 0x2141ee81950fe2 0xb6c40c84b1092e) (w 0x3e40798bb3008a 0x50c00e82b5042e 0x10340c386af0d52 0x158c6be83a5081e))) (q (q (w 0x1594234880d08ae 0x27e470781c9007e 0x1a544748da90076 0xd9c324404581be) (w 0x122c3f885190466 0x135c35786a91972 0x11c5af8d10832b 0x3e46eb81951bd2)) (q (w 0x50c00e82b5042e 0x1140da81931636 0xec207840d030e 0x158c6be88e9074a) (w 0x36a401f856508d2 0x532022c0df0d2a 0x13b407c80f381e6 0x10340238b5f06ee)))) (q (q (q (w 0x103c58d8047881e 0x383c2f087f08287 0x295a0c9c1ad1616 0x14ec70788191c5e) (w 0x1aa41f0801d0326 0x2c6c6eb85f31bd2 0x23a41e383a5081e 0x1146ce814309ae)) (q (w 0xec6be803f0ac6 0xfe6d480df0d2a 0xff2022c1630b8d 0x6840ce808103da) (w 0xff470c41439c32 0xfe01f86a28327 0x20320cac6a9115d 0x65425484b117da))) (q (q (w 0x7240a188f919d2 0x1146ce8da50b22 0x27e20a1cda9081a 0x176440b419583e2) (w 0xc401789e7089e 0x243447c80c908fe 0x67454b81a3057e 0x50c40481ef0802)) (q (w 0x2dc46d281951c1e 0x37c34a88190c12 0x386401f869b0cae 0x103c3388329064a) (w 0x11a444740c98076 0xf4434887f08287 0x1a546dd81931012 0x37a470c865701be))))) (q (q (q (q (w 0xb5c45641938192 0x6d40fb8de51012 0x64c70789f903ea 0x1aa470c80c91bd2) (w 0x37c34a88190076 0x2c2c35a87f08193 0x103435489f913da 0xbbc19841938be6)) (q (w 0x1a543548cb9076a 0x20241f882d10222 0x1aa4347833f06e6 0x8ce3d88815030e) (w 0x29142fc841b1be5 0xad62218dd716a2 0x103c15cc46916a1 0x70c12682328653))) (q (q (w 0x382c34a8b0b0fe2 0x37a434a881916e2 0xca440685f3056a 0x19ac70581931c1e) (w 0x3246d4840f16e2 0x1a5401f88190076 0x158a119cde901be 0x36740b180450216)) (q (w 0x103c5b8840d0466 0xfc34d8da90076 0x375a022c0c90cd6 0x2d7c5d788170492) (w 0x20342588045008e 0x382c0c98e0f0652 0x103435780c90cd6 0x20646d4803b16e2)))) (q (q (q (w 0x1a84022c0df0d2a 0xd2c1a082568193 0x294c1f783ed05a2 0x115c234880d1586) (w 0x23643f88dd716a2 0x1aa447c818f0316 0x10c420787b11b4a 0x383c0e48d7d074a)) (q (w 0x42e4748da9032a 0x11a44068ce909a5 0x42c2b18565008e 0x35f40ca8e0f0392) (w 0xec6d480c911d2 0x1a5401f88190c12 0x1aa41f7410b81be 0x1fc20c9c1c10317))) (q (q (w 0x32e42f985191616 0x135c3538e190a26 0x742f388f90ac6 0x37940c982bf059a) (w 0x2d4464b85fd147a 0x23a46be81c11bae 0x36a46d286a9074a 0xfc40c803b081e)) (q (w 0x37a40d280df0d2a 0x11602286a10216 0x3792085c1e313f1 0x31e400e41939542) (w 0x23a40858e0f07c2 0x2f8c234880d0192 0x182440c80451b3a 0x37c34a803b007e)))))) (q (q (q (q (q (w 0x1a4c6da403b9b52 0x154424b403f9812 0x1abc354859d008b 0x42e1e788428193) (w 0x65671986931b91 0x3a52119c3cf1b51 0xe945ce42b5932e 0x7cc01183ef0826)) (q (w 0x18344f043298d52 0x210a1dacae7138e 0x36a42d183b50652 0x35c712432981ae) (w 0x14f46d7853b110a 0xf643f643b59102 0xed66d483b507d3 0xfa463486af0209))) (q (q (w 0x38cc6d4860508ae 0x7c42d44105934a 0xca61da832887fb 0x4161ff826d0209) (w 0x168a15ac0d70569 0x412194c8430652 0x32340f986af0d52 0x2bc2082c4a90996)) (q (w 0x220435484cf0c1a 0x1aa404c8ad8876b 0x8c1bc87a48863 0x4141da84c90862) (w 0x22040f980d71c66 0xad46d741058952 0x169c6d481e7056b 0x296a011c9f30046)))) (q (q (q (w 0x18bc30486a3074a 0x131c3a480230d62 0x220419484a9020a 0x210c0f986af0d52) (w 0x36a41f48da9079e 0x4161ec8da88047 0x36a2194c4bd0ced 0xfa63d283b587b6)) (q (w 0x110e304862f1101 0xebc19f8cf10ed5 0xf9435483f1132e 0x1aa431685dd100a) (w 0x21c40e481f30d5e 0x18246d483d70046 0x2d5c56b43af9102 0x26dc3018c090b6a))) (q (q (w 0x33dc6d48b6d075e 0x21a40e4856f032a 0x74011887107d2 0x1aa42214195820a) (w 0x7cc35183af8d5e 0x1e141de8105003a 0x1152221cda9032a 0x1c242f980430846)) (q (w 0x40c33884131812 0x1f7a22ac109020e 0x68c384868701a6 0x7b422a8b7d033a) (w 0x1d2415a80d3877a 0x12f41f581991c66 0x1a84306888107f2 0xf943548b6d0d46))))) (q (q (q (q (w 0xfa4082801d03e6 0x36a41de802310e2 0x1e1422181998952 0x33c4e54195832a) (w 0x12842098b070496 0x34c3348a7d0946 0x1a8c350860d0bfa 0x1dac1d28e990082)) (q (w 0x20145ab8a9b07de 0xf945b783d71812 0x9dc13f801d03e6 0x4144408da9032a) (w 0x21c41f481c90d52 0x12a451385190046 0x12c471984bd0e92 0x33e01188711102))) (q (q (w 0x34e0e486a90b35 0x34c2b781990f09 0x21c41f48869019e 0xebc58f40cf8046) (w 0x21a46d486a90b3a 0x724082801d03e6 0x33c011887107d2 0x2702011cda90216)) (q (w 0xffc00e40cf8d52 0x2182069c085020a 0x2bb40da87e71202 0x2f44d5848f1b5e) (w 0x210c082801d0d62 0x8c34987fb0466 0x3443383db0217 0x1a4c6d483070012)))) (q (q (q (w 0xc6419f82eb0046 0x6665768866832b 0x26aa0cacb2b0329 0x2e0c18341f38692) (w 0x3340a542779656 0xd2c08540cd829a 0x3345af886710d6 0x3c405c80bd19ee)) (q (w 0x9dc004800d01ee 0x41435881f31b5e 0x65417582331086 0x8c3498b2b0ff6) (w 0x2f82078cda907b6 0x210c042801d0d5e 0x41411980f104da 0x3c6011869310ce))) (q (q (w 0x3de3a087cd10c1 0x7040e287e71b5e 0x210c01186930217 0xfba0cac6b10466) (w 0x218c0c383f11a82 0x1840bf87fb0f82 0xf5c069826d0746 0x1a4c6d4837f0d52)) (q (w 0x210c16680f10046 0x654082801d0466 0x7435481951cf2 0x219c1198843020a) (w 0x219a069c0230d26 0x7401186931196 0x1aa41198843020a 0x3d45af80cc82ff))))))) (q (q (q (q (q (q (w 0x9b41d18cf701de 0x21ac0c583a5055e 0x2b4419f834b1b5e 0x1aa41eb87fb02fe) (w 0x3c40428da90d5e 0x2400680bd0172 0x1a4c43382cd01a6 0x7411988430046)) (q (w 0x23f443040cd820a 0x6d40e087e71b5e 0x2400680bd019a 0x8c34986b101a6) (w 0x2f61198843020a 0x33629b853d1545 0x2f66d483db0179 0x34e354863712fd))) (q (q (w 0x2da077c5df1789 0x30e443040b781b2 0x1a3a078c1b50fce 0xd2c6d7886b1756) (w 0x7435483f1132e 0x8cc0788843020a 0x8c3498867076a 0x19a44f7868e81e3)) (q (w 0x3304078418b8d16 0x8cc08282e104ca 0x230c4eb40f1857e 0x1fec14d80f0832b) (w 0xfba078c0230d26 0x3c41d283bd114e 0xed46d486a9057e 0x8c34982331086)))) (q (q (q (w 0x104643874081e3 0x36d213bc37704d6 0x2a4c10a82830e3e 0xcd41a0834705ea) (w 0x214c6a48ca90562 0x1f0441b88630d5e 0x36d41b786930ff6 0x95213fccb10d26)) (q (w 0xdbc61b866b0c1a 0x16fc2da827e84ab 0x219c54d8daf059a 0x7411583b50d62) (w 0x8cc42186a9020a 0x36a401186930ff6 0x230c5af820084ff 0x21c3a084a51142))) (q (q (w 0x18ec52f8e330562 0xddc4298d49066a 0xb3454d8daf04fe 0x2f435786a910ce) (w 0x8cc42183b50d62 0x1fec082801d0456 0x1722100c0230d26 0x8ac35783350c76)) (q (w 0x1ac410085dd1a92 0x1fec082801d076a 0x25f2100c0230d26 0x8cc421834b020a) (w 0x9fe01186930ff6 0x3de0e287e701ed 0x66214dc5df10cd 0x4446d780f70696))))) (q (q (q (q (w 0x74100886b04fe 0x210c1da86b1020a 0x8c34987fb0466 0x2ebc5b7803e81ef) (w 0xd241a58daf10d6 0x746d48b6d15da 0xed43f38843020a 0x146401186930466)) (q (w 0x666011869310ca 0x12c4100c4a51c65 0x167a13fc0bd0952 0x1aa43f3827f0332) (w 0x1fec07b8233076a 0x1a8a07bc0230d26 0x1aa43178609019e 0x8cc42182cd0d5e))) (q (q (w 0x802067c105003a 0x1f346d740bd817a 0x12d456881998e82 0x1aa406784a9017a) (w 0x741198843059a 0x3dc43087fb020a 0x66205ec0230d26 0xed435881c1038a)) (q (w 0x3dc43082331086 0x219c05e80230d26 0x295a05ec0230d26 0x36a41d283bd114e) (w 0x219c1da8105003a 0x1a4c11988430d52 0x328443540cf8046 0x345429c8b8c81ef)))) (q (q (q (w 0x21942da886701ee 0x3dc4f182768333 0x1abc0cc842b0066 0xb3405e841501e2) (w 0x741158a9b1b5e 0x219c1da86b1020a 0x1fec11988430d52 0x8c3498865019e)) (q (w 0x3de6588db4819f 0x2f420a86af11b5 0x219c082801d0456 0x66601186930ff6) (w 0x954125827701ed 0x36a435784450846 0x36bc2da80bd01e2 0x66443586a91536))) (q (q (w 0x21941158cbd1c66 0x1a4c43382cd0ff6 0x7411988430046 0x3c61da86b1020a) (w 0x33c2fa825501ed 0x2a6c6d785b51b52 0xed43588105003a 0x8cc42186a910ce)) (q (w 0x21940cc886b0ff6 0x33e07880230d26 0x210c1da810b0d61 0x3c601186930466) (w 0x34345d78b6d007d 0xd246d78da90a7e 0x3c40bf834b10d6 0x1a4c3fd82331086)))))) (q (q (q (q (q (w 0x3da01fc0cf0046 0x34345d7868f0b9e 0x3dc28c8ad481ef 0x214c6a4803f10c2) (w 0xd241a58daf10d6 0x33c078817f067e 0x36a43fd80bd082a 0xed435880230d26)) (q (w 0x36a41eb82331086 0xfe0fc80e48047 0x2f635f81c51479 0x33e3d186bd0f39) (w 0x1d9a072cc6f0f45 0x3c63d0886d0386 0x1d8c3ce81c10a59 0x28e441340f79c52))) (q (q (w 0x8c116410590de 0x2b7c0fa87bc8217 0x6666ed886e82ff 0x3572100c269160d) (w 0x2643d042338a6a 0x307c62e886e8497 0x9de2258e8c84ab 0x1d1213fc61710dd)) (q (w 0x56c41587a114b6 0xc661368a2c856b 0x1fda1b7c69710c1 0x10ec12b43af97a6) (w 0xf746c5801c876b 0x1c03443e98bba 0x129c24084a480d3 0x360435b8c6087f3)))) (q (q (q (w 0x91c6ea8a808857 0x11165ea80b88887 0x1e5a22ac5210b3d 0x5ec384447f9c72) (w 0x17cc5d6448b82f2 0x14e620d8c9889a7 0x8be357841b045d 0x1e8a2bcc4d10039)) (q (w 0x44c50f459395da 0x199427186508b8f 0x112c29e85a28c77 0xb7c1b884008a7b) (w 0x1e4c0dc87388c93 0x1f342c5c58b0eee 0x7e4324466f9206 0x65e0f081968c93))) (q (q (w 0x24b22f3c2db0bcd 0x18744f546918d7a 0x1ac630a8d728d27 0x19235ac61311b5) (w 0x1a5c20b46b98d72 0x7ee0fd88fc8dbf 0x260237dc88b1809 0x1afc45247158c36)) (q (w 0x4c62dc81308e3f 0x2a6a343c1ed0d0d 0x103c0ca47278d7e 0x33629f80cc832b) (w 0x88a374c1c30dd1 0x1afc74342238d6e 0x98e36082628d7f 0x18a2360c6171c91))))) (q (q (q (q (w 0x1aec11646298d76 0xf940ad83ee8d77 0x1ae633986b887df 0x1c7a395c6b711b9) (w 0x70c6964777838a 0x1ef630e8bc68f17 0x1aa428980eb0cf9 0x3b6076813281d7)) (q (w 0xfba3e7c4230825 0x79c2d447df874a 0x20de5768e749037 0x31922e3c5290b8d) (w 0x2fea421c3bb0772 0x26843c748538962 0x21de160813090d3 0x128a43ec4d70c45))) (q (q (w 0x169a447c88f1762 0x38dc02b48a583ee 0x1e1c0aa881c80af 0x229e0d28c030d6e) (w 0x22b63a586b70e8d 0x123245cc23b1999 0x31dc35a448d8782 0x1e643d387a30f42)) (q (w 0x1e1c35b87828d6b 0x206435b881c917f 0x236e0458df49197 0x204a42bc3d110ad) (w 0x16c0d148dd9c5e 0x207202dc1850302 0x6120c0c75706b2 0x1840c24901930a)))) (q (q (q (w 0x21cc44d8732921b 0x20c2399c92f10de 0x21a43d3492d9ca6 0x8a611487f09263) (w 0x200c416834b1105 0x256e38c822c927b 0x20ac4188a430eb1 0x2bb44374969904e)) (q (w 0x25d60888a0492e7 0xa7e68f829f1461 0x25f63d182d70e61 0x24c4687497f8f26) (w 0x56c4ad49818f26 0x268616b8c3092b7 0x26024d2ccbb0f39 0x182463c4981859a))) (q (q (w 0x265e4cb875c9353 0x21324d5ca6d10cd 0x6824d9c7a30132 0x67202cc059121a) (w 0x381450a405b80b6 0x13ac3d580f28343 0x181a079c46908da 0x1eda14ac601052a)) (q (w 0x2352486c17502e2 0x184c41549c187be 0x36e442649c7905a 0x382c1b983cc9397) (w 0x1a5440249d78642 0xec1e649e38fe2 0x1a8c4db80670522 0x119c3068a0f0c0a)))))))) (q (q (q (q (q (q (q (w 0x237453642918046 0x27b45af8e0f1032 0x37c34a85190522 0xee1f5803a93df) (w 0xfae237897b0ac1 0x1a8c237cb3f0c09 0xf24bdc4670c1a 0x14645af8de9039e)) (q (w 0x37c34a803b0eea 0xfae1f5897a807b 0xfac4f6803d1c1d 0xf601189ef07a6) (w 0x104c14883d307d5 0xf445b8b87177a 0xf4c4bd403d8046 0x1814507829100ce))) (q (q (w 0xa4601184670c1a 0x25ee335803d1879 0x272430789d70d19 0xf42098a5d0cd2) (w 0x382a4f7c03b0522 0x183c53985b51836 0x27bc2f685f31c16 0x183c53949ef92f6)) (q (w 0x2bc24fac97b1c16 0x383c1e2880903aa 0x183c35485a30d46 0xec06f86950eea) (w 0x2974709803d0882 0x25ec705860f0522 0x6a40a489fe946b 0x1a8c6198563078a)))) (q (q (q (w 0x2401784ed021a 0x28d42ec8245004a 0x27bc01d803d003a 0x183c1488a5d081e) (w 0x436011897b1c16 0x17641128ca91bad 0x22243e68e0e8353 0x6a420a87771bca)) (q (w 0xf4c6ce89ff1012 0x37c34a810d07c2 0x115c4f78e13007a 0x27d43028469116e) (w 0x8c4bd8e0b0c1e 0x16d4301410d93c6 0x382c307810d13ea 0x20ba086c33f12f6))) (q (q (w 0x1a8a0d4c8090d2a 0x740d486a9196a 0x384c08683d107ba 0xcfc4bd8e0b0c1e) (w 0x4364f7803d0d1e 0x19c0be83e10501 0x25ee2fe89f10aca 0x85c45b8ced13e1)) (q (w 0x179c042809d0152 0x7204ec023057a 0x26846f2809d1a9a 0x132c2548192813b) (w 0x1aa404e8e0f0b46 0x1a54094409d8d5e 0x2720c9c03b01ae 0x384c351860912f6))))) (q (q (q (q (w 0x98412d833f007a 0x8744eb89c90826 0x64c14880230076 0x4341bb83730352) (w 0xf601e89ef0d1e 0xc9c2fa8ba31a45 0x7443a1409d843e 0x4360e9877f104e)) (q (w 0x172a0c9c44f1239 0x12c441041d38d5e 0x27b434744cb905a 0x179e3578b988b97) (w 0x4322fac4b11031 0x1c245bc03907aa 0x7940a4497b9552 0x101454549a18072))) (q (q (w 0xa524ebc49508ee 0x243c6d8497b92f6 0xc0c07d85671c02 0x203c73145678d5e) (w 0x239a487cbe30ac2 0x237207dc0fd01f6 0x1c646d681db06de 0x27be38c8cf511bb)) (q (w 0x17e44878dad1b62 0xdcc1b383cd00e2 0x87c68f83a5053e 0x2444f68b5f0a32) (w 0x197c518860d142e 0xf4c4f74367807a 0xe942b38db1003a 0x17bc2ee821f1a3e)))) (q (q (q (w 0x15846d688e70b5a 0x3224227841309fe 0x27b41b385450bf2 0x28c43068a1716be) (w 0xd22b3c03d0cbe 0x38c410980a51cc2 0x44c6e68a5b1bd6 0x1c6400e8d9f1522)) (q (w 0xf7417f83df0676 0x36b4700856707a2 0x104c27f88e70ac2 0x17bc12f82690bf2) (w 0xd9c6448545089e 0x14645af89ed0122 0x347c1d286a9142e 0xf4518860d0cbe))) (q (q (w 0xc9c0c9809c86cf 0x347c1b38dc50642 0x194201ec03d053e 0x2763338b831ac2) (w 0xf440e869710d5 0x2c00887648327 0x2e0c3284327801e 0x319432a43678cce)) (q (w 0xd9e3078367128a 0x1e9a2a2c0b50285 0xab22b3c74f06b2 0x1484048490f83fa) (w 0xb6416d8c0c93df 0xedc1de890293eb 0x28f61e980f6946b 0x2782521c16d11c5)))))) (q (q (q (q (q (w 0x2fc24f0cec313f2 0x3a1452bc3e502b6 0x297e51c801c94b7 0xc8e0a783230291) (w 0x20440ab8c950ee9 0x197c50b4157990a 0x1de41d588209503 0x2a2e2d68d82950f)) (q (w 0x26764aa899d0c85 0x1db2548c3d10839 0x2a4e0ad88311972 0x2a6e3b083491049) (w 0x64c70084d114ed 0x71439a44d18e32 0x7143a04a9d8fe6 0x356c3fd4aa1904a))) (q (q (w 0x2abe5408dc49547 0x145a167c2cf1105 0x30822a9c6930aa6 0x1e0a568c4150c6a) (w 0x1d62569c7a30376 0x3741724ad59ae2 0x14a43a742998532 0x11fc41042e58f4e)) (q (w 0x145424888b088ff 0x1d2c3e6887295af 0x7340e881d50eda 0x21cc0ee874a95b3) (w 0x2bc6376838095cf 0x18c2585c60f1689 0xc846e24b13887a 0x2c7e68f891d1502)))) (q (q (q (w 0x1d62595c5b31845 0x2cfe3a6876303aa 0x1ff25a2c1cd0efd 0x2ef420945858b0a) (w 0x186c44c4b4b970e 0x2d4e2908512969f 0x5c44e14b579062 0x2d76410892309d2)) (q (w 0x247a5b0cc170935 0x28404d87b7121a 0x2d845ea817696cf 0x2d74247808516ce) (w 0xf8449f417788ae 0x5de5ae848f02ee 0x9b41eb87150fe5 0x74042860712e2))) (q (q (w 0xb42ed882b0156 0x15a427487b70056 0x353c41540ab82ee 0x1c04280ab0b66) (w 0x208c05080091246 0x5de60a882a8157 0x2ac3f2891f0f6d 0x12d466581768157)) (q (w 0xb40508739105a 0x208c055890d0056 0x208a055c08516ba 0x21405089231a9e) (w 0xb460a882b0012 0xc13941778056 0xa1436582f70dc6 0xccc158830d04a6))))) (q (q (q (q (w 0x4741158715066a 0x1c6434b83d70fe6 0x1ed44148633010a 0x208c41281770f26) (w 0xb460a882b0c36 0x7430d822d0056 0xb460a882b02b6 0x116c28b40038056)) (q (w 0x474665849b095e 0x186461083dd0fe6 0x28c05a87391042 0x20a404288230006) (w 0x305441580150f6a 0x5dc3c9802b005a 0x2d400e4003904a 0x56415861b0c32))) (q (q (w 0x2f0a142cd3f1429 0x31b445e820309c6 0x10744188759007a 0x208c2cf85210a46) (w 0x285441384a9050a 0x56c23481a1014a 0x5dc01080290012 0xac0168c15002a)) (q (w 0x332c41142038006 0x20c41eb803c850b 0x300431185210fe6 0x107422b856109ae) (w 0x1ce4051801d194e 0x1e4c04282850966 0x20ac411801502ee 0x30540018c211042)))) (q (q (q (w 0x28e101802b005a 0x26fa142c45716c1 0x543c9808509ae 0xc10188211842) (w 0xac0168c1502ee 0x2dfc0f88aa4861b 0x44c2b287591996 0x1e4c651851708ae)) (q (w 0x1fcc1eb88231056 0x28c413830d0c46 0x21410188211842 0x208c00a81770f26) (w 0xac0168c150006 0x80e6f785a48147 0x1d6437685391555 0x80c28c85150226))) (q (q (w 0x1e4c0d088211842 0x6d460a882b1046 0x135c14285608343 0x20ac41185191802) (w 0xd9c35142039042 0x1fcc2b18b77031e 0x1454600811d09ae 0x2c7a186c1b50a42)) (q (w 0xc3618688311ad2 0x208a1b3c87d0fe5 0x330c413882b061a 0x80c0a48c211042) (w 0x6d43c988d5014a 0x5400181a101ee 0xac010802d182a 0x28c0bb80850052))))))) (q (q (q (q (q (q (w 0x5631187f28007 0x15a441086190509 0x1f943db84e91386 0xb62df8003010a) (w 0x3084651845713e1 0x1e4c04288210c32 0x13a445e87b70b7e 0xc01680610f6e)) (q (w 0x4745e8402d8156 0x19543f98c1305d6 0x13a459585411386 0x20ac2d989890f6e) (w 0x2ac3c98003005a 0xa7c58f402d9046 0x2ae2638cbe8147 0x8b20bbc7e11055))) (q (q (w 0x1e8a0d0c15b0352 0x80e4168747038a 0x2b82142ca9d0f1d 0x311c209430d88da) (w 0x1154418445b95ea 0x56c22a44af82b6 0x12ce01c8d9688ab 0x6ca22ac4551045)) (q (w 0x29f229cc0a10246 0x15a646188ab1712 0x131c56e4715814a 0xd7414e8c0e8fc3) (w 0x51c46c819b00b6 0x49c01c81ed0212 0x22ba02dcd5707a2 0x38a42918a4512be)))) (q (q (q (w 0x1f963c9815b0eb2 0x2943f0882700b6 0x30440bb405b87a2 0x20aa0bbc3d102b6) (w 0x22d4263861b129e 0x5dc3f0c7e5104e 0x1c5457e88250e32 0xf7c052882302b6)) (q (w 0x741e883d71012 0x56c3f0471587ba 0xf444128177014a 0xf7c4118b7f17d2) (w 0x6a41ee801d1012 0x5de1e883d70e2a 0x2944118e2b00b5 0xf5c38a83dd07be))) (q (q (w 0x2942b4817707a2 0x105a02dc3d10f6e 0x15a622b817789ba 0x186c1e883d70341) (w 0x111a0d0c3dd003a 0xf5c404815b08d2 0xf441ee801d0c36 0x223c65f87e2888f)) (q (w 0x111c45a882515fa 0x56c30d81a10006 0x7404383d71012 0xf7c3c9873907ba) (w 0x14845fd400387a2 0x2a4430b882c8343 0x16cc0d483dd003a 0x20ac21382430bb6))))) (q (q (q (q (w 0xf5c3db805b0006 0x13fc0a4400387a2 0x111e290851080b7 0x107238acaa10f35) (w 0x141c3e747e19126 0x23645bb80351612 0x38c14c82e104b2 0x29401c81fb024e)) (q (w 0x274444d429987a2 0x56c1668c2f0446 0x72443742239ca6 0x29f2111c2230f46) (w 0x197c34e84870906 0x245c183091566 0x120e231897085c3 0x49c1eb82e10679))) (q (q (w 0x142420942e186d2 0x2d7c0a68c710d1a 0xda4093844307f2 0x8e4121802b07ba) (w 0xb8617080250066 0x110e1eb803d1521 0x1942284c03d0b05 0xfe420984e30cc2)) (q (w 0x17b421380290676 0x22bc437433b9752 0xcdc5db45838f46 0x104c27186610ca2) (w 0x2ea42f683f9066f 0x6642c143f9884e 0xcf419f8d0f0b07 0x12fc32582e101ee)))) (q (q (q (w 0x118453e85610952 0x29465f8003066e 0xf7400e833b07f2 0xf440ad8009000e) (w 0xf7c12185ed174a 0x80c58643379752 0x26f45a58c2f0d1a 0x2400380031492)) (q (w 0x285425485dd02b6 0x29405a801d197e 0x261c05988bd07a2 0xcde19b8ba9084e) (w 0xcee1e883df01ed 0xfe621382431829 0x1d1c5f883a51391 0x177400e89cd185e))) (q (q (w 0x1184617820288c3 0x27cc1ee801d139a 0x17741e8815b098e 0x1c00480031752) (w 0x160a230c4a907be 0xb8407b801d05c6 0x56c254846107ba 0xc5d485dd07a2)) (q (w 0xb8e1ef80070012 0xf4230c3dd14bd 0xf5c00380090006 0x219c6ff87a28b07) (w 0xb842c181991102 0xf5c04883f907be 0x11cc5fa42e1866e 0xb8621382e305c2)))))) (q (q (q (q (q (w 0x25aa171c1131ad5 0x224c22143378052 0x2702170c3dd05c2 0xd746b143f987a2) (w 0x230c08480b686bb 0x2dcc03b829701ba 0x4242118542852f 0x8e446c8b77006a)) (q (w 0x330c1ae82970016 0xfe4052803907be 0x49c17083d1036a 0xa5e1c28bf08473) (w 0x140c02d435d87fe 0x1d2c14b881c80b7 0x1d0c1ae8812852f 0x6d447e823886bb))) (q (q (w 0x2d8c234886087f3 0x2c02221c8130d2e 0x2e1c2a14583859a 0x1b0c42b84428c97) (w 0x110e28c84a907f2 0x21542a3c2e10a8d 0xf32221c60f0886 0x141c0408d570336)) (q (w 0x2741ef804b170e 0x131c4f984bf0b42 0x206224800707a2 0x380204ec36f1025) (w 0xdbe2ee85df1752 0xfe432588570139 0x112422180810a8e 0x20625482e10a32)))) (q (q (q (w 0xdbe0c9836f14ed 0x215a11cc2390675 0x2440c9809d0a42 0x2d64302433b8472) (w 0x158427184130c1a 0xa5c1ff4443800e 0x1314042801d139a 0x27bc22181430a8a)) (q (w 0xc17083d102b6 0x11a411c80070012 0xa5e2cf84a90676 0x104c5b5860d0f91) (w 0xd72221c56109c6 0x1314042801d139a 0x11a422181430a8a 0x8e4254833b052e))) (q (q (w 0x56c00380090006 0x2324352429787a2 0x11a414b89490c1e 0x2be214bc4a90676) (w 0xf744e681b50cca 0xa5c26385a713e6 0xf440ad80810006 0x169a040c009000e)) (q (w 0x2e1c16b86a11cb6 0x27cc45e8de50a02 0x215a14bc023098e 0x383c11c82e119d2) (w 0x20470981a9052e 0x2061e8815b0952 0xa5e0e083f91b59 0x56c1ee899f0039))))) (q (q (q (q (w 0xf4438c8a770d5e 0xcee0408bed06de 0x2045f682970e31 0x13d46d6429787a2) (w 0x746cf82971c4a 0x64c53b83dd07be 0x118c5f683d10e32 0x36da14bc08114fa)) (q (w 0x7b419f833d05f2 0xf4400e829915da 0xa661ee866505c2 0x104c14c8a4b1b59) (w 0x24421180330a42 0x12f46f580a5094a 0xcec14b8239013a 0x56c19b8a7d08c6))) (q (q (w 0x1c640c98a770046 0x2045f6836f07a2 0x27c4107403387ae 0x206019802308d2) (w 0x2c8c53b82250e45 0x36f42d984630826 0xa5e1eb83d10e32 0xdf457681b511f9)) (q (w 0x27419e8a77067e 0x199414b86b9048e 0x74140821d11c2 0x2f7c0c9871907ba) (w 0xf401983d105fe 0x83c040826d07ae 0x84c35940818066 0x2045ef82478eca)))) (q (q (q (w 0x168a14bc03307ae 0x2744f982999506 0x64c01986650d72 0xa6217cc3d70b66) (w 0x223c05c809d098e 0xcc1ef83dd0d72 0xa5c30283d70326 0xbe432884e70102)) (q (w 0x20412382ff0b66 0xa661eb82970066 0x1bb451983591b59 0x27cc4fc85a3036a) (w 0x2741d286650826 0x17e435c86a30d3a 0xcc2d9829908c6 0xa5c1e887190326))) (q (q (w 0x279c700429987ae 0x1ae217cc19308b6 0xbe4692809d1172 0x441ee801d059a) (w 0x2cdc304860f14ee 0x193c535860312c6 0xa5c0c987190532 0x20412383d105fe)) (q (w 0x8a14bc03307ae 0x204123829717be 0x384a040c3d70066 0x12a41ee8609096e) (w 0x6a42b28e3f0e4a 0x1abc1e8815b0353 0x91e040846b07ae 0x19c030894718c5))))))))) (q (q (q (q (q (q (q (q (w 0x20414bc46b0aca 0x25b45ad4247848e 0x743048a77059a 0x1abc0ad855d0c02) (w 0x11b41eb83d10e32 0x134214cc081048e 0x318c03186050c12 0xf7400e806388da)) (q (w 0xa642d9808107a2 0x2061eb82470046 0xc9c11d83e91831 0x1c64357815b1746) (w 0x183c304802307a2 0x15e2123c3d714ee 0x29dc1238e0107ba 0xf4438c81930c12))) (q (q (w 0x18c3b2424787ae 0x1c646578dad0242 0xf7400e808107a2 0x64c01983df1b3e) (w 0x18e1eb8a7707ae 0x11b43b28bcb1bed 0x91c03185b31666 0x2041eb80330046)) (q (w 0x3e407a89c280c7 0xcc1098e3a848f 0x18c123846907ae 0xa5c03140338102) (w 0x11a401981a90066 0xf5c35783d102b6 0x7ec2c5403380c6 0x330a031c9031986)))) (q (q (q (w 0x2062c589030f9a 0x119403a87ef00d9 0x295203ac09f13b2 0x87c17441a9882a) (w 0x175c1338c58848f 0x114c13485f6852f 0xa662ef8d7684d3 0x1df2174c5210e55)) (q (w 0x28c43c28b510de6 0x14642d48487111a 0x14fc3a681150a6a 0x27b43bd83d10ee6) (w 0x6ca17cc15b117e 0xe3a0b0c1610136 0x7840b0433b84da 0xefc1e1801082c3))) (q (q (w 0xd761ec80de8023 0x27b21b7c9c30045 0x37f21bec5a7144a 0x37a1dfc46917da) (w 0x13420e40df87ae 0xd2406f880487d3 0x1fb4576888081bf 0x37c026882f01ae)) (q (w 0x37e026882f0ed6 0x1a721fccb050fd9 0x213c30489f30aaa 0x1e942548431089a) (w 0x220416683810b46 0x134417815b0fda 0xfe41f480cd0046 0x12c421843e981be))))) (q (q (q (q (w 0x20bc16683e910e2 0x261a1fcc7ed009a 0x29402d84238062 0xefc38488c30072) (w 0x37c5a188bd13e2 0x21721dfc02308d2 0x10541b784d70c46 0xfe41df884e86df)) (q (w 0xd2c5138628877f 0x35c438803d110a 0x2014026882f07d2 0x10c61fc884f0066) (w 0x140c533833f1a95 0x104c24588bd084e 0x22844c38be91696 0x37c1f488710286))) (q (q (w 0x1fb4026882f059a 0x10c41fc884f0046 0x122c1b78a1481bf 0xefc06f80a501a2) (w 0x213c01988050862 0x185c116802307f2 0x2204026815b0fda 0xa244a582b881a3)) (q (w 0x264a06fc0d107d2 0x2c4c27c860b0516 0x12f45068691089a 0x3443a488810596) (w 0x20bc1f4887101ae 0x20fc3f6804d02b6 0x2fb44ed80b881af 0x18744278b9f08d2)))) (q (q (q (w 0x6943f680df01ae 0x8c74e40d181a2 0x1340ad87ed01a2 0x11ec36a404d835e) (w 0x1361ae804c81a3 0x35e28a895f0b3d 0x37e1f2815b1971 0x1f6a0d7c70109c1)) (q (w 0xa2630b83d107ba 0x155a051c0a30099 0x185c3b442b985ce 0x1321aec3e10ea6) (w 0x15b4373436f982a 0x2f940b043bf8ad6 0x36ac1ed88dc82c3 0x1321f4c3e50ec6))) (q (q (w 0xd745c243f99a3e 0x1d8c6d5854d07d2 0x1c6038804c87d3 0x1d84218c16317d1) (w 0x36ac1f28b3f07d2 0x2e143b144438ec6 0x1d9c3d58c148893 0x28420a841b0366)) (q (w 0x2e9c26b87511512 0xec01e85630b0e 0x58c1ae83db0892 0x1d7c0b083e90ec2) (w 0x36ac1f28b3f07be 0x1d740da8a030ec6 0x1af43b4435d8886 0x1cd404487f687d3)))))) (q (q (q (q (q (w 0x1d2c04488508887 0x114e50687348893 0x118e40186bd0ff9 0x21ca1f4c3e90ec5) (w 0x1196497874b0afe 0x218223dc36d0655 0x200a245c8670d7a 0xac225bc769022a)) (q (w 0x12fe1138ca904a6 0xf4440186b7100d 0x2b0402e44c582b6 0x9ac013842889a3) (w 0x9ae665805c804f 0x204a214c6550099 0x1dfa270c8190d7a 0x324a27ac7830d7a))) (q (q (w 0x1762283cd810d7a 0xabc11282bf004e 0x342a013c6ab0566 0x24bc0a9815911c6) (w 0x15165f98bf882b3 0x21ea20fc3c1083d 0xdf22a3c86d0d7a 0xf543c7437d83fe)) (q (w 0xf141e0842a8aaf 0x89c1a6457982b6 0xe9418c8604869b 0x12c44682f90c1a) (w 0x1aa44fc85a70826 0xf1c61c42f98b52 0x30c51484ce8633 0x2254158826d044a)))) (q (q (q (w 0x1fc44828c9d0e6e 0x15141e886ab05f2 0xdf45f9878d07aa 0x56c1e783190b52) (w 0x1a0c13680268187 0x1a743028c0d0b6a 0xf041f986011462 0x12c446860d078a)) (q (w 0x15144fc85a70826 0xf542d48bf30f1a 0x9e061815b06fa 0x1902061c6a909ed) (w 0xbcc35485bd0b6e 0x30e1a680c285f3 0xfdc11986591a41 0x9e013815b07f6))) (q (q (w 0xccc6438351059d 0x7fc26288ad0222 0xb3e0ad86ab0802 0xb3c19f89670989) (w 0x36ca1a6c15b0782 0x1adc3b443fb922a 0xfec1a685458eda 0x9c2a2434d804e)) (q (w 0x27e466486a08aff 0xf04013858b8b4e 0xd341518d9b03fe 0xf3c62d434d82b6) (w 0xbe44d684f68783 0x1894453838f04de 0x36cc2d9804d05e6 0x1cfc46583d518b2))))) (q (q (q (q (w 0x15fc113822b1b86 0x89410284c50af2 0x56c354830b069a 0x178c2154227804e) (w 0x89e0138579044e 0xfec112825b059d 0x2672167c027044e 0x262c685830b82ba)) (q (w 0x135c515434d809a 0xf0420a8ccd0a2e 0x1741a685b3182a 0xa8c1e88111059e) (w 0x56c465821d043e 0x89c1fd80bf0e7e 0x7fc61c40bf804e 0x13142a280bf115a))) (q (q (w 0x30a05fc02702b6 0x3904102826f075a 0x321c44a89ad05f2 0x18946d988bf0222) (w 0x15142df86ab07aa 0x13417988ad057e 0x342c262873f1196 0x9641328c191316)) (q (w 0x9c05f82df043e 0x249a05fc15b044e 0x13417585b319de 0x28b413689550716) (w 0xf541fb8db302b2 0x131439f88cb0d52 0x2fc1e388bf074a 0x172205fc15b004e)))) (q (q (q (w 0x1bbc15885af0c4e 0x9bc4b086cb0126 0xbcc11586ab04e2 0x23416289608187) (w 0x30c15987170126 0x220c42088790fa6 0xccc1a18351066a 0xf3c465822b0d56)) (q (w 0x56c1ea8db30222 0x370c113824d098a 0x9c2a280bf004e 0x22c1e8826a804f) (w 0x29bc67c8057115a 0x164401387cd02b6 0x223462540579b86 0x169c3c68413019a))) (q (q (w 0x29bc02b85a913f2 0x56c01381fd0f9a 0x56c01381fd1856 0x141c1328400804f) (w 0x9c0ad860f0d36 0xf1c100850680af 0x19a402b86a3078a 0x9c5b2868d0cd6)) (q (w 0x2d7a02bc15b06ea 0x1bcc24540bf918a 0x2fc644804d07d6 0x33c08e851906ea) (w 0xf4402e846307aa 0xa8c0ad83cf16be 0x15e02b80bf804e 0x183c20985f30a0d))))))) (q (q (q (q (q (q (w 0x9b42d6860312c6 0x134179838f0c82 0xa8448e866902aa 0x118c27080cf09ea) (w 0xf5401383d10d52 0x2d9402b81ef079e 0xdd405f868d0cae 0xa3c567405782b6)) (q (w 0x1dc41e886a90d12 0xfcc34240bf82b6 0xf145ce40c382b6 0x183406182a10a0e) (w 0x138417980bf0ee2 0x118c691804d079e 0xa8c0ad83d1004e 0x19b45cb85068187))) (q (q (w 0x30c2f684130cd2 0x1dc402682f3017e 0xf3c27082a31a46 0x9c0ad83d108c6) (w 0x285c1b68506817f 0x9c0ad8b970d1a 0x197c489804c8187 0x2fc2a3822b0186)) (q (w 0x118c27080cf0222 0x56c1ea83cf07a2 0x2fe013805707d2 0xf442318975019d) (w 0x30e013815b07d2 0x30c2a38b31159d 0x1a0c32f804d05e6 0x1aa42838b970cae)))) (q (q (q (w 0xf3c27080bf0546 0x56c1e8846307aa 0x56a061c02700ae 0x2cc41e04155883e) (w 0x138417982a30d52 0xf440138463079e 0x2d44245415982b6 0x13401385f90de6)) (q (w 0x8060ad83d100ba 0x8042ea8a050a8d 0xbcc0ac860d0316 0x1414341865f009a) (w 0x44427085190cae 0xf4423183d5019e 0xdcc10e805707d2 0x2fc01381550186))) (q (q (w 0x1320acc15b079e 0xbac179820191ce 0x104c11584ff066a 0x113c2f7860d0a8e) (w 0xdcc0ac868b0d3a 0x33c08881550186 0xf541e8846309c2 0x15c1f4815b079e)) (q (w 0x9c49780bf004e 0x15e40786f2804f 0x9e0ad80271ce1 0x7dc52140bf845a) (w 0x1e4c4be82ec8187 0x17dc1338150819f 0x9c09c415584d2 0x4541ae8eb68273))))) (q (q (q (q (w 0x56e1ae875882b3 0xb6416d8d5f13e9 0x1d140e2882a844f 0x9360138cac845b) (w 0x96601386150c61 0x1cb209dc0270275 0x1d3a137c7310382 0x9be13781d7038a)) (q (w 0x82610482050669 0x205a138c0270b1d 0x2b5a147c81914d2 0x132167c1130a46) (w 0x18cc18442d9924e 0xbe617e804c85db 0x13217ec6630099 0x193c02643098cce))) (q (q (w 0xd36326804c8687 0x1321b9c6510099 0x16cc02643ad8ca6 0xf1631986708783) (w 0x1321f4c8d70099 0x9c1f843eb8c8e 0xc1e319830687e3 0x166a1f9c0270b3d)) (q (w 0x197c02643fb804e 0x10ae332804c883f 0x19fa227c0270cf9 0x9c33d4463804e) (w 0x131601386808917 0x132270c4e30099 0x18cc27644e389ce 0x13b631984ee89cf)))) (q (q (q (w 0x18ba274c4e90099 0x9c31544ef804e 0x141e013862c89eb 0xc122a2c0270b39) (w 0x198402643058c66 0xbfe17f804c8a8f 0x18c21f6c02707d9 0x9c47a4579804e)) (q (w 0x163e31985b48aff 0x1322cdca110099 0x28c4026459d8e1a 0x168601388ae8b3f) (w 0x1322d9c02715b5 0x18cc58d45b59592 0x16f6454804c8b6f 0x1322f1c027164d))) (q (q (w 0x9c57745f394d6 0x189e01387a88c4b 0x2d42315cb330099 0x1f54026462d8c66) (w 0x18c6587804c8c5f 0x2cba323c63316a9 0x18d4026464b8c66 0xd4e01383528c6b)) (q (w 0x1321ccc3990099 0x234c026464d974e 0xc5601383148c9f 0x22d2328c02717b1) (w 0x9c6174653804e 0x19660138b928cab 0x13221fc43f0099 0x2494026465f988e)))))) (q (q (q (q (q (w 0x198e556804c8cc3 0x132332cc290099 0x9c4a94667966a 0x19c6644804c8cdb) (w 0x13233dcbcd0099 0x18cc156467d9642 0x19fe48e804c855b 0x132340caa90099)) (q (w 0x348c02646839a02 0x1a2e3198a488d0b 0x132348c9470099 0x333402646a5936a) (w 0x1aae49c804c8d53 0x248235bcb810099 0x9c2be46b9804e 0x19e601386788afb))) (q (q (w 0xb4a35ec027112d 0x9c52342d3804e 0x1b566ac804c8d87 0x1ba2377c0271ba5) (w 0x9c4ee46e9804e 0x1c26515804c8e03 0x383a386cabb0099 0x9c03247258c66)) (q (w 0x15062a0804c80cb 0x3672396c6331c79 0x18cc715473f8c66 0x1d36701804c8e93) (w 0x1323a8c0271411 0x31d402647539ad2 0x1d966cc804c8ebf 0x132286c0270a19)))) (q (q (q (w 0x9c037476b9a0a 0x1db6559804c80df 0x1323b8c0271329 0x9c51d477b9832) (w 0x11e31980468eff 0x3923c2c027157d 0x18cc01140e5804e 0x33631980cc8047)) (q (w 0x13231dc63b0099 0x18cc14847a594e2 0xa7e14f804c8523 0x243a07dc0fb0099) (w 0x2abc02647a98c66 0x1236246804c8f93 0x278a3e7caf30099 0x1c8402647d58c66))) (q (q (w 0x1f6e540804c8e43 0x42a01dc6330075 0x132085c0270c66 0x25ec02647e395a2) (w 0x1c7638e804c8fcb 0x1323f6cb2b0099 0xb4026445b88b6 0x14ce0138532805b)) (q (w 0xfd23f7c0271265 0x9c22643f5804e 0x18ce319885e889b 0x35a402cafd0099) (w 0x35d40264027804e 0x35e69b8738809b 0x208e6d8834b0325 0x17ac145c28b0e2d))))) (q (q (q (q (w 0x10f437a8713042a 0x1f4c226865508fa 0x151416688791082 0x24b4278893d1162) (w 0x12a426388c31232 0x24c41a58341068e 0x856357832d07ca 0x2fa23ec8cf1031)) (q (w 0x148443544f19116 0x6140cf482f90c2 0xed42834185972a 0x29b4406419f89de) (w 0x1fda1dac8191026 0x1f5405f483f94da 0x21563f480be909f 0x215e1fd81bd0aad))) (q (q (w 0x29b43fb868b1695 0x15bc3fd85191006 0xf543f9485d8ee6 0x6f40ea885f8f1e) (w 0x215a42ec77310ba 0x215e42e87730a32 0x146442b8b250fe5 0x1cd242bc85d0ee6)) (q (w 0x1fa4085485d8f9a 0x1fcc0e686a690e3 0x201c02e87d5079e 0x1cb437680bf0eaa) (w 0x21c43b987e90c96 0x27b243ec8570ffa 0x1ff4438887d0c8e 0x79c173485790ae)))) (q (q (q (w 0x5c200487183d6 0x8c3968ae4802f 0x27b442a803b0e5b 0x3fc1d1487d90ae) (w 0x31142fe8bef09ce 0x192c1de816d18da 0x21f442a803b0046 0x10401f464b90ae)) (q (w 0x1745618800807f 0x1fdc13b84410b7a 0x115c2408469099a 0x1dca240c5911006) (w 0xb342408be309be 0x1fcc3f88db10faa 0x120640183d507b6 0x744266c85d0ff9))) (q (q (w 0x6e426644df83aa 0x137c3f98557037a 0x3740398124899b 0x1cac40044df8366) (w 0x5c5b8836090bb 0x6d472a87f3078e 0x23c43d743618f9a 0x32c04d80a10fb2)) (q (w 0x1f5c24080be8197 0x18543e687fd07c2 0x42446187f71006 0x23bc13081468903) (w 0x65c1e483cb024a 0x32c06d84810346 0x64402589a08347 0x4940d987d9031a)))))))) (q (q (q (q (q (q (w 0x32e06581a300e6 0x51c350826106f5 0x6340c881251342 0x37426f80730fb2) (w 0x32e06583d501c6 0x17644018e231001 0x96c1338a0b00ba 0x40c3d988ef0292)) (q (w 0x1f643d78d511aca 0x26c05087f7024a 0x1ff40658085014e 0x3594477409b8f9a) (w 0xe402087d91aa2 0x26e0da83610136 0x26e04d84cd0ee5 0x1c2440085df0b65))) (q (q (w 0x141427f85b50c12 0x200c40384a910ae 0xdf42d483791d7a 0x73c3f9878f0ffa) (w 0x6d43b981cd036e 0x2172065c09b0eaa 0xb9c27f88030e12 0x278428c864b100e)) (q (w 0x2b7c761817f1d7a 0xf543f981db0ffa 0x32c04d8755036a 0x1ff418c87f2824b) (w 0x4943c781c30382 0x6d404d87550196 0x1bb40a08c268137 0x1d543fe85a7002e)))) (q (q (q (w 0xa140df81c7078e 0x26c39a81b50f1e 0x2fa092c3d50197 0x1fa45f181419b62) (w 0x6b429b83db111a 0x75c3fe87550b52 0x32c09287f303ba 0x32e04d8735036a)) (q (w 0x1dcc0dc81d110bd 0x26e04d87350196 0x32e08484c90b49 0x35603c80d517ed) (w 0x1e437680cb0291 0x49630b80be8197 0xf1c3f982e707d9 0x26c264871d074a))) (q (q (w 0x3b0c325817f19fa 0x1fca0a4c1f50b52 0x1fc405f83cf0572 0x31ac403809b0ca6) (w 0x7dc1e3858a831b 0x135c2e3878e8323 0x1aec23488bd17c6 0x1d5440381910fe6)) (q (w 0x6360c687fb00ba 0x39da0c8c6bd0fad 0xb5c3a841a38dde 0x26c45287f31006) (w 0x6343f481490e6a 0x194c1ec87f0831b 0xf3c32987f0839b 0x7462c4805c839f))))) (q (q (q (q (w 0x6420ebc657089d 0x73c0e687f305ce 0x1cd43f4809b0ff6 0x2aac22d41918292) (w 0x2bdc20d84d71002 0x192c28c805d03a2 0x1fdc40387550f1e 0x6460c681911146)) (q (w 0x228c3f483db0281 0x192c2d141ad835a 0x182444384ee839b 0x3b0c1de86a307b2) (w 0x2fc3ea80c31006 0x192c08581cd0952 0x8ca061c7f7156a 0x63416b83f1067e))) (q (q (w 0x27cc0fb81f10fe6 0x5240e685a70e6a 0x26c32580c31006 0x184c34288008187) (w 0xfe20e6c8030186 0x2a3c3f982d70fbe 0x1cd4061809b06c6 0x30c05188030292)) (q (w 0x7dc7418a8e839f 0xfe41d280bc83a3 0x1cd406181ad0f1e 0x17bc33140bd8292) (w 0x1f458e42339002 0x2e3c00b836d11de 0x14d402e8df50466 0x169c29f853b13da)))) (q (q (q (w 0x1fcc0fb87350186 0x1e3c0a48443017a 0x200c0e787f7035a 0x1f601e80be802f) (w 0x2f600b8cd70319 0x39ac0c6c3eb16d5 0x194c24387fb0d3a 0x1fa40c886ed0952)) (q (w 0x1fdc3f885a70b52 0x2f40a484430186 0x2f600b81ad0f1e 0x7c417387771005) (w 0x1e3c0a48735017a 0x5c36387f3035a 0xef45df83fc802f 0x5c05ec5a70dda))) (q (q (w 0x73c0c885a6839f 0xf042f787e48323 0x105440084570b7a 0x12d43588df5092e) (w 0x14d402e83af0112 0x200c0c881cd0b4e 0x52439a81ad0f1e 0x107c3a841918186)) (q (w 0x30c00b809b15fe 0x7dc3f982d703e2 0x52439a88030322 0x1a841c883028293) (w 0x195c24541919706 0x20c456c8786835b 0x73e2ee8462839b 0x2fa119cae71061)))))) (q (q (q (q (q (w 0x75440942858c36 0x1e4215cc8090eea 0x20444098df90afa 0x26643c843198eea) (w 0xcba1b0c2251952 0x2fa00dc3310036 0x1b3c12243639b3e 0x494437424587a2)) (q (w 0xdee30b88ea86db 0x2d121bec3df0135 0x315c41343af83b6 0x2fa1d7c15b075e) (w 0xfae00e83cb9a6a 0x110e3be81bd10c1 0x72240c6950249 0x7543c044cd824a))) (q (q (w 0x129a0eac86d1056 0x137e05a82bd0bfa 0x274a29ac7cd1cb1 0x14437f845f08ee) (w 0x1eb444484991672 0x18542a6809b0fea 0x17408c88030962 0x200c30a853480a3)) (q (w 0x69440780510ffa 0x14f442987fc80a3 0x200c34288070c6a 0x143c0d2880f0136) (w 0x17420d88010b7a 0xfca028c051082a 0x2d2c01141198952 0x146442a8d030a1f)))) (q (q (q (w 0x14d632587fd0136 0x14d442b872d0fa9 0x185440c453590aa 0x14ee30a88fe8a6f) (w 0x162640c87d10f05 0x162e4098ddf0769 0x98a2d2c033017d 0x1f122d9c34b0a42)) (q (w 0x2d4c3d345d994c2 0x2e2325c0a30f32 0xeac6b7466387ba 0x1bbe01489868d9f) (w 0x144a37fc893017d 0xf7437f472d8c22 0x13b41b747518066 0x1d442ed82130dde))) (q (q (w 0x11b4377c7ab01f2 0xe9414282b48ea3 0x129c44f80590d22 0x1c01983d11722) (w 0xad202ccae1003a 0x1a44142882b1276 0x1c253809f113e 0x1d4402c8ae1003a)) (q (w 0x13ac276850307ae 0x3e4377803307a2 0x11ac5bc856480b3 0x24202cc6ef00b2) (w 0x16408783d71306 0x27e2638ac480b3 0xfba15ac1c91059 0x13b43b246ef939a))))) (q (q (q (q (w 0x85e10d8219042e 0x108a10cc4af104d 0x16407c81330052 0x1a7430484ee8437) (w 0x1e8c35b897f0847 0x21ec1158ca8895f 0x27a42ce8751927a 0x200c53b869d07b2)) (q (w 0x108c018802f06de 0x137c34e442380ba 0x108c15f8cbf003a 0x12a45378031005e) (w 0x12a425780bf066e 0x14040998a6f066e 0x2ba427684eb081e 0x164096821b01f2))) (q (q (w 0x219c30988648847 0xf64703841709bf 0x12bc21186af1126 0x135c53783370952) (w 0x1404253836f08ae 0xbc2758029025a 0x4cc018821b09da 0xcda211c05901f2)) (q (w 0x164099842309aa 0x86c2758411081e 0x192c3ce441181f2 0x8546a54423821e) (w 0x144c70a8917059a 0x7402e8b5700ba 0x85608783d9079e 0x1a5c10a8e1b0a25)))) (w 0x27c02e84d7021e 0x28c02c812d0822 0x3e410d8ae909da 0x42b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,932345737978658880),(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,869298643206906003),(9,1116972981198831736),(10,58035154348203282918801439),(11,1013412182954844214),(13,88859811129698100147765288),(14,1425454),(17,14630740083),(19,62567150477271541508997142),(22,986393881107906624),(25,13893034107),(27,1115158413742489773173568690765327174625009678),(29,102265118482547),(30,16711630971),(31,62871263855899622390243468),(34,37178527655730861717446670),(35,9187428918740993122419),(37,14564335804),(38,1121515066619011186),(40,66195403752197569445617687),(41,4243161012903637934105),(43,55011954648203291053981783),(44,950373333110866071),(45,7859263322892843270280),(46,1491030),(47,111611974123661),(49,932350686586437665),(50,1117019163707097185),(52,126457729998987),(55,292766415130451997),(56,136904365752434),(58,936862535705043083),(61,7564029863616033464461),(62,16711630958),(63,74055450753084659509764157),(64,105563720744993),(65,918831641232777354),(72,1523798),(75,123708951240849),(77,12214255649),(78,1008926175781675104),(79,1013428677306949777),(81,16711876722),(85,8301976199303757439023),(88,4058747620859629396006),(91,7711585796857854591121),(94,1013412731234263193),(95,999534),(96,103916399558768),(97,1013409982253522998),(98,4501298320399858393117),(99,5903674262249538740366),(100,37178048031371698632917006),(101,557121380504172481232485064840),(102,123709622001779),(103,7084261372214187917342),(104,32946918298133546993516578),(105,37178933583177474428526617),(106,68007981018575742002372745),(107,9150449851753615007760),(111,292766964819157017),(112,304567404733485990960005644319),(114,5829819702818466299934),(117,20439334824658866588895419905951989782),(118,819742003734683782),(119,36574175502955779451183151),(120,8486511167094544711713),(121,4381525424743892663859258860970120),(123,1008911880251703329),(125,136899600736370),(128,124259512475787),(130,1008911877835325487),(133,14630674542),(134,1008911880117420065),(140,114905475383328),(141,117570471175457090184601610),(146,8188207151),(148,6862891440529069260833),(149,75263934283211826116313222),(150,100066162573463),(152,277330306866150144393750085666),(155,842259452384034928),(156,8187928623),(157,8188207183),(158,12281839646),(159,66196326485752658962866207),(160,981886985562865718),(161,120410416423054),(162,37178638210076920007360526),(164,123707273224246),(170,74961997971732838896312468),(171,8043618172539943247899),(172,554655172754491303161277718551),(173,1008911879848075288),(176,6715331001492893212811),(178,833266547921461360),(180,65893172495472089247703110),(183,842260551895662704),(185,10671226938),(187,36876480659258542838472735),(191,136904298438801),(192,9150422813657874776121),(193,4243043903368260165654),(194,539798683504857145659517665418),(196,4464621025927757422624),(197,1121523864255914168),(198,1103502319390662770),(200,134152633868434),(201,119859250684024),(202,1040445326866129038),(203,716158662347989131),(204,123155503775833),(207,19940712121438404135620792215157440546),(208,544988887064903712),(209,842208868204535825),(212,896269657999597593),(213,1013427028307992727),(214,134698295427128),(215,123314639863712781514752018),(230,1116998271174115361),(231,128101225529400),(232,1121520016166494365),(233,553999935684001830),(234,8486511185786510819361),(235,134698295296056),(236,1008911879848984609),(249,292764215704543257),(253,123708950913169),(256,136903291977842),(257,864777999538323489),(260,3691274262),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(266,4280105947874664764703300072988703),(267,981900727042523270),(268,74961665822190993291083808),(269,986404330763698327),(272,105565264421038),(273,5030607101830615699821636119552033),(275,475423383278404302773246763041),(276,9150449853955188408377),(278,8486367044206531452959),(279,542254915476370846039088029710),(280,10847144912192706764806),(281,9150593972439249518625),(284,1008920128266493985),(290,7121289984850552684678),(291,105565264421008),(292,66196436751864495025553487),(293,8486213898727913283599),(294,508942496047759407),(298,123159127916625),(299,297137347494716231541116469282),(300,508963937866866736),(305,36876406899304394916298784),(308,16644907145),(309,819711762399617038),(311,711652313672458273),(312,67075511279647),(313,1342104577746755594),(315,1049461872507076811),(316,136905104302297),(317,9187451439489452302414),(319,123152752181295),(320,837765199746654346),(322,8188125231),(324,100612898152512),(325,4021854109070092787757),(327,8486340009964115378234),(328,112712425103475),(329,1013423729169260689),(330,124258371403944),(331,1117019716349010086),(332,36574175471427284665638967),(333,981851246267523162),(335,16711524466),(336,136903694680245),(338,33550089841283958229434394),(340,4095429416182511689750),(342,1117016413384679539),(346,864752707616120863),(348,8265006138415385100321),(359,33551270554512861903970329),(361,292764215100571665),(364,129757875617906),(368,136903090692231),(369,8006404891980710797337),(370,9150296712869919252510),(371,1116998272919207993),(372,4464621029226963460152),(374,837768498751094899),(379,2312442300355490579888528234397714),(380,99517816004722),(381,8560262128886417915934),(382,136905640812658),(383,100617327632498),(384,9150404799260976144438),(385,837769598330101906),(386,837769598330101875),(387,819754100241612915),(388,16443154546),(389,4243161012352003268639),(390,113812742463627),(394,299615947730240173740451758146),(396,67707889516591773727531066),(401,7969808679346279465096),(403,8043618184635646017659),(404,299615645720186720917079195665),(411,114363102060679),(413,770182610449481754),(417,134155586650226),(422,134155586912370),(423,6936754982421794029713),(425,292766414929133593),(430,1008889883777048600),(431,1044962122311278798),(432,56221212536232844496142391),(433,981886983952252958),(434,981886980864598043),(435,63777921354098959068954655),(438,123153490378799),(439,127006881923186),(441,134154512908402),(444,123709554942097),(445,106110456291358),(446,10670751777),(448,123709554942105),(459,136355079921832),(460,1017933926604693618),(470,1099002567986659442),(471,1008911880117485601),(474,8265069188805604884512),(479,117269494288334069109948482),(480,15504007282),(482,1117027411990839411),(485,13825425455),(500,842271545871089778),(501,13825851514),(502,35738154893344),(503,35738154827808),(504,35737886392352),(505,53332220182560),(506,8338838110571235770416),(508,16711647346),(509,53332488683552),(510,123709018054809),(511,553969145600098318),(517,14794739153262386675778),(520,950373331433087120),(523,4501415426636164587551),(526,12885901422),(527,16712114290),(529,67707815603510838213361694),(532,124258908258418),(533,16443416690),(534,69520577260728968090386566),(535,48362825755862776908226697),(536,120410416079005),(543,1017937225139748978),(545,8265123215508592926751),(546,69823804794779357802520714),(547,544988887064920134),(548,9150512881256066441231),(550,4169459615996366561327),(551,66528238829624),(552,455612715245090992391564951686),(553,55011437963718945912832032),(554,7084094713191062831136),(556,1062973771504820430),(557,127008157302898),(558,30226244894692669982834698),(559,1486237360156401674),(560,100613502148673),(561,66527433523256),(562,74961665606036353924653088),(567,8707773033831969702026),(569,114363102503110),(573,75264635151416730710327444),(574,864793393506418749),(575,7600923336368410181665),(576,63229502382127),(577,8338860679152008544394),(578,106108710928407),(581,66528238960696),(582,12953493618),(586,495439944778072134),(587,495439944778072078),(588,495439944778039310),(589,495439394686681102),(601,65288156192370657376477319),(603,819738702582046743),(604,136129065463174158265326177157794008154129),(605,1751976677145673803),(607,33248670020594948546748430),(610,544999333566283832),(612,123709286916241),(613,927847082864812096),(614,11677941873),(616,819685922198405151),(617,1121515067961319577),(623,126458467835994),(624,120410819158130),(625,117112149532786),(627,116562393710707),(628,120410684416114),(630,119860928594035),(631,508967238280806448),(632,15436726394),(634,508967238281003088),(635,20273161109629445595854597023460556834),(643,508967238281003056),(644,9187316278717697237023),(645,8596727727235715833911),(646,292764215570325529),(647,977394932284088435),(648,48384350765126),(649,48384350765078),(650,48384350666774),(651,47834259308566),(659,4464503914743111925791),(661,1121524415823708348),(662,8265006119717513207839),(664,292764214899236889),(665,8188207207),(666,119309226369078),(667,102262031114298),(668,5903674260600472608903),(669,7600743167641552429145),(670,128108205777049),(672,1017933924591100018),(674,53332488618016),(675,136905641074802),(677,123708950970513),(681,304560755936689072120994717718),(682,134704872988879),(683,106115086336030),(684,549489738181656602),(685,549489738181591066),(686,124258706907275),(691,9150296712868308394014),(692,61357486868960406512558111),(700,508967238012370992),(701,9150512907648506642489),(702,436899197539835933),(703,436899746758787103),(704,544988886527975456),(705,4169432588351288385583),(706,67706561224883587581935666),(707,1117015863091470423),(708,6862891418540984459346),(709,8265069188809899851808),(710,7600743172038122463310),(711,15436898419),(713,5829463892057477349406),(714,1022377595532795942),(715,864778000343506977),(716,114363102011531),(717,120410818691186),(719,16712040562),(720,436897547735531551),(722,13893034094),(725,1121520016770588860),(727,23757471843),(728,508960089509019662),(729,302093943761077187263253110816),(730,15839436914),(731,136355281272947),(734,127558852591730),(739,4538444025521720516633),(741,1121523865665241272),(748,67706930159792552986853409),(752,436896998114123801),(753,108807788399861599707005000),(754,7600878300365559554063),(755,4538407992325849735185),(756,13282160193960348811304),(757,13282196222757367775272),(761,124259109585010),(762,837722862441324602),(773,4021809089018348453932),(776,136354475475033),(780,1035941176878686272),(783,14905473675745324285998),(785,391858252256043039),(786,7718420571),(787,123709353738286),(788,36574175444400737622622240),(789,129757875880050),(790,120410751975539),(791,1099002568523808882),(792,986399381619105906),(793,950359589014364275),(794,1117019714604286066),(797,120410818887794),(801,4280162589091381600311),(803,14698520691),(804,869298093518168209),(806,120407060537458),(807,986400482003206258),(808,292766414593564689),(809,7382720571),(810,508963937866612783),(812,508963937799503889),(813,164715609319996730430846755605822910545954),(814,10884029392041627942946),(815,127008157278322),(816,136904365719666),(817,6752219978893255327878),(818,136905036890226),(819,124256962101362),(822,544999332425170969),(823,1013415479879106593),(824,136904768422002),(827,299615645720186729164557385760),(828,8121000024),(829,8338874179505261527154),(830,124257364779122),(831,136903694680178),(832,1121520564311597170),(833,1017933374499733618),(834,136904701296754),(835,534852967607865303783185719431),(837,120410416455795),(840,127007150391410),(841,355825057190502431),(844,1837536275583418426),(850,120409073803378),(851,4538444025520579674137),(852,1103512216337170546),(853,927828392308236318),(854,414381199000559647),(856,508950193299922958),(857,124259512475818),(858,9150621001734533988382),(859,86869069914142),(860,74960116142554318387806238),(861,67078330368065),(862,292764765259038737),(863,824220858578337824),(864,510087517065868823303194796074),(865,614065411725021158596191453215),(866,1035941727305842822),(867,15101075613),(868,14942159955973048975366),(869,14315123789751604543522),(870,15089887040847405711394),(871,4169256927072885145629),(872,14499591230488700059682),(873,14794739135668052885538),(874,124806247628911),(875,14295670941),(876,1801507478564454458),(877,120410416038027),(878,3186983),(879,409872651033993247),(880,14905428604010761609222),(881,3186987),(883,14315123807345938333762),(884,4058720595413574082585),(885,711649014735487006),(886,123709622419609),(887,783705504362233888),(888,14647165200672710262850),(889,517963990832963606),(890,14942313105852063088706),(891,123314123386405015691821122),(892,3285347),(893,8486430077008122298382),(895,15436464250),(896,9150620990736599302200),(897,544971293066715168),(898,704545),(899,1035908187906162790),(900,134155922456690),(901,80273610948720),(902,1121522763401846898),(906,8043645194136902647841),(907,463901001410535466),(908,981890284366291008),(909,414381198463688735),(910,14295728242),(911,508942495779127313),(912,16711041085),(913,508942495175229478),(914,1008908579367706720),(915,4169256924873861881881),(916,396364600662482975),(917,544997684231733304),(918,9150593950445191446550),(919,8265069192108837552161),(921,74961887327292797087547488),(926,7600923336367873310753),(927,837756400364838942),(932,66196326413712660802625651),(934,1098984424031453298),(936,5030607092158840000861393291436063),(937,136900808777842),(943,1121512317907263602),(946,981883686357368946),(949,1121515067424546930),(950,1121508469750571122),(952,292766415130460189),(955,508942495779119121),(957,127558852329586),(959,436896997979717657),(962,544988887400505376),(965,34155733482338971839356953),(966,117112015798416),(978,1121520566325100658),(980,1117016415599272051),(981,116009685147786),(983,819735405792378934),(985,55616380669045303061651592),(987,864771402066083904),(989,927821796849270862),(990,7084198286085813821478),(991,113260301770782),(993,927843786075037774),(994,1008886590141939808),(996,1121515066552057970),(998,15100747921),(999,12147990642),(1000,436899197137412125),(1002,837769594504372278),(1005,136903694557298),(1008,126456723521658),(1009,74961001775490863408406592),(1011,8043645194133748531233),(1012,119309226336310),(1013,544983388365709337),(1014,127003996086386),(1015,783705504362201120),(1020,770172164820566063),(1026,120410819125362),(1031,100066162573335),(1037,123709018071193),(1039,66192747299454316765036566),(1041,8043618185731868467257),(1047,9150593986729276547159),(1051,716134467521413152),(1055,62266394833956322886991904),(1057,124807254859944),(1063,837769593967460406),(1068,436899196600541213),(1076,7084369466306188484638),(1080,9150598470542459920441),(1083,2271889873847502041422045460684834),(1092,508960089509019718),(1093,15436726383),(1095,1067469673812541582),(1096,1999053),(1097,15436464239),(1100,4058747620858488348719),(1101,9150621011627119288416),(1102,14698537043),(1104,113813211979918),(1105,123709756268701),(1106,123709555220637),(1113,8486484160886587252763),(1115,67705712665680337125302305),(1117,544971292731129894),(1118,14698561743),(1120,977397681265098894),(1121,116562259992721),(1123,1017933926202032302),(1126,981870488190722141),(1127,864776897878794299),(1128,16376144033),(1130,1008911880251637793),(1132,6752269527285920596103),(1133,4169428079254035619857),(1135,837771247731761298),(1137,123709756276890),(1138,16617297288917148088337256800034455577),(1140,103914385440826),(1141,12952387614),(1142,684626315714240545),(1143,819754099772031030),(1145,851267201528234014),(1147,8188182593),(1148,707150362641645626),(1149,33853022344527157685223464),(1150,123708950970521),(1152,8338910208300669952146),(1153,864778000343957537),(1154,837748699420827695),(1155,11031603344631304355874),(1156,62266763971525620309286954),(1157,8301989711202151415872),(1160,8302021240798932779168),(1161,517946396431925270),(1163,1117015865104736310),(1164,9150593972441799458873),(1165,120406859243667),(1172,4501523518525920698394),(1173,720662262378037309),(1174,9150593972440189042721),(1176,9150449851754554531870),(1178,1116992773347090489),(1179,304557128347483404903075020831),(1182,1116998272918880313),(1184,4169401060405050613791),(1185,299615645720186729164557377568),(1186,98968060395688),(1189,123159598211216),(1190,544983387358937113),(1191,1040445877024571527),(1192,9150625516328473149574),(1194,517946946456313882),(1195,1116998273120780461),(1196,8486484158686758821927),(1197,981890284366184512),(1198,9039454098500715241527),(1200,2028404386284037923462673126735878),(1201,15168282794),(1202,123709286899801),(1204,74961887327292795073855544),(1205,936862532081139847),(1207,544965794031935510),(1208,1017924578943811722),(1209,8264573726323993075744),(1211,8523413684425008275478),(1212,1116976274834137143),(1214,711647910324215838),(1216,5030513005692654323699894425223198),(1218,15167873163),(1219,120410416398478),(1220,15167774859),(1222,123155973406774),(1223,544971292731113504),(1224,136904298455193),(1227,510077239536037506334190854176),(1228,517946396499173414),(1229,1998909),(1230,4243161012352003268634),(1233,4501523521823851372599),(1234,8265069173412978876431),(1235,9150404801458388541468),(1236,8744265651027836411951),(1237,8043217314785148919840),(1238,544965794837291033),(1239,517946396499173398),(1240,83016886444070),(1241,927828392173494287),(1243,1933493),(1244,1998957),(1245,950326599302791218),(1249,120410617798810),(1250,14698143883),(1251,126456723005504),(1252,16711852220),(1253,1035941171509780551),(1254,95667175825457),(1255,79169199677487),(1256,8486367051903113371681),(1257,508960090381475872),(1258,1116998270905163831),(1259,2231312672520386921008927963938886),(1263,123709018071185),(1266,136903694032953),(1267,544997684567400496),(1269,4058639521273291857951),(1270,136904298930380),(1271,102262702350425),(1272,14698496147),(1273,123709286916303),(1275,4169459582458443063313),(1276,15101141152),(1277,1933373),(1278,124807925784691),(1279,75264192533143952200892568),(1280,69823804902845401920643094),(1283,508963937799643153),(1286,508960090112655377),(1287,14698520730),(1289,4538191809097369034784),(1291,136905573990569),(1292,6715263390866586460175),(1293,1067468024075223221),(1294,977397131509285006),(1295,553991138517336086),(1296,6973675491067398676618),(1297,8265123235304366096417),(1300,127007620407462),(1303,1999021),(1305,544971293066723360),(1306,851283144514666529),(1307,1013428677710037149),(1308,67077793128495),(1310,1008902534402867233),(1311,396364601467789343),(1312,436899197540114461),(1313,1013430325232271517),(1314,436896997308620825),(1318,4169428061659701960721),(1319,15168299213),(1320,544999334170386520),(1321,508966138500882511),(1322,436896997308817433),(1323,292766964282294289),(1324,1035951624051876045),(1325,824194469963497489),(1326,136905037021384),(1327,95665699823681),(1328,58034269170230913495998497),(1329,117269494144196338226946082),(1330,8043735295270669844679),(1334,508960090113040416),(1335,123708951240857),(1337,15839109291),(1338,65893541556477994853998625),(1339,119859250684016),(1340,289712427268365160154757873716),(1341,113813010128967),(1342,114363102478471),(1343,123616834470152191827386402),(1345,1035947225267167434),(1346,113813212225681),(1347,7600923335263932358715),(1349,8375339773454902059063),(1350,15101263953),(1353,74960485050444431384567839),(1354,1121523315976634537),(1355,6936750478822166659216),(1356,105563787100214),(1357,8043645190834743615543),(1359,127004197142558),(1361,8043618185727237677083),(1363,1121523315976364201),(1365,14698561741),(1368,1040455772629491847),(1371,126457797533901),(1372,981897974974726225),(1374,508950193568473105),(1376,391843957598208031),(1379,1062973771504795852),(1381,932325396946477102),(1382,851278747542053002),(1383,8560329705972183711912),(1385,711654510548230177),(1386,58034047696683996455370783),(1387,274852008419498889360626147350),(1391,123708816728209),(1392,932356186829086859),(1393,1103448436743397464),(1396,119861331779730),(1397,16376045725),(1398,508942495779250208),(1400,123708749635737),(1403,544983389170819097),(1405,1121523315976560841),(1407,16376094877),(1408,4169432588351288246319),(1409,126456051916854),(1411,534854176828936409132123234440),(1412,136354476007629),(1413,1851565),(1416,120410415939655),(1418,1044962122311000233),(1419,120897083507512086381625426),(1420,14697521227),(1425,127008761258150),(1428,15839273117),(1430,851282596369686674),(1437,1044962122311344334),(1438,436884902009831455),(1440,1040451924338524295),(1443,14698520763),(1444,113261912383542),(1445,120411087560908),(1446,65288783368158364753363089),(1447,463924642386993199),(1449,544988887064920086),(1453,124258774278283),(1455,136903761952921),(1457,1654957),(1460,950307905725718559),(1461,15168397517),(1462,1532077),(1463,16711639221),(1464,1417373),(1466,1121523315305275561),(1467,65288746528717261354746001),(1469,548886),(1471,837756402579759239),(1473,1482931),(1475,120411087610063),(1476,116562125742280),(1477,123709555220633),(1483,16376144045),(1485,819750800968704143),(1487,120410483581070),(1488,1040445326933483655),(1490,1040455772629557383),(1492,1044962121035997319),(1495,1121523315305160857),(1498,4501523517975896342554),(1500,1008893188419747873),(1504,544965794031984665),(1508,544999334170386488),(1509,98416425255046),(1511,1226677109833320969141501487879933566155636742),(1514,127008760782983),(1515,8523413684433464967302),(1517,65288783368158364753354897),(1518,8265082711157211136016),(1519,14698537107),(1520,4169459592354651783182),(1521,120410080534685),(1523,986404330562715795),(1524,14698537114),(1525,8486511180284925698087),(1526,120410483581063),(1527,120410818969754),(1529,136904298848416),(1532,927828394320977935),(1534,1013430326574571665),(1535,4169459592354651750414),(1536,463919145969926223),(1539,7600923336362504347663),(1541,837768498281513018),(1542,810742502202261534),(1543,864790096045736000),(1545,1040455772562309254),(1550,15168037037),(1552,1035941176878358592),(1554,8264979100320718872634),(1557,136904298463385),(1558,14698127499),(1562,711635268088307742),(1564,15101034656),(1565,123708950962329),(1567,16711876789),(1568,4501523521824455581746),(1574,977328953398583327),(1575,1121523315976298665),(1576,927841585306673206),(1577,4464621029226963132433),(1578,515045623493308057539496787994),(1580,1117019716348870822),(1581,1062973769357050028),(1585,126457729892491),(1586,124806650757288),(1587,98967590600871),(1590,120410080764061),(1593,8523413688831578546310),(1595,8486430102296889712670),(1597,1121521114201645228),(1598,98967590625448),(1599,62266321312731442619433038),(1600,927840490828922958),(1601,8486430115490425069607),(1603,4058499894839288782865),(1605,4243188036150669549590),(1607,83566574952471),(1608,67078330368097),(1609,1008905284121591904),(1612,116004383023174),(1613,1035926881885814886),(1615,9150620988537844391975),(1617,4058639521273291726862),(1618,123709555286215),(1619,3800421135787424604191),(1620,391843957598109727),(1627,4464575984431777832985),(1630,355810761995763743),(1631,105562780344367),(1633,1008911880251736097),(1634,8486213926217247629345),(1635,105561304473647),(1636,1117027412326547608),(1637,463918595744325646),(1640,2373324208112046637570627813646370),(1641,90069032106221259437998118),(1642,927828391167139870),(1643,123708950945945),(1645,436896997912944662),(1646,950327147246575638),(1647,986402681496395921),(1650,6044886001461046055642087851098151),(1651,1040445877024596103),(1653,1040455772562309263),(1654,914292853273387022),(1657,1121523314097250473),(1659,13893214378),(1661,6715051740377945391136),(1662,123705595469969),(1667,62266763768837797078106144),(1668,56826044448500371395133588),(1670,136903694655641),(1671,508942495779258400),(1673,34760712756848120325087279),(1674,124259042713800),(1676,26106183779),(1677,4538173794149170864150),(1678,4243161012903638130719),(1682,123709555376335),(1683,463901001410535438),(1685,4464503914743112024095),(1687,896279553872953431),(1688,4464621008333423632416),(1689,5608458783280471924752),(1690,13825335343),(1691,9150404794861318774800),(1693,134700644655253),(1694,981870488190181403),(1697,123314123386407213708361757),(1698,2474738731405440922702194254536730),(1699,3837386685927263756335),(1700,981884780364947479),(1701,436884901741330463),(1705,4169428079254035488785),(1706,134702188298408),(1714,815239504021635225),(1715,614087779435331775747003375647),(1717,977344347165614102),(1718,65288783413198209518993543),(1719,508942496047685664),(1723,4464580493531110973495),(1724,107295856132375647535620130),(1727,75263491412736369298186390),(1728,98967590600816),(1729,4243192539750297198647),(1730,41210449345230768672792641907717226632),(1731,8523413675636834746439),(1732,9187500967539676381337),(1734,864793391291850816),(1735,6862891410292029530143),(1736,7600761173241753772063),(1737,4464575989931483717654),(1738,7600896314764337471503),(1743,981886983952359454),(1745,4464634545523806445655),(1750,981886983549706264),(1752,981886985562972214),(1754,981883686357368922),(1755,1098983874678390940),(1759,869295894763380881),(1760,4243142982560129671199),(1765,124258371461259),(1766,981897980947685454),(1768,8265123232005697019962),(1772,1017924576259162246),(1773,83570400698457),(1774,891791900586811473),(1775,837753100084912186),(1779,837753101829955608),(1781,981886983012835344),(1786,4169428079254035374094),(1789,4464630033127280664598),(1791,45943424400946053786558495),(1792,1035947773545898086),(1795,126456320352314),(1796,126458870489184),(1798,1035930177131929702),(1800,102262836715632),(1802,136354475147353),(1803,1116994970424639603),(1805,1117015865373171770),(1807,14698561675),(1808,136354877866095),(1809,4169428084752130891790),(1810,4464621008332886638617),(1811,4381461043096104420541146531512456),(1812,864778000075071521),(1816,126457729917067),(1818,134151224402075),(1825,8486322008206566809616),(1827,1035927977369919527),(1830,149740858641077413048600771859197215293454),(1831,1008892085954682913),(1832,67704310442866373541879840),(1835,3800281511003024515097),(1838,6862481561285327970336),(1840,109407313256470),(1841,116004383023126),(1845,8080619720685040295950),(1846,517963990765715478),(1848,1581102),(1850,1302574),(1851,1531950),(1858,1499182),(1860,15101263905),(1861,100610615795727),(1864,4243161012352741466143),(1865,1121515068162900152),(1867,136902889349273),(1871,120407194837131),(1885,123709286514833),(1887,10671226934),(1889,123709554925713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6428984171c35 0x43c10a80bf1126 0x115c017836f0846 0xcdc0148031094e) (w 0x1740968411013e 0x28c26b80590266 0x3e410d8ae909da 0x21ac5a98860842b)) (q (w 0x184c4dc84f48847 0x854437889b10da 0x140408780a30846 0xc4275802f06de) (w 0x104404f83370952 0x86c57484ed025a 0x16407c813300ba 0x25644fb405989ae))) (q (q (w 0x27e3cd874110ce 0x4b63c881c30ead 0x8563cd81c30ec1 0x1e8c10dc9810f25) (w 0x27cc0d58058866f 0x3e440d812e8357 0x1044059896a8823 0x1641ef81ab00b2)) (q (w 0x10461ef80588357 0x135c087872d00b9 0x13b405184110356 0x2cc0188469143a) (w 0x104402c80f9025e 0x11a42368216825f 0x164097812301f2 0x105428b805c825f)))) (q (q (q (w 0x6ae20884d7021e 0x372c1818b2d1435 0x18ac10785f316b6 0x85e20786910782) (w 0x4bc0d581b1094d 0x34d4738405980b2 0x6ae01d80be825f 0x6c641a811d16f5)) (q (w 0x1a544d144118f2a 0x1e52211c4070812 0x111a0d8c1b107b6 0x202a203c4070806) (w 0x17740d644238846 0x10242018b4e835b 0x111e11e836e8813 0x20e425489df0e75))) (q (q (w 0x222424a87950116 0x101420186930936 0x20f43ee88330c2e 0x6c4211408b891e) (w 0x108e1e088c68363 0x2dec08a8c3b0eb5 0x22e0458833106a 0xcb420486851075)) (q (w 0x20d208ac1b10fba 0x20e408a8841080e 0x10441f084110116 0x45623389708117) (w 0x28e20d8c3ab07dd 0xf7c3ca4407807a 0x1014201849a8813 0x100c04c84088807))))) (q (q (q (q (w 0x20ca201c08b0fea 0x22c3fa84030b4a 0x185c41e44038fba 0x1fd41ee87dd0806) (w 0x151c1cb408b8116 0x258c238894f13e6 0x19ec18f839d052a 0x16f412f834d0852)) (q (w 0xf045ea8009000e 0x18d218fc36f0486 0xf0420785f30ebe 0x90c18f840389d6) (w 0x1e9218fc36f0012 0x27cc1cb840589c6 0x97c1068471094a 0x34201867a84bf))) (q (q (w 0xaec348896304be 0x16f41b783d9056e 0x97e18f83c117ae 0xdbc1e083390851) (w 0xf0419c85f2856f 0xadc275825f06de 0x29ca15bc00d04be 0xf5c4b882810bfa)) (q (w 0xdbc12f823f0782 0xbfc106423f856e 0x116c692420d8be6 0x8fc348896308e2) (w 0xc7c12f82b7041a 0x104a106c3c106de 0x258c22d823f994a 0xf3212fc20d0782)))) (q (q (q (w 0xfdc1c8849d146e 0x1a845c185a30b4e 0x97c2f9860f0856 0xb64348896308b6) (w 0x36da12fc20d0782 0x104c76181ff0856 0x169c5c18441099e 0xfbc40442b78b46)) (q (w 0xcc31380ab0712 0xfdc107821704fa 0x1c2435084e3074a 0x104c0da842b087e) (w 0xadc21384210b4e 0x9b41e082eb073a 0x183422d825f0bfa 0x17cc11f40ab841a))) (q (q (w 0xf04306845b0156 0x27cc22c40ab841a 0x2b1c2068a64842f 0xf0410680ab0b6a) (w 0xade2108b88847f 0x177454f84c51525 0xf8400b83fd05ce 0x14641e683dd162a)) (q (w 0xe941c983f7159a 0x16a421486571aaa 0x167c2d18b0b136e 0x2b1c11f88910d46) (w 0x18ac0358217056e 0x8341e080ab0b6a 0x140d7401784be 0x1b743718ce480d7)))))) (q (q (q (q (q (w 0xa1c1aa83570d96 0x1b045768d6f0562 0x365440a87b1059a 0xf46c68e171032) (w 0xcb434a86af034a 0xf7400e803307a2 0x27c40be40ab8b7e 0x92c641417d8aca)) (q (w 0x83626485a2835f 0x1e4a10bc9b30565 0x9bc3ac8739037e 0x92e445807c847f) (w 0x22c2b6856b14f1 0x1054394805c84bf 0x1dec0d6834284df 0xbac11283c1035b))) (q (q (w 0x1f8215bc3310666 0xc7e1f282bb8546 0x17219cc2a30dfd 0xf36401839d823a) (w 0x23dc1e682a907e1 0xf361f2893d1006 0x1cda063c1e1018d 0xc2438441e18cb2)) (q (w 0x82c05887c687ef 0x14842d040b1840a 0x295424880be87fb 0x102646185988807) (w 0xe941db80df1059 0x10461a88462881b 0x10fe416847d01bd 0x20b2220c7a307a6)))) (q (q (q (w 0x5c43d183d3018a 0xbcc70881670f06 0x116640181791032 0x20640a989550fd9) (w 0x12460b3817908fa 0x54c05582a5017d 0x5e423e88190f46 0x59c0b8882d15a6)) (q (w 0x743f684911006 0x328c22b817c8923 0x216c42689cb1366 0x5e400680bf0066) (w 0x224c0b381710f46 0x2fa0b3c3dd003a 0x22f444544959c22 0xcee19d86068937))) (q (q (w 0x38440a9888b08d2 0x200c0bc881905e6 0x384405f858f02ce 0x25403544af82f2) (w 0x22f442689cb011e 0x1f2c073885b023a 0x5c43d180fd0a9a 0x22c25781671006)) (q (w 0x22f4117884c80d7 0x3f403580bf10b6 0x200c43d81710f46 0xf4c416406b82ce) (w 0x3f424d806a811f 0x116204ac7ed00d7 0x351442d40fd87ba 0x7424883d11006))))) (q (q (q (q (w 0x5c43d1815301fa 0x1abc03581791032 0x125404a406b812a 0x39d2035c06b02f2) (w 0xf5441640959a6a 0x59e70a83fa81fb 0x13a40b8c06b0ac5 0x1da416780be82f3)) (q (w 0xfaa167c86f10b6 0x3fc0b843eb87ba 0x10545eb89ca88b3 0x115c42685f913d6) (w 0x242b28bdf0d3a 0xf5c3d1801d00d6 0xf64357885b07b6 0x126e30e8e768923))) (q (q (w 0x2062257c06b17d1 0x17fc2b244c587b2 0xacc1128e471826 0x9b424d800907ae) (w 0xf6c3d180990746 0x1ac22c83d9003a 0x200a22cc4af109a 0x11c3b480df07ae)) (q (w 0xf6c3d186470826 0xee41e2882d1b02 0x5e424883b70776 0x5c42728459074a) (w 0x12bc426849b017e 0x5c60bc8495008f 0x12bc42682711d09 0x1e8c0bc80471c22)))) (q (q (q (w 0x32e06a80ca876f 0xa74065805f0ac9 0x40c0f8819d0336 0x3140fe882c80bf) (w 0x32e3d1878311c6 0x1ac065891b00bd 0x5e40238e111032 0x7dc0f9882c80bf)) (q (w 0x32e40182f311c6 0x32c13884410039 0x200c179805f0ed2 0x12bc426806b076e) (w 0x5e40238e111032 0x100c1f9405f8f46 0x70c41683d11006 0x21343b482cf0332))) (q (q (w 0x32e437885b0f46 0x3562b1864717cd 0x1a241928b711b01 0x1ac06a85ed0d1e) (w 0x2ebc257888b02f2 0x3143c184af1116 0x146470a83d3105a 0x11c40c82f31c22)) (q (w 0x12bc69a801d02f2 0x35608e8ad680d7 0xa761b8836b1b01 0x213403580d5011d) (w 0x32c437885b0f46 0x5e40238e1100be 0x12bc0b88d35003a 0x17c1f5880280bf))))))) (q (q (q (q (q (q (w 0x5e40238e11095e 0x12bc04a8170808f 0x5c4494047808e 0x33f447e80ba80bf) (w 0x6ca035c00d0012 0xfba047c1e5014e 0x1ac43781dd1256 0x206432887830206)) (q (w 0x27343a383db0366 0x47c1ea882d011e 0xd041d984b880d7 0x1bbc16983fb0a8a) (w 0x7443a87cb0d7a 0x21bc466808b0e8e 0x6d40ef81e70f06 0x20b4023808f00d6))) (q (q (w 0x216c401811f07aa 0xf6c53b80be80d7 0x11c00e806b1a6a 0x13742c4406b87c2) (w 0x1ae1ef806a811f 0x169c27880cd0fd9 0x23344378c3b03ce 0x11c004816f14ee)) (q (w 0x219a05dc06b02be 0x222c3f6885b1252 0x240b78a7702a6 0x2fc05d806b008e) (w 0x11c004816f14ee 0x3560f388fd00d6 0x59a0bcce4f01f9 0x216c047886f01f6)))) (q (q (q (w 0x240b7886702f2 0x2ec035815f008e 0x2f5a035c0d510de 0x216c1ef88030352) (w 0x224c36a801710de 0x1da4023800907c2 0x1784401408f80d6 0x1374035876907be)) (q (w 0x11c433808f10b6 0x219c6b585a68177 0x1ac1ef84b7008e 0x2ec437808f03c6) (w 0x152c69a40bb90b6 0x3560f483e1003a 0x35443783db0b11 0x219c047885b09ba))) (q (q (w 0x1dc2047c0bb008e 0x1d1c0e580fd0692 0x1da41ef81731006 0x2ec047878300d6) (w 0x219c34b80bf00d7 0x194c433408f808e 0x23e04781728177 0x23c3d1840d1871)) (q (w 0x3ee329881881ab 0x356023886701aa 0x66c05d81371031 0x169c37685a90912) (w 0x1da408180470012 0x5c44540bb81aa 0x3f61e9805e81ab 0x30e209bc0470176))))) (q (q (q (q (w 0x4dc41680df074a 0x23f404787a30ed2 0x2ee02380bb01aa 0x27cc271850506e5) (w 0x2ec40182ff0b52 0xf5c07d41378b4e 0x11c433813701aa 0x1fba05dc0bb1006)) (q (w 0x1da4441835907ba 0x3ec3908a5a81f7 0x7dc41681f1036a 0x3ee05d81f50e8e) (w 0x20b43b483490345 0x200c0fa874703ee 0x1e8c05d81f101f6 0x25942274137811e))) (q (q (w 0x2fc32b80d502bf 0x1c8438e88830d42 0x4dc53b80df074a 0x20b407d88030692) (w 0x2ec0f881f70ed2 0x2ee04787a3008e 0x11dc289851d11c9 0x137408986ad082e)) (q (w 0x8c3d1886710ea 0x216c04587691032 0x61c2c8808f008e 0x169a07dc3d70176) (w 0x3ec09bc1f1019a 0x31343d140fb8176 0x137407d8803011e 0x216c02388670176)))) (q (q (q (w 0x59c0f885a682cf 0x216c17185a682cf 0x1da405d804710ce 0x5be04787a302ce) (w 0x1d1a0b9c9af1031 0xd240b981f50346 0x5bc3b481f7105a 0x3ec4018167191e)) (q (w 0x2ee04787a30176 0x3ee24985c30c3d 0xa8c07d8d830989 0x213426384a70172) (w 0x10d424985a30dea 0x15cc22b8519082a 0x2ed437985170ae2 0x3400484dd1252))) (q (q (w 0x2fc3c1886710ea 0x11c05d8d3d0046 0x216c045808f0f46 0x3ec08e885a81f7) (w 0x296a07dc08f0f46 0x20b4569816788fa 0x2ec07d880307a2 0x44c3b487cd0e8e)) (q (w 0x200c1eb808f0f46 0x198c253416f81f6 0x124c2d1884d098e 0x145c22b8519082a) (w 0x5bc05f8bb50de6 0x219c006800909ba 0x11c01187a31a7a 0x23c05d80fb1006)))))) (q (q (q (q (q (w 0xf5c0b340fb90b6 0xbda0b3c82d0176 0xfb418783b305a6 0x24f408e806f0662) (w 0x28c0b3806f9006 0x1e0c43a87cb01ce 0x3ec04787a30176 0x7f441685a7036a)) (q (w 0x216c3e685a70e8e 0x12a40448e4c82df 0x213406a811d0e52 0x7f453788030b52) (w 0x219c43a87cb07a2 0x1ba0bcc7cd0e8e 0x20b40dc88750f96 0x1d1c0dc817902ce))) (q (q (w 0x146429f885b0f9a 0x2ec3c180e702de 0x3ec023808f0f46 0x59e1e78a7680df) (w 0x3f60b380fd017d 0x5a0b3c0d5017d 0x216a0b7c04701f6 0x5e604787a30226)) (q (w 0x135c1f482011105 0x145428b8a770a52 0x2442d89cb017e 0x5e402380d5001a) (w 0x1bc07d876902de 0x200c1ec843e81ab 0x720b7c05f07ba 0xd2419983d91c8e)))) (q (q (q (w 0x2fc53b80331006 0xcc1428e8482f3 0x5e20c3c87b01aa 0x61c4018c8f02de) (w 0x1bc07e882d0ed2 0x2ec07d80470f46 0x11c00b80d5011e 0x10c079406f81f6)) (q (w 0x17cc4b8845b0826 0x3436a84830852 0x194c09082ff067a 0x4e44268b3d067e) (w 0x2064004806510ce 0x1d1c02383d714ee 0x7241ee801d14ae 0xf44416806f10de))) (q (q (w 0x19c205dc08f0f46 0xcf438686610ba2 0x48417f836901ab 0x3f632f854281e7) (w 0x1241f984211bb9 0x52c0a681ed0172 0x385409c884d01fa 0xf74032801d0476)) (q (w 0xbfc006833d0e3a 0x1e8c1e8882d0392 0x484037886f011e 0x241eb8a770206) (w 0x11c07980bb074a 0x7b403b81848093 0x724023800d0fde 0x23c3d183d1105a))))) (q (q (q (q (w 0xe941eb806f10de 0x59419f80f30176 0x11f2024c3dd0092 0x3cc05d804907ae) (w 0x10dc12f404987a2 0xd643368a4508c6 0x216c1fd88751106 0x31ec06a40658392)) (q (w 0x80414f866101f2 0xf5c40c835300ca 0x72402487690332 0x219c1e882ff105a) (w 0x21bc04787a3008e 0x135c100404980de 0x29dc1c58a3f05d6 0x2bfc1d285191032))) (q (q (w 0x233420f83f90146 0x135c35682f680cb 0xfc4100830f049e 0x20b414182eb07da) (w 0xdd46c08ca91582 0x1f6c33f8d0d067e 0x14640cc88750f96 0x21bc433806507f6)) (q (w 0x1046c0406590b6 0x1de1ba81510ed6 0x360417c82fd08f5 0xb7c01f40b98022) (w 0x2d7c03c84c10172 0x29dc00e83cb00ee 0x36fc1e7810307a6 0x1da43a3878306ea)))) (q (q (q (w 0x70c0e381bd105a 0x39c03281b50392 0x200c037886f008e 0xfe04787a30092) (w 0x2a5a032c3c70c91 0x1de2be8783078e 0x360417c83090655 0x40c03b80650022)) (q (w 0x38542be878303de 0x219c037886f007e 0x19604787a3008e 0x114420080f51a11) (w 0x19410e8dbf0786 0x1e0c0f781030012 0x21bc01f8e150afa 0x1e8c023886700de))) (q (q (w 0xc4412f4065811e 0x2b04219844f07f6 0x1d1a03bc7290b42 0x4403b81c7069e) (w 0x19419f8371053a 0x40c441887503de 0xfc70a857d0f06 0x11c433806f10de)) (q (w 0x1e8c42d80491006 0x72403b4011811e 0x200c43a882d127a 0xd4403b40659106) (w 0x19400887690386 0x216c01f88831c2a 0x1e8c023886710ea 0x200c037886f011e)))))))) (q (q (q (q (q (q (q (w 0x10ec12f40118092 0x113c23183fb0622 0x1b2201fc5a10662 0x22c00240498116) (w 0x1de04586f0800b 0x1bd203cc08b0815 0x22c37340b98116 0x35604583148177)) (q (w 0x46a073c08b179d 0x22c4b040f38116 0x3f6045860a81eb 0x1bda08dc08b1a85) (w 0x22c1df41658116 0x5be1f086fe8117 0x2420bcc0af0e15 0x6940ab418586fe))) (q (q (w 0x61e0e1877e82af 0x1262077c61301dd 0x694484419b8c2a 0x99c176833c8347) (w 0x1a420d4c397043e 0x1b6c034806708d6 0x1e0c32887468373 0x231a0e5c82d1032)) (q (w 0xc6c190833d0ba6 0x5ac1e886a11b6e 0x1a4253862d0a02 0x6e41eb856100b2) (w 0xf7436d806108d6 0x203c2c3851483bf 0x91c14980d90296 0x1a846db85030642)))) (q (q (q (w 0x2d2c2aa86890ac2 0x27f4243888f057a 0x40430286910b9e 0x128c570841507a6) (w 0x11ac05786c500ba 0x4cc0bd816b00ce 0x77c003800d02ea 0x36608e8912815f)) (q (w 0x2be23580af0ac9 0x1cc43d08c530f4d 0x1a436d416b8f46 0x78e17a833480d3) (w 0x4042d689bb0ac1 0x77c3c7873f05e6 0x5ec0ba879108d6 0x1a403386910db6))) (q (q (w 0x17409f846b0db6 0x1b6c030846b03be 0x74092880280c3 0x5ec0dc80610faa) (w 0x1860ef80af0db6 0x84c0308bdf1bb1 0x2fa033c9f100c2 0x33f43b440699b1a)) (q (w 0x80c0e481c110de 0x2be41687a315a6 0x19a46c084d30825 0xe438541019a1a) (w 0x7b40a5814f0206 0xd240888172827f 0xbcc560809082eb 0x1a320dcc81902f7))))) (q (q (q (q (w 0x9b467b8b5f0202 0x2062080c58f183a 0x222a0efc36512aa 0x16fc3b488930202) (w 0xd2c1c784f7017e 0x21d419f8347127a 0xbcc1968e110f96 0xea41d3817506ca)) (q (w 0x40640c81df07ca 0x1d720efc3dd1125 0x19a0f3c85106a2 0x7c65f681e988d2) (w 0x4d42c883e11479 0x7430b87a2826b 0x20b40e1813507aa 0x4d400e861703b6))) (q (q (w 0x1d1c0e387a2826b 0xf4c1ea801d0c2e 0x91e30b8e7483ef 0x91c3a3424f905a) (w 0x7dc46a824f03ba 0x360c1e0425f8b22 0xf0433d42678b5a 0x102408481968507)) (q (w 0x115c5da845a832f 0x424259870510ce 0xd44c384a702a6 0x48c01c85391186) (w 0x65c3858ce7084e 0xf8400e8617011e 0x6d405388a10d5e 0xd41238e4e806b)))) (q (q (q (w 0x164409a815b049e 0x31a01ac09504be 0xad43d14095823e 0x1c1454585da818f) (w 0x90404d89870fce 0x2a7c2c88239084e 0x185c00e83d90f22 0x240209ac035018e)) (q (w 0x1b4382809b04ce 0x18423683dd0fce 0x4d4375827d00e6 0x742cb83d90f22) (w 0x97c01a80c70c2e 0x1f9c736869080db 0x9f4030846d023a 0x10542138a610e0a))) (q (q (w 0x31043824135806a 0x176c40485ad05e6 0x1f9c12083d906de 0x4d4186898714c2) (w 0x1b40e482890136 0x31c30b801d0d5e 0x31c30b8acb006a 0x1f9a036c03504be)) (q (w 0x185406341358de6 0xd42c8806d0e5e 0x20240e4879080db 0x89c1e480b6832f) (w 0x4d438240b78b2e 0x14645c3850506e6 0x1cc0878bcb0f56 0x96c06d814702a2)))))) (q (q (q (q (q (w 0x6d46338041046a 0x2dc471481090152 0x17ec34e40418b2e 0xbac17985f30856) (w 0x17cc34a838880e7 0x1a7435085fb074a 0xf840cb807304da 0x1ce1ee809b07b2)) (q (w 0x15543f386430e09 0xd3209ac6570856 0x17ec0c880ff060a 0x4d4575869d00e6) (w 0xf640cb83dd0136 0x102039c3e10b2e 0x2dc03982bd0dae 0x38a42cb88c30212))) (q (q (w 0xa52020c0a907c2 0x12c4735407398ca 0x3fe08e8dfa816f 0x4d63b489cb0fd5) (w 0xcfc28c85dd05f5 0xfc453682590cee 0xc4c21e8256828f 0x6461f783f114da)) (q (w 0x8d6422861510cd 0x294a11cc2f31359 0xb5416885eb01fa 0x906084841281fb) (w 0x1002123cd8f0f21 0x12043ab425791e6 0x1da41e9801d079e 0x97e34a80be84b3)))) (q (q (q (w 0x2b3a13ecbeb0665 0x6f43c142938782 0x39c214ec86f0f46 0x774436429f8c2e) (w 0x36a15ac82b0e8a 0x21b206dc0e30912 0x65c40942bd93a2 0xb3e53a809c832f)) (q (w 0x72169c8c30945 0x6ec3c842df850a 0x185431241bb8eea 0xbd630a81aa85c7) (w 0x72063c0c710dd 0x89c00e42f78152 0xbee09d872e844f 0xec34a81bb1b19))) (q (q (w 0x35c0e289308377 0x36e13280da85fb 0xb7a17fc60d0b3d 0x146405142df87a6) (w 0xc36679801c860b 0x1c22188c3a907dd 0xd642e384d703ae 0x10540e785bc83af)) (q (w 0x2fa0e7c1130a2a 0x17042f443158326 0x2e406a87130c42 0x144c1fd84d90ada) (w 0x1e3c52285a10866 0xd441ad87ff0ff6 0x20042e0846281ab 0x3543c781cf148a))))) (q (q (q (q (w 0xc8633c803e839f 0x1e843f585c51299 0x73c06a8321153e 0x2bb444140d580ba) (w 0xc9603286b6839f 0x20943fd81831021 0x3602029c11300a6 0x2042089cc810c2a)) (q (w 0x190431f82f309ba 0x21e404585588307 0x148428f84dd02ba 0x1c2a045c185105e) (w 0x1cfc05f4185808e 0x21fc30986528657 0x1e8a1a6c5211c2a 0xd3e3c9893104c6))) (q (q (w 0xd4e3d085330f45 0x15621adca6d10f5 0x304a1b8c157184a 0x21e422e43738016) (w 0xc6618c881c8713 0x136429080550711 0x1c6c1c6843908ea 0x15bc2bf85590afa)) (q (w 0x47402887f68713 0xfb416b80d680a3 0x1e14428438d87de 0xbfc5af43b793a6) (w 0x6e32e801a8777 0x162d780050e1d 0x2421dfc67910f1 0x3e409943c3823a)))) (q (q (q (w 0x3e60a8814b0072 0x4ce0ae89fb0549 0x115c2548d2f0941 0x52e26e86df07e6) (w 0x5ee3fb857b02f5 0x1484179834b0b09 0xbcc69542a5922e 0xbe617c866687b3)) (q (w 0xf8640682e31031 0x3a14200cd351285 0x102e1ee84cc8807 0x6e2206c13b10dd) (w 0x2420dcc803127a 0x10d63fb84178b66 0x8c21bc1391d09 0x10ee30b8e848873))) (q (q (w 0x10e4426843d8c4a 0x5ec17181b90873 0x2fa0bdc43907c2 0x5ee011817b046a) (w 0x2062171c2d70651 0x7d461c4329887a 0xca6194881087c3 0x52a21cc43b0ca5)) (q (w 0x10f643780911c2a 0x10f421fc43b0215 0x219a194c32902f6 0x1da2194c329087e) (w 0x27341ac81cb19ae 0x72e44183dd0fde 0x131c67385990e15 0xca421f806f0396))))))) (q (q (q (q (q (q (w 0x72e0dc806f82f6 0x386c11482631025 0x10f617984f68653 0xe9c21e834707e1) (w 0x16fc16b83ef0752 0x191468c808a887b 0x8c04884dd1a3a 0x22e40382f310e6)) (q (w 0x1bc0e583290b7e 0x68404844418046 0x246406b84bd0343 0x1cd420b874288a3) (w 0x2d32228c4510e3e 0x43c46187730212 0x13743798c550fa2 0x246429a8091122e))) (q (q (w 0x57419f834b126a 0x347413187fc88b3 0x2a422c8091054a 0x74194844108a2) (w 0x6940e5810b0c2e 0xa96037817b0046 0x219c43084170ff5 0x1bc01182a510d6)) (q (w 0x1f4c43c843c854b 0xcc2194c807103a 0x1d2c3e682e7191e 0x207440382f30652) (w 0x105474880908653 0x1cdc26380a9094a 0x8a4698801d0eee 0xa940e583290fe2)))) (q (q (q (w 0x10f6011817b00de 0x110616b86510ee5 0xca41a580d70186 0x30c22087348653) (w 0x30e19480911b82 0x2a404884dd18a9 0x131c05f8617003a 0x72c21e815d0186)) (q (w 0xa94037817b0046 0xd2c6a489ae8187 0x30c408886b0ff6 0x694057406f80de) (w 0x69417d40c380de 0x5ee061806f0046 0x1cf20e5c43f0185 0x2fc30a847f0f9a))) (q (q (w 0x8c061817b034a 0x102c43740c380de 0x3702152c1c902f7 0xa94194c09b1232) (w 0x1c1401181a5032e 0x1da2152c06f0392 0x1d5a21ec20303f6 0x26ba21fc73703f6)) (q (w 0x3152220c09b05fa 0x7422084c70152 0x10f421f815d024a 0x13740e5809b023a) (w 0x7143828023034a 0xa94061806f0382 0x1c540fd87608397 0x70406182a50396))))) (q (q (q (q (w 0x194a037c1a500de 0x3fc04840c38512 0xa2606188088397 0x347456086750c85) (w 0xa243f982f30122 0x20c44168809104a 0x3854190406f80de 0xa26401893d0786)) (q (w 0x29dc426886f086e 0x59c037888310ce 0x15e20b3c06f14ee 0x25020c8c4b10322) (w 0xf7400e8d95008a 0x69440984b1086e 0x11630a86530c2a 0x11602284391019))) (q (q (w 0x218455c840310d5 0xf0c15b4045808a 0x20743f88229054b 0x1854329806f0807) (w 0x10d221cc167008a 0x10e442888471b9a 0xa9221ac167008a 0x10d443587fb0696)) (q (w 0x5c0b3806f008a 0x38542d0404580de 0x2e943858b5b0952 0xd9443780110782) (w 0x10d6019846082cf 0xcc037846102cd 0xf7402f4167808a 0x59c23088190ca6)))) (q (q (q (w 0x59e022803300de 0x59c022843510cd 0x100e037840302cf 0x59c441828910dd) (w 0x592144c06f002e 0x15b450683a90d9a 0x21e4232874b071a 0x5420b2c8730fa6)) (q (w 0x269c08181ed085e 0x24d419f87ed0756 0x7b407c84288753 0xe2c4d382eb0206) (w 0x2a1422d83a90712 0xd0449a809102ca 0x123c0d2833f068e 0x5c439815d0d2e))) (q (q (w 0x74558855d0026 0x59c40386530c2e 0xf0402282890806 0x2a14209416580de) (w 0xb5c59185f30e96 0xcc41f8822505d6 0x185c00e81650666 0x11440383c30ca6)) (q (w 0x100c03781670782 0x2a406b41658512 0x2a62d08027097a 0x114c5208bdb0ee5) (w 0x194c3f480a9021e 0x24643d78091122e 0x5c19f834b126a 0x594144840302ce)))))) (q (q (q (q (q (w 0xf04022855d1562 0x245c131404580de 0xbac0d642638ffa 0xf0c1998ac1044a) (w 0x24434b83c104c6 0x6b40228a5e835b 0x100c34b828902ca 0x1160b3806f002e)) (q (w 0x18a20b2c0b502f1 0x5c4308091105e 0x1fec435834b10ce 0x1160378167008a) (w 0x20b4410861512b5 0x20920bcc04502cf 0x30e41688090186 0x2a419041ad808a))) (q (q (w 0x24430b8521003a 0x5c1e188270ca6 0x20c4404882500de 0x6b43f98179105a) (w 0x5c0cb4045808a 0x2a6022806f034a 0x69400b840d0e5d 0x1bc05486970392)) (q (w 0x5c51140a9808a 0x11403781a50152 0x2c8c12081548153 0x55622d83c10ef6) (w 0x5e626080750905 0x724037801702f5 0x5ee0548033008a 0xf0460e82f90ec9)))) (q (q (q (w 0x5541128ca8835b 0x2fc30b801d150a 0xb3c46a886f1232 0x2040da801701ee) (w 0x2a40e4806f034a 0x114382817b0136 0x6b20b3c1670153 0x745428155046e)) (q (w 0x209c05f861700da 0x6d400b80f711aa 0x1c6403781a50102 0x59c02280a9105a) (w 0x12602486e4808b 0x2ac40c813b1019 0x1684297811a80df 0xfc41d88a7f0afe))) (q (q (w 0xec3ba80a98e06 0x1bc3f882290276 0x12c440e87b1102a 0x2ae40c880d1026) (w 0x10da08dc6150321 0x23da0b3c0ab0d2a 0x1a54441817b8c2a 0x59c09d81b8835b)) (q (w 0x6a0b3c0ab0d2a 0x1c0c16882d5074e 0x1fdc2bd82f307e2 0x2144240801d07ba) (w 0x59c42688490f72 0xfd200dc0ab0b7e 0x3654055c2cd19da 0x59e30a84b1034a))))) (q (q (q (q (w 0x20642588e1b07e5 0x13f43c241b99026 0x12c405542378bc6 0x23ea055c0991106) (w 0xfcc25684ab046e 0x16fc1aa86d10e22 0x21d43e580910a42 0x4c211bc2c1058e)) (q (w 0x12b423183ed074e 0x1f2c160823707e6 0x148409c80e1126e 0xf7400e85bf0122) (w 0xf7400e8d350156 0x2ae0dc801b0782 0x284a08dc3110235 0xb5438886d1074e))) (q (q (w 0x146c08d80fd05a2 0x12c40bd85a10afe 0x21e43e988071106 0xa0a07eccdb0b7e) (w 0x24429080471cc6 0x3f42908a6d008a 0x2ac04880510122 0x11e0dc801b008a)) (q (w 0xf7400e80e10249 0x246415240ab90de 0x11c43980ab0ffa 0x2132023c01b0372) (w 0x90c3dd40ab8816 0x68c0f68c2d02aa 0x10ec2a08385150e 0x2dac1ee801d109a)))) (q (q (q (w 0x2ac42686bf0782 0x6c0238045101a 0x3f40eb875c81fb 0x214404885210156) (w 0x6e00d8047108e 0x15ec04885210c51 0x2144423884d0036 0x4640f8401b808e)) (q (w 0xcc2058882808f 0x49440c40ab8036 0x61408c8bec81fb 0x2442908cc700c2) (w 0xf7400e80ab0066 0x741b680450036 0x2ae00d803307ba 0x19a023c521008d))) (q (q (w 0x4c626681199742 0x6162348e171106 0x741e686171285 0x5f42548ba10076) (w 0x11a40d281f100ce 0x46400e41a380c2 0x21bc3fe8d310373 0x11a405581850346)) (q (w 0x270a055c0450036 0x2ac410784e90fda 0x2ac1e08691118e 0x11400d846900c2) (w 0x132c10c80908037 0xa055c01b104e 0x114055806117be 0x29ec39441858036))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc04885210b42 0x6c4138831030a 0x6e02280ab08d2 0x1be037869507d5) (w 0x2ae42881ad1039 0x200a0c2cb49017d 0x34c4d641a38276 0x1f343ab86bb035b)) (q (w 0x8a430a87770e6e 0x75e40688190fe2 0x75c1ec86950345 0x6c03780ab0122) (w 0x1fdc2bd8dc08347 0x2ac04881d70346 0x2dfa037c01b00de 0x193c2678c731d86))) (q (q (w 0x168c1af844b072e 0x2ae1e08b6b08b6 0x68e0d280450036 0x1fb414141d780de) (w 0xd7a0f6c59b09c2 0x116c20985a30896 0x7b4107c3c116d6 0x6c03781d70433)) (q (w 0x155471a406f808a 0x169c692856502fa 0x6a20ebc06108d2 0x22f402c81f117be) (w 0x11a403382431752 0x8de09283cc8353 0x18d400e81a90076 0x5f426184271742)))) (q (q (q (w 0x11a403081f100ce 0x694022801b00de 0x4ee09d882c80df 0x6a603788211b1a) (w 0x6c0d482190346 0x185c03441a3808a 0x27cc416801d09c2 0x15843db81f11742)) (q (w 0x68c234806113e2 0x6e022801b00de 0x69439781bb086d 0x65c38283290036) (w 0x1be00d81a50392 0x18b402c803900b5 0x68e23488bd00ce 0x3dc0da804500de))) (q (q (w 0x1be0d2801b11aa 0xf041218b6b02a9 0x8f43338d848353 0x116c0aa8e270f56) (w 0x6a414183c116d6 0x30b432687c50072 0x330c07b81b5008a 0x6c0e481a511aa)) (q (w 0xbd4101406f80de 0xbd43b442418e7a 0x70412087cd08fe 0x1bc00d81a50cde) (w 0x2e84266843c8483 0x6ec120846900ce 0x6c03781a50382 0x2ac10c4241808a))))) (q (q (q (q (w 0x1140d2806f0157 0x13844f942438482 0x90412188bd03e2 0x2082037c04500de) (w 0x6940dd806f0276 0x1140d1813b8036 0x6c46a80f7036a 0x2da414141a3834a)) (q (w 0x193453081a90136 0x2040da8045185a 0x209c29081a501ee 0x1bc418801b0e0a) (w 0x11a409841a38346 0x69441681bb0276 0x4c603780450036 0x1140d281a30156))) (q (q (w 0xb432687b71682 0x1bc0408c2d0262 0x6e02281a50036 0x11640e8c911025) (w 0x1be40e87851025 0x2ae3c283b71105 0x4c62dc85bb14a5 0x4ee10287230f95)) (q (w 0x1da20d1c09917c1 0x7416689cd0f9a 0x9062a5823e8353 0x156a121c1b519ae) (w 0x55e40881571ba2 0x224c1ee81cb1605 0x42c7108e0909be 0x385c05f41cb8036)))) (q (q (q (w 0xf740b3801c84c7 0x59e40c880d0b1e 0x59c3f882290151 0x12c4022803b0eea) (w 0x1ec440a8263101a 0x337a022c01b1032 0xb8c27a87370952 0x231c23486010c12)) (q (w 0x206440b85df008a 0x6c0e582630b1e 0x24470a8c98808b 0x5944c38561082a) (w 0x112054c469095e 0x1c9405f404584be 0x2a2022c04502cb 0x1abc1ee8b03082e))) (q (q (w 0x38244458e211126 0x11600d81cb008a 0x6c70b8e21017d 0x15e414680d08153) (w 0xd541ab83e713ce 0x4dc3c040d18bbe 0x59e30484f4826f 0x200a0e5cb4b03ad)) (q (w 0x335c1ee876902ea 0x222c4498e07119e 0x8e40ef8b0282eb 0x4dc3b341d79c0e) (w 0x381c1d581750c26 0x25541ee8b02826f 0x137c0ae81d7026e 0x163c0d28a4f0396)))))) (q (q (q (q (q (w 0x2fc70388931116 0x4de05480450036 0x195c34a81810e01 0x281c39b415d8d42) (w 0x20341d2815d0f9a 0x69401182910396 0x383470885df0d2a 0x1f340d481e082bb)) (q (w 0x8a40c0835907ba 0x38442ef815d07da 0x383414881cb101a 0x2a409b80230d2a) (w 0x116022801b034a 0x3634054c9c7017d 0x1c02022c01b008a 0x1a8209bc6a10cae))) (q (q (w 0x3aea03fc6a300fe 0x384742415d83ea 0x1fe1d2807e82eb 0xb341f880d107dd) (w 0x75e1ee801d0303 0x20743d888151032 0xe9409b41e1902e 0x20740f087f10e06)) (q (w 0x4de00d81e10452 0x21b43b387cd0e89 0x37340ba8a7683c3 0x334453b41758066) (w 0x1c0c24584fb074e 0x64c1f8829b08c6 0x208c34b88630f82 0x6c70081751b62)))) (q (q (q (w 0x4de0228137017e 0x1b620bacd1b07d9 0x106c14785af0df2 0x207440b880d0122) (w 0xfba0fac0330a9a 0x3a12144c3ff070a 0xa3e441828d828a 0x2bdc28881a91c29)) (q (w 0x1bec22b856109ae 0x7407082891396 0x244019828f07ba 0x384146884c81c3) (w 0x1ee40eb40e18066 0x2144426884b1092 0x7d401980e11d16 0x4dc02280bf0036))) (q (q (w 0x336c25889d681c3 0x13cc3e688730156 0x188c39489d51a6e 0x201c20d81751aa6) (w 0x21e443f881d1106 0x2fc09b854d0036 0xd6a055c48f01c2 0x5d20d4c5211b26)) (q (w 0x75e40987fd1232 0x1d5403f87cd0719 0x29fa03fc8011006 0x205440c8699061e) (w 0x1c0c0ba8ac107e2 0x75c353807f0696 0x14405880ab0352 0x153400d848f0122))))) (q (q (q (q (w 0x11409b80e1017e 0x2d4588851680ff 0x11a40338145003a 0x2c42033c8bd09ae) (w 0x19c28b80ab810a 0x474033c8bd09ae 0x220c40388510122 0x1440ba40b1903a)) (q (w 0x1143fb880d0af6 0xfc418b8a7e816b 0x206434c87010e06 0x20543d887f10452) (w 0x19e0338802828b 0x514033834b02e9 0x19e2a680450036 0x1ff20a2ca590395))) (q (q (w 0x19c08e8145008e 0x1fc0588091016a 0x4dc07080bf0036 0x6c7034067834a) (w 0x11c048407f80ce 0xd342d983248163 0x1abc0d28e090122 0x6c58180451c42)) (q (w 0x57a03fc07f00ce 0xe94350871d0cae 0x2c0c1a5807f07da 0x38840ef888b09be) (w 0x1fe00d804500ce 0x2440a280471c11 0x19c71081a51116 0x2a2033c07f0036)))) (q (q (q (w 0x1fe00d80670e32 0x20c426583fd0121 0xd9a05ac067104e 0x2f7c45e80910006) (w 0xb40308987082a 0x1fc0338045016a 0x1ce43e68ad48007 0x24461080bf0bce)) (q (w 0xc00d88311042 0x242a05ac067105a 0xb42478b9f100a 0x38430c80b481c3) (w 0x19c022801b0006 0x7ec662400380fe 0x11644581a5045a 0x80a033c1b50481))) (q (q (w 0xb3c05f407f83f6 0x6c7048003034a 0x36b205ac0030392 0x19a070cdeb19fa) (w 0x222c022861300fe 0x20405a80e1017e 0x7040e2801b034a 0x49c5f540678006)) (q (w 0x98400e814f03a6 0x135c2b1868705b6 0x6d428a85170a32 0x106c46a80f70072) (w 0x1fe38281a5057a 0x158c0c78ae30d41 0x2ddc28c8c0109ae 0x6d4087805111b2))))))) (q (q (q (q (q (q (w 0x30b42ec88d501ee 0x1c140d280810c9a 0x1fc254881e816b 0x1c14423841b016a) (w 0x30b42ec892d057a 0x324c437889b0c9a 0x6ec04087cf16e2 0x72403381a5017e)) (q (w 0x230a03fc01b0006 0x1fc45e81f109c2 0x2fc0dd806711aa 0x224203fc003034a) (w 0x104c48880b5831a 0x16a44fc85a70f1a 0x922070c1bb036a 0x574254847f09c2))) (q (q (w 0x1c140da85a90f9a 0x6ec07081278102 0x694033807f03c2 0x7140e081c9017e) (w 0x1fc121801b0006 0x1fe00181a50102 0x184c4498bfd0405 0x1fc704888b008a)) (q (w 0x6c0d281c900ce 0x19e4ad80458006 0x1fe4108d931055 0x132c03f81a70335) (w 0x6c4108c21105a 0x1c140228831104e 0x230c5cf407f8006 0x2fc0dd802d100a)))) (q (q (q (w 0x69446a806700fe 0x2aaa03fc0450006 0x59c2da40b5816a 0x27e425480b50826) (w 0x177c05f81bb0b52 0x20c40da8067105a 0xc022801b1056 0x1144e3807f034a)) (q (w 0x11603e80038036 0x2032033c2d507e1 0xd1c033407f8bea 0x3865af875c80cf) (w 0x1bf424c841900ed 0x158a03bc5b108be 0x5a09bc67b0fda 0x6b43ab415f8216))) (q (q (w 0x97c40e80bf0f52 0x59e1e8884f0122 0x8620bac1ff0b4d 0x1f40af816707a2) (w 0x20bc4d5884482bf 0xed20b3c65310c2 0x2440b3818d9c36 0x5920b3c15f00fa)) (q (w 0x12ec0be416582be 0x15dc2ba84570176 0x160403f8545092e 0x1dd41e9801d1b2a) (w 0x205440e80bf0076 0x15340d2816504be 0x1f0c05f40bb82ce 0x9c400e40bb8176))))) (q (q (q (q (w 0xe1c19a416587a6 0x1c08a418f8566 0x8945918c130826 0xf441e081ed031e) (w 0x7404c818d003a 0x2ec0af816507a6 0x319a003c3c302ce 0x12343dd8115847a)) (q (w 0x5965b8864d185a 0x7e402183f7160d 0x95426b833f03ce 0x5942d08a1f0666) (w 0x104c2908b23044a 0x7b45b5809108b6 0x214442380bf0782 0xf4405d83c3000e))) (q (q (w 0x1e03e816702be 0x57c3fe891719f5 0x1f41e880070fee 0x1c9434581ca800f) (w 0x385a05dc1a5017e 0x1c05d80bf008e 0x2ee03e810b0122 0x36c40afc3d30845)) (q (w 0x2ec00380bf07a2 0x2ec0af800682cf 0x2f546c38514831b 0x14841e083d3004e) (w 0x47405d800707a2 0x5c430416782ce 0x2ec329886b02ce 0xa0a0b3c091031a)))) (q (q (q (w 0x554122800909d6 0xf0452783d30e3a 0x2fc6d688e903de 0xf942c886e90632) (w 0xf4405d8007034a 0x6340b388110122 0x1c00b8812800f 0x1f40c680bb02ce)) (q (w 0xf440588806800f 0x11e405c86e08013 0xfec26d8433003e 0x144c1df851507e6) (w 0x54c26b89c2803f 0xaac2d6838f0c8a 0x2e6357801d118e 0x24400380d907a6))) (q (q (w 0x144a004c00905e6 0x2e2c4078301113a 0x6941e887e90ffa 0x36408c80b88177) (w 0x2405d846905e6 0x260af8091000e 0x191c5a588a502f9 0x69423480471026)) (q (w 0x20740af809100c2 0x94400f40098012 0xbcc08e833101b2 0x2e62c68850803f) (w 0x22622480891a65 0x260038009025d 0x1bca05dc5371019 0x200c3fd8617090a)))))) (q (q (q (q (q (w 0x3662c883d1122e 0x3fe43380ff1105 0x7c41785210115 0x24406c80ff0c2e) (w 0x1c2df859107a2 0xa7c40c401f8012 0x200a00fc007003e 0x22e00383d1053e)) (q (w 0x1da44c4813f0889 0x9c19f805915d2 0x385401f828301aa 0x1b0c441801110ea) (w 0x1b5430b836510ce 0x4742c881a5003a 0x2c2422d403f8122 0x22c1e9803e80b3))) (q (q (w 0x7c004800707a2 0x1c69a801c803f 0x1da200fc3d3003e 0x2064441823914de) (w 0x7c1e8886f1006 0xfe003801d0c2e 0x7430b805f10dd 0x24003803f00bf)) (q (w 0x1c09783d3003e 0x28a432384128013 0x2fb4052802b1296 0x231c25782130e92) (w 0xf4c030801d0c2e 0x7440be401f800e 0x69400f806108d2 0x7e003812f0012)))) (q (q (q (w 0x219c40c899d0121 0x7430b880306ca 0xf44003801f07a6 0xf4436a8070803f) (w 0xf4c0038009003e 0x2fa405288f8800f 0x71c39b826f130e 0x69470d8813048e)) (q (w 0x169a004c54d0136 0x7e0da86471696 0x1d22004c25f0011 0x1c2c0fb803f814a) (w 0x22e30b84af10de 0xf44030801f0012 0x1bca004c01d000e 0x6fc3b4401f9c2a))) (q (q (w 0x7c04b8a6f0e8e 0x24085861710ce 0x1c141e8809b023a 0x53a004c01d000e) (w 0x940158d7f1182 0x7e2ed8bd7005e 0x11a42b2803f11f1 0x204c12381c70e6e)) (q (w 0x153400381a504be 0x18400e80070116 0x2400381b517e6 0xbe03e8008804b) (w 0x188c20a8a8b003d 0x13740e1825906ea 0x2064433886f053a 0x6d40d2802f0c2e))))) (q (q (q (q (w 0xf44003809b0e0a 0x2fcc0128009003a 0xf4c00381b50012 0x99413b80e28013) (w 0x175c62c85650072 0xf2a00fcc1319d6 0xf2a012c0090d2a 0x9440982470076)) (q (w 0x39c40048007034a 0xfe00483ca805f 0x1dd43d481b71bcd 0xbc003803f0076) (w 0xf41e54025804a 0x133a004c009004a 0x39c2012c5a913f2 0xbe0af80098012))) (q (q (w 0x654052849f17ad 0x5e4204841312e2 0xf041e3803f8e3a 0xf4405f86970886) (w 0x22e0178009000e 0x2fc04e81c71bd5 0xf4c01780070116 0x237c18e80f88117)) (q (w 0x116c34183030506 0x1da41b281790022 0x17c30b81c303ee 0x6941e8801d0daa) (w 0xf4c0048007036a 0x3642008c02f0116 0x63c04c89a502ca 0x2dac2098b23044a)))) (q (q (q (w 0x4740d281ed017e 0x4400387050136 0xf4400483c1003a 0x9a45cd80e2805f) (w 0xa4c62c827705ba 0xc2432482950eca 0x71c10a862f1bd6 0x27422183c70e3a)) (q (w 0xbc05f803d0d2e 0x6d40d283d10782 0xf4c0088009000e 0x912008c011025e) (w 0x12345b886490016 0xbe1e0801f078e 0x1fb44b8855f0505 0x2fc01e802f130a))) (q (q (w 0x1cdc1e881b50846 0x204c123812d038e 0x241e08007034a 0x7400888190c2e) (w 0xf94474803e805f 0x91c0e3873707a2 0xf0400381a51026 0x35b201fc0110012)) (q (w 0x25dc5eb8269067e 0x16420a836f0b7a 0x2034092803d0aa6 0x20640178811007e) (w 0xf4404d811d036a 0x204c0d2812d0e0a 0xf0400e80070022 0x862003c3d30012)))))))) (q (q (q (q (q (w 0x5c1e883d30846 0x3d2003c0070012 0xcea004c2c9058a 0x46234858f05e6) (w 0x12004c0090e2d 0xf4c37f40058416 0x2124004402f800e 0x2344d983871096)) (q (w 0x63c19a80990126 0x327c0d48c828013 0x63a004c1a50012 0x21fc64f85cd0156) (w 0x2446380470b5a 0xf4449801d0122 0x23417880048013 0x63c19a85c90126))) (q (q (w 0x21bc5f5889b000b 0x1201fc69510da 0x29dc0c989590bbe 0xf0c01f80091c02) (w 0xf4c449801d07a2 0x1a5c01e8695000e 0x11c41f4005805e 0x36c44038091122e)) (q (w 0xf400287fd1006 0x326a002c3d1005e 0x50c20940098c92 0x1c74306808517f2) (w 0x390c1e38b29031e 0x1c0d28bb9013e 0xf4404d8705023a 0x1a5c1e9801d0d5e)))) (q (q (q (w 0x140e3802f0d2a 0x12345b88008807f 0x6940788781078e 0x192463f4009800e) (w 0x1934616848d16e2 0x37343ae8779078e 0x50c402841280bf 0x230c73084a48117)) (q (w 0x110c41783c70e3a 0x26402f88a10116 0x24115818f010a 0x4740de81c3007e) (w 0x1abc1e8809b0e0a 0x1a5c1e9801d007a 0x26002802f0d2a 0x21c5cf8bdd0115))) (q (q (w 0x2fac0c78085134a 0xf4c00e8009013a 0x47401786af0d2a 0xf4400287050136) (w 0x63a002c007034a 0x36c46e689590132 0x205a004c6970d5e 0xfe002800705be)) (q (w 0x17e1e883c30fe1 0x1654463408b800a 0x144c2a7806e812f 0x25c40880911c36) (w 0x74115803d0d5e 0x154403b406f902e 0x16c427c847700aa 0x36544e98a6d0566))))) (q (q (q (q (w 0x22c037880d00fe 0x1abc4098815034a 0xf440e88190bbe 0xf4c00e822b007e) (w 0x1440b83d10fe2 0xcfc6df4055800e 0x195c184848b064e 0x2a0c0a8406f8076)) (q (w 0x1d342fc810706d6 0x10c037862f0d3e 0x19244618ab70826 0x8ac04b83c70e3a) (w 0x177c35783d3003a 0x207400388171032 0x1fc401e812d036a 0xec0e3873707a2))) (q (q (w 0x6944098055048e 0x2032037c03f000a 0x1c40b806f1b26 0x1c1408e803d103a) (w 0x204c02a83d10fe2 0x1d5a002c03f000a 0x741158a6f12de 0xf443f8800507a6)) (q (w 0x17c40b803d103a 0xfe0038e07017e 0x2f0448287cd0ead 0xf4c00e822b197a) (w 0xf440e803f101a 0x205c3f88e07017e 0xfe002800707a2 0xf441e1814902f9)))) (q (q (q (w 0x1560d2800500c2 0x152028c0510121 0x35241e8805108d2 0x1c0a2405187a2) (w 0x1202ac1a5000a 0x3374555405f8d8e 0x1f342d380250a32 0x154048800503fa)) (q (w 0xfc34a869700a2 0x17e41d64025805e 0x387c2b08a2100df 0x1524350869d09c2) (w 0x238c2d389f91992 0x79c05c872a80ef 0x1fe426884b10a2 0x1d1457b8b191579))) (q (q (w 0x22e43d887f0ece 0x106c11780890a29 0x69403b81ff0116 0x24402f802500fe) (w 0x1a5c028803d000e 0x14017803f0d2a 0x5d439a402580aa 0x106c28a85e70a32)) (w 0x200440187f70122 0x1c1e88055004a 0x1a5434b8051000a 0x12c02f007e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,123158255845407),(3,127006546542623),(4,38219726954197445361494445022094024726),(5,98967590600839),(7,98967590600843),(8,569518614397400376297084346394),(9,1116972981198831736),(10,58035154348203282918801439),(11,127008694288498),(13,1117019714067316767),(14,1425454),(15,337598494028328478960664504321238319177873),(17,14630740083),(18,120409476775967),(19,62567150477271541508997142),(22,986393881107906624),(23,106115355328543),(25,13893034107),(26,8523260540600892268577),(27,1115158413742489773173568690765327174625009678),(29,102265118482547),(30,16711630971),(31,106115354804255),(32,63174011891698235586912289),(34,105565599416351),(35,8080606215934613053472),(36,1346594981489491974),(37,14564335804),(38,1121515066619011186),(40,7121280944660780670999),(41,4422040718792915483331490442633241),(43,55011954648203291053981783),(44,1117019716215054450),(45,7859263322892843270280),(46,1491030),(48,14698537099),(49,932350686586437665),(50,41209962542620925998984425444177797151),(51,508942495712092192),(52,864793390754938944),(53,87421040328815),(54,8523260533454066688033),(55,9003078576544293470322),(56,136904365752434),(57,111062755410088),(58,936862535705043083),(59,614086269643296506338094547058),(60,1805998431794724936),(61,7564029863616033464461),(62,16711630958),(64,105563720744993),(65,918831641232777354),(71,10671513712),(72,1523798),(74,5866771764703640297614),(77,12214255649),(78,1008926175781675104),(81,16711876722),(84,126456723095616),(87,105563720384545),(88,8080606251670351650848),(90,14698520690),(91,66196436765379142869442574),(93,113262180819002),(94,1013412731234263193),(95,999534),(96,103916399558768),(97,981890284366782528),(98,4501298320399858393117),(99,1008911880251375649),(100,37178048031371698632917006),(101,8265069173416737587312),(102,123709622001779),(103,7084261372214187917342),(104,2454451369739991136316932038795298),(105,37178933583177474428526617),(107,9150449851753615007760),(109,70427492918818678030581896),(111,292766964819157017),(112,9187455943089884610584),(114,5829819702818466299934),(115,149740858032515981467977709750960246636550),(117,20439334824658866588895419905951989782),(118,819742003734683782),(119,4464621029225151258671),(121,14351814606019314769930),(123,1008911880251703329),(125,123704924070000),(126,102262769139759),(128,539798076422293455962057924639),(130,1008911877835325487),(133,14630674542),(134,1008911880117420065),(137,927840490828922991),(138,1040430481513177223),(141,19940712101628038112536572841211215904),(146,8188207151),(147,37388979739243289095984805394974040097),(148,6862891440529069260833),(149,75263934283211826116313222),(152,62129185759311),(153,584341249591793983541649604639),(154,69520835371013217211572279),(155,69823804997469931155406962),(156,8187928623),(157,35737282363427),(158,12281839646),(160,981886985562865718),(162,8486515704232968405150),(163,26254545101413429174352282616665997342),(164,123707273224246),(165,4198743543484740244661080363892767),(170,614088082478650628767913025650),(171,554663030919910784481827962911),(172,554655172754491303161277718551),(173,1008911879848075288),(174,123709286490257),(176,6715331001492893212811),(180,65893172495472089247703110),(181,74961887030028827697209374),(183,15436341370),(184,120406389162094),(185,6862706770953510510614),(187,36876480659258542838472735),(189,67077793243201),(190,8080583733674698309770),(191,136904298438801),(192,2454451369739991136316931099082784),(193,539798076680565914883043549239),(194,113261912473654),(195,436896997979709465),(196,4464621025927757422624),(197,1121523864255914168),(200,163354313698808549888188546031022871167008),(201,119859250684024),(203,8265006138415519318049),(204,123155503775833),(207,19940712121438404135620792215157440546),(208,837736057654607904),(209,34156213043629598131437599),(213,102265118417006),(215,569514684466311547505743290383),(216,292766414593589277),(220,1040451924339015726),(221,7084387480704832659489),(229,8302021235300837572766),(230,1116998271174115361),(231,9150125528253108445216),(234,8486511185786510819361),(236,1008911879848984609),(240,1035883995830878224),(241,517944196267687955),(244,14698537094),(246,8523382167482679083122),(249,292764215704543257),(256,136903291977842),(260,3691274262),(262,123709555376273),(263,8523409192380723216498),(264,98416089710726),(265,124804368777350),(267,62265509385744329275162662),(268,69823768103979584713048178),(269,614076294640216592247314186270),(272,105565264421038),(273,5030607101830615699821636119552033),(275,475423383278327734429534240801),(276,9150449853955188408377),(280,10847144912192706764806),(281,9150593972439249518625),(282,119860592762970),(283,74960115980424730930053151),(287,864778000075456545),(289,8301967183855884673057),(293,136904634384570),(294,508942496047759407),(295,105563787485248),(298,123159127916625),(299,477900472245833635811195093022),(303,7718420539),(305,1116994970223272046),(307,8523418129202843967543),(308,16644907145),(309,819711762399617038),(312,67075511279647),(313,1342104577746755594),(316,136905104302297),(317,9187451439489452302414),(318,569520124632220564871901995030),(319,123152752181295),(320,837765199746654346),(321,8523341620242357043314),(322,8188125231),(325,4021854109070092787757),(328,112712425103475),(329,8560329681782390980722),(330,124258371403944),(331,1117019716349010086),(332,36574175471427284665638967),(336,136903694680245),(340,4095429416182511689750),(342,1117016413384679539),(346,8486511185785705512993),(347,8522940760284646006806),(348,8265006138415385100321),(349,126456723095599),(350,8486511185786645037089),(361,954876934013198478),(364,129757875617906),(368,136903090692231),(370,9150296712869919252510),(371,1116998272919207993),(372,4464621029226963460152),(374,837768498751094899),(379,113809185431598),(381,67707446821755600180748321),(382,614076294640216609290952581153),(383,16711786610),(385,837769598330101906),(386,16711041113),(387,819754100241612915),(389,4243161012352003268639),(390,1121523314097201198),(394,119859250659438),(399,126452025008175),(401,7969808679346279465096),(405,837756399827927070),(411,74960485185573310054006814),(412,15436038191),(417,134155586650226),(423,5030513005692654364249886009065502),(425,126454441394206),(430,1008889883777048600),(432,56221212536232844496142391),(433,981886983952252958),(439,127006881923186),(440,4543799549295909146484482131836959),(441,69823804938906642385535142),(444,123709554942097),(445,106110456291358),(446,10670751777),(448,123709554942105),(460,1017933926604693618),(462,100059249369111),(471,1008911880117485601),(477,136903761535090),(480,15504007282),(482,1117027411990839411),(485,13825425455),(496,123707675877521),(500,842271545871089778),(502,35738154893344),(503,35738154827808),(504,35737886392352),(505,53332220182560),(508,16711647346),(512,510067870361021069598015217696),(514,1121520566324584562),(515,1121498569380470831),(520,544992735422504985),(526,12885901422),(527,16712114290),(529,8523382164184144134258),(533,16443416690),(534,69520577260728968090386566),(535,48362825755862776908226697),(536,120410416079005),(542,68009715170147404221784088),(547,1040440376916238450),(550,4169459615996366561327),(551,66528238829624),(554,7084094713191062831136),(561,66527433523256),(567,8707773033831969702026),(569,114363102503110),(576,63229502382127),(577,8338860679152008544394),(581,66528238960696),(603,819738702582046743),(607,33248670020594948546748430),(613,927847082864812096),(616,819685922198405151),(623,126458467835994),(624,120410819158130),(627,116562393710707),(631,508967238280806448),(632,15436726394),(643,508967238281003056),(644,9187316278717697237023),(645,8596727727235715833911),(646,292764215570325529),(647,977394932284088435),(650,48384350666774),(651,47834259308566),(659,4464503914743111925791),(661,1121524415823708348),(662,8265006119717513207839),(664,292764214899236889),(665,8188207207),(666,119309226369078),(668,5903674260600472608903),(669,7600743167641552429145),(670,128108205777049),(677,123708950970513),(681,304560755936689072120994717718),(682,134704872988879),(683,106115086336030),(684,549489738181656602),(691,9150296712868308394014),(692,61357486868960406512558111),(701,9150512907648506642489),(705,4169432588351288385583),(709,8265069188809899851808),(711,15436898419),(713,5829463892057477349406),(714,1022377595532795942),(725,1121520016770588860),(727,23757471843),(728,508960089509019662),(730,15839436914),(731,136355281272947),(734,127558852591730),(741,1121523865665241272),(748,67706930159792552986853409),(754,7600878300365559554063),(761,124259109585010),(776,136354475475033),(792,986399381619105906),(793,950359589014364275),(797,120410818887794),(803,14698520691),(806,120407060537458),(807,986400482003206258),(809,7382720571),(810,508963937866612783),(813,164715609319996730430846755605822910545954),(818,136905036890226),(819,124256962101362),(823,1013415479879106593),(830,124257364779122),(832,1121520564311597170),(833,1017933374499733618),(834,136904701296754),(850,120409073803378),(852,1103512216337170546),(853,927828392308236318),(856,508950193299922958),(857,124259512475818),(858,9150621001734533988382),(860,74960116142554318387806238),(866,1035941727305842822),(867,15101075613),(869,14315123789751604543522),(871,4169256927072885145629),(873,14794739135668052885538),(876,1801507478564454458),(878,3186983),(879,409872651033993247),(881,3186987),(889,517963990832963606),(898,704545),(899,1035908187906162790),(901,80273610948720),(907,463901001410535466),(908,981890284366291008),(910,14295728242),(912,16711041085),(913,508942495175229478),(915,4169256924873861881881),(917,544997684231733304),(919,8265069192108837552161),(921,74961887327292797087547488),(927,837756400364838942),(932,66196326413712660802625651),(936,5030607092158840000861393291436063),(937,136900808777842),(950,1121508469750571122),(952,292766415130460189),(957,127558852329586),(962,544988887400505376),(965,34155733482338971839356953),(966,117112015798416),(981,116009685147786),(983,819735405792378934),(985,55616380669045303061651592),(990,7084198286085813821478),(991,113260301770782),(994,1008886590141939808),(996,1121515066552057970),(998,15100747921),(1002,837769594504372278),(1005,136903694557298),(1009,74961001775490863408406592),(1020,770172164820566063),(1031,100066162573335),(1051,716134467521413152),(1057,124807254859944),(1068,436899196600541213),(1076,7084369466306188484638),(1080,9150598470542459920441),(1083,2271889873847502041422045460684834),(1093,15436726383),(1096,1999053),(1097,15436464239),(1100,4058747620858488348719),(1101,9150621011627119288416),(1105,123709756268701),(1113,8486484160886587252763),(1115,67705712665680337125302305),(1117,544971292731129894),(1118,14698561743),(1121,116562259992721),(1123,1017933926202032302),(1128,16376144033),(1130,1008911880251637793),(1133,4169428079254035619857),(1141,12952387614),(1142,684626315714240545),(1143,819754099772031030),(1153,864778000343957537),(1155,11031603344631304355874),(1157,8301989711202151415872),(1163,1117015865104736310),(1164,9150593972441799458873),(1174,9150593972440189042721),(1176,9150449851754554531870),(1182,1116998272918880313),(1185,299615645720186729164557377568),(1186,98968060395688),(1190,544983387358937113),(1192,9150625516328473149574),(1195,1116998273120780461),(1197,981890284366184512),(1198,9039454098500715241527),(1201,15168282794),(1204,74961887327292795073855544),(1208,1017924578943811722),(1209,8264573726323993075744),(1212,1116976274834137143),(1214,711647910324215838),(1216,5030513005692654323699894425223198),(1222,123155973406774),(1223,544971292731113504),(1224,136904298455193),(1227,510077239536037506334190854176),(1228,517946396499173414),(1229,1998909),(1230,4243161012352003268634),(1234,8265069173412978876431),(1236,8744265651027836411951),(1239,517946396499173398),(1240,83016886444070),(1241,927828392173494287),(1243,1933493),(1244,1998957),(1250,14698143883),(1251,126456723005504),(1252,16711852220),(1253,1035941171509780551),(1255,79169199677487),(1257,508960090381475872),(1258,1116998270905163831),(1259,2231312672520386921008927963938886),(1266,136903694032953),(1267,544997684567400496),(1270,136904298930380),(1271,102262702350425),(1273,123709286916303),(1276,15101141152),(1279,75264192533143952200892568),(1280,69823804902845401920643094),(1287,14698520730),(1291,136905573990569),(1292,6715263390866586460175),(1295,553991138517336086),(1297,8265123235304366096417),(1300,127007620407462),(1303,1999021),(1305,544971293066723360),(1306,851283144514666529),(1308,67077793128495),(1311,396364601467789343),(1313,1013430325232271517),(1318,4169428061659701960721),(1319,15168299213),(1320,544999334170386520),(1323,292766964282294289),(1324,1035951624051876045),(1326,136905037021384),(1328,58034269170230913495998497),(1329,117269494144196338226946082),(1334,508960090113040416),(1335,123708951240857),(1339,119859250684016),(1342,114363102478471),(1345,1035947225267167434),(1350,15101263953),(1354,1121523315976634537),(1356,105563787100214),(1357,8043645190834743615543),(1359,127004197142558),(1361,8043618185727237677083),(1363,1121523315976364201),(1376,391843957598208031),(1383,8560329705972183711912),(1387,274852008419498889360626147350),(1391,123708816728209),(1397,16376045725),(1398,508942495779250208),(1400,123708749635737),(1405,1121523315976560841),(1408,4169432588351288246319),(1409,126456051916854),(1413,1851565),(1419,120897083507512086381625426),(1425,127008761258150),(1437,1044962122311344334),(1440,1040451924338524295),(1443,14698520763),(1444,113261912383542),(1445,120411087560908),(1455,136903761952921),(1457,1654957),(1461,15168397517),(1462,1532077),(1463,16711639221),(1464,1417373),(1466,1121523315305275561),(1473,1482931),(1483,16376144045),(1487,120410483581070),(1495,1121523315305160857),(1508,544999334170386488),(1515,8523413684433464967302),(1519,14698537107),(1521,120410080534685),(1524,14698537114),(1525,8486511180284925698087),(1526,120410483581063),(1527,120410818969754),(1529,136904298848416),(1532,927828394320977935),(1535,4169459592354651750414),(1539,7600923336362504347663),(1541,837768498281513018),(1542,810742502202261534),(1543,864790096045736000),(1550,15168037037),(1552,1035941176878358592),(1557,136904298463385),(1558,14698127499),(1562,711635268088307742),(1565,123708950962329),(1567,16711876789),(1568,4501523521824455581746),(1575,1121523315976298665),(1576,927841585306673206),(1578,515045623493308057539496787994),(1580,1117019716348870822),(1581,1062973769357050028),(1585,126457729892491),(1586,124806650757288),(1587,98967590600871),(1590,120410080764061),(1595,8486430102296889712670),(1597,1121521114201645228),(1598,98967590625448),(1601,8486430115490425069607),(1603,4058499894839288782865),(1605,4243188036150669549590),(1608,67078330368097),(1609,1008905284121591904),(1615,9150620988537844391975),(1619,3800421135787424604191),(1620,391843957598109727),(1627,4464575984431777832985),(1630,355810761995763743),(1631,105562780344367),(1633,1008911880251736097),(1636,1117027412326547608),(1637,463918595744325646),(1641,90069032106221259437998118),(1642,927828391167139870),(1653,1040455772562309263),(1659,13893214378),(1667,62266763768837797078106144),(1670,136903694655641),(1671,508942495779258400),(1673,34760712756848120325087279),(1674,124259042713800),(1678,4243161012903638130719),(1682,123709555376335),(1683,463901001410535438),(1688,4464621008333423632416),(1690,13825335343),(1693,134700644655253),(1699,3837386685927263756335),(1701,436884901741330463),(1714,815239504021635225),(1715,614087779435331775747003375647),(1719,508942496047685664),(1723,4464580493531110973495),(1724,107295856132375647535620130),(1727,75263491412736369298186390),(1728,98967590600816),(1729,4243192539750297198647),(1732,9187500967539676381337),(1734,864793391291850816),(1743,981886983952359454),(1745,4464634545523806445655),(1750,981886983549706264),(1752,981886985562972214),(1754,981883686357368922),(1755,1098983874678390940),(1760,4243142982560129671199),(1765,124258371461259),(1766,981897980947685454),(1773,83570400698457),(1775,837753100084912186),(1781,981886983012835344),(1786,4169428079254035374094),(1791,45943424400946053786558495),(1792,1035947773545898086),(1795,126456320352314),(1802,136354475147353),(1803,1116994970424639603),(1808,136354877866095),(1809,4169428084752130891790),(1810,4464621008332886638617),(1816,126457729917067),(1825,8486322008206566809616),(1827,1035927977369919527),(1831,1008892085954682913),(1832,67704310442866373541879840),(1835,3800281511003024515097),(1838,6862481561285327970336),(1840,109407313256470),(1841,116004383023126),(1848,1581102),(1850,1302574),(1851,1531950),(1858,1499182),(1860,15101263905),(1864,4243161012352741466143),(1865,1121515068162900152),(1867,136902889349273),(1871,120407194837131),(1887,10671226934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146432b88d10b4d 0x36b41a884111792 0xf446d8800514de 0x1c70081930bbe) (w 0x16017802514ee 0xf441e980090039 0x1a5c34a8051000e 0xfc0178025000a)) (q (w 0x1e52c8b4a800b 0xf400280b10f4d 0x2600283d50f3a 0x1400483d51b3d) (w 0x141bd87a28013 0x1e8430d88ea804b 0x2401280be805f 0x4c44eb400987aa))) (q (q (w 0x146c25889d30836 0x4e4475403f8a3e 0xf5439f80090f2e 0x33540d04051800a) (w 0x1f43d34055800a 0x143ce86ab00aa 0x26004805107aa 0x169c3a785190821)) (q (w 0xcaa028c00514de 0x143d187a10c26 0x24446d88ea80ab 0x143d087cd0e62) (w 0x17c03b836280bf 0x1443cb80550d8e 0x1e8c3d085df0c26 0x118a028c0050f4e)))) (q (q (q (w 0x1e842ef80910a52 0x7f43a78351000a 0x143d387a300a2 0x156181834280a3) (w 0x226202fc3d500a1 0x17c00440779396 0x11a4030817c80bf 0xf4002835280ff)) (q (w 0x7ac5f984f08113 0x2402f803d0112 0x32dc2ef876880bf 0x22e3df80be8113) (w 0x1439f86470396 0x146402b8090812f 0x2a7c1e88a6f0b4e 0x25c3cd808b000a))) (q (q (w 0x15e0028a9f0e7e 0x1e441e8880f135d 0x143d3874f06a2 0x2454f805703fa) (w 0x254202fc00500be 0x9d400e408b8426 0x27e1518280812f 0x224a055c2a307c5)) (q (w 0xa8c56740b18546 0x35615189708173 0x316a06cc2a317ad 0xa8c46340f18546) (w 0x3e6151874881eb 0x7207fcc4f0039 0xa8c1104107983a 0x4b615184828233))))) (q (q (q (q (w 0x11ba097c2a30525 0x10400e41318546 0x1061518422803b 0x8ac09cc59501e9) (w 0x1e8c2ef86131ce2 0x4fe00287a10f4e 0x4fc3cb8d471ce1 0x1e9c3d185df0e0a)) (q (w 0x4fe00480050f42 0x216415f82570edd 0x35430484570a0e 0x38c42d6809f0c06) (w 0x8ac0b586b50b92 0xcfc32b8e71172e 0x4fc3cd82e914a2 0xf943d186130bbe))) (q (q (w 0x14843d08791036a 0x1c14002879d0f4e 0xbc05f413f8012 0xf54002813f007a) (w 0x2b60568c62805f 0x1e8a09fc94d1b59 0x4947384143824a 0x140178a9f0e7e)) (q (w 0x3a4a017c0050f46 0xf54017415f8bda 0x5966328372805f 0xbc1e8809b0011) (w 0xbe2708d248013 0x15a028c0510011 0x144004805f036a 0xf5401283d500fa)))) (q (q (q (w 0x161e880050aae 0x1caa004c6131921 0x1e9c3ce87a3186a 0x1400189310f42) (w 0x11c02e4025865a 0x163c07a8e7480a3 0x17e00280a880af 0x15c011816f0049)) (q (w 0x140344057804a 0xae441b40699116 0x205c40c80090076 0x1a41a580051026) (w 0x15c445802504be 0x2602b888b04c6 0x202202bce750049 0x14196822915da))) (q (q (w 0x1a46bb870480d3 0x207440485df00ae 0x1440988171032 0x2fc028871880d3) (w 0x16c16940a9800a 0x43445b85610062 0xb45f184a70d8a 0x1d6405f871908d2)) (q (w 0x2a40da8705129a 0x209c4e38e750456 0xcb4002882b1062 0x29da018c0250012) (w 0xcb419c8d3100a2 0xc472880570062 0x1cac0ea405b80ae 0x3802054c46917c6)))))) (q (q (q (q (q (w 0xd2c00280a90e56 0x29dc2188e4e8153 0x1429082bb0152 0x4e404e40a98e0a) (w 0x21bc5f5889b017e 0x2c402d80a910da 0xc4012832d00ae 0x2f8c0d8878680b7)) (q (w 0xb3405f819308d2 0x58c18a40a99106 0xd7404a80130a72 0x7340ed80ad014e) (w 0x15c05481b50466 0xc402d88731c42 0xc6012800500d2 0x17202dc7710f0d))) (q (q (w 0x132c22a403f807e 0x15a034c005104e 0x22443d40a795da 0x46403d80828113) (w 0x6cc06e80e302c6 0x224091803903ca 0x118c25482550142 0x1c2c4f7805d07e6)) (q (w 0xcb4047834b000a 0x29c53b89c514ee 0x1a418f834b004a 0xd2c4b980570062) (w 0xe602b803100d2 0x20ac4168c2101dd 0x14e43834069800a 0x38040b189c50c9a)))) (q (q (q (w 0x6d400282b503aa 0x271429c870a80f7 0x393c53b874702c6 0x13c403d8299011e) (w 0x940ee81db06ba 0xe43828069036a 0x26004803100ae 0x21bc423889b1a8d)) (q (w 0xe4382800910da 0x29b2004c0570062 0xcb418f8697007e 0x21fc428881d1116) (w 0xe600288311106 0x58c4e285390025 0x21404a80bf0326 0x7340ed8ccb06ba))) (q (q (w 0xe40da87050466 0x2144441887f0962 0x15c004883110e6 0x9400280311116) (w 0x1400183528013 0x5744be8d0e8027 0xeac350876f0856 0x963d183ed074a)) (q (w 0x1e4400480130e7e 0x1400189310f26 0x2d42674013865a 0x16a40a289f9024e) (w 0xd4c35781bb1b3e 0x1e840048013036a 0x39d4009c0050006 0x1f343de88208063))))) (q (q (q (q (w 0xce401840399876 0x253401c8758807f 0x14415822b00ba 0x2bb453b4039865a) (w 0x22f2034c00700af 0x32fc4c7402f805e 0xd2c002806906f2 0x4d402e40698072)) (q (w 0x263c16689cf0f9a 0xc40348039065a 0x1a6004803f0026 0x30ec2d38007027d) (w 0x2bc4094407b8456 0xee14886950076 0x36dc2b0831b00dd 0x332427f85b50d42))) (q (q (w 0x27e405a8af10826 0x1be00288a30b4e 0x118c6f5851906f1 0x1ec6e685df11b6) (w 0x380453b80390696 0xec38281b500de 0x1a401f80310072 0x16a009c0090026)) (q (w 0x1bc45181b510e2 0xcb401f8e170326 0x1e9c418881d0012 0x2600980050006) (w 0x4e3a9804d0f91 0xc6004803d00bd 0x159201cc07d0011 0xf4234801102a6)))) (q (q (q (w 0x267443240118012 0xcb402e80111166 0x440808172807f 0x381c08e803f0c26) (w 0x46196888b00ba 0xfe3d086130f45 0x16e004872107d9 0xcfc1a4876d0ecd)) (q (w 0x1da202fc00900b6 0x16c19f83490eda 0x4417f805f0c26 0xc40048039007e) (w 0xaf429980ae8023 0x2401e80050022 0x4e1dd80128023 0xf419c8e750021))) (q (q (w 0x1dc43d40118012 0x9cc07480488063 0x13c00c8207050e 0x1c5c4cc832f0666) (w 0xb34126822b1a4e 0xfc18584de8033 0x222c7038011028a 0xe473a832d00ba)) (q (w 0x8fc56f89028073 0xfe744853f13da 0x107c44889ed0145 0x4400480390093) (w 0x26004803d0672 0x1e42008c2430101 0xe6002801b1cea 0x1e9c3ce8521069d))))))) (q (q (q (q (q (q (w 0xe434a805d1cea 0x1419680090036 0x20b40c488208073 0x16e4188827009f) (w 0xe941d583e10edd 0x1e443c986b9019e 0x6c19687a710d2 0xe473a8009000a)) (q (w 0x10bc11380e28073 0x7462a81531aca 0xbdc5ef879b09ba 0x1e7405f87bf00da) (w 0x6d446a80f71986 0x6c39f80390e0a 0x1efa00ec0050012 0xcac3df80630486))) (q (q (w 0x14004801b003a 0xe0200ece750072 0x1cfc0924039819a 0x34c440c405f8f46) (w 0x1400e881d1012 0x14092882c80c7 0x18c00e80698d2a 0xfc468980be80db)) (q (w 0x18c00e834b0d2a 0x28e4441407780da 0x1a5400e806d00ee 0x93c05f406380c6) (w 0x6c00e805f1b1a 0x6aa036c0050012 0x1440c82b90c2e 0x9fa03bc063003a)))) (q (q (q (w 0x17c03b825f006a 0x14004801b003a 0x3f400e407780c6 0xe42a588ec80f7) (w 0x97c30b8d35036a 0x17c03b803b00f6 0x14004801b003a 0x3e200ec06d00c6)) (q (w 0x99c43040398166 0x6c73a8a9e8077 0x17e00e8009000a 0x1440482291cb9) (w 0x256a031c05f065a 0x16c00283c101ea 0x74002805f00ba 0x36202dc32d0012))) (q (q (w 0x48c036c515082a 0xe0c5194077821e 0x2c8c11280bf1176 0xf040f68b6b0826) (w 0x18c1968009003a 0x2fa031c05b0696 0x16c1a5806300ae 0x17dc097405780be)) (q (w 0x13ac181840f043e 0x1ac07a82830d06 0x2a7c1e086171a6a 0x17a02dc0050036) (w 0x18e0028831039e 0x64c020811b0af5 0x21cc1668063083a 0x207441887d31106))))) (q (q (q (q (w 0x16c00285bf00ae 0xcb4004801d00be 0x5c020821880af 0xcb4004805f00ae) (w 0x157c0d94057803a 0x4dc4e280d50f56 0xb42098b230782 0x6c54f81ed16d6)) (q (w 0x241e0805f036a 0x15c002801d065a 0x1dec12e80b880c7 0x256a03dc3c104d2) (w 0x17c02d800500c6 0x18e00e832d0012 0xc8c4ab825b18cd 0xcb403b8083829e))) (q (q (w 0x1dc285877a80ef 0xf040ed852102b6 0xcb403d8705036a 0x8944d8808280ef) (w 0x1ec02b81b5000a 0xcb4004801d00be 0x47c35480548113 0x87c10e814f01e2)) (q (w 0x2a7c0448c59052e 0x15c0da80050036 0x7402f83c100f6 0x1f1202ac32d0012) (w 0x7b4209864d084a 0x2fc06a809d08ce 0x7641d781611402 0x1dc02a815b02b2)))) (q (q (q (w 0x1400d8a9f0696 0x17c1e0805b0e0a 0xcb4004805700b2 0x13aa02dc063003a) (w 0x424141808b1d3e 0x53c0a8811f0246 0x76c0ad8055067e 0x18c02d8873039a)) (q (w 0x1400d8a9f00b2 0x17c03d8057036a 0x1561968009003a 0x2a7c02a806f002d) (w 0x7400480050036 0x2fa00dc057036a 0xcb4268401d806a 0x156002880905e6))) (q (q (w 0x2d2c02e80530eb1 0x29b44108a4f16be 0x15419f82a10a32 0x1407f8107181e) (w 0x15e004801b065a 0x1a3428c8b4b1a0d 0xf432086570c8e 0x1440482f30036)) (q (w 0x99c02e405b8b5a 0xcfc02d882500bf 0x1e4c416805700aa 0x1400480ab1012) (w 0x142400d4055865a 0x44c234807280af 0x1d7417981f280b7 0x2d2c56b858b00c7)))))) (q (q (q (q (q (w 0x16c74b8c3f0a32 0x3fc02a811d00ae 0x1745b580ab020e 0xcb4002801b0012) (w 0x1efc5a58c3e80df 0x1bc3c88c0d04be 0x2ac08380ff16d6 0xcb4002801b0012)) (q (w 0x1de6e08c0a80df 0x293c28c8d1d0469 0x22600d8e971a1a 0x146ef80530ead) (w 0x1dc04489af00ba 0xcb402e811d0216 0x41c004801b01fe 0x1d3c4078c8a80a7))) (q (q (w 0x1efc5278e9700ba 0x1e44606879b04be 0x41c07f806f00a6 0x1400d80090156) (w 0x2b5c3ae4053865a 0xa8474b85191696 0x6c08e805700b6 0x303474b874e80df)) (q (w 0x3fc5b5805d00de 0x6c00480ab020e 0x1ca037c32d000a 0x1de6058db50ad2) (w 0x22428c8d1d1535 0x17402b80770542 0x3fc01e832d000a 0xcfc08380090036)))) (q (q (q (w 0x293c536879680ef 0x1d3c1508e970a32 0x1bc03b87a3181a 0x41c029833f0692) (w 0x6c00480ab01fe 0x14e02a832d000a 0x11a4344895d0175 0x25c52e86050bda)) (q (w 0x3a5c5af805b0c1e 0x1be004801b007a 0x2d2c56b80630175 0xcb402e811d0a32) (w 0x17b43078a5c80c7 0x18c61f89ff00b6 0x15c32385ad00de 0x24055805500a6))) (q (q (w 0x16e19680050036 0x1084065853b0a29 0x18c50b86690826 0xc3420a818b06ee) (w 0x191c01e805b0bde 0x15402e8057023a 0x1400d80090156 0x11a40dc4057865a)) (q (w 0x1e4412f87bf00b7 0x1400480ab00ae 0x1f400d4057865a 0x1be30689b680c7) (w 0x204426e8aeb06e1 0x1de335805d007a 0x146468e8aeb0ef9 0x314560833f0542))))) (q (q (q (q (w 0xf4335807705e6 0x6c02a805700ba 0x2dc40ab4077865a 0x17401e8dc10117) (w 0x25c307860508ae 0x1400d80ab00ae 0x57c347408f865a 0x2dc43bc409596be)) (q (w 0x5dc54d409d99ee 0xbcc062809d012a 0xcfc08086150116 0x181422b8063011e) (w 0x17401e860f012e 0x24055805500ae 0x15619680050036 0xcb402e8e911021))) (q (q (w 0xcb402e811d135e 0x2400d830d082a 0x1a3c28c81688117 0xc3420a808b067e) (w 0x1dc02a8c650bde 0x6c00480ab00ba 0x15c029832d000a 0x3a5c306869e80ab)) (q (w 0x1e6a03bc66b0792 0x15c02a879100be 0x14e196800900a6 0xf40bd805b108d) (w 0xcb400d80090156 0x14c4378005104e 0x17404480be80ab 0xcb407f81071926)))) (q (q (q (w 0x1d8c004801b007a 0xbcc002882703e6 0x310402e40579026 0x15443080570b5a) (w 0x14c409879d05e6 0x1400d80ab007a 0x27140984053865a 0x15630684670d46)) (q (w 0x15e2f78b3b1529 0x34d403580390e15 0x271403180398c2e 0x62a02fc0531cea) (w 0x17bc2eb85d504b6 0x376c25b86f280d7 0x185c6c088671d2e 0x3c4306806b00c6))) (q (q (w 0xcb402e80090036 0x17c0298e751616 0x20646c188668113 0x1742d680630c2e) (w 0x14c02f80891cea 0xf40028105065a 0x14e00d80531cea 0x1dc60781c91819)) (q (w 0x3fc08380f71986 0xd4031405f9cea 0x24002832d0156 0x2400d800500be) (w 0x2dc46c4403580a6 0x17e03b8647012a 0x330c02f82671445 0x1473a819701ee)))))))) (q (q (q (q (q (q (q (w 0x14c38280090036 0x3a5c57583ae80c7 0x7405540778cd6 0x14196803500c6) (w 0x14c00d803d0012 0xd60378076803b 0x15e02b8a4f00d5 0x15c6498481020d)) (q (w 0x14c004801b006a 0x7443780051026 0x3dc02f8cc2806b 0x271401c825e80af) (w 0x2400d80571cea 0x1400e881300a6 0x204c01a803b006a 0x14c3828009003a))) (q (q (w 0xa542348164803b 0x27b40358c3f18ce 0x168a01acb6b1616 0xa542ed8471093a) (w 0x1ac61f800f18ce 0x3fc63e400f93da 0x18344b180f1136e 0x2c2c007c035001e)) (q (w 0x30fc13c89b6806b 0x19a451484128073 0x172c50b85a304b6 0x191c01dc5ef13da) (w 0x7401c803518ca 0xd82029c01b0012 0x1745148991067e 0x17b42d189ff0d1e)))) (q (q (q (w 0x19a4233841313da 0x14c10e8a2f16c6 0x2400d801d000a 0xe46324053865a) (w 0x17e32b818280af 0xf44f68a1700ba 0xcb400e80350b5a 0x18e004801b00a6)) (q (w 0x16b401e818300b9 0x183434e865700a6 0x6c01a805700c6 0x15e00e832d0012) (w 0x16b401e805f145d 0xd4029805700ba 0xcb4004801b003a 0x140228790803b))) (q (q (w 0x67a01ac80d0c3a 0x1400840538c12 0x24342801a8023 0x104a004c01d065a) (w 0x360068405025a 0x674281810309cd 0x14055401b8ac6 0xe944d48664803b)) (q (w 0x368c39940579ade 0x1e8c02b879680bf 0x1e3a031c7930f3a 0x1400180091d0a) (w 0x2c0c03e406b9cea 0x1be742806b0012 0x3fc0838c3f11dd 0x1e42d68b1680ef))))) (q (q (q (q (w 0x147c28d847700ee 0x19cc0a585590dbe 0x137455187fd0ffe 0x16c29a87fb00ba) (w 0x1ac01e87f10f1e 0x39d4742800900de 0x3a14035806f0d0a 0x1de742809a80b7)) (q (w 0x1dc02d40798012 0x19a4692405b8012 0xc29a8c3f1b6e 0x1fc00b80050f1e) (w 0x2402d806f0292 0x1ff202dce851cea 0x24403809b00a2 0x144578875480a3))) (q (q (w 0x10746d880551c4a 0x26c40188070f1e 0x1400180090fe6 0x1e4a028c05b0162) (w 0x1400187a31472 0xce019805b07be 0x1f5451c405180a2 0x15600480050fe6)) (q (w 0x2402a80410281 0x24401805b0c2e 0xce019805100ab 0xce200ec01d00b5) (w 0x14602d8033007a 0x206403bc4070065 0x1fe02d80051012 0x7a2044c5f91505)))) (q (q (q (w 0x14061408b85c2 0x1dc02d408f803a 0x25e1b4809480ef 0x4ca04ec1991bfd) (w 0x194c04e80970c1a 0x1fc03b87a310ce 0x16c0f48091011e 0x144019801d05c2)) (q (w 0x11b4108868280ff 0x2bec340800d052a 0x1fc1e08041154e 0x74170805b00a2) (w 0x4ac19e400d8066 0x31ec6c0823b16ea 0xbb42368b63001e 0x23c03b80fb0e16))) (q (q (w 0x7417081e90072 0x3e006803300a2 0x106019808b0039 0x144020800f002d) (w 0x11cc209400d801a 0x35fc021842d1186 0x176409087b30206 0x330c0da82e11c62)) (q (w 0x3e07b836911aa 0x130403a8b71013d 0xcc02d809719ee 0x3c46a8cc301ee) (w 0x140068033003a 0x2a62006c00d0022 0x142007c009000a 0x3600683df00aa)))))) (q (q (q (q (q (w 0x200c0a486cf0ee5 0x2400287f30fe2 0x1e3c5a480448023 0x3a140068009000a) (w 0x740348034803b 0xb340a34033801a 0x1e8c3ce87970962 0x7469a8033008a)) (q (w 0x1e4a019c005001a 0x7469a8005008a 0x177c5804035801a 0x343cb84b10f4e) (w 0xb3403187a10f46 0x1143d1879d153e 0x7469a8033006a 0x39d400ec00d000a))) (q (q (w 0x2bb44f286548067 0x10044038535059a 0x1fcc006803318a2 0xf7c0048803000a) (w 0x244c64035803a 0x92a01ac035003a 0x250c4034041801a 0x3469a800918a2)) (q (w 0x74019800f07be 0x10e1ef801c801f 0x11600280090fe6 0x1463fb891714d9) (w 0x3400480570fed 0x3c0198045006a 0x740048ebf0086 0x3c02187fc801f)))) (q (q (q (w 0xb94395400f8012 0x3a00ec7a70ace 0x28e2008c06f0022 0xc3c987a30e7e) (w 0xce020806f000a 0x942b387cd01c9 0x1e5c3d185df059a 0x1e9c3d087910f26)) (q (w 0x3400780050006 0x222c03e803300de 0x4600883df001a 0x3a1400680090309) (w 0x862012c06b007a 0x200c51c8db10faa 0x3c00480050fe6 0x3e00680250022))) (q (q (w 0xc05f873f153d 0x9469a83df000a 0x1f4008800f001a 0x3e00680251a6a) (w 0x1a8a008c6b10e61 0x88c03c403380a6 0x1e4c007879d19aa 0xd60028003001a)) (q (w 0x3c38287cd0039 0x1400187a10f26 0x2fe4008401d806a 0x31dc012801d0f2e) (w 0xc006800f0e0a 0x6ec05f4011800a 0x3400287bf153e 0x440028003001e))))) (q (q (q (q (w 0x24007809b07be 0x14001813c8023 0x44004800f0136 0x5fc3e689028007) (w 0x2354615823e8023 0x3c00181b5000a 0x2bc01e82fa803b 0x14007800d0006)) (q (w 0xc002801d0022 0x241be4003801e 0xdfc001c00f0006 0x261e78002800b) (w 0xa006c3b90005 0x5b4001400f87d2 0x761d180028023 0x9ca012c3bd0005))) (q (q (w 0xf5c0014035800a 0x10673b8002807b 0xa021c3db0005 0xe840014045873e) (w 0x15e1c8800280ab 0xa02dc3930005 0xe6c0014063872a 0x1ae00286d880d3)) (q (w 0xa037cb470005 0x2db400140758c62 0x1e65b7800280ef 0x334a03ec3990005) (w 0x19f4001407f800a 0x23e35280028117 0x3aa048cdcb0005 0x210c0014005800a)))) (q (q (q (w 0x2765218002812f 0xa04fca350005 0x31b400140a1817a 0xe0608002814f) (w 0xba2054c0511005 0x1e8c3d087a71262 0x1e3c4c787928157 0xce402040ad8f4e)) (q (w 0x1e4a059c023015f 0x5602e8c21002a 0x16c5f783c50d41 0x209c3e6875880b7) (w 0x16e02d80b2816b 0x6ba059c7510f45 0xb3439182af0e2e 0x2ee2f282ae8173))) (q (q (w 0x1043f98d4700b9 0x135c00a40bd8bbe 0x2f441040b7816e 0x8c359882b1062) (w 0x16c02080090576 0x34c402040bd8b1e 0x327c65e88508183 0x163c35980c38182)) (q (w 0xaec0118041059a 0x10405e805b0012 0x31442d187fc818b 0x201c2ef86550952) (w 0x1acc06288010a6a 0x16c00482bb0046 0x10405e82cd0b1e 0x10400480bd1302))))))) (q (q (q (q (q (q (w 0x20b4293805c80b7 0x1e8c4018e471106 0x16e004804100b6 0x1d6431c87cd00bd) (w 0x32dc19a87390b92 0x474526822b0bbe 0x2c43c9882b1062 0x1f3448c405f8082)) (q (w 0x78400c82e705fa 0x1040e281c90382 0x21a400c40bd8136 0x17c05e87a10f4e) (w 0x2cc04d87050082 0x10402d87050136 0x241c03f40198012 0x2fa4011405b850e))) (q (q (w 0x17c60382b280bf 0x20ac11580b104da 0x1fe02080090fe6 0x52059c39d0fe5) (w 0x1acc05983350c7a 0x20ac3f9822b00fe 0x242c780410f26 0x17c05c407f8046)) (q (w 0x2bc03f80b104da 0xac402040b38082 0x264070827a817b 0x8c5078727017a) (w 0x2faa05ec041059a 0x64434784130a7a 0xe94143833f17de 0x2d7c0d183ef07e2)))) (q (q (q (w 0x320c115850d0ece 0x2cc35980bd040a 0x19cc00480b10b1e 0xb340118a0f0032) (w 0x2ce02080af00fe 0x2c4136805f0175 0x104057807f059a 0x2a343fe40bb8166)) (q (w 0x179402e8e231996 0x14d405d86b30fee 0x8c2c780b31002 0x1fe2059c041015e) (w 0x1e84057807f059a 0x2ce02080b30f1e 0xe9400e86330ac5 0x2cc02082cd07de))) (q (q (w 0x1fe057802300fe 0x391c136805f042d 0x1fc02080b1015e 0x1a6c5af8a1680bf) (w 0xc29886030ed2 0x5c4183805f003a 0x163c0578023141e 0x200c3d180190162)) (q (w 0x1fc41680411c8e 0xd0419740038012 0x9400d405f85de 0xfc66180f70037) (w 0x2bc0118025836a 0xe00480190006 0x263c53180f30665 0x15ec42487b900be))))) (q (q (q (q (w 0x660468099180e 0x78a03fc2850081 0x17f400e408d822e 0x15940068b83136e) (w 0xe00180af0046 0x4441a482a90a19 0x8c02a86b2801b 0x14c301401d8b1e)) (q (w 0x9b406083410766 0x2e45768d6f059a 0x10443d882b0f02 0x145c16689ca80ab) (w 0xcd4158863d002a 0x10410480550456 0x2400e80110d5e 0x4742c780af0046))) (q (q (w 0x39a00ac00300ba 0xb34033805f011a 0x320c42487b91ade 0x26404989b3180e) (w 0x743578041002a 0x5600180af0012 0x19c391805b1add 0x17c3d1801d859a)) (q (w 0x7202ac79f0f12 0x1543c9401d8682 0x1e8430d822b0012 0x17200ac041002a) (w 0x1fdc3038457194e 0x163c157826d0d66 0xb3401188010c36 0x201a02ac0411006)))) (q (q (q (w 0x1a44e487fd008e 0x17435988c3098e 0x2142f28a19173e 0x8c00487f300aa) (w 0x10400a878f015e 0x1ed2001c0030b1e 0x263a00ac2070276 0x20844288019054e)) (q (w 0x18242db40198132 0x104004833680ab 0xd2404a874e80b7 0x16c0378aed067e) (w 0x1e4c3d181250046 0x16e02080030012 0x10202fcb4103d1 0x1bc01140678796))) (q (q (w 0x122c292887680d3 0x18dc1778883089e 0x1be56083f115da 0xabc1d282870065) (w 0xd2c1a082cd1ade 0x474104806f127a 0x242df806700ba 0x10469a805b0006)) (q (w 0x34c29080b48067 0x275408e8ac1000a 0x10465f82c50f9a 0xda002c831105a) (w 0x1f342d187390952 0x34c22787590a32 0x20a4560863705de 0x1e3402a84ee806f)))))) (q (q (q (q (q (w 0x33406b85a3096a 0xac401b89d50f9a 0x13c4138005055e 0x20c402e80bf097e) (w 0x240198821105a 0x640208d3500b6 0x16020805b0012 0x665d780771b01)) (q (w 0x662019cb5f1d2e 0x28fc4e48519041a 0x7cc06f863d074a 0x32fc16680330ed2) (w 0x191c02e80090082 0x172c3b140378046 0x1da420981910bda 0xa1c04a89c90eba))) (q (q (w 0xfbc157833f074a 0x191c01b850d07e2 0x47405f82090046 0x34d402d85bf00ba) (w 0xc00286730082 0xec03b8c0e806f 0xe600488270072 0x1e403b8baf00e5)) (q (w 0x61c28c84570eb2 0xe42658a6d0b62 0x17405f80230c8e 0x2401b8821105a) (w 0x10469a805b0006 0x2d7c4cb4037800a 0x19c011827b0c8e 0xdc04c8c071366)))) (q (q (q (w 0x16c0048041000a 0x28a42c884d4800b 0x2fb4052802b0072 0x8c0f4805f0c8e) (w 0x1044168617017e 0x18c2d540378012 0x143c5f48a2909aa 0x191c5f680a50056)) (q (w 0xae01181e900be 0x62019c6470065 0x219c37985191a1a 0x185c00687690066) (w 0x17408e8041017e 0x16c00180370056 0x15544dc400d800a 0x32fc48584ef0033))) (q (q (w 0x2fb405288270952 0x8c0f4805f008e 0x20b430b848f017e 0x2441880410012) (w 0x17400680050006 0x2fa469d899a8057 0x84287814d1ade 0x24f44bc80a70052)) (q (w 0x7a402f8647067e 0x16fc011806f08d2 0x54015800d000a 0xc004805d00b6) (w 0x3402082370082 0x1a3a002c02b00b6 0xfbc19f83a50a56 0xb34092806907e2))))) (q (q (q (q (w 0x10400487f30a6a 0x3600180051006 0x1b8c11880010069 0xd5414386cb0dba) (w 0xfc41f782af04a2 0x200c166861d197a 0x1fcc3ff87ad0b7e 0x1043fb88070012)) (q (w 0xc3c780410bca 0x1132000c005001a 0x1ff425489f30032 0x8c0f4804717da) (w 0x1fcc0208617024a 0x17400688070012 0x1440180050002 0xe0a180408003))) (q (q (w 0x242000c03d0001 0x44661400588da 0x4006c03f004a 0x1040048d350216) (w 0x66008801a802b 0x6d40048cc30a5a 0x274481401b8002 0x40da8009055a)) (q (w 0x42c00a801b0043 0x3da00dc0411a6a 0x6d40108cc30032 0xf9400a80198002) (w 0x10469a810b0036 0x40068018802b 0x5423480a6801b 0x19bc00cc0011986)))) (q (q (q (w 0x40da809d0002 0x31a00cc0090032 0x8c0008041024a 0x10f200dc0090032) (w 0x42c30b882d0382 0x400a80190082 0x8a000c0090036 0x240008003001a)) (q (w 0x15c1fc80018086 0x287a001c0010402 0xc26b80bf060a 0x10469a805d101e) (w 0x1b2001c03d0002 0x17400080410782 0x200c7238ca8801b 0xb9c4b48aed0f46))) (q (q (w 0x39841b7401581ee 0x22c585800b047a 0x184400a83c1001a 0x4020805d101e) (w 0x1f4107400b8006 0x5600083c1002e 0x1e4c3f98e571055 0x391c29340198eb2)) (q (w 0x164c57688831006 0x57200cc2e70032 0x20411f809f0e3a 0x17400c801b8002) (w 0xc020800b002a 0x14c16c4003807a 0x81413682870626 0x26465e82af07de))))))))) (q (q (q (q (q (q (w 0x10416685bf0002 0x1fcc15b88308017 0xadc40140218002 0x1041f882cd1106) (w 0xa010c0210002 0x402440038086 0x209401680268047 0x20b4413878b0a46)) (q (w 0x17402087930eb2 0x4001803d101e 0x203c731805c804b 0x222013c519007a) (w 0x80402b86650096 0x1a1403880a3004e 0x9e0018001007a 0x1084591811501b1))) (q (q (w 0x199c2f98b0b1a2a 0x401e80410782 0x220c723894c8053 0x17457688030ed2) (w 0x251421384468057 0x22c0028b0b001e 0x1600083c10052 0x9401382e70055)) (q (w 0xc002803d0082 0x3c0118018801f 0x1401e804100ba 0x11431d40038006) (w 0x3e00084130c9e 0x10c001801b01ed 0x327c0238bea8007 0xe00480028033)))) (q (q (q (w 0x6e000803d0d09 0x15ec290800b1061 0x84006893d1232 0x34d402e8001153e) (w 0x2a43fe400d8082 0x319c11e800d023a 0x2dac045800f1646 0xf0454f80051616)) (q (w 0xf400d805d0002 0x25c3078664801b 0x402687db0f92 0x1c41dd800f8006) (w 0x21ba00dc0030002 0x209c5f589a517fe 0x2c401840238162 0x16bc1a08d78804b))) (q (q (w 0x21d40128ca90562 0x20b44d987cb1c8e 0x2dc41040258f46 0x92013c041180e) (w 0x9602080b10002 0x359a014c03d0035 0xb346a5857b0696 0x1040588023004e)) (q (w 0x8c055879c8047 0xa4006805d004a 0x1794628826a8047 0x8c3fe87f71002) (w 0xcca011c00d0082 0x21e43e98883003a 0x47402080471062 0x9c48c8ca8804f))))) (q (q (q (q (w 0x17402080b10032 0x160c2548a7c8033 0x200c40087af0bbe 0x643f987fd100e) (w 0x11a40308075066e 0x3400080410046 0x322006c03d0052 0x208402082710962)) (q (w 0x454f8041180e 0x209c4168825000a 0xd2c0054019801a 0x2a7c08e80210af6) (w 0x1040028d350002 0x1443fe400b80ba 0x6c00280190016 0x24f408e80208017))) (q (q (w 0x6c02e800b1006 0x1e12005c001153e 0x1742908a3f0a9e 0x209c4188825017e) (w 0x104058800d0fe6 0x30a00cc01b0016 0x746a54021859a 0x21e43e98c9f10e6)) (q (w 0x2c46988041059a 0x10400c801b0016 0x1eb40c08040803b 0x7440088070ffe) (w 0x2c02080b10032 0x10400d821b0036 0x21bc032805c8017 0x43d18e1510ce)))) (q (q (q (w 0xf4006801b0016 0x400780708017 0x2c006c0030a7e 0x560028014801f) (w 0xb0c03583450da5 0x321c03f8ca904a6 0x20ac39c861b0456 0x1ed441487f31062)) (q (w 0x9200cc0010082 0xba00dc0410042 0x1e00a8001000e 0x1cd44018df50fed) (w 0x1c5fc801b1002 0x1f3402e80150032 0x3c00580030082 0x32fc15840078a9a))) (q (q (w 0x1043e68739010e 0x20ac30d822b0006 0x1c00b80410fe6 0x200a00ac00b0002) (w 0xd2c64f401981a2 0xcca00dc3f10562 0x6a00ece4301ae 0x7404382cb0162)) (q (w 0x1043e6805d023a 0x3c00080170006 0x6e00a800b000e 0xb2c52b801907e1) (w 0x1eb400187cd0e6a 0x200430d88070ffe 0x5c00a801b0082 0x2c000800f000e)))))) (q (q (q (q (w 0xb2c00680ac800f 0x2c00187cd0e62 0xf402080070f26 0xc0008012800f) (w 0x23c11e8a608017 0xc0088c2d003e 0x20400588d5036a 0x1400083c1000e)) (q (w 0x1f8c2f885bc801b 0x288c0928553082a 0x1cbc0638c0f001a 0xf040028b0b0116) (w 0x4040800b0082 0x209c0038705023a 0x186c000865a801b 0x3e020822b08c6))) (q (q (w 0x3c162828b13cd 0xaf402085210bbe 0x1ed44148827001a 0x31c005892d0e0a) (w 0x552006c0070102 0xc3bd8ceb01b6 0x542007c0010782 0x8f412d808301da)) (q (w 0x2c2c0458c93001e 0xf04002805900f6 0x23540da80030082 0x400380810016) (w 0x340e4834b04fa 0x24b4382809b023a 0x10400380810016 0x1e7414c87a0800b)))) (q (w 0x31c0028793153e 0x4040800b125a 0x600387050136 0x400181b50141) (w 0x10c0038081007a 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h95 h97 h107 h110 h114 h117 h120 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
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
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4044,(R u1 Z8 1),(R u1 Z8 1)⟩,Z824,(R Z1658 u128 128),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨(R Z296 u66 66),(R Z4162 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,(R u98 Z1932 98),(R Z3097 u188 188)⟩,⟨Z455,Z1280,(R u98 Z2151 98),Z3706⟩,⟨Z667,Z1452,(R u63 Z2390 63),Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4067,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),Z1778,Z2865⟩,⟨Z331,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z541,(R u82 Z1325 82),Z2229,Z3849⟩,⟨(R Z722 u110 110),(R u95 Z1487 95),Z2479,Z3975⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,Z962,(R u98 Z1826 98),(R (R Z2934 u59 59) u185 185)⟩,⟨Z372,Z1184,Z2041,(R u63 Z3274 63)⟩,⟨Z607,Z1395,Z2269,Z3908⟩,⟨Z783,(R u126 Z1539 126),Z2600,Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4124,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),Z1880,Z2994⟩,⟨Z403,(R Z1230 u120 120),Z2089,Z3505⟩,⟨Z646,Z1426,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3930⟩,⟨Z805,(R u127 (R u95 Z1599 95) 127),Z2653,(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),Z2753⟩,⟨Z309,(R u18 Z1082 18),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z498,Z1286,(R u98 Z2163 98),Z3765⟩,⟨Z699,(R (R Z1469 u31 31) u157 157),(R u63 Z2398 63),Z3961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,(R u65 Z125 65),(R u65 Z125 65)⟩,Z934,(R (R Z1794 u97 97) u107 107),Z2878⟩,⟨Z336,Z1136,Z2011,(R u63 Z3232 63)⟩,⟨Z555,(R u82 Z1334 82),Z2233,Z3870⟩,⟨(R u95 Z753 95),Z1502,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3981⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4106,(R Z190 u66 66),(R Z190 u66 66)⟩,Z967,(R u98 Z1836 98),Z2948⟩,⟨Z382,Z1189,Z2052,Z3325⟩,⟨Z613,Z1400,(R Z2273 u107 107),Z3915⟩,⟨Z787,(R u126 Z1545 126),(R (R Z2616 u59 59) u179 179),Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),(R u117 Z1892 117),(R u126 Z3003 126)⟩,⟨(R u1 Z420 1),(R Z1234 u120 120),Z2109,Z3602⟩,⟨Z652,Z1430,(R (R Z2328 u111 111) u125 125),(R Z3936 u120 120)⟩,⟨Z812,(R (R Z1627 u31 31) u160 160),Z2670,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),(R u117 Z2789 117)⟩,⟨Z316,(R u82 Z1107 82),Z1964,(R Z3123 u128 128)⟩,⟨Z518,(R u18 Z1297 18),(R (R Z2191 u59 59) u171 171),Z3794⟩,⟨Z705,(R u95 Z1474 95),Z2435,Z3965⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,Z1799,(R Z2884 u184 184)⟩,⟨Z343,(R (R Z1154 u31 31) u151 151),Z2019,(R u63 Z3239 63)⟩,⟨(R Z563 u107 107),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2242,Z3897⟩,⟨(R u95 Z767 95),Z1512,(R Z2513 u53 53),Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4112,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z972 18),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z388,Z1197,(R Z2061 u120 120),Z3488⟩,⟨Z617,Z1404,Z2284,Z3921⟩,⟨Z791,(R u127 (R u95 Z1586 95) 127),Z2624,Z4012⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,Z1037,(R Z1900 u97 97),(R Z3015 u114 114)⟩,⟨(R u65 Z440 65),Z1247,Z2117,Z3635⟩,⟨Z657,Z1437,Z2336,Z3943⟩,⟨Z816,(R (R Z1631 u31 31) u160 160),Z2683,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4061 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),Z1752,(R u63 Z2823 63)⟩,⟨Z320,(R u82 Z1114 82),(R Z1983 u167 167),(R (R Z3149 u53 53) u62 62)⟩,⟨Z525,(R u82 Z1316 82),Z2223,Z3823⟩,⟨Z718,Z1479,(R Z2456 u176 176),(R Z3970 u107 107)⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,Z951,(R u34 Z1810 34),Z2921⟩,⟨Z347,(R u95 Z1169 95),Z2026,(R u63 Z3270 63)⟩,⟨Z593,(R u95 Z1378 95),Z2265,Z3903⟩,⟨Z779,(R u126 Z1533 126),(R u34 (R u18 Z2557 18) 34),Z3993⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4118 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),Z1854,Z2968⟩,⟨Z399,Z1211,Z2065,Z3495⟩,⟨Z628,Z1413,(R Z2299 u173 173),Z3925⟩,⟨Z795,(R u127 (R u95 Z1594 95) 127),(R (R Z2645 u119 119) u123 123),Z4018⟩⟩,⟨⟨⟨Z288,Z4149,Z288,Z288⟩,(R u117 Z1059 117),(R u34 Z1916 34),(R (R Z3092 u59 59) u188 188)⟩,⟨(R u65 Z447 65),Z1265,(R u34 Z2128 34),Z3642⟩,⟨Z663,Z1441,(R Z2354 u62 62),Z3949⟩,⟨Z820,(R u95 Z1637 95),(R u117 Z2732 117),(R Z4039 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,Z827,(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨(R Z298 u66 66),(R Z4163 u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,(R u98 Z1937 98),Z3111⟩,⟨Z486,Z1282,(R u98 Z2152 98),Z3729⟩,⟨Z668,Z1454,(R u63 Z2392 63),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4068 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1779,Z2866⟩,⟨Z332,Z1129,(R (R Z2008 u111 111) u119 119),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z543,(R u82 Z1328 82),Z2230,Z3854⟩,⟨(R Z723 u110 110),(R Z1498 u125 125),(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z185,(R Z4103 u107 107),Z185,Z185⟩,Z963,(R u98 Z1827 98),(R (R Z2935 u59 59) u185 185)⟩,⟨(R Z377 u136 136),Z1185,Z2042,Z3317⟩,⟨Z608,Z1397,(R Z2270 u107 107),Z3909⟩,⟨Z784,Z1540,Z2606,Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),(R u117 Z1881 117),Z2995⟩,⟨Z404,(R Z1231 u120 120),Z2096,Z3517⟩,⟨Z648,Z1427,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3931⟩,⟨Z807,(R u95 Z1600 95),Z2654,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2778 u53 53) u62 62)⟩,⟨Z310,(R u18 Z1083 18),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1288,(R Z2166 u110 110),Z3771⟩,⟨Z700,(R (R Z1470 u31 31) u157 157),(R u63 Z2399 63),Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z935,(R Z1795 u97 97),(R Z2880 u184 184)⟩,⟨Z340,Z1142,Z2013,(R u63 Z3234 63)⟩,⟨(R Z560 u107 107),Z1337,Z2235,Z3872⟩,⟨(R u95 Z756 95),Z1503,(R (R Z2486 u111 111) u128 128),Z3982⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4108,(R Z191 u66 66),(R Z191 u66 66)⟩,Z969,(R u98 Z1837 98),Z2958⟩,⟨Z383,Z1190,Z2055,Z3327⟩,⟨Z614,Z1401,(R Z2274 u107 107),Z3916⟩,⟨Z788,(R u126 Z1546 126),(R (R Z2619 u59 59) u179 179),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1021,Z1893,(R u126 Z3004 126)⟩,⟨(R u1 Z426 1),Z1235,(R (R Z2112 u97 97) u107 107),Z3613⟩,⟨Z653,Z1432,Z2330,Z3937⟩,⟨Z813,(R (R Z1628 u31 31) u160 160),Z2671,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4056,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z866 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2811 63)⟩,⟨Z317,(R u82 Z1108 82),Z1970,(R u63 Z3136 63)⟩,⟨Z519,(R u18 Z1299 18),(R (R Z2193 u59 59) u171 171),Z3799⟩,⟨Z709,(R u95 Z1475 95),Z2448,Z3966⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,Z948,(R u34 Z1800 34),Z2912⟩,⟨Z344,(R (R Z1155 u31 31) u151 151),Z2020,(R u63 Z3244 63)⟩,⟨(R Z564 u107 107),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2247,Z3900⟩,⟨(R Z772 u111 111),Z1514,(R u117 Z2525 117),Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4114 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),(R u98 Z1841 98),(R Z2963 u125 125)⟩,⟨Z391,Z1199,(R Z2062 u120 120),Z3489⟩,⟨Z618,Z1406,Z2293,Z3922⟩,⟨Z792,(R u127 (R u95 Z1588 95) 127),Z2636,Z4013⟩⟩,⟨⟨⟨Z275,Z4139,Z275,Z275⟩,(R Z1048 u53 53),Z1905,Z3071⟩,⟨(R u65 Z441 65),Z1248,(R u34 Z2119 34),Z3637⟩,⟨Z658,Z1438,Z2338,Z3944⟩,⟨Z817,(R u95 Z1633 95),Z2693,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),Z1763,(R u63 Z2824 63)⟩,⟨Z328,(R u82 Z1115 82),(R Z1984 u167 167),(R u126 Z3221 126)⟩,⟨Z529,(R u82 Z1319 82),Z2224,Z3824⟩,⟨(R Z719 u110 110),Z1481,(R Z2458 u176 176),Z3971⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,Z952,(R u34 Z1811 34),Z2930⟩,⟨Z349,(R u95 Z1172 95),Z2028,(R u63 Z3271 63)⟩,⟨Z594,(R u95 Z1379 95),Z2266,Z3904⟩,⟨Z780,(R u126 Z1535 126),(R u34 (R u18 Z2560 18) 34),Z3994⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4120 u107 107) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),Z1867,(R Z2990 u62 62)⟩,⟨Z400,Z1214,Z2067,Z3496⟩,⟨Z631,Z1414,(R Z2300 u173 173),Z3926⟩,⟨Z796,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z4019⟩⟩,⟨⟨⟨Z289,(R Z4154 u120 120),Z289,Z289⟩,(R u117 Z1064 117),(R u34 Z1917 34),(R (R Z3093 u59 59) u188 188)⟩,⟨(R u65 Z449 65),Z1268,(R u34 Z2131 34),Z3661⟩,⟨Z664,Z1442,(R Z2355 u62 62),(R Z3950 u107 107)⟩,⟨Z821,(R u95 Z1638 95),(R u117 Z2733 117),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4047,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z300,Z4165,Z300,Z300⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z3112⟩,⟨Z489,Z1283,(R u98 Z2157 98),Z3745⟩,⟨Z670,Z1456,(R u63 Z2394 63),Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,Z1782,Z2869⟩,⟨Z333,Z1133,(R (R Z2009 u111 111) u119 119),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z544,(R u82 Z1329 82),Z2231,Z3866⟩,⟨Z724,Z1500,(R (R Z2483 u110 110) u111 111),Z3978⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,Z964,(R u98 Z1828 98),(R (R Z2938 u59 59) u185 185)⟩,⟨(R Z378 u136 136),Z1186,Z2044,Z3318⟩,⟨Z609,Z1398,(R Z2271 u107 107),Z3912⟩,⟨Z785,(R u126 Z1541 126),Z2613,Z4000⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),Z1882,(R u126 Z2997 126)⟩,⟨Z405,(R Z1232 u120 120),Z2097,Z3524⟩,⟨Z650,Z1428,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3932⟩,⟨Z808,Z1606,Z2664,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R u126 (R u117 Z2787 117) 126)⟩,⟨Z314,(R u18 Z1094 18),(R Z1955 u110 110),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),Z2172,Z3773⟩,⟨Z702,(R (R Z1471 u31 31) u157 157),(R u63 Z2401 63),Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4075 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,(R (R Z1796 u97 97) u107 107),(R Z2881 u184 184)⟩,⟨Z341,(R (R Z1151 u31 31) u151 151),Z2016,(R u63 Z3235 63)⟩,⟨(R Z561 u107 107),Z1341,Z2239,Z3895⟩,⟨(R u95 Z758 95),Z1506,Z2488,Z3983⟩⟩,⟨⟨⟨Z194,(R Z4110 u120 120),Z194,Z194⟩,Z970,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z384,Z1191,(R Z2058 u120 120),Z3328⟩,⟨Z615,Z1402,Z2276,Z3918⟩,⟨Z789,Z1547,(R (R Z2620 u59 59) u179 179),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,Z1023,(R u117 Z1894 117),Z3007⟩,⟨(R u65 Z434 65),Z1236,(R (R Z2114 u97 97) u107 107),Z3632⟩,⟨Z654,Z1433,Z2331,Z3938⟩,⟨Z814,(R (R Z1629 u31 31) u160 160),Z2681,Z4031⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),Z1746,(R u63 Z2814 63)⟩,⟨Z318,(R u82 Z1109 82),(R Z1979 u167 167),(R u63 Z3137 63)⟩,⟨Z522,(R u18 Z1303 18),(R (R Z2195 u59 59) u171 171),Z3800⟩,⟨Z711,(R u95 Z1476 95),Z2450,Z3967⟩⟩,⟨⟨⟨Z139,(R Z4081 u107 107),Z139,Z139⟩,Z949,(R u34 Z1801 34),Z2918⟩,⟨Z345,(R u95 Z1157 95),Z2021,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191)⟩,⟨Z565,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2261,Z3901⟩,⟨Z777,(R Z1525 u62 62),(R (R Z2538 u97 97) u114 114),Z3987⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4115 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z983 18),Z1850,(R (R Z2964 u123 123) u125 125)⟩,⟨Z392,Z1200,(R Z2063 u120 120),Z3491⟩,⟨Z621,Z1407,(R Z2297 u173 173),Z3923⟩,⟨Z793,(R u127 (R u95 Z1589 95) 127),(R (R Z2641 u119 119) u123 123),Z4014⟩⟩,⟨⟨⟨Z277,(R Z4145 u120 120),Z277,Z277⟩,(R u117 Z1053 117),(R u34 Z1906 34),Z3087⟩,⟨(R u65 Z443 65),Z1251,(R u34 Z2122 34),Z3639⟩,⟨Z659,Z1439,Z2342,Z3945⟩,⟨Z818,(R u95 Z1634 95),(R (R Z2696 u114 114) u120 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),Z1764,(R u63 Z2826 63)⟩,⟨Z329,(R u82 Z1119 82),Z1985,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z531,(R u82 Z1322 82),Z2227,Z3847⟩,⟨(R Z720 u110 110),(R u95 Z1484 95),(R Z2459 u176 176),Z3972⟩⟩,⟨⟨⟨Z175,(R Z4095 u120 120),Z175,Z175⟩,Z953,(R u34 Z1813 34),Z2931⟩,⟨Z352,(R Z1178 u119 119),Z2031,(R u63 Z3272 63)⟩,⟨Z604,(R Z1391 u123 123),Z2267,Z3906⟩,⟨Z781,(R u126 Z1536 126),(R u34 (R u18 Z2561 18) 34),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4121 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z999 82),(R Z1875 u53 53),(R Z2991 u62 62)⟩,⟨Z401,Z1222,Z2076,Z3498⟩,⟨Z634,Z1423,(R Z2302 u173 173),Z3928⟩,⟨Z797,(R u127 (R u95 Z1597 95) 127),Z2647,Z4020⟩⟩,⟨⟨⟨Z293,Z4155,Z293,Z293⟩,(R u117 Z1065 117),(R u34 Z1922 34),(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z450 65),Z1271,(R u34 Z2134 34),Z3665⟩,⟨Z665,Z1446,(R u63 Z2385 63),Z3951⟩,⟨Z822,(R u95 Z1640 95),(R u117 Z2736 117),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨Z308,(R u18 Z1081 18),(R u98 Z1943 98),Z3113⟩,⟨Z497,Z1285,(R u98 Z2158 98),Z3756⟩,⟨Z671,Z1465,(R u63 Z2396 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1791,Z2877⟩,⟨Z335,Z1135,(R (R Z2010 u111 111) u119 119),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z546,(R u82 Z1332 82),Z2232,Z3868⟩,⟨Z729,Z1501,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3979⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,Z966,(R u98 Z1829 98),Z2946⟩,⟨Z380,Z1187,Z2046,Z3324⟩,⟨Z612,Z1399,(R Z2272 u107 107),(R Z3914 u120 120)⟩,⟨Z786,(R u126 Z1542 126),(R (R Z2615 u59 59) u179 179),Z4005⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4129 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1011 82),(R u117 Z1886 117),(R u126 Z2998 126)⟩,⟨Z406,(R Z1233 u120 120),Z2100,Z3559⟩,⟨Z651,Z1429,(R (R Z2327 u110 110) u125 125),Z3934⟩,⟨Z810,Z1617,Z2665,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4054 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R u126 (R u117 Z2788 117) 126)⟩,⟨Z315,(R u82 Z1103 82),Z1958,(R (R Z3122 u123 123) u128 128)⟩,⟨Z512,(R u18 Z1293 18),Z2179,Z3774⟩,⟨Z703,(R (R Z1473 u31 31) u157 157),(R u63 Z2402 63),Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,Z940,(R (R Z1798 u97 97) u107 107),(R Z2883 u184 184)⟩,⟨Z342,(R (R Z1153 u31 31) u151 151),Z2018,(R u63 Z3238 63)⟩,⟨(R Z562 u107 107),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2240,Z3896⟩,⟨(R u95 Z764 95),Z1508,(R Z2511 u53 53),Z3984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4111,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z971 18),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z387,Z1192,(R Z2060 u120 120),Z3357⟩,⟨Z616,Z1403,Z2282,Z3919⟩,⟨Z790,(R u127 (R u95 Z1583 95) 127),Z2623,Z4011⟩⟩,⟨⟨⟨Z249,(R Z4137 u120 120),Z249,Z249⟩,Z1025,(R u117 Z1898 117),(R u126 Z3010 126)⟩,⟨(R u65 Z437 65),Z1239,(R (R Z2116 u97 97) u107 107),Z3633⟩,⟨Z656,Z1436,Z2333,Z3940⟩,⟨Z815,(R (R Z1630 u31 31) u160 160),Z2682,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4059,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z901 82),Z1751,(R u63 Z2815 63)⟩,⟨Z319,(R u82 Z1113 82),(R Z1982 u167 167),(R u63 Z3140 63)⟩,⟨Z524,(R u18 Z1306 18),(R (R Z2196 u59 59) u171 171),Z3813⟩,⟨Z714,Z1478,Z2453,Z3969⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4083,(R Z165 u2 2),(R Z165 u2 2)⟩,Z950,(R u34 Z1802 34),Z2919⟩,⟨Z346,(R u95 Z1166 95),Z2025,(R u63 Z3269 63)⟩,⟨(R Z590 u140 140),(R u95 Z1368 95),Z2262,Z3902⟩,⟨Z778,(R u126 Z1530 126),(R u34 (R u18 Z2551 18) 34),Z3988⟩⟩,⟨⟨⟨(R Z218 u133 133),(R Z4116 u107 107),(R Z218 u133 133),(R Z218 u133 133)⟩,(R u18 Z985 18),Z1852,Z2965⟩,⟨Z395,Z1202,Z2064,Z3493⟩,⟨Z622,Z1412,(R Z2298 u173 173),Z3924⟩,⟨Z794,(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),Z4017⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,(R u117 Z1058 117),(R u34 Z1910 34),Z3091⟩,⟨(R u65 Z446 65),Z1260,(R u34 Z2125 34),Z3641⟩,⟨Z660,Z1440,Z2344,Z3946⟩,⟨Z819,(R u95 Z1635 95),(R (R Z2699 u114 114) u120 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4065,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z907 82),Z1769,(R Z2829 u53 53)⟩,⟨Z330,(R u82 Z1120 82),Z1997,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z539,(R u82 Z1323 82),Z2228,Z3848⟩,⟨(R Z721 u110 110),(R u95 Z1485 95),(R Z2460 u176 176),Z3973⟩⟩,⟨⟨⟨Z177,Z4097,Z177,Z177⟩,Z961,(R u34 Z1814 34),(R (R Z2933 u59 59) u185 185)⟩,⟨Z353,Z1182,Z2039,(R u63 Z3273 63)⟩,⟨Z605,Z1394,Z2268,(R Z3907 u107 107)⟩,⟨Z782,Z1538,Z2594,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4122 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),(R Z1877 u53 53),(R u126 Z2992 126)⟩,⟨Z402,Z1225,Z2077,Z3500⟩,⟨Z645,Z1424,Z2320,(R Z3929 u107 107)⟩,⟨Z804,(R u127 (R u95 Z1598 95) 127),Z2652,Z4022⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4156,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u117 Z1069 117),(R u34 Z1924 34),(R (R Z3096 u59 59) u188 188)⟩,⟨(R u65 Z452 65),Z1277,(R u98 Z2145 98),Z3670⟩,⟨Z666,Z1447,(R u63 Z2388 63),Z3952⟩,⟨Z823,Z1644,(R u117 Z2745 117),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
