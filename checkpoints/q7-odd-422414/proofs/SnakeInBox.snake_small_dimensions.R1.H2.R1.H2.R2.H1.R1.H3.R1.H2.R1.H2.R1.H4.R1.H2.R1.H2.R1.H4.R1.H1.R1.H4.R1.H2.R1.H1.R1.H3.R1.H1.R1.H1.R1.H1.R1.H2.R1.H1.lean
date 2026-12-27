import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2456443 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1135011022027194524) (lf 3449251) (lf 141838208024582)) (node (lf 86321931657363) (lf 16443482325) (lf 3252619) (lf 86321931657363)) (node (lf 6509830173) (lf 68725987057741) (lf 6509830173) (lf 6509830173)) (node (lf 1089973376620322962) (lf 16980484269) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 13356032135) (lf 15638012103) (lf 3244331) (lf 13356032135)) (node (lf 118207768879239) (lf 999917878962176150) (lf 123155772080156) (lf 118207768879239)) (node (lf 1384615) (lf 139103053717661) (lf 1384615) (lf 1384615)) (node (lf 1396146674501828630) (lf 13724918087124272185396) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 13624270987) (lf 14027432139) (lf 3440961) (lf 13624270987)) (node (lf 3959660571) (lf 123709622509721) (lf 123159664394326) (lf 3959660571)) (node (lf 102815948431499) (lf 123710025113761) (lf 102815948431499) (lf 102815948431499)) (node (lf 101717107974297) (lf 206716306915384) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 936836692953890952) (lf 133605361361107) (lf 3440987) (lf 936836692953890952)) (node (lf 981886983751221386) (lf 1558296054712582170) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1466419) (lf 15571108006) (lf 1466419) (lf 1466419)) (node (lf 103366643761306) (lf 139104664527069) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 9799024774) (lf 1679561) (lf 3244303) (lf 9799024774)) (node (lf 117108525703317) (lf 1540279456911474710) (lf 3375485) (lf 117108525703317)) (node (lf 123705863938201) (lf 139103322218715) (lf 123705863938201) (lf 123705863938201)) (node (lf 12685058227) (lf 1666395641519816786) (lf 12685058227) (lf 12685058227))) (node (node (lf 11342651529) (lf 15638143177) (lf 3408183) (lf 11342651529)) (node (lf 819738705199775878) (lf 53332287348821) (lf 119858981978166) (lf 819738705199775878)) (node (lf 1368199) (lf 9298154428528259072156) (lf 1368199) (lf 1368199)) (node (lf 101717107957911) (lf 139104664576213) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 7453250302387237781643) (lf 15906513101) (lf 3178821) (lf 7453250302387237781643)) (node (lf 6107127819) (lf 136904298930389) (lf 6107127819) (lf 6107127819)) (node (lf 1400971) (lf 8302034753247350751392) (lf 1400971) (lf 1400971)) (node (lf 136901614297241) (lf 141303956185305) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1812111379) (lf 133605092909203) (lf 3408225) (lf 1812111379)) (node (lf 8117288054694580748428) (lf 122610245066955) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 100617462112403) (lf 16712016041) (lf 100617462112403) (lf 100617462112403)) (node (lf 4094124085) (lf 1153060609204125884) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 9597689991) (lf 1630279) (lf 3408159) (lf 9597689991)) (node (lf 1677910035) (lf 119311441748167) (lf 85772107743256) (lf 1677910035)) (node (lf 1417385) (lf 139103053766861) (lf 1417385) (lf 1417385)) (node (lf 12416622741) (lf 134706483716307) (lf 12416622741) (lf 12416622741))) (node (node (lf 2885804043) (lf 181424519471114) (lf 3359035) (lf 2885804043)) (node (lf 119309428007061) (lf 66526426882073) (lf 119859250413626) (lf 119309428007061)) (node (lf 15637881001) (lf 14967070935) (lf 15637881001) (lf 15637881001)) (node (lf 101167352037526) (lf 139104933028021) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13758603405) (lf 15101206733) (lf 3162451) (lf 13758603405)) (node (lf 102814874558603) (lf 123709622395033) (lf 102814874558603) (lf 102814874558603)) (node (lf 12684992653) (lf 9445746396616225063072) (lf 12684992653) (lf 12684992653)) (node (lf 1531963) (lf 1153058410180837560) (lf 1531963) (lf 1531963))) (node (node (lf 14161191059) (lf 1089990970819895442) (lf 3539297) (lf 14161191059)) (node (lf 8117414157133615890572) (lf 999920078253867162) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 133602810945683) (lf 15906463915) (lf 133602810945683) (lf 133602810945683)) (node (lf 8389107741) (lf 2097374) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 11208351879) (lf 117661167575174) (lf 3178789) (lf 11208351879)) (node (lf 5838921751) (lf 118211661586583) (lf 100066027552796) (lf 5838921751)) (node (lf 1368103) (lf 123709890928797) (lf 1368103) (lf 1368103)) (node (lf 16443154581) (lf 134156727763122) (lf 16443154581) (lf 16443154581))) (node (node (lf 11476770955) (lf 14698504331) (lf 3522875) (lf 11476770955)) (node (lf 7969822186296669536392) (lf 136903762043093) (lf 1835104) (lf 7969822186296669536392)) (node (lf 19998793738) (lf 193520556769312) (lf 19998793738) (lf 19998793738)) (node (lf 3825655833) (lf 1135043461982617780) (lf 3825655833) (lf 3825655833))) (node (node (lf 1171591) (lf 12470404365078758055954) (lf 3490135) (lf 1171591)) (node (lf 120409073868939) (lf 9150593986187708924056) (lf 120409073868939) (lf 120409073868939)) (node (lf 1392806) (lf 15638225095) (lf 1392806) (lf 1392806)) (node (lf 1414162721943142426) (lf 208915598835772) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 12013756563) (lf 16443416787) (lf 3424627) (lf 12013756563)) (node (lf 157231907782670) (lf 1810525) (lf 157231907782670) (lf 157231907782670)) (node (lf 133603213598867) (lf 15839346858) (lf 133603213598867) (lf 133603213598867)) (node (lf 139100906021021) (lf 141304157634784) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1138823) (lf 499769) (lf 3514795) (lf 1138823)) (node (lf 99516071190675) (lf 16443416725) (lf 3424633) (lf 99516071190675)) (node (lf 270361) (lf 68725987057693) (lf 270361) (lf 270361)) (node (lf 7852171315) (lf 138554371571884) (lf 7852171315) (lf 7852171315))) (node (node (lf 10268778631) (lf 14564335817) (lf 3326251) (lf 10268778631)) (node (lf 118209782161559) (lf 999917878962077846) (lf 138548935098396) (lf 118209782161559)) (node (lf 12282306727) (lf 139103053652125) (lf 12282306727) (lf 12282306727)) (node (lf 1396146674501730326) (lf 139104933028083) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 11476885643) (lf 14832738507) (lf 3506497) (lf 11476885643)) (node (lf 6107144219) (lf 136903762043081) (lf 123159932829786) (lf 6107144219)) (node (lf 12550774955) (lf 141302345474257) (lf 12550774955) (lf 12550774955)) (node (lf 136901614297269) (lf 141303956283625) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 114359947870348) (lf 120410819158163) (lf 3490139) (lf 114359947870348)) (node (lf 121508719730843) (lf 1558295504352788506) (lf 121508719730843) (lf 121508719730843)) (node (lf 63225878470707) (lf 15570878630) (lf 63225878470707) (lf 63225878470707)) (node (lf 846779546229620890) (lf 139104664395965) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1006706695) (lf 1745097) (lf 3490073) (lf 1006706695)) (node (lf 117110136348821) (lf 1540279456911376406) (lf 3391869) (lf 117110136348821)) (node (lf 15100813469) (lf 123709890977949) (lf 15100813469) (lf 15100813469)) (node (lf 12148170901) (lf 1666395641519816754) (lf 12148170901) (lf 12148170901))) (node (node (lf 13490135177) (lf 15638012041) (lf 3424567) (lf 13490135177)) (node (lf 963853893275631750) (lf 53332287348809) (lf 123157516910646) (lf 963853893275631750)) (node (lf 12282290311) (lf 9298167940976408625308) (lf 12282290311) (lf 12282290311)) (node (lf 100617327796375) (lf 139104664576181) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 10537246859) (lf 14027432077) (lf 3342661) (lf 10537246859)) (node (lf 6107389979) (lf 123709622493337) (lf 6107389979) (lf 6107389979)) (node (lf 12684992683) (lf 9445746397716005191840) (lf 12684992683) (lf 12684992683)) (node (lf 136901614280857) (lf 141303956185273) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 3422740499) (lf 133605361344659) (lf 3440993) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 122610245001371) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 133602945179827) (lf 136904835670185) (lf 133602945179827) (lf 133602945179827)) (node (lf 4094124061) (lf 1153060608667254972) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 10134560903) (lf 14430052551) (lf 3440927) (lf 10134560903)) (node (lf 3691192343) (lf 122610110881991) (lf 1245208) (lf 3691192343)) (node (lf 1482921) (lf 121510733389981) (lf 1482921) (lf 1482921)) (node (lf 16443187381) (lf 133605898215603) (lf 16443187381) (lf 16443187381))) (node (node (lf 2885902347) (lf 14698520779) (lf 3391803) (lf 2885902347)) (node (lf 6789122479188201341064) (lf 66526963769429) (lf 138550948364346) (lf 6789122479188201341064)) (node (lf 15637749897) (lf 123160269373654) (lf 15637749897) (lf 15637749897)) (node (lf 100617260679318) (lf 136905641074869) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1171471) (lf 15101206729) (lf 3359063) (lf 1171471)) (node (lf 120407060603019) (lf 136904298930329) (lf 120407060603019) (lf 120407060603019)) (node (lf 15906349229) (lf 1859683) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272303001642) (lf 1121530463204868280) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 10403111059) (lf 6241853525) (lf 3162467) (lf 10403111059)) (node (lf 157232310468630) (lf 999920078253801626) (lf 157232310468630) (lf 157232310468630)) (node (lf 102816619585683) (lf 15235375275) (lf 102816619585683) (lf 102816619585683)) (node (lf 103916399665309) (lf 17249050873) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 13355835527) (lf 5973286983) (lf 3227941) (lf 13355835527)) (node (lf 100615582834835) (lf 122609976533143) (lf 102265050841116) (lf 100615582834835)) (node (lf 19730325510) (lf 139103322218701) (lf 19730325510) (lf 19730325510)) (node (lf 9002857885867424759956) (lf 133605831098546) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13624254603) (lf 119860459298954) (lf 3350935) (lf 13624254603)) (node (lf 7969822190145161576584) (lf 119311441764505) (lf 1982578) (lf 7969822190145161576584)) (node (lf 12550774955) (lf 123710025212121) (lf 12550774955) (lf 12550774955)) (node (lf 8120639543) (lf 2039929) (lf 8120639543) (lf 8120639543))) (node (node (lf 10805698697) (lf 120410953392339) (lf 3539287) (lf 10805698697)) (node (lf 981870491076804746) (lf 1794139) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1392782) (lf 15638225063) (lf 1392782) (lf 1392782)) (node (lf 103916399648939) (lf 1711436585662906428) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14161240211) (lf 14295916693) (lf 3506547) (lf 14161240211)) (node (lf 1318945) (lf 68725987057755) (lf 1318945) (lf 1318945)) (node (lf 837769598330101906) (lf 129757540335786) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139100905971869) (lf 3162371) (lf 139100905971869) (lf 139100905971869))))) (node (node (node (node (lf 1204359) (lf 175925887434784) (lf 3547567) (lf 1204359)) (node (lf 117108257235091) (lf 9003002018649834406036) (lf 3449251) (lf 117108257235091)) (node (lf 794657) (lf 123709890978005) (lf 794657) (lf 794657)) (node (lf 4094074901) (lf 1990771) (lf 4094074901) (lf 4094074901))) (node (node (lf 11342520455) (lf 15638077641) (lf 3326259) (lf 11342520455)) (node (lf 118209782145171) (lf 999917328870719638) (lf 102266795671606) (lf 118209782145171)) (node (lf 12282290311) (lf 9298167940976811344076) (lf 12282290311) (lf 12282290311)) (node (lf 1396146124410372118) (lf 136905641320661) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13624369291) (lf 15906480331) (lf 3522881) (lf 13624369291)) (node (lf 3959644179) (lf 119311441666201) (lf 138553095848026) (lf 3959644179)) (node (lf 12550758539) (lf 141302345474209) (lf 12550758539) (lf 12550758539)) (node (lf 101717107875993) (lf 141303956283609) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 114359947870344) (lf 133605361377491) (lf 3539291) (lf 114359947870344)) (node (lf 121508719730837) (lf 122610379350227) (lf 121508719730837) (lf 121508719730837)) (node (lf 11289920813158069854226) (lf 15168225446) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102816283967642) (lf 1153060609204256988) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 4764852231) (lf 1745101) (lf 3522841) (lf 4764852231)) (node (lf 954862087519248530) (lf 1540278906820018198) (lf 3416479) (lf 954862087519248530)) (node (lf 15100813465) (lf 139103053766869) (lf 15100813465) (lf 15100813465)) (node (lf 16443154611) (lf 1666395641519685682) (lf 16443154611) (lf 16443154611))) (node (node (lf 110512261243017) (lf 8560262142083443769480) (lf 3506487) (lf 110512261243017)) (node (lf 84628054252200188107210772) (lf 66526963769431) (lf 138550679928886) (lf 84628054252200188107210772)) (node (lf 12416524455) (lf 15101321435) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135846) (lf 134706483601589) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 11610988683) (lf 15906611405) (lf 3162443) (lf 11610988683)) (node (lf 102814874558611) (lf 136903762026649) (lf 102814874558611) (lf 102814874558611)) (node (lf 11611234445) (lf 9445746397716005126304) (lf 11611234445) (lf 11611234445)) (node (lf 136901614182553) (lf 1153058410180968664) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 5570453523) (lf 981902380739747986) (lf 3490145) (lf 5570453523)) (node (lf 8117414157133615939724) (lf 999920078253867210) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816485367955) (lf 136355079848104) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389107771) (lf 1139544861982818492) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 13355786375) (lf 118210990497927) (lf 3490079) (lf 13355786375)) (node (lf 5838675991) (lf 119311441649815) (lf 123155503644696) (lf 5838675991)) (node (lf 1482925) (lf 139103053766813) (lf 1482925) (lf 1482925)) (node (lf 12685058197) (lf 134156727894226) (lf 12685058197) (lf 12685058197))) (node (node (lf 5033517067) (lf 120410282221707) (lf 3440955) (lf 5033517067)) (node (lf 7969714099905612644488) (lf 66526963769369) (lf 1753174) (lf 7969714099905612644488)) (node (lf 1044936279962468488) (lf 1585320401323098144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1515577) (lf 1117027414004367540) (lf 1515577) (lf 1515577))) (node (node (lf 148435076464646) (lf 1728595) (lf 3408215) (lf 148435076464646)) (node (lf 120409073885339) (lf 136903761928345) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906218125) (lf 2900067) (lf 15906218125) (lf 15906218125)) (node (lf 1414163272303001626) (lf 1153058409375531192) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 12013723795) (lf 14564368595) (lf 3359091) (lf 12013723795)) (node (lf 157232310468622) (lf 990912328639266970) (lf 157232310468622) (lf 157232310468622)) (node (lf 133603213631667) (lf 15839543498) (lf 133603213631667) (lf 133603213631667)) (node (lf 103916399599773) (lf 17249050849) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 11208417415) (lf 14027399367) (lf 3326245) (lf 11208417415)) (node (lf 118207768879251) (lf 999917878962176198) (lf 1277980) (lf 118207768879251)) (node (lf 12282306727) (lf 123709890863261) (lf 12282306727) (lf 12282306727)) (node (lf 1499191) (lf 2007157) (lf 1499191) (lf 1499191))) (node (node (lf 10403045515) (lf 1679437) (lf 3375425) (lf 10403045515)) (node (lf 7969822190145161560200) (lf 123709622509769) (lf 2031736) (lf 7969822190145161560200)) (node (lf 11611234443) (lf 123710025212113) (lf 11611234443) (lf 11611234443)) (node (lf 66524279136281) (lf 206716307144792) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14026924169) (lf 133605092925651) (lf 3359067) (lf 14026924169)) (node (lf 981886983818403986) (lf 1558296054712647754) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1360014) (lf 15235342503) (lf 1360014) (lf 1360014)) (node (lf 103366643826858) (lf 208915598639164) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14161436819) (lf 14832836821) (lf 3539315) (lf 14161436819)) (node (lf 2214830105) (lf 53332555816989) (lf 2214830105) (lf 2214830105)) (node (lf 1089971177462849682) (lf 15168258218) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 139100905906333) (lf 3227907) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1204363) (lf 178126521466952) (lf 3383707) (lf 1204363)) (node (lf 99516339658901) (lf 1761367) (lf 3187075) (lf 99516339658901)) (node (lf 10805813401) (lf 123709890977997) (lf 10805813401) (lf 10805813401)) (node (lf 12416622771) (lf 64329148424243) (lf 12416622771) (lf 12416622771))) (node (node (lf 13490004103) (lf 14027399305) (lf 3359031) (lf 13490004103)) (node (lf 118209782145159) (lf 1777753) (lf 1490998) (lf 118209782145159)) (node (lf 1499303) (lf 8265136760400524181660) (lf 1499303) (lf 1499303)) (node (lf 101717107957927) (lf 136905641320629) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13624500363) (lf 14832771277) (lf 3547567) (lf 13624500363)) (node (lf 3959644171) (lf 136903762043033) (lf 138553498501216) (lf 3959644171)) (node (lf 1532075) (lf 9445746397716005191888) (lf 1532075) (lf 1532075)) (node (lf 136901614297257) (lf 136905641238745) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 114359947853960) (lf 120410953375891) (lf 3375457) (lf 114359947853960)) (node (lf 6936696433977169445004) (lf 122610379350219) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816619602099) (lf 16712016073) (lf 102816619602099) (lf 102816619602099)) (node (lf 1548349) (lf 1153060609204256956) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2617434119) (lf 14228750536) (lf 3359007) (lf 2617434119)) (node (lf 1237015) (lf 122610110882003) (lf 3383707) (lf 1237015)) (node (lf 2392116) (lf 121510733455517) (lf 2392116) (lf 2392116)) (node (lf 12685090997) (lf 1666395090623021106) (lf 12685090997) (lf 12685090997))) (node (node (lf 900812294652502150) (lf 1663051) (lf 3522871) (lf 900812294652502150)) (node (lf 84628054252200188107210760) (lf 53332287348761) (lf 1523770) (lf 84628054252200188107210760)) (node (lf 15637749927) (lf 15101321431) (lf 15637749927) (lf 15637749927)) (node (lf 101167352135830) (lf 139104933028053) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11611119757) (lf 15906480269) (lf 3342667) (lf 11611119757)) (node (lf 120407060603027) (lf 136904298930377) (lf 120407060603027) (lf 120407060603027)) (node (lf 15906218155) (lf 9445746397715736690848) (lf 15906218155) (lf 15906218155)) (node (lf 1116994424628740264) (lf 1153058410180968632) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 12013707411) (lf 1089988771796639890) (lf 3514795) (lf 12013707411)) (node (lf 8117414155484147122316) (lf 8191345281055680184474) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133603213615283) (lf 15906660523) (lf 133603213615283) (lf 133603213615283)) (node (lf 68723570860061) (lf 2105567) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 10134610055) (lf 14430036103) (lf 3522847) (lf 10134610055)) (node (lf 47832447000599) (lf 122609976631495) (lf 138548666662936) (lf 47832447000599)) (node (lf 12081004712) (lf 139103322218709) (lf 12081004712) (lf 12081004712)) (node (lf 16443220149) (lf 134156727894194) (lf 16443220149) (lf 16443220149))) (node (node (lf 10403029131) (lf 13758980235) (lf 3506491) (lf 10403029131)) (node (lf 7969822190145161576596) (lf 123709622509781) (lf 1785946) (lf 7969822190145161576596)) (node (lf 1400875) (lf 193520556802080) (lf 1400875) (lf 1400875)) (node (lf 3825655861) (lf 1135041812513849524) (lf 3825655861) (lf 3825655861))) (node (node (lf 1171595) (lf 63228026216531) (lf 3424599) (lf 1171595)) (node (lf 120409073868947) (lf 8265118743802991411352) (lf 120409073868947) (lf 120409073868947)) (node (lf 11476983951) (lf 1990883) (lf 11476983951) (lf 11476983951)) (node (lf 1414163272302936090) (lf 2072701) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 14161207443) (lf 14832804051) (lf 3391859) (lf 14161207443)) (node (lf 157232310435854) (lf 999919527894007962) (lf 157232310435854) (lf 157232310435854)) (node (lf 133602945163411) (lf 15839543466) (lf 133602945163411) (lf 133602945163411)) (node (lf 139100906021037) (lf 17249018081) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13355901063) (lf 14564270279) (lf 3162407) (lf 13355901063)) (node (lf 100615582834823) (lf 8191327264458147414166) (lf 119857237147676) (lf 100615582834823)) (node (lf 11342766215) (lf 139103322218653) (lf 11342766215) (lf 11342766215)) (node (lf 1396146674501828646) (lf 68727597867123) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 11476787339) (lf 6241755211) (lf 3408193) (lf 11476787339)) (node (lf 1269787) (lf 136904298930391) (lf 2064508) (lf 1269787)) (node (lf 1417387) (lf 123710025179345) (lf 1417387) (lf 1417387)) (node (lf 8120639513) (lf 206716307144760) (lf 8120639513) (lf 8120639513))) (node (node (lf 87970460827784) (lf 118211795902611) (lf 3391835) (lf 87970460827784)) (node (lf 981886983818403978) (lf 1558296054712647706) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11409866894) (lf 15571108038) (lf 11409866894) (lf 11409866894)) (node (lf 103366643826842) (lf 141304224653533) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7748434236364146507923) (lf 16443449557) (lf 3342709) (lf 7748434236364146507923)) (node (lf 270365) (lf 68725718605853) (lf 270365) (lf 270365)) (node (lf 1089973376486105234) (lf 16980484301) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1135011022429913260) (lf 3350935) (lf 1135011022429913260) (lf 1135011022429913260))))))
set_option maxRecDepth 65536 in
private def p2456443 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a264c2650539 0x123c20744cb8446 0x3cc266c43d081f 0x134606580f2899f) (w 0x120a222c4050889 0xefc22084d3890a 0x11061ab835e877f 0x11aa26ac2c5041d)) (q (w 0x119a241c483090a 0x123c21844d7881e 0x1366097836c8863 0xce226dc2410995) (w 0x114c082840708ce 0x105e202841689bb 0x6c226fc14702bd 0x772270c09f024a))) (q (q (w 0x28415144e382ea 0x139e06580f489cb 0x67a274c1790011 0x61c0bd44eb8376) (w 0x13be218843c89db 0xd2c1a6827509b5 0x136e19682f305e2 0x11a2278c12706c1)) (q (w 0x1222234c48b091a 0x11bc23644f3880e 0x1006200842a88db 0x10ae245848d087d) (w 0x10ca21fc48f08b9 0x13de20884f5891a 0xc5e18d8317041d 0x56218dc2bb09a9)))) (q (q (q (w 0x1c06e44d5824e 0x123c21340dd81be 0x752213c43d01bf 0x100c21644f982c2) (w 0x13f620a81a309f7 0x104c22bc48508ad 0x114e247845289ff 0x692247c4010825)) (q (w 0x56a280c41509f6 0x49c0d9413d827a 0xc46188820e8a07 0x1052245c48d0915) (w 0x112410344038806 0x43c1ff841c882b 0x10761fa83f087ff 0xde2224c14702b1))) (q (q (w 0x13d42144505828e 0x14261ab83768a0f 0x117a285c12702b9 0x49c1b1450d891a) (w 0x1446093815e8a1f 0x144e0f681eb0945 0xa820c5c18b0119 0xde228ac2bb04be)) (q (w 0xbfc2614517808a 0xde217fc4a1098e 0x11e228cc14b02a6 0x17a23cc435090a) (w 0x73a01cc039007e 0x8120e7c111022a 0x12160f883db0856 0x146e23b848d0851))))) (q (q (q (q (w 0x8b223ac4f308e9 0x63c0ef44f38262 0x13bc0ea451d830e 0x121c1fd451f840a) (w 0xfee08780010832 0x69223bc48d08ed 0x101421c45218a36 0x10e60dd84bc880b)) (q (w 0x148e021804506f9 0x149601f804106f9 0xc42293c14702b5 0x52c0ad430d861a) (w 0x14a60b181d48623 0x1132228c48708a1 0xe7c25f444d890e 0x14ae13282f6873f))) (q (q (w 0x83a296c307041d 0xaf4107452f84fa 0x8741074531856e 0x14ce1a382a30482) (w 0xeda29ac2cf041d 0x14de1e683d50326 0x1152182c3050a59 0xf72219c433091a)) (q (w 0x862203c4070912 0x9941504539843e 0x14f618d84e48a77 0xbc429fc2810729) (w 0x4c41e8454184c2 0x90c1784543879a 0x254079454585ee 0x6be0b481ae8a8f)))) (q (q (q (w 0xd8a246c48d0821 0xe522a4c225043a 0x13dc0eb454b86ae 0x68424780f68a9b) (w 0x1546085834a8a9f 0xb7616e840708b9 0x83a203c48d08bd 0x14d222ec2d10596)) (q (w 0x65c0ee42c98592 0x135c19c445f831a 0x135e06080f2891b 0x14d6107825b0475) (w 0x19c0318011005d 0x154e1bf83748023 0x68227dc4fb08b1 0x155e0798555891e))) (q (q (w 0x156614484ff01ed 0x122246c48d01e5 0x112c10340498096 0x112e2378458840f) (w 0xa82217c447085d 0xfc222cc29d003e 0xfcc1f8455b87f2 0xfdc15f83468abb)) (q (w 0x158604c80f28abf 0xf5216ec22f05b9 0x158e1b48361025a 0xda42b2c12306c1) (w 0xe9c0b583968acf 0xd84010821882d7 0xd922b5c35f0ad3 0xf9226cc35f09b2)))))) (q (q (q (q (q (w 0xbb22b6c3f30746 0xb822b7c233060e 0x6341dc42e18196 0xef22b8c3950736) (w 0x11bc23143bd8906 0x120e04c81a088c7 0xddc1ba80470475 0x62e037818a8ae7)) (q (w 0x157a295c3310a55 0x27428a455f865e 0x15d618c85508a2b 0x43a000c3fd0001) (w 0x106c08743fd8832 0x102e237840a821f 0x11ca206c4470819 0x121c20f4419890e))) (q (q (w 0x624080008837 0x108a087c481021d 0x10ec212441f8876 0x109602185168847) (w 0x10ee136807d072d 0x15820a5c14b0401 0x9dc29f42018186 0xe5c13c839a888f)) (q (w 0x944085834c84f3 0x9541cc446f863a 0x10ae21583da8733 0xdf4239c14f0705) (w 0x121e00c80088903 0xed228bc4770711 0x6c152453f832e 0xf9429f83ea8aef)))) (q (q (q (w 0xc84191820e8a7f 0xa7403b82708643 0x84c1af45798546 0x139610b84e48af7) (w 0xdd22bec3570ae1 0x9741ca457f86ae 0x84c1b145818752 0xe2403682588b07)) (q (w 0x8841b0406d8716 0x90c2b9425986ca 0xa8a2c2c3570afe 0x6240be4587842e) (w 0x8122c4c1e503c2 0x5bc1cb43bf877e 0x3440f0416f8756 0xbcc03d826e8b17))) (q (q (w 0xc1c119856f04df 0xe0a183c32d041a 0x16361be83750286 0x15e610582130af1) (w 0x163e189830f041d 0xdd41be824d08e5 0x43c210813888e7 0x108610a82a2821f)) (q (w 0x6cc0d8818702fd 0xb0c15c820e8b23 0xb0e1b3857a8573 0x15ee1af821f0ad5) (w 0xb3616a82cd041d 0x132e13e82470995 0xfaa137c26f05d9 0x8122c9c3810a32))))) (q (q (q (q (w 0x33c178459583da 0x154e11985528b2f 0x5f22ccc33107e1 0x166e0ee81e100f2) (w 0xfaa2cec197076d 0x2ea2cfc38103fa 0x7c29c45a18052 0x1696135839a8b47)) (q (w 0xbb22d3c09301e5 0x83a2d4c24d048a 0x5d40ef4247848e 0x10ee21d83948b57) (w 0x8c22d6c3570585 0xbca226c415089a 0xdfc29f45af8b1e 0x8a426c453f841e))) (q (q (w 0x16ce042807e8b63 0xe522dac09901ed 0x5e40f245b7874a 0x16e6135859682f3) (w 0xd7a2ddc27504e1 0xef419c45b18b62 0xda40e683d4877b 0x16fe12b82888b7b)) (q (w 0x15622e0c4e903bd 0x14fa2acc09504ae 0xf4229fc3f5062e 0xec41f445c38762) (w 0x171e1bf83e48b8b 0x11522e4c0930a9d 0xd5c26c45178a2e 0x7403b800889b3)))) (q (q (q (w 0xfbc16082a280ef 0x17360a381e48b97 0x57a2e7c35706f9 0x1746094836506e6) (w 0x174e18e8319041d 0x17560f0818903c9 0x175e13f82750729 0x7822ecc05902b9)) (q (w 0xd5c2eb45db828e 0x14b613e852c8bbb 0xbb6179807b05d9 0x5722efc12106c1) (w 0x91411d45e1803a 0x12022f1c37d06ee 0x562240c57f06ae 0x1e40ee45e58242))) (q (q (w 0xc3417845e783c2 0xe2428d81a2861b 0xf341ea839d036a 0xa7403b82a28a37) (w 0x83c13e82f0853b 0x17ae08c815c8bd3 0x222ddc5bb0545 0x9dc12345ed80ea)) (q (w 0x5ea123c2f705e6 0xbde1cd8395031a 0xe6a2f7c2650735 0x17c61328395031a) (w 0x9942f8817b0735 0x17ce0a285888be3 0x56a2f4c5450bd1 0x49c0d845f58292))))))) (q (q (q (q (q (q (w 0x58c0f284ae8bef 0x58c1c645f982c2 0x17ee0b1819e871b 0x17f611482210545) (w 0xe0a1f1c3e30b39 0x6c1b2459d82a6 0x84c2f445ff8032 0xa8a2f4c2a50542)) (q (w 0x76c0bd46018426 0xf9c121818906f6 0xfc21bdc37f07ca 0xb941f4460385d2) (w 0x180c1be81db07e2 0x8a421d83cf09da 0x1f41bd820f0572 0xfcc1d18397072a))) (q (q (w 0x7dc1f341db8bae 0x13b40c381170702 0x76c1f983d10a86 0xe8c1cb839500fa) (w 0xddc122837c83b7 0xb9604c8288848b 0xdee25780c10939 0x5721f3c3030669)) (q (w 0x24301c5ff0252 0x10ec174837d0292 0xe5403e83f1051e 0x56a147c5d7072e) (w 0x78402280090bfe 0x50c1bb815306fa 0x13b42a18187022e 0xa3c1cb807d07a2)))) (q (q (q (w 0x2642a7428f872a 0xddc2ce81e089db 0xf42434543848a 0x179c243c15b02b2) (w 0x96410c454f83c2 0x18161ab83648b3b 0x772303c35706c1 0x4b40ac4609831e)) (q (w 0x18360fb859a8c17 0xdda13bc27704d9 0x184609f860f8702 0x128a304c1870c11) (w 0x6ca309c2fb05fa 0xc0c2624615824a 0x12ea24fc613093e 0x51c2f1439f873e))) (q (q (w 0xe661ce8398898b 0x182a17fc49f05fd 0x1164054449f828e 0x47c2ec40a98542) (w 0x944129820e823f 0x17b400b85e08c27 0x185e06982f28bc3 0x11c1ba46198472)) (q (w 0x53c0ac461b86ee 0x187e01580b48c3b 0x1102310c0d505e1 0xd82311c229043e) (w 0xcc42f4462586d2 0x864002826c8c4f 0x18ae1e581b08c53 0x12d2316c22506d9))))) (q (q (q (q (w 0x6b2157c493055e 0x11d41ec462f831a 0x18c601f815888eb 0x6c40d6807502fd) (w 0x18c6318815c82ff 0x169a319c12f02b9 0x107c22740fd81fa 0x113e0a3845e883f)) (q (w 0xd3a22fc30b09b5 0xaf429644db8a62 0xf8e14083e28a5b 0x1852264c3310991) (w 0xcb42b745a7814e 0x17ce00385f28adf 0x152299c32f0a65 0x15da000c0010812))) (q (q (w 0x4942c84055802e 0x15de00f83628813 0x15a622083570ad1 0x18561b0825906d9) (w 0xe0a31ac1270359 0xd9231bc377048a 0x16fc260459d8b3a 0xcb417944c18986)) (q (w 0x18e618e85308987 0x36a0b3c167022d 0x36e2f381e1008a 0x59a31dc1470a9d) (w 0x18f60f281e103ea 0xa84152821f0a5d 0xf601e85108a5f 0x6600c80170361)))) (q (q (q (w 0x137a31fc12502bd 0x640ae46418a4a 0xe641ed4019824a 0x35c243439985be) (w 0x19160b181a08c87 0x45a1c5c4750715 0x191e304860b8c16 0x19260e181c7022d)) (q (w 0x192e0e2811d0361 0x12da2f3c13b0bcd 0x5a40d6464d8662 0x193e1d183ce82d3) (w 0x194608c813702b1 0x17a619882650bd1 0x194e11082290991 0x88e10e82230991))) (q (q (w 0x3f20d1c0990345 0x26428044c98182 0x195e2f682a08cab 0x812307c1430c1d) (w 0xe0a32cc1b90206 0x284004424f849e 0x95c1c6465b813a 0xe84211847e871b)) (q (w 0x45a0b2c18302ca 0xa820c1c1cb039a 0x134c1e043a180ea 0x18dc0a9854e8847) (w 0xdf223fc14706ee 0xe140bf465d8472 0x3e007811a8cbf 0x46e1b086330c29)))))) (q (q (q (q (q (w 0x17dc0d6801b0bd9 0x185409886330c62 0x13c6278812706ca 0x17d2330c259041d) (w 0x15c09e45f58a4a 0x198e2ff859c827b 0x1892332c2d307a1 0x199e1ab86258242)) (q (w 0xd421ecc48907b1 0x184a244c2a705f2 0x19a61a7834b0632 0x9b2335c0bf05e9) (w 0xe62336c39b04f2 0x5721ccc48b0a1a 0x11b419b466f80a6 0x3e2338c1d5086e))) (q (q (w 0xd3a339c1d709ee 0xc0c33846758c26 0xbc2338c1ef0182 0xb2c3094677865a) (w 0xfa2165c34b069a 0xc7416446798746 0x76a1a6c34d069e 0x1f40bd41db86ae)) (q (w 0xd5c1d4866082f7 0xbec06583988753 0x180e301859c8733 0xe622cec3570b39) (w 0x17821ccc0cb09f2 0x13e62fb81ad0c62 0x4c42b245e1824e 0xea61bf83a88acb)))) (q (q (q (w 0x19860c4818f0359 0x5fa0bbc1770b49 0x15d4309417f823a 0x1696164834a8aeb) (w 0x812165c10d0595 0x5142c5467b8376 0x77c0a581e48b17 0x54c0a781e08297)) (q (w 0x17ae02985ea83bf 0x155604c85550ac1 0x9121edc2fb07b5 0x8a416b467d86ae) (w 0x8a61e883cf04fa 0xfbc1d881cb07a1 0x1a0611c83788cff 0xdda0c5c2830315))) (q (q (w 0x39a0efc1df0286 0x5360fa81e1029a 0x3a20c6c18d022d 0x224074468380a2) (w 0x33c004430f861e 0x7142d0468581a6 0x1a1e02580608b43 0x1a26098812d06c1)) (q (w 0x1274345c1f3022d 0x10e621c84a68d1b 0xe3a347c0890179 0x3a2348c16304ae) (w 0xe5a0a8c1ff02a2 0xdda0bdc39502f6 0x95417a469382a6 0x7600e80b48d2b))))) (q (q (q (q (w 0x65e0c48197072d 0xfa21cbc10109ad 0xad425e46978452 0x8441b142b58926) (w 0x193632684b48d33 0x13fe2df84ff09a1 0x2216cc20d05b1 0x5fa34dc0a5014e)) (q (w 0xa5429c417f8226 0x26c0d74295803e 0x8cc239826e8137 0x89c01741af841a) (w 0x93a017c05f00c6 0xfcc327422782aa 0x9be1f98678849f 0xd3229cc3f70cc9))) (q (q (w 0x404338434d87ee 0x15400d85ba8203 0x53e0a781168b77 0x18520b9c1730011) (w 0x1d4055464f824e 0x199609f815a8157 0x7bc338c0c103a9 0x6cc03e859083df)) (q (w 0xab415084b48cf3 0x52432e469d854e 0x10c00384868cbb 0xce4211846a8d3f) (w 0x11ae18a82f08847 0x1e603c807b0735 0x124a192c4470649 0x142dd46a18206)))) (q (q (q (w 0x1a8e13d80b48b77 0x14a22b2c56502fd 0x11e41c746a588f2 0x9942b744798a52) (w 0x15be15b853f0a62 0x23214fc215053d 0x1a9e05a80bb0322 0x1aa600d80170545)) (q (w 0x12e2355c0cb05bd 0x40c24a46ad820a 0x12460818490892b 0xd5c12684470651) (w 0x101c17043298b0a 0x24c26742e189ce 0x93419244cf8cb2 0xb72192c58506ae))) (q (q (w 0x111c2b8847304aa 0x12dc0f682f906ae 0xca42e9832485bb 0xe6216ec2dd0b5a) (w 0xd641ca439989ea 0xb7425f4359879a 0x111e07f849085bb 0x436129810d069d)) (q (w 0x1282248c2150a79 0xe6a250c10501fe 0x14f615082f700ea 0x2d227ec4fd01e5) (w 0xfc22d6c081013a 0xf7e16e858507be 0xd5c1268581064d 0xcbc25c43278b0a)))))))) (q (q (q (q (q (q (q (w 0xfc2357c3df0cb3 0x1082358c3f5065e 0x1aac25b40a7814e 0x95419b8467087e) (w 0xbe42c283e10a96 0x1ab216ec2dd0d5e 0xb741ef8421865e 0xf7e07f84a285bb)) (q (w 0x17021d0c3a10151 0x7d4346443f8b16 0x170609485d88947 0x10c2ecc0cd0011) (w 0xd92271c4e30b56 0x10fa2d5c2170252 0x176221fc58b0bb2 0x51400445d981a2))) (q (q (w 0x169c27180e303ca 0xb74257417582ea 0x8140f3854e85bb 0x11641c984c489c7) (w 0x51c21f858b03ba 0xe8401680bc83bb 0x45c32381750726 0x7d42a1817903ca)) (q (w 0x77407181f301ca 0xfc4298820f068a 0xca41978319063a 0x90c282402d828e) (w 0xb419240e3849a 0x1ac4193402d85ba 0x41424a40e5805a 0x5e60fc863a82eb)))) (q (q (q (w 0xb601680e505ba 0x15e2072c39f0979 0x220eec5d30c72 0x2960d985a7014a) (w 0x6cc0da81610a3d 0x18fa0fcc1270bee 0x13b42534243802e 0x36c1be42dd896a)) (q (w 0x5c2dd40db828e 0xc9602580e8863b 0x17820eec30b03b9 0xf42193c205036a) (w 0x562194c1c30c5e 0x5540774345827e 0x2b403480f281df 0x132c03340698122))) (q (q (w 0x54c0784091816a 0x68a0a9c383044e 0x5620aac4130802 0xd92113c1450356) (w 0x162c06d4393824e 0x155206dc32d098a 0xfa21cfc1630182 0x1a941c643a1831e)) (q (w 0x80420382e2871b 0x1410c42018186 0x125618f8550887f 0x13b61ba82410ae5) (w 0x133a28fc60907a1 0x47427c44cf8206 0x170410c411d838e 0x82c098812d06c6))))) (q (q (q (q (w 0x1740ae412d865e 0x1a3c24e405d826a 0x4d608180ff0926 0x176096812100b9) (w 0x17409784f90871 0x21405e4543825a 0x134c1e082b10926 0x14c25385b50826)) (q (w 0x5742e084f90012 0x4cc09a85430c62 0xd04096805d025e 0xcbc25e84b5067e) (w 0x12bc0a384e280bb 0x13f406f80cb087a 0x129c21c80990346 0x1642042c119024e))) (q (q (w 0x49c2878549087e 0x12d40478099094e 0x15ac10e835e825b 0x86400d84de826b) (w 0x1a3219fc35d043a 0x176404480eb029a 0x3fc3098493093a 0xd8c09480850206)) (q (w 0x12d419684b7067e 0x18b409a8341067a 0x58c290414d865e 0x143c08c84a70d22) (w 0x129a19ec4bb06c6 0x11542c884770d22 0x8641468005003e 0xcf4108835d043a)))) (q (q (q (w 0x95c0a684af025a 0x4d41a983570976 0x12d419684b70c5a 0x174309412d865e) (w 0x4fc08b405d825a 0x129c21c81a2825b 0x129a0a6c119024e 0x86608c81270346)) (q (w 0xac615880950511 0x65c19ec121022d 0x36c02086410622 0xcb41ab85cf0bc6) (w 0x128c24e40db828e 0x51c2a7808501fe 0xcb425b84490242 0x1222042c32f096a))) (q (q (w 0x3cc2df86ab01f6 0x32c201844b08c6 0x198c0af419784ae 0xe3c08c813706a6) (w 0x10dc23d81a503b2 0x95c0b18197085a 0xcb425b80cb07de 0x57e19784b50132)) (q (w 0x1854331863306c1 0xcbc0a684b48623 0xa2424486aa829b 0x76409b85e2867f) (w 0xe6c17b8161000e 0x3cc07d833f04aa 0x100c225846309ea 0xc440a6842d0852)))))) (q (q (q (q (q (w 0x2640af84bb06ae 0xcbc25a83ef094e 0x21425780cb00ba 0x182a0a6c32d096e) (w 0xf942c9866106de 0xb8c17c822f07d2 0x4b20afc0cb0d56 0x124c28881c50382)) (q (w 0x115c07c82b100a6 0x57c2328461082e 0xe7407281610c6a 0x65c23d8389071e) (w 0x49c06584bd07de 0xd5c25d825706a6 0xcb425b832f096a 0x65e1a2811682bf))) (q (q (w 0x6cc2498187038a 0x57c04780950bee 0x12bc0a681270622 0xcbc25a805d010a) (w 0x8c420f813880bb 0x1aac1718035047e 0x11ec202846303b2 0xd6065838f08fa)) (q (w 0x21631a83450c91 0x5840428163094d 0x12ec12b8353006a 0x17425b8603096a) (w 0x21619784af065a 0x9cc10d823f0899 0x1aac17181d90062 0x13d407c82e5051a)))) (q (q (q (w 0x10a4201844b08c6 0x2640b181a5085a 0x21408c8127094e 0x12ec12b84af0196) (w 0xcb425b832f096a 0x21613784be8063 0x4e6102859503ce 0x151c25381c90925)) (q (w 0xc7c24e414d8ac2 0x165409c81eb097e 0x534207843d040a 0x18742844139836a) (w 0x10040d18119027e 0x14c332414d8826 0x129c04c814d01f2 0x4e408184930392))) (q (q (w 0x32c02e832f096a 0x6d419684b7095e 0x40c09c40f98062 0x12d407c81830926) (w 0x12bc065805d065e 0x3e6018832d096e 0x4e626785e1094d 0xf620a6c1370cf9)) (q (w 0x7b40a681d70862 0xe8c1d284bf041e 0x12dc25780cb073a 0x1741b38031065a) (w 0x79c0f68084829b 0x14e419d84930272 0x1741f7814d07a2 0xcb425b84af0196))))) (q (q (q (q (w 0x4e2042c0f90062 0xb4c25f849303da 0x3e404283d5049e 0xfbc25780cb0062) (w 0xc602e832d096e 0x124a042c1030a8d 0xa9c16985bf012a 0xd4c08c851a81f3)) (q (w 0x4e61f7835f06c6 0xe2408c835306c1 0x115421784770346 0x4e4108828d08b6) (w 0xf34253839d0132 0x6d41f782d30392 0xcbc25a84bb04ae 0xeda09cc32d096e))) (q (q (w 0x1a2410581170c1e 0x1a620a6c1930ad6 0x10bc225828d0432 0xd4c1c4847d08f6) (w 0x12ec0da839d029a 0x2fc042414d896a 0x11dc1c781610b9a 0x116c22a8353082e)) (q (w 0x5341e680f90af6 0x95c09c8493012a 0xcb425b83ef0976 0xc402e832f096a) (w 0x21406d8030810b 0x95c28b80f8810b 0x4e62b484ba81f3 0x15ec1ce835301f2)))) (q (q (q (w 0x2141ea83cf059e 0x12d419684b707de 0xb22042c05d065e 0xfbc1e8833b0b8e) (w 0x5360a3824481f3 0xec408b836b041e 0x3e630780f9075e 0x57e018814706ed)) (q (w 0x77a0a6c14d0061 0x16341c1823b0a46 0xcb407c815f029a 0x17602e8031010a) (w 0x2141ad84490061 0x51c304405d80ba 0x53607f849c81f3 0x127411780ff0401))) (q (q (w 0x129c2cd81f50a32 0x36c25d825709aa 0x12dc07c81170286 0xc419784b5065a) (w 0xc6042805d0262 0xd9c12c81a707a9 0x4fc349405d87de 0x36e06180fc810b)) (q (w 0x3e60d885a307a9 0x19a07ec35b02b1 0x19a0afc02301f6 0x179408b418380a2) (w 0x75e03e817c8367 0xb2c18b82d10219 0xdfc1198504821b 0x8060a385e483bf))))))) (q (q (q (q (q (q (w 0x1a2a10cc0d505e9 0xaac103421b83ea 0x6141fd42078552 0x2bc03480ad0016) (w 0xd5c2f1400b81ee 0x2b615e856e80d3 0x7ba005c00b0409 0x58c26480af89ee)) (q (w 0xa2c27d8644830b 0x109c2ca4097812e 0x41c30f41ef8c8a 0x8fe02985268463) (w 0x1722086c3f50219 0x2da127c1b90206 0x39a02dc0b900b6 0x640b9426f819a))) (q (q (w 0x42c2d240198352 0x5ce1fb85d308de 0x620d4c0d10c79 0x1340174019844e) (w 0x1664016402f8006 0xfdc33a404d87de 0x9ce0938602844f 0xf6a057c0af09ad)) (q (w 0x122c0ea86ab070e 0x32c20884f50a1a 0x6c2145c2fb09ce 0x45430640198032) (w 0xac609482588363 0xc3200cc0190359 0x1282167c20b04b6 0x41426342d188d6)))) (q (q (q (w 0x26e0e0809a85c7 0x170a172c3f50929 0x82424842f587e6 0xbe088802e861b) (w 0x136a0d7c553035d 0xcc41674317865e 0x2b615f80ac859f 0x149a15fc3a506b1)) (q (w 0x17d4004433b8a4a 0xd5c13485ab067f 0xcec26243418a96 0x240a486368677) (w 0xeb41d5857d04d2 0xd661ab85ab022a 0xb7e16f840701e9 0x15c410683830ae5))) (q (q (w 0x4fc08b82690cce 0x16ac19880690012 0x1a61ab85f506ae 0x1bc04980b90925) (w 0xbdc0f381370ce6 0x142402984a70736 0xa6c149829707d6 0x18cc09985e10196)) (q (w 0x1a2425783650752 0x45c19d81210bbe 0x1341f780690c22 0xd041ab8331096e) (w 0x1341d38358809b 0xdc078404d8682 0x3aa01bc0e101ba 0x32c257406982a2))))) (q (q (q (q (w 0x28c32540b9896e 0x38613f83b881bb 0x142a0a8c1bb0b29 0xc6c2d6427f80a6) (w 0xa5e17d84be8527 0x12ca14dc09d00fd 0xbee289849b03e2 0x12da01bc03701d5)) (q (w 0xfbc1a84297852e 0xdd40a7837c8677 0x69427d828c829f 0xd460b085028683) (w 0x70404d84e10011 0xb241fb83d48137 0xd5c2b1814e8383 0xe9c0b5828e8593))) (q (q (w 0x74c019810e86b3 0x94c0b9403383aa 0x204137410f869a 0xc5c298857482e7) (w 0x72429c426f88de 0x2ec0c880b4862f 0xd360f5849c8323 0x1e21b2c1930741)) (q (w 0xa7412c436b86ae 0xd5c02682130c46 0x9e42eb8656853b 0x83a1b7c25d009a) (w 0x165a1bec5dd0c46 0x98e1f782630b1e 0x108a00ec0230039 0x13342684387837e)))) (q (q (q (w 0x1420443a18b2a 0x436018810c8747 0x12d2010c02102b9 0xab421143a788b2) (w 0x164094811a8753 0xdb208dc00900b3 0xe9a115c22b0266 0xe9e1f782a7055a)) (q (w 0x2da010c6a90041 0x1ec038814b0a3a 0x1fc041814a816f 0x27c1d1407f816e) (w 0x27e01883f08107 0x2de1ee8469066d 0x52e1f883c50a95 0x9ba19bc09309a1))) (q (q (w 0xecc142426f8216 0xe8e1f785c4850b 0x3ba0c3c1870a05 0x58431a43af8506) (w 0xede13880a88763 0x8441e0c6050975 0xf362f784ba878b 0x19da1ccc3990975)) (q (w 0xe6c25d43cf8612 0xb432983048737 0xf6e2c284ba87b3 0x16d210fc21f06c5) (w 0xb42b643dd8a02 0x87e1b3821e87cb 0x2f21f5c2b905e9 0x2f6115836d0262)))))) (q (q (q (q (q (w 0x129c25781850939 0x7520c2c4bf0926 0x152a0eac0cb03da 0xca115c57d075a) (w 0x122019c163036e 0x142425d404980ae 0xd661ab8358875b 0x12ea1fdc50703b1)) (q (w 0x5c425d426584ca 0xeae1d584ba82e3 0x12ea1cac3950975 0xe141da435786ae) (w 0x101e27484ba876b 0x5f21c8c3910975 0xe14138417d870a 0x97612e84ba84e3))) (q (q (w 0x12ea130c2610975 0x9a425d426b84d6 0x6061c2818084d3 0x12ea1d2c3a50975) (w 0xe1429b44098a56 0x10fe2a084ba883f 0x12ea225c57d0975 0x110425d444d8b02)) (q (w 0x9e613c84ba8883 0x15e222ac57f0975 0x10ec25d4459870a 0xc1e1c283068877) (w 0x12ea230c3850a7d 0x16e425d446389b2 0x11a62f884ba88cb 0x12ea235c3850b21)))) (q (q (q (w 0x120425d428f851e 0x11ee1c285f288df 0x12ea1f1c38507c5 0x88c25d42f785ee) (w 0x11f62f484ba8447 0x12ea0b7c16f0975 0x19b425d416b82d6 0x76e0ed84ba8903)) (q (w 0x166a244c5cf0975 0x5ec25d448b870a 0x12462a584ba82f7 0x5fa0d7c385035d) (w 0x5dc25d417f870a 0xc761c2831c82ef 0x159224ac3850cf1 0x1e425d449b870a))) (q (q (w 0xb601684ba80f3 0x392251c53d0975 0x181c25d40e5870a 0x13261c285888967) (w 0x6c215fc2bf0975 0x16dc25d41b1870a 0xb2616484ba899f 0x12ea026c04d0975)) (q (w 0xdac25d429d853a 0xdf61be84ba86d7 0x12ea041c3850105 0x14ec25d436f86de) (w 0x75e1c281d689a7 0x7720a5c14b0975 0x167425d41dd870a 0xe161c283b689b3))))) (q (q (q (q (w 0x12ea1dbc3d90975 0x8ac25d43d987ca 0xd661ac84ba8457 0x6b219dc33b0691) (w 0x4540898193031a 0x6b610482d88327 0x19a2165c0310595 0xd5c23f42d98216)) (q (w 0xf9605f86948693 0x67a1dfc1bb077d 0xb42007c1a1001e 0x1c41cd419f879e) (w 0xa0c0cc818b011a 0x1e403a847c811b 0x65a03cc469079a 0x65e0e2818b824e))) (q (q (w 0x107a0ccc2af0971 0x18820d0c20b06ce 0xea20e2c32d0616 0x11407442838376) (w 0x41c192403b8076 0xabe26e8288808b 0xee07d803b0941 0x18ea168c2710059)) (q (w 0x183c0d943258436 0xd5c1a4814702de 0xd261fa809e82df 0x19c21d4c35709e1) (w 0x14d417841eb83d6 0x19bc07b43cd8466 0x126c32743cf882e 0xd460478350883f)))) (q (q (q (w 0xdb4104823b08dd 0x4bc1fb83f50bea 0xfc41ab83c10882 0x824237412f8062) (w 0x7041c0844a88d3 0xeb409181a7031a 0xd5c122820f04b2 0xc41f08346834f)) (q (w 0x69c17b847f07ea 0x10ec003848104da 0x87411082130476 0xdf424483ad041e) (w 0x69e0978357048a 0x4e204fc3f7013d 0x7061c1811106da 0x82c12283ad04ba))) (q (q (w 0x87604f8357034e 0x18540d5847f05ed 0x704088804d0542 0x9141be83ad0706) (w 0xd5c0d382790416 0x8ea0d3c21d013e 0x91424481a7000e 0x18a20d3c34906ae)) (q (w 0xf1c09c41ab8522 0x6ac1ca844b0abe 0x4e61a4812f06ae 0x4e41fb8031068d) (w 0x6ae13480088273 0x4e42258629042e 0x13b42b983db0412 0x11c1a4812f06ae))))))))) (q (q (q (q (q (q (q (q (w 0x15ca023c1a708aa 0x11e1ab8047041a 0xdc41a4820d08dd 0xcfa0e0c1a7008e) (w 0x112c314821704d2 0x83c12682490272 0x11c1a4812f06ae 0xd24234412f8382)) (q (w 0x4bc0d3804706e2 0x4be1bd8560808f 0x135c03582a902c9 0x4041f38303090a) (w 0x12b425284ab0932 0x110c207846d025e 0xbec0a68205087a 0x134199406b896a))) (q (q (w 0x4be1d9820e8203 0xf7209cc25f0b65 0xd140ad811900a6 0x15340794165827e) (w 0x134018833281e7 0x48c07c8362834f 0x3e61b483ef038e 0x158a091c1ed016d)) (q (w 0x154c1be41c186ae 0x82e1ab804d09a6 0x134107837d0c01 0xa842c381aa843b) (w 0xf2414741ab809a 0xf040958463078e 0x161c10b829d0882 0xe1ab804d0006)))) (q (q (q (w 0x12f210bc13f0679 0x2cc07d84b9077a 0x4fc08b81330262 0x1bc1ce82170966) (w 0x9a41cd849102e2 0x6ac00481ad054e 0xdfc22a823707b2 0x82c10e8047048a)) (q (w 0x4c60018357089a 0x1c134836f0895 0x974150413386ae 0x5c6026837d043a) (w 0xc09981490011 0x4ce1ab8171048a 0xd5c0b881490489 0x6ac134814a82e3))) (q (q (w 0x13409981710012 0x1242001c1310006 0x1aa098c22b0756 0x6d4037837701de) (w 0x101c004813f010a 0xd9c158818d07aa 0xbac1d2820f0736 0x197411982e705d2)) (q (w 0x76c1ab82c9051e 0x5fa035c04d07de 0x197a037c113032e 0x8fc2da40ef82d2) (w 0x4ce2fe85828227 0x50e0fa81430915 0x7ba0a5c37302b1 0x5a60dc80930206))))) (q (q (q (q (w 0x7aa0b8c09d0a5d 0x6820c6c39709ee 0x13342da419787de 0x27415041a18cf6) (w 0x6b6134829a8357 0x9ba105c03105c9 0xb4413b4217865e 0x77619781dc843b)) (q (w 0x128a0a1c1150285 0xfcc34b404d809a 0x8ae0e485e08443 0xcea11bc26505e1) (w 0xb041ef85d30c26 0x82407d8103092e 0x22104c2e3041a 0x224038820f042a))) (q (q (w 0x5428a8008841b 0x83411880b5041e 0xcbc171420d8542 0xb6410685ca8477) (w 0x3ec1ef8105098e 0x8ec08184970636 0x65c09741038412 0xfbc16681cb07a2)) (q (w 0x6c09283c0825f 0x5c092846a8037 0x49422480050036 0xbda00bc12502ba) (w 0x7f4078401b86ae 0x5243404125809e 0x58c05284a6832f 0xcbc198810102c2)))) (q (q (q (w 0xe8c19183ea8413 0x7b425741fb83f6 0x83605b81e70c76 0x36c25781790939) (w 0x11c420b8493066e 0xa9c16384a7066a 0x184206dc331096e 0xda408b813f01fa)) (q (w 0x12fc06d82f507aa 0x36e2f0820d07de 0x129c2498209049d 0x5240ae84af00a6) (w 0x7342f28121093e 0x155a07ec0db038e 0x124c0b180938126 0x18ec25780cb094e))) (q (q (w 0x6d40e1818f0396 0x5e407e811682f3 0xcc408080db096e 0xb8425740fd865e) (w 0xe041bc822f0362 0x13540ad8053097e 0xcbc08080fd027e 0x2da07ec331096e)) (q (w 0x17ea0d8c63b03ce 0x6c425784e7091e 0x56c08c8053094e 0x12dc09f815909aa) (w 0x14c0f6828a8363 0x48424f815d095e 0x5e407e81b1022e 0x40406d81b5096e)))))) (q (q (q (q (q (w 0x76206dc32f0662 0x139c20884f50412 0x4dc0a4815d00a6 0x12bc06585e50242) (w 0x7ea07ec331096e 0xfbc14b849d06ca 0x12dc17e82f90662 0x51c07e41498662)) (q (w 0x36c0a481170bca 0xa5c2cf849c81fb 0xbe407e84b705fa 0x12e419883ef01b6) (w 0x6f404940db865e 0x3f60c385f68127 0xe1a049c1630125 0x52625e8493056a))) (q (q (w 0x4b626a80fd0259 0x19640a480a301ba 0x32c25b40dd81b6 0x14a4277867a8293) (w 0x13ac32881d882f3 0x17ea0c3c42d086e 0x56c08c813707f6 0x100c07a805302ba)) (q (w 0x58c25e8439030e 0x40406e8149094e 0x37606d832f0662 0x12bc201823f01e9) (w 0x79c33d40f581ba 0x12bc06d84bd0c76 0x36e07a844301ba 0x193406183250939)))) (q (q (q (w 0x29207ac201050e 0x49c09d814502ce 0x3d406d84a709aa 0x29606e84af0402) (w 0x36e05080230321 0x22052c4210149 0x91c18e80dd80ae 0x14402f80670482)) (q (w 0xa405282c50636 0x1a9c35182a081eb 0x84c1074101814a 0x194125805e8293) (w 0x1284186858e80cb 0x172a0b3c0a502ea 0x111c1a782150142 0x59c185852d060a))) (q (q (w 0x14c20b3c0fb014a 0xb0422381878306 0x64607d81670676 0x644008c0250021) (w 0xaf4298844700a2 0x59c07d833b0582 0x3ec0c1831a804b 0x940ba80230942)) (q (w 0x45c10a84f282cf 0x646028804f041e 0x2d405d808900ce 0x284011816701b6) (w 0x3ec01281750942 0x9c3548060804b 0x57c0ba833b0ba6 0xeda033c0fb014a))))) (q (q (q (q (w 0x854013822d070a 0xcec18c85d3014e 0x1407d80a502ea 0x2240c84025804a) (w 0x8c06d80bb016a 0x3ec03380250142 0x2840118100804b 0x1407d8025088e)) (q (w 0x12840118182804b 0x9407d82c10636 0x5d40c38024804f 0x44013844701f6) (w 0x111c15e853100a2 0x3ec012802702ea 0x184c15b82a28023 0x54009802302ea))) (q (q (w 0x172a009c011014a 0x1a8416080a10042 0x87414f4015814a 0x541a5830b0ba6) (w 0x2d400280a50112 0x3ec35082c10142 0x28416081010026 0x4c00280fb0d42)) (q (w 0xc34032820e800b 0x28405a80890d52 0x29425081750026 0x45a00ac00501f6) (w 0x3c40c78021823e 0x128407d80b1024a 0xfe418d824b0996 0x5d400a82c70022)))) (q (q (q (w 0x7f40104025800a 0x3ec059808707f2 0x16c2010c1750942 0x841f683b50722) (w 0xa4401280b3010e 0x284250801301f6 0xfe418d82490996 0x5416380110576)) (q (w 0x192008c00502ea 0x3ec052801100aa 0x5d400a831b0026 0x1605283f1000a) (w 0x29413380cf05dd 0x4430b80088023 0x462508005014a 0x2407d80390091))) (q (q (w 0x5d401584a1000a 0x2406980110b1e 0x8c2009c4a1000a 0x274040858f0636) (w 0x5d400883130026 0x67c08140118942 0x1c04e8267019e 0x4e2508175014a)) (q (w 0x56107802b00bd 0xec02082350112 0xb8c00483150096 0x5d400280fb0026) (w 0x52009c0110942 0x12c0208235061e 0x56250817501f6 0xc4c2c7802b0525))))))) (q (q (q (q (q (q (w 0x3ac0c480688043 0x204133829b0042 0x1407d80150012 0x1a141eb84a102ea) (w 0x1425080110026 0x186400280088023 0x53400880a50616 0x111c16081aa8027)) (q (w 0x19da00ac267014a 0x99c00a830b019e 0x3a2008c0110026 0x2a413d8153084a) (w 0x111c00380fb014a 0x5602185108027 0x3a40ca802f03fd 0x12c07d801501da))) (q (q (w 0x12c0098057088e 0x184c223820b0632 0x112009c2510a62 0x184c18c80890d3e) (w 0x1a82009c14d0026 0x4c00486130a2a 0x4e3568005014a 0x1a0a00ac0a50549)) (q (w 0x1454150820f00f6 0x86052809d0102 0x8c2012c5d30d59 0xb043564027858a) (w 0x3ec01380250042 0x960a68081013a 0xcec01681dd0299 0x1ab4009801101f6)))) (q (q (q (w 0x1401280dc8023 0x1284004804b00c6 0x3ec01280110582 0x463508013000a) (w 0xac11180410d0d 0x15140b8858f0012 0x35413282370812 0x5d400280fb014a)) (q (w 0x6b2009c0110942 0x2420380cd0102 0x12840ba8011000a 0x940688048804b) (w 0x39a013c4a10022 0x92017c08703e6 0x17a01dc011028a 0xb407640498052))) (q (q (w 0x104024811703ea 0x12c017803b004e 0x3ec009802501a2 0x4e25081750022) (w 0x5040d4817d03c5 0x7d40b9800901a2 0x3ec08a8111009e 0x12840ba8011000a)) (q (w 0x3ec07a40258026 0x1c00981750942 0x44012811701a2 0x132400940278942) (w 0x4425080d1000e 0x4c05185a08027 0x3ec0ba8025022e 0x1284068802f004e))))) (q (q (q (q (w 0xe407d801102ea 0x34401781170052 0x12840ba801101f6 0xa40484013804a) (w 0x20401780e9022e 0x4c00480cd013a 0x5d4008800501f6 0x4e2009c0250942)) (q (w 0xa4107811702da 0x33404e80810462 0x144004831b0526 0x128401280130096) (w 0x4400280fb02ea 0x1fc01585d28027 0x1f4038833b016a 0x1454150861300f6))) (q (q (w 0x43400880fb013a 0x1400482c1014a 0x184a002c6a10026 0x9619d80e904f6) (w 0x9418583190439 0xcec0448612804b 0xfc2644027808a 0x174c0158061005a)) (q (w 0xa8405180270686 0x12c10b8025038a 0x4407d80a501a2 0x4c1608005000e) (w 0xce2002c14d0d42 0x692003c301040e 0xfbc0e0401182c6 0xc405281988027)))) (q (q (q (w 0x51c227851e804b 0xe1c25e402787de 0xa60ba84b9004a 0xae05283570621) (w 0xa2016c1190789 0x29419940298062 0xa60148492805f 0x4a01cc05d041d)) (q (w 0x2941b483570af6 0x3f405586348027 0x11c419c84c08077 0x9409383cf08b6) (w 0x29425a8095014a 0x2a01fc1a70062 0x10340dc85470192 0x116c2528445082e))) (q (q (w 0x10604a85bf09fe 0x102c201843d0015 0x155c21680df018e 0x12c40dc81630c8a) (w 0x69c04a80410952 0x9405284b5007e 0x12dc11f85588017 0x29425a800b004a)) (q (w 0x19ac079400b834e 0x12bc09b837303da 0xb5c1c9824304ea 0x8a411084bf043e) (w 0x198419482950076 0x49c07e81c30326 0x294196802907de 0x31400680008077)))))) (q (q (q (q (q (w 0x6e42aa8097018e 0x129c2578163049e 0x9401d8001896a 0x29425a80950016) (w 0x29407c818a801b 0xa4012800d0002 0x13342714001814a 0x135425381b90226)) (q (w 0x40528147096a 0xa41f783588003 0xe4035400d8002 0xba41be84cf0736) (w 0x4c1ab814f0466 0xa4012c32d0776 0x5d4000800b001a 0xca000c4930062))) (q (q (w 0x36322800b8406 0xa60938449095d 0x49c00086310135 0x40e8806f0316) (w 0xa625380290067 0x29425a82830979 0x12ba014c4b90052 0x40e481270032)) (q (w 0x190c2fc81648033 0x12d40138147022e 0x41f785bd014a 0x95410c4027894e) (w 0x119c1f38289093a 0x104c20784bf08ae 0x44c0ef80e30466 0x9c15384a7059a)))) (q (q (q (w 0x26405284b50002 0x6425a84af094e 0xd541c54019814a 0xe740f684150832) (w 0x4bc1e884bf047a 0x41f781cb0cfe 0x59408b402782c6 0x12d404c80270073)) (q (w 0xfbc2de8163014a 0xa9c15482ab0002 0xaba013c0a5096a 0xc4c01dc48d07ca) (w 0x433f812f0466 0x2640b1818d093a 0xe401380a5096a 0x29425a809902c6))) (q (q (w 0xe600083ef0b7a 0x163c01382330075 0x58c0c6849d05aa 0xe416684b50132) (w 0x129c00080a50666 0x29419980190066 0x3200cc4b90052 0x62006c42f080a)) (q (w 0x26400840198d5a 0x9e2da85eb0023 0xe3200cc0310031 0xe64208402983da) (w 0x9ac08d403383da 0x641ab81310cba 0x641f78359005e 0xe6c03a805a8073))))) (q (q (q (q (w 0x184404680e10012 0x1641748665039e 0x45c139817b0cba 0x640528357029e) (w 0x9401c802f0002 0x601780190072 0x294090811f09b1 0xee2000c0010032)) (q (w 0xddc17582e7075e 0x9cc0bd80850c22 0x2941ab814f027e 0xe401781170032) (w 0x6401240018002 0x6000802f0072 0x409080190055 0x600c80010026))) (q (q (w 0x5ba009c099094d 0x16d2000c0010032 0xc4000401982aa 0x9604781f88003) (w 0xae05184950d39 0xe840ea81b50761 0xbe268841109ea 0xba018c1ed02f1)) (q (w 0x9606581ed004a 0x23c04c80030969 0x129c0a884be805f 0xad201cc4af097a) (w 0xae00084bd0056 0x15c0da869b0bed 0x12f4015850b0846 0xd4427f403b824e)))) (q (q (q (w 0x12d412b82ad006a 0x12f420f83530076 0xd625784b70972 0x84138827b006d) (w 0x408382a108b2 0xa9c04784590642 0x79c1a684b5097e 0xc421185570926)) (q (w 0x58c04981790506 0x32c25e84a70872 0x12e40008035095e 0x107425f4021896e) (w 0x401084af004a 0xb041fa834a806b 0x12fc25a831f0212 0xc42aa834d0926))) (q (q (w 0x10e40b181790126 0x12bc06584bd094e 0x12dc0008021006a 0x11d2018c6ad0043) (w 0x39425f838903da 0x1a8420f810d06a6 0x1425a8257095e 0xd625b80310042)) (q (w 0x4340728029097d 0x12d425780cb0d42 0xd425384b7000a 0xf02010c0210062) (w 0x13427e82990232 0xa9c1ab802f0006 0x10e41418423096a 0x2e425e84b9094e)))))))) (q (q (q (q (q (q (w 0x8402380210752 0xa614184b48007 0xc01080470d59 0x18641e685ae8007) (w 0x20c24940218002 0x6d40df80ef0012 0xab401584b48063 0x18c4018402b897a)) (q (w 0x12f4093802b0846 0xc5434280208057 0x23c24e85870266 0x17ec32281eb0232) (w 0x40b180df0862 0xbc41d386848043 0xe3c1ce825507d2 0x3c214847700da))) (q (q (w 0x106420d845106aa 0x7a41a683fd062a 0x8421e867b03ce 0x108c25a82a70566) (w 0x129c21c81630506 0xc16d84bd0056 0x156a007c001095e 0x3e25c800f0002)) (q (w 0x1e401440218752 0x12f425c8021094e 0x3e001800f06ae 0xc9a010c09903dd) (w 0xbec07284bf0856 0xc17c830b0612 0x24021803c8053 0xa426182ed002e)))) (q (q (q (w 0x5e0008003001e 0x5c20f81270295 0x8e403b8548802f 0xbcc33b853308c2) (w 0xfd40568347059e 0x5e425340298002 0xc2424e82fb0182 0x124a015c0030616)) (q (w 0xc625381090126 0xc4253834d02f1 0x2b4014834b017e 0xefa014c00107ea) (w 0x129c07284bf03da 0x3c257802b0052 0xa600b84bd0006 0x127405f810b08bd))) (q (q (w 0x10e40b1839f0aaa 0x12d425783f5094e 0xc00780170052 0x10e401084be8057) (w 0x12d4257802b094e 0xea400bc0170052 0x9841b5801a8043 0x6e0008357087e)) (q (w 0x83c1a382250269 0xc241fa855306fa 0xa32014c00106ae 0x37c22981a3005a) (w 0x129c21c8039087a 0x6c014844b04aa 0x8403c84b50026 0xc007801706ae))))) (q (q (q (q (w 0x2d2009c6ad001f 0x24011801d0aee 0x184c0448263017a 0x1174165833b04a6) (w 0x1a84000830b0c32 0xc1c07f849d01f6 0x4c001800f000a 0x119430c811a800b)) (q (w 0x3fc009849d0616 0x141ab8003001e 0x2fc07940038002 0x41f84005826e) (w 0x4e000855c801f 0xafa00bc47305e5 0x7c107862b04c2 0x4ac25983c104b2))) (q (q (w 0x8cc11c837d0012 0x159c0bb816b029e 0x71c0bf401d86ae 0xbdc1b582f0803f) (w 0x96c0a440218002 0x8e00082a10546 0x5a014c0470971 0x99c0d540178002)) (q (w 0x4272402b8002 0xc600082f2805b 0x151201ac00105e1 0x42d440378002) (w 0xee00082ec8073 0x89a01ec001035d 0x4087403f8002 0x2dc1ff80068003)))) (q (q (q (w 0x100c2008026800f 0x120a013c437086a 0xa020c205084e 0x98c0c240438026) (w 0x83c01180090cb6 0x8e16182b90b56 0x8440e984330519 0x17fc2e8825503ce)) (q (w 0x60400482850336 0xf2c10782630116 0xd2022c3670786 0x241a080cf04aa) (w 0xd7c08c81290422 0xf24022404786c2 0xc007819d008e 0x74a022c163026e))) (q (q (w 0x4421484f503da 0x1142c782590232 0x4dc04c80af093a 0x10c2578163097e) (w 0x6740078023096a 0x45c35680430006 0xe0c1ba861b0c4a 0x4602180030c6e)) (q (w 0xec29185ab0011 0x8cc01e801708e6 0x22008c0430022 0x124c011c02b005a) (w 0x65c25f84af02d2 0xc15c80430706 0x9c00580408077 0x12bc0f68163020a)))))) (q (q (q (q (q (w 0x12d402184b9097e 0x8a013c03b0017 0x12bc0b48493058e 0x2c0218003097e) (w 0x7b423c400b832e 0x2fc25f84af02c6 0xe412682550062 0x441a980430016)) (q (w 0x1a005c0270466 0xa5c091400788e2 0x10c25784b9097e 0x2e00586ad0023) (w 0xac016813d0011 0x12fc0b48493058e 0xc021800b095e 0x26400680068017))) (q (q (w 0x58c0f68041036e 0x12e425f800b096a 0x1ab40088043095e 0x5a003c003013e) (w 0x161198245000a 0x9ac01082f9016d 0x1410782b10012 0x197425c84bf03da)) (q (w 0xbc25783570036 0x674003800303b6 0x12fc01984d0800b 0x76c0028029096e) (w 0x12bc017819d0006 0x1ab4001809f000e 0x129c002c003013e 0x23c13f80f6800f)))) (q (q (q (w 0xc9c21e840f025a 0x12fc25781ed003e 0x2e0218003000e 0x12bc012801d096d) (w 0x1c00783f9097e 0xc04f80430016 0xb2c140803e800f 0x422382d3062e)) (q (w 0x8ac0ba400187ee 0xc0028007094e 0x129c00180fb0002 0x51c000c005000e) (w 0x1606c80008007 0x2003c0d70001 0x334000400b81a2 0x460f08000801b))) (q (q (w 0x200bc1e50001 0x7dc000401b8276 0x7e0fa8000803b 0x2010c47b0001) (w 0x179c0004023898a 0x9e3218000804b 0x2014c5db0001 0x86c000402b8b9a)) (q (w 0xbe2938000805b 0x2018c4c90001 0x1754000403388fe 0xee0b780008073) (w 0x201ec1130001 0x148c01140018286 0x2c00680088047 0x45c0e184f88017))))) (q (q (q (q (w 0x6e08e801b02ae 0x7608b801d0049 0x360a6800d090d 0xc401c85e50039) (w 0x684253401d8006 0x5641ae8015096a 0x79c0178053097a 0x1d401c81d70052)) (q (w 0xc00e80330062 0x7c0a6401d8056 0xc0088039022e 0xec00185e5003a) (w 0x660dd8018803b 0x9600180270039 0x121c039807b0029 0xc011815906ba))) (q (q (w 0x129a011c025003a 0x12d402984bd0032 0x8c0ac8119005e 0x3400e40198006) (w 0x562006c0190006 0x3600681270006 0x9f41e981b505b9 0xb41a2832b06b6)) (q (w 0xf8c01985e5022e 0x14c01a80370c4e 0xfdc03a816103ae 0xc400b801102b6) (w 0x34009800f0072 0x7c00840178006 0x195401e4011822e 0x95c06182de8033)))) (q (q (q (w 0x4200cc0190952 0x12d2008c0030bca 0x4641ae80150032 0x127402982ff02b2) (w 0x5840eb85ed07ee 0xac007802f0042 0xc00680130066 0xc01c8011002e)) (q (w 0x1c00280088023 0x12e40f880b6800b 0xfdc24e82ff097e 0x140058013001e) (w 0x562002c00d0022 0x40d940078252 0x1400783f70942 0xe40068003000e))) (w 0x2c0a640018006 0xc00380050002 0x6c0ac40018076 0x34000812702ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456443 : (runProg 5 (evenMask 217) (s2456443,get4 s2456443 0) p2456443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h79 h95 h97 h103 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u24 Z2863 24) 55) 56)
  have u52 := (R u56 (R u55 (R u24 Z2866 24) 55) 56)
  have u40 := (R u56 (R u55 (R u24 Z2869 24) 55) 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have u72 := (R (R (R Z3906 u8 8) u39 39) u103 103)
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u87 := (R (R (R Z4022 u23 23) u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u115 := (R (R (R Z4108 u39 39) u51 51) u103 103)
  have u117 := (R (R (R Z4109 u39 39) u53 53) u103 103)
  have good : Claims4 f s2456443 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1552 u96 96),Z3333,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z486,(R u98 Z2160 98),Z3854,Z486⟩,⟨(R u15 Z781 15),Z2343,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R Z1287 u81 81),(R u117 Z2788 117),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1828 98),Z3521,(R u65 Z130 65)⟩,⟨Z547,(R Z2219 u123 123),Z3952,Z547⟩,⟨(R u115 (R u87 Z950 87) 115),Z2374,(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2989 u50 50),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1932 98),Z3616,(R u65 Z233 65)⟩,⟨(R u15 Z621 15),Z2256,Z4115,(R u15 Z621 15)⟩,⟨Z1057,Z2470,Z1057,Z1057⟩,⟨Z1423,(R (R (R Z3096 u52 52) u59 59) u64 64),Z1423,Z1423⟩⟩,⟨⟨(R u72 Z401 72),Z2096,Z3737,(R u72 Z401 72)⟩,⟨(R Z670 u79 79),(R (R Z2300 u47 47) u61 61),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1235,(R (R (R u115 Z2642 115) u119 119) u123 123),Z1235,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z3220,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1735 98),Z3385,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z498,(R (R Z2193 u47 47) u59 59),Z3873,Z498⟩,⟨Z816,Z2358,Z816,Z816⟩,⟨(R u82 Z1319 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u72 Z184 72),(R u98 Z1839 98),Z3574,(R u72 Z184 72)⟩,⟨(R Z559 u79 79),Z2224,Z4040,(R Z559 u79 79)⟩,⟨(R u115 (R u87 Z962 87) 115),Z2380,(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,⟨Z1370,Z2997,Z1370,Z1370⟩⟩,⟨⟨Z244,(R u98 Z1943 98),Z3632,Z244⟩,⟨(R u15 Z633 15),Z2261,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z2483,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1430,Z3114,Z1430,Z1430⟩⟩,⟨⟨(R u1 Z411 1),Z2106,Z3759,(R u1 Z411 1)⟩,⟨Z719,Z2313,Z719,Z719⟩,⟨Z1264,(R u115 Z2682 115),Z1264,Z1264⟩,⟨(R u32 Z1501 32),(R Z3226 u125 125),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1746,Z3462,(R u65 Z115 65)⟩,⟨(R u15 Z513 15),Z2198,Z3918,(R u15 Z513 15)⟩,⟨(R u82 Z906 82),Z2363,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1328 82),Z2946,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1875 u33 33) u39 39) u53 53),Z3589,(R u1 Z206 1)⟩,⟨Z607,Z2233,Z4055,Z607⟩,⟨(R u82 Z1011 82),(R u127 Z2420 127),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3004,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u72 Z288 72),(R u72 Z2052 72),Z3697,(R u72 Z288 72)⟩,⟨Z652,Z2267,Z652,Z652⟩,⟨(R u82 Z1119 82),Z2487,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1447,(R Z3120 u123 123),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z441 65),(R Z2115 u97 97),Z3764,(R u65 Z441 65)⟩,⟨Z723,(R Z2325 u125 125),Z723,Z723⟩,⟨Z1271,(R u117 Z2736 117),Z1271,Z1271⟩,⟨(R u32 Z1516 32),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1794 u97 97) u103 103),Z3488,(R u65 Z126 65)⟩,⟨(R u15 Z531 15),Z2211,Z3944,(R u15 Z531 15)⟩,⟨Z917,Z2368,Z917,Z917⟩,⟨(R u82 Z1334 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u117 Z1898 117),Z3596,(R u65 Z226 65)⟩,⟨Z615,Z2252,(R (R Z4105 u39 39) u103 103),Z615⟩,⟨(R (R (R (R Z1046 u17 17) u22 22) u23 23) u53 53),(R (R (R Z2460 u40 40) u47 47) u64 64),(R (R (R (R Z1046 u17 17) u22 22) u23 23) u53 53),(R (R (R (R Z1046 u17 17) u22 22) u23 23) u53 53)⟩,⟨(R u32 Z1400 32),(R Z3017 u114 114),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z2086 u33 33),Z3722,(R u87 (R u72 Z332 72) 87)⟩,⟨Z664,Z2275,Z664,Z664⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u115 Z2623 115),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z3199 u54 54) u61 61) u64 64),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),Z3837,(R u65 Z449 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2329,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1280,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1280,Z1280⟩,⟨Z1536,(R (R Z3316 u96 96) u120 120),Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 (R u24 Z1617 24) 32),Z3337,(R u65 Z24 65)⟩,⟨Z488,(R u98 Z2163 98),Z3860,Z488⟩,⟨(R u32 (R u15 Z783 15) 32),Z2345,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1297 18),(R (R Z2805 u114 114) u120 120),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u72 Z172 72),(R u98 Z1836 98),Z3525,(R u72 Z172 72)⟩,⟨Z548,(R Z2221 u123 123),Z3960,Z548⟩,⟨(R u115 Z952 115),Z2375,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2992,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1936 98),Z3618,(R u65 Z237 65)⟩,⟨(R u15 Z622 15),Z2257,Z4124,(R u15 Z622 15)⟩,⟨(R u117 Z1058 117),Z2475,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1424,Z3108,Z1424,Z1424⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z2097,Z3739,(R (R u72 Z403 72) u88 88)⟩,⟨Z707,(R (R Z2302 u47 47) u61 61),Z707,Z707⟩,⟨Z1248,(R (R (R u115 Z2645 115) u119 119) u123 123),Z1248,Z1248⟩,⟨(R Z1498 u125 125),Z3222,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u98 Z1736 98),Z3437,(R u1 Z89 1)⟩,⟨Z504,(R (R Z2195 u47 47) u59 59),Z3874,Z504⟩,⟨(R u72 Z818 72),Z2359,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u82 Z1322 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u72 Z185 72),(R u98 Z1841 98),Z3575,(R u72 Z185 72)⟩,⟨(R Z560 u79 79),Z2228,Z4041,(R Z560 u79 79)⟩,⟨(R u115 Z963 115),Z2381,(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1381,Z2998,Z1381,Z1381⟩⟩,⟨⟨(R u72 Z275 72),(R u98 Z1944 98),Z3641,(R u72 Z275 72)⟩,⟨(R u15 Z634 15),Z2262,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u82 Z1107 82),Z2484,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1436,Z3115,Z1436,Z1436⟩⟩,⟨⟨(R u1 Z420 1),Z2109,Z3760,(R u1 Z420 1)⟩,⟨Z720,Z2317,Z720,Z720⟩,⟨Z1265,Z2693,Z1265,Z1265⟩,⟨(R u32 Z1503 32),(R Z3227 u125 125),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u115 Z1780 115),Z3463,(R u65 Z116 65)⟩,⟨(R u15 Z518 15),Z2201,(R (R Z3928 u39 39) u103 103),(R u15 Z518 15)⟩,⟨(R u82 Z907 82),Z2364,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),Z2958,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u117 Z1886 117),Z3591,(R u1 Z211 1)⟩,⟨Z612,Z2235,Z4064,Z612⟩,⟨(R u82 Z1012 82),(R (R Z2430 u79 79) u103 103),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3007,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u72 Z2055 72),Z3716,Z300⟩,⟨Z653,Z2268,Z653,Z653⟩,⟨(R u82 Z1120 82),Z2488,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3121 u123 123),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z2128 34),Z3765,(R u65 Z443 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z2326 u125 125),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1273,(R u117 Z2745 117),Z1273,Z1273⟩,⟨Z1532,(R u127 Z3291 127),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1801 34),Z3491,(R u65 Z127 65)⟩,⟨Z541,Z2214,Z3945,Z541⟩,⟨(R (R (R (R Z940 u17 17) u20 20) u23 23) u51 51),Z2369,(R (R (R (R Z940 u17 17) u20 20) u23 23) u51 51),(R (R (R (R Z940 u17 17) u20 20) u23 23) u51 51)⟩,⟨Z1337,(R (R Z2964 u123 123) u125 125),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1900 u97 97) u103 103),Z3613,(R u65 Z227 65)⟩,⟨Z616,Z2253,(R (R Z4111 u39 39) u103 103),Z616⟩,⟨(R u87 Z1051 87),Z2462,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u32 Z1401 32),Z3071,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u72 Z384 72),Z2091,Z3724,(R u72 Z384 72)⟩,⟨(R Z666 u79 79),Z2276,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u115 Z2624 115),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨Z1478,(R (R Z3200 u61 61) u64 64),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2152 98),Z3840,(R u65 Z450 65)⟩,⟨Z777,Z2332,Z777,Z777⟩,⟨(R Z1282 u81 81),(R (R u117 Z2751 117) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1545,Z3317,Z1545,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3339,(R u65 Z25 65)⟩,⟨Z489,Z2166,Z3861,Z489⟩,⟨(R u32 (R u15 Z787 15) 32),Z2356,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u18 Z1305 18),Z2912,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u72 Z173 72),(R u98 Z1837 98),Z3561,(R u72 Z173 72)⟩,⟨Z554,(R Z2222 u123 123),Z4034,Z554⟩,⟨(R u87 Z960 87),Z2376,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2994,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1937 98),Z3619,(R u65 Z238 65)⟩,⟨(R u15 Z630 15),Z2258,Z4132,(R u15 Z630 15)⟩,⟨(R u87 Z1063 87),Z2477,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1428,Z3109,Z1428,Z1428⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z2102,Z3741,(R (R u72 Z404 72) u88 88)⟩,⟨Z716,Z2303,Z716,Z716⟩,⟨(R Z1259 u17 17),(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3224 u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1739 98),Z3439,(R u1 Z101 1)⟩,⟨(R Z510 u66 66),(R (R Z2196 u47 47) u59 59),Z3875,(R Z510 u66 66)⟩,⟨(R u72 Z821 72),Z2361,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u82 Z1323 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z187,Z1850,Z3578,Z187⟩,⟨Z588,Z2229,Z4049,Z588⟩,⟨(R u82 Z998 82),(R u127 Z2411 127),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3001,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u72 Z276 72),(R u98 Z1948 98),Z3661,(R u72 Z276 72)⟩,⟨Z650,Z2265,Z650,Z650⟩,⟨(R u82 Z1108 82),Z2485,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1440,(R Z3118 u123 123),Z1440,Z1440⟩⟩,⟨⟨(R u1 Z426 1),(R Z2112 u97 97),Z3762,(R u1 Z426 1)⟩,⟨Z721,(R Z2323 u125 125),Z721,Z721⟩,⟨Z1267,(R (R Z2699 u114 114) u120 120),Z1267,Z1267⟩,⟨(R u32 Z1504 32),(R Z3228 u125 125),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1781,Z3465,(R u65 Z118 65)⟩,⟨(R u15 Z519 15),Z2205,Z3931,(R u15 Z519 15)⟩,⟨(R u82 Z910 82),Z2365,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1331 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1887,Z3593,(R u1 Z213 1)⟩,⟨Z613,Z2242,(R (R Z4103 u39 39) u103 103),Z613⟩,⟨(R Z1021 u88 88),(R (R Z2458 u47 47) u64 64),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1394,(R Z3015 u114 114),Z1394,Z1394⟩⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),Z2064,Z3718,(R (R (R Z323 u8 8) u23 23) u39 39)⟩,⟨Z654,Z2269,Z654,Z654⟩,⟨(R u82 Z1121 82),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3122 u123 123),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2145 98),Z3833,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z2327 u125 125),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1274,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1274,Z1274⟩,⟨Z1534,(R u127 Z3293 127),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1826 98),Z3496,(R u65 Z128 65)⟩,⟨Z542,(R Z2217 u123 123),(R (R Z3949 u39 39) u103 103),Z542⟩,⟨(R u87 Z948 87),Z2370,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1341,Z2965,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z231 65),Z1905,Z3614,(R u65 Z231 65)⟩,⟨Z617,Z2254,(R (R Z4112 u39 39) u103 103),Z617⟩,⟨(R u87 Z1052 87),Z2463,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1404,(R (R (R Z3092 u52 52) u59 59) u64 64),Z1404,Z1404⟩⟩,⟨⟨(R u72 Z386 72),Z2093,Z3733,(R u72 Z386 72)⟩,⟨(R Z667 u79 79),(R (R Z2297 u47 47) u61 61),(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u115 Z2636 115),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R Z3201 u54 54) u61 61) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2154 98),Z3841,(R u65 Z452 65)⟩,⟨(R u15 Z778 15),Z2333,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R Z1285 u81 81),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1546,Z3321,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3341,(R u65 Z28 65)⟩,⟨Z497,Z2170,Z3866,Z497⟩,⟨(R u72 Z814 72),Z2357,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u82 Z1316 82),Z2922,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u72 Z174 72),(R u98 Z1838 98),Z3572,(R u72 Z174 72)⟩,⟨Z558,Z2223,(R (R Z4038 u39 39) u103 103),Z558⟩,⟨(R u115 (R u87 Z961 87) 115),Z2377,(R u115 (R u87 Z961 87) 115),(R u115 (R u87 Z961 87) 115)⟩,⟨Z1369,Z2995,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1942 98),Z3620,(R u65 Z239 65)⟩,⟨(R u15 Z632 15),Z2259,Z4140,(R u15 Z632 15)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z2482,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1429,Z3111,Z1429,Z1429⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z2103,Z3758,(R (R u72 Z405 72) u88 88)⟩,⟨Z718,Z2304,Z718,Z718⟩,⟨Z1262,(R u115 Z2681 115),Z1262,Z1262⟩,⟨Z1500,(R Z3225 u125 125),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3460,(R u1 Z102 1)⟩,⟨Z512,Z2197,Z3881,Z512⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),Z2362,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨(R u82 Z1325 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1852,Z3579,(R Z191 u66 66)⟩,⟨Z590,Z2230,(R (R Z4053 u39 39) u103 103),Z590⟩,⟨(R u82 Z1000 82),(R u127 Z2414 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3003,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u72 Z287 72),(R u98 Z1950 98),Z3670,(R u72 Z287 72)⟩,⟨Z651,Z2266,Z651,Z651⟩,⟨(R u82 Z1109 82),Z2486,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1442 u96 96),(R Z3119 u123 123),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2114 u97 97),Z3763,(R u65 Z440 65)⟩,⟨Z722,Z2324,Z722,Z722⟩,⟨Z1268,(R u117 Z2733 117),Z1268,Z1268⟩,⟨Z1510,(R u127 Z3251 127),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u115 Z1792 115),Z3467,(R u65 Z125 65)⟩,⟨Z522,Z2207,Z3939,Z522⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2367,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1332 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u117 Z1888 117),Z3595,(R u65 Z225 65)⟩,⟨Z614,Z2250,(R (R Z4104 u39 39) u103 103),Z614⟩,⟨Z1023,(R (R (R Z2459 u40 40) u47 47) u64 64),Z1023,Z1023⟩,⟨(R u32 Z1395 32),(R Z3016 u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z2076,Z3719,(R u87 (R u72 Z329 72) 87)⟩,⟨Z663,Z2271,Z663,Z663⟩,⟨(R u87 Z1167 87),(R u117 (R u115 Z2525 115) 117),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3177,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2148 98),Z3835,(R u65 Z447 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z2328 u125 125),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1277,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1277,Z1277⟩,⟨Z1535,(R u127 Z3296 127),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1827 98),Z3498,(R u65 Z129 65)⟩,⟨Z546,Z2218,Z3951,Z546⟩,⟨(R u87 Z949 87),Z2371,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2966,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1910 34),Z3615,(R u65 Z232 65)⟩,⟨Z618,Z2255,(R (R Z4113 u39 39) u103 103),Z618⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2466,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u32 Z1413 32),(R (R (R Z3093 u52 52) u59 59) u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z2094,Z3735,(R (R u72 Z400 72) u88 88)⟩,⟨(R Z668 u79 79),(R (R Z2299 u47 47) u61 61),(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u115 Z2641 115) u119 119) u123 123),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3217,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z455,(R u98 Z2157 98),Z3849,Z455⟩,⟨(R u32 (R u15 Z780 15) 32),Z2339,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1286 u81 81),(R u117 Z2787 117),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z1548 u96 96),Z3328,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456443 ok2456443)
