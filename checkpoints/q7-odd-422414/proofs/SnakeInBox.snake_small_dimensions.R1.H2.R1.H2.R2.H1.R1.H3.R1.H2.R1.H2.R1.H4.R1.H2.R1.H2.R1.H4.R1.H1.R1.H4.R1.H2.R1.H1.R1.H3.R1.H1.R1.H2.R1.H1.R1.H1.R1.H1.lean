import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033172054) (lf 90119) (lf 90119)) (lf 63225610018867) (lf 66526963769431) (lf 3473719)) (node (lf 113811198697611) (lf 32439015923739) (lf 1859683) (lf 3342691)) (node (lf 50031738724379) (lf 127007486189767) (lf 139104127639757) (lf 16644178040)) (node (lf 123705863938201) (lf 114363102478478) (lf 16712106168) (lf 15033720928))) (node (node (node (lf 4765048839) (lf 15369764960) (lf 4765048839) (lf 4765048839)) (lf 8929061901273753084066) (lf 12765570287955624935450) (lf 3178821)) (node (lf 5570224147) (lf 68723570860061) (lf 2007269) (lf 3482023)) (node (lf 120407194820755) (lf 15638012041) (lf 63228563054643) (lf 133051108442136)) (node (lf 1417385) (lf 123709085573265) (lf 139104597409980) (lf 14631157850))) (node (node (node (lf 2885804043) (lf 136354877866086) (lf 2885804043) (lf 2885804043)) (lf 16443220149) (lf 53332555767837) (lf 3490127)) (node (lf 30238650343447) (lf 1499295) (lf 1908841) (lf 3449251)) (node (lf 846764701413179532) (lf 120410282221707) (lf 66528306159669) (lf 128653330300956)) (node (lf 127005338427527) (lf 102158438020455122562727954) (lf 3211535) (lf 15369420854))) (node (node (lf 112710479126669) (lf 3825655833) (lf 6375989279) (lf 3440987)) (node (lf 1253401) (lf 1745097) (lf 1630362445917274154) (lf 10201727000)) (node (lf 1318945) (lf 15906480331) (lf 139104933028021) (lf 126454441230366)) (node (lf 129204361715851) (lf 16443416787) (lf 3326245) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 15704342614) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 66526963769429) (lf 3391803)) (node (lf 114908697059465) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 50029859659787) (lf 113263121064070) (lf 1135037413930598604) (lf 10200834072)) (node (lf 1008894837821505680) (lf 53331750412365) (lf 2072701) (lf 15704809578))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 3825639475) (lf 120410617757850) (lf 3293509)) (node (lf 12013707411) (lf 11658900734477227950108) (lf 1612345848116297766) (lf 3424627)) (node (lf 120409073868939) (lf 58829174317131) (lf 1666395090623021106) (lf 10469269532)) (node (lf 1876141) (lf 941365585509941392) (lf 3195139) (lf 15436464230))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 31339772796951) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 47830836371475) (lf 4094107681) (lf 8121032777) (lf 3219847)) (node (lf 18144022421519) (lf 129207314768011) (lf 68727597867061) (lf 10603487262)) (node (lf 12416524455) (lf 133605361344659) (lf 3277083) (lf 136351656640566))) (node (node (lf 43432789794823) (lf 8120639541) (lf 53332555735073) (lf 3342685)) (node (lf 6789122479188201341064) (lf 1630279) (lf 129207851638955) (lf 1425552)) (node (lf 2214846489) (lf 1695823) (lf 9298276040562678857908) (lf 138549069316126)) (node (lf 8633913990596238000266) (lf 48934106587207) (lf 3162411) (lf 16241279043)))) (node (node (node (node (lf 1335443) (lf 123159932829786) (lf 1335443) (lf 1335443)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3522875)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 1089999767986790562) (lf 3391851)) (node (lf 85232590831888008332066826) (lf 5973286983) (lf 893033) (lf 113259898847256)) (node (lf 417827) (lf 6510223439) (lf 1711436585663037500) (lf 16644333688))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 7852204085) (lf 53332555817045) (lf 3342663)) (node (lf 12013756563) (lf 139100905906333) (lf 128108608643239) (lf 3228021)) (node (lf 85837127663781805736280084) (lf 58829174300683) (lf 133605898215603) (lf 10469531676)) (node (lf 56628540137479) (lf 63227757764691) (lf 3293443) (lf 16912859260))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 6510338135) (lf 3408215)) (node (lf 47832447049751) (lf 581699) (lf 136904835670185) (lf 3539325)) (node (lf 10551960966121102983190) (lf 1679437) (lf 112434676557187076642734132) (lf 102265185058846)) (node (lf 1400875) (lf 1744981) (lf 3473695) (lf 119859250413626))) (node (node (lf 87420906365063) (lf 136901614297241) (lf 12986944728738600452128) (lf 3440993)) (node (lf 828750302635278472) (lf 56629748359175) (lf 129758144315562) (lf 1179734)) (node (lf 6509830173) (lf 43435743043599) (lf 66527500640313) (lf 12215148598)) (node (lf 15906218125) (lf 12617996333166656897094) (lf 3162419) (lf 123159127523406)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 133603213631667) (lf 51133398278171) (lf 3408193)) (node (lf 936836693155217544) (lf 4094124085) (lf 958565) (lf 3375473)) (node (lf 120407194837147) (lf 14027399367) (lf 1990771) (lf 10201374744)) (node (lf 1466531) (lf 123709085573325) (lf 139104597409980) (lf 12483674170))) (node (node (node (lf 110511187435657) (lf 16644874360) (lf 110511187435657) (lf 110511187435657)) (lf 12685058227) (lf 68725718605909) (lf 3342667)) (node (lf 86321931657363) (lf 1532087) (lf 127558852821158) (lf 3252619)) (node (lf 720662262378037388) (lf 99740291233316286277107722) (lf 133605831098546) (lf 123155772080156)) (node (lf 127005338443943) (lf 63227757748243) (lf 3482023) (lf 12214517814))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 6376087631) (lf 3539287)) (node (lf 100615985504407) (lf 630857) (lf 59930565173323) (lf 3441023)) (node (lf 10805829787) (lf 6241787981) (lf 139104664576213) (lf 119857371365406)) (node (lf 129204361732267) (lf 6241853525) (lf 3195173) (lf 126456320278586))) (node (node (lf 113810124972175) (lf 1116994424628740264) (lf 1843360) (lf 3539297)) (node (lf 17044376608779) (lf 56630687883271) (lf 8389501035) (lf 1876112)) (node (lf 123705863954589) (lf 12322848423038629232654) (lf 1693419987324829752) (lf 704547)) (node (lf 11745419407) (lf 12617996332616565440534) (lf 3391797) (lf 133054732320846))))) (node (node (node (node (node (lf 155655) (lf 827478) (lf 155655) (lf 155655)) (lf 32439150206995) (lf 53332287348761) (lf 3506487)) (node (lf 113810124955783) (lf 1414163272303001642) (lf 63229100089443) (lf 3359079)) (node (lf 32437673615379) (lf 113812943986823) (lf 139104127639725) (lf 16912613500)) (node (lf 123705863938193) (lf 114363102445710) (lf 136905574121656) (lf 15435874339))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 8929061900174174208146) (lf 12765570287405265141786) (lf 3195205)) (node (lf 3422773267) (lf 4094074909) (lf 1892455) (lf 3506545)) (node (lf 120407194820747) (lf 1044949476249747592) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 1482921) (lf 123709085556881) (lf 3129438) (lf 15033811040))) (node (node (node (lf 5033287691) (lf 138553901154406) (lf 5033287691) (lf 5033287691)) (lf 16443154581) (lf 68725987057741) (lf 3539279)) (node (lf 47830836387863) (lf 1433759) (lf 8121032807) (lf 3473785)) (node (lf 1302559) (lf 129207314800843) (lf 68727329415253) (lf 133051376877596)) (node (lf 127005875298439) (lf 133605361361107) (lf 3244303) (lf 126456051843126))) (node (node (lf 918828891648401546) (lf 8120639543) (lf 1843297) (lf 3490139)) (node (lf 31338296188951) (lf 1745101) (lf 1630361895557480490) (lf 10470162460)) (node (lf 18144022470681) (lf 13758980237) (lf 136905641074869) (lf 128653464518686)) (node (lf 129205167022219) (lf 14295916693) (lf 3162407) (lf 704579)))) (node (node (node (node (lf 1335431) (lf 16241279062) (lf 1335431) (lf 1335431)) (lf 63225610002451) (lf 66526426865689) (lf 3440955)) (node (lf 114909770817679) (lf 12685107379) (lf 133606435250403) (lf 3309929)) (node (lf 50031738740763) (lf 126457260597382) (lf 1067481769849749676) (lf 11678187544)) (node (lf 1335331) (lf 5436465229) (lf 68727329366109) (lf 16241279011))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 4094074931) (lf 14698561690) (lf 3342661)) (node (lf 14161191059) (lf 139100906021037) (lf 1612345848116068390) (lf 3506547)) (node (lf 6862900449933387776138) (lf 58829979623499) (lf 134706483716307) (lf 11678220316)) (node (lf 1876149) (lf 1008921229187940496) (lf 3227907) (lf 15704899690))) (node (node (node (lf 10403029131) (lf 138554706460786) (lf 10403029131) (lf 10403029131)) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3293523)) (node (lf 47832446984211) (lf 499745) (lf 13282196222757368004680) (lf 3375485)) (node (lf 17044242358287) (lf 981897982156300426) (lf 66528305913909) (lf 10940039198)) (node (lf 15637749927) (lf 119860996235410) (lf 3490077) (lf 138550679928886))) (node (node (lf 1216014781350232070) (lf 8120639513) (lf 53332287299617) (lf 3318163)) (node (lf 720660063086346376) (lf 47834058006599) (lf 129758144512202) (lf 12214992950)) (node (lf 53328528793625) (lf 44535523139655) (lf 2039929) (lf 1425443)) (node (lf 12684992683) (lf 48934106587159) (lf 3244331) (lf 16643981379)))) (node (node (node (node (lf 89070240874630) (lf 14630559834) (lf 89070240874630) (lf 89070240874630)) (lf 133602945179827) (lf 103972048137830297449857048) (lf 3277117)) (node (lf 936828446616682632) (lf 12550758555) (lf 827491) (lf 3457387)) (node (lf 85232590957988797898440714) (lf 7047028807) (lf 893009) (lf 10201251864)) (node (lf 811043) (lf 6510223437) (lf 1711436585662906428) (lf 16912449571))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 7852236853) (lf 53332555817037) (lf 3162443)) (node (lf 14161240211) (lf 851282596235411612) (lf 128108608413863) (lf 3277173)) (node (lf 103914654638235) (lf 58829979607051) (lf 134156727894226) (lf 113260167282716)) (node (lf 1324087979878400006) (lf 63228026200147) (lf 3326211) (lf 102266795671606))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 6510338127) (lf 3424599)) (node (lf 47832446984199) (lf 614467) (lf 1049465172316979368) (lf 3359103)) (node (lf 10551960966121102983182) (lf 5436448843) (lf 139104933028083) (lf 10603749406)) (node (lf 58827831861259) (lf 5973385299) (lf 3490079) (lf 123157785346106))) (node (node (lf 96216999387271) (lf 136901614280857) (lf 12986944728738332016672) (lf 3473761)) (node (lf 828750302635262088) (lf 56630687948871) (lf 1062978719843958954) (lf 14630912090)) (node (lf 6509830169) (lf 12322848423588720623686) (lf 1693419988130267224) (lf 12482723875)) (node (lf 1062952877763674252) (lf 103366625961301253300994070) (lf 3277107) (lf 13825253454)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 133602945163411) (lf 51133398212635) (lf 3440961)) (node (lf 1204243) (lf 4094124061) (lf 1876195) (lf 3408241)) (node (lf 120407060603027) (lf 15638012103) (lf 64329148555347) (lf 15369175064)) (node (lf 1859747) (lf 114912858316945) (lf 16980541628) (lf 1425475))) (node (node (node (lf 900812294115631238) (lf 16912449637) (lf 900812294115631238) (lf 900812294115631238)) (lf 16443154611) (lf 68725718605901) (lf 3359055)) (node (lf 99516339658901) (lf 1532079) (lf 1044962122311188646) (lf 3375481)) (node (lf 846764701413228692) (lf 120410416455883) (lf 2007157) (lf 10469810204)) (node (lf 127005875314855) (lf 63228026183699) (lf 3514795) (lf 119858981978166))) (node (node (lf 13624500363) (lf 1515577) (lf 6376087583) (lf 3342681)) (node (lf 819742003801809042) (lf 696393) (lf 59930565173291) (lf 3473791)) (node (lf 10805829775) (lf 7315529805) (lf 139104664576181) (lf 123155906297886)) (node (lf 129205167038635) (lf 7852466261) (lf 3227941) (lf 128655343566906))) (node (node (lf 113811198713999) (lf 1531963) (lf 15101198496) (lf 3162467)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 7315742797) (lf 15436218470)) (node (lf 123705863954585) (lf 114912858300615) (lf 136905641238713) (lf 1335382)) (node (lf 96218677297294) (lf 53332287348821) (lf 3359031) (lf 136353267253326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876054) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878454323) (lf 66526426882121) (lf 3522871)) (node (lf 113811198697607) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 50029859659795) (lf 127007083520135) (lf 130307900154029) (lf 85772107743256)) (node (lf 123705863905425) (lf 113813011087502) (lf 16712007864) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 128657893703776) (lf 13355786375) (lf 13355786375)) (lf 8929061901273685835922) (lf 120410684874907) (lf 3227973)) (node (lf 5570256915) (lf 8389107765) (lf 57731273482279) (lf 3359091)) (node (lf 120409073901723) (lf 1663051) (lf 1666395641519816754) (lf 138548666662936)) (node (lf 1876137) (lf 123709085524113) (lf 3162371) (lf 1425509))) (node (node (node (lf 2885902347) (lf 136355146301546) (lf 2885902347) (lf 2885902347)) (lf 1499191) (lf 53332555702301) (lf 3244369)) (node (lf 47832447000599) (lf 102266796621982) (lf 7047274569) (lf 3506553)) (node (lf 18144022454295) (lf 120410416439435) (lf 68727329415221) (lf 136349911810076)) (node (lf 6715398561535624495238) (lf 120410819158163) (lf 3326223) (lf 128655075131446))) (node (node (lf 1171471) (lf 66524279136281) (lf 53332555800657) (lf 3244381)) (node (lf 84122774184073) (lf 1876181) (lf 130307900334283) (lf 10604380190)) (node (lf 2214846493) (lf 15906513101) (lf 9150688575524852891828) (lf 133051511095326)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3211559) (lf 15033172035)))) (node (node (node (node (lf 1204363) (lf 16643981398) (lf 1204363) (lf 1204363)) (lf 63225878437907) (lf 66526963769417) (lf 3473723)) (node (lf 114908697043081) (lf 103916399648939) (lf 1053968771944571042) (lf 3342697)) (node (lf 50031738707987) (lf 1646665) (lf 1135037413527748780) (lf 100065759117336)) (node (lf 319523) (lf 53331750412361) (lf 68727329235005) (lf 16241680498))) (node (node (node (lf 11208417415) (lf 15435874405) (lf 11208417415) (lf 11208417415)) (lf 7852171315) (lf 14698496154) (lf 3162439)) (node (lf 12013723795) (lf 139100906021021) (lf 1612345298024710182) (lf 3539315)) (node (lf 1286173) (lf 58829979639883) (lf 134706483716275) (lf 100066027552796)) (node (lf 1026919682631073954) (lf 1728595) (lf 3260675) (lf 16241770610))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 1396146674501828646) (lf 105181121531399715324264476) (lf 3342675)) (node (lf 30238650327047) (lf 466977) (lf 136904835915977) (lf 3391869)) (node (lf 52228882915351) (lf 1053955576194228362) (lf 112434528969722038816768052) (lf 11678236702)) (node (lf 15637881001) (lf 133055135768722) (lf 3359007) (lf 113262180548666))) (node (node (lf 87420906365067) (lf 136901614297269) (lf 12986944728738600517712) (lf 3375457)) (node (lf 828750302635278484) (lf 56630151028807) (lf 129758144512170) (lf 12483428410)) (node (lf 6509830175) (lf 44535523139599) (lf 66528306077785) (lf 1425571)) (node (lf 15906218155) (lf 48934106488855) (lf 3309867) (lf 13825130574)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 133603213615283) (lf 1794139) (lf 3350935)) (node (lf 936836693155233932) (lf 102816351084699) (lf 860261) (lf 3244397)) (node (lf 87421711769747) (lf 5973352521) (lf 860241) (lf 119856968712216)) (node (lf 1368227) (lf 6510223433) (lf 1711436585126035516) (lf 16912769148))) (node (node (node (lf 110511187370119) (lf 16242221170) (lf 110511187370119) (lf 110511187370119)) (lf 93091568025198314593337364) (lf 68725987057755) (lf 3195211)) (node (lf 14161436819) (lf 1135011022429913244) (lf 127008828350631) (lf 3309941)) (node (lf 86322065875085) (lf 99739700883462732043010058) (lf 134156727894194) (lf 10469687324)) (node (lf 1324114368157466630) (lf 63228026216531) (lf 3350935) (lf 12214362166))) (node (node (lf 13624270987) (lf 12416639155) (lf 6510338079) (lf 3473751)) (node (lf 87421443301523) (lf 680003) (lf 1117020815994978472) (lf 3383707)) (node (lf 10551960966121102950414) (lf 6241755211) (lf 136905641320661) (lf 113260301500446)) (node (lf 1342104577679573002) (lf 6241820755) (lf 3522847) (lf 12483076154))) (node (node (lf 113809185431687) (lf 136901614182553) (lf 1843408) (lf 3490145)) (node (lf 1269787) (lf 47834057990151) (lf 129207784521898) (lf 15033565280)) (node (lf 88521357631641) (lf 12322848423588720623630) (lf 1693419988130267192) (lf 12483584058)) (node (lf 11745452199) (lf 12617996333166656897046) (lf 3309875) (lf 126457662455886)))) (node (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 133603213598867) (lf 12765570287955625001034) (lf 3522881)) (node (lf 1812127763) (lf 8389107771) (lf 1908965) (lf 3441009)) (node (lf 120407060603019) (lf 13490512009) (lf 64329148555315) (lf 126454038577176)) (node (lf 160535408967714) (lf 123709085573321) (lf 16980476092) (lf 13825851470))) (node (node (node (lf 1138699) (lf 16913309820) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 68725718605853) (lf 3440975)) (node (lf 117108525703317) (lf 1532063) (lf 127558852591782) (lf 3408249)) (node (lf 846764701413228684) (lf 129206509478091) (lf 68727597867123) (lf 15369207836)) (node (lf 127004935774343) (lf 102157552558725185994768402) (lf 3547567) (lf 123157516910646))) (node (node (lf 86321394720907) (lf 3825655861) (lf 6376054863) (lf 3359067)) (node (lf 819742003801809030) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3506559)) (node (lf 10671579279) (lf 7315628109) (lf 134706483601589) (lf 10604027934)) (node (lf 129204227498123) (lf 7852499029) (lf 3260709) (lf 133053390143546))) (node (node (lf 96217938911371) (lf 33539064487979) (lf 15101198496) (lf 3260771)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 8389501005) (lf 15704653930)) (node (lf 123705863954577) (lf 114363102478534) (lf 16712106216) (lf 14630469667)) (node (lf 1466419) (lf 66526426882133) (lf 3408183) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 15435874390) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 66526426882073) (lf 3359035)) (node (lf 113811198828687) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 32437673615371) (lf 127007486173319) (lf 139104127393965) (lf 86871619387416)) (node (lf 725166411895472272) (lf 1712209) (lf 136905574121656) (lf 15704342563))) (node (node (node (lf 10134610055) (lf 133055940280416) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 14698561738) (lf 3260741)) (node (lf 5570453523) (lf 8389107741) (lf 1612345848116297798) (lf 3391859)) (node (lf 120409073868947) (lf 50033081294923) (lf 1666395641519685682) (lf 86871887822876)) (node (lf 1482925) (lf 1008921229322191048) (lf 3187075) (lf 1876142))) (node (node (node (lf 5033385995) (lf 138554169589866) (lf 5033385995) (lf 5033385995)) (lf 31339772796967) (lf 68725987057693) (lf 3162451)) (node (lf 30238650327059) (lf 499769) (lf 66527500755017) (lf 3187075)) (node (lf 18144022454287) (lf 129206509461643) (lf 68727597867093) (lf 138548935098396)) (node (lf 8486322021408760414342) (lf 133604958691475) (lf 3244315) (lf 133053121708086))) (node (node (lf 43432789794827) (lf 3825639449) (lf 53332555800609) (lf 3277149)) (node (lf 101715631349911) (lf 125358554317000) (lf 130307900137643) (lf 1179683)) (node (lf 53328528793629) (lf 15906480269) (lf 9298262528114529304756) (lf 136350046027806)) (node (lf 8633913991695816810658) (lf 134154714497172) (lf 3309863) (lf 15704342595)))) (node (node (node (node (lf 1335435) (lf 16912449622) (lf 1335435) (lf 1335435)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3506491)) (node (lf 720655664502898824) (lf 12550824107) (lf 1089997568963535010) (lf 3359083)) (node (lf 50031738707979) (lf 5436416071) (lf 7315726417) (lf 102264782405656)) (node (lf 352291) (lf 5436465225) (lf 1711436585663037532) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 4094107701) (lf 120410617757850) (lf 3211591)) (node (lf 14161207443) (lf 139100905971869) (lf 128108608643271) (lf 3178869)) (node (lf 33537319477275) (lf 50033081278475) (lf 134706483585203) (lf 102265050841116)) (node (lf 1368103) (lf 50033618231379) (lf 3285391) (lf 16644423800))) (node (node (lf 13624254603) (lf 1396146674501828630) (lf 6510338139) (lf 3359063)) (node (lf 47830836371463) (lf 175925887434784) (lf 136904835915945) (lf 3416479)) (node (lf 10551681742394114621454) (lf 1053962173263995018) (lf 112434676543674628493180980) (lf 100066161770526)) (node (lf 15637749897) (lf 133055538421906) (lf 3440927) (lf 12482953274))) (node (node (lf 113809185431691) (lf 136901614297257) (lf 12986944728738600517664) (lf 3408225)) (node (lf 828746454143238280) (lf 56630687899719) (lf 1062978719843958954) (lf 13825605710)) (node (lf 2214830105) (lf 44535523106831) (lf 66528305946681) (lf 12214255651)) (node (lf 15906349229) (lf 47834326425623) (lf 3326251) (lf 119860592590926)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 133602810945683) (lf 51133398278219) (lf 3375425)) (node (lf 936836693155233928) (lf 1548349) (lf 893029) (lf 3285391)) (node (lf 87421711769739) (lf 7047159881) (lf 202317388120144) (lf 123155503644696)) (node (lf 1400995) (lf 12396644407632502292552) (lf 16980541676) (lf 12215238710))) (node (node (node (lf 92919001391241) (lf 16643981413) (lf 92919001391241) (lf 92919001391241)) (lf 12416622771) (lf 53332555816989) (lf 3244363)) (node (lf 46732801122323) (lf 1135011022429847708) (lf 127558852821190) (lf 3342709)) (node (lf 6936696433977169445004) (lf 99740291179273090748661770) (lf 134156727763122) (lf 119857237147676)) (node (lf 96218610196615) (lf 50033618214931) (lf 3449251) (lf 113261912113206))) (node (node (lf 11476885643) (lf 12416639143) (lf 6376087639) (lf 3490135)) (node (lf 87421443301511) (lf 811075) (lf 1925227) (lf 3408255)) (node (lf 10551960965571011592206) (lf 7315497035) (lf 136905641320629) (lf 10603905054)) (node (lf 1342130965958639626) (lf 7852433491) (lf 3178789) (lf 15369453626))) (node (node (lf 96217938927759) (lf 833265998702641304) (lf 15101198496) (lf 3514795)) (node (lf 17044376608787) (lf 56630151012359) (lf 1941613) (lf 1179749)) (node (lf 88521357631633) (lf 12322848423588720590862) (lf 1693419988130136120) (lf 13825064995)) (node (lf 11745452175) (lf 12617996333166656798742) (lf 3326259) (lf 128656685744206)))) (node (node (node (node (lf 4764917767) (lf 15033213024) (lf 4764917767) (lf 4764917767)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3547567)) (node (lf 3422740499) (lf 68723570860085) (lf 1941733) (lf 3457393)) (node (lf 120409073885339) (lf 15638077641) (lf 64329148424243) (lf 128653061865496)) (node (lf 1417379) (lf 114912858284177) (lf 139104597409980) (lf 1425494))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 16443187381) (lf 68725987057749) (lf 3457359)) (node (lf 1237015) (lf 1499311) (lf 127008761233574) (lf 3424633)) (node (lf 846763051944411276) (lf 129207314784459) (lf 66528306159701) (lf 126454307012636)) (node (lf 127005875364007) (lf 102158438002440724053245970) (lf 3383707) (lf 12214640694))) (node (node (lf 95118293082253) (lf 66524279136309) (lf 6376054815) (lf 3391835)) (node (lf 819742003734659206) (lf 1679561) (lf 1630362445917470762) (lf 3539327)) (node (lf 720663361889681550) (lf 14027432139) (lf 139104933028053) (lf 15369224222)) (node (lf 129205167055019) (lf 7852433429) (lf 3309861) (lf 136351925076026))) (node (node (lf 113810124955787) (lf 33539064487963) (lf 15101198496) (lf 3309923)) (node (lf 50029725442067) (lf 98531217821732469624815622) (lf 13429788191944845590604) (lf 16241524850)) (node (lf 88521223381137) (lf 936862535504150670) (lf 136905574121656) (lf 15033172003)) (node (lf 32439284441139) (lf 53332287348809) (lf 3424567) (lf 14630469718))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213e1c8845306e5 0x21460c681930951 0x214e1c283190701 0x173242ac6d50d05) (w 0x215e30b85cd8daa 0x20a242cc39b0dd1 0x54242dc8230986 0x113c0b6885d8216)) (q (w 0x217e40d87670fbe 0x1ec430c39b0701 0x18762de861c90c7 0x186c432c6c10d7d) (w 0x1a72434c57510cf 0x1f4a34ec6bf0d82 0x122c25b486b8216 0x21403a86e890db))) (q (q (w 0x1afc360867090df 0x5b422a84728d7f 0x21ce261857290e3 0x205640a810b0fb1) (w 0x168a43ac5cd0cd9 0x1b4a43bc5bf0da6 0x168c33688798daa 0x1aea43ec47310f7)) (q (w 0x21cc253885590aa 0x1b54303487f8986 0x220e2dc86869103 0x86c0094885895a) (w 0x21e643c86ba910f 0x222e43988898b46 0x1352446c343084d 0x1b5434c488f8396)))) (q (q (q (w 0xe6c1cf82e69123 0x22562de85d49127 0x13fc31286b90d29 0x1b742d144ff85ba) (w 0x168c2de86de8d2b 0xba41c248978baa 0x1d340ef87509133 0x226e085815283bf)) (q (w 0x21f237ac16d0de9 0x1f3c3e987df0802 0x66410e8012913b 0x22861d08382913f) (w 0x175c2f8c6c70be1 0x932451c19d041e 0xa7c2c848a584c6 0x224434148a78a92))) (q (q (w 0x3040aa48918a2e 0x8dc10f48a982d6 0x7ac0f685989157 0x22be4408616915b) (w 0x1994458c6b90c49 0x19ba459c44905ba 0x1d6a45ac6cd0d9e 0x1dec00948b78302)) (q (w 0x22ee33b86749173 0x190245ec6a10c7d 0x16dc2ff46418cee 0x17fe43a84708b6f) (w 0x186636686cf0c31 0x197245fc4570eb1 0x1b3c30448c18daa 0x231646086ca9187))))) (q (q (q (q (w 0x4a463c7950025 0x1dd400947818f02 0xb742da862a8eeb 0x1b642d148c98bc2) (w 0x233619d842c9197 0x1fb2467c39905cd 0x1d5a468c75508be 0x2346468846108ba)) (q (w 0x15da2fdc6d50bf5 0x17ec30b486790ce 0xa1246ac25111a7 0x12842cb48d783fa) (w 0x1b0432948d9893e 0xfdc46ec5cf11b7 0x238636a864e91bf 0x16dc2e748e38d76))) (q (q (w 0x1dc63b880128b9f 0x23963dc82631019 0x1ef43dc84010f91 0x23a6470866c91cf) (w 0x174a475c6cf0d99 0x98c41445bb8b76 0x16bc2f945d38f7a 0x6b22d7c5dd0422)) (q (w 0xb722f9c8050ef6 0x1e540d6477b8c42 0x16d42f04795907a 0x154c2c045b5833a) (w 0x117c228875a8bc3 0x1f4c22887ce91db 0x1fc03e879c91df 0x23c6058801280fb)))) (q (q (q (w 0x94c14288c30bf9 0x23d62a9853491e7 0x11c247bc48b09d9 0x1b3c32f48f988a2) (w 0x1e7a328c65111f7 0x1d3247ec74d08be 0x1d5a47fc79d08c2 0x116c3ff48bf917e)) (q (w 0x109a45fc8bf08be 0xa6c3a34901868a 0xa6c39f4903853a 0xa9c3d849058fb2) (w 0x130c25549078e56 0x242e3b680129213 0x23b440084550ead 0x2436241876291db))) (q (q (w 0x120c412490f8eca 0x76428284ee9223 0x3ec39f44ef867a 0x1b72489c7d90ec2) (w 0x225c0aa46dd8cee 0x1274250857e922b 0x16e62dc869e8aff 0x245e3cf84010f5d)) (q (w 0x24660f581ef09e1 0x246e24f83650a19 0x247617082e30755 0xe0a347c6d50d1d) (w 0x1b04354491f860e 0x1a92305c60b0d53 0x69c13c46a58daa 0x13e42ca42798342)))))) (q (q (q (q (q (w 0x186630c82ce9243 0x17f2491c68f0d95 0x15e2492c6a70d9e 0xe1c1c149278d76) (w 0x1af647586bc9253 0x24ae16788af0509 0x175c496c6c70b49 0x15da497c19d000a)) (q (w 0x1b3c3534931881e 0x169c2d280048d4f 0x169e18c830a8b4b 0xe0a34dc8eb0d35) (w 0x169c1c04933805e 0x98c39145a7870a 0x98c3cb493584c2 0x24e627c858e926f))) (q (q (w 0x184249dc4f909b9 0x98c3fd45bd8b7a 0x24c61328930927b 0x123e0cd849b091d) (w 0xa1249fc8810d95 0xd0c1c24941853a 0x14c02a84f49287 0x2516261857880ab)) (q (w 0x24aa4a3c53b0b2d 0xa5c2cd492b8536 0x234c12749498a76 0x251a4a5c2cf11a7) (w 0x166a4a3c52309ee 0x1a84349494d8a76 0x167412085968d27 0x25461048284929f)))) (q (q (q (w 0xa12348c6cf0d21 0xf841e649538536 0x255e27b859c92ab 0xa0a4acc29b050d) (w 0x1b1c323495b8b7a 0x18ce36386328c8f 0x257616e83350c42 0x20e04180871215)) (q (w 0x1a62043c55f0b35 0x1b04342495f91c2 0x161411f856692c3 0x8e415945678afa) (w 0x251e4a384dc92c7 0x134a4b2c53b0af9 0x259e2be8581039a 0x233a4b4c1c50971))) (q (q (w 0x1b2c2ca439d873a 0x24b431045bf8b7e 0x24ba467c2dd000a 0x672496c1ff040e) (w 0xa5c2ce48c99192 0x1bc422e86ee92d7 0x1e7422e879e92db 0x25c62de828492df)) (q (w 0x25ce3cf84570f41 0x25d63cb82610e15 0x1a8a246c49b0919 0xcfc21649778cee) (w 0x25ee1e1842a92f3 0x16024bec34306f9 0x6724bfc57d039a 0x139428545af8b5e))))) (q (q (q (q (w 0x165c299836103de 0x21d423749818b36 0x30c0a8498382a2 0x12d4247498588be) (w 0x168c43c8576896b 0x11ba4c4c53d130f 0x23ec36b498b90f6 0x263e2d1841d131b)) (q (w 0x233a4c8c44f086a 0x12f24c9c327065e 0x14ca4cac31f0632 0x1641a649978916) (w 0x6b24ccc42b084e 0x25fc2cb823d03de 0xa9c167499b8b02 0x219e43382ce933b))) (q (q (w 0x11d423c81830751 0x14a24cfc2e305c2 0x19724d0c4e30502 0x269620e89a38b7e) (w 0x14cc260853b0ae5 0x23a423949a7896e 0x22c432249a987ee 0x233a1cbc39705ba)) (q (w 0x12b2322c3b7075e 0x1b6c2d148b18366 0x1a1c4d6c6a11357 0x19ac2f388b10d0f) (w 0x118406780050b62 0xfe4064832f05e6 0xddc00c84c50c8a 0x1a1431f84ad094e)))) (q (q (q (w 0x1b6c36086a10ca6 0xcbc17984610db2 0x3f42104461864e 0x21d423949af865a) (w 0x26c607d815090eb 0xe024d9c4350841 0x18e2028c05900a2 0x1419b85b30c2a)) (q (w 0x26de28084ea936b 0x25dc33a49b9867a 0x177e2ef819c8ceb 0x16541ed82331191) (w 0x145a4bbc6cb0b1e 0x13524ddc4c5072a 0x58416749bd8aaa 0x270605e872a937f))) (q (q (w 0x25124e1c1850dd1 0x173c12749458d76 0x271e26184a6938b 0x145a43ac87502a1) (w 0x237c0a849c98722 0x272e0b8872a91bf 0x11ca4e6c38d08e5 0x1b4c36a866d0722)) (q (w 0x19ac2f349cf8b46 0x274600281b30b62 0x1b643608685138d 0x4fc39549d38b46) (w 0x163c2c8843d052e 0x168c36e865693ab 0x21724ebc3f70dbb 0x1b5c2d149d9912e))))))) (q (q (q (q (q (q (w 0x1d344ec879893b7 0x277e156872a93bb 0x278621a84370f62 0x1d324f1c4351315) (w 0x1b3c36b49e582da 0x27a62d189e78d9a 0x1ec421a89eb8b1e 0x11c24f6c53b0ab2)) (q (w 0x18ac16e49ef8722 0x584076870a8c57 0x1b2c2c849f181c6 0xc425c49f38daa) (w 0x6844de84b713eb 0x122c29985590a1a 0x5ac4ee49f785c6 0x13d20b5c74d08b6))) (q (q (w 0x1e9c4b349dd8902 0x27ee2aa896693f3 0x143443f81ed13b9 0x21542bc49dd8f4e) (w 0x21563d484c3094e 0x224425349fd926e 0x27fe03c83aa9123 0x163a500c55513f1)) (q (w 0x1ec421a846d116a 0x93a501c53b0ab2 0x34412d86a10c02 0x145c3a680e90d3e) (w 0x130c03c808b0112 0x2261c387a90756 0x222045c29d0f31 0x2260fe846309ee)))) (q (q (q (w 0x2b4009807d01bd 0x224385407d8eda 0x4c44f80a902d6 0x2263a680d10eda) (w 0x224074c06f0dd1 0xda43cb807d13fe 0x1f623187af0f3e 0x86c044c0e90025)) (q (w 0xb8c3b6853700fa 0x13dc1c389171406 0x2804185837d070a 0x3a61d086e880fb) (w 0xc2c1be807d0f46 0x224203ec7a112e6 0x195a0b5c4c30722 0xa742df46018cee))) (q (q (w 0xaf42d187990da6 0x279c2ca45bf8e9a 0x12040b546578b46 0x116417989ed0a66) (w 0x3444eb416b89ee 0x78e0f1889e93db 0x5ae3d7816b0f3d 0x27724ffc17d0751)) (q (w 0x2776171853b0ab2 0x27f2501c79d05e6 0xbcc50185330902 0x27ca4fec7a90f3a) (w 0x27ce2d186d3053a 0x1ea2343c687094d 0xa744b849d393a6 0x168c3a686df0216))))) (q (q (q (q (w 0x12044e94a038582 0xbcc22c89dd0a66 0x1e743cf8a010f5e 0x27763d487a100fa) (w 0x7b427a84810d0d 0xb8c3d3850d0986 0x1e7422c86878ab2 0x11de0c28476940b)) (q (w 0x1a6428b83870dd2 0x130c25386830daa 0x27064e083e68d07 0x12043414a07887a) (w 0x101c3858a050a66 0x1ebc17984f713ba 0x1e7c500816b0f46 0x1ea43d0807d0f3a))) (q (q (w 0x87c00681e480fb 0xa242de86de82d7 0x109c03e49dd8b46 0x282644587a880fb) (w 0x163a505c2bd0e99 0x1b4c21e86d50d96 0x7c409f85a30e56 0x4c28680b103de)) (q (w 0x13dc3d3876d068e 0x1b3c4ed4a0d8f62 0x1644f489d4941f 0x25cc506834b009e) (w 0x14e417184f70f42 0x15643d883e50a76 0x10aa4eac4e50a66 0x14e44ea834911e2)))) (q (q (q (w 0x1f603e84e50eda 0x130c439869d0a2d 0x24dc2bc469d8f52 0x18124eac6bb11e3) (w 0x93c36f86058c3e 0x3141328a0d8b46 0x284e1c385169423 0x1a74174838706f9)) (q (w 0x14ec3d484f70d0e 0x1eba34ec5550f5e 0x1e7417985550d0e 0x160a343c7a90d3a) (w 0x280c3cc469d84e2 0x14dc0fe8219142b 0x1e843cf89730d0e 0xe04015837c942f))) (q (q (w 0x286e43d846c9433 0x287e50c8a1d870e 0x1e7417989ed0b7d 0x1e5c27b8435143e) (w 0x28860748a18943f 0x28844fe89670f5d 0x285c50f87a30d0e 0x1e843cf89730f4e)) (q (w 0x245a343c7a900fa 0xbcc50249fd9402 0x15543d78a210f3a 0x101c341870a940b) (w 0x1e7417989670f5e 0x281429984811442 0x1f43cf84f70f4e 0x1a1c4fe87a30f52)))))) (q (q (q (q (q (w 0xaf404546838f42 0x42c4b8408b8e9a 0xb042d1874d0dbe 0xa2c11c8799043e) (w 0x7f43b6859b052e 0x156429b80090d0f 0x1a0c3d8897300fa 0x21e42ba407d8f42)) (q (w 0x1642341c9370b46 0x1e6243cc5a313ce 0x130c341821913e6 0x1ebc3d889730d07) (w 0x14e429d85550ab2 0x13dc03e84e50a66 0xa84142407d8f52 0x279e213807c92e3))) (q (q (w 0x1ebc3d8896f0d05 0x14e429d85550ab2 0x279c27283430a66 0x1f63d484f700fa) (w 0x1a0e28b867508d9 0x7924eac6d513a9 0xd1c44349e7852a 0x12dc25c8309038a)) (q (w 0x6840f689bd09ea 0x27dc171850d0916 0x156429c876d0f4e 0x1f603e848b0a66) (w 0x1940b080950dd1 0x25de4dd8976910f 0x1ba44dec0790e99 0x1a644bb846c93e7)))) (q (q (q (w 0x168c36986d50cda 0x1ea43d2876b0f36 0xc2a4bbc79d0722 0x25dc4fbc37d1432) (w 0xe0450c808892ef 0x113c4bb40898eda 0x1e44f249fd886a 0x13dc4fe4a058dd2)) (q (w 0x1ec41b2836106a2 0x1e9c03e82e70a02 0x14c0f181e493fb 0x1cac0bc874c942f) (w 0x168c4ea86d2943f 0x27f423a87a293ab 0x1f43d382e706ca 0x28861b2847493fb))) (q (q (w 0x15c4f34a2385ce 0x27f421387a093cf 0x1e9c03e82e706c2 0x6ec0f1816a93fb) (w 0x133c25b84b90062 0x13d411d81ad0ad2 0x27f424585330a72 0xb9c1b085010a0a)) (q (w 0x1f63d3876d00fa 0x1c2a0b5c4f712ed 0x10d40b5497784e2 0xd4428083650f62) (w 0xf844b349fd889e 0x1e9c4fe8a2585ce 0x26b434f4a2780fa 0x27f43d149ad8a2e))))) (q (q (q (q (w 0x145c4af83f093fb 0x27c24afc39105e6 0xfd4239825b017e 0x1b0c32a86730af2) (w 0x19ce28b869f0d42 0x257c3ce89f7070e 0xb9c1f1879f122e 0x289c3d784c313fa)) (q (w 0x1f41d684f70f4e 0x1b0e3d1844f0f52 0x27c603e83e113f1 0x21fc42a82310a9d) (w 0x19fc35a82e90912 0x18a403a866b0706 0xe541c982dd0dd2 0x1e943b5879b070e))) (q (q (w 0x4c4c886730f52 0x130c4af879d068e 0x1db44f887af122e 0xeb427b84d70a32) (w 0xf1c1e88325089e 0xd84173879f07c6 0x1b0c3d4807d0f4e 0x221c1bb46738f46)) (q (w 0x1b04336863d08e6 0xfc432786530daa 0x5aa361c39108a2 0x79408f872b088e) (w 0x1db429584f500ae 0xd44282842d08a2 0xd9428087b106c2 0x1e7c3d383c305ce)))) (q (q (q (w 0x1e8c03e86730f42 0x215606881508a57 0x187c08c85d50e9a 0x119c22386df0e56) (w 0x11443cb816b0b46 0xbcc361842d01ea 0xd841a889f70f3a 0xd941b385010f62)) (q (w 0xeb43d1879f0f52 0x19cc3d083c305ce 0x14ac34e87a700fa 0x224426084030e16) (w 0x18a4335867f0912 0x1b0c1ff83fb05ba 0x146426b879b075a 0xe4417987a50ed6))) (q (q (w 0xd441b389f70f3a 0xb9c3d1836106ca 0x1e843cf87a70786 0x13dc3d4807d0ce6) (w 0x257c4fb879c82d7 0x5ac3d789170986 0xb9c228836106ca 0x19cc3d083c30f3e)) (q (w 0xeb427b87a70f46 0xfc20b5c7a900fa 0x2884512452b8dba 0x17563d3807d02d6) (w 0x1882339c8890af1 0x188616e867b0d8e 0x5aa34ec9c30e15 0xc944d246c39442)))))))) (q (q (q (q (q (q (q (w 0x1cac48384f5087a 0x21fe23a816a8dbb 0xc9c24484050c41 0xbcc1b9889107e2) (w 0x195431d80e90f3a 0x1a7c34c86a10daa 0x1e7c43f83870a2e 0xf441e187a112e6)) (q (w 0x1e6c26186c305ce 0x14643d387a50ed6 0x1f41d684f709ae 0x1ea42ea87af02d6) (w 0x59c09c872a82d7 0x52c21145d582c2 0x33c064899306f2 0x197c329863f07f2))) (q (q (w 0x1b6c36786c10d42 0x1602310c6d70db2 0x7242c246c384aa 0x6b243fc4cf0972) (w 0xf842ab82e70a0a 0x122c43f8581110f 0x224612a85349113 0x257e26781bb0971)) (q (w 0x266e2a9899b0b35 0xf2a4bbc9770f2d 0x27c629a89c3816a 0x141427a89e70859) (w 0x122c1e182e706c2 0x189631282dc93cf 0xa2c0f8813f0db9 0x6b41f18291051e)))) (q (q (q (w 0x95411b83cb043e 0x25cc4438535016a 0x13dc20a887f1112 0x1ec40b5848b075a) (w 0x1db43d3807d1336 0x12e40de801284ab 0x13d421684cf00ae 0xb9c29a8361110e)) (q (w 0x1e841e183c913ce 0x1f43d3876d04aa 0xe0212ac16b0916 0x1e7437485d5137a) (w 0x11bc20f839101ea 0x1b54337865d08da 0x163c36686cb0d9e 0x1e9c29d85690486))) (q (q (w 0xa463d88435089e 0x27c22eac3911435 0x122c20a83ad0522 0x145c34d858e8523) (w 0x6ec0f1821e8cbb 0xd9c48b82908d37 0xb9c1b0850106ca 0x5ac03e84f70f4e)) (q (w 0xd1c184429184aa 0x12dc25c80310026 0x6840f684d509ea 0x84c18381c48d9b) (w 0x13540d684b70972 0x12e4183869a8dbb 0x1a6e0d1848b096e 0x1b541c3866d08d9))))) (q (q (q (q (w 0xba41f8864f0112 0x1b7434d81cb097e 0x13d422787a70eda 0xc418440898916) (w 0x222625b88878972 0xe44341899b8982 0xc1c25f49bd8f3a 0xd1c00981bd13f3)) (q (w 0x26f436e8089037b 0x1e7c22783ad09ee 0x1b341f08535122e 0x95403e8291078e) (w 0x1db43d3816b0916 0x19b40b084728113 0x13436a83870272 0x4c327838100ae))) (q (q (w 0xba418383f1142e 0x13d434d81cb097e 0x122c36e81bd0916 0x1a8432a83f0809b) (w 0x145c25f869f05d2 0x222426084d50396 0x1cac026879d0722 0x14d43668089086e)) (q (w 0xf8c1f0879f122e 0x1e9c3b68291078e 0x122c03e83ad09ee 0x136227825502d6) (w 0x22625b888f097d 0x266a0dec4c10a2d 0x14ec00985731432 0x279c216853500ae)))) (q (q (q (w 0xd8427a83650792 0x1aec24583c305ce 0x11441f8864f0daa 0x1343d0879f122e) (w 0x1ebc03e83ad0eda 0x122c12a808905d2 0x1822026c7a702d6 0x18261438291941e)) (q (w 0x1e9c0268a230f45 0x14d4343850c809b 0xb8c1e383e10d9a 0x25cc03e876d009a) (w 0x5ac3d3848b082a 0x13544fa404d84aa 0x15a402b81a30026 0x140429a84f5085a))) (q (q (w 0xf2417389e706c2 0x22402687a10786 0x1f43d3876d04aa 0x1a72026c16b0916) (w 0x241c167407d880e 0x956085808a82d7 0x165a327c29d0505 0x154c4b346878aa6)) (q (w 0xcfc213469b8f62 0x11d234fc7a10d3b 0x42c14446cd873a 0x21644fb46dd8f32) (w 0x32c1fc4859867a 0x12b40d886451326 0x18a4335867f0912 0xffc1fd832f05ba)))))) (q (q (q (q (q (w 0x1a1431f846d109e 0x1b04350866d0ca6 0x1b4c36c86db0daa 0x168c1c882f308a2) (w 0x1dac3cd88590f3a 0xb9c1a884d70f4a 0x11443cb87a90f4e 0xb9c34f84350f3e)) (q (w 0xcf44fb488f8f4e 0x279e173839d137b 0x1e624fac38708e9 0x92c3a6864f057a) (w 0x6c432283f901a2 0x74425384ad098a 0xcbc27584f10902 0x18fc4fa8373064a))) (q (q (w 0x1a8430886530d0a 0x1b6436d861f0d82 0x1dac3cd85a30dbe 0x1e5c17383510f4a) (w 0x279c3ce82f312de 0x1e9c28c888f0f46 0x1a7c3d4804d0f3e 0x1ec2327c7a705ce)) (q (w 0x193e026864f0d0e 0x22c4447c0190959 0x19ac33f85e70912 0xffc1fd82dd0c52) (w 0x1a1431f846d06ee 0x1b5436086a10cda 0x1e6c36986d90db6 0xbcc22887a50ed6)))) (q (q (q (w 0xe1c47c48b18722 0x1e74336833d13ee 0x1b4c458816d0daa 0x10d416085a30e9a) (w 0x1ea41a884d70a32 0x1a7c3cf8451048a 0x22c632787a705ce 0x1ba247cc1830dd1)) (q (w 0x283e23a89fd8746 0x14e41b9848108c1 0x280c35081fd0c7e 0x168c3a687990db6) (w 0x1e6c16082b913ea 0x193c12287a50ed6 0x279c3ce82f312de 0x1e7c3d388b10f46))) (q (q (w 0x1e9c173869f0f52 0x1082230c7a70d36 0x23e423f463f8216 0x18a416e464f870e) (w 0x1a6e24085328c53 0x1a1443984a70a76 0x1b6436a86c10d76 0x15a234fc4c30da6)) (q (w 0x1a8629985390476 0x1a7e3d4869f0b45 0x21643ce82f3089e 0x1e843d787a9122e) (w 0x1e8a36dc69d0f3e 0x1e9c17386db141e 0x1afc2b9446188c2 0x1b6e49b82ce8d7f))))) (q (q (q (q (w 0x1e6242cc16708dd 0x22c608580fd13be 0x11824efc6770cc5 0x282c3cc49f59402) (w 0x280e068824e9403 0x285e3d4888b0f5d 0x288e29d89f5122e 0x101c135890710cd)) (q (w 0x267c1d481850e16 0x11e40b0847505c6 0x11d43cf80e9144f 0x1ebc51187a31453) (w 0x11842ac853b13ea 0x25cc446896e9447 0x1b72511ca231457 0x1b760fe81d1051e))) (q (q (w 0x1b743cc808b0505 0x1b760fe81d1051e 0x28443cb82b91429 0xbcc4e987ae9423) (w 0x4045004a158f52 0x2f41f34a2d81fa 0x108451689c087cf 0x1b742788325140e)) (q (w 0x187c36786110cbe 0x168c38586df0dae 0x118429b81fd1422 0x1344fa8a230f5e) (w 0xa4414244618f3e 0x18462cb87b08523 0x1186511804d08c2 0x22343ce8a150f3d)))) (q (q (q (w 0x12044fa84610f42 0x11865158a230a66 0x13b4275805b0695 0x270650283808c3f) (w 0x18424fac5590b2d 0x263420f4a07886a 0xbcc1b9498d8b46 0x2856179884e9423)) (q (w 0x7940d084d51111 0x16c1a5842b052a 0x68426a8968852b 0x227c00981e50436) (w 0x22414a8969860e 0x14e429982e30aaa 0x7ac0f2429580b6 0x1db414a428d851a))) (q (q (w 0xd7c23a42958f4e 0x1e9c14a82e71447 0x118447b848b09d6 0x13042b94295809a) (w 0x28ae3d78889122e 0x213c31d86d50d76 0xba4192879d0c77 0x2244b487a70112)) (q (w 0x25a602d87a70eda 0x198c2c982551365 0x183c36a86770d96 0xa3c36e87990c0e) (w 0x25a212ac435089e 0x14e429d88f70aaa 0x13424584eb0a66 0x181e14a87a308c2))))))) (q (q (q (q (q (q (w 0x1e9c04482e90c75 0x9543d8463b8f3a 0x14cc29d863b0aa6 0xcfc19e87a10a72) (w 0xa543d1860705ce 0x122c27583250f4e 0x956026846111ee 0x3d439588f90275)) (q (w 0x197c20e8423087a 0x1ec42d186d70d9e 0x16c192828d0b3e 0x1db429884ed09d6) (w 0xf8c3d083ad009a 0x9543d382e707c2 0x58436d87ae851b 0x11e42be808b0582))) (q (q (w 0x130418b86210e9a 0x194c34283f1094e 0x1b6436a86c10c2e 0x1e6c17985a30da6) (w 0xa563d487a50ed6 0x1e74230c0e908e9 0x1e7c1d682950c0f 0xb9c1f083d112e6)) (q (w 0x1ec43d084810f4e 0xf8414685350b2e 0x95402687a705ce 0x66c246428d92e6) (w 0x88e0cc8222852b 0x15920e2c1950389 0x66c248448d8942 0x7960cb81e48923)))) (q (q (q (w 0x7a20f3c19703cd 0x6540e341e9832e 0x8960cc8224838f 0x87a110c1990441) (w 0x12842b4421f8332 0x142e24f850a8acb 0x1352269c49d09a5 0x127c28644d5893a)) (q (w 0x142624f85088a1b 0x20a2b4c1991155 0x63c0eb407f80fe 0x75e24c854e8107) (w 0xce217fc2d105fd 0xb4c19b433985a6 0xcd61698334866f 0x1542265c4950995))) (q (q (w 0x12642a6454f8932 0x8460c882108a9b 0x6ca107c191041d 0xb541e041b3831a) (w 0xef616a83bc8783 0x7521dfc2d5077d 0x6340da41d5831e 0xbf616882fc836b)) (q (w 0x121a17dc2d105f5 0x64c24244878326 0x12260c98488890b 0x21722a8c4551151) (w 0x113c4d9462188b6 0x194e0c888a28c77 0x26a232fc2d31369 0xb4c4c9466388a2))))) (q (q (q (q (w 0x1b0622789e28d0b 0x21d2322c2d50c89 0x16c400246d388aa 0x16ce2d980048b63) (w 0x122d4c5a90009 0x16b400245ab8b56 0x16b62eb819c800b 0x6722ebc5d90339)) (q (w 0x17740ce45d98bb6 0x8d62fc8234833b 0xb722edc62305b9 0x1b7c2d142dd8c4e) (w 0x8d636782348b47 0x19ea2e5c6770b95 0x1b1c31645dd8d8e 0x178e36385e28bf3))) (q (q (w 0x18d22f4c6c70bd1 0x1b242d446238d92 0x175e36485d68b53 0x1ac22edc6c90bb5) (w 0x1ae42d546278d72 0x176635c85d88b57 0x19f2312c6b90c49 0x1a5c002462d8d2e)) (q (w 0x67634b819c800b 0x192a16ec69705b9 0x19ac2d846358cd6 0x18a633586288b63) (w 0x17ba2e2c6150b89 0x18542fb45ef8c2a 0x16ce30a85b28bef 0x4a0cac1950025)))) (q (q (q (w 0x62c009419b8336 0x65e0cb80128317 0x4a0ccc1990025 0x1d2c009419f833e) (w 0x192e3c280128c2b 0x4a335c78d0025 0x1e2400946778f22 0x2e00581ac8027)) (q (w 0x6b2007c00f0359 0xb5c24340118022 0x121616b8484835b 0x6b2243c2d70911) (w 0x124c24241ad8926 0x121e2498486890b 0x2152244c49b0921 0x117c4f6449188be))) (q (q (w 0x19f6477889c8cf7 0x95417383c30519 0x162c28b428d8f4e 0x10141fe86288d2f) (w 0x96612c87968d63 0xdf2146ca0f0519 0xa3c2b446b985d2 0x22425f85810386)) (q (w 0xd2c0cb8535060e 0xb9c1e183c707c2 0x95447b8a2300b6 0x13424584eb0f4e) (w 0xcb4508428d851a 0x13dc27c86108d8f 0xa343d584c30a2e 0x26ac2dc8a250f5e)))))) (q (q (q (q (q (w 0x1ea43d382e707c2 0x1b3e08089708d93 0x1b5614682950a65 0x15642aa8a290f5d) (w 0x1e9c17386d50a76 0x1b5e16385748dab 0x21dc47586bb0b22 0xe1c36446d993b6)) (q (w 0x1b2636a897308ea 0x240c142893f0b21 0x23f409281190f32 0x1ebc27c84c30db2) (w 0x14ec2ac85550f62 0x14e429980f503fa 0xb9c36483c312f6 0x1eac3d482950f4e))) (q (q (w 0x2c0cc46c9851a 0x21dc4a246d5801e 0x1b7614d82ce8db7 0x185a36fc3151191) (w 0x283c364474b90ee 0x17d62d885f48d93 0x1db62bb88e307e9 0xa6c3c2c0fb0509)) (q (w 0x14d41f085388f13 0x26ac349893a8f1b 0x21560a9874c8f23 0x1ec2086c10d03a9) (w 0x137427b85971276 0xcb424089ab0d26 0x1e7c1b48a2690bb 0x15642aa87af10eb)))) (q (q (q (w 0x26643d0885d0a76 0x1e9c17387ab06d2 0x7bc285485d851a 0x165c451c59b113b) (w 0x181e42e86069153 0x1e723c8c7910f55 0x15543d7853b10ea 0xb9c30385330ab2)) (q (w 0x181e23a80e90f4e 0x1dec2f6810d0b49 0xbd4175835d0c52 0x138c20e84230082) (w 0x277c1ba837309ba 0x26ac34a88bd0d26 0xcb43b5879b0f4a 0x3fc0828a1e821b))) (q (q (w 0x19fc17a803f0b62 0x6b41ba83730846 0x1a5408688bd13be 0xcb43b5879b1356) (w 0x128c3d585190f3a 0x11d41c3879f07a2 0x1e8423a80e908f2 0xb9c30383ad0786)) (q (w 0x3fe14686c90f4e 0x25cc47e81590855 0xa361e1897282b3 0x3fc146815908f1) (w 0x16ca07fc7a705ce 0x5540acc0cf0192 0x16544628420851b 0x181e150843d0202))))) (q (q (q (q (w 0x233a364c2e90111 0x1a6a42ec2f505d6 0x268c4d7469b875a 0x16243958907087a) (w 0x3fe50780fe90eb 0x14e2455c4811335 0x60c23d48c58902 0x21d643a874c91c7)) (q (w 0x1932477c0610129 0x2c48548fd8b66 0x14da483c00f0022 0x2fc0af493f875a) (w 0x25a644b8150928b 0x195e3d584f90cad 0x25c626f80490669 0x3d44b9c3ad0855))) (q (q (w 0x266e44b89849327 0x5aa4d1c9e90b25 0x1874167416b8c3a 0x1db6062876c9353) (w 0x107a4d9c74b059d 0x23ec2c986cf0a3e 0x21dc4ed86cb1186 0x21d24dac1010542)) (q (w 0xae43cc487582fa 0x1c2c07e899a93c7 0xea40be81850e9a 0x23e439580e902c2) (w 0x23e63cf847508f2 0x27b627a81ed0a19 0x2243d44a1189d6 0x288e06283f4943f)))) (q (q (q (w 0x28962cb84f70a2d 0x289e1ba803f0845 0x148a3b6c2650ed9 0x28b62408a298a76) (w 0x15ca517c6290d15 0x15da455c5231156 0x187435d82cf1292 0x1e5a518c65911c2)) (q (w 0x5aa519c2b90182 0xeb41fa86591462 0x9ac4cd80f50856 0x6143a6870b0186) (w 0xb9c1d4899f02fa 0x1e7c03e81610f4e 0x11d4074847908ea 0xba41798a1e80fb))) (q (q (w 0x2864485416b8f4e 0x21e2028c42500a2 0x1f43d7465989f2 0x25a203ec8f90f42) (w 0x25ba0b1c0c302c6 0x184243cc47501d2 0x21e403e48f989ee 0x21e627e88c880fb)) (q (w 0x25be09181211215 0x11d24cdc4f90a2d 0xed43cf4a1f8752 0x28d62af88a89463) (w 0x28cc3cc4a378f62 0x3f421e89b512d2 0x1b3e2de86ce936b 0x1cac3a689b50e15))))))))) (q (q (q (q (q (q (q (q (w 0xea44cf817d030a 0x3fc3d6847902c2 0x1e843d382e708ea 0x140c11e8906936b) (w 0x25fc2c085970b36 0x1ec2519c7a70abe 0xb9c03e8a33136a 0x13e443a49b58f4e)) (q (w 0x11d43ce83a9133e 0x28dc23c87a705ce 0x1eac3d382e700fa 0xbf243ac7a1136a) (w 0x21d24dac5b30c62 0x278c4ba487588c2 0x58c30b82cf01f6 0x21dc3a6870b054e))) (q (q (w 0x267c0be81850e56 0x11d423c81610752 0x28cc3d887a705ce 0x1e9c173807d0f3e) (w 0x145c4ce88f882c7 0x58450f81830e56 0x160412d8475070e 0x1a6403e857d0982)) (q (w 0x26641f088770c2e 0xb9c43a847902c6 0x12444bb407d8f4e 0x21d62af859682c7) (w 0x1f623a80e900f9 0xdcc1d68325084d 0x1a5446d864107f2 0xd0c50848f99196)))) (q (q (q (w 0x25de29d858092eb 0x27fc47f49e384b6 0x11d4074847508f2 0x14f4308407d80fa) (w 0x27f403e40e98a76 0x1236120848c8c23 0x22aa308c61108e9 0x282446586a910ca)) (q (w 0x165c246859c9157 0x166c026889c891b 0x1e9c1738559140e 0x22761c887ad1436) (w 0xdd417a80410c89 0xcb408684e3109e 0x1a441c8876b0f4a 0x43634a864113b6))) (q (q (w 0x4343d5848b1455 0x10c4314867f035a 0x22ec2b9846d0992 0x1e7c465869510ca) (w 0x1eb43d7879b0f4a 0x2824251879d0722 0x1e8444e83510f5e 0x1941ba49fd8f3a)) (q (w 0x1eac374832d012a 0x281c1b3850106ca 0x1a5432088bb08da 0x22744fe853b0722) (w 0x241a44ec7a10f3a 0x22743d849078f4e 0x27864f0859c913b 0xbcc3d4848b02d5))))) (q (q (q (q (w 0x5ae12a83ad07e2 0x16ca455c0e91155 0x108c02289fd813a 0x16ca4ffc32d09c2) (w 0x14a404f8685144e 0x22ac27b89ff090a 0x10c4314862b0cfe 0xbcc17582f50866)) (q (w 0x22ec1f883f508da 0x1aa447d86910c82 0x232c4ed869511b6 0x1dac3cd87a50722) (w 0x22ae3cf83b50f3a 0x11b24c7c32d131d 0x22ec1f8841d06d6 0x276c34a88db11f6))) (q (q (w 0x22ac3d149ff9196 0x6c17f48ab8f5e 0xe441ba884f140f 0x286e2a085de9423) (w 0x1e5a50fc069119d 0x289e16087990412 0x22724ffc3b513fd 0x22763d087a31156)) (q (w 0xfc00d85b30c61 0x213c1ba8a110776 0x22ae1c8841d0842 0xeb427583250839) (w 0x2272515c2550916 0x108a44ec7a3122e 0x18bc5034a379342 0x11942ed837506e6)))) (q (q (q (w 0x5cc3854a39881a 0x28f60b982ce9477 0x14942ba84c30909 0x19fc2ef822b045e) (w 0x163c2c984fd0c52 0x2194475840d0812 0x232c4ed85d50d52 0x10d429e89390a7a)) (q (w 0x28e251fc9db11d6 0x148c4c383b5082e 0x177c242854104d2 0x130c26486290cfe) (w 0x1a5432083910a2e 0x26ac2dc88cb0d52 0x2272520c4310866 0x28fc20a846306d2))) (q (q (w 0x1e943cd876b0f5e 0x1c2c0bf86e8913b 0x11cc21b840f0e56 0x13fa521c16108e2) (w 0x2916186879b0f4a 0x2902523c9170ba9 0x1e6c3b58a3f148a 0x22ec521889d0f4a)) (q (w 0x10cc3d783910d2a 0x28da51fca470862 0x1040ea85b30776 0x28e417b848309c6) (w 0x28fc196884f06ea 0x277c320876b0802 0x276c34888cb0d52 0x10cc31285eb0c56)))))) (q (q (q (q (q (w 0x2274186879b0f4a 0xe4434a88bb1486 0xeee52384310f5e 0x21945088a1b10e5) (w 0xfc4fe4a119196 0x28441da83f50846 0xcb442783750036 0x18ac31783bb147e)) (q (w 0x10cc21885db0c52 0x290c44e830d148e 0x190430089df1176 0x1e6c3d283910d2a) (w 0x187a1ddc7af0ed6 0x281c1b9489d85be 0x227451549fd86ea 0x1a8244ec4150916))) (q (q (w 0x5c1bc4a078916 0x1eaa508c2f507ee 0x122c2754a3790da 0x15e411881d69473) (w 0x105c4274a3f8ae6 0x43451b4a4187e2 0x19fc3d687a9035a 0xbcc3cd87a50c52)) (q (w 0xb743598a3f0982 0x190452082e905d6 0x232c34a88db10ca 0x10d4219879b0f4a) (w 0x291c3d7879f0862 0x14d2086c9170776 0xd541b943bb8ab6 0x5c2d94a3786b2)))) (q (q (q (w 0x290e1bb83730086 0xfc41fb80a10781 0xfdc1dc8a42948b 0x19a431282eb07e2) (w 0x57a523c44b0cca 0x29260a4874d0232 0x2841e08a430c99 0xbac525c3f107ee)) (q (w 0x1945244a4d871a 0xb72524c0bf02c2 0xeb43248255061a 0x1e6c3d283f1148a) (w 0xf0c12a4a4f8f5a 0x242a528c7a705ce 0x8a42ef4a53815e 0x18a433f84850a4a))) (q (q (w 0x14f44c485730992 0x295646588650d52 0x295e28b858b0ae5 0x1eb452782e910d9) (w 0x1e6c3d284d714aa 0x1ea446588db0ed6 0x2966166898894ab 0xcc42ef88a703a9)) (q (w 0x29640d6879109be 0x1e9452a87ab09f2 0x276c47586910ed6 0x18a42f584c30cfe) (w 0x295c26084c90c4a 0x1e6c3d28443087e 0x26ac2dc88cb10ca 0xe4434a88bb08e6))))) (q (q (q (q (w 0x1e940b88a4694ab 0x241a523c76b0f36 0x166c2818a57855e 0x12f40dd853b01d2) (w 0xfd428f824f0f2e 0x1cac1ba82e91492 0x291c2228355146e 0xb344c385790982)) (q (w 0x236c2d186050f42 0x11cc32088cb10ca 0x1ec41c886951176 0x96c078870a81d3) (w 0xfd42bc80bf01c6 0x12dc1d684c10642 0x122c174816b134e 0x1e6c07487ad1496))) (q (q (w 0x232c43288db0ed6 0x22ec23981610c82 0x245c52a83910d2a 0x38e08687af0f3e) (w 0x1374524851b07e9 0xd741aa872b06ea 0xb344c38a47088a 0x1a4446588db0f42)) (q (w 0x22ec239864113b6 0x112a074c3910d2a 0x5c40b5c6250cca 0x14ca4d3c79b0f4a) (w 0x292424083f5075a 0xd54395837509ba 0x14ec4d3844506ba 0x1eb452682cd130e)))) (q (q (q (w 0x1ea407187ab01d2 0x232c46d876b0f36 0x11cc32089db0d22 0x29541c886951176) (w 0x1e843d7879f122e 0x146c52540e3821a 0xbcc43989d307e2 0x1dac3cd80e30946)) (q (w 0x245c3cf810d0f5e 0x232c43288db0722 0x10b2071c6950c82 0x21c40e1874d12de) (w 0xdd419284bd126e 0x15cc1748a490982 0xfc41fa8a09130e 0x11041ea83dd0e56))) (q (q (w 0x190445d847301c6 0x232c34a88db10ca 0x1ebc3cf89170722 0xef2071c10d0f42) (w 0x29e2928523014e 0xddc1b980430671 0x4361ae84fe81d3 0x13fe26184bd8a2e)) (q (w 0x24de1ae835509b9 0x29424d3c5b50d19 0x38c2ea49d3867e 0x281c170825481c7) (w 0x245c0714a478f4e 0x7b416f850c81c7 0x122c51c84f5009a 0x464038815e9493))))))) (q (q (q (q (q (q (w 0x1c2c39586e901ae 0x1d340b0817302e2 0x29660a182c494ab 0x296e216805709e9) (w 0xc6c25c4a5d8692 0xae43cb4a5f897e 0x1d34223885894c3 0x49608f81250e56)) (q (w 0x54242cc067119d 0x13dc27545ff8bfe 0x21a643482ce94c7 0x299621680b30799) (w 0x299e171833f0d3a 0x11d4534c3a50dd1 0x14dc07a88d694d7 0x136c14148d78856))) (q (q (w 0x15242a3887889b7 0x29be2ca859314db 0x29c61a5800d0795 0x229e27c88a70bbd) (w 0x164a539c0cf0d09 0x4145394a758ade 0x29de20f83f9083a 0x29ac07186110f45)) (q (w 0x3fa071c0e30f46 0x21b43d440ff94d6 0x29e627e851694d7 0xeb42934a7b8716) (w 0x18a450d4a7d8856 0x2cc1a6842c9437 0xd364cc83cd001a 0xb3a53fc2ab120d)))) (q (q (q (w 0x1ada4a4c9871292 0x4643954a818b6a 0x11c4032844702be 0x22f445d80bf06ee) (w 0xbcc4d5869511f2 0x162c26585169507 0x10ac24283ad0a46 0x4642ee868b1506)) (q (w 0x1cac3bd862902ea 0xffc22384430e16 0x11cc238840307f6 0x1a5435485b91176) (w 0x1e941c888cb1356 0x1e8c071856b0f36 0x1eb43d884d70e9a 0x57c06b8a5282eb))) (q (q (w 0xc941a4837500ca 0x1c2c08c842b085a 0x5840b881730e56 0x1a2e1c889ab117a) (w 0x5d63a687a302ea 0x82427681d10505 0x16fc3cc879709ee 0x1d3404582bd0582)) (q (w 0x20a529c9db1186 0x11c2541c5d90bd6 0x123c5294a8590f6 0x5d60ba879e94a7) (w 0xb9c29384cd12c9 0x25962158979075a 0x464142829b0e55 0x230c519896501ea))))) (q (q (q (q (w 0x82446589db0d52 0xaf416087990f2e 0x2596071874d0f4e 0x25e607486330ef5) (w 0x28541ff82f306aa 0x254a543c3d90722 0xb043cc87970412 0x2a1c3cf4953857a)) (q (w 0x22ec1c8847108e6 0x1ea44d58695117a 0x1eb43cd87a512ca 0x1d324b2c4d70f42) (w 0x5d43d089650d16 0x132a0bac7a10f46 0x10fc221868b945e 0x145c2388473062e))) (q (q (w 0x26ac34a85b91176 0xe44517c4f912cb 0x15ac3cd87a50946 0x2a263d887ab01c6) (w 0x82414289930a51 0xaf416087990f2e 0x1372545c74d0116 0xeb419285230b16)) (q (w 0x1cac08c842b085a 0x22ec4f78a8d888e 0x276c34a86a90d22 0x2a243d484831196) (w 0x1ec43d5874d0f42 0x11c445a85949513 0x1eb245ac4470542 0x2a260ba87a31512)))) (q (q (q (w 0x14740d782cd0499 0x2a2c25c85910f2e 0x22e3a6808b0582 0x23ac2dc85170982) (w 0x26ac2db86a91186 0x1eac27c88cb13b6 0x2a2a547c3910f62 0x232c4ed86a91186)) (q (w 0x1eac54787a90906 0x1e843d68a890f62 0x2a260ba84890f46 0x289a545c0310389) (w 0xc944a34a27857a 0x251e215842d075a 0x2a2e25c8a8b096d 0x14ec14b84db0a49))) (q (q (w 0x145c27b85970b3a 0x21fc3cc8a8b0982 0x16e415e82c1144e 0x276c4d586a91186) (w 0x136e07187ad1196 0x3d408c89530e55 0x1aa44618691128e 0x1ea424188cb13b6)) (q (w 0x12243d6839109b6 0x1e8c54487a10f56 0x16020bac1750e9a 0x95c54544db84b6) (w 0x95e25c887f0b0a 0x2a261dc80c907f1 0xec41c6838910b1 0x2a241f8837306f2)))))) (q (q (q (q (q (w 0x11c242cc2f31422 0xddc0a48473150e 0x22f426b82f311f2 0xe4434a88bb1356) (w 0x284602b81e491f3 0x121407483e90a45 0x162c3bd85dd0c66 0x21c423883fb07fe)) (q (w 0x1aa445e88bb09fa 0x232c4d5869512ca 0x12da547c16d0722 0x2a3c3cf4a91899a) (w 0x1eb42b5879b0f4a 0x1ec426b81750f46 0x11b2547c0e30946 0x23e2549c43f07f6))) (q (q (w 0x1e7c3d0879b0f4a 0x1ea40ba87a311f3 0x19c50f4a8f951e 0x2a2442c837907f6) (w 0x21661c4838d05e6 0x15f2149c2931421 0x133412b8a11945a 0xcfc1b982e707d2)) (q (w 0x29942134a1f864a 0x28b450f8870945b 0x287e3d687a70f3e 0x287a532c23d120d) (w 0x167250fc3911466 0x241a48cc5031232 0x15f42c2856104ea 0xffc38584bd0982)))) (q (q (q (w 0x11c423983d90806 0x2a562c4879b0f4a 0x1aa445e88bb143d 0x38c46589ab0d2a) (w 0x246414984f4943f 0x287c47c87a88527 0x2a3c3d081750f46 0x1e940b6896491f3)) (q (w 0x2596251856b0f36 0x1a2a50fc29d059d 0x10aa547c517062e 0x13e44b24a978236) (w 0x1eac07187b10722 0x151410285249533 0x1e942f785b503aa 0x150c2c74a9b8ed6))) (q (q (w 0x137c54d862b087e 0x13e419883291376 0x120c3cd87a50f22 0x1aa443b86cb0d32) (w 0x1eac4ed86911196 0x1eb43d88a990f52 0xca647c81750f46 0x1804320885906e5)) (q (w 0x26140b1485985e6 0x2164192842f01ea 0x15f429d8523075a 0xbcc25384c10b0a) (w 0x16ec3b5879b0f4a 0x258434a80e30f3e 0x58e24188cb0d52 0x213c3cc83ed1361))))) (q (q (q (q (w 0x28b448383250556 0x16740b5855f0ac2 0x145c27b84fb0b2e 0x1e6c3d284c1099e) (w 0xf641c887a10b12 0xb3a42cc79f07fe 0x241c1a6850712d6 0x96c11f82750abe)) (q (w 0xda442c85850afa 0x38c3d087ab02ea 0x1e8c3cf84030e16 0x19042dd86990c2e) (w 0xe4423984710d2a 0x23e443b866d0652 0x1e8c0ba816d0f46 0x1ea40b681628653))) (q (q (w 0x5d43d187ad0652 0x58e3d088f90f56 0x16720bac33f136d 0x6d2194c5030556) (w 0xa4c216434d8bca 0xb8418f85668527 0x216628985948a0f 0x23e643b86cb054e)) (q (w 0x7562d685e903a9 0x58a4b5c4f90379 0x29a403e4985941e 0x58e0b18475130a) (w 0x261646586a90a45 0x14a24dbc4c1096d 0x135c2518485144e 0x18a433f8a53141f)))) (q (q (q (w 0x232c4c886a9064e 0xffc1da879b0f4a 0x58c21a89ff07f6 0x1a12529c74d0f5a) (w 0x29dc20f82f5020a 0x2644529860113be 0xed43b587a50d2a 0x10d44ff83fb07fe)) (q (w 0x1e8c3d681630f62 0x290c1fc4a538f3e 0x28c34282f50722 0x1dac25184850a52) (w 0x18a433f862b076a 0x29a63cd87a5064e 0x2a6628182b10b39 0x19fc2be84851451))) (q (q (w 0xbac25e86290982 0x2a6454a84671482 0x10cc21884370e56 0x162426b879b0f4a) (w 0x12f61c883b50946 0x10741ff83fb14d1 0x1aa425e89ff083e 0x1a64320860113be)) (q (w 0x21dc34a88cb0cda 0x1eb40b180e3076a 0x12f652987a309ae 0x148c483848110fd) (w 0x295a514c53b0ac2 0x1e7a520c59b12fe 0x14ec52044bd897a 0x18ac521809f0a4e)))))))) (q (q (q (q (q (q (q (w 0xfc41fc846507fe 0x1e6c3d283b505e6 0x1cac21884330ed6 0xdc0784a41886e) (w 0x29043cf4a5784ea 0x1e8c21b872b1532 0x18043208a5301c6 0x58c46586a90d2a)) (q (w 0x290625e87a90f5a 0xc9c31583911485 0xfe41ff83fb013a 0xbcc4ff841f083a) (w 0x1dac3cd87a5076a 0x1a544ef86010c82 0x241a4ffc7ad02c6 0x9d451d4a538ac2))) (q (q (w 0x15f42c28561120e 0x13dc28185170982 0x2a6e54c872a94d3 0x1ea452089ff0f3d) (w 0x1f225ec7a3097a 0x290a4ffc2e105c6 0x18a417583f9013e 0x2742520c67f0d02)) (q (w 0x27c00e824b065e 0xbcc1fc84ab06e6 0x148c2938a41090a 0x1cac32785170b16) (w 0x1e6c3d28439087a 0xcbe53d83b50ed6 0x145c32788f90e55 0x162e43b869909ee)))) (q (q (q (w 0x18a43a6867f141d 0x1e941c7836b14ee 0xed420e876b0f36 0xfe400b837686d7) (w 0x16b443c85a505d6 0x1514051836b0a2e 0x120429185290a86 0x1dac3cd87a509d6)) (q (w 0xc9420f804714f6 0x277c2c583b5083a 0x232c4b086a9065e 0x1a6434a86410c02) (w 0x1e9c2b384c110ee 0x12f407187b113fe 0xdae3d6816309ae 0x145c2a1838f0d09))) (q (q (w 0x27400e8a630b1e 0x123c17983f90956 0x1074192836b0f52 0x2584354832f083e) (w 0x1b2c320860113be 0x21dc34a88cb0d32 0x1e943d385670982 0x27fc07184d70ed6)) (q (w 0x1eb41da87b1097a 0x13b204ec79f02c6 0x28a429181eb0902 0x14042ce85970a76) (w 0x120430f432f80fa 0x14ec51485230a06 0xcbc16f84cd0afa 0x10541b488cb0d52))))) (q (q (q (q (w 0xed404e80e3097a 0x1e5a197c1630f5a 0x9b41b5c70b018a 0x9b62b0858104e6) (w 0x140c03e84d1120d 0x92c12c407d8a02 0x14ec2bd852703fa 0x1f42cb81af017e)) (q (w 0x130425583b504da 0x9bc13a836a80fb 0x40419284228497 0x7ac395879909e6) (w 0x140c2ce8a990652 0x9b42c2824b120e 0x1aa41fc807d076a 0x232c30089df12c2))) (q (q (w 0x1ea424782f30d2a 0x1eb40b183b5065e 0x1e7c04e80e3097a 0x13e428d865c80fb) (w 0x263c19687910722 0x1eac3d68163086a 0x14ec49c409d8982 0x21dc365824b8afa)) (q (w 0x58c21a87ab01c6 0x1f43d187b1013a 0xabc1588906813b 0x10dc395859d04b3) (w 0xed418888aa84db 0x13dc136898f0baa 0x133c1c8884f0a2e 0x38c3b5879b0946)))) (q (q (q (w 0x130404e87a3065a 0x277c32088770d32 0x58c03e87ab0d2a 0xbcc3cf426f8f5a) (w 0x1ea424184a70653 0x1eb4465896104de 0x9be260807d0f56 0x213c28b83130d15)) (q (w 0x1e6c3d284f70722 0x12ea197c4a30ad6 0x213c174826d0392 0x10c42198585065e) (w 0x9c451e870a84db 0x149413e82090f2e 0x15f42c2853b04b6 0x138c27b89e10f32))) (q (q (w 0x9b43d4848309ba 0x1a6432086a90d22 0x1a5446589db0c2e 0xcb424487ad10ee) (w 0x1e8c0b1807d0f56 0x27613780e3013a 0x1eac3d68a31131d 0x184404e816300fa)) (q (w 0x122412b80e3099a 0x137204ec0e300fa 0x1a441b984a70a1e 0x232c4ed864112c2) (w 0x1ea424183290d2a 0x1f43d5832d013a 0x166a03ec7ad02c6 0x27621b872b04b2)))))) (q (q (q (q (q (w 0x11ca0b1c4371535 0x18642c9426d82e6 0xca643f8a8a84df 0xcbe26689d31491) (w 0xf2429c436b8f52 0x12f60f7859a8977 0x272a2bdc4f70b31 0xb6c265458b84b2)) (q (w 0xd8421342db8a9a 0x1c2c201826c8c23 0xe444cd426d84e2 0x180421f8a4a8c33) (w 0xbcc34a85d50c82 0x2934345464f8722 0x193c2ea8a930886 0x1a6433683910c32))) (q (q (w 0x1a54300864110ee 0x1eac27b889c8cbb 0x277c1c886190a2e 0x130443b86950d32) (w 0x1e8c21a807d06d2 0x241c1398a3a8d17 0xe441658470913b 0x18a2455c53b0b26)) (q (w 0x10741ff83fb064e 0x14cc33f83ad07e2 0x120428c84d7090e 0xfc00c88ce91f3) (w 0xebc1db838d0712 0x263c363863b06f2 0x277c3208435065a 0x23e2363c2f30d2a)))) (q (q (q (w 0x12ac36387ab1156 0x277c4b082f3094e 0x1ea433686cb0c02 0x1a2c43b86951196) (w 0x1dac3cd87a50982 0x1a2e3d1843500fa 0x21e2363c57d01c5 0x175454983ff054a)) (q (w 0x1dac3cd87a50722 0x14ec2c785930cda 0x21dc365868b0d8e 0x1ec43cf87a3086a) (w 0x3a4179836a8d17 0x2a4c1ff86250c6e 0x135c1c885d514f6 0x1e8c071879b0f4a))) (q (q (w 0x1f434587a10f62 0x190443b86990cda 0xdae260879f0d2a 0x13041b586190f55) (w 0x21dc34c87b10f46 0xba41798a6a86d7 0x163c27e89788d8f 0x2a4c1ff857d0a76)) (q (w 0x1e6c3d283910baa 0x1a2c3d887a301c6 0x190443b86cb0cda 0xdac36384d70d2a) (w 0x38a455c07d0f3e 0x21dc36587b10496 0xdae45587ab06d6 0xcbc3d48a870c9d))))) (q (q (q (q (w 0x1e6c3d286190f56 0x1ec43d185190ed6 0x1a5432088770d32 0x1e84071836b0f3e) (w 0xcbe260807d0d16 0x293c31b83ff0c49 0x1e9426b86c701d2 0x16d2327c5190f36)) (q (w 0x14ec2c886c7854a 0x197418b862b0afa 0x193c3d5861909f2 0x1dac3cd87a50722) (w 0x1b2c34c85190ad6 0x1a54300864110ee 0x1e8c3d88443087e 0x1a2c071836b0f3e))) (q (q (w 0x23a197c32f00fa 0x5b4505436b80be 0x193e12d85848c33 0x11c428b858b0af5) (w 0x29fa2bdc66d0d32 0x7bc532465d847a 0x25fc2c086870b36 0x38c03e832f0aa6)) (q (w 0xcbe4f8853281c7 0x11d2345c31f08e9 0x3fc03e48ab8632 0xc9435c407d81c6) (w 0x25d41718a2c81c7 0x27dc1be84af01ff 0xb2c32b46b98686 0x1244ae48f99316)))) (q (q (q (w 0x10741c380e2920f 0x18044ef846d07e2 0x1e7443b86950cda 0x24e61da80e380fa) (w 0x2156032807f10a9 0x7924aec33b1459 0x1514464499b83da 0xb842af896693a3)) (q (w 0x1d4037890a93a7 0x1dec319833693c3 0x4dc02f86e893e3 0x25fc395889d017a) (w 0x14ec14b812f0b02 0x141c2c7859505ce 0x58407a87a70f62 0x13ac2608a10825f))) (q (q (w 0x27040978a690a2e 0xd441ab835308e2 0x1e6c3d284d713e2 0xc943d683b50f3a) (w 0xa344f9412f808e 0x1e6c1c089c100ca 0x4de03e879d0ed6 0x25ac2c2826d0651)) (q (w 0x130417c84a686af 0x14ec051857d0b4a 0x141e24185230a52 0x148c294822d0a9d) (w 0x8b426c8a8e845b 0xe1c28387a906ae 0x18ac16e86b3026e 0x1eac244832b0ef6))))))) (q (q (q (w 0x1dac3cd87a5025e 0xfec1ff856b00fa 0x21dc36586990cda 0x232c35489610b76) (w 0xc9449c84030e16 0x277c20e841f008e 0x4be3d683b50d2a 0x1e5c104816d1401)) (q (w 0x14ec2c0826d026f 0x11ba26cc5230a52 0x1662283c40302e6 0x162e44e858b0a06) (w 0x1e7a44eca050705 0x1ba2097c7a3025e 0x28cc516496b93c2 0x28061f0888c93e7))) (q (w 0x27cc35c857d0ace 0xd0c3d3837d0602 0x1ae62018a228acf 0x15f44f084af0709) (w 0xf841e2891d12ea 0x27cc4468a2d05c6 0x1f43ce83430ace 0x1e2c12f0f42))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(38,1094505017351143598),(40,66196474086762586370695314),(42,129207784038539),(62,11677712463),(63,113810124980367),(65,163834346430474),(67,139104932765884),(68,9150625517433353994438),(69,284383559286102733752279852176935657392168526430871582),(78,76473560885451966210875483),(83,916177787583101432530488442964),(113,430832453590840257479181000786),(116,6775141880085588885621298107613254),(127,76171255918323485374013642),(134,307042076882518961542083969090),(146,7139950454746297217838071340056664),(151,75264561504044321900036187),(155,6715398532393867829281),(172,123615875086320927760375818),(177,76473228844061388218015835),(181,2515266406971510306941989988876316),(186,1139539913509396685),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,220458792681506),(207,95117554827398),(214,194621209362531),(217,161631833481222),(218,161635054706694),(222,202325776760912),(226,819750800968704134),(227,1035927981128999046),(234,3689610052110486093834),(235,13724936101522781667380),(239,1058439931279917086),(241,8966176068551625236614),(242,837765199746654346),(243,1053944579064430763),(244,1053944578930204810),(263,11289920813158069854226),(264,11289920815357093109778),(271,837769598330101906),(272,1089973376620331187),(273,1089973376486105234),(274,1089973376620322962),(278,921139219441970303187357958226),(282,126034796609696959604080660),(293,14020647019878212788316),(298,1094503916161794222),(299,1121523866068074670),(300,1139514621251879069),(310,7140024730544523557793577027952720),(311,4612208486565724749856),(316,136351858475181),(326,67962582286409492337299852447543574538),(328,423371354281492506),(329,9335110971468977619118),(330,15705358563),(365,921136196979833802676576763956),(366,14794739153262386675778),(381,12027664488512367419398),(382,12027736546106405347334),(383,12027736550504451858438),(404,9187523510829667762350),(407,1099011914909565140),(410,12175256455500821782538),(411,12175328513094859710474),(412,12175328519691929477130),(422,215511124467718),(427,4103816275479166504424569315926566556658229328),(437,6383294111765278867592),(459,247617025176164644919093821506),(462,1026944424327389391),(477,1139544311555596466),(478,12470404365078758055954),(479,12470512451469814947858),(480,12470512453668838203410),(482,616567288247216231279225454684),(499,1098995421160906905),(560,15101190318),(571,123709018022033),(578,194620672491619),(579,194621209395299),(580,16242262243),(582,1139547061408858324),(583,16242229475),(584,10551929453568162258970),(602,133056142303399),(605,1094498968963268755),(606,139104597418157),(613,1621361843598311496),(617,128108541313192),(618,136355079848104),(620,4126117020676540755373037543981730521661702177),(621,16712106041),(631,8670987641972487217325),(639,500916249595990120877827675837286534676546),(643,12986944728738600509465),(644,138554371817676),(645,130307833036972),(646,138554371571884),(661,423386749323591750),(678,13724918087124272185396),(679,13724936103172250435636),(680,10551974489564368805902),(690,1135043461982617780),(692,837771247731761298),(701,68460373836720224970156569239164256336),(703,16711983288),(709,5132066197616582536104177335803937),(721,3539038),(722,14351864145614343323654),(723,1035941727305842822),(724,14499438098204019736582),(725,14647012050793696149510),(726,213311967100962),(727,34458075469069042502090770),(728,14942159955973048975366),(729,15089733908562725388294),(730,224856839192610),(731,3449143),(732,3481969),(733,3514655),(734,3547451),(735,6420029946984282161182),(738,3350799),(741,3514653),(742,3383583),(743,2547999),(745,1117015865104793657),(746,436900847076180047),(747,216060746170402),(748,218259769425954),(749,14499591248083033849922),(750,3187043),(751,222108060123170),(752,139104933011640),(753,3186983),(756,3186987),(759,3350827),(760,3186995),(761,98967590600790),(762,11326598117525976858630),(763,3350835),(764,3187015),(765,3383607),(767,240188780772685932243049463830),(768,3514711),(770,3547447),(771,37782916783065480691146781),(772,423371354281426970),(773,3039547),(776,130306826453197),(778,711649014735487006),(780,102816014934049),(782,3547457),(783,8707921672962785788108),(784,10551947470165694996502),(785,3219787),(786,14647165200672710262850),(787,3252597),(788,14942313105852063088706),(789,15052993570294320398402),(790,3285347),(793,3187019),(794,3318099),(797,12765709902292852490266),(799,104575551798932479471476767),(800,3514703),(802,2028466291749516060052333485178886),(803,3187027),(805,1035908187906162790),(807,16712007737),(808,2842967),(809,4206308038458818846738),(811,8633859921557018345532),(812,563013732277141564),(814,9334903784443359903912),(815,262466865186225991416331452422),(817,29319698144468883111936022),(821,1089951383434608754),(825,544992735825428536),(826,3023201),(827,1116972981198831736),(829,396364600662482975),(830,9150593969136419160096),(833,32644834489263166379982928),(834,2028466290842674116885172300431366),(835,139104933011692),(837,15638208713),(839,3383659),(840,3416427),(841,3481963),(842,3506270),(843,13577366652532061610064),(845,134156726853715),(846,129207314825421),(847,601708380075738858598456557638),(848,76171477315282266889027794),(850,3383667),(851,3416435),(852,3449203),(856,122408203798455938494070850),(860,103366736668787293322403865),(862,3121529),(863,1589837196700745816),(864,563003285842886688),(865,136905573720243),(867,1842040973782655010),(868,9150625517433353994311),(870,125359426797775),(871,15975443367817631907869),(873,29319698112917294823981078),(874,8412526043962317013138),(875,1693419988130267197),(876,4612231017761222754398),(877,544992186069614648),(878,1441184320109936669),(879,247614909555980318217855205410),(890,123154966257695),(933,2629726),(950,299616551824215101230518034457),(952,819735405792378934),(954,837749804301860922),(957,14315123807345938333762),(960,1008886590141939808),(962,11584825526706189361181),(964,1414162721943052317),(966,133605831123122),(968,8633859921557286797386),(970,1135006073687965820),(1034,8486484160886587252763),(1063,1504255607157899334),(1064,196819561537571),(1065,113813011112078),(1066,708164270802527116120000036890),(1067,2629919),(1068,1711436584052203580),(1069,1117019166458323040),(1070,16617114724944771795730637837180223498),(1071,708176663915671796788658708502),(1072,932357836364718222),(1073,932357836364963985),(1074,3449209),(1075,4464634531777025081376),(1076,4464634540573118103584),(1077,8264979067335235330075),(1078,1094503917638443206),(1079,13892706439),(1080,1585320401054597151),(1081,1693419988130259032),(1082,139104932954325),(1083,3383390),(1084,309517956739656724067249455138),(1085,2891870),(1086,436900846807679008),(1087,136904701657257),(1088,3383611),(1089,3481959),(1090,1914086473058533414),(1091,8560329705973794537671),(1092,1044962122311254216),(1093,544999333499224152),(1094,129207314825423),(1095,13208332681418425622535),(1096,1099011914909294775),(1097,1026937277300465809),(1098,3547423),(1099,2351198),(1100,113813010628679),(1101,86441664500191847218667534),(1102,7674777888649368051745),(1103,1094477525801844870),(1104,1013423728900579470),(1105,1139544862050042060),(1106,1396182408629731366),(1107,1000370404307681664702972649506),(1108,139104597393612),(1109,15101141191),(1110,139104596893867),(1111,2629947),(1112,9334903777290224918555),(1113,2028478672963555933725056765018140),(1114,309517654397566396361548759069),(1115,5940563246797531381790),(1116,80273610948694),(1117,3514721),(1118,3481935),(1119,14631026783),(1120,3383643),(1121,3416379),(1122,133604757094499),(1123,1134987379708313724),(1124,30226244885683271100694562),(1125,3440734),(1126,120410416455834),(1127,2028448957264014187361744988487686),(1128,13825720415),(1129,1445686270402904086),(1130,1445686270402805782),(1131,94909679945351480543248443),(1132,2072805),(1133,3449175),(1134,2810143),(1135,232759326963731751916523438102),(1136,3383639),(1137,123709018054801),(1138,136351656362041),(1139,1117015865104736310),(1140,2892119),(1141,3416445),(1142,15033679967),(1143,7674768860558251925646),(1144,13872771294227396886616),(1145,18136064257745605194104854),(1146,1139547611231699122),(1147,1094504467595583658),(1148,70728580477396743688519768),(1149,3416411),(1150,12507189738243388162054),(1151,113261375897695),(1152,120410617798795),(1153,138548934582331),(1154,1035930179346415677),(1155,2028463814962558657141726528421931),(1156,1612355193964904486),(1157,95667310641286),(1158,8633787858466026315806),(1159,8929278060856559296542),(1160,8634085096041432768608),(1161,8486340030308973068315),(1162,423355959239426062),(1163,136351119581273),(1164,139103993151661),(1165,138554371612844),(1166,123159598211216),(1167,1040445877024571527),(1168,1711436585058926652),(1169,3121515),(1170,3039543),(1171,1855549573910167608),(1172,113812742193233),(1173,2176968029766798254106),(1174,247607957310063223078268256262),(1175,30225580694789332557447174),(1176,13872496542762679066649),(1177,936862532081139847),(1178,136349642858551),(1179,1630361895557636173),(1180,430837893867717995501936377943),(1181,1630371791766306890),(1182,1117005962520502327),(1183,134156727500883),(1184,1414199006430904346),(1185,1058466322848465038),(1186,720663361889615895),(1187,916185046192895401651203825762),(1188,96723400166658868873986080),(1189,2213861520664204410902),(1190,16980082805),(1191,16980476085),(1192,11585073225236054728730),(1193,11585338992043653046298),(1194,134706416476306),(1195,16980082797),(1196,1414162721406165018),(1197,1950091627960090666),(1198,1089991520575676621),(1199,1121523315976364201),(1200,3449191),(1201,851282596168302748),(1202,5050891972200301106946757832081439),(1203,1121530463070748872),(1204,423355959239458838),(1205,113811131613327),(1206,13825605727),(1207,986383986577334406),(1208,7343049349592778218679346689310795),(1209,14698102867),(1210,9298217483321558556876),(1211,16711614581),(1212,3724368744495445259213762556098501381221564482),(1213,133605361361050),(1214,1058466322915647686),(1215,16712106153),(1216,9335151513212076835019),(1217,240188780772721961040068427798),(1218,522480785271013458),(1219,544999332895195192),(1220,4612231017210527285304),(1221,436900847076180000),(1222,423388948615282714),(1223,3948026620722459328591),(1224,563003285842837578),(1225,14697521179),(1226,127007620407462),(1227,1099011915513651410),(1228,1053962723422486732),(1229,1067455377946534026),(1230,1441220603993653277),(1231,123709354000541),(1232,7505387856700126030729720984199195),(1233,563013731404709948),(1234,309517654286876930768894509116),(1235,198468560125986),(1236,238048294404128),(1237,3473502),(1238,59380607991888),(1239,856686849419560108616812060701),(1240,86441664356061815668711446),(1241,51681073496096),(1242,2068998919981883390543564107759622),(1243,127008761233513),(1244,1139539913509298381),(1245,1657384043413250121),(1246,8671005656920886976712),(1247,175932665462840),(1248,7674777890848391307297),(1249,119860996235443),(1250,1292563883072307222),(1251,1612355193965133894),(1252,1657384043480358991),(1253,95667981393953),(1254,106389051217824415813804064),(1255,436900846807670816),(1256,2535590913185958623057218462302242),(1257,1139547610359300309),(1258,6715398535692872826968),(1259,423386749323493398),(1260,3468397745861227175958),(1261,3407966),(1262,423370803921633306),(1263,3514715),(1264,932340790176391311),(1265,16711065657),(1266,95668115611681),(1267,71032878431577794735104200),(1268,3121246),(1269,563013732344250460),(1270,9298226495469085360330),(1271,12986944728738600443936),(1272,2150183031385254387290908018622474),(1274,139104530301141),(1275,1035942277397692616),(1276,1040455772629418119),(1277,9187573049875947495624),(1278,6775131975356348764950071230414920),(1279,15101239470),(1280,1103511116020621519),(1281,11437373169657520209951),(1282,932340789974671393),(1283,623996742166823858302160109778),(1284,8486285966769795088472),(1286,423369154989801494),(1289,202324166148200),(1290,12322888965331752706122),(1291,9150620984139529830488),(1292,114363102478471),(1293,2454461274771351941361429457158178),(1294,941305654743367768),(1295,1441220604195176480),(1296,15906644173),(1298,1657463767468671056),(1299,95668182868019),(1301,57494040027610030316901101398695575643),(1302,133055605539018),(1303,20771621588241748419830126447583313952),(1304,95665229881427),(1305,1139547610694721710),(1306,1139547610627612876),(1307,12322848430735546228806),(1308,1094504467595583690),(1311,931043344219167655751412547668),(1313,67963555842068352477073370509482319890),(1314,6937420966373282454330931436748870),(1315,76171477315286115515252910),(1316,9298253517067185111214),(1317,31243321877580584061201579937868077580969868541986),(1319,465545327549641549699088304010208299548742),(1320,8966176086145489240238),(1321,9335174032306101125288),(1322,8080457604843490779166),(1323,9187239745015581425809),(1324,102266796621855),(1325,1058470171944501387),(1326,129207784661131),(1327,127008761258150),(1328,12550783030),(1331,133056679338189),(1334,309521584144417471845148147746),(1335,7707625170971151912696707281289250),(1336,8043735295270669877451),(1337,136128068501605072126751667825461470355474),(1338,114852565094394337404878905),(1340,1657393389329055821),(1341,1657393389329047629),(1342,13651576987533643243570),(1344,205065629892642),(1345,3911160132179350274058),(1346,436900847076114464),(1348,103367400751573946060759059),(1349,8560329705972183711912),(1350,503678055052076747761843985121332245045341),(1352,1121523315976511686),(1353,106390084249006641502658640),(1354,4103816276144145456943523732835432786251350048),(1355,120410617389203),(1356,139103992914077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159e2c282710651 0x13e41c989d10b1d 0x1e6c3d283ff07f6 0x1a641ab86cb0ed6) (w 0x23e43d588770cda 0x274651a82e686af 0x27444aec2e312b9 0x95e2448257099a)) (q (w 0x122412b83570f61 0x1e743d3879f078a 0x1e843d687a300fa 0xa4c48d4357825e) (w 0x1ec412587aa878b 0x27dc1708a2c8497 0x13d40f683c50686 0xf16247834309d6))) (q (q (w 0xba41be83250f21 0x1ec412584c1094e 0x1b2c241807d0f3a 0x1eac465896110ee) (w 0x21d4173424b8f5a 0x246e289857a90eb 0x16cc3a6804502ad 0xee41f78a270c56)) (q (w 0x14ec29185250762 0x21d426884fb1236 0x19426e84e309ee 0xdf41c183250676) (w 0x129c17482f905de 0x1e6c3d287a70982 0x120c03e879d0ed6 0x1aa44b086950b76)))) (q (q (q (w 0x21dc4ed86911196 0x6c401f892e85f3 0x5b44b48251122a 0x289c100874d01a2) (w 0x148c29287970772 0x161429d825b04e2 0x141c38582f90afa 0x1dac3cd87a50496)) (q (w 0x16dc43b866d0906 0x1eb43d588cb0d52 0x1e843d4879f078a 0x1492125c07d0f3a) (w 0x161429d826d026e 0xfa425384c10afa 0xe1c238846d09b2 0x19b44b086a90496))) (q (q (w 0x1eac24188771196 0xd5c3d4879f078a 0x1f43ce812f0f42 0x27c2097c7ad0f46) (w 0x96c2c14137808e 0xd0c07f424b8a76 0x9b61cf86e881ff 0xfd41f8801f05f9)) (q (w 0x13d40298380803f 0x2cc0284053868e 0xd0c446842d00a3 0xfc442a889885f3) (w 0x10b41d680f50166 0x1e821abc343111a 0x28144c543c59272 0x1e741c0807d0f3a))))) (q (q (q (q (w 0x46c4e544d980fa 0xfc448583ad0856 0x180444e82e9060e 0x1f43ce898b0d2a) (w 0x1e7426c8345078a 0x1eb43cf83c500fa 0x136629e8592878b 0x1e8c48b8a1d0789)) (q (w 0x14fc50d43c5825e 0x1e9450483950726 0x245c236876b0f36 0x22662ed862e8a0f) (w 0xf1443b866d0a0d 0x1eb409787af0f46 0x1d3407a8152825f 0x141e0688154878b))) (q (q (w 0x28aa48dc5150af1 0xc941c04939809a 0x27ce18082549397 0x954505c3c705cd) (w 0xc1c180890b141f 0x283c4f04a118f4e 0x28444368383099a 0x122c5248053067a)) (q (w 0xb044f24a0f8f4e 0x143c17484a68583 0x28142df8a1b8706 0x19fc243838702da) (w 0x1e9407183af0c52 0x1e7426b85190f36 0xe541c9846f00fa 0x16fe465896108da)))) (q (q (q (w 0x16fc3d083431381 0x1ea423787b10f3e 0x11b41c386e9141e 0x1e7409787a310f6) (w 0x1a6c20e45bf80fa 0x1adc16d469b9276 0x8cc28b85b50d1a 0x18a435a854c85b7)) (q (w 0x1ec42df88f88d1b 0x162a2dfc7af0f46 0x21ec237858112fe 0xd94028458b8aa6) (w 0x270600d82fc91f3 0x34433d810b02ae 0x15f2507c6950b76 0x1d3403c8383095e))) (q (q (w 0x14cc2ed862f141e 0x1e9407183ad075e 0xe4c1c385530f36 0xb043cb84a3072a) (w 0x18643cc846d0dd2 0x21ec237807d0f3a 0x233418089d0941f 0x295403c896f0706)) (q (w 0x283c3d08a590e9a 0x1e743d382c10c32 0xe1c237858b00fa 0x283e43d846d0dd2) (w 0x154c19d88a30d0d 0x14ae174852a9147 0x38c3d088a306fe 0x14d41d680b513c2)))))) (q (q (q (q (q (w 0x1ba450782950a66 0x1e7c43d846d070e 0x1ebc2df85530b16 0x4bc3d1807d0f3a) (w 0x291c1d680e28b17 0x33c3a645bf8f3e 0x283e174807907ee 0xccc1be83810b66)) (q (w 0x1ba4315869b064a 0xe1c1c983950a76 0x277c348846d0b1e 0xedc33686cb0c02) (w 0x21dc34a89db075e 0x16fc3d584f901c6 0x1ec43b5879b0f4a 0x16fe3cf807d0f3a))) (q (q (w 0x1e4234dc3431491 0x177431981ad12e2 0xe4c1ca85470ef6 0x1b2c348846d0b1e) (w 0x13e443b89db0cda 0x16fc3d0869b0f56 0x1e743cd87a50946 0x1ec42b5851900fa)) (q (w 0x16fe3d1812f0b16 0x18ce1c983951191 0xebc2a4866d08da 0x1e940718a0910ee) (w 0x293a4b8c76b0f36 0xe1c1c9837d05d2 0x151c336860108da 0xd0c50488770d2a)))) (q (q (q (w 0x146403e879d0f42 0x15242a38632943b 0x1eac27c8a090d06 0x130c3cf8971143a) (w 0x1e943d885bf0f52 0x4bc3d1876b0f36 0x1b241f845bf8b16 0x14cc19783ad05c2)) (q (w 0x21b418089388d07 0x1a0c29d85730982 0x19c447088c110ca 0x1f43ce87a70cda) (w 0x122c20a856b0f3e 0x13419e84ea8ce3 0x14c44e83011422 0x19c4237846d070e))) (q (q (w 0x19c603e879d0916 0xdf41c08a0f0c89 0x143c26e83250666 0x177435981ad147e) (w 0xe54374877b05ba 0x1a4423683870726 0xebc33686bb0c02 0x38c43b869513b6)) (q (w 0x1e6c3d286710f56 0x128c2c485190ed6 0x38e3cf807d0f3a 0xc04436831f06f9) (w 0x122c1a1817514a2 0x59c54b872a8ce3 0x278403c83c90e9a 0x14dc058842a8d07))))) (q (q (q (q (w 0xb9c48585590786 0xc1c18083450676 0x1ba434183830702 0x21ec237846d070e) (w 0x1e743d380e30f42 0x16fc2c587a300fa 0xb044ea40e3825e 0x1ea4261887b08de)) (q (w 0x38e3d1858b01c6 0xb6c11983930d19 0xeb44c842db8b1e 0x284443684cd04aa) (w 0xc9419e83470f42 0x162e3d88a490d36 0x21dc34c86cb05b5 0x162c3d584f90cae))) (q (q (w 0x14643b5879b0f4a 0x1e7c1fd83ff0946 0x1f43ce87af0f62 0x162e540854c85b7) (w 0x16fe2c7823307b6 0x1a0e11983db0d19 0x278448583470701 0x1b262aa85328d37)) (q (w 0x1a0e2ca86830b1d 0xc941a189910f41 0x129c17483e906fa 0x18a4287867f090e) (w 0x1e941c383930d06 0xfec1ff84d70f36 0xe0c181869a913b 0xf2a34dc9e1073e)))) (q (q (q (w 0x1e9c34d825513f6 0x24e620a807d0f3a 0x1d3405c80d501d5 0xe40b8816d0e56) (w 0x27da4b8c6e902c2 0x264417383250736 0x25c412a83ad078e 0x1e7437487a71272)) (q (w 0xe6c528493980fa 0xd0c4f0869b0702 0xf244b882548d37 0x1ba449c87a10d36) (w 0x1b2c4b0889d08e2 0x1ebc28c88771196 0x1c2c03e879d0f52 0xb6c43d879f0806))) (q (q (w 0x1e8c09780e30f62 0x195c36585be84ab 0x9543d584f910ee 0x14643b587a50f62) (w 0x1a1a12ac0e3025e 0xb1216dc4cd009a 0x1e429b889f0436 0x1ba41d689e100ea)) (q (w 0x1e7434a89df083a 0xd0c1a387a100fa 0xc7c1be8383064a 0x1e9c16d89670636) (w 0x154c2be807d0f3a 0xb6e3d7812f04aa 0x93c12680d30369 0x18ac2da85e70456))))))) (q (q (q (q (q (q (w 0x11ac1c982cf0c52 0x232c30b857b0b6e 0x1dac3cd87a510ee 0xffc2be84c104b6) (w 0x1c2c138879707f6 0x1e7c4bf85810806 0x154c07187a30946 0x9c63d7812f04aa)) (q (w 0xc94451841d0f41 0x277c37489e106fe 0xeb403e879d0d2a 0xc7c2998535016a) (w 0x9c44b382950636 0x9542a9857d05b6 0x4be09787a70f5e 0x245a12ac33d10c1))) (q (q (w 0x1e8c071812f0ad6 0x4be16f89bc81c7 0x87a138c0d10c41 0x14ec29b42db8472) (w 0x11ae530879886ff 0x5543d0810b01a2 0xdf4032834302a6 0x18a435a457b8706)) (q (w 0x145c33a84728b7f 0x137c4dd89068caf 0x26ac3c886910b72 0x1e6c3d2848313b6) (w 0x19d63d584f900fa 0x236c1fb89c11229 0x10c0a9469b9196 0x1e460e9810709c2)))) (q (q (q (w 0x1dec2fc81590d35 0x10fc23283950c56 0xc1c1c241598886 0x247448589e10d37) (w 0x28b424780b3023a 0x22341a180ff085a 0x4944b9486185f2 0x17e417e879907e2)) (q (w 0x5643bd80010f22 0x1e6c3d28473072a 0x1e84221843f0ed6 0x1f43d180e3086a) (w 0x16ec43b866d09f2 0x276c34886950c02 0x11944b289168003 0x19d427c87a90002))) (q (q (w 0x1e743cf88610f56 0x1e84221843f00fa 0x38c223872b086a 0x63d887ad0f46) (w 0x19b444a88e106ad 0xe1c3d184730cf2 0x49603e879d05f2 0xfd20acc1d309c5)) (q (w 0x180403c8177128a 0x1f43ce86950dd2 0xeb43cf87a10232 0x1d343d081190856) (w 0x10d4223872b0002 0xbe63d187b101c6 0x276c34886a71519 0x10b41a187ab0906))))) (q (q (q (q (w 0x1e84223872b0232 0x1e743d180e3086a 0x1004517435780fa 0x1e7c1ab82f908ca) (w 0x46421683430f56 0x1e943d680010e9a 0x1e84223872b0f36 0x1e8c07187b1086a)) (q (w 0x2a5a000c07d0f3a 0xba41c142f98792 0x1dec4f08647148a 0x1e6c3d283950dd2) (w 0xbe428c8443087e 0x111c395807d0f3a 0x11cc1c386950c02 0x1e8400088770cda))) (q (q (w 0x1e7c3d880e3086a 0x9b419143578f46 0x21dc27c8699037a 0x242c1738303006a) (w 0xd1419d83c30f56 0x1e9c216842b0686 0x6f603e879d0f62 0xa24143829f041d)) (q (w 0x3240a985b30082 0x25a42dd88c301a2 0x542fb869513b6 0x4643cc890b0e9a) (w 0x6f407a811f023a 0xffc201862b0e16 0x1e7c17c835708ca 0x1e8439580010a32)))) (q (q (q (w 0x10d4223843f0886 0x1dac3cd87a50f62 0x11aa000c0e30f46 0x4ea0dec89b0aa2) (w 0x1c2c45880b902fe 0x1e43a681bd02a6 0x1aec2b941bd80ca 0x9b635f8472841f)) (q (w 0x278403c83c50379 0x17e400f41bd80ca 0x6f41c143578ef6 0xfc41c386e905d2) (w 0x19b42dd860108e6 0x1f43ce88770d2a 0x38c21b872b0002 0x1eb43cf83b50f46))) (q (q (w 0x9d42c243c58f42 0x294c04e446b899e 0x255c28b455182c6 0x159c26088770d32) (w 0x11ac12c85510912 0x1e8c07184370e56 0x19b434c8a948aa3 0x426b816310ee)) (q (w 0x8b22b3c0e30f46 0x1eac24189db0d4e 0x1ad42a887a90ace 0xffc20186290e16) (w 0xf142328401122e 0x10cc218879f076a 0x1e8c3cd87a50f42 0x1eb4000858901c6)))))) (q (q (q (q (q (w 0x28b45198916878b 0x1e743d18343024a 0x1e7c00083c500fa 0x15461808a9088cb) (w 0x74c4ac456793a2 0x54c090874c8bef 0x48603280f510aa 0x1aa35fc38710f9)) (q (w 0x54c06787990bee 0x25bc485874d024e 0xba418385c507ee 0xe541c1862b02d6) (w 0x11cc090838706b2 0x19b42dd86011186 0x3d443b869513b6 0xeb41d889010856))) (q (q (w 0x38c3d1879b0f4a 0x41e284150b12 0x1eac3cf807d0f3a 0x2532093c7ad08ca) (w 0x12342b9850b03de 0x22443b82e10d76 0x159c3d784b70982 0x119424480010f4e)) (q (w 0x1f43ce837d0676 0x49c3cf852b078a 0x245a093c7a30d7e 0x1e9c232812704ae) (w 0x1e741e280010f46 0xe1c50d412780fa 0x2584239812109ba 0x232c33685bb0d22)))) (q (q (q (w 0x120c43b869513b6 0x10ac44683250f56 0x1f43ce87a3084e 0x1eb409387a9078a) (w 0xa4e1a1829284af 0x11cc4a3838700a1 0x276c33686910d4e 0xa4c3d5848310ee)) (q (w 0x1e741e280010f46 0x49c3d4848f00fa 0x137212bc2570f5a 0xb9a149c3250a26) (w 0xfac4b4448d86ca 0x1ad44a9822d0e9a 0x10041ff862902d6 0x1e8c3cd87a50f3e))) (q (q (w 0x95c1ec84150b12 0x251c07a89371186 0x1a9c00084830d22 0x11943d580e313b6) (w 0xf143d681270f52 0x95e28884a6824f 0x6f41d689f30705 0xe1c1ca86e906ae)) (q (w 0x19b42dd860108e6 0x1e6c3d288770d2a 0x10dc39584310866 0x38c00081270946) (w 0x1e7c03e879d0f46 0x1a7c3d743c58f42 0xe0c4c082e90aa6 0x1e9c37481bd0702))))) (q (q (q (q (w 0x4093807d0f3a 0xe1c07184370e56 0x4e2232c7a308e6 0x5740ad807f0156) (w 0x6f41a3874d00c6 0xba41c1837d0af6 0x4bc23283ad07e2 0x180423983870f3e)) (q (w 0x21dc34a866d0b76 0x10dc395807d0f3a 0x43d180e302c6 0xa4a03fc7a1078a) (w 0x6f42ee8381035a 0xe1c1ca86e90ef6 0x16ec45d869108e6 0x1e6c3d2869513b6))) (q (q (w 0x49c28c807d0f3a 0x1cac21884330002 0x1eac3d180e3086e 0x1fe03f87a10946) (w 0xba4097c3f10f3d 0xeb437481bd0706 0x421b872b08ca 0xe1c03e879d01c6)) (q (w 0x180445d87a308e6 0x1e8403f86950b76 0x14ec2a98a1680ff 0x57626188f082b7) (w 0x245c2a9897f0139 0x38c00081270f42 0x11ca03fc7a300fe 0x232c45d88651236)))) (q (q (q (w 0x23e430841638d2a 0x166c0f7850b119a 0x19c42a98687037b 0x6f60de85968527) (w 0x14421343c58ce2 0x482028c33b119a 0x27841e4842b112e 0xb9c18083830dd2)) (q (w 0x1fc09387a700a2 0x156435f807d0f3a 0x49c00087a3078a 0x14603e879d00fe) (w 0x1e740288293122d 0x49c00087a300fa 0x6f43ce405180fe 0x1e7c000812500fa))) (q (q (w 0x1440ad407f80fe 0x146000812700fe 0xaca03fc3030705 0x964139865d03de) (w 0x25fc2c0870b0b36 0x245c20185530d0e 0x409380510f3e 0x19ec3cf40018f46)) (q (w 0x130425b808b05d2 0x1a6436588c30a2e 0x21dc4ed85b70d52 0x1eac24484f91196) (w 0x119c160879710c2 0x111c395800108d2 0x1e8c07184350f42 0x1ec43d6807d0f3a)))))))) (q (q (q (q (q (q (q (w 0x1ea4430867480a3 0x10fc03e879d00a2 0x1cac21a87a10886 0x1e8c07187b1088e) (w 0x2f407540518f5a 0xc0c012802f05ce 0xe0c1a2833b1216 0x1c2c0b087a70702)) (q (w 0x14417c896b02e6 0x10d43d084470e56 0x1e8c00080e30f62 0x2792045c07d0f3a) (w 0xb9c1e1842b0232 0x1e9c374839b073e 0x111c39580510002 0x10d43d0807d0f3a))) (q (q (w 0x22c07187a30f62 0x22e1da83f480a3 0xe041928a310845 0xba420c812e8243) (w 0x277c30083830242 0x38c2338695140a 0x1f43ce87a30002 0xc4c29d8a248243)) (q (w 0x1a641f883570a4e 0x232c43b86010d52 0x4540af41258d2a 0x492093c0bf058a) (w 0x1e64104879f076a 0x1e9416086190f2e 0x10cc23484670f36 0x1e8425187ad0862)))) (q (q (q (w 0x1e8c000805101c6 0x17404a412580fa 0x6f61da83f0825f 0x1e9c4e9815d0f5d) (w 0x423382c10f52 0xe7c17388cb10ca 0x1e8c09281210736 0x1e843d680e300a2)) (q (w 0x1ba43d3807d0f3a 0x242c09389d68243 0xe0c09782e9060e 0xb0430c846702c2) (w 0x38c3d180010f3e 0x142a092c07d0f3a 0x165c2cd804d0562 0xe6c1cf82e70ab2))) (q (q (w 0x281409241278f4e 0x10dc39581270002 0x1e7407180510f46 0x281404b412580fa) (w 0x1c2c0ad809d006e 0x584093812502e6 0x38c21b872b08ce 0x1f43ce87a30002)) (q (w 0x1e8409086e900a2 0x3541a2890a80a3 0x4640af8a55085a 0xb040b082c502da) (w 0x1e740b9870b0c32 0x1e8c000805100fa 0x1e743d18001140a 0x40b8872b00fa))))) (q (q (q (q (w 0x1b2c53740018f46 0x1e74230800080a3 0x15842c0400180fa 0x276080841e80fb) (w 0x652071c48b0111 0x1e5a08cc02d015e 0xe443db407780ee 0x45608a87708243)) (q (w 0x13d2092c26b0f91 0x132443c41278916 0x45608b8114825f 0x56e08181070b65) (w 0x57613482a5059d 0xa9416782310b25 0x41408485b084b3 0xb0619e88628527))) (q (q (w 0x1f04008800f0ee1 0x1e5c03d86ea86af 0xd5e0058356878b 0xe1220cc2c30f2d) (w 0x8e42cd44618102 0x119647488708473 0x12d2234c0430cbd 0x2cc21344b58a32)) (q (w 0x2384493450b885a 0x159e1af834e8a57 0x15ee211865107e1 0xd5a2dfc5bf147d) (w 0xe8423d43578f82 0x71e0e581c68b8b 0x17de51c848b13d9 0x186610a85570a69)))) (q (q (q (w 0x7ea328c30105cd 0xa84393465d835e 0x19c60d784be8cbf 0x20aa33ac36500a5) (w 0x2b40cc469f9276 0x14cc11d821e8333 0x159c1c146bf8a72 0x98446a82ce8acf)) (q (w 0xb0c476470b8536 0x12fc0e581c48e57 0x5bc38541c5896e 0x1dae39587a28e17) (w 0x1e4627a899b09d5 0x1e7a3cbc2e90959 0x1cae3b584510e56 0x13c23b5c2090a4d))) (q (q (w 0x20e23ccc32509ee 0x226417d479d8afe 0x1a9c29347a185a2 0x1e96104824c8f47) (w 0xb5e16b8493125d 0xa6014802b097d 0xb9a015c6bd0b21 0xa7c14146bd92f6)) (q (w 0x11e4395429f83fe 0xc2e18d830a8f4f 0x1b5428182ab0b31 0x15f42b48237093a) (w 0x14cc05a858112fe 0x13d2155c5530a6a 0x21b0c4ed06c2 0xe4432b47a991fe)))))) (q (q (q (q (q (w 0x1eae06883f48caf 0x76c27682bb0099 0x160411b86d50ad2 0x2d42be849d12fe) (w 0x1ea2026c5350a66 0xcbc4ba82bd0576 0x14d429980b50ad2 0xaac1b0804d05c2)) (q (w 0x8dc36a856903b6 0x15f424e897f0b02 0x13629a8533016a 0x168a11bc39106e9) (w 0x17b215ec29d12b6 0x2c33545698b62 0x1dd2335c835001e 0x443eb800f0016))) (q (q (w 0x2c00786148f53 0x1ec63af80110ebe 0xc22015c02b0ae9 0x122c25f485594be) (w 0x218e24584b890c3 0x13b225ec4bd0b2d 0x1d1a43dc1d90a06 0x166244bc435086e)) (q (w 0x120c3e145998aa6 0x227629d893e9133 0xb9a451c4f90ec5 0x1ec21d1c3a3074a) (w 0xd6436f43a583da 0x16442c78517045e 0xd2408e842c8dbf 0x1bc03a86149163)))) (q (q (q (w 0x23562fc85ac919b 0x10aa476c32d0841 0xe84372411f823e 0x23e627c89ac91e3) (w 0x14d247fc2af0b35 0x241e272804d0d86 0x224624588910099 0x1d62485c2bf0e99)) (q (w 0x47c2378917886a 0x1b143a887271176 0x219c2bb829d054e 0x1e4208fc17304d6) (w 0x6ec0dc821f001a 0x14e42ab81e30f62 0x1d32362c48b0a66 0x24763d8891b8372))) (q (q (w 0x1ec4267891b0971 0x19d248dc48b0aae 0x19d61a38a390916 0xaac109895f0f61) (w 0x18541a386750bee 0x122c48d8535016a 0xcf45054675860e 0x7b40ee8a390c2a)) (q (w 0xc04183875f0cea 0xb9c1e386148ceb 0x19d427a8361068e 0xc04183848b0ebe) (w 0x246e26784b88ceb 0x28e428286c50f62 0x155c1738361067a 0x1d7c33a85330aaa))))) (q (q (q (q (w 0x141618083070916 0x107c1fe8405026d 0x238446083f1083a 0x1c9c21e858f0d96) (w 0x2cc3ac88bf027e 0x1d5c3ae87530792 0x14c30a4137875a 0x1594120813680a7)) (q (w 0xf24055832f0a76 0x14043b486a100a6 0x28e427b836706ca 0x1d7c1718351067a) (w 0x1d9c1b4848b09ae 0x4de0f0874c80a7 0x18541a3833d89ea 0x1c9a2c7c48b078e))) (q (q (w 0x181c0f881ef027e 0x181e3b484f70a1a 0x6840ec84d51515 0x1d6c207811e8ceb) (w 0x73c07784750e0e 0x7940dc84b9039a 0x181c47b86750f62 0x66410d80b10ea2)) (q (w 0xdec1a38615113e 0x22fc3b485f7064a 0x15741f285590eb2 0x163c299888d0a76) (w 0x1d9c02982e70f1a 0x1d7c18383010a0a 0x2152029c2e90916 0x122c3d881e50372)))) (q (q (q (w 0x19d208fc05b00a6 0x6840ec8a8b0636 0x2410b821b023e 0xafc0f2411f8916) (w 0x87c26a83e58342 0x270c350832f0ab6 0x22243af834b05c6 0x16c08f8615060a)) (q (w 0x197a282c48b00a6 0x7643a6458f827e 0x87c1f286078f62 0xb9c1e185330aba) (w 0x18541828505067e 0x16c245875f023e 0x47c13d81de823f 0xc2400483ca823f))) (q (q (w 0xf96173833f04f7 0xc1430f83c90c29 0x14e43c683e505be 0x1d7c273805b023e) (w 0x185208fc0530916 0x29c4282c3c90692 0x8ec281891c8cbf 0x197c29985390d42)) (q (w 0x1d7c170830514be 0x47c1b084ed00a6 0x68426a46758916 0x14cc2ac850d1112) (w 0xb9c27680530786 0x1d7c08f83610cea 0x1c18448c18916 0xd8433a88c10696))))))) (q (q (q (q (q (q (w 0x47e029848b023e 0x1a8219ec48b067a 0x122c173827b0a02 0x19d617185f684f7) (w 0x145c1c7838b0b7d 0x195447085b90d76 0x3bc383840707e2 0x14cc0e683ad07c6)) (q (w 0x19d42c4855909aa 0x94017827b07a2 0x1d5c44483090982 0x1d4c3af875908b2) (w 0xba424585190eba 0x13dc3b380530eaa 0x143213dc11f1472 0xb8c1e185330ab2))) (q (q (w 0x24e04986e48cab 0x1954173836706ca 0x1d7c1848029004a 0x13d451c81ed00a6) (w 0x9613d848b023e 0xf2429c80b1085d 0x9ee203876c8053 0x46405580ef0e0e)) (q (w 0x1e4410e8539075a 0x7240dd81b90e9e 0x28e40f6855b0f62 0x17dc29d848b09ea) (w 0xcf430a8029065e 0xc7452f875711a2 0x9416f82e1060a 0x14c2458767023e)))) (q (q (q (w 0xc1432f85f6804b 0x942aa805305be 0x28e426783a48053 0xb9c1f2888906c2) (w 0x14c245875f0052 0xa601285570aaa 0x133c25c80310d89 0x122c51c81ed0f62)) (q (w 0x78c0f240ab804a 0x133c25c80310372 0x47e012848b0f62 0x2a2c018821b0c29) (w 0x1b3c321421d8972 0x1d6c09f884f0e4e 0x185423a80b10152 0xc260fe875505d2))) (q (q (w 0xc24004890b043d 0x47c0f581db0ea2 0xcfc1af83630eb2 0xb9c1b080ab064a) (w 0x155c2aa80530ebe 0x2ae2458539004a 0x7bc365858f0b21 0x13b443b84f703e2)) (q (w 0x122c0d0821d03b2 0x47c28684ec83b7 0x2c4054875103b6 0xc144688615113e) (w 0x14e405582df099a 0x122c29d85570052 0xa63b4802500a6 0x2ae29a82130099))))) (q (q (q (q (w 0x1b0c10f411f8916 0x122c2998535016a 0x76c10c804c83b7 0x122c0148535023e) (w 0x22b447b4029804a 0x84c4af87b10a06 0x122c2a982ab0a6a 0x13b448384f4823f)) (q (w 0x9408f802903ba 0xc7404941db8916 0x76c2aa82e70632 0x77427a8361009e) (w 0x1d7c109895f0f62 0x9408f802900aa 0xaec19441db8916 0x78c1b082e7099a))) (q (q (w 0x1d7c2aa8557043e 0xa400680070916 0x1340ed8025023e 0x76e012848b03b6) (w 0x14c27a83610cbd 0x9408f8029000e 0x122c0ed878d0a72 0x9408f8029026e)) (q (w 0x135416f85f6804b 0x14d42ab80298ab6 0x7740e287b10426 0x72c003805b03c2) (w 0x94436848b097e 0x2d40e0861480a7 0x1864299853503ca 0x7040f241378aae)))) (q (q (q (w 0x14d405a82150c2a 0x4dc01481db8a66 0x72c0f684e70f62 0x94436848b097e) (w 0xae40f2402980a6 0x22dc09d41dd837e 0x107408084350e4e 0x98c2ba41e38846)) (q (w 0x1c1c0f1866110ca 0x1d643ab88bf04f6 0x77c30a85050166 0x7743a7874d0382) (w 0x156c3508769075a 0x14ec2ae82410486 0x69c09b81db0ece 0x130424584bf0ebe))) (q (q (w 0xc94029802510da 0x72c30380291472 0x94436848b097e 0x15402780928053) (w 0xc843a681c10c2a 0x72c08f84d5063e 0x13d4012886d097e 0x87a027c48b0052)) (q (w 0x1d340d381bf0576 0xb842b2853500a7 0x21b425f81cb09aa 0xd8428681a7004a) (w 0x122c01484ed009e 0xb9c029878c80ab 0x1d7c2868055099a 0x13b401284bf10da)))))) (q (q (q (q (q (w 0x13c245802906c2 0xb842aa80e2809f 0x1a8426682e680a7 0x14cc3d8850300a6) (w 0x72c3af80b5042e 0x13b4012886d097e 0x13c245802906c2 0x1ec42818564809f)) (q (w 0x69c2ad850c80a7 0x1e3417384cd00a6 0x13b41b0804f0a6a 0x21b425f81cb0052) (w 0x963af848b004a 0xe02014c3430701 0xada027c3a100f6 0x26aa029c2b5034e))) (q (q (w 0x1c3a02ac483110a 0x1c32049c7df080e 0x135208fc7c9080e 0x101c38b4137863e) (w 0x100c41441bf8802 0x1c4a0dfc1bf0e46 0x88a0edc801081e 0x2d611d852f016a)) (q (w 0x76e0df81db1019 0x7763908403104d 0x1d92031c36700c5 0x17bc31c41df804a) (w 0x7ae37a86e483c7 0x84e13980bb01e5 0x35606a80d70ee1 0x35203cc0791199)))) (q (q (q (w 0x116c31f40d581b2 0x85600886d481b3 0x22a10cc45f0f55 0x11644d7408b88ae) (w 0x87e2288a92843b 0x2a22111c45b1135 0x117c283424188be 0x9ee22a86948487)) (q (w 0xb5a15ac4530cad 0xb944e942b78326 0xb5e24c868c8573 0x21e2172c2d313e1) (w 0x115c2bd4305892e 0x4be24a812e8613 0xa3218ec49714d9 0x2406e428d88be))) (q (q (w 0x114435c40db81b6 0x6f622b81bc81bb 0x27ba11bc453046d 0x114c2ea432988a6) (w 0xd8e22c898e867b 0xe962d585c300d5 0x14d21f2c7d70f51 0x4aa207c78d0aca)) (q (w 0x221a217c0070012 0x12a2228c86d0916 0xd0c21644578906 0xc425981c68a0b) (w 0x12ce02d85a6838f 0xe0417483250611 0x12e452f84d48613 0x210c261884c8a0f))))) (q (q (q (q (w 0x13ac02d81e48abb 0x17940d941e589da 0x15ee4d384ca8acb 0x163e27683610a19) (w 0x2c00780110ced 0x215425f45c39072 0x1c1a385a68bab 0x204404588008bdf)) (q (w 0xcb42714607904e 0x18fe1da85228c33 0x20e441a853d1079 0x231c29e866a8c87) (w 0x2c00780110cee 0x440cd46438c86 0x195624d800b001e 0x184a32bc0110329))) (q (q (w 0x130c2ba4613833a 0x1986042869a8cbf 0x3de07c80f70b65 0x149207cc31f0b09) (w 0x6ec2ea46758d4e 0x13664f484d88377 0x1b2c20f889d0b25 0x1a3634a887713be)) (q (w 0x292a34dc2f30ea9 0x943b146a185e6 0x82412740258eca 0x4400581968d73) (w 0x1b1607d87368d87 0x1b3e3f8832d1021 0x1c4a362c10b0d89 0x1e0236ac0d10182)))) (q (q (q (w 0x1bd600780110016 0x1d36080810b0e4d 0x1ee23b6c0fd0e5d 0x30e36a870d0186) (w 0x19aa37ac8210de9 0x344128466b8022 0x9840b482ce8f53 0xa1402280828f57)) (q (w 0xd9c286483d8506 0x126411885de86cf 0x181e300860690ab 0x15f23b5c3b50ed5) (w 0xdda43cc4a1093a 0x10fc314488585e6 0x22fc07f88d0910f 0x22761c98a789137))) (q (q (w 0x21dc36588591509 0x10fc11882d690b3 0x24842c882cf0886 0x10fc315489f89f2) (w 0xf6c16b48ad8886 0x2a144f5898b0726 0x227c15285b5115a 0x185c34c86cb1376)) (q (w 0x162a44fc4f910ee 0xd2427a458b8462 0x230620689cc916f 0x27e2443c443110d) (w 0x82441e48cd8382 0x740da49079102 0x24760e8829e9217 0x247a493c07b0051))))))))) (q (q (q (q (q (q (q (q (w 0xd6428b493980ea 0xc74537862b127f 0x15242a383110b6a 0x21944e385750af2) (w 0x232c2dc888311d6 0x130c14e89ab13b6 0x16b42f181b4863b 0x251621b8a848a93)) (q (w 0x142a4a3c69309bd 0x103418249538686 0x69c20749578812 0x21404088b892b3) (w 0x256e1a18a18810b 0x16b44afc1070b49 0x16f4103828712cb 0x200c3f185a3057a))) (q (q (w 0x25ae22a829d0ef2 0x22fc42983c313cd 0xa744d9496f91a2 0x23924b8c16d08aa) (w 0x25c44c0c25b0b02 0x94400c8154931f 0x2204143815b019a 0x185c45685cd0bf6)) (q (w 0x219c167826f081a 0x200c3f1880d11ca 0x115414e87b90ef2 0x6e448d426f82da) (w 0x1a3248dc48b10cf 0x115414e84350216 0x41c034892e9337 0x81c124828702aa)))) (q (q (q (w 0x168c15e85bb0b7a 0x200c3f187ed04f6 0x5b422a829d0ef2 0x544b5492f84ba) (w 0x24bc1a181f70b4e 0x25c412e899b0ffe 0x17cc48d880903a2 0x263c29d826f0aae)) (q (w 0x20240ec81d10f72 0x202c10482bc84df 0x7443dc845504de 0x24be402896e84df) (w 0x3d4085842d0ffd 0x168c2de828712d7 0x13a424581f7125e 0x1d5c14e85350a6e))) (q (q (w 0xa2274c80903a2 0x1eaa4b7c39d03ee 0x60439a474b8e96 0xa1c389847901f6) (w 0x168c30b85bd0f56 0x74414e87b910ee 0x22fc500896e92e3 0x25c44b7c80511a2)) (q (w 0x1d5c137880109d2 0x26fc23c44e99012 0x16024c7c8e512e3 0x269e4c7899b84e6) (w 0x220430b897f131d 0xa7440582090506 0x269c2f9498f8f72 0x185c3d58713131e))))) (q (q (q (q (w 0x202c10482831102 0xaf24c7c7b9053a 0x202c104898f12de 0x1ee4137880109d2) (w 0x20240ec81d10eae 0x13e44a389aa84df 0x25be0e8845509d3 0xe0448f805b1171)) (q (w 0xf241e181f7073a 0x247e40288d1117e 0x1d5c4b7880109d2 0x135c14a848103a2) (w 0x1f3c13785350a6e 0x1f8c44f880692df 0x5b422a87791006 0xa7422a8658913f))) (q (q (w 0x10b41e5498f8a76 0x7a4006805b00ae 0x1e3429c840f034e 0x248c2c8405b8b12) (w 0x16c24084f909be 0x14ec26b81d1053a 0x16e3e7826f12de 0xe7450c81f70b4d)) (q (w 0x21dc27088d1064a 0x13e42c886cb0d1e 0x7de0e8829d100a 0x21dc26f891f1189) (w 0x13e42c886cb0d1e 0x200402d855503ee 0x7443ab829d131e 0x25bc29d87cf04de)))) (q (q (q (w 0x11540b689b280b7 0x60402b812a83ef 0xc943d3842d0a16 0xaf4270872b117e) (w 0xa0c306869309f2 0x1c4c3e781d1053a 0xa0c44086170f56 0x9bc02d880b0412)) (q (w 0x1f3c14e87b903a2 0x25642c7405b8eae 0xf24042892e84df 0x21646888bf0686) (w 0x13c427b802b06fe 0xc7446888bf0686 0x201c26181f71002 0x239413784810916))) (q (q (w 0x1de440187e3101a 0xae3ab829d0b12 0x9cc04c805f0be5 0x15f44bf831f0072) (w 0x59439a89670b02 0xb3c378871302c2 0x21443b86170f56 0x7dc40088050a6e)) (q (w 0x1b32042c29d0eae 0xe8c23f426f900a 0x185c16786f102c2 0x155413788d110ee) (w 0x20140fb8801010a 0x129a042c757053a 0x22b443884870622 0x164c2da85130d02)))))) (q (q (q (q (q (w 0x19b436588830b22 0x1cac40088771356 0xa743bc88030fc6 0x12a4123883c84df) (w 0x13b42ec84810bd6 0x16f4441859109ee 0x21dc2d189ab0d96 0x25f218ec25d053a)) (q (w 0x22fc4f3839d0636 0x1304137831d11a2 0x16042c2853b0aaa 0x201c042825b04ba) (w 0x1d5c3bc88051006 0x21da042c5191012 0x16442a886cb11a2 0xd843c6853b05ce))) (q (q (w 0x23dc24584f7009a 0x1ee4402802b010a 0x241a015c809053a 0x31c02285b10bda) (w 0x1ae41418285003a 0x8242fd8881049a 0x1ae40a68284810b 0xa440a28a0c829b)) (q (w 0x58437885c511a2 0x2144008617059e 0xa743bc87e303ee 0x1ee440582090eae) (w 0x17642f5883c810b 0x200c39585a30b7a 0x226a137c29d0ef2 0x1a9443b85250902)))) (q (q (q (w 0x1494305883c8637 0x13b42ec84810bd6 0xc6c365859109ee 0x239412e85810a76) (w 0x1de4401808504b6 0x824404829d0b12 0xae01587b91016 0x2014468878d0d99)) (q (w 0x11e2042c4d7052a 0x185c4b8431b82c2 0x2004042831d90ee 0x2163ab829d03ee) (w 0x23421bfc89f1001 0x1964402840f8d9a 0x14d43c6853b06fe 0x1ee414a808504c6))) (q (q (w 0x1d5c28c84d7053a 0xdfe0fb8800810b 0x22e218ec29d0639 0x1bc40278939068a) (w 0x14dc1e183c9073a 0x1714378447f900a 0x18742ecc2cf02c2 0x11fc29d85910da2)) (q (w 0x234445f829d09f2 0x1d5c14e837f063a 0x10fc35b854c863b 0x13e442c85b50b22) (w 0x1de440188770d96 0x5b43958519053a 0x974131837f9002 0x1bc41d1847688ff))))) (q (q (q (q (w 0x1c4c23f85810aaa 0xc7412d88e504c2 0x1d5c3dc8805010a 0x19241de40858056) (w 0x1494294819d0a86 0xa4435381030216 0x1bc218ec29d13b6 0x514167447f830a)) (q (w 0x21dc1488a0d0c2e 0x17ec440814c8bd7 0x185c2ec414d8412 0x20042f588d1029a) (w 0x8243ab829d03ee 0x24520a6c7b91016 0xadc06682530032 0x5b430281d30206))) (q (q (w 0x168c15e8291063a 0x1de4401872b1002 0x234218ec209053a 0x1b2c0c288770b8a) (w 0x14ec27c85910de2 0x984389831d0b02 0x53412d88e504ba 0x16c01580851016)) (q (w 0x1d5c3e7829d0f72 0x16e23c88008057 0xa42042c16102da 0x1d5c3ff88bf0216) (w 0x14e43c683ca8bb3 0xae161802a8c17 0xd6c18a83df05ad 0x165423881310b26)))) (q (q (q (w 0x1bc2098c44708de 0x11fc400431582fe 0x98446987aa86b7 0xf7e3dc87130186) (w 0x7ea306c0cd0b49 0x1a960d7865983a2 0x4c2368c29d07bd 0x98c12e835b08aa)) (q (w 0x22ec30b86cb059e 0xa1430788810b96 0x1b4418a873501f6 0x7f43dc87e302c2) (w 0x14643ab829d0056 0xdfc13741318f9e 0x1ee40fb826304ba 0xac0fe8463053a))) (q (q (w 0x4c402d87cf0eae 0x4c618e826e80b7 0x161c19081850075 0x8ec09880ef01da) (w 0x2405680a90346 0xf7c12d88e504ba 0x202c0a682250442 0x7f43dc875700b6)) (q (w 0xb0c3e7829d0056 0xabc15885f28057 0x2b647281f680b7 0xac40781318aa6) (w 0x20043e787350536 0x2004098859a829b 0x154c498880c8263 0x76c4c341a38a76))))))) (q (q (q (q (q (q (w 0x1cac29d8553101a 0x25a413f8a0c83b7 0xc5630b87aa84df 0x202218ec0650cb1) (w 0x120419284e509ba 0x60423c435b89ee 0x1d5c0fb880106ff 0x178447244e5852e)) (q (w 0x4c2272c4e504b6 0xa644b2458786fe 0x172e13780cd018e 0x18a41df8433083d) (w 0x10240ce85df0c92 0x276c4c388fb081a 0xb9c1cf807e833b 0xd4445c86f10fda))) (q (q (w 0x1694314803d00ce 0x54c03285ad0bbe 0x261c44a840d0812 0x201440187e30b46) (w 0x6743ff82f90ef2 0x9bc06380cd0b96 0x200c3f1872b1002 0xdfc14c85190ef2)) (q (w 0x156440688e50b0e 0x1ee42cd853b0aa6 0x203c3e784e50eae 0xd6c2cb419d8056) (w 0x25ac0d1835b8a6a 0x1734347886502a2 0x200439586170c36 0xa5c0ed859a8347)))) (q (q (q (w 0x98406181a30f56 0x11e20d1c7b90e26 0x18843ff842d0266 0x103c43b44e58eae) (w 0x1a3c272835b0ab2 0x20143d586170b9a 0x68c3dc87130186 0x1d2a1adc2970eae)) (q (w 0x1c4c13080c304de 0x166c2ac840f0f72 0x203c40281a306b6 0x6743e7802b0eae) (w 0x27621b809c833b 0xacc11e85810159 0x4c4400859703de 0xac40787350536))) (q (q (w 0x11e2056c14d0f9e 0x674056813188fe 0x1a9414340ad8eae 0x22040a7870b00ca) (w 0xc5407d829b0b9a 0x1d5c39a87130536 0x1f3c0ce80ad0186 0x153a056c7570f72)) (q (w 0x178c2d6414d87ae 0x33402085a48347 0x188411189dd018e 0xdfc395426f8216) (w 0x8244c085ea862b 0x29f21adc7b91016 0x276c14886a701ea 0x1d5c1ad853b0bb2))))) (q (q (q (q (w 0x1f3c3dc880b0412 0x9bc2d6435b862a 0xada137c6950b76 0x54c06380cd0082) (w 0x10ac07a896913ba 0x149c1d6826f0ffe 0x1a5435385bb0a4a 0x1de440187e313b6)) (q (w 0x166c29d880b0412 0xc541ad82970532 0xac40787b90f9e 0x1caa137c0ad0eae) (w 0xa1446189db0262 0x202c104875701f6 0x1cd4098c29b0f72 0x9be3e780ad04de))) (q (q (w 0x1ee43e788e50bd5 0x25fc02d43d783fa 0xd6c1eb85530b36 0x9bc3ab880f062a) (w 0x2394495405b8056 0x7bc4b1431581f6 0xc542a986870b36 0x203c02d87350262)) (q (w 0xac13781fd0eae 0x5fc031405b8f9e 0x8ec09d813f0b42 0x3405880a9034e) (w 0x18a098c2250442 0x4fc0bf806383e2 0x3405880a90276 0x167429680b50d7e)))) (q (q (q (w 0xa6c39a81310b36 0x1f3c137805b052e 0x202a02dc02b101e 0x1f3c0fe8209015a) (w 0xf7c3ab40ad8f72 0x76c0c180628263 0x2c4054813b027e 0x14b405a86bf001a)) (q (w 0x203c0ce859b0b3a 0xa5c3dc871304c2 0x16c098829b0e6a 0x18e3e7802b015a) (w 0x74440381c103f5 0xa2445c848300ca 0x3d408d8809029e 0x10ac21383450686))) (q (q (w 0x1d5c31087ff11a2 0x149429383ad141a 0x230c353859b0a76 0x1ae430185fd0b76) (w 0xa6c39a80631016 0x30c1308131052e 0x1ee43e7805b0e26 0x2b43ab802b101e)) (q (w 0xae1618757010a 0x257a02dc5530b35 0x31c30640638206 0x2b624384a88153) (w 0x1e7a05ac6350779 0x534294402b8056 0x1adc242811b8a4a 0x4c62d685b50bba)))))) (q (q (q (q (q (w 0x149209fc48b0555 0x19fc2ef84850a82 0x53e0618756829b 0x6763cf82bf0055) (w 0x14a20d3c48b0ba9 0xe407741db8906 0x15e41ed81d681df 0xc442b941d78aea)) (q (w 0x14ec32f4221894e 0x86c25d42258b36 0x9be26186d68437 0x1e7a155c18508f1) (w 0x21604287570586 0x1cb218ac263059d 0x17d4108435b84c6 0x16ac2e3811287af))) (q (q (w 0xb4416a83f88227 0x64405183d687bf 0x3444e2849087af 0xaa630982a8881f) (w 0x9742d6447f8456 0x19c03481128977 0x14bc298804c8227 0x13462688584809b)) (q (w 0xbac1ff838d0cc5 0x139607e898285d7 0x1c32296c4351345 0x1c1a092c935024a) (w 0x1b0a062c0c3018a 0x15844cd452f801e 0x277c1f5841e8a63 0x168631782fc8b0f)))) (q (q (q (w 0x262c34a858712d1 0x139621b84e48b0f 0x1baa2e3c8350cd5 0x1da22e5c70104c6) (w 0x110431545d9922e 0x42c2c34441888a 0x161e0fe8290888b 0x177624c84950ae5)) (q (w 0x1d9c3a782631365 0x1ffc06887ba8bd7 0x17d608288ce8be7 0x1082306c2730ca9) (w 0x276c54288fb06a6 0x17c09e460f8866 0x186e36388ac8c27 0x184a324c10b0f65))) (q (q (w 0x2f409c46138562 0x2ec157813a8cc7 0x140c1588598855f 0x2ee05d80ec8b33) (w 0x1602076c2090521 0x12b2335c2730aae 0x1042d8468f85e6 0x1b0e27c87f68d4b)) (q (w 0x1eda1adc35b0e89 0x98c2e146d1927a 0x9742da45c386ae 0x8241da85288e17) (w 0x1d2e02f81f28e27 0x1de64238435102d 0x1e9e17489b71391 0x233a3dcc2750ca9))))) (q (q (q (q (w 0x10dc10e47ff8762 0x4241998422843b 0x1f6c10e872e9003 0x854008860a843b) (w 0x1f6432f87de901b 0x20f610a860a902f 0x21663f082230ed1 0x220637680fb0dc5)) (q (w 0x226e0b681730e0d 0x20f600886551079 0x23d244fc3430f21 0xf742df4215842a) (w 0x216642c881c8b7f 0x22e63f0810b1039 0x195e007800b0cad 0x1aec1c983950b7d))) (q (q (w 0x21dc43e898b1116 0x3f43e845bf8986 0x26c43108736917f 0x234e27c89ea918b) (w 0x1f3a472c19709e9 0xd9a47ac70f0806 0x63442a41f183e2 0x31612280c486cf)) (q (w 0x27242ac45d1109 0x116c400409d889e 0x114e22988c088b7 0x7522bdc4950af5) (w 0x125c08641d5831e 0x20060bf8478821b 0x24b222ac4550bfd 0x113c27245ff8322)))) (q (q (q (w 0x116622c88ec89cb 0x14b2442c5591151 0x59c272444f889e 0x117622e86a089cb) (w 0x20920f6c1ed0a5d 0x1a6c3b0452d89f2 0xf7e1ef87e28d37 0x1f4a350c1ef0b1d)) (q (w 0x203a3e7c7cf0802 0x1e82407c82b0802 0x1b7a254c4a90042 0xa843c246df860a) (w 0x1f3e3e787de8f0b 0x23063a686c50eb1 0x2152476c1970b1d 0x5cc38749078722))) (q (q (w 0x1e1c3f38304922f 0x1be03785ee8fcf 0x184a0ebca8103ad 0x78445b45ef82fe) (w 0x247e15f8000916f 0x248e0b8816d0e4d 0x1d82495c16d0ea9 0x5b430a492d82da)) (q (w 0x24601c80908c2b 0x1a962ef80170d49 0xe541e982291191 0xb3c4c5860f0522) (w 0x10dc0808945013a 0x277c43b86170536 0x1a4342409d8d2a 0x6440c98528925f)))))))) (q (q (q (q (q (q (q (w 0x76e1da81da9263 0x24d643b86171291 0x14e211cc23b0471 0x1d7a058c0b10166) (w 0xee43ff40b382da 0x12f4159859a8477 0x4ce099859a8fff 0xe7249ec4750e55)) (q (w 0x109a37cc3a10df2 0xf8c07543418682 0x117e22f86e4928b 0x2526395817d12d9) (w 0x1bc21a0c3411331 0x1cac49e83a108be 0x3140a7445f91a2 0x1bc627c87e6829f))) (q (q (w 0x1f9e37482c308bd 0x23460cd819f11d9 0x11e2270c4f909c1 0xe843f348ed82f6) (w 0x11e44a4845e8fcf 0xd94275445f8e56 0x1cac3f3845e9293 0x17ae2f5845f927a)) (q (w 0x1c6a395c1650dc5 0x107a38dc7c10182 0x1bb23f3c45f0216 0x24ac3f8493d8306) (w 0x25660b688249257 0x194a4afc1690e2d 0x5b43ac4653813e 0x25664ac876292c7)))) (q (q (q (w 0x1a324b2c1690e09 0x22c3c45f0b0e 0x29d2346c45f0586 0x276c4c581f711d6) (w 0x258c408496b88be 0xa84080858692db 0x161e43c89668203 0x259e2be84af0a65)) (q (w 0x25924b7c45f1509 0xe444b7496582ca 0x25f601b809892e3 0x1d6a4c0c3910fdd) (w 0x248e491873902ca 0x2a144c1c3910ea9 0x5bc393498f88be 0x276a4b2c9650e0e))) (q (q (w 0x117c000499988be 0x20aa4cdc2bb0003 0x23ec4cc452d8a5a 0x269e24087909347) (w 0x1d9a48fc45f123d 0x1d3a4d6c82902da 0x1d6a4d7c7bd02da 0x263244dc89b12be)) (q (w 0x195410a495f88be 0x1cae39586e4842b 0x55412880650cb9 0x197622f88950c0a) (w 0x5520a8c45f02a1 0x117c1f8415588be 0x11ce22f847287e3 0x54a237c45f08dd))))) (q (q (q (q (w 0x117c0ab415388be 0x108622f842082af 0x107220fc45f083d 0x117c238441d88be) (w 0x11b622f846c88e3 0xfe21fbc45f07ed 0x117c1fa43f988be 0x108e22f842287eb)) (q (w 0xdd21f9c45f07e5 0x117c1bb437588be 0xdce22f837286ef 0x24521bcc45f06f1) (w 0x117c4d2491588be 0x262e22f898a931b 0x26c24c4c45f1311 0x117c50649a588be))) (q (q (w 0x21de22f88769363 0x1b624c3c45f130d 0x117c2d146d988be 0x232e22f88ca8b47) (w 0x26aa34ac45f0d29 0x117c07449ab88be 0x26ce22f89fc81d3 0x27724dbc45f1485)) (q (w 0x117c4b449bd88be 0x26fe22f8a3692d3 0x25e245ac45f1169 0x117c00f497988be) (w 0x21f622f887c803f 0x23e215ec45f0579 0x117c02a48f988be 0x261622f898480ab)))) (q (q (q (w 0x222a136c45f04d9 0x117c4f5488b88be 0x136622f84d89383 0x13a2148c45f0521) (w 0x117c22244e988be 0x183e22f860e888b 0x3b2304c45f0c11 0x117c2df40ed88be)) (q (w 0x1b6e22f86da8b7f 0x2312469c45f11a5 0x117c33948c588be 0xf7e22f83de8ce7) (w 0x58a4e1c45f139d 0x117c46f416388be 0x271622f89d891bf 0x24d204ec45f0139))) (q (q (w 0x18041fb445f88be 0x30c0a7874e926b 0xcbc2ab880c829f 0x203646e83f8865f) (w 0x18860a886210ed9 0x4e23b6c1fb0001 0xb0c3d648dd80ba 0x8fe11f8276939b)) (q (w 0x9de1c4843308e1 0x54a1d3c35f074d 0x29446749cf81f6 0x27343b248cf87aa) (w 0x11b24e9c16d139b 0x275620086951176 0x55c4ebc8950b45 0xa7443b805093b3)))))) (q (q (q (q (q (w 0x1d0c0b289cc80a3 0x1bfc4e988271002 0x274e4758998939b 0x1c840b482c30ec9) (w 0x4e24e6c7ad139a 0x11ca08bc05d022e 0x159c1c241398722 0x276e1da895e8acf)) (q (w 0x166a4eec3b50845 0x27862b08581047a 0x7a400380810965 0x9cc29741e783ce) (w 0x60c23c41e984ea 0x12ce006834a84eb 0x1ce24f2c3b507f1 0x1f424f3c7d30dba))) (q (q (w 0x187a462c8c50c42 0x232a4f4c4eb06be 0xc6425b49eb8d52 0x10f408044b79112) (w 0xcdc0f180828203 0x1f9c211804906aa 0x1aac2de89df0512 0x78e08585290d5a)) (q (w 0x1a5221ec2091361 0x18041fc46ab8c02 0x22264e985908d5b 0xed43d1c7a31331) (w 0x63c0c984e293db 0x55c1b883f893df 0x26a42d143718846 0x1cc01980969353)))) (q (q (q (w 0x2661d18098812f 0x8fe2be823f0b09 0x22224f8c6931355 0xcec328488989f2) (w 0x194644983810706 0x944115809f0b5d 0x187430282cf049a 0x8ac2d749f38b46)) (q (w 0x9be29d826e8b5f 0xae01582bb0f3d 0xed43cfc32d0845 0x27de3dd87b70f8a) (w 0xa1a4fcc9d30b29 0x16ec4b481530d4a 0x1a964cc88c30d2a 0x8dc01f801b0b61))) (q (q (w 0xffc3154237909e 0xe2c31549fb87f6 0x111c4b7438b871e 0x24d649a8694871f) (w 0xa744fc49fd85e6 0x270629e89c093f3 0x138a502c1650db9 0x17cc3ac44e393e2)) (q (w 0x1f7a4f8c1bd07ee 0x14f42924a0984c6 0x283610489bc9417 0x3d440c897307f1) (w 0x1d94248827101a2 0x273415f82c30f8e 0xf02507c38305d2 0x28461fb83f907a6))))) (q (q (q (q (w 0x27e42c883dd0a99 0x285e43b86cb053a 0x17c4bf82130b8d 0x198c42483e1011a) (w 0x774200842b02fe 0x3d4413874310e2 0x224c1d08819134a 0x9c40688491070e)) (q (w 0x20d403d880b141e 0x1f1c3468765139a 0x974501408d857e 0x8dc41341dd8b5a) (w 0x97439085df1002 0x1e2c41987e904c2 0x16b405489b08427 0x84c167829904fe))) (q (q (w 0x40c2168743064a 0x1fa407a80fb020e 0x1d944e6878b1066 0x190443b86170d1a) (w 0xa642ef42138d2a 0x19c2ff85b1050a 0x25a40a980c7019a 0x8de2d185bd112a)) (q (w 0x8dc08582131031 0x2254300808d0ff2 0x21dc2d186950cda 0x27343c588330fd2) (w 0xafc3e3868d0eca 0x2363ee87ad0dfe 0xa14109c2990b59 0x12ea11bc14b0152)))) (q (q (q (w 0x8dc4b489b100c6 0x8de2d185bd0bfe 0x12ee1a381e109e9 0x27122e3c34314b5) (w 0x23a423946638182 0x6dc0fd46ff87ea 0xe443e641b780e6 0x1d0e1a188528e43)) (q (w 0x5844b184791021 0x1fd40ed87ec8f17 0x1f1e3f787f90fee 0xfd23eec9111045) (w 0x1fa646588db12e6 0x27923f6c5b313f5 0x17643ad47f985e6 0x2ce05988209017))) (q (q (w 0x26621d3c31f074d 0x1d943b0890f0cea 0x88e4eb82228ceb 0x17123b2c4350889) (w 0xc4c28b48198306 0xd7c1c14821861e 0x1ec1c1435f870a 0x20d60e08a5e904f)) (q (w 0x11ca237c40108dd 0x127c0f648498802 0x15641e1853683db 0x243e3368138893f) (w 0x45a442c2e31109 0x24041a0411782ee 0xd060c78a8282ef 0x8ea467c2d5119d))))))) (w 0x5c404e423b85aa 0x208c2e9865e813b 0x2446131874e9203 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(15,846849518089030855946956030024),(18,1040418382992457758),(20,1058466322915647630),(21,1491030),(38,9187573052623585460403),(39,1013423729169260689),(40,309521583517151596751792594978),(41,138551150198940),(42,517972787932479526),(45,139104933011644),(49,117570471193471488694116358),(55,1058472370161983627),(59,819742553087795254),(60,932325396946477086),(62,139104932528309),(63,936862535436583047),(65,163834346430474),(66,704545),(67,139104932765884),(68,9150625517433353994438),(69,12618090910408166268950),(70,16241868914),(72,62871558931738411075223692),(73,9150422813659485626426),(75,7674633752569162375303),(76,68917073707718123921178760),(78,30226724568579882954801181),(83,916177787583101432530488442964),(84,117570471175457090184601610),(85,9187577560622870315189),(86,108211921663782136115421222),(88,133605830647955),(89,125909115060257),(90,14942268070955837972498),(93,6789217058629136621718),(97,100065758928919),(98,711652309847171095),(106,716156463526002742),(108,12765561280205473407007),(109,100066162573463),(110,12618009843415447429145),(113,74962366992199753001402566),(116,827043686533867342118183862342),(118,517946946456313882),(119,7416419864085382987921),(123,123615100178952994481725446),(124,136903225057464),(127,9298249013467222335695),(128,1094443435035156509),(134,37480722275694266527842370),(137,14955417426364607916704153666395979791),(138,6715331001493094449206),(139,716158662347989131),(140,116009685147786),(141,921139219441970303187357696050),(143,9150404799260976144438),(144,927841585306673206),(146,136351656902713),(147,1094503917571096746),(151,309521583849251543470790049826),(152,61479310120983581885907998329176211490),(153,1139544856949137563),(155,136355079921832),(156,1585320401054588960),(159,9335174031210683621558),(166,8195009592078595304595242908794914),(167,100066162573335),(168,1288047087694594070),(169,1288047087694594062),(170,1288047087694561294),(171,1288046537603203086),(172,13355924648406880313355),(173,123615100291544634567647238),(174,1441220608355901472),(177,544988887131815968),(181,2515266406971510306941989988876316),(186,1139539913509396685),(187,128657559011467),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416425255046),(205,124804368777350),(206,1523798),(207,95117554827398),(209,162184676409378),(211,8966176092742692946054),(214,194621209362531),(217,161631833481222),(218,161635054706694),(219,788223404620783751),(221,8523413688831578546310),(222,12618090910408166268998),(223,1117015863091470423),(226,8523413684433464967302),(227,128106460790951),(234,450391852064268298),(235,7626493056676983223133020365422626),(237,111829881547431942942285874),(238,960735165926215885232177168415),(239,1058472916629209118),(241,2332739577330310856690096788619295),(242,8707921672960638042284),(243,8634112168222302503083),(244,9187505471138766872729),(245,123155906691105),(246,130304208887976),(248,16913375373),(251,53330340937759),(263,1855549574715605080),(264,11289920815357093109778),(265,1747451635095265314),(266,76473745663674068514472104),(268,12617969311018801094687),(269,1094498968963309715),(270,7018293135022669957784852675117087),(271,12987070831177098764368),(272,931039112868096016611281748041),(273,409860003831472142),(274,13873091057497521578040),(278,921139219441970303187357958226),(282,126034796609696959604080660),(283,16616688732438838041762871605100363782),(284,16980025523),(285,2332724718724998253256490438705158),(287,1121523862779265176),(288,12618090908207934595091),(289,10551929453568162258958),(293,136904767873081),(298,1058459725644046478),(299,1612348596895367238),(300,14020966716625668972576),(310,36574286156395326617550880),(311,1693488158186725437),(312,86441553801713007995387935),(314,15100780689),(315,12986944727088460570656),(316,136351858475181),(317,28723388447),(326,8296213655892576140887563882840074),(328,32989308665882),(329,122407096840658888262115334),(330,15705358563),(335,11585118260682304167978),(340,37480390031619712922959900),(341,15100747921),(343,9334867740801054752921),(346,3984965147614729855008),(347,445884951620042758),(348,139104932905173),(350,68723436568618),(352,1058459725644292241),(363,297140974714950986839901093940),(365,851282596369686674),(366,14794739153262386675778),(370,262473514573395310948597170186),(373,3579060206902842753046),(380,133605360902291),(381,12027664488512367419398),(382,12027736546106405347334),(383,12027736550504451858438),(386,37782953631507185939152930),(388,4219253764885110406635521900691482),(389,128108541304966),(394,1441218405239021600),(397,1843233),(398,96218407854095),(404,1585320401323024416),(407,616567590220394196610464448680),(410,12175256455500821782538),(411,12175328513094859710474),(412,12175328519691929477130),(414,53332488683599),(416,477436539572674570),(422,215511124467718),(427,819754099772031030),(429,1116992773615460380),(431,113813212414094),(432,129207784546474),(433,481935743771099215),(435,222109201014823),(437,6383294111765278867592),(440,57496048109911269118111202800784588822),(441,1504246261309063238),(442,1504246261309063182),(443,1504246261309030414),(444,1504245711217672206),(447,15100780697),(453,15052993570294656000066),(455,563003285104230429),(459,247617025176164644919093821506),(462,1026944424327389391),(465,1026944424327389329),(466,23576488605835282509545478),(467,1049461872507076811),(477,1139544311555596466),(478,12470404365078758055954),(479,12470512451469814947858),(480,12470512453668838203410),(482,113811668459574),(491,282270278373146871828672757766),(495,22951780374),(498,837768498281513018),(499,1098995421160906905),(504,1540279456911474758),(505,12617969311018801217558),(506,1540279456911474710),(507,1540279456911376406),(508,1540278906820018198),(519,26296202859679909463449626),(524,12215115830),(526,1558296054712647754),(527,1558296054712647706),(528,1558296054712582170),(529,1558295504352788506),(535,837756402579759239),(542,517946396499173398),(544,123314123386407213708361757),(546,29319845736439718850330655),(551,563013731606028348),(552,8966176093294126809288),(553,12987052816778052313120),(554,29319845686869884500394006),(555,13208386729564038815782),(556,12765628834750780792858),(557,12765628834200420605963),(558,3813882065134531181969828853543102339344777250),(559,1139477232084254752),(560,932356186829086859),(562,1544788004408262687),(564,262466865186225991416331493382),(565,136904701190297),(566,1585320401323098192),(567,12987052816778924843040),(568,1585320401323032608),(569,1585320401054597152),(571,123709018022033),(575,37480390031619712855851036),(578,194620672491619),(579,194621209395299),(580,16242262243),(582,1067478470241165512),(583,16242229475),(584,10551929453568162258970),(591,1139544311086096562),(596,487301631484064890391735115939970007236679),(601,981897982156300435),(602,124807925784691),(603,1044962122311278798),(605,1058470171138973835),(606,16980541613),(613,1621361843598311496),(616,136902688047273),(617,128108541313192),(618,136355079848104),(620,563016481593065532),(621,16712106041),(624,1630371791766110250),(625,58830449360938),(626,3579078226246335963158),(628,68726658187306),(631,8670987641972487217325),(639,500916249595990120877827675837286534676546),(642,129207314800794),(643,1117019716348870822),(644,138554371817676),(645,14698496147),(646,138554371571884),(661,1544801199621603384),(662,1135035763991093344),(663,1026919682631098536),(664,139104932503705),(676,3763586179589405425670),(678,13724918087124272185396),(679,13724936103172250435636),(680,1121523315976560841),(686,1135043460975263849),(690,215507903242246),(691,8634058125027579117706),(692,11031450212346624032774),(701,4427691511731091570722),(703,16711983288),(707,136905574105288),(709,36272091640017462015500322),(711,1135036313881641130),(716,9335174031210683146397),(720,14462706763836066160646),(721,432),(722,14351864145614343323654),(723,1035941727305842822),(724,14499438098204019736582),(725,14647012050793696149510),(726,213311967100962),(727,34458075482583139919085586),(728,14942159955973048975366),(729,15089733908562725388294),(730,224856839192610),(731,3449143),(732,3481969),(733,3514655),(734,3547451),(735,2515318406800500533305395351404576),(737,9150404814659709632569),(738,123708950970513),(739,1058470171944542347),(741,136351656837177),(742,3383583),(743,2547999),(745,1117015865104793657),(746,1040455772562309254),(747,216060746170402),(748,9298140884736309698590),(749,14499591248083033849922),(750,206716307021912),(751,222108060123170),(752,139104933011640),(753,3186983),(756,3186987),(757,9150404802557564420126),(759,9334831710354567012497),(760,3186995),(761,981884780364947479),(762,136128068440738034159215693611858126782470),(763,9298253517067185127626),(764,3187015),(765,3383607),(767,30225580726326077035724806),(768,3514711),(770,3547447),(771,129666223386726824151810070),(772,32989308600346),(773,1094498968896159890),(774,9187500967539139477657),(775,436899196801646618),(776,130306826453197),(777,9334831712004035788945),(778,5829828728713110102049),(780,13355924648408021327914),(781,309515236545922659105995464738),(782,3547457),(783,8707921672962785788108),(784,86445058993852977741291542),(785,3219787),(786,14647165200672710262850),(787,3252597),(788,14942313105852063088706),(789,15052993570294320398402),(790,3285347),(793,30226724537062932370325538),(794,3318099),(797,12765709902292852490266),(799,13651113095330339184727),(800,3514703),(801,76171477310752275358351477),(802,2028466291749516060052333485178886),(803,3187027),(804,6863008500583537827867),(805,1035908187906162790),(807,16712007737),(808,69823878784447326914224270),(809,4206308038458818846743),(810,124806650757288),(811,1026919682631073959),(812,96218408665131),(814,1072108970797892674968132771862),(815,1693419988130259000),(816,1040445326933483655),(817,3357573164031870754841),(821,136905506594969),(824,127008761233447),(825,66527433523256),(826,73148646198826344638726174),(827,1116972981198831736),(829,396364600662482975),(830,9150593969136419160096),(833,517249969341432039186687935647780430217282),(834,2028466290842674116885172300431366),(835,139104933011692),(837,15638208713),(838,159),(839,13208332681419566997542),(840,3416427),(841,3481963),(842,428),(843,13577366652532061610064),(845,8486430102296889712670),(846,129207314825421),(847,109417084843002236905455690),(848,9298226495469085237418),(850,16616688734915927710245041187701604370),(851,3416435),(852,3449203),(853,343),(854,1932092074401251350),(856,122408203798455938494070850),(860,11437499272096421175318),(862,8966144560948097646746),(863,8966135548799832473746),(864,563003285842886688),(865,1053955570891857998),(866,981870484633411611),(867,1842040973782655010),(868,1121529913046376658),(870,125359426797775),(871,8265123242997524987979),(872,1117005969499996217),(873,29319698112917294823981078),(874,83566574952471),(875,1693419988130267197),(876,563016481660305512),(877,66527366414392),(878,1441184320109936669),(879,34714767393885933318021884050347961804440849514530),(888,8633639236378512916532),(890,1008905284121591904),(892,123709286916303),(895,29319698144469983294652438),(901,1842027227001577506),(905,111829881506892948957519927),(909,1031424380426772503),(912,927843784329928762),(917,86871888756769),(929,1058466322848489614),(933,8707709974640019611793),(934,711654509138894875),(946,37782510941182860168790047),(949,111829918476942290041921591),(950,11409866894),(952,819735405792378934),(954,837749804301860922),(956,9298212975316300472413),(957,14315123807345938333762),(960,1008886590141939808),(962,11585118260681968443421),(964,1414162721943052317),(965,119857371365409),(966,133605831123122),(968,8670987639222433071242),(970,1135006073687965820),(971,1612398074918617126),(972,129204025663563),(974,15369437304),(975,12765628834200420999194),(976,247614002861602096447494873094),(977,63779392602162),(978,11437499272096421175334),(979,111229698818180833809653831),(980,11437373169657520111647),(981,1441184869798633497),(984,810742502202261534),(988,9187500967539676381337),(995,916148777717380262761379512370),(999,1117015865373171770),(1006,8634112177563386011744),(1011,12765561280206010277919),(1012,986372986695770134),(1014,16617317561422626556905373725637033990),(1020,103367400792108542871592982),(1023,1139544858627047580),(1024,123705595469969),(1029,9298167939323516395550),(1030,1292580927314640918),(1031,1135030259722166361),(1034,8486484160886587252763),(1035,113648177664765879021682744),(1036,123708950945937),(1040,202317387866183),(1043,936862535235526801),(1050,1040455772226838663),(1054,8966144560396730990760),(1060,12987052816778589241376),(1063,1504255607157899334),(1064,196819561537571),(1065,113813011112078),(1066,12322888959833724805134),(1067,2629919),(1068,708177872841491411418101317646),(1069,1117019166458323040),(1070,16617114724944771795730637837180223498),(1071,708176663915671796788658708502),(1072,1094503917571063974),(1073,1094503917638443174),(1074,3449209),(1075,1121523315976298665),(1076,4464634540573118103584),(1077,8264979067335235330075),(1078,1094503917638443206),(1079,13892706439),(1080,1585320401054597151),(1081,1693419988130259032),(1082,9335174027361922941128),(1083,413),(1084,2040037),(1085,1139539913509036205),(1086,53332220182560),(1087,136904701657257),(1088,837755302261809179),(1089,3481959),(1090,139104530284757),(1091,122408351372412926619615298),(1092,68727262240828),(1093,66528238952536),(1094,129207314825423),(1095,13208332681418425622535),(1096,9187577560622870356153),(1097,1026937277300465809),(1098,3547423),(1099,1134992874514653275),(1100,8486321992267675230262),(1101,123155906756641),(1102,1657393389329195085),(1103,71032730817082911062605962),(1104,1013423728900579470),(1105,1053929182612791326),(1106,1396182408629731366),(1107,1000370404307681664702972649506),(1108,139104597393612),(1109,15101141191),(1110,123315045737123898500644930),(1111,2629947),(1112,129207314391179),(1113,2028478672963555933725056765018140),(1114,37782916796570231252451357),(1115,1058470171944280203),(1116,9298140900131283918875),(1117,3514721),(1118,3481935),(1119,8043618117555973234715),(1120,981871590654828571),(1121,3416379),(1122,86446239720617418101612566),(1123,1134987379708313724),(1124,30226244885683271100694562),(1125,420),(1126,1040455772629491847),(1127,2028471242300489109506482273075206),(1128,1135036308512653446),(1129,68727262240860),(1130,179776862453794),(1131,94909679945351480543248443),(1132,2072805),(1133,3449175),(1134,5903665253400882323595),(1135,26599578080260235488083990),(1136,3383639),(1137,123709018054801),(1138,8670987639219748421766),(1139,1117015865104736310),(1140,2892119),(1141,3416445),(1142,15100797081),(1143,7674768860558251925646),(1144,1013424829016293406),(1145,18136064257745605194104854),(1146,837753100084912186),(1147,1094504467595583658),(1148,68726658236496),(1149,3416411),(1150,12507189738243388162054),(1151,139104596959389),(1152,931005871429933254019577184352),(1153,138548934582331),(1154,1035930179346415677),(1155,12322888965331752706062),(1156,1612355193964904486),(1157,161635054706711),(1158,8633787858466026315806),(1159,1855536378696818720),(1160,819742001720664094),(1161,8486340030308973068315),(1162,17594266599438),(1163,837753100084658209),(1164,139103993151661),(1165,9187573052624927580329),(1166,11585325462549315379253),(1167,183),(1168,1711436585058926652),(1169,123155906789409),(1170,3039543),(1171,8670956117324985655441),(1172,113812742193233),(1173,1008919576832491553),(1174,1035914782559707169),(1175,16617195854583186365523331486006263823),(1176,203417369329699),(1177,936862532081139847),(1178,48384350666774),(1179,1630361895557636173),(1180,1040445877024596103),(1181,1630371791766306890),(1182,1013412181545558074),(1183,1657384043480326221),(1184,1414199006430904346),(1185,1058466322848465038),(1186,7859263322892843270280),(1187,1914089222441812010),(1188,1058470171273437386),(1189,2213861520664204410902),(1190,16980082805),(1191,16980476085),(1192,11585073225236054728730),(1193,129207314800787),(1194,134706416476306),(1195,309521583849215517422550155298),(1196,1053965468711075873),(1197,1058466322915647623),(1198,133055605498061),(1199,50583642456090),(1200,3449191),(1202,86871888822305),(1203,9187577560622601748679),(1204,17594266632214),(1205,37783396411922744837668895),(1206,1008926173902356513),(1207,53332488618016),(1208,53332488609824),(1210,9298217483321558556876),(1211,16711614581),(1212,454634856505781752285016908601761049657410),(1213,133605361361050),(1214,7674606730971398152332),(1215,16712106153),(1216,981897974974726225),(1217,927828391167139870),(1218,63779392733266),(1219,66528238829624),(1220,563016481593032760),(1221,53332488683552),(1222,37782916774058281973399612),(1223,7600770180441948028958),(1224,563003285842837578),(1225,14697521179),(1226,127007620407462),(1227,1099011915513651410),(1228,416),(1229,187),(1230,1441220603993653277),(1231,123709354000541),(1232,7505387856700126030729720984199195),(1233,347),(1234,10551803340134145040406),(1235,8670879544034477555811),(1236,4026990624),(1237,424),(1238,1117015863494377505),(1239,1008906382692761633),(1240,30790016974870),(1241,827042477460455760500823244872),(1242,2068998919981883390543564107759622),(1243,8296332496021207130562548075782162),(1244,1139539913509298381),(1245,1657384043413250121),(1246,32438948806682),(1247,1504253408134668358),(1248,563016481593196636),(1249,53332220174368),(1250,409860003831472150),(1251,1612355193965133894),(1252,1657384043480358991),(1253,114363101986891),(1255,10551803340134145040398),(1256,9335174026262411313352),(1257,381),(1258,544988887400505424),(1260,17044175241230),(1261,517964540790104090),(1262,12765664862997775466522),(1263,3514715),(1264,16980582581),(1265,16711065657),(1267,96722330548270654896406560),(1268,8707921672962785812686),(1269,371),(1270,522480784801194034),(1271,199018785882147),(1272,846816880043695580120248672326),(1273,282280554242631612774928891936),(1274,139104530301141),(1275,7018293144695921571928420030791706),(1276,68726725247035),(1277,123314123386405015691821122),(1278,463919145969901590),(1279,15101239470),(1280,1103511116020621519),(1281,11437373169657520209951),(1282,1441184320109928477),(1283,623996742166823858302160109778),(1284,1116994966062047287),(1285,13651153631026661310514),(1286,517946396431958042),(1288,846853145309220564801958363154),(1289,202324166148200),(1290,12322888965331752706122),(1291,112434713450673575331061812),(1295,1441220604195176480),(1296,15906644173),(1298,1657463767468671056),(1302,133055605539018),(1306,1139547610627612876),(1308,1094504467595583690),(1311,931043344219167655751412547668),(1323,9187239745015581425809),(1326,129207784661131),(1327,127008761258150),(1331,133056679338189),(1335,7707625170971151912696707281289250),(1337,136128068501605072126751667825461470355474),(1341,1657393389329047629),(1356,139103992914077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe024b1c2ab0dd5 0x22fa246c853091a 0x13e445a48bf8d8a 0x245e48b87d2916b) (w 0x1eea4b3c55512cd 0x1f7a4b9c7150182 0x1f324e6c70f04d6 0x275e3aa87ef0216)) (q (w 0x1e7a0ecc1d90001 0x4f4491479f8216 0x2404414413d82c2 0x279648887669203) (w 0x1a1a504ca090f65 0x287a0f7c05b03de 0x283e40d868784c6 0x1edc3e686630e21))) (q (q (w 0x263a331c7550fde 0x624078498f9016 0x286621a87fc8313 0x240c39782a70fc1) (w 0x156e2ad88fe854f 0xfc2481ca190fdd 0x7b427a4a1985e6 0x82442541ed89d6)) (q (w 0xa261438289053a 0x2aa425c87b0001 0xb4c4bc40ab8aae 0x7b2169c37306aa) (w 0x1141a040ab8156 0x24822abc2850506 0xcc1b549d393a6 0x268c22c407380e6)))) (q (q (q (w 0x3f43a6872e86d7 0x25fa07ec6c50fa2 0xa6c39945538aa6 0x192632487ba8d8b) (w 0x284a3a6c5530429 0xbd450849a389ee 0x12a625484a685eb 0x284e3fd89c31051)) (q (w 0x11c443883ff0881 0x287613587049437 0x154c43c823d0429 0x2c210ac05b0bc2) (w 0x5c438b40b18916 0x5bc39c423d8e0a 0x1f620b9c23d02e6 0x1f1211ec7db0906))) (q (q (w 0x100443e45539132 0x288e32083789133 0x27520f7c1ef0429 0x35c0af4215886a) (w 0xf0c44640d780e2 0xed40858422944f 0x20943ee869e9453 0x20cc31f88028d3f)) (q (w 0x18fe24c84931026 0x1d843ac81db0ec5 0x1a5443e86069007 0x210442488228c0f) (w 0x9c4994807900e 0xc0c01a83229067 0xc0e25d8000806b 0x2191c31b1245))))) (q (q (q (q (w 0xaac4b2484980f6 0x144c4fc49338e56 0x73c26a496592de 0xa9c4d441cf8642) (w 0x9a42b886de8643 0x11b428789c08dbf 0x16d2236c8770cda 0x532287c591045e)) (q (w 0x143c27c812f0452 0x15cc26488ad110e 0x1cc4394873b1116 0x1b2c35d843f0a7a) (w 0x143e46586a910ee 0x1b2c287840d0dbd 0x1ca439d88770d32 0x143e21f853d0e62))) (q (q (w 0x2222515c9890e89 0x1aa405384850d8e 0x21dc35d865f1196 0x221c3bd867f0c8e) (w 0x28ac200840d115a 0x225c21f84430a1e 0x162439887290e76 0x143e39c87450a7a)) (q (w 0x197c097822b0299 0x18a436f853d0aea 0x1a6436586a909fa 0x21dc46584d91382) (w 0x234c39887290e76 0x21dc35d86478a7a 0x1ce43a28409081a 0x11b410748978a1e)))) (q (q (q (w 0x1ce4287889710ee 0x1cd2107c7450a7a 0x1a0424289850762 0x2704117812f0b6a) (w 0x1cc4394873b09b2 0x15dc2b9853d11a6 0x1aea097c53d1116 0x4be3a2812f10ee)) (q (w 0x1b8a117c4c90dad 0x1c141d8c479030a 0x1aec11786470816 0x14f4097887709b2) (w 0x83a097c20f0e8a 0x26cc399422f8762 0x18c431583a106aa 0x1cec0ae85b50dc6))) (q (q (w 0x190430b87310e52 0x197c208840b0d2a 0x58429e88770d76 0x101c23a838708f2) (w 0x28744c4812f0e0a 0x4be1078745045e 0x248a107c6a109d9 0x8be0b0872b0b8a)) (q (w 0x1bb2203c35b0642 0x13dc279417d82fa 0x64c30c87868817 0xdac3f84411831e) (w 0x1adc50b436b904a 0xaf42da851d08db 0x1a4c27c829f09be 0x22242d185bd1356)))))) (q (q (q (q (q (w 0x16d4236429f853a 0xa440a2824e88db 0x187412e81ff143e 0x137e14e85a30c0a) (w 0xe543c2810b0891 0x19a4315820912a2 0x168c2de85b508da 0x137c4fc8359053a)) (q (w 0x146c1f8819c8893 0x5c1fb44f38c02 0xcd41de85b106ee 0x14a449d8417014a) (w 0x18ac189831709e6 0x190441b87eb0f1e 0x26ac34986950c02 0x22241ee89990d4e))) (q (q (w 0x74c27c89f9053a 0xc4e32686390fbe 0xb6449b84830af5 0x26ac34985150626) (w 0x13e423685b513f2 0x20dc3c785df0fbe 0xcd616187668627 0x254418988f90892)) (q (w 0xa7c23680010412 0x16f441b87eb0f1e 0xa7444483dd0b46 0x1f7c42284f913f2) (w 0x137c19a87ae853f 0x9b214fc7df053e 0xc4e288851312ae 0x23219ac69909fd)))) (q (q (q (w 0x171c44f408d8576 0x25a40508422877b 0x112634a89df020a 0x1eb226fc05d069d) (w 0x9fc127408d811a 0x168c30280c112d2 0x143e13089a889e7 0x15a21c7c391071d)) (q (w 0xa1c1428083013e 0xedc06483708a2b 0xe441f6837686e3 0x8c44d443779386) (w 0x146e2da86c71112 0x26c228ec40102c5 0x15a64b489a904fe 0xeb421683251341))) (q (q (w 0x14f4444457b8856 0x191e1f088a88c33 0xba4350c8610119 0x119c1f5841e8daf) (w 0x10c4219877a883f 0xe6e1cd88ee8e0b 0x82450689930f45 0x14e629c808c8e57)) (q (w 0x14e22ffc5ff0505 0x1cc61d684810a42 0x73c26a81cd01e5 0x1cce1668672839f) (w 0x1cca39ac4c9080a 0xbac22047338992 0x3de034814b01ee 0x160217ac00305e9))))) (q (q (q (q (w 0x1b822b1c2730ac6 0x250239cc6e502d2 0x4141b847858216 0x1eb64e387d886e3) (w 0x1ebe104825d0aad 0x2320b3c1671169 0x85c04647eb91ee 0x14d629a808c842f)) (q (w 0x232299c5330119 0x122c04645378a6e 0x122628c84888917 0x2322acc5590119) (w 0xf1c04643c38786 0xf3628c83cc878f 0x2321e7c519079d 0x155404643c98792))) (q (q (w 0x218628c89548aab 0x232247c519091d 0x27d4046489792f6 0x2216442808c913f) (w 0x23245aca070119 0x1e34046486d90da 0x23be51c808c8f1b 0x28b246bc8d70119)) (q (w 0x146453348f78a32 0x38e071808c9283 0x23207fc51901fd 0x17dc04642f985f2) (w 0x1af635e808c8bef 0x232448c8910119 0x1464321445188a2 0xeee1dd808c8c87)))) (q (q (q (w 0x23235fc6bf0119 0x1784046405b80b6 0x182e305808c8bc3 0x23209fc13f0119) (w 0x246c0464127824e 0x25564cb808c9237 0x23210dc21b0119 0x40404645998b32)) (q (w 0x136026808c8203 0x23241ec83d0119 0x218c046432f865e 0x1f1e28c87c690c7) (w 0x19d24abc51912b9 0x127c04646758a32 0x25764b3808c893f 0x232364c6c90119))) (q (q (w 0x156c046474d8e9a 0xa2628c82888ab7 0x232055c0ab0119 0x146431f40b18162) (w 0x7be0f7808c8c7f 0x181a4b3ca270119 0x69c04645198a32 0x236335808c834f)) (q (w 0x251a303c29b1351 0x115a335c9ab0906 0x19449444578986 0x1f4c4e187cc9253) (w 0x25ee0348156928f 0x22a4cbc9630f79 0x10c4ee408b8d56 0x106620c874e9367))))))) (q (q (q (q (q (q (w 0x1dc24e0c72d02ca 0x26ba038c06d00e2 0x35c3b849f59002 0x35407580b9026a) (w 0x27d44e0805d02c2 0x1b4047405d9382 0x58418d89af01aa 0x2644d7406d80ba)) (q (w 0x58402e808e8133 0x23c0388098811f 0x2e405e805d0f82 0x27040b0806d01d6) (w 0x200403b89ae80bb 0x20044e0406d9382 0x39408b80d480e3 0x5844d7811502be))) (q (q (w 0x1b402e80331382 0x1062019c6eb00e2 0xce019870d02d2 0xcc3e5829d1351) (w 0x9d4375405d8f66 0x1c621a896e80db 0x1de3d487a50ea1 0x21a2047c5d313cd)) (q (w 0x242c126409984c6 0x88c3a740d5849e 0x1b6a06bc7b30f76 0x26fc4bc40e58802) (w 0xffc34a896f0c82 0x1ed43df887d07f6 0xe4401584150066 0x50c0a7899709ae)))) (q (q (q (w 0x273c0338514822b 0x1b439680fb0542 0x168c46187bd112a 0x1dbc3e589991386) (w 0x45e3d980330f6a 0x14d41e482db0b3d 0x9b427b853b12aa 0x1a2c3de8391056a)) (q (w 0x45c09f87c901c6 0x33c26b87c10066 0x21b4260848b07da 0xba401582f30f86) (w 0xed400f4115822a 0x1edc4e187bc803f 0x249438941178066 0xffc34241358f4a))) (q (q (w 0x1f4c47a894682bf 0x100c08b424d922e 0x1e8a136c7bd0e1a 0xed407689db0b1a) (w 0x267439e42b58412 0x19aa16dc1610302 0x7f429a43c989f2 0x96c2bf85c28807)) (q (w 0x14560d481a50356 0x201229ac6050b45 0x1f0428a85350f52 0xb6c23c457f923e) (w 0x145443b86170e36 0x100c12742db923e 0x1454250849b05b6 0x20ba16dc91f0f82))))) (q (q (q (q (w 0xb6c321865f0972 0x145424e849b0f2a 0x6bc0d481ab034a 0x20e446588650afe) (w 0x16dc46c891f10f2 0x1a343af42db9196 0x96c3ce42db85b6 0x126e131851c8807)) (q (w 0x2ce16d82c30165 0x216dc63312dd 0xc5420140b38166 0x247c3e080b3143e) (w 0x185c46c8795053a 0x6940d487d710ee 0x2ce00082bb0356 0xfd20d2c6150f01))) (q (q (w 0x1d5c3b384010d56 0x6ae29583f48353 0x12244ca83c305cd 0x12fc4a1883306be) (w 0x1a52201c0b3004e 0x5fc46e449d8d5a 0x11de1d084768943 0x7443f083c90fb5)) (q (w 0x101c0fd8913134a 0x54445480010576 0x1a542dd81610302 0xe741f083c308f2) (w 0x36c05f883306be 0x9c0178943005a 0x2cc48f80af01be 0x101c4788832880f)))) (q (q (q (w 0x100c48f80af01be 0x2bc06f802f005a 0x39c2c04407923e 0x11d41ce847907c2) (w 0x2cc48f80db080e 0xd7c41983ab01cf 0x247c06f802f004e 0xe7605783cd05c2)) (q (w 0x6840db82bb03cd 0xe74000857d09a6 0x250c1e6886105c2 0x2bc06f802f004e) (w 0x74427041b7923e 0xb44cc869103f6 0x437e8703004e 0x6dc1e181ef1126))) (q (q (w 0xe1419288331286 0x2bc06f8027005e 0x21320dbc0b3123e 0x40c1d241e7901e) (w 0x24541ef89ef007e 0x1b94300869112d2 0x7ac34a89990cfa 0x5405f80010576)) (q (w 0xe1c1b480af01be 0xbc1c283251066 0x247c05780df004e 0x1bfa1cec0e7036e) (w 0xf3642288250802 0xeb405f81eb073a 0x9c01789430056 0x37c419838701ce)))))) (q (q (q (q (q (w 0xe760db891f015e 0x4ec15684010d3d 0x1ae43e78923135a 0xac0b080f304b6) (w 0x22a40f3413b91ce 0xf3440384831276 0x181434883f50276 0x168c4cc866d0c02)) (q (w 0xf841e188770d2a 0x6dc1ce889307c6 0x36c01583ad017e 0xd7c07389430046) (w 0x10941928833070e 0x37c013802f070a 0x100c059891f015e 0x2bc06f802f005a))) (q (q (w 0x266c31040e7923e 0x2fc23c81610302 0x1b942d186f3112a 0x4ee48f80db01ce) (w 0x37c09d83ab1065 0xf2c17182e1123e 0x6a209dc0af01ce 0x1d644c8876903de)) (q (w 0xfd20d4c0bf0eb6 0x1fb20dbc40108ca 0x424082878f106e 0x107421184010866) (w 0x18044ef83f507be 0x6a400a80bf0d2a 0x9c0178385064a 0xac06d813b08ee)))) (q (q (q (w 0x7bc1d6891f01be 0xab605780e7079e 0x6de40d81b71021 0x10721afc6a31449) (w 0xd7c4ef8877066a 0x207c42d81ab080a 0x174c41488230fca 0x16240f781b7055a)) (q (w 0x135c1f083d1017e 0xd3c01686a10352 0xc9400383cb05c6 0xe1c013802f070a) (w 0x36c09d84771066 0x37c01580e7079e 0xab61d6891f015e 0x101421d81090be9))) (q (q (w 0x277c1fa841d0846 0x207c41586950c02 0x2044414877f0fca 0x1d1c0bf80f2866b) (w 0x79c0d584e504b6 0x6dc4c8855d109a 0x2fc19a802b017e 0x6a415685870056)) (q (w 0xe1c192834f0d42 0x1c1d68833070a 0x8c017802d002a 0xb8c17083cf004e) (w 0xf2c1f083e307a2 0x36c073813b08ee 0x8e48f80af01be 0x8a013c2630ad1))))) (q (q (q (q (w 0x23a41f940238d1a 0x14f40f3402d88e6 0xb9a017c5750af2 0x2cc04440af8166) (w 0x36e05988b48113 0x3a008c0b30021 0x2cc005400f8166 0x39e05988748017)) (q (w 0x38a079c0b313a1 0x2cc35e40e38166 0x6a605983a28277 0x7a20d5c0b30a5d) (w 0x2cc41e41b78166 0x7a6059832e83cf 0x195a156c0b31125 0x2cc24642e78166))) (q (q (w 0xcd6059874c865f 0x1b321a7c0b30ca1 0x14b426e40b38166 0x29447e83c086bf) (w 0xbcc4fe849d07a6 0x24544b4803f00d2 0x26a41ee858a814b 0x26921cec88913a6)) (q (w 0x5940688a0510ae 0xb0e161879a8747 0x1d4c1e0c0d10939 0xb5416887e30586) (w 0xb0c15f87b48587 0x13407142c38f36 0x13624582e10f1a 0x38e35081c10001)))) (q (q (q (w 0x4dc0e0c3c70d91 0x6541a583830df2 0x1341e541cb8396 0xd840e5800d0d7e) (w 0xaec0fa81f9024e 0x122c0e2886d0d42 0xb7c2fb404d81c6 0x13648f804c81c7)) (q (w 0xd840e2c8ab015d 0x16020e5c04d0916 0x7e60e585551122 0xc40ca834708a1) (w 0x14340d0850709aa 0x49c3f580318916 0x72c170804d06c2 0x11d20cac1f90916))) (q (q (w 0xaee1a581f986f6 0xd840938195001a 0xaca0cac48b009a 0x11d4145837b133e) (w 0x140c2ac859b0472 0x49c0e5878d032a 0x656026848b0fd6 0x2bc13a85590ffd)) (q (w 0x11d411c83190752 0x65c0f089fe8397 0x2bc2ac8955078e 0xa3c0e583070602) (w 0x65e0268501032a 0x14040cb878d0389 0x27a20cbc04d0916 0x227c0e2c4750df2)))))))) (q (q (q (q (q (q (q (w 0x7120cbc48b032e 0x7e430f41c58916 0x122c47781c505c6 0xb8c2fb404d809a) (w 0x65402684e7032e 0x13451080ae838b 0x65c07141c5838a 0x7140ca804d09ce)) (q (w 0x19c0848152809b 0x1e8c4f189b081c7 0xd0c4a4895a832b 0xe24238419792ea) (w 0x10b4285812a838b 0x72e0d484748257 0xb6a0f0c8cf07e9 0x10dc0fcc2c30596))) (q (q (w 0x19ec01542398552 0x5bc36e428b85d2 0x8ac11989ec82df 0x41400d89b4851f) (w 0x25a424e83ff007e 0xb0c1da808b122a 0x886263822085a3 0x1e0a16ac2b10e95)) (q (w 0xb6e0c681930d1e 0xe3407180a90e09 0x1a5443e898b0b76 0xb0c42e42df8586) (w 0x93c2e781508603 0xc661e9841c82a3 0xd1e49a836f10f9 0x94c1b381b10b61)))) (q (q (q (w 0xd2e16180d11406 0xe2417989bf12dd 0x16cc2f389fb036a 0x41c03483470b62) (w 0x1a543208969122a 0x9840b743678586 0x17c156809082df 0x1ac2048c07b02fe)) (q (w 0xb0c2d5436f8586 0x16161800486f7 0x16ca1e3c2c30b61 0xb0c14643cb8586) (w 0xf3616184fe851b 0x18920b5c2c302d5 0xb0c16e43cf8586 0xf7e161862885bb))) (q (q (w 0x18aa1f0c2c30ef5 0xb0c2ed43e38586 0x100e16185a487e7 0x26da203c2c30b51) (w 0xb0c34144258586 0xb5e16182d6886f 0x25e2228c2c314dd 0xb0c45944658586)) (q (w 0xc16161830488ef 0x56a149c2c30525 0xb0c443415b8586 0x1176161845c891b) (w 0x2a2263c2c31159 0xb0c03140a98586 0x436161810c80c7 0xf5a220c2c30881))))) (q (q (q (q (w 0xb0c08943d78586 0x134e16185be8227 0x14204ec2c30139 0xb0c35240518586) (w 0x8de161823689ab 0x27ea1cbc2c3072d 0xb0c1c544e18586 0xe9616183a48717)) (q (w 0x286a272c2c30c65 0xb0c36f44e78586 0xc4e161831289ff 0x17fa28ac2c30c35) (w 0xb0c382451d8586 0x14be16188c88a57 0x29207bc2c301ed 0x4b445f40a58586))) (q (q (w 0x3f60a180fc8587 0xb3a2bcc0fb0c11 0x168c30e857f8b96 0x30c0df88de8b17) (w 0x7cc00740c38312 0x61c2c588670ac6 0x11e415380530a12 0xf0c43084891152)) (q (w 0x13c37c8399084e 0x169c48f8381001a 0x15c1a280070102 0x48c117804b0252) (w 0x71c0fd404b823a 0x340bb88610afa 0xf0c4ae405380ae 0x2034248405380a6)))) (q (q (q (w 0x1b94375817781a2 0x14c1568427075a 0xac1c0846105d2 0x1c04085a7123e) (w 0x48c11780f5068a 0xec0614053823a 0x1b9415981a104f2 0xcbc156894f0b3a)) (q (w 0xac06f838110a6 0xec17186468077 0x20423082e9084e 0x3409480f5068a) (w 0x474091822f000e 0x3648f80530096 0x1cb43e581670f79 0x17ac1e087c50f66))) (q (q (w 0x341538427075a 0x1184174804b00a6 0xd140408381070e 0x8bc094891f0056) (w 0x7ea006c11d0246 0x342e38127096a 0xd1404085a708c2 0xd14216800700ae)) (q (w 0x254c47240078002 0x142c003819b000e 0xffc1fd816a801b 0x22f44b78871137e) (w 0xee43b866d1356 0x1da2025c5cd121d 0x15e415805382da 0x1094040c9bf09c1)))))) (q (q (q (q (q (w 0x233a061c0cb07da 0x93a06fc30f06b2 0x48e13185770a3e 0x12e1a3804b02a9) (w 0x1fe417982410225 0x56619881588253 0x152c05b82030469 0xfcc2eb829904d2)) (q (w 0x2de0d985e5080e 0x59e14180450509 0x61e148824912d1 0x16b20c4c0410681) (w 0xd0c006419b8806 0x1a340f541b392b6 0x71e24586be837f 0x5020f9c16d0ea1))) (q (q (w 0x1a5202fc05f0562 0x5420a0c2f31446 0x8be13282038182 0x8ba11ac0410749) (w 0x22bc18a422f8412 0xd544b7426592a2 0x1a54320838906ea 0x125424b89c884f3)) (q (w 0x132c08689c8850b 0x99c11982ce8563 0x100c29542678a9e 0xdcc1ba801b0622) (w 0xace07181050836 0x2a416f840907c1 0xb3e34a85bb01c6 0x1d1a171c0bd015d)))) (q (q (q (w 0x17c008412f825e 0x12342ef40118172 0xcbe496882280bf 0x1b6a0f9c1f30fa5) (w 0xab41c04331859a 0xd1e46080ec868b 0x10f214fc29f1099 0x1282164c0ed0592)) (q (w 0x247c01940bd817a 0x151c44e852e86e7 0xe5434b89d486eb 0x1aec12f857306ea) (w 0x100443b86730d32 0xdd6346895884bf 0xce61bd86370671 0x19b44e28277059d))) (q (q (w 0xc3c239437b90ee 0x110c26384e107ee 0xf06034815a8733 0x29c3d284a50909) (w 0x1a0422084330552 0x177c2da863507be 0xaa62008808814f 0x1521f9c10512d1)) (q (w 0x94a02ac0190036 0xfb4212441b8412 0x134405744258192 0x118614e850e8867) (w 0x1274239c1fd0e61 0x12960d786d68943 0x16dc46d812307e9 0xd640f0412390ca))))) (q (q (q (q (w 0x1804187801b007e 0x24d44b489151316 0x204c28c88110d2a 0x37a0f0c08b0efa) (w 0x262c43e87f30eee 0x245401f801b0096 0x1a5430083f512d2 0xfda25ac93501bf)) (q (w 0x27f430087f101be 0x12c41140df8d2a 0xe9206fc0df0fea 0x17e429543f78036) (w 0x18040de830f003e 0x7e34a898b10fa 0x6f606f869b1269 0x19c0a980470281))) (q (q (w 0x26fc1c68a190476 0x33c44a88db117a 0x232c4d5898b10fa 0xe3617989fd0b46) (w 0x6d4265c3c70bcd 0x1f42284c01909a3 0x14942918209076a 0x146643588108a17)) (q (w 0x183c4ee846902a5 0x14ae34a89df0b76 0x1eba20ec32b0839 0x152e35c8547858e) (w 0x138205dc2730175 0x45a139c467083a 0x41c1d2441d91ce 0x16d427045638206)))) (q (q (q (w 0x106e068841a8ae7 0x1f4c3de80d10a95 0x18144cc88c3103e 0x27940b1454b8b46) (w 0x33c1e5457d8ece 0xb4430784e10192 0xe343db401f803e 0x3443df80d10ede)) (q (w 0x16364e187f4819f 0x20621280810651 0x16322cec0cf0379 0xa0a067c1bd019e) (w 0x287a0dec2090596 0x230c43b86170a8e 0x9c43f042839332 0x1682138c81d0f96))) (q (q (w 0x127400d8311080e 0x26cc111408b8116 0x1ef43d98649003e 0x1a9c498869513be) (w 0x146200fc3b51332 0x7c068849105a2 0x16ec353863f1262 0xac1da86951332)) (q (w 0x2e00585d4803f 0xe8a165c49113ed 0x1eec39b881b04c6 0x1efc26987c88747) (w 0xa741ce458d8f86 0x207c41588250b43 0x130c12f45a58efe 0x202c14e89d28b4f))))))) (q (q (q (q (q (q (w 0x27439345a980ae 0x16ae4058964813b 0x1dbc3d985a10f89 0x4543db45b18f7e) (w 0x68c06a411581a2 0x109621284e08347 0xb3a2d9c5dd106d 0x1f543ef87b308a6)) (q (w 0x1f4c34a88bb04ee 0x18ec1b6821484ef 0x101c1a68250842b 0x19c10a877f0ba6) (w 0xcc06889d912f6 0xdc42d186050216 0x18042dd899911f6 0x2140a189ad0d2a))) (q (q (w 0x49c1b084b2842b 0x18240fe81d10c16 0xaac36a42cf8f0a 0xaac0928a04869b) (w 0x6721b6c6eb0e5a 0xaac376440781a2 0x3340e982368967 0x1edc4e28223141a)) (q (w 0x1ddc3e689d70fee 0x1ff22dfc1430fe6 0x1f343fd87b70d0e 0x28244c487e08b87) (w 0xdfc04945c78fbe 0xc2618483828b9b 0x1ef210bc2170775 0x80411c43bb8eca)))) (q (q (q (w 0x9dc4d489b100e2 0x28243e984090722 0x251c3e687df0f66 0x16b22e7c7d50ee6) (w 0x176e14c80410152 0xa444de8223138a 0x20dc3c787c90412 0x103416f45dd8216)) (q (w 0x22640ce42df86f6 0x17742f2c39106f7 0x17de24d819c8beb 0x17d43fd85f98f6e) (w 0x8da2fac91f0b9e 0x33411185ff80ce 0x207c10481510c2b 0x1fc43de85d30efe))) (q (q (w 0x247c2e7810b0bea 0x20442fb87ba82a3 0x247c0a885cf9036 0x1b5413a862082a3) (w 0x1a542dd86ed0556 0x1bdc11b45f58f66 0xdb230dc6eb0dce 0xaac36a861f80da)) (q (w 0x187403380690c36 0x17d42d18223138a 0x1c42310c151123e 0x99411786c506fe) (w 0x42c31087fb0f6e 0x8be0a8891f0bea 0x1ae44b982ab0de5 0x181448f87bb04c6))))) (q (q (q (q (w 0x8bc3e8881b0b46 0x58c3e9415182a2 0x7a117c7df1412 0x247c0a883690946) (w 0x17d63e7822e84cb 0x99648f82650b9d 0xed40bb881901f9 0x1ec1c182e9033a)) (q (w 0x1ecc00086ed0742 0x18860a8891f04ca 0x6743758209081d 0x47a207c10b0b96) (w 0xed418481770556 0x1ec450819d05d2 0x42c20783a10002 0x99448f81510c42))) (q (q (w 0x67413a83a2823f 0x47c0a8c7d10de6 0xb2208fc91f04ca 0x146448f803301a2) (w 0x5b4042814303e6 0xaac3874177823e 0x1c52184c6ed04cb 0xb221d1c6f31002)) (q (w 0x3440b483090216 0x98c21e440f810a 0x34420787d11036 0x2140bb891f0066) (w 0x101c4e2411f823e 0xb7e16f89c482ef 0x26c4204822b0471 0x1f544e182771352)))) (q (q (q (w 0x1c43d987df0ee6 0x103e50487d30722 0xe441bd84070f91 0x2a4109437b938a) (w 0x207c2e987bd1352 0x2714033837b0efe 0x84e48f840f0446 0x84c3db81770f99)) (q (w 0x84e48f85cf123e 0x26c406a80cd0995 0xc5419684490b5e 0x1f7c3d98a090fb6) (w 0x38c302861d0faa 0x1a4420885a3112a 0xd343e2437b9332 0xefc068861e881f))) (q (q (w 0x11241ea83cb0c9a 0x103c196879f08b2 0x88c4e280690c36 0x38c208837b0216) (w 0x277c2d188950c3a 0xdee4cc86910d2a 0x546109891f02a1 0xdec33182ab0ddd)) (q (w 0x84c026891f02a2 0x54608f84a30286 0x84e1ca84310a5d 0xdee3de88e702c5) (w 0x11240ce85af1405 0x1814376804f064a 0x17d42d189a90002 0x1f543b987b31412)))))) (q (q (q (q (q (w 0x54648f8151023e 0x84a1dfc1770f91 0x1dbc22288990c1e 0x98c2e982690f7e) (w 0x3444e242138216 0xefc0ce821306f6 0x1352109c151123e 0x1cb44e2829b0192)) (q (w 0x9a43df876f00da 0x1cb2207c10b04c6 0x103c0bb806d0c0e 0x54410983bf033a) (w 0x17cc2b44151923e 0x1f4440d87bb04c6 0x25b20a8c91f02a2 0x240d342138746))) (q (q (w 0x7f43d4860b035e 0x174c2d189b10c0a 0x34408f804d0916 0x260a880850066) (w 0x19a422681ad126d 0xf1c1e583d50cfe 0x25ec3cf821500ce 0x25641b5837113b2)) (q (w 0x24ac0f985190efe 0xcc0688323025a 0x18042d18895010a 0x2664348869513be) (w 0x69e0b6831b0286 0x69a0d6c1a908f5 0x247c004811f0946 0xc8c109815102da)))) (q (q (q (w 0x260a881690286 0x218c52f82e3039d 0x85c0f341a78916 0x6220e7c48b10f6) (w 0xa743c2828703fe 0x230c0ab81cf00ae 0x1ea430185fd0b76 0x69c0d281af0372)) (q (w 0x416088cd0976 0x7ac28c881f0ba6 0x122c44d81f312da 0xc8c0b084d7009a) (w 0x240b6811f0286 0x21448f803301a2 0x120429c41b982a2 0x74c19983ad09c6))) (q (q (w 0x1a544ef83a508b6 0x7f410387a90032 0x27642d189b10c0a 0x14643bf85d312b2) (w 0x5b40a181f312da 0x73e042803301a2 0x79e0a1837f0e71 0x1ec1cd84df0129)) (q (w 0x5840f383a1009e 0x6e40e781430646 0x5440048369123e 0x11c2004c001023e) (w 0x17b2027c3890886 0x35204ac083078e 0x47e2f3814d124a 0x93c08f80a10169))))) (q (q (q (q (w 0x15b4053822b0a4e 0x1814353810d1392 0x26a420684090d32 0x168c4cc896f1132) (w 0x1dcc3ea822f10ee 0x1ecc3e983910fbe 0x128c2c4891f1412 0x1f3426b8009082a)) (q (w 0x131c0ae85b48143 0x21dc4b7840d0c2e 0xe4405087e11386 0x1dcc3e687df0fa6) (w 0xa644d440a18faa 0x16f435385470262 0x1f2410485a31332 0x175a053c8370f1e))) (q (q (w 0xd04317872b0ede 0x26fc033806905fe 0x281414c816b04f2 0x12542b8856d1352) (w 0x1a64320810d1392 0x226420684090c2e 0x270c4b788770d2a 0x128c48f80a70722)) (q (w 0x28400484d7082a 0xafc2fc40b58b12 0x2d43fd810d8002 0x1f24141884c816b) (w 0x13fc3e5411f906e 0x98c2b787bf0ede 0x54614c81a2829b 0x26a410487931076)))) (q (q (q (w 0x18140a6805d143e 0x102430b86990d96 0x270c43b85a3081a 0x135c251891f023e) (w 0x1eda02ec0b50142 0x1ff400082bf0506 0x135c05a805d0fe6 0x54418a405d8142)) (q (w 0x1ef42e98209016b 0x185c302891f029b 0x207c41488770b46 0x128c050805d0efe) (w 0xe443e7887c80bb 0x13820dcc7d30143 0x1a4336815b009e 0x2454025887712d2))) (q (q (w 0x79e12e8572839f 0x20dc3c781cf1099 0x19c03482368427 0x19da10bc915042b) (w 0x4ec3a2883505f2 0x252a115c0f501f6 0x175c14c81ff04ba 0xfec2dc82b10d12)) (q (w 0x124436984550ba2 0x5d400088b70456 0x1f2410983910b12 0x135c25188370f1e) (w 0x12a109c2eb0916 0x67408a82130802 0x6e402e8009123e 0x17620382168097))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc40f891f0f7a 0x1fc2025c1b90096 0x12e02587fb021a 0x4086c6610019) (w 0x34409141b98686 0x84e33080008247 0x12e00481b90095 0x1f7c0538589023d)) (q (w 0x26a41558124814f 0x47e396829b0b16 0x117a115c2830ff9 0x44a049c2ab0126) (w 0x26c409682878416 0x24c1908969122a 0x1ecc50480d10dda 0xac620a87730f9a))) (q (q (w 0x9a171c06d023d 0xac417182eb81a2 0x247c25180a7033a 0x29e025800909ae) (w 0xea40dd8275085d 0x12dc18f81370276 0x4de245817508ea 0x141c01881a103c9)) (q (w 0xcfc0e186a114be 0x122c10d879111a2 0x4dc52e8031857e 0x122c0a180090096) (w 0x2c40e3413b814e 0x12da058c8970786 0x5d40578475063e 0x238c15341bb8916)))) (q (q (q (w 0x282437681a91352 0x1e3c10b87c88353 0x3ec4b441e5906e 0x98c4d4421b8e5a) (w 0x86e0f282a70436 0x79410d802700d9 0x45405881bb0352 0x24053813b033a)) (q (w 0x12941fc40278096 0x185c2fd88e10f52 0x9c3db86d10b86 0x2c40dd80db075a) (w 0x29c09d819d022a 0x4ca013c0090096 0x2cc216812b1402 0x29e003834308f2))) (q (q (w 0x341d086610dd1 0x12c01383430366 0x34421e40278012 0x247c025c0330ba6) (w 0x50c0b681f3010a 0x69a095c02701b7 0x122c01881c302ea 0xb1441a80888267)) (q (w 0x71c1d6849d05d2 0xbe43c08133022a 0x2140b080091162 0x5b40a189231136) (w 0x226095848b004e 0x2241a1810d0779 0x226004812b0916 0xcc2e5843d0dd9))))) (q (q (q (q (w 0x4340b48264821b 0x247c042803301a2 0x10f2095c0270112 0x43409582ab024a) (w 0x21448f803301a2 0xc2086c089004e 0x19c43d44031826e 0x232c24e85b705d2)) (q (w 0x454019848b0b96 0xc40e383ad010a 0x22449982f91162 0x4340048143004e) (w 0x58401880b1035a 0x9c04489331162 0x9e08680090286 0x22340d983c30df1))) (q (q (w 0x24044810d004e 0x1f344b887d2804f 0x1d1410487888063 0x1f22044c7df0f92) (w 0x1e3c3fd87df00ba 0x1f3c4a3410d906e 0xd743d389be8257 0x7dc10481508267)) (q (w 0x1fcc3bb86d10f6e 0x128c46585b70bca 0x1dfc40f814c826f 0x16dc086812b026e) (w 0x247c43b88cb0c2e 0x12c042410d8946 0x432025c14303e6 0xaf43c9410d81b6)))) (q (q (q (w 0xbf41fc412b8322 0x1fa431883ad07fe 0x6407a815b0856 0x34420d84910486) (w 0x16ec3c788290f92 0x232c2db86950c02 0xd3c1e884e4826f 0x21dc35d84010b66)) (q (w 0x9a437588491132 0x48c09dc76f06f6 0x280a091c8cb0802 0x48c3de85d30412) (w 0x16dc48f85f5026e 0x24251819d1196 0x43606d810d06d2 0x3ec14d81871409))) (q (q (w 0x1fea091c8770c2e 0x26b43c7883700ba 0x247c3e487df0286 0x53609187c8826f) (w 0x19341ff82fd1421 0x40c0ad87e90c62 0x344248801501ea 0x180417c819d0cee)) (q (w 0x5343a286950b76 0x1f2409b8369000e 0x26b43ef8829123e 0x105425181430f1e) (w 0x55209bc009021a 0x2843e6414d819a 0x674175841c8143 0x28648f81370142)))))) (q (q (q (q (q (w 0x1ef40a8c2eb0339 0x4dc05081558fa6 0xbd40da40a1923e 0x16d42d6864d0bc6) (w 0x7fc3d486950c02 0x174c46589b10b6e 0xcc068877f103e 0x2140f9892b02da)) (q (w 0x128c0a1891f0142 0x2860868009082a 0x5a64b480f50fd1 0x28448f813b0339) (w 0x67424d81370012 0x4dc48f8155026e 0x127c192835e826f 0x12fc15683850902))) (q (q (w 0xc1c49c8075035e 0x16dc348878104a2 0x232c4cc82f903fa 0xcc06885d31362) (w 0x248c0f5895902da 0x1c48f8137010a 0x2408680270142 0xf044b440338286)) (q (w 0x31c1e54075922a 0x1baa050c075019a 0x4941ad82ab0246 0x247c01989a91412) (w 0x1dcc14387cc821b 0x10f44d8891512d2 0xac40ce4137825a 0x247c2d185bd0112)))) (q (q (q (w 0x1b8a09dc0090066 0x1cec10b8155869a 0x1b1414d811f0e52 0xcc48f810d0276) (w 0x49436a8136821b 0x11e4086806d0302 0x247c0198009082a 0x4360e586ec8013)) (q (w 0x5542b4411f8066 0x185c1b6812306b6 0xb1c2c5413790ee 0x15a209dc1250556) (w 0x4dc036813b080e 0x247c0198885023e 0x84208fc0270012 0x17c406a81b50006))) (q (q (w 0x27cc0ae85ad0bc6 0x1f7c3d98a090fc2 0x2425187d50ee6 0x21dc30b88cb0b6e) (w 0x1352001c11f123e 0x1dbc004c229013e 0x48c3c489a50f7e 0xa9c4d4835b01f6)) (q (w 0x168c2de86950b76 0x1b40a8829e81ab 0x9c08f800301aa 0x1bb2001c91f0066) (w 0xcc3ef8a090126 0x15fa049c19d123e 0x11d414d86170742 0x47e036872d10ee))))) (q (q (q (q (w 0x15a4092837f06b5 0x24c08f80d10246 0xcc48f8003033a 0x47e03d834e8127) (w 0xcc3d9806d01a9 0x1f82092c91f0126 0x48c3ef87db0c32 0x171a09bc12f054e)) (q (w 0x4dc0ce80330b9a 0x9c049891f024a 0x4ee131829e826f 0x49406881370ad2) (w 0x4de0138093033a 0x54601f80a30749 0x24544b489b10032 0xda43ea877313e6))) (q (q (w 0x34409d856901a2 0x24c09b8125033a 0xcc18d8003004e 0xdfc2e287388007) (w 0x8743e9403382c2 0x2042049c7d10f9a 0x1b3c4ee412586d6 0xa6c2bc41379022)) (q (w 0x5d607a860882ab 0x63c39b873b05bd 0x254450681230d8a 0x3f4049808f0112) (w 0x277c43b8617048a 0x2262d185bd0d2a 0x9dc18a847f1361 0x1dcc3e687df1412)))) (q (q (q (w 0x185c12287d10faa 0x226044812d10ee 0x712047c5bf0fdd 0x177c2da83df0882) (w 0x196400040938546 0x69e07a842c81fb 0x8e20d4c0f50af5 0xc5440b84090a82)) (q (w 0x6d63d98a09045e 0x21dc30b86bb123e 0x1dcc3ef87d30fa2 0x6ee2c480030faa) (w 0xf320e1c91f0f91 0xca422984090722 0x1f0c3db87bf022e 0x19b42c481c3123e))) (q (q (w 0x71600188770d32 0x16b20e3c5dd1035 0x50c4eb8063050a 0x54c18e8a0c8397) (w 0x6bc0c6801d0396 0xc5445285690532 0x82400081c704c6 0x1a6430b81c5048a)) (q (w 0x16dc34a85bb10ee 0x15041a041c59196 0xafc3de8901141a 0x20a43f880e30002) (w 0x7144088519103e 0x1a542dd88770d76 0x32429540e38006 0x72e0208094838b))))))) (q (q (q (q (q (q (w 0x247c3e48a0d018e 0x217c0858223002e 0x16ec0a1878f1036 0x88425441e58d2a) (w 0x26f421885210a3e 0x10c02080d90846 0x1a544ef88770d76 0xcda06cc8cb12c2)) (q (w 0x1ac22485c10c46 0x5c0e280d9074a 0x130c11189c50c1e 0x1efc3b787bb0c92) (w 0x16b2035c0030f86 0x36608580631026 0x54c506806501f9 0x6bc0c6801d01b2))) (q (q (w 0xc5445285690532 0x247c035820904c6 0x16ec43b861703ca 0xda446585b70d2a) (w 0x3241aa8468803b 0x1ae00b89db1452 0x240450685410311 0x20a4111891f0f7a)) (q (w 0x744088519103e 0xc43b86bb01c6 0x54a00ec1bb09ae 0x16b4054806300ce) (w 0x151c06689a90532 0x1fec48f87c9042e 0x16ec3ef878f106e 0x3f62d185bd0d2a)))) (q (q (q (w 0x69c0e88a0d0385 0x1f7c07e834309ea 0xf3207ec4d7091e 0x270c34c8409081a) (w 0xe443ea88770062 0x3f426b85890f9a 0x6ee00187d9003a 0x145c3768387124d)) (q (w 0x13ac27b88770d32 0x130c0dd83bd0686 0x7407e848f0fb2 0xa642a441bb8006) (w 0x85c18a88a5019a 0x20b43c187c30412 0x16dc43b86170fea 0x10241e641c59196))) (q (q (w 0xe444e1832908a6 0x13941e641e5850a 0xa64204840d03f2 0x1edc368831502c6) (w 0x130c42881e50fe6 0x135c2c4891f038a 0x19b430b801d01fa 0x232c4b088770d32)) (q (w 0x14120fcc0030376 0x1f0c506821181ea 0x145c1c381b28437 0x247c10d84c30367) (w 0x13ac27a84f703a2 0x21dc34c81f90686 0x7407e848f0376 0x52c0a041bb8006))))) (q (q (q (q (w 0x10b41d68325093a 0x7e617980f50856 0x16d427b838b0a2d 0x150429f82970b3e) (w 0x1ef448083150a76 0x1dfc3f88001057e 0x3f441184c3103e 0x1aec34c8617003a)) (q (w 0x86e00181bb10ee 0xd0c27584f70365 0x21dc26186990436 0x123c07e81bb1046) (w 0x1f7a00ec01d0006 0x2243d940fd838e 0x1d2044c01d0b12 0xf841f180b70152))) (q (q (w 0x564253893705ee 0x10242618483031a 0x270c19481c508ae 0x114c04480e3050a) (w 0x19b448f808f01fa 0x232c4b088770d32 0xc00e89990d22 0x1f7c0da87d08113)) (q (w 0x1aec30b87d50ee6 0x74c1d2408f90ee 0x3340638a0d0153 0x217c3e4810b0446) (w 0x50c3c7881b108a 0xe92071c6950b76 0xe1401e83250892 0xf603283690ace)))) (q (q (q (w 0x35c4e3805505d2 0x1f0c3b787bb0aa6 0x232c4b081430f8a 0x247c2c4808f01c6) (w 0xc00e808906d2 0x2834054815281fb 0x33406382a901b2 0x93c0b18299031a)) (q (w 0x8241318315114a 0x247c04780e301fa 0x185c2c4808906d2 0x16dc34a85bb10ee) (w 0x226001801d1196 0x112420183b307c1 0x5643cf82ed126e 0x277c3f881250d9e))) (q (q (w 0x1dfc41288110d2a 0xba4010803d103e 0x208c4e3822308ae 0x20943e9877f1052) (w 0x2243ee88110a32 0x266434888cb12c2 0x5aa01ec003003a 0x24dc18a84090126)) (q (w 0xc43d9894708a6 0x1f7c3ed823d0f9a 0x19b430b87d50ee6 0x284334403190ee) (w 0x48c0ac89370896 0x1f24241832907b2 0x210442287fb1426 0x22643b866d0f1e)))))) (q (q (q (q (q (w 0x56449b8021016d 0x115c2298329138e 0x1f143db87bf0aa6 0x214434888770cda) (w 0x17dc46589610986 0x247c0188089038a 0x744cc86910b12 0xc601e84150006)) (q (w 0x8411988d505f5 0xc5424d8817081a 0x282411787ad08ae 0x1f6c3ec823d0f66) (w 0x185c3ea87730fbe 0x232c4b088770d76 0x109c19d88a88113 0x1494294853b075a))) (q (q (w 0x21143e484830412 0x23e46586a91082 0x1f0c10482630169 0x21dc30b882d0f06) (w 0x1e82049c8cb0b6e 0x25bc1e8840d126e 0xe1c156887d1132 0x209c00040a986d2)) (q (w 0x271c17480210152 0x1efc375855308ae 0x24c4cc86910f8a 0x17dc00188cb12c2) (w 0xda448f8089011e 0xf4001801d0062 0x226248819c8063 0x6a400082bf0f7a)))) (q (q (q (w 0xc43ee88250fa6 0x16ec3548691007a 0x7434a88cb1332 0x176c144401d8006) (w 0x271448f87cb062a 0x22e441d879310b2 0x21dc30b8143103a 0x168c2de86950b76)) (q (w 0xf603185ac8063 0x102420684ff0ae9 0x222c34c86bb0d96 0x1f64261853d10ee) (w 0x1f543b987df0fc2 0x1ff407f8030811f 0x21dc336869903ca 0x135c2478843109a))) (q (q (w 0xa0c0e14031811e 0xa0c3dd40a9906e 0x103427f40b59026 0x98c44587bf0ede) (w 0x24c34c86cb087e 0xa7443b896b1352 0xc4054891f0a7a 0x135c00e8003011e)) (q (w 0x26415f87bc8063 0x14f4261829d0002 0x1f4c41488231056 0xc600e80030062) (w 0x247c3e58263005d 0x21dc35d884d0aba 0x13e44dd84c6805f 0x211449080938a36))))) (q (q (q (q (w 0x1a6441b878f1082 0xc4a04cc8770d96 0x5742c886190f0e 0xbc14e80990a7a) (w 0x23c43b86170d96 0xbe018801d0006 0x88449b83d50a5d 0x258434884d902ba)) (q (w 0xa744c286170d76 0x14f443b88cb1332 0x207c41488231056 0x1f7441287d30efe) (w 0xc00e8031005e 0x42c215881a803b 0x83410284d501ea 0x20dc4c28525075a))) (q (q (w 0xbe46586a90f1e 0x70a018c2bf0f91 0x16f43ef88370a8e 0x1d12047c4d70b46) (w 0x23c36e870104ea 0x23e43b86170fbe 0x138c00b8043078d 0x9fc13e896902a6)) (q (w 0x177c35b811b041a 0x1a542dd82990b6a 0x206a021c8cb0d52 0x26843f38325034e) (w 0x83428f83dd09aa 0x1adc391811b04ce 0x8c438085b50556 0x1e3c41b8043005e)))) (q (q (q (w 0x1a544ef88770c2e 0xbe24188cb0d52 0x120c01780431351 0x2664348808f108a) (w 0x20dc3c788410fbe 0x1ae2017c01d0006 0x253440b40438daa 0x21dc35d8297058e)) (q (w 0x12cc4e6408f8006 0x7404780999352 0x2a6137859a811f 0x1cfc05bc2750df5) (w 0xa5c43b86bb044a 0xdfc1d840e38536 0x38e16380e281fb 0x16ec0aa8189139d))) (q (q (w 0x9d450e41258d2a 0x9a438c86e1024a 0x83404a416384d6 0x1e240c78041002e) (w 0x16ec0aa89a5139e 0x2562d185bd0d2a 0x38c4d4816301fa 0x74001802f09ae)) (q (w 0xaac37d40e3811e 0x129c010856482c7 0x130c22b84830bae 0x1d04394873b0043) (w 0x268c2cf416b920a 0x130c32f853b08ea 0x1a64021816b016e 0x25842db88770d76)))))))) (q (q (q (q (q (q (w 0xa6414d82971196 0x10e14d80fd058e 0x1c6438480210e39 0x115c41640218e3e) (w 0x40fd84d5035e 0x63c0e88065041a 0x5544e78789012a 0x1a542dd83b101f6)) (q (w 0x168c2de88cb12c2 0x841bf89a904d2 0x26a418a826904d6 0x7404780e30086) (w 0x258443b8617005e 0x1c0a010c0031196 0x23e153804384ea 0x23c18a891f0f95))) (q (q (w 0x21dc30b802f003a 0xa0c01840218042 0x1f7c000883709ae 0x131441084a6805f) (w 0x146c49b854307c6 0x13e424189d31112 0x220c349802f108a 0x1f7c14e89ab0b72)) (q (w 0xbe41b878f1082 0x13f42ef836f0339 0x130c30b86d902ba 0x1dcc3ec888b10ee) (w 0x1b2018c53d0faa 0x162404a812f123e 0xbc14e89a904c6 0x21dc365859109f2)))) (q (q (q (w 0xbc018829d0a7a 0x760108003003a 0xa4404f820509a9 0xacc194402192d2) (w 0x8cc11c402f8722 0x1ecc5048315102e 0x1f542698409123e 0x1f443ec87df0ee6)) (q (w 0x7443b86bb0c2e 0xa5c05440318006 0xc4047c7d30132 0x1f7c3ec88770d76) (w 0x362018c8b90006 0xc542b48299019a 0x185c085877d04c6 0x247c324409590ee))) (q (q (w 0x256085881b012a 0xc204cc1830359 0x1f3c2694031812a 0x23c3ef87d508c6) (w 0x1f843ec88770d76 0x23e00e80030fbe 0xafc3e483a50485 0x1c33b80150002)) (q (w 0x40c0838a150ff6 0x19042dd83250f1e 0x26438040958d2a 0xf0c0ce80951052) (w 0x69c3a2842b05f2 0x25607d80f51082 0x1cb404fc0d10ad1 0x27c3de40a986b6))))) (q (q (q (q (w 0xafc2c640b78ba6 0x10043f480d10002 0x3d40478095033a 0x38e001801d0062) (w 0x2a405b82eb00d9 0x3ec071819d123e 0x74018808f012a 0x9d437640318006)) (q (w 0x38e2038968812b 0x3f6018891f0f92 0x4be41181630e39 0x67424884010b19) (w 0x16ec01880fd003a 0x3f6001891f0d2a 0x25a43e180c1025d 0x12444b180b68183))) (q (q (w 0x16ec07e819d029e 0x50c48f869512d2 0x672018c08f0062 0x259c156408f84e2) (w 0x26a2014c0290dd6 0x177a07ec7c9030e 0x6c41eb412f8526 0x12443d48a030212)) (q (w 0x1f643e887b31412 0x283a084c01d0006 0x4220a7c6490216 0xeea084c7df02ba) (w 0x53c24887bb00da 0x16dc0ce810901aa 0x1a5446586170b76 0xc42c4891f10ee)))) (q (q (q (w 0xd4c023833881ab 0x1642023c85506f2 0x44a084c499092e 0x44e4d889150146) (w 0x26a44d880a30b5d 0x1f5400e819d01a2 0x247c50487b30ee6 0x28e48f87b301c6)) (q (w 0x2943fd85050275 0x1e3c42087c901a2 0x26a40ce84150b12 0xc448f80a3053a) (w 0x38e00e80d50006 0xeb4263830f07e1 0x1fa40a5842b051a 0x2dc473846f1132))) (q (q (w 0x38c343876f00da 0x3d407d81070152 0x18042dd866d0c2e 0x21dc36581090d2a) (w 0x247c051829d033a 0x194a054c03101aa 0x61c148896904d2 0x1b2c08480a901fa)) (q (w 0x28c14e88771352 0x7600e8031123e 0x72018c2110921 0xaac38a40a381b6) (w 0xc6c05140a98de6 0x42c05440b7803a 0x10843cc85948153 0x27f4202864481ab)))))) (q (q (q (q (q (w 0x5040a4806900ce 0x29ca06dc0850846 0x105c50c849d080a 0xdc421d843901b6) (w 0x1a544ef85bb0c02 0x28fa071c08505e6 0x10841d7832706de 0x277c43b86bb12be)) (q (w 0x18b4359867f0d2a 0xdbc20b8a1881fb 0x19fc07e89bf01b6 0x1a544ef86010c82) (w 0x36a07ec08505e6 0xbcc22c832d137e 0xdbc39940db810a 0xa740718a7b08a2))) (q (q (w 0x36c243867f01fa 0x1fc417984c3138e 0x1dfc0a1896d010a 0x1b2c34c816d103e) (w 0x1a544ef864110ee 0x223a06dc8cb12c2 0x19fc0208403090e 0xdbc1f4815707c2)) (q (w 0x55a071c3eb080a 0xba41f7838300ca 0xb641ac83cc81fb 0xf3c2028a3e8283) (w 0x52622686650c4e 0x108c21083d50282 0x1ec4d3414f8986 0x3f41c0807b938e)))) (q (q (q (w 0xab42ac83e681fb 0x3f604283ad01fa 0xdf41c082e900f5 0xf3420286da80f7) (w 0xe1c15683d1059a 0xc9407e895f00f6 0x21426b806f029e 0x1aec34c816d02ca)) (q (w 0x1a544ef85bb10ee 0x199a037c8cb12c2 0x24fa03dc44d05ba 0xf540a480fd89f6) (w 0x1aec34c84230842 0x52634a89df10ee 0x55c32280191211 0x53e1f5840507d2))) (q (q (w 0x53c439853b0a65 0x53e40f877f075a 0x55620283fd00f5 0xfc41ee82ef00f5) (w 0x53c4af815510e6 0x20940a4832b0666 0x21402b806f052a 0x7ac44d832302ca)) (q (w 0x21dc35d816d103e 0x258434a86010b76 0xcbc4d684c31196 0x1be0a1801d0006) (w 0x1014071839711f1 0xf541db843b0662 0x5b404284230842 0x258434a89df0b76))))) (q (q (w 0x256203dc4c31196 0xb9206ac9d301aa 0xcc4202839711f2 0x12406a843b0872) (w 0xa7430481d100f6 0x36c1b484c300de 0x21dc34a86cb13be 0xcbc4b680b7010a)) (w 0x50c4d687d30006 0x5b428c881f0efe 0x6f803a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,136354945515551),(2,1805962143481282566),(3,14698537099),(4,16616567037981821221848441492389183511),(5,69823804938906642385535142),(6,1058466322848497798),(7,98967590600843),(8,626452067739111748440538898577),(9,1053922586415644778),(14,136351924355103),(15,37222805907839945487623500226755821599),(16,284756434395002848873172688922),(17,14161666199),(18,1040418382992457758),(19,1117021915707818015),(20,71032472508608936751808566),(21,1491030),(22,240186967199498103152342990870),(23,3925385819705525377156455075451391926396510235),(24,708172734943746073946409402399),(25,1013423726216323105),(26,8560226112736668622983),(29,168796671310349376384616913939609449390108),(30,30225322440372301496279046),(33,138553565880444),(35,3724368744993824620565539639631362904876498950),(37,614085966194455549364245110815),(38,1058472921126355058),(39,12987070831176561827872),(40,37783396425433544525307938),(41,1134993975838253089),(42,517972787932028935),(43,1135030262003892257),(45,139104932561010),(46,460543920674503134254817607711),(47,37782621648672199597785122),(49,14351832620417824284678),(53,3858185466848698294028083097479201133080797199),(54,123707273224246),(55,1117015867521450015),(56,563003285842821152),(57,52896887902251792209158279),(58,123615579906890551083130902),(59,767579045237236939775961128998),(60,932325396946477086),(62,139104932528309),(63,936862535436583047),(64,32156760381857084277719860748284177368150375129111),(65,163834346430474),(66,704545),(67,139104932765884),(68,10552375309931271938074),(69,156546838286492651155526655015544204419082),(70,136901345615986),(71,708177872841491424612240850975),(72,524949145984545636301342449809),(73,7464236251496202215465123137732640),(74,123707541659706),(75,7674633752569162375303),(76,123709286490257),(78,391236204210930851343440822302),(79,3209999211993493667871),(80,1012658830597341971164761939978),(81,1117015865373384735),(82,2312449737668424247267662166745110),(83,76473229073770265364086942),(84,8302016650325738610712),(85,9187537018878160076914),(86,108211921663782136115421222),(87,14228750536),(88,71032915284526946693070962),(89,15101231311),(90,539796867865422256148159356960),(93,9187293788211378331798),(94,7859020125214430339211),(96,69519949702103948520054810),(97,454633859523945113938808465196839636058135),(98,711652309847171095),(103,313097000129772400314102994000465453383711),(107,65893320177534707198853134),(108,65888634119003862150111238),(110,12618009843415447429145),(111,569520125517628268653828104214),(114,544992186270933048),(115,1139547610761756872),(116,827043686533867342118183862342),(118,517946946456313882),(119,7416419864085382987921),(121,1139547610627539144),(123,136129065544303796074289267346410903396367),(124,136903225057464),(126,1657383493724512333),(127,9298217483321558556787),(128,563012631691485213),(132,208915598712892),(134,123709286727738),(137,122514779394514645811241173380281888104470),(138,4766908536861892264854642502131735),(139,1008919578443186230),(140,116009685147786),(141,921139219441970303187357696050),(143,8523382166934332498065),(144,927841585306673206),(145,265742616732360733),(146,32040223834343382504955933),(147,1058472919582457970),(148,3813583975953095399874167421898407295639011343),(149,138542424866851),(151,30226503031993018907582470),(152,61479310120983581885907998329176211490),(153,911224822743391332763997691981),(154,284755831075917288663650066470),(155,7018268385895135562577349572223002),(156,1585320401054588960),(157,9298276034512545062967),(158,8264988108623579283489),(159,9335174026812368273522),(160,7464233779847474707332665858228301),(166,10551785325735635435527),(168,2877921777773195681798),(169,1288047087694594062),(171,1288046537603203086),(172,13355924648407215857675),(173,15089702383366206349318),(175,136129065503743931046839593349617379590150),(179,1414163272303001611),(180,8080070268882895757334),(183,1441184320042803225),(185,123155772538913),(186,85216178167850),(187,6862598655425328185375),(190,1013412181545574458),(195,18136064266755552825303066),(197,80273610948643),(202,9186996507748172447766),(203,9298217483321558556807),(204,98416425255046),(205,3689583020615439302662),(206,1523798),(207,95117554827398),(209,767553655654936990042514931746),(210,8264852994036614610977),(213,98967590625448),(219,1121498023584948377),(220,129208120205519),(222,11585073224686030372897),(223,15033565217),(224,1121520566324584562),(229,3910903417103307628550),(231,20771215915286340353956066274958368790),(234,450391852064268298),(235,7626493056676983223133020365422626),(236,15772000427),(237,111829881547431942942285874),(238,960735165926215885232177168415),(239,1058472916629209118),(240,554663028300166861996138160150),(241,2332739577330310856690096788619295),(243,247617327592114009810460401698),(244,75263971181233261386203250),(245,123155906691105),(246,1058470170803470504),(247,16980582514),(248,16913375373),(249,1008908581716049953),(251,53330340937759),(252,8080137822880460431387),(257,16926990841650492131721241),(263,1135036313881780394),(264,129207314800667),(265,127007486197895),(266,247611886318976961277103169551),(267,247611886318976961277103169558),(268,12617969311018801094687),(271,12987070831177098764368),(273,409860003831472142),(277,5111677286176934997575028611407904),(278,921139219441970303187357958226),(282,2877885748975572738054),(283,2028387053913787259697558139781126),(284,2515266408180473020036519305838626),(285,2332724718724998253256490438705158),(286,8634112156672665083962),(287,1121523862779265176),(288,12618090908207934595091),(289,10551929453568162258958),(293,136904767873081),(294,1008919578712145978),(298,1058459725644046478),(299,1612348596895367238),(300,14020966716625668972576),(303,309521583664761591883792572450),(310,8265069186610876833846),(312,5801393134317497750423480742182943),(313,67797645763702968127700817180873080865),(314,15100780689),(316,436892599731879950),(317,28723388447),(321,37783175091530654948974624),(322,202316918300751),(325,896316387310886943),(327,517963990765641781),(328,32989308665882),(329,14942272545964605792262),(330,15705358563),(335,9298276034512545579063),(339,138550948626493),(341,15100747921),(342,116562259992721),(343,9334867740801054752921),(346,37783175023969513712836634),(347,445884951620042758),(348,139104932905173),(349,8302016730051875758218),(350,68723436568618),(352,1058459725644292241),(353,981886975428763675),(356,4243016879569996300310),(357,470998320466051795553780915749505871372314),(359,28684590284638259265869872077909619819913482067994),(360,19109721485375612037220243545558081558),(361,55497419007054343473973257905663180870),(362,9335115445928258150545),(363,36272091640008665385730100),(365,1612415116274950179),(371,98967590600871),(380,120407060537458),(384,2028456387322359838346022978994186),(385,129207784562827),(386,4612176956971091918882),(388,123707540848664),(389,128108541304966),(394,1441218405239021600),(396,12765561280206480253002),(397,1843233),(401,10604478497),(404,1585320401323024416),(407,1035951070201561121),(408,66527366414369),(410,1139547607003398258),(414,53332488683599),(416,477436539572674570),(418,954876934013198478),(419,65892287042749350055206967),(421,51509958133631061579194127011230662666),(427,819754099772031030),(432,129207784546474),(433,481935743771099215),(435,136129065422589525367306057093669376409618),(440,856757880895007686586643243027),(441,442401),(442,128657893703713),(443,100948884998028436179181582),(447,15100780697),(454,19109741775214669350266416369177460767),(455,563003285037121565),(460,67797768039999964398932169738355474454),(462,309521281802273096545536852000),(466,2877845207782632013830),(467,1049461872507076811),(481,120410819158130),(482,113811668459574),(484,563013182521401386),(485,1841990940500246534),(495,1824012830304206920),(497,1837523629186318408),(498,837768498281513018),(499,1098995421160906905),(505,409845160357314579),(506,1540279456911474710),(507,2878011849765139111946),(515,102258272624663),(517,1058470170803388525),(520,1630431714076123171),(524,12214255646),(525,93695994163116321102151711),(527,856683826994317094600625569815),(530,454633859523935209813773013425043617865751),(537,1121512869139513513),(539,63140865398124028221031242144504447048),(546,29319845736439718850330655),(551,563013731606028348),(554,29319845686869884500394006),(557,12765628834200420605963),(558,465561775529117575924051373723523234783266),(560,562982392705581081),(562,55497419007053436558229603100800909382),(565,136904701190297),(566,309521281802277600145097261090),(568,1585320401323032608),(569,6644457523),(571,247617025508246573941046968348),(578,194620672491619),(580,15705333875),(581,129208120270962),(582,14942425704640249831496),(583,15436898419),(584,10551929453568162258970),(590,47834259308566),(592,445904196563525654),(602,62263258774868300262531094),(603,1044962122311278798),(606,16980541613),(616,3763311450115121692678),(621,16712106041),(624,15052993577442018517068),(625,58830449360938),(626,3689785710090689871906),(627,8276094658304262991257186722897949),(628,68726658187306),(631,8670987641972487217325),(633,18438295717155610491609113),(642,129207314800794),(644,3763311450115121733642),(645,916141522391061676920597569591),(646,138554371571884),(647,32989040082969),(650,37782621648672199597858850),(652,8265123232001669980187),(654,777456570030584209828567138310),(662,1135035763991093344),(664,139104932503705),(666,311),(667,134154512908402),(668,124258908258418),(675,94904920068321883453857847),(676,3763586179589405425670),(677,554653359365595258479415320607),(678,13724918087124272185396),(679,13724936103172250435636),(680,1121523315976560841),(681,8634112154473641828406),(682,136905641074802),(683,94904587999884968685109298),(685,139100368904306),(689,23576230351425398206750726),(691,8634058125027579117706),(692,2176968032515577339926),(697,30226724559584229713149986),(702,74960116142571912452898846),(703,11807033199946923212832),(707,136905574105288),(711,1135036313881641130),(716,9335174026808475754610),(718,2564890625063095503373131948253274828727123999),(720,309521281802273096545469743136),(721,432),(722,623992510224960954011648221216),(723,309521583627868103736373469218),(724,623989487689222121489262977054),(725,5111721883150107700325728066469918),(726,213311967100962),(728,579412160151347907671460593696),(730,224856839192610),(731,3449143),(733,3514655),(734,3547451),(745,1117015865104793657),(746,1040455772562309254),(748,9298140884736309698590),(751,222108060123170),(752,139104932528242),(756,3186987),(757,9150404802557564420126),(759,9334831710354567012497),(761,981884780364947479),(767,2028436572725059266782029164961798),(768,3514711),(770,3547447),(772,32989308600346),(774,9187500967539139477657),(776,130306826453197),(777,9334831712004035788945),(778,2028466289330778882511054047535127),(780,563016481593188412),(782,3547457),(799,203424281813093),(800,3514703),(804,8043618185727237677083),(805,1035908187906162790),(807,16712007737),(810,124806650757288),(814,1072108970797892674968132771862),(826,70730646661362233630933022),(829,396364600662482975),(838,159),(840,3416427),(842,428),(846,129207314825421),(852,3449203),(853,343),(860,11437499272096421175318),(864,563003285842886688),(865,1053955570891857998),(867,1842040973782655010),(874,83566574952471),(877,66527366414392),(878,1441184320109936669),(888,8633639236378512916532),(890,1008905284121591904),(901,1842027227001577506),(905,111829881506892948957519927),(912,927843784329928762),(922,66526292549665),(929,1058466322848489614),(946,37782510941182860168790047),(949,111829918476942290041921591),(950,11409866894),(954,837749804301860922),(956,9298212975316300472413),(960,1008886590141939808),(962,11585118278274758623263),(965,119857371365409),(971,1612398074918617126),(975,104576031409769848825667615),(978,11437499272096421175334),(981,1441184869798633497),(984,810742502202261534),(988,9187500967539676381337),(995,916146359718113031114648567858),(1006,8634112177563386011744),(1020,103367400792108542871592982),(1024,123705595469969),(1025,7505070978810781734718419558088734),(1029,9298167939323516395550),(1034,8486484160886587252763),(1036,123708950945937),(1060,13892722831),(1061,139103993348269),(1063,1504255607157899334),(1065,113813011112078),(1068,708177872841491411418101317646),(1079,13892706439),(1083,413),(1086,53332220182560),(1087,136904701657257),(1088,837755302261809179),(1090,139103926132850),(1092,68727262240828),(1098,3547423),(1099,120410818691186),(1101,123155906756641),(1105,1053929182612791326),(1107,1000370404307681664702972649506),(1108,139104597393612),(1116,9298140900131283918875),(1117,3514721),(1121,3416379),(1122,86446239720617418101612566),(1123,1134987379708313724),(1125,420),(1126,1040455772629491847),(1128,1135036308512653446),(1129,68727262240860),(1131,94909679837260135241580603),(1133,3449175),(1141,3416445),(1142,15100797081),(1145,18136064257745605194104854),(1147,120410751975539),(1148,68726658236496),(1151,139104596959389),(1153,9298140911124588765262),(1155,12322888965331752706062),(1158,8633787858466026315806),(1160,819742001720664094),(1161,8486340030308973068315),(1162,17594266599438),(1164,139103993151661),(1165,9187537021625127215218),(1166,11585325462549315379253),(1167,183),(1168,1711436585058926652),(1169,123155906789409),(1172,113812741693455),(1173,1008919576832491553),(1175,16617195854583186365523331486006263823),(1176,203417369329699),(1179,1630361895557636173),(1181,1630371791766306890),(1182,1013412181545558074),(1184,129207314784371),(1185,1058466322848465038),(1186,7859263322892843270280),(1187,8265069188805604884512),(1191,16980476085),(1193,129207314800787),(1195,120410416455795),(1196,1053965468711075873),(1200,3449191),(1202,563003285909757984),(1203,1058466323251191922),(1204,17594266632214),(1206,1008926173902356513),(1207,53332488618016),(1211,16711614581),(1213,10551893411576601034759),(1214,7674606730971398152332),(1215,16712106153),(1216,981897974974726225),(1217,927828391167139870),(1219,66528238829624),(1221,53332488683552),(1222,37782916774058281973399612),(1223,623989487689438322311473397790),(1224,563003285842837578),(1225,14697521179),(1226,127007620407462),(1228,416),(1229,187),(1236,4026990624),(1238,1117015863494377505),(1240,30790016974870),(1244,1139539913509298381),(1245,1657384043413250121),(1249,53332220174368),(1250,409860003831472150),(1253,114363101986891),(1257,68726658138172),(1260,17044175241230),(1262,12765664862997775466522),(1263,3514715),(1264,16980582581),(1266,1116992773749678110),(1269,371),(1272,846816880043695580120248672326),(1276,68726725247035),(1281,11437373169657520209951),(1285,13651153631026661310514),(1286,517946396431958042),(1288,846853145309220564801958363154),(1290,12322888965331752706122),(1295,1441220604195176480),(1300,104576326557677776622018591),(1306,1139547610627612876),(1323,9187239745015581425809),(1327,127008761258150),(1341,1657393389329047629),(1356,139103992914077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba03dc7350109 0xcc2037c01d0636 0x29ec028847707b2 0x130c43b869900f6) (w 0x2bc01a81a480a3 0x251405c81cd055a 0x1c01180eb01e2 0x1bd4495833b006e)) (q (w 0xabc30981f9085a 0x226c04281610856 0x3d40a181eb1246 0x186407f8958806b) (w 0xf8a01bc057091e 0x10141fe892101fa 0x541fa882502b6 0x10b40d283ad0686))) (q (q (w 0x130c01b82f90856 0xa74028892b000e 0x3d40a2803500ae 0x1a6420a8165010a) (w 0x1a5430088770d96 0x50c49189ad065e 0xde0b6881f0efe 0x93c0ff84c303ad)) (q (w 0x12c3de85d301a2 0x21dc35d8085123e 0x26b419788cb0b6e 0x1f4c40f877f0286) (w 0x12e001801d02da 0x50c197816500a1 0x1460b6881f0efe 0x344103823502ad)))) (q (q (q (w 0x69400a891f0f7a 0x24ac00380a305f2 0xa74148860900a2 0x248c3bf80370096) (w 0x2140a187d3135a 0x16ec037841502da 0xde001801d0d2a 0x7601b831b0039)) (q (w 0x193431e88db1421 0x51c081815b008e 0xde04282f3028a 0x85a023c55f015d) (w 0x7a025c7bd0c2a 0x260400082bf0722 0x247c2a540518946 0x277c0288519026e))) (q (q (w 0x2042028c19d0d2a 0x1dfc40f87f10096 0x9e4225404b8fa6 0x2841ec814b0cd2) (w 0x204c43e896f042e 0x1924083810b0efa 0x21dc34c406f8586 0xbc248407b850a)) (q (w 0x2863b987d10f66 0xdc4514892f0445 0x18042dd87bb0ede 0x1242051c69513be) (w 0x19b405080a300de 0x1a5432085bb10ee 0x28643e83ff07f6 0x12a051c01f0fdd))))) (q (q (q (q (w 0x1aa431f80a30142 0x14448f819d1196 0x1e12028c4a30b12 0x16f43e687fd0412) (w 0x4844c085a30722 0x1f4403887e08143 0x22e430a89688147 0x2de40e87930f96)) (q (w 0x36206ac7650339 0x85c4d480cd04ba 0x3543be87bb01da 0x28c03d80b7053a) (w 0x1fbc06a87fc80f7 0x12c05080a300f6 0x2592028c051123e 0x1c841c887fd1206))) (q (q (w 0x28612c812e80f7 0x115205bc0690299 0x23ac05b80a1080e 0x19e4337861d112a) (w 0x1f343d9843508e2 0x2863ea87730fc2 0x17206ac0d50f95 0x1ff403887931076)) (q (w 0x1ec05080d500e2 0x1df410b405d83de 0x1eec20387d11026 0x14402ec05d0fde) (w 0x1ef203dc91f003a 0x1ec3e9881102ee 0x1304125407b923e 0xa7447c8889143e)))) (q (q (q (w 0x251c01780888143 0x1dcc3e887cd0f66 0x16ec43b866d0faa 0x54a044c6950c82) (w 0x1eec05b85ff00de 0x1df440989810fde 0x1be34a85bb016a 0x324498815f0f6d)) (q (w 0x3444ee80cf07f6 0x5c0ce863f076a 0x1bc4e282230216 0x232c4ef86a90112) (w 0x247c03d81430d2a 0x17cc10b406f89ae 0x1df440987ef0f76 0x74037805c80f7))) (q (q (w 0xb2c0ce406f923e 0x1a544ef85bb0216 0x1bc48f808900f6 0x12c48f801d00ba) (w 0x1e4c098404b923e 0x10fc2a284e480bb 0x1ee270838c80df 0x1a5432083771229)) (q (w 0xa14273803a8113 0x21dc34c866d0722 0x42403d403b85e6 0xf2c01d829d009e) (w 0x904044806900ce 0x21dc365866d05e6 0x8b201dc6950c02 0x37c35783ad07f6)))))) (q (q (q (q (q (w 0x3d40a580630856 0x232c35487770f9a 0x1384016407b8b12 0x40c0a5815b0602) (w 0x270a016c06700d2 0x1c8417980a50102 0x21dc33687d50fb2 0x258416d86950c82)) (q (w 0x44c4b440819196 0x8ec1c484e6816b 0x127403381290796 0x124405b83ff0482) (w 0x167417980d10486 0x1dcc3ec87cd0f66 0x21dc33681430faa 0x33e34a86010b76))) (q (q (w 0x1adc1b384930235 0x280c03a810304ba 0x82406884910836 0x1aa42db86950b76) (w 0xa0c42340759196 0x4240e740d59062 0x1b2c0688075053a 0x1204099407590ee)) (q (w 0xfa44b4802d0a46 0x23dc192884f07da 0xd5c25e853b0abe 0x224194846b0a62) (w 0x45c090826d07f6 0x1edc3df87b30ede 0x190443b86990cda 0x67446586a90d2a)))) (q (q (q (w 0xf942f7872e805b 0x11ac29886ed01ee 0x1dcc3e6824d0652 0x3d443b866d0faa) (w 0x1422044c19d003a 0x22420d8103031a 0xb41218491007e 0x1a5446585bb0b6e)) (q (w 0x12c00e84a3033a 0x18442cb402d923e 0x14a429d83ad1152 0x1dbc01d40898a4a) (w 0x1ea01dc7c30f6e 0x6412e8075056e 0x15a401f8103031a 0x34412184910836))) (q (q (w 0x16dc0ce80cf0076 0xb434a88cb0b76 0x12c20a801d0ad6 0x13a43c9402d923e) (w 0xee0c781930f0e 0x4840e7804f0849 0x1ecc3b787cb022e 0x21dc33687b70f7e)) (q (w 0x2d203dc6950c82 0x1f841c7804f03ce 0x21dc33687d50ee6 0x63403a404f81a2) (w 0x232c2db804f0836 0xe9203ac0d1096a 0x106c08180b58032 0xfc03a87cd0eee))))) (q (q (q (q (w 0x16dc03d82430922 0x67434a88cb0b76 0x12c20a801d0ad6 0xa0a067c02d123e) (w 0x36643b86170142 0x1ea049c09312c9 0x4aa03dc19d03de 0x13c14285ff031e)) (q (w 0x1a64068891500d2 0x1c2c1cc404f90ee 0x1ddc3fe856912ca 0x7bc02787f30f9a) (w 0x21dc34a866d0c02 0x67403d80d102d2 0x33c48f804b082a 0x634268404f803a))) (q (q (w 0x1a6104810304a6 0xa2c48a892910f9 0x36e18680ae80f7 0x37e01181990a71) (w 0x96c29c811901e1 0x6bc129825103fa 0xcfc0578a5f0072 0x10a201cc48b0692)) (q (w 0xc9429480e3875a 0x154c1e4893b0502 0x158a075c0f50f86 0x25ba078c10b014a) (w 0x72a07bc3930282 0x5c50680c7031e 0x31e2d38084802f 0x3f63a18967015d)))) (q (q (q (w 0x67207fc2970c11 0x1f344e1802f0102 0x21dc33687730faa 0xbe34a86410b76) (w 0x20643b869901ed 0x1f3207bc1150339 0x1aac3ec87d10ff2 0x45644089688227)) (q (w 0x1e64a1895300f1 0xb4a08bc3b51321 0xe4419482f3050a 0x28a08cc3ff07f6) (w 0x15411d411b8e42 0x14a40ce890707fe 0xca44868159126e 0x1d543b082091386))) (q (q (w 0x19043ae87490ea2 0x232c35486951176 0x402090c9990d22 0x1c9c1508759068e) (w 0x4a60fa80008203 0x2095c4ef0001 0x246c000412f8582 0x4de32e80008263)) (q (w 0x204bc0970001 0x2334000407380e6 0x24604880008283 0x1da2000c11f0001) (w 0x31e3ae8749018e 0x160208fc3b50329 0x2a023c4cd008e 0x824505400b8caa))))))) (q (q (q (q (q (q (w 0x229c2518025090a 0x1b2c354848d0cfe 0x97c43b88cb0992 0x1d743a48755067a) (w 0x2143b384010ed2 0x1204389848a828b 0x5260d788f2828f 0x2041ef82330bbd)) (q (w 0x10242068575062a 0x1b6c30b86bb010a 0x1d743a4887701ca 0x95407e40818986) (w 0x27942c4808081fb 0x1d6c3b38761048a 0x26a2040c4d7003a 0x1d443b4829d018e))) (q (q (w 0x1d9c3b089e50102 0x1a3400e82450eb6 0x31e08c802a8103 0x1b9414d82750e4d) (w 0x9140a5c9e51352 0xc6c00e87510102 0x54a040c68d0102 0x23419a414d802e)) (q (w 0x6c40a8414f8b32 0x1f6424882431406 0x168c30288950ea2 0x6dc2194151831a) (w 0x2ec3b680870f62 0x314372817f1092 0x1ae45018727017e 0x6bc0a882090dba)))) (q (q (q (w 0x185c4d4829700ee 0xda42d1860510ee 0xed41fb849c82a3 0xfc28287d1020a) (w 0x124412180d101ea 0x168c44a87730ea2 0x416122802b06d2 0xfc081818d0169)) (q (w 0xda424882430836 0x151a05ac2450056 0x54408280b50eba 0x123c42589b90056) (w 0x266446184d7048a 0x2042d18605112a 0x55612d85e08207 0x5544d4829700b5))) (q (q (w 0x152a02dc0810206 0x30c3fc402d805a 0x260c4e183290232 0x1d743ad87610eaa) (w 0x914015802d0e92 0x21dc34c866d09ae 0x16c34a86010c82 0x146202dc08103de)) (q (w 0x5b406882c9006a 0x295c3d84035810a 0x47c3c540bb8176 0x8c16480f50856) (w 0x2140b080bb017e 0x6f2011c84b0412 0x285419284f503a2 0xd43ad80230eaa))))) (q (q (q (q (w 0x226c0f58085091e 0x2664461892303e6 0x16c19786950c82 0x226c491814f0102) (w 0x8e346808100b6 0xd624c84930a49 0x231202dc68d02a1 0x604053875101a2)) (q (w 0x16c130870f11da 0x11e42d188951096 0x204015848f1372 0x16a053c023048a) (w 0x16f410480350a8e 0x29c46586a90b46 0x135c12289b90056 0x16e247884b0102))) (q (q (w 0x124408989930939 0xbcc2d1889501a2 0x1d42053c7d90f9a 0x16c05380bb8d1a) (w 0x31202dc2450056 0x27c35c86e50556 0xf2053c5a30c0a 0x106c2488019031a)) (q (w 0x151c053403d8486 0x82401a85a30b7a 0x135c34688cb0d52 0x8c122802b00b6) (w 0x2040f780230636 0x1d4408280ce8047 0x53202dc68d0fa6 0xa6406685ad00c6)))) (q (q (q (w 0x168c44a81f70ad2 0x82446586a9006a 0x1da43c9882b0a8e 0x16f435480350506) (w 0x8c26b85a31196 0x3202dc05b0412 0x16a006c343032e 0xc94205405b8d1a)) (q (w 0xaf44c889f903a2 0xad4085875b1016 0x15c042896d076a 0x7c409e40638412) (w 0x74407a84ed041e 0x15c14e82bd01da 0x123c01181f30412 0x1bb202dc68d00b6))) (q (q (w 0xa9c287870f030a 0x8c053c479127a 0x25a2061c05b017f 0x1da442c88b9002e) (w 0x225435480350506 0x5e10485a31196 0x1da409180430e8d 0x232c35480350506)) (q (w 0x8c26b80c30412 0x16a021c68d00b6 0xaa021c0430636 0x16ec122805b8062) (w 0xc9418c40c38d2a 0x9641c08437060a 0x10d41c383950726 0x1f4442480710d82)))))) (q (q (q (q (q (w 0x10c2b580c30dda 0x1a544ef87d50ee6 0x185c36580230fc2 0xaa038c08110ee) (w 0x16ec038802f0922 0x9143e987510d2a 0x16c3b4402f8086 0x16e2d18895048a)) (q (w 0x1e2038c211030d 0x1c43b086e50f2e 0x42412e8557048e 0x120402d829d143e) (w 0x1b2c30b84d7001a 0x25842d185bd10ee 0x23c3b440799196 0x168c44a82450046))) (q (q (w 0x30e00d84aa811f 0x205423683a50a22 0x258448a8187007e 0x1b2c14e81091196) (w 0x21dc30b8a1f04ba 0x3142d5875a818b 0x6441238249040e 0x287c084825d0aae)) (q (w 0xda403c808f053a 0x10c011856b09ae 0x21dc3658617005e 0x1e604085a30b7a) (w 0x210c3fe80c71385 0x1a6433684d71056 0x105434a864110ee 0x144406187f4818b)))) (q (q (q (w 0x25842368217074a 0x97436581091196 0x287c0c38107122a 0x64414e88770c2e) (w 0x155c1038249048e 0x287c2d185bd04ba 0x21dc36581090c2e 0xe6401540c3853a)) (q (w 0x30c3ad85b512ca 0x9742ab81910492 0x31414e8a1f0212 0x19b430b84d7048a) (w 0x168c2de88770d96 0x1d6a062c6950c02 0x1e4062804b131e 0x10c04080230ad6))) (q (q (w 0x1e605f802f805e 0x16c14e8071143d 0x1e443b86170046 0x20ec10b87fc80b7) (w 0x16c07b80c30f26 0x2042b584d7048a 0x16e03c80430046 0x1c637282ab0e0d)) (q (w 0x8c02d876908c2 0x61a02dc079005e 0xa742308a1f0152 0xbc43b8617011e) (w 0x1c1a047c05b00f2 0x40423086e51002 0x1e402d808f0ed2 0xbe346802f0046))))) (q (q (q (q (w 0x1a340f5884901f9 0xb8404887b080b7 0x113c29d858712fe 0x12b203cc08d02da) (w 0xe940d8801b0942 0x276430482070082 0x1d6c06885190f0a 0x25842d185bd0efe)) (q (w 0xa7403c829d1196 0x15c0f5889b12da 0x8c191832f03e6 0x16c1b480850102) (w 0x1063468043005e 0xffc4fc84fd08c9 0x260c10f845d08ce 0x16e04282f302da))) (q (q (w 0x13f423b869d01b5 0x14ec2aa85910b26 0xda03cc109082a 0x7f414882530362) (w 0xeb41e980790a6e 0x1d6c068867b093a 0x105414e810900b6 0x21dc365866d09ae)) (q (w 0x180432085a30c0a 0xc8c09680570d2a 0x24ac16d832f05e6 0xde04288cb12c2) (w 0xffc278891d05ad 0x87c192832709ee 0x113c50a89f9067a 0x2140b685d91306)))) (q (q (q (w 0x168c2de88770cda 0x16e14e86950c82 0x129c32d84c50825 0x11cc1d780670796) (w 0x19ec24e89d912f6 0x34428c878506e2 0xdc4b6805b0eb6 0x24ac07082f305b6)) (q (w 0xcbc0f980571136 0x21402180230ad6 0x168c2de8895005e 0x258434a89df0c02) (w 0x1a3402080811196 0xce01983228047 0x8e011831b005d 0x2632017c2610405))) (q (q (w 0x13d4276832509ee 0x1aa401a822a806f 0x292020c2091196 0xb6c3b4884301a2) (w 0x1eaa021c8cb12c2 0x1da4392826109e6 0x172202dc8770c2e 0x32c0698111000a)) (q (w 0x16f44d8829102ce 0x10042be40058b46 0x1a34033c7670eb6 0x91401180270056) (w 0x9140a5875080f3 0x1e43468023004e 0xa640c681a280f3 0x168c30289a90f4a)))))))) (q (q (q (q (q (q (q (w 0x82446586a9006a 0x1aa401a85470103 0x8242d188cb0b7a 0x15042a48076811b) (w 0x26c44c3860501a6 0x23e20082090b46 0x1e404284a30eb6 0x1d4412287671222)) (q (w 0x8c013875d0e92 0x1e634680790636 0x8c013868d03bd 0x16ec018402780f2) (w 0x135c122827b005a 0x1e6122802b005b 0x1e4048c0810ea1 0x8e2052c0230946))) (q (q (w 0x1f543e8828f07f6 0x2040fb81e10ee6 0xac06880230946 0x2940488589048a) (w 0x1c1a048c0230946 0xac01687b10a62 0x9c011884b10fe 0x2d43e8402d848a)) (q (w 0x16ec1b48605003e 0x91413d80510b46 0x1ec2028c0230946 0x984016805100fa) (w 0x21fc425809104b6 0x39a016c0270046 0x20203ec4cd0a06 0x1f432a40918946)))) (q (q (q (w 0x1c1c298846b0b0a 0x1d44048825b04c2 0x9c011894100f2 0x1460288079805a) (w 0x202023c0470b09 0x128c298870704c2 0x133c327808080fb 0x2a6404e40918946)) (q (w 0x1d2403e80910caa 0x1443a887590eba 0x9c011802d00f2 0x85c0dc87f0805b) (w 0x914011802b01a2 0x1d6c40f877f0fa6 0x14c437a4051805a 0x8c013887f1096))) (q (q (w 0x82428c802f0e2e 0x85c0f1402f8fa6 0x120401580d1076a 0x8240288811005e) (w 0x1f4c3bf881f0eb6 0x1a3412284d7005a 0x14c40b687b0805b 0x1a3443f884b1136)) (q (w 0xbe0168023004e 0x25040238a990f71 0x76416a40518a62 0x14c423586550a06) (w 0x1a340f5889b1246 0x1e60168023004e 0x158429888ff02e5 0x232c354850a80fb))))) (q (q (q (q (w 0xbe03c802e8123 0x21fc03e884b0de9 0xbc0168023004e 0x226c028892280f3) (w 0xb401180270d1a 0x27ac0a3405180f2 0x1f4c03c80511022 0xb40428023005e)) (q (w 0x7b41a1800a805b 0x212c43f89e105ce 0x7b415d84be8017 0x21fc4f0800f05ce) (w 0x253c43f81aa801f 0x2c007850106c2 0x2654057400b9096 0x25fc23a81c90abe))) (q (q (w 0x19544a084cf0b0a 0x8c01689e10016 0x14d403b400f804e 0x2654476825b035e) (w 0x11d411f85850056 0x157c19f80af099a 0x3c0d084bd1232 0x9140118027005a)) (q (w 0xbe4f08654801f 0xac028c53b0121 0xb4005848112fe 0x8c013800f048a) (w 0x8c013800b005e 0x14425e402f805a 0x3c017802b0902 0x8c013802d0016)))) (q (q (q (w 0x1d43e6400b848a 0x9c2b587510fa6 0xa0c02e400f8016 0x135c0078209006a) (w 0x2c2b580230946 0xac01388cb0d52 0x2c0068415048a 0x226c04b85d4805b)) (q (w 0xe9c016816103d6 0x4a40d584b9044e 0x1434275868d10fe 0x2c013800d0b1e) (w 0x38a016c9410046 0x824506852901ea 0x1d42017c8cb0d52 0xc2028c7d3019e))) (q (q (w 0xbc346875103e6 0x22541a184f103a2 0x7cc007402f8b46 0x1da403a882a801f) (w 0x15ac26b80410506 0x3c10480350016 0xc601388cb0d52 0x14ec235860d0b01)) (q (w 0xc4104889b0a4a 0x1054017868d001e 0xb4015850d0902 0x1aa412280230016) (w 0x142007c0271196 0x2504007402d83e6 0xbe3468050801f 0x1f4c3f081170fa1)))))) (q (q (q (q (q (w 0x5e26b80168063 0x17634680418016 0x25b203ac68d00c5 0x17403a81470d1a) (w 0x232c354800b0046 0xe1442483aa80bb 0x160c26684af06fa 0x12040db80910a76)) (q (w 0x37427584f10e1e 0x1f4401883b5064a 0x1a54300805d0fa6 0xac005850d001e) (w 0xc612280270046 0x1f4a02ec68d03e5 0x1a3400580170236 0x1d6018800f002f))) (q (q (w 0x25b203bc68d0059 0x18e0428063028e 0x8c46586a90d1a 0x1d403b800b001e) (w 0x10437640318062 0x1a340078031025e 0xc6018812f037e 0x8c46586a900c5)) (q (w 0x5c03b868d0016 0x3e0078031002f 0x1d42018c1b90045 0x9143e8868d003e) (w 0xc41b480230946 0x18c018804080c7 0xc4407440318d1a 0x232020c63907c6)))) (q (q (q (w 0xc4251802f09ae 0x254c0cf402f8046 0x8c1a180070426 0x9741a04031801e) (w 0xaf41488005008a 0x15c3a4875d053a 0x105404284d70d1a 0x18e104816d02e2)) (q (w 0x20c3ad85e903b9 0x82404284d70d1a 0x114302881f0efe 0xa7415e85a30522) (w 0x1dc10480631056 0xc6018802f0016 0x1204258864f0269 0xa743b681af006e))) (q (q (w 0x15c40583b51092 0x764042896d03d6 0x1db201bc68d02da 0x212406885190292) (w 0x76404281eb0eb6 0x20ac14e868d00ba 0x8c02e8209006e 0xbc007800b004e)) (q (w 0xc400b400f8062 0x234053400f801e 0x2c01184a309ae 0xc6c007400b801e) (w 0x4ac057400b8016 0xc0c46881c103d2 0x154400681310282 0x9c007c13f0916))))) (q (q (q (q (w 0x5e011800b048a 0x1fc2017c04f0fa5 0x24543bf881f042a 0x5c0178407009e) (w 0x8c00584d7004a 0x101c08a40178d1a 0x11f415580250302 0x133425b823f0d1a)) (q (w 0x21fc055833f015e 0x5c02680b1001a 0x9c245813f09ae 0x5e00582450046) (w 0x49c21681d102e9 0x2c0b080b10072 0x168c30282450046 0x1464167402f802e))) (q (q (w 0x168c2de802f12da 0x15c203816d053a 0x135c01281eb1136 0x2c007848b027e) (w 0x1741228023004e 0x58423c868d002e 0x19c015400b802e 0x22200bc245003a)) (q (w 0x8e46586a9121a 0x2c3ad81210ec5 0x62c0498012804b 0x1a6446387810c96) (w 0x9740ea401390ee 0x138c0e88137004f 0x3d401f842d064a 0x1d4406882430922)))) (q (q (q (w 0x22543ea823d0fb6 0x914015800b0b46 0x96c50186e4805f 0x168c302839f01f2) (w 0xde437807e8063 0x96c1c1830b0b09 0xac1218a0300ca 0x8c3b04039848a)) (q (w 0x2bc01880370072 0x181444a8957146a 0xac00b800b0b46 0x8e0178209048a) (w 0x106c0838019046d 0x181444a82430922 0xd4122802b0b46 0xc646586a90412))) (q (q (w 0x25942a289bb00bd 0x1d6c33a87691146 0x1a6401d80310ec2 0x1aa4104803510ee) (w 0x41c11b40319196 0x168c44a82430922 0x232c3548209006a 0xbc0118030806f)) (q (w 0x1f7404440238016 0x232c3548025019e 0xbe005802d0412 0x3443bf82170fe1) (w 0x1aa41048035019e 0x3643b440319196 0xac018875b1306 0xb41048035005e))))))) (q (q (q (q (q (q (w 0x232c35482450046 0x1ad42a74023802e 0x8641ed80550526 0x24412184910402) (w 0x162401581db076a 0x18042d18895048a 0x15ac46586a90d2a 0x1f6c11e87d90ee6)) (q (w 0x272a017c7d10016 0x28c49d8849070e 0x1d4401787e10dda 0x1a4411e87db0fa6) (w 0x8c00b800b1332 0x640c68036805f 0x91401582430836 0xc62d18605112a))) (q (q (w 0x91401888030055 0x1aa401782090046 0x92017c00b1196 0x8e011802f0096) (w 0x6341a581070591 0x168c30280d10836 0x12012c209010a 0x943a4829d059a)) (q (w 0x14a41dc85250e26 0x82446586a90906 0x22402b4025810a 0x4b4389896d004a) (w 0x17449184830412 0x8c0428959065e 0x8e00588cb0d52 0x8a012c2e904ad)))) (q (q (q (w 0xae408640238d1a 0x11e40be8751003a 0xa940ea402f8046 0xc401389a88063) (w 0x1f841e4893b0092 0x1f6411e87db005e 0x2c4cc86910faa 0x7415c80b2804f)) (q (w 0x1a34011800b0ec6 0x3041bf8912805f 0x2043b082610e3a 0x914346802f0906) (w 0x1b52018c02308c6 0x85c3a086fd1002 0xe63b187f70246 0x244c13081810e39))) (q (q (w 0x120c04087610182 0xd423182450072 0x64c46586a90412 0x5bc3a040398016) (w 0x98438e40458e3e 0x5e402284830102 0x224018803902f6 0x1aa443b861708f2)) (q (w 0x824011800b1196 0xdfc39f4031804e 0x1d8413081230e3a 0xf401540398102) (w 0x16c23085450e0e 0x168c3028895048a 0x232c3548525006a 0x136c2bf403d8412))))) (q (q (q (q (w 0xdfc15582a71352 0xf443b8617048a 0x1aa424185250a76 0x8c01c82091196) (w 0x9c005803101aa 0x15401b40318d1a 0xde2d188950486 0xaa01ec1db0055)) (q (w 0x1df43ac8245006e 0x1a3401c802f007a 0x8c46586a9048a 0xbe01382090062) (w 0x1bcc09188190e6d 0x1aa401c803d0eb2 0xc410480d51196 0x2c01782450046))) (q (q (w 0x85a017c68d004e 0x1f1c40180d105b6 0xd44b082450056 0xbc46586a90412) (w 0x1a340058031004e 0x9c18d8022804f 0x41c00c80688047 0x106c06882430922)) (q (w 0x8c00180ba804f 0xc64ab80f2805f 0x154416880378fa2 0x1d4402880d106d2) (w 0x8c251800b0912 0x91401587d30ee6 0x22a01cc02f0d1a 0x154401b83b507e6)))) (q (q (q (w 0x1dcc251848906d2 0x82c100819a806f 0x2dc18482611406 0x124401f80370f9a) (w 0x225401180d10486 0x1f543b985a30c0a 0x2ec122802b0016 0x2792017c02f0072)) (q (w 0x20412280030d1a 0x25dc3b540378946 0x232c35489570eb2 0x4e201cc2450056) (w 0xd4401c87550ae6 0x9c3a4875b008e 0x21dc33682450056 0xd42d18605112a))) (q (q (w 0x96c46586a90412 0xdc251808104ba 0xe63468023005e 0x914015802700e1) (w 0x9842d18605112a 0x128c01780810072 0x172017c68d0046 0x23a01cc16108f2)) (q (w 0x26b44f2875b0e92 0x8c25182450006 0xe41048035010a 0xe46586a9005e) (w 0x9cc20f810f0795 0x2f4156403d810a 0xe141c1856700b2 0x1d6c01e89f105d2)))))) (q (q (q (q (q (w 0x24c406880d30196 0xc43c583b5023e 0x226c42480030aa2 0x9141ba81eb1246) (w 0x180404280230912 0x82401a869513be 0x232c354802f0072 0xce01780330016)) (q (w 0x1bd416480f50c25 0x2140b0816d01a2 0x1cc08e81a4807b 0x4401e87b10c26) (w 0x7ac0b0896d00fa 0xc02008c89b1246 0x1d6c087884f0266 0x1e7c06589dd07ba))) (q (q (w 0x47c208832d06c6 0x21fc00883b50ed6 0x12241ba80031256 0x21dc34c80850046) (w 0x1a4434a89df0c82 0xe410480351332 0x2c46586a9005e 0x1a34017831b0066)) (q (w 0x234c28a88888007 0x6c129849d0a3e 0x1dd404d83a50032 0xfc3e883ff000e) (w 0x90c24882d100f6 0xda40a0802b01a2 0x122412287d3005a 0x168c30288950946)))) (q (q (q (w 0x1f843ed87d50ee6 0x8c3a8800b0006 0x1642008c003014e 0x1da414e84f912ee) (w 0x1b2c122802b004e 0x168c302889510ee 0x96c001800b01aa 0x4401b84a30102)) (q (w 0x16a2008c68d0046 0xb345018005082a 0x4b42d18605010a 0xaf40c7829d1246) (w 0x2c1ba820900ae 0xc6c00880390006 0x2ea001c68d0022 0xc0f78011803a))) (q (q (w 0x262c1ed854c8033 0xc5c47c401b91a6 0x6c28a839510fa 0xe7415286c70d6e) (w 0x1dcc3e980110ad6 0x254153401b8faa 0x1f543b9856b073a 0x1f6c3f0801b0022)) (q (w 0xe400c80030016 0x26b44f280e48023 0x1a34042875b0ec2 0x1a3400b4019848a) (w 0xd944be87b0802f 0x12f42cb855b00c2 0x261c29d81611152 0x1d6c4d689e50802))))) (q (q (q (q (w 0x91449181eb1136 0x5c001868d010a 0x7ba00dc01d0016 0x1da200dc01b0006) (w 0x4ec50f80238d1a 0x5a013c8770c2e 0x235a00cc01d0032 0x7ac14e80010786)) (q (w 0x168c2de80530b52 0x10042bb853b0d1a 0x21dc35d8375010a 0x5c00c829f0276) (w 0xc008801b003a 0x1a343ad402d8016 0xb600e802d005f 0xb434681450eb5))) (q (q (w 0x7400d80110032 0xf0c1f34017802e 0x3ba000c0010aaa 0x4c06f87030172) (w 0xcec07880af002a 0x3d40038897085a 0x27c248827104b6 0x914015824301a2)) (q (w 0x168c44a82950006 0x1d1c41d87931086 0x440a1805b0246 0xaa003c00b0036) (w 0x12c3fe84150086 0x6c0018245000e 0xbc425540078286 0x1bc4288883f0362)))) (q (q (q (w 0x168421f83410a3a 0x16f401d896508da 0x42446589610b46 0x287c12e86cb053a) (w 0x41c009c8770c2e 0x1c14e8a1f030e 0x5c2b580110006 0x2c00d88770c2e)) (q (w 0x1c00d8022800f 0x20fc12380ac800f 0x16840b385110d02 0xec009846d0b6a) (w 0x232c4b085a30b7a 0x974365829d0212 0x1c43b8617143e 0x2c00d80110006))) (q (q (w 0x1c0a003c0170ad6 0x1d1c01582710002 0x50c027812300b6 0x5c0088003048a) (w 0x6c2d18895000e 0x1b0a009c01b0046 0x1bf443e80010082 0x144c3bc87410e3e)) (q (w 0x111c21f84350886 0x259423685b50b42 0x1a54320856b0076 0xa7443b86cb0212) (w 0xc23089a904ba 0x1c00b800b0036 0x16940088013053a 0x2c00d80110006))))))))) (q (q (q (q (q (w 0x15a000c0170ad6 0x7fc00240078d1a 0x274c21a82cd08da 0x5c40b6803b09f2) (w 0x21dc365829d0212 0x161ba8007010a 0x9740ff8a03005d 0x207c296882b08da)) (q (w 0x168c30280050efe 0x5c2b58001010a 0x44001800b0036 0x26414d87268003) (w 0x7434686e50bd6 0x440008003110a 0xc0f782450016 0x1400e8026800b))) (q (q (w 0x1682003c00b0022 0x1d1c3a0873b0e52 0x44001812306fe 0x14003856b0002) (w 0x1d742d040138016 0x563b487630e92 0x42438f87090b41 0x4c02d829d08c2)) (q (w 0x15ac00a88770d96 0xc0088005000e 0x418d868d0016 0x448f874e8003) (w 0x2592001c68d003a 0x1ef43e587bb086a 0x3fa002c0010f66 0xd14282808701ea)))) (q (q (q (w 0x13d40e886eb1092 0xaa003c00d0686 0x1eec4b4815300d6 0x16ec4ef80070c92) (w 0x1dbc3de874f04f6 0xc1b480010f66 0x1a3448f84d7091e 0x232c4b08024800f)) (q (w 0x361cf86ea8017 0xc9426e800b0705 0xf144cc869110a6 0xae44ab80af001a) (w 0x43e185530f8a 0x1ada005c003000e 0x10c422d822d0796 0x1aa422283b50192))) (q (q (w 0x15401589c51196 0x162400580d70f76 0x1ef43b787b30ad6 0x1a544ef85530f8a) (w 0x1d3c00380030f86 0x3ac010400b8002 0x2c3e58005053a 0x1f143df876f0e9e)) (q (w 0x232c35480010f66 0x1a3400389990d22 0xc0f78007923e 0x1c01480048017) (w 0x15ac2d880010016 0x2c3e580070006 0x247c00083c50002 0x2840378888800b))))) (q (q (q (w 0xc43e5829d12ca 0x1f142a888770c2e 0x1efc3b781b90912 0x7c3dd40078f7a) (w 0x43d9874f000e 0x14251800306d2 0x7bc003c68d123e 0x16c43e5400b8006)) (q (w 0x3c2b5800b001b 0x40018005000e 0x41b94003923e 0x41b98002800b) (w 0x26a411481248007 0x135c07d829b0522 0x1b439687bf0f66 0x420c80010006))) (q (q (w 0x1dbc01087b2800f 0x32005c0010f7e 0x3ec2b5800b03de 0x1cb414d874f003a) (w 0x1c3d9800300da 0xdcc48f868d0002 0x13c3de40038002 0x247c00180010e9e)) (q (w 0x244d440038d1a 0x3ec14d89690522 0x1efc036874f0e5a 0xc00087b30ede) (w 0x266c002868d123e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h97 h107 h108 h110 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4115 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1239,Z2229,Z3577⟩,⟨Z342,Z1464,Z2488,Z3774⟩,⟨Z628,Z1778,Z2787,(R Z3916 u8 8)⟩,⟨Z816,(R (R Z2008 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1283,(R Z2300 u61 61),Z3632⟩,⟨(R u1 Z421 1),Z1510,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z657,(R u98 Z1841 98),Z2932,Z3937⟩,⟨(R u82 Z906 82),Z2046,(R (R Z3229 u110 110) u128 128),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4156,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1332 82),Z2342,Z3686⟩,⟨Z518,(R u127 (R u95 Z1598 95) 127),Z2647,Z3861⟩,⟨(R Z723 u110 110),Z1887,Z2969,Z3956⟩,⟨Z962,Z2089,Z3384,Z4043⟩⟩,⟨⟨Z288,(R u32 Z1400 32),(R u63 Z2402 63),Z3737⟩,⟨Z565,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),(R Z3895 u8 8)⟩,⟨Z777,(R u98 Z1937 98),Z3004,Z3975⟩,⟨Z1065,(R u98 Z2151 98),Z3496,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4119 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,Z2235,Z3591⟩,⟨Z386,(R (R Z1473 u31 31) u61 61),Z2513,Z3794⟩,⟨Z633,(R (R Z1794 u97 97) u107 107),(R Z2800 u120 120),Z3920⟩,⟨(R Z827 u96 96),Z2013,Z3177,Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1290 18),(R (R Z2324 u110 110) u111 111),Z3639⟩,⟨(R u65 Z440 65),(R Z1525 u22 22),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z664,Z1855,(R (R Z2938 u59 59) u61 61),Z3941⟩,⟨(R u82 Z912 82),(R Z2060 u120 120),Z3319,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1344,Z2351,Z3703⟩,⟨Z525,(R u32 Z1618 32),(R u56 Z2664 56),Z3868⟩,⟨Z729,Z1898,Z2978,Z3961⟩,⟨(R u82 Z998 82),Z2109,Z3446,Z4048⟩⟩,⟨⟨Z318,(R u32 Z1407 32),Z2450,Z3749⟩,⟨Z612,Z1746,Z2745,(R (R Z3900 u8 8) u23 23)⟩,⟨(R u32 Z783 32),Z1958,Z3017,Z3980⟩,⟨Z1074,Z2172,Z3517,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1260,Z2243,Z3596⟩,⟨Z401,(R u95 Z1485 95),(R Z2539 u97 97),Z3803⟩,⟨Z640,(R u34 Z1801 34),(R u56 (R u24 Z2872 24) 56),Z3928⟩,⟨(R u18 (R u1 Z838 1) 18),(R u56 Z2019 56),(R (R Z3199 u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1303 18),Z2330,Z3651⟩,⟨(R u65 Z449 65),Z1546,Z2624,Z3845⟩,⟨Z694,Z1868,Z2958,Z3947⟩,⟨Z937,Z2067,Z3325,(R Z4033 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2388 63),Z3718⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),Z2693,Z3879⟩,⟨(R Z747 u31 31),Z1905,Z2991,Z3965⟩,⟨Z1023,Z2117,Z3464,Z4055⟩⟩,⟨⟨Z331,Z1430,(R Z2459 u64 64),Z3760⟩,⟨(R Z616 u108 108),Z1756,(R (R Z2750 u119 119) u125 125),(R (R Z3907 u8 8) u107 107)⟩,⟨(R u32 Z793 32),Z1971,Z3091,Z3984⟩,⟨(R u82 Z1121 82),(R Z2191 u59 59),Z3553,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1274,Z2283,Z3615⟩,⟨(R Z405 u88 88),(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z648,(R u98 Z1826 98),Z2912,Z3932⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,(R (R Z3225 u125 125) u128 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z185,Z4150,Z185,Z185⟩,(R u82 Z1319 82),Z2335,Z3670⟩,⟨Z486,(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R Z719 u110 110),Z1877,(R (R Z2964 u123 123) u125 125),Z3952⟩,⟨Z950,Z2080,Z3335,(R Z4039 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1391 u123 123),(R u63 Z2396 63),Z3724⟩,⟨Z544,(R u34 Z1719 34),Z2706,Z3883⟩,⟨(R u95 Z753 95),(R u34 Z1916 34),Z2997,Z3971⟩,⟨Z1053,(R u34 Z2128 34),Z3489,Z4059⟩⟩,⟨⟨Z335,(R Z1442 u96 96),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3764⟩,⟨Z620,Z1766,(R u56 Z2755 56),(R Z3911 u8 8)⟩,⟨Z807,(R Z1984 u55 55),(R (R Z3096 u59 59) u64 64),(R Z3995 u107 107)⟩,⟨(R u95 Z1172 95),(R Z2196 u59 59),Z3564,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4116 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1241,Z2230,Z3578⟩,⟨Z344,(R (R Z1469 u31 31) u61 61),Z2499,Z3784⟩,⟨Z630,Z1779,Z2788,(R Z3917 u8 8)⟩,⟨Z818,(R (R Z2009 u111 111) u119 119),(R (R Z3121 u108 108) u123 123),Z4005⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1286,(R Z2302 u61 61),Z3633⟩,⟨(R u1 Z423 1),(R u32 Z1512 32),Z2594,Z3831⟩,⟨Z659,(R Z1850 u108 108),(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨(R u82 Z907 82),Z2052,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4157,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1334 82),Z2343,Z3688⟩,⟨Z519,(R u127 (R u95 Z1599 95) 127),(R u56 Z2652 56),Z3862⟩,⟨Z724,Z1892,Z2971,Z3958⟩,⟨Z963,Z2096,Z3385,Z4044⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1401 32),Z2435,Z3739⟩,⟨Z571,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),(R Z3896 u8 8)⟩,⟨Z778,(R u98 Z1938 98),Z3007,Z3976⟩,⟨Z1069,(R u98 Z2152 98),Z3498,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4121 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1251,Z2239,Z3593⟩,⟨Z388,(R u95 Z1474 95),Z2525,Z3799⟩,⟨Z634,(R (R Z1796 u97 97) u107 107),(R Z2802 u120 120),(R Z3922 u23 23)⟩,⟨Z830,(R u56 Z2014 56),Z3194,Z4011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1293 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3641⟩,⟨(R u65 Z441 65),Z1535,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z665,Z1860,Z2946,(R Z3943 u23 23)⟩,⟨(R u82 Z914 82),(R Z2063 u120 120),Z3321,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1355,Z2354,Z3704⟩,⟨Z528,(R u32 (R u24 Z1620 24) 32),(R Z2671 u20 20),Z3873⟩,⟨Z735,(R Z1900 u97 97),Z2981,Z3962⟩,⟨(R u82 Z1000 82),(R (R Z2112 u97 97) u107 107),Z3456,Z4049⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1413 32),Z2453,Z3756⟩,⟨(R Z613 u108 108),Z1751,(R (R Z2747 u119 119) u125 125),(R Z3901 u8 8)⟩,⟨Z784,Z1959,Z3071,(R Z3981 u23 23)⟩,⟨(R u82 Z1107 82),Z2174,Z3521,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4125,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1265,Z2249,Z3602⟩,⟨(R Z402 u88 88),(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨Z643,(R u34 Z1802 34),(R u56 (R u24 Z2875 24) 56),(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u56 Z2025 56),(R (R Z3200 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u18 Z1306 18),Z2331,Z3661⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),Z2630,Z3847⟩,⟨Z700,Z1872,(R (R Z2959 u123 123) u125 125),Z3949⟩,⟨(R (R Z938 u20 20) u23 23),Z2070,Z3327,Z4034⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2390 63),Z3719⟩,⟨Z532,(R u34 (R u1 Z1666 1) 34),(R Z2696 u120 120),Z3880⟩,⟨(R Z748 u31 31),(R u34 Z1906 34),Z2992,Z3967⟩,⟨Z1043,(R u34 Z2119 34),Z3465,Z4056⟩⟩,⟨⟨Z332,Z1436,(R Z2460 u64 64),Z3761⟩,⟨(R Z617 u108 108),Z1763,(R Z2751 u125 125),(R Z3908 u8 8)⟩,⟨(R u32 Z796 32),(R Z1979 u55 55),(R (R Z3092 u59 59) u64 64),Z3985⟩,⟨(R Z1126 u88 88),Z2192,Z3559,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1277,Z2285,Z3616⟩,⟨Z406,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨Z651,(R u98 Z1828 98),Z2920,Z3933⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1323 82),Z2337,Z3680⟩,⟨Z497,(R u127 (R u95 Z1594 95) 127),(R Z2644 u123 123),Z3858⟩,⟨(R Z720 u110 110),Z1880,Z2965,Z3953⟩,⟨Z952,Z2083,Z3337,Z4040⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R u63 Z2398 63),Z3732⟩,⟨(R Z561 u107 107),(R u34 Z1720 34),Z2707,Z3884⟩,⟨(R u95 Z758 95),(R u34 Z1917 34),Z2998,Z3972⟩,⟨Z1058,(R u34 Z2131 34),Z3491,Z4060⟩⟩,⟨⟨Z336,Z1447,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3765⟩,⟨Z621,Z1768,(R u56 Z2756 56),(R Z3912 u8 8)⟩,⟨Z810,Z1985,Z3112,(R Z3996 u107 107)⟩,⟨(R (R Z1178 u88 88) u119 119),Z2224,Z3572,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4117 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1242,Z2231,Z3579⟩,⟨Z345,(R (R Z1470 u31 31) u61 61),Z2511,Z3787⟩,⟨Z631,Z1782,Z2789,Z3918⟩,⟨Z821,(R (R Z2010 u111 111) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1287,Z2320,Z3635⟩,⟨(R u1 Z424 1),(R u32 Z1513 32),Z2598,Z3833⟩,⟨Z660,Z1852,(R (R Z2934 u59 59) u61 61),Z3939⟩,⟨(R u82 Z909 82),Z2055,Z3317,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4160,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1341,Z2344,Z3691⟩,⟨Z522,(R (R u95 Z1600 95) u96 96),(R u56 Z2653 56),Z3863⟩,⟨Z725,Z1893,Z2972,Z3959⟩,⟨Z964,Z2097,Z3390,Z4045⟩⟩,⟨⟨Z300,Z1404,Z2446,Z3745⟩,⟨Z593,(R u98 Z1742 98),Z2732,(R Z3897 u8 8)⟩,⟨(R u32 Z780 32),(R u98 Z1943 98),Z3015,Z3978⟩,⟨Z1070,(R u98 Z2163 98),Z3500,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4122 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1254,Z2240,Z3594⟩,⟨Z392,Z1478,(R Z2537 u97 97),Z3800⟩,⟨Z637,Z1799,(R Z2805 u120 120),Z3923⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,Z3196,Z4012⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1297 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3642⟩,⟨(R u65 Z446 65),Z1536,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z671,Z1866,Z2947,Z3944⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,Z3323,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1363 u31 31) u59 59),Z2355,Z3706⟩,⟨Z529,(R u32 (R u24 Z1623 24) 32),Z2681,Z3874⟩,⟨Z737,(R Z1901 u97 97),Z2989,(R Z3963 u23 23)⟩,⟨(R u82 Z1011 82),(R (R Z2114 u97 97) u107 107),Z3460,Z4053⟩⟩,⟨⟨Z328,Z1424,(R Z2456 u64 64),Z3758⟩,⟨(R Z614 u108 108),Z1752,(R (R Z2748 u119 119) u125 125),(R Z3902 u8 8)⟩,⟨(R u32 Z787 32),Z1962,Z3085,(R Z3982 u23 23)⟩,⟨(R u82 Z1109 82),Z2179,Z3524,(R Z4103 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1268,Z2276,Z3613⟩,⟨(R Z403 u88 88),Z1490,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z645,(R u34 Z1810 34),(R u56 (R u24 Z2878 24) 56),Z3930⟩,⟨(R u82 (R u65 Z859 65) 82),(R u56 Z2028 56),(R (R Z3201 u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨Z176,Z4148,Z176,Z176⟩,Z1311,Z2332,Z3663⟩,⟨(R u65 Z452 65),(R Z1549 u96 96),Z2636,Z3848⟩,⟨Z702,Z1874,(R (R Z2960 u123 123) u125 125),(R Z3950 u107 107)⟩,⟨(R (R Z940 u20 20) u23 23),Z2076,Z3328,Z4036⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1368 95),(R u63 Z2392 63),Z3721⟩,⟨Z539,(R u34 (R u1 Z1668 1) 34),(R Z2699 u120 120),Z3881⟩,⟨(R Z749 u31 31),(R u34 Z1910 34),Z2994,Z3969⟩,⟨(R (R Z1044 u22 22) u23 23),(R u34 Z2122 34),Z3467,Z4057⟩⟩,⟨⟨Z333,Z1440,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3762⟩,⟨Z618,Z1764,(R (R Z2752 u119 119) u125 125),(R Z3909 u8 8)⟩,⟨Z804,(R Z1982 u55 55),(R (R Z3093 u59 59) u64 64),Z3986⟩,⟨(R u95 Z1166 95),(R Z2193 u59 59),Z3560,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1280,(R Z2297 u61 61),Z3619⟩,⟨(R u1 Z417 1),(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨Z653,(R u98 Z1829 98),Z2921,Z3934⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2042,(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z194,Z4152,Z194,Z194⟩,(R u82 Z1325 82),Z2339,Z3683⟩,⟨Z498,(R u127 (R u95 Z1595 95) 127),(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨(R Z721 u110 110),Z1881,Z2966,Z3954⟩,⟨Z953,Z2086,Z3339,Z4041⟩⟩,⟨⟨Z275,(R u32 Z1395 32),(R u63 Z2399 63),Z3733⟩,⟨(R Z563 u107 107),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R u95 Z764 95),(R u34 Z1922 34),Z3001,Z3973⟩,⟨Z1059,(R u34 Z2134 34),Z3493,Z4062⟩⟩,⟨⟨Z340,Z1452,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3771⟩,⟨Z622,Z1769,(R u56 Z2767 56),(R Z3913 u8 8)⟩,⟨Z812,(R (R Z2005 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3997⟩,⟨Z1235,Z2226,Z3574,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4118 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,Z2233,Z3589⟩,⟨Z346,(R (R Z1471 u31 31) u61 61),Z2512,Z3789⟩,⟨Z632,Z1791,Z2799,Z3919⟩,⟨(R Z824 u96 96),Z2011,(R (R Z3123 u108 108) u128 128),Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3637⟩,⟨(R u1 Z426 1),(R u32 Z1516 32),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z663,Z1854,(R (R Z2935 u59 59) u61 61),Z3940⟩,⟨(R u82 Z910 82),(R Z2058 u120 120),Z3318,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4161,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1343,Z2345,Z3697⟩,⟨Z524,(R u32 (R u24 Z1617 24) 32),Z2655,Z3866⟩,⟨Z726,Z1894,Z2977,Z3960⟩,⟨Z967,Z2100,Z3445,Z4047⟩⟩,⟨⟨Z315,(R u32 Z1406 32),Z2448,Z3746⟩,⟨Z597,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,(R Z3898 u8 8)⟩,⟨Z781,(R u98 Z1950 98),Z3016,Z3979⟩,⟨Z1071,(R (R Z2166 u108 108) u110 110),Z3505,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4123 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1259,Z2242,Z3595⟩,⟨(R Z400 u88 88),(R u95 Z1484 95),(R Z2538 u97 97),Z3801⟩,⟨Z638,(R u34 Z1800 34),(R u56 Z2871 56),Z3924⟩,⟨(R u18 (R u1 Z836 1) 18),(R u56 Z2017 56),(R (R Z3198 u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1299 18),(R (R Z2327 u110 110) u125 125),Z3644⟩,⟨(R u65 Z447 65),Z1545,Z2623,Z3842⟩,⟨Z674,Z1867,Z2948,Z3945⟩,⟨Z917,Z2065,Z3324,(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2385 63),Z3716⟩,⟨Z530,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2682,Z3875⟩,⟨(R Z745 u31 31),(R Z1903 u97 97),Z2990,Z3964⟩,⟨(R u82 Z1012 82),(R (R Z2116 u97 97) u107 107),Z3463,(R Z4054 u107 107)⟩⟩,⟨⟨Z330,Z1429,(R Z2458 u64 64),Z3759⟩,⟨(R Z615 u108 108),Z1754,(R Z2749 u119 119),(R Z3906 u8 8)⟩,⟨(R u32 Z789 32),Z1965,Z3087,Z3983⟩,⟨(R u82 Z1120 82),Z2185,Z3525,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1271,Z2281,Z3614⟩,⟨(R Z404 u88 88),Z1500,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z646,(R u34 Z1813 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3931⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2033 u8 8),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z184,Z4149,Z184,Z184⟩,(R u82 Z1316 82),Z2333,Z3665⟩,⟨Z469,(R Z1550 u96 96),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z718,Z1875,(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨Z949,Z2077,Z3333,Z4038⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1372 95),(R u63 Z2394 63),Z3722⟩,⟨Z543,(R u34 (R u1 Z1669 1) 34),Z2700,Z3882⟩,⟨(R Z750 u31 31),(R u34 Z1911 34),Z2995,(R Z3970 u107 107)⟩,⟨(R (R Z1046 u22 22) u23 23),(R u34 Z2125 34),Z3488,Z4058⟩⟩,⟨⟨Z334,(R Z1441 u96 96),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3763⟩,⟨Z619,Z1765,Z2753,(R Z3910 u8 8)⟩,⟨Z805,(R Z1983 u55 55),(R (R Z3094 u59 59) u64 64),Z3993⟩,⟨(R u95 Z1169 95),(R Z2195 u59 59),Z3561,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1282,(R Z2299 u61 61),Z3620⟩,⟨(R u1 Z420 1),Z1507,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z654,(R u98 Z1837 98),Z2922,Z3935⟩,⟨(R u82 Z902 82),Z2044,(R (R Z3228 u110 110) u125 125),(R (R Z4023 u23 23) u107 107)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1329 82),Z2341,Z3684⟩,⟨Z512,(R u127 (R u95 Z1597 95) 127),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R Z722 u110 110),Z1886,Z2968,Z3955⟩,⟨Z961,Z2088,Z3341,Z4042⟩⟩,⟨⟨Z287,Z1398,(R u63 Z2401 63),Z3735⟩,⟨(R Z564 u107 107),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R Z772 u111 111),(R u98 Z1932 98),Z3003,Z3974⟩,⟨Z1064,(R u34 Z2137 34),Z3495,Z4063⟩⟩,⟨⟨Z341,Z1453,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3773⟩,⟨Z625,Z1770,(R Z2778 u22 22),(R Z3915 u8 8)⟩,⟨Z814,(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128),Z3999⟩,⟨Z1236,Z2228,Z3575,(R Z4114 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
