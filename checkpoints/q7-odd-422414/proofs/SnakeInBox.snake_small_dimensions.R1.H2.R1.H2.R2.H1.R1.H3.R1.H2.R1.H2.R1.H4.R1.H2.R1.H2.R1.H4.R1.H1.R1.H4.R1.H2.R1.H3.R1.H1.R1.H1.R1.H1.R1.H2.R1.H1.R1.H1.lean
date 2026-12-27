import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2088310 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 106113677910169) (lf 1035945575462789254) (lf 130307900137643)) (node (node (lf 9961593089371192508422) (lf 16241680498) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15906218155) (lf 62127843434513) (lf 136905641074869)) (node (node (lf 954862087519248530) (lf 15033172035) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443187381) (lf 1777753) (lf 3522841)) (node (lf 102815008792731) (lf 106115557187757) (lf 1695903) (lf 3490145))) (node (node (node (lf 2617434119) (lf 105563585773596) (lf 2617434119) (lf 2617434119)) (lf 319523) (lf 14564270217) (lf 130307900154029)) (node (node (lf 7600842271574514024582) (lf 16107552880) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446957) (lf 132505178546321) (lf 136905573990584)) (node (node (lf 87421443301511) (lf 136353267253326) (lf 87421443301511) (lf 87421443301511)) (lf 101167352135830) (lf 136903762043081) (lf 3162407)) (node (lf 121506572230797) (lf 9298023808194401697964) (lf 1859683) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 102265185058846) (lf 110511187435657) (lf 110511187435657)) (lf 10846928731713944436742) (lf 6241787981) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 133053121708086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328720) (lf 133055269986450) (lf 8389501021)) (node (node (lf 7896026205551422750854) (lf 16107044954) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 6107586635) (lf 3440961)) (node (lf 1288046537603203086) (lf 581699) (lf 1612345848116297798) (lf 3539321))) (node (node (node (lf 11476885643) (lf 12214255651) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 1504246261309063238) (lf 134156727894194)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 16443416725) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 16644874360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399583387) (lf 123709890928797) (lf 3490127)) (node (lf 35736342749201) (lf 1630279) (lf 66527500755017) (lf 123154966773776)))) (node (node (node (node (lf 1138823) (lf 15369175064) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 5973352521) (lf 129758144315562)) (node (node (lf 96216999387271) (lf 12215238710) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 132505178595533) (lf 9298276040562678857908)) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3522845)) (node (lf 102815008776331) (lf 139100906021045) (lf 1585320401323098192) (lf 3309923))) (node (node (node (lf 11208302727) (lf 10469720092) (lf 11208302727) (lf 11208302727)) (lf 1400995) (lf 50033081294923) (lf 139104127393965)) (node (node (lf 97316511015053) (lf 102266795671606) (lf 97316511015053) (lf 97316511015053)) (lf 11216124826914660876304) (lf 8855378520966094717072) (lf 1024107)) (node (node (lf 118207768879239) (lf 15369683030) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 123709622493337) (lf 3162419)) (node (lf 121508719730829) (lf 1441187618913452080) (lf 1089997568963535010) (lf 3482023))) (node (node (node (lf 109961364447366) (lf 117658348077086) (lf 109961364447366) (lf 109961364447366)) (lf 127005338427527) (lf 14832738507) (lf 132506990739664)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284424723) (lf 7852466261) (lf 139104664527069)) (node (node (lf 88520954929301) (lf 15033213024) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 1810525) (lf 3547567)) (node (lf 10671579287) (lf 598083) (lf 1612345298024710182) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 14027448523) (lf 2007157)) (node (node (lf 14161240211) (lf 12885639232) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 1540279456911474710) (lf 3326211)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 139103053717661) (lf 3359063)) (node (lf 35736342732825) (lf 56630687948871) (lf 136904835915977) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 133051108442136) (lf 1335435) (lf 1335435)) (lf 123708011454621) (lf 14027399367) (lf 68727060930637)) (node (node (lf 96217938911371) (lf 13825851470) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510375) (lf 132506252353743) (lf 1693419988130267192)) (node (node (lf 30238650327059) (lf 13825163342) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828630) (lf 66526963769417) (lf 3490079)) (node (lf 837756402512576650) (lf 106115557138589) (lf 12986944727638820388896) (lf 3457383))) (node (node (node (lf 13355835527) (lf 128653330300956) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 129206509478091) (lf 9298240007367613317292)) (node (node (lf 114908697059465) (lf 117659958689846) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783057) (lf 47834460741651) (lf 942171)) (node (node (lf 100615985488007) (lf 133055269191766) (lf 100615985488007) (lf 100615985488007)) (lf 66524279119897) (lf 136904298930329) (lf 3359031)) (node (lf 8117414157133615939724) (lf 106115557171377) (lf 893029) (lf 3277173))) (node (node (node (lf 5033385995) (lf 126454441230366) (lf 5033385995) (lf 5033385995)) (lf 1035927981061849222) (lf 15906513101) (lf 1990771)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 100617462112403) (lf 14832804051) (lf 139104597410012)) (node (node (lf 119307817394327) (lf 131956428636256) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424628740248) (lf 53332555816989) (lf 3342661)) (node (lf 1318945) (lf 11953940565911115726914) (lf 127008828350631) (lf 11678122000))) (node (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 8633859947400709554314) (lf 13893197967) (lf 139104933028083)) (node (node (lf 86321931657363) (lf 128655746220096) (lf 86321931657363) (lf 86321931657363)) (lf 7852236853) (lf 119311441748167) (lf 3514795)) (node (node (lf 50029859676187) (lf 136355146301546) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026781) (lf 1135030266232471708) (lf 3539287)) (node (lf 53330676293661) (lf 127007486189767) (lf 1080992019110461640) (lf 86871619387416)))) (node (node (node (node (lf 1006706695) (lf 10940022812) (lf 1006706695) (lf 1006706695)) (lf 123708011454609) (lf 14564335817) (lf 132507057873101)) (node (node (lf 113811198828687) (lf 1425509) (lf 113811198828687) (lf 113811198828687)) (lf 96768768688270) (lf 123709085556881) (lf 136905641238713)) (node (node (lf 47832446984199) (lf 126457662455886) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957911) (lf 119311441764505) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 15101272273) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876149) (lf 128656552321162) (lf 1657386792527921232)) (node (node (lf 114910844559501) (lf 15369420854) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607917) (lf 133605092925651) (lf 745531)) (node (node (lf 7895918115861830975622) (lf 827482) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719541) (lf 6241869907) (lf 3522871)) (node (lf 10551681742394114621454) (lf 106115490054320) (lf 1941733) (lf 3375481))) (node (node (node (lf 13624254603) (lf 136350046027806) (lf 13624254603) (lf 13624254603)) (lf 7046897705) (lf 15906480269) (lf 134706483716275)) (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 133602810945683) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 101715631349897) (lf 15704342629) (lf 101715631349897) (lf 101715631349897)) (lf 4094124059) (lf 53332555702301) (lf 3342667)) (node (lf 53328528793629) (lf 1745101) (lf 127008761233574) (lf 9664225296))) (node (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 62127843434573) (lf 139104664576181)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 12148170901) (lf 14430134471) (lf 3457297)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 35738221912093) (lf 1843407) (lf 3318163)) (node (lf 53330676293649) (lf 127007486173319) (lf 7315742819) (lf 102264782405656))))) (node (node (node (node (node (lf 548871) (lf 10201284632) (lf 548871) (lf 548871)) (lf 106113677910161) (lf 1035945575865442438) (lf 129207851638955)) (node (node (lf 87420906365067) (lf 16644333688) (lf 87420906365067) (lf 87420906365067)) (lf 12685025453) (lf 53331750395921) (lf 9298276040563618513076)) (node (node (lf 1237015) (lf 827459) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 66526426882133) (lf 3244315)) (node (lf 102814874558611) (lf 106115557187741) (lf 123159665295518) (lf 3514795))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 417827) (lf 15638012041) (lf 139104396091597)) (node (node (lf 1187857) (lf 16241770610) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 132506252353681) (lf 136904768684216)) (node (node (lf 100615985504407) (lf 138552290541646) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 119311441666201) (lf 3211559)) (node (lf 121506840682645) (lf 9298010295745849426076) (lf 106994141370980030466244642) (lf 3375473))) (node (node (node (lf 83572548509830) (lf 105563719991326) (lf 83572548509830) (lf 83572548509830)) (lf 10847144904496058220550) (lf 7315529805) (lf 132507057856689)) (node (node (lf 7674566190327676371080) (lf 136351656640566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080969475564880016) (lf 1744981) (lf 8389369917)) (node (node (lf 1253401) (lf 16241279066) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 6107586587) (lf 3473729)) (node (lf 88521357615247) (lf 614467) (lf 1612345848116297766) (lf 3187075))) (node (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 1504246261309063182) (lf 134156727763122)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 16913309820) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816351084699) (lf 139103322218701) (lf 3539279)) (node (lf 53328528793617) (lf 47834058006599) (lf 108807456308923179341512744) (lf 15369109520)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 7047094345) (lf 1062978719843958954)) (node (node (lf 113809185431687) (lf 12483674170) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 114912858316945) (lf 2039929)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 66526426882121) (lf 3359007)) (node (lf 711654513434574986) (lf 103916399599773) (lf 1585320401323098144) (lf 3342691))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 1466531) (lf 58829979639883) (lf 9298240007368016167084)) (node (node (lf 114908697059469) (lf 105565330604086) (lf 114908697059469) (lf 114908697059469)) (lf 106114751783085) (lf 8855446076609772716176) (lf 1024091)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 136903762026649) (lf 3277107)) (node (lf 6936696433977169445004) (lf 1441187618913452064) (lf 1089999767986790562) (lf 3506545))) (node (node (node (lf 1138699) (lf 10603937822) (lf 1138699) (lf 1138699)) (lf 127005875298439) (lf 15906480331) (lf 132506990739632)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 6241820693) (lf 139104664527037)) (node (node (lf 84122774184073) (lf 15369764960) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184537) (lf 53332555817045) (lf 3178821)) (node (lf 10671579279) (lf 630851) (lf 128108608643271) (lf 85771570872336))) (node (node (node (lf 95117487743115) (lf 548899) (lf 95117487743115) (lf 95117487743115)) (lf 129204361715851) (lf 114912858300559) (lf 68727597867093)) (node (node (lf 14161436819) (lf 123158187999296) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 1540279456911376406) (lf 3350935)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 846779546229620890) (lf 139103053652125) (lf 3424599)) (node (lf 53328528777241) (lf 56630151012359) (lf 136905372803273) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 14564270279) (lf 68727060930605)) (node (node (lf 113811198697611) (lf 14362722390) (lf 113811198697611) (lf 113811198697611)) (lf 97318524510351) (lf 123709085573265) (lf 1693419988130136120)) (node (node (lf 47832446984211) (lf 123159127523406) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501730326) (lf 66526963769369) (lf 3522847)) (node (lf 1286173) (lf 139101174472885) (lf 15101305049) (lf 3506535))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 129206375243915) (lf 1974385)) (node (node (lf 97316510998665) (lf 12214550582) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607919) (lf 63228026216531) (lf 942139)) (node (node (lf 118209782210711) (lf 136353804124246) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 136903761928345) (lf 3424567)) (node (lf 8117414155484147122316) (lf 106115557171361) (lf 958565) (lf 3309941))) (node (node (node (lf 9597722763) (lf 128653464518686) (lf 9597722763) (lf 9597722763)) (lf 3288670247) (lf 14027432077) (lf 7852679219)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 16443416787) (lf 139104597409980)) (node (node (lf 101715094462601) (lf 133055940280416) (lf 101715094462601) (lf 101715094462601)) (lf 1116998273120764056) (lf 68725718605853) (lf 3211591)) (node (lf 18144022470681) (lf 1679561) (lf 127558852821190) (lf 100065222246416))) (node (node (node (lf 112711552966797) (lf 737315) (lf 112711552966797) (lf 112711552966797)) (lf 8633913990596238000266) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 99516071190675) (lf 131954281152576) (lf 99516071190675) (lf 99516071190675)) (lf 7852171285) (lf 119311441748119) (lf 3547567)) (node (node (lf 50031738724379) (lf 138554169589866) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 1135030266232406172) (lf 3277145)) (node (lf 35736342700049) (lf 127008023060679) (lf 1117020816129425608) (lf 10939990040)))) (node (node (node (node (lf 4764803079) (lf 11678220316) (lf 4764803079) (lf 4764803079)) (lf 8264866511433774596240) (lf 15638077641) (lf 132507057873069)) (node (node (lf 7600770206283894702214) (lf 1876142) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96768768655502) (lf 132505178579089) (lf 136905641107641)) (node (node (lf 87421443301523) (lf 128656685744206) (lf 87421443301523) (lf 87421443301523)) (lf 101717107859607) (lf 123709622509769) (lf 3260709)) (node (lf 121506840682651) (lf 139100905971869) (lf 15101272225) (lf 3244397))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 125356406571170) (lf 128656686538890) (lf 1657386792527921200)) (node (node (lf 97317584773257) (lf 126456051843126) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833297) (lf 133604958691475) (lf 2072701)) (node (node (lf 7896026205551489900690) (lf 1876058) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 101717107974297) (lf 51133398278171) (lf 3277117)) (node (lf 1288047087694594070) (lf 106115490054304) (lf 2007269) (lf 3424633))) (node (node (node (lf 10403045515) (lf 138549069316126) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 14564368533) (lf 3162371)) (node (node (lf 119309428072601) (lf 15705350250) (lf 119309428072601) (lf 119309428072601)) (lf 3959840795) (lf 68725987057693) (lf 3359055)) (node (lf 18144022437905) (lf 1876173) (lf 1908841) (lf 113259361976336))) (node (node (node (lf 43432789811215) (lf 15704342563) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 53331750412361) (lf 134706483601589)) (node (node (lf 117108525703317) (lf 13825065027) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 14430134423) (lf 3375385)) (node (node (lf 85232590957988797898440714) (lf 136355683172466) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723839311901) (lf 1843359) (lf 3375457)) (node (lf 88521357631641) (lf 127008023044231) (lf 7315742795) (lf 105563317338136))))) (node (node (node (node (node (lf 548875) (lf 123155503644696) (lf 548875) (lf 548875)) (lf 123708011454623) (lf 1646665) (lf 129758144512202)) (node (node (lf 96216999387275) (lf 16912449571) (lf 96216999387275) (lf 96216999387275)) (lf 11879686285) (lf 62128917192721) (lf 9150688575524852891828)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 16443220149) (lf 53332287348809) (lf 3326235)) (node (lf 102814874558603) (lf 139101174472891) (lf 1843297) (lf 3539297))) (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (lf 811043) (lf 8560262142083443769480) (lf 139104396091565)) (node (node (lf 18143082831881) (lf 16644423800) (lf 18143082831881) (lf 18143082831881)) (lf 62126769446953) (lf 8855446076609906966728) (lf 1121530463204868280)) (node (node (lf 118208171548823) (lf 14362034262) (lf 118208171548823) (lf 118208171548823)) (lf 100617260679318) (lf 136903762043033) (lf 3326247)) (node (lf 121508719763613) (lf 9298023808193998979228) (lf 133606435250403) (lf 3441009))) (node (node (node (lf 900803498022609030) (lf 10603749406) (lf 900803498022609030) (lf 900803498022609030)) (lf 100617059360903) (lf 7315628109) (lf 132507057660081)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1080969475564863632) (lf 5973385299) (lf 68727329366109)) (node (node (lf 84628054252200188107210772) (lf 16643981402) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 6107521051) (lf 3506497)) (node (lf 10805829787) (lf 680003) (lf 13208337187768711561254) (lf 3219847))) (node (node (node (lf 13624500363) (lf 12482723875) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 1504246261309030414) (lf 1099011914909499570)) (node (node (lf 14161207443) (lf 113262583201856) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 1761367) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643826858) (lf 123709890863261) (lf 3244369)) (node (lf 53330676293663) (lf 56630151028807) (lf 136905372803303) (lf 128652524994576)))) (node (node (node (node (lf 1335431) (lf 128653061865496) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 5436416009) (lf 129207784521898)) (node (node (lf 96217938927759) (lf 12886327360) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 132505178595529) (lf 66527500640313)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 31339772698647) (lf 66526426882073) (lf 3440927)) (node (lf 837756402579759250) (lf 139100906021037) (lf 1585320401323032608) (lf 3359079))) (node (node (node (lf 10134610055) (lf 15369207836) (lf 10134610055) (lf 10134610055)) (lf 1859747) (lf 50033081278475) (lf 8855504637150434525356)) (node (node (lf 88520417992841) (lf 12214362166) (lf 88520417992841) (lf 88520417992841)) (lf 97318524526737) (lf 1728595) (lf 1024059)) (node (node (lf 100615985488019) (lf 128657222615126) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 136904298930377) (lf 3309875)) (node (lf 8117288054694580748428) (lf 1441187618913386528) (lf 827491) (lf 3539313))) (node (node (node (lf 1812062219) (lf 123155906297886) (lf 1812062219) (lf 1812062219)) (lf 819750800901554310) (lf 13758980237) (lf 132506990543024)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 92487031319405306755432466) (lf 7852433429) (lf 139104664395965)) (node (node (lf 101715094462613) (lf 126458870415456) (lf 101715094462613) (lf 101715094462613)) (lf 864792845495992472) (lf 53332555817037) (lf 3227973)) (node (lf 10671546511) (lf 696387) (lf 128108608643239) (lf 86871082516496))) (node (node (node (lf 95118293049483) (lf 1335363) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 14027448463) (lf 68727597867061)) (node (node (lf 7748434236364146507923) (lf 15369502784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 1540278906820018198) (lf 3449251)) (node (node (lf 17044376608779) (lf 131957099724906) (lf 17044376608779) (lf 17044376608779)) (lf 102816283967642) (lf 1135030266232471756) (lf 3473751)) (node (lf 35736342732817) (lf 56630687883271) (lf 9150666052579048063176) (lf 138548129792016)))) (node (node (node (node (lf 89070240874630) (lf 138548666662936) (lf 89070240874630) (lf 89070240874630)) (lf 123705863905425) (lf 15638012103) (lf 110016824868412175078228012)) (node (node (lf 96217938911367) (lf 1425498) (lf 96217938911367) (lf 96217938911367)) (lf 97318524477583) (lf 132505178595473) (lf 1693419987324829752)) (node (node (lf 30238650327047) (lf 13825253454) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 33537051025429) (lf 106115557073053) (lf 15101305041) (lf 3539303))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 1482925) (lf 129206509461643) (lf 62129722499121)) (node (node (lf 114908697043081) (lf 123157516910646) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849681) (lf 50033618214931) (lf 876635)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023577) (lf 8265118743802991411352) (lf 3473719)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 1876195) (lf 3342709))) (node (node (node (lf 10403029131) (lf 131951999451166) (lf 10403029131) (lf 10403029131)) (lf 3825606697) (lf 15906611405) (lf 64329148424243)) (node (node (lf 3422773267) (lf 15369453626) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 14295916693) (lf 139104597278908)) (node (node (lf 101715631349909) (lf 136354475212896) (lf 101715631349909) (lf 101715631349909)) (lf 1531963) (lf 53332555767837) (lf 3375433)) (node (lf 18144022470673) (lf 1745097) (lf 127558852821158) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 1335386) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094042157) (lf 1712209) (lf 136905641320629)) (node (node (lf 99516339626131) (lf 133053792796736) (lf 99516339626131) (lf 99516339626131)) (lf 12416622771) (lf 14564384967) (lf 3383707)) (node (node (lf 32437673615379) (lf 133057014022256) (lf 32437673615379) (lf 32437673615379)) (lf 68723570860061) (lf 1135028616360984732) (lf 3359067)) (node (lf 53328528744465) (lf 118210990497927) (lf 1117024664621449416) (lf 11678187544)))) (node (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (lf 8265006124671624773776) (lf 14027399305) (lf 139104127639757)) (node (node (lf 7600842271574581174410) (lf 15436464230) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96218677297294) (lf 132506252353737) (lf 136905574121688)) (node (node (lf 100615582834835) (lf 131955220676686) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 136904298930391) (lf 3309861)) (node (lf 86322065875085) (lf 139100905906333) (lf 15101206689) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 11678236702) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 1679437) (lf 1657386792527724592)) (node (node (lf 114910844559497) (lf 128655075131446) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607889) (lf 133605092909203) (lf 8389566557)) (node (node (lf 7896026202252887867526) (lf 15435874394) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297269) (lf 6241869899) (lf 3350935)) (node (lf 1288047087694594062) (lf 106115489988768) (lf 1892455) (lf 3449251))) (node (node (node (lf 11476787339) (lf 1425443) (lf 11476787339) (lf 11476787339)) (lf 96218878664843) (lf 1695823) (lf 133605898215603)) (node (node (lf 12013707411) (lf 133053390143546) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 16443482325) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 16108003440) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648939) (lf 105181121517887267174711324) (lf 3440975)) (node (lf 35736342749209) (lf 1876181) (lf 66528037642343) (lf 117657408552976))) (node (node (node (lf 43432789794827) (lf 15704809578) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 62128917192783) (lf 139104933028053)) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (lf 12685090997) (lf 14430036119) (lf 3424537)) (node (node (lf 87421711769747) (lf 138554706460786) (lf 87421711769747) (lf 87421711769747)) (lf 95509714816837451367415836) (lf 1761487) (lf 3440993)) (node (lf 106113677910173) (lf 963883583378350214) (lf 130307900334283) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201374744) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 5436416071) (lf 129758144512170)) (node (node (lf 113809185431691) (lf 16912769148) (lf 113809185431691) (lf 113809185431691)) (lf 15906250925) (lf 101553310987325458780586000) (lf 9298262528114529304756)) (node (node (lf 17044108140551) (lf 15704342595) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 66526963769431) (lf 3375389)) (node (lf 102815008776339) (lf 103916399665309) (lf 53332555800609) (lf 3162467))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 1368227) (lf 1663051) (lf 132507057627309)) (node (node (lf 82209907429036952849072136) (lf 16912859260) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 8265082710607389065360) (lf 1024115)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 1515577) (lf 136904298930389) (lf 3244337)) (node (lf 121506572181645) (lf 1581121) (lf 1053968771944571042) (lf 3457393))) (node (node (node (lf 109960827576454) (lf 113260301500446) (lf 109960827576454) (lf 109960827576454)) (lf 127005875364007) (lf 14027432139) (lf 132506789224625)) (node (node (lf 7674638256168252850312) (lf 105565599039546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 6241820755) (lf 68727329235005)) (node (node (lf 84628054252200188107210760) (lf 16912449626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184565) (lf 12765561280206010400794) (lf 3522881)) (node (lf 10805829783) (lf 811075) (lf 1612345848116068390) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 12483584058) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082649227) (lf 1504245711217672206) (lf 133605831098546)) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 1540279456911474758) (lf 3293443)) (node (node (lf 7969822190145161560200) (lf 131956831289446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643826842) (lf 139103322218653) (lf 3342675)) (node (lf 18143888220177) (lf 56630687899719) (lf 132506789404873) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 131951596797976) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 113811198713999) (lf 1425475) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 114912858284177) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 117661569302606) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828646) (lf 66526963769429) (lf 3473695)) (node (lf 837756402579759242) (lf 139100906021021) (lf 1585320401054597152) (lf 3424615))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 9298226494919463764140)) (node (node (lf 97316511015049) (lf 113261912113206) (lf 97316511015049) (lf 97316511015049)) (lf 132503030849709) (lf 50033618231379) (lf 942187)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 123709622395033) (lf 3326259)) (node (lf 8117414157133615939732) (lf 1441187618644951072) (lf 860261) (lf 3178869))) (node (node (node (lf 5033287691) (lf 15369224222) (lf 5033287691) (lf 5033287691)) (lf 1035923583015338118) (lf 14832771277) (lf 132506722107568)) (node (node (lf 1812111379) (lf 12482986042) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 14564368595) (lf 139104127525053)) (node (node (lf 101715631349911) (lf 128657893703776) (lf 101715631349911) (lf 101715631349911)) (lf 1116998273120780468) (lf 68725987057755) (lf 3293509)) (node (lf 720663361889681550) (lf 696397) (lf 128108608413863) (lf 10939924496))) (node (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 13893198023) (lf 112434676543674628493180980)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 7852204085) (lf 14564384979) (lf 3482023)) (node (node (lf 32437673631771) (lf 133056611369066) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 1008927826794610844) (lf 3490135)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 1117024664621465828) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 123708011454617) (lf 13490512009) (lf 139104396091627)) (node (node (lf 113811198697607) (lf 15033811040) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688294) (lf 132506252353741) (lf 136905641238745)) (node (node (lf 47832447049751) (lf 15369617486) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957927) (lf 136903762043093) (lf 3195173)) (node (lf 51131384569883) (lf 139101174472877) (lf 15101304993) (lf 3211625))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 1876141) (lf 113263389532298) (lf 62129454063665)) (node (node (lf 97317584773261) (lf 12214640694) (lf 97317584773261) (lf 97317584773261)) (lf 106114751766673) (lf 102158438020455122562727954) (lf 876603)) (node (node (lf 6715326495144419672198) (lf 15033172058) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 9150593986187708924056) (lf 3506487)) (node (lf 1302559) (lf 106115288670369) (lf 1908965) (lf 3252619))) (node (node (node (lf 11476770955) (lf 133051511095326) (lf 11476770955) (lf 11476770955)) (lf 7046832169) (lf 14832738445) (lf 134706483716307)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 133603213615283) (lf 14832836821) (lf 139104060407996)) (node (node (lf 101715094446217) (lf 138553498501216) (lf 101715094446217) (lf 101715094446217)) (lf 4094124083) (lf 68725987057741) (lf 3162443)) (node (lf 35736342749213) (lf 1876169) (lf 127558852591782) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 53331750412365) (lf 139104664576213)) (node (node (lf 117110136283283) (lf 136352327729216) (lf 117110136283283) (lf 117110136283283)) (lf 12685058227) (lf 14564384919) (lf 3244303)) (node (node (lf 32437673615371) (lf 136355548954736) (lf 32437673615371) (lf 32437673615371)) (lf 35738221977629) (lf 1843415) (lf 3244381)) (node (lf 53330676293657) (lf 127007083520135) (lf 1925227) (lf 100065759117336)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 8265006124671624741008) (lf 15638143177) (lf 139104127639725)) (node (node (lf 7600842271574581174406) (lf 15704899690) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1450033) (lf 123709085524113) (lf 136905574121656)) (node (node (lf 118207768879251) (lf 133054732320846) (lf 118207768879251) (lf 118207768879251)) (lf 101167352135846) (lf 123709622509721) (lf 3326245)) (node (lf 121506572230805) (lf 7084401006900703232156) (lf 1013430876934635680) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 100066161770526) (lf 110511187370119) (lf 110511187370119)) (lf 56628540137479) (lf 7315497035) (lf 1657386792259289136)) (node (node (lf 114910844690577) (lf 131953610063926) (lf 114910844690577) (lf 114910844690577)) (lf 1080969475564880044) (lf 117661972979858) (lf 8389566525)) (node (node (lf 7896026205551489900678) (lf 15704342618) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719513) (lf 6241869851) (lf 3375425)) (node (lf 1288047087694561294) (lf 106115221553312) (lf 57731273252903) (lf 3506553))) (node (node (node (lf 13624270987) (lf 1425571) (lf 13624270987) (lf 13624270987)) (lf 129204361732267) (lf 43435743043599) (lf 134156727894226)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 14832803989) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 16242221170) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648923) (lf 139103322218709) (lf 3457359)) (node (lf 53328528793625) (lf 125358554317000) (lf 62129454243913) (lf 9664413712))) (node (node (node (lf 43432789794823) (lf 16107462768) (lf 43432789794823) (lf 43432789794823)) (lf 11611234445) (lf 53331750412305) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 737347) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622741) (lf 972895731106496662) (lf 3490073)) (node (node (lf 87421711769739) (lf 138555109113976) (lf 87421711769739) (lf 87421711769739)) (lf 106115557187765) (lf 1761439) (lf 3473761)) (node (lf 88521357598865) (lf 1035941177416278150) (lf 130307900334251) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22322d8c5b10c29 0x11824c0c7d1054e 0x10641ef498388fa 0x261e4c0863e930b) (w 0x1c2a4c4c7c70f19 0x263639f898b8f8e 0x17744aa498f8376 0x26341d64991929a)) (q (w 0x2544289880e9327 0x5e40dd499592ee 0x216446f81e5132f 0x1bcc3a34999928a) (w 0x1e3c3de870c8e8f 0xebc37887449337 0x5a41b3499d8e22 0x26863de87ba933f))) (q (q (w 0x269634889a38e82 0x1ef43d249a7875e 0x16942e949a98f76 0x26b629183de9357) (w 0x1df24d7c98b0f71 0x26ce3dd89b18f7a 0x26de34989b58b1e 0x1dea4dcc5dd0d1d)) (q (w 0x1f1c3dc49bb9316 0x26fe4c487b8937b 0x27062ee89b90b82 0x8bc3a787790e39) (w 0x1bbc3c849c387a2 0x26f64de8730938b 0x10e24e3c7c70f45 0x123c1ef49c987a6)))) (q (q (q (w 0x1bcc389448b8916 0x1bce3db879a891f 0x1e6e11786150e32 0xf4430a86f30e99) (w 0x272e134829c8de7 0xc8a4e6c2dd0641 0x18124e7c127048a 0xdc441449d18cae)) (q (w 0x9a442049d38756 0x40c19049d5907a 0x1ad435b88ce93af 0x276e0bc81bc93b3) (w 0x1f824c3c5dd130d 0x18fa4eec1e503c2 0x1e8c1d7858f0d1a 0x52346c73f0ef6))) (q (q (w 0x1ca24efc22b05c2 0xcac18747298f86 0x278e180868893c3 0x18e44f2c9c70f19) (w 0x1a544d4863a93cf 0xa6402f860893d3 0x97c157861b13d7 0x27be1b7899e93db)) (q (w 0x27c60ef8109037d 0x1b4a4f9c2f505c5 0x19224fac27d0502 0x179432549f78c2e) (w 0x27ee3db874c93f3 0x198a4fec2470ba9 0x26340df49ff8ce2 0xe0c4704a01875a))))) (q (q (q (q (w 0xd1411d4a0391f2 0xe641c788c6940b 0xe3c1b34a039406 0x28264388014940f) (w 0x1d14505c7830f01 0x1d7a507c58d141b 0x1e0c3b04a118f52 0x1bb637687329427)) (q (w 0x6e4399c9bb0b19 0x1dd63e38774942b 0x1aac4704a178ef6 0xe3c4ab4a19919e) (w 0x21d400a4a1b91a2 0x233c0c1818510eb 0x283e50783ac943b 0x5250fc8870029))) (q (q (w 0x21dc00a486990d2 0x219e433801490ef 0xeec1df82830745 0x158c2af83de9443) (w 0x289614383bc9447 0x26b2513c3970dae 0x91c14b49ad8a32 0x63c007818c9453)) (q (w 0x63e3e38730831b 0x1cfa515c9a30d25 0x28be1898a2d831e 0xc4c518c6f10e6d) (w 0x16ec3684a338e22 0x1ef43b54a358b72 0x13ac51cc70d146f 0x28f63e387689477)))) (q (q (q (w 0x1bb43864a3f8f72 0x1c4451883149483 0x291607081409487 0x1d72431c8630029) (w 0x11942758a47946e 0x292e15583bc9493 0xcac4994a4d872e 0xc92527c8e71162)) (q (w 0x28f43bd4a51848e 0x2956378871094a7 0x255252bc5250d41 0x296645a88eb0656) (w 0x1bc637887810b19 0xe144b188871409 0xaac11d4a5b8702 0x297e51d81b894bb))) (q (q (w 0x1c6c16686e50e55 0x24a4438823a8dcb 0x21c63a583d08e57 0x2986114822b06c9) (w 0x298e2dc85bb0da5 0x8ea530ca61140a 0x2984443c963110e 0x1bac38f4a65868a)) (q (w 0x16c14e46eb845e 0x39c18b80150e3f 0x299e12d836906ca 0xd92534c6710d41) (w 0x29ae1c083b904f6 0x16d4536c5bb0cc1 0xd9c030836494df 0x29ce50683ac94e3)))))) (q (q (q (q (q (w 0x29d6113822b0649 0x29de0c4818710e9 0x182253cc269052d 0xacc1dc4a7b84d2) (w 0x29fe338866094fb 0x181a540c7b90d25 0x1f1c3ad4a838b4a 0x1194543c77b150b)) (q (w 0x2a2e338869c9513 0x1db2546ca110e1d 0xae41de4a8f938a 0x8ac18f4a91872e) (w 0xbdc18f4a93844e 0x2a5e51d81be952b 0x276446c86b9127d 0x20f454b889293b3))) (q (q (w 0x2a6e3de875c9533 0x2a4c1238a9514b9 0x2a4e12385d694bb 0x20e254ac2470539) (w 0x237254ec37306e2 0x6fa54fc83506e2 0x1c7c1b44aa1933a 0x217c00a471f84ce)) (q (w 0x29d653a80149547 0x36c26f819f0201 0x239c52488e4954b 0x21be43780149493) (w 0x24da553c2f90201 0x197a554c82b02e2 0xa62555c5b50b76 0xe740d94aad84ce)))) (q (q (q (w 0x89c1274aaf8ad6 0x192c20d85f2849f 0xb3c1b24ab18c9a 0x16ec34f4ab386fe) (w 0x107c3274ab58b6e 0x1bbc3d34ab78832 0x18c30485aa9573 0x224c28388a49577)) (q (w 0x255c2a98936957b 0xa2c30445539056 0x11443184abf84fa 0xf642554ac18b72) (w 0x8d41a84ac387aa 0x2b1e11a834e958b 0x1642564c2c706c9 0x16e431745919366))) (q (q (w 0xbd417e83668c5f 0x2b363e186da9597 0x2b3e11780070e2a 0x1a4a568c5db0d21) (w 0x136c0804ad38a26 0x2b56210804689b7 0x1b6e36e86db000d 0x1b7637a87310621)) (q (w 0x1bd618989bd0d29 0xa7414d827b04e5 0x2b661b783aa95af 0x2b5c11382290539) (w 0xca4195881295af 0x2224195888c95b7 0x2b7e24683de95bb 0x2b4a570c32d0d25))))) (q (q (q (q (w 0x144c2c88ad3865a 0x8b42da85a88b23 0x1cd637787348b53 0x2b8e03080630c19) (w 0x192c326841b094d 0x17402f860c95cb 0x2ba630b860695cf 0x1d0a4e3c9c70eb5)) (q (w 0x19a436846ef8dde 0x2bb6134829895d7 0x1b52377c6ef0f4d 0x1b423d3c66906de) (w 0x28b41884aef8c2e 0xc143684af18756 0xa1c14c4af38dae 0xa0c14c4af58502))) (q (q (w 0x1cd43c84af784fa 0x1e461c986d48e6b 0x183c57cc6690da5 0x2bf62f3864895f7) (w 0x1d5a57fc4dd0dad 0xe1436a47578f86 0x2c0e14f863c9603 0x23da582c9811141)) (q (w 0xfc42e94b07865a 0x2c2e3de878e9613 0xf7a1bac3751041 0x8d41624b0d89ae) (w 0x2c462f98648961f 0xf7a589c283073d 0x13441ef4b158a5a 0x1a8c1808686962f)))) (q (q (q (w 0x14343494b198d3a 0x2c762f8869c9637 0x289258fc6690d21 0xc92590cac10516) (w 0x1fcc00a4b23849e 0xefc17e83bc8fe7 0x2c9e3d2863e964b 0xf440038acd0e95)) (q (w 0x1b341828688959b 0xe141c185749653 0x2cb61a883ba9657 0x2c62597c49d07bd) (w 0x1982598c69d0b76 0xb741924b338b42 0x2cde16e836c966b 0x2ce61df82830775))) (q (q (w 0x1fd259dc4d90da1 0x169a59ec8890652 0x104c1fe45a78b6a 0x29ce539858a967f) (w 0x15c62b883d90ae5 0x22522b9c4850b1d 0x2d0e4458b418d72 0x1e0c3d54b458312)) (q (w 0xbf4131823a968f 0xb741b3836d0642 0x2d2e26e865e9693 0xeba5a6c5090b15) (w 0x2b741888a2d945a 0x2d3e444888d114a 0x8ba5a8c6d5114d 0x1ad44a046e58dca))))))) (q (q (q (q (q (q (w 0x6ec51c84e896a7 0x2d5e4dd858a96ab 0x42c0dd4b598376 0x2d7616e866696b7) (w 0x2b325afc2d10641 0x197a5b0c429085a 0x29040df4b638b4a 0xdec1d54b658622)) (q (w 0x28ae51583aa96cf 0x2da62ed86690d1d 0x193a5b5c5d30cbe 0x294c2c74b6d8bca) (w 0xeea5b8c4eb16df 0x27ec3b24b738412 0x2b324fdc48707a2 0xf7a5bac4b5095e))) (q (q (w 0x2c525bbc52f0a52 0x125c5974b158a4e 0xbec1828364965f 0x2dee4dd858e96f3) (w 0x2df603d847f037a 0x1a525bfc16f0375 0x26d62ee8513136a 0x19825c0cb470f01)) (q (w 0xcbc1174b8385ba 0xeb41d582a50542 0x2e1e3558894970b 0x1a8c5c4c61f0d11) (w 0xbec12683170476 0x12fc2ea865f0cce 0xff459f83d5082a 0x17d259fc5a50c0e)))) (q (q (q (w 0x19cc11d8b8b8c36 0x1a845c54b8d8cf6 0x133c16983170476 0xf7c5c6865f0cc2) (w 0x2e3e35c888a9717 0x217c25f84fb1692 0x8ea5a4c8951136 0x197c33382fb1712)) (q (w 0x2e2c1ea85e91692 0x217c2e985d9049a 0x229a5a4c5a51136 0x2e2e33b8b898d56) (w 0x13e41f9865f07be 0x18c44a8b49167e 0x183430384350866 0x3c2d2889b10be))) (q (q (w 0x9b433d82e2967f 0x169459f865f0cce 0x1fd259fc00f10be 0x40c08484ff0a32) (w 0xb1c39b83109693 0x136437f86630f06 0x144c19684ff028e 0x20f45a487f5026e)) (q (w 0xb1c3314b919112 0xaf433d8b4f1727 0x186c327823b053e 0x217c23a847d1142) (w 0x18c25a7c68b1136 0x2afc15e823b0726 0x8ea5cac3bb077e 0x17fc33d806700d6))))) (q (q (q (q (w 0x138a5cbc6670cc6 0x19dc13683690d9e 0x1aac35c88a71116 0x2e4428c84ff0296) (w 0x2cfc1ff803b001e 0x1f445ca888c8297 0x52c0e881e303ca 0x226c42f883d0b06)) (q (w 0x52e44b889507b2 0x7443e386fb028d 0x20c27581cf0ed2 0x4f4022832d021e) (w 0xec444800f0fea 0x73a022c57f1126 0x118237dc08303fe 0x2d3a5c8c58f150e))) (q (q (w 0x1f4437d85f30206 0x2af444d8b9108fe 0x15fc44983e90d16 0x28c43b74b4f913a) (w 0xb1c2758a318622 0x2e545cb810315ba 0x226c42f80830df6 0x15fc449888907b2)) (q (w 0x2d3c0e88047172f 0x224c55e83e9008a 0x227444b814b0afe 0x1163458891167e) (w 0x2c405a826500cd 0x137c07e859f0476 0x2c6294821502c2 0x1db40e0854309d9)))) (q (q (q (w 0x2d3e3af87a90e1e 0x2c43e8807b08ce 0x224c08b83e90092 0x15ec2bb883d0282) (w 0x3c44d885f008a 0x22544488b3f113a 0x2afc51240459112 0xbd43314a05940a)) (q (w 0x2896502834f0602 0x217c022804902b2 0x206a022c68b1136 0x1dec034858b0aa2) (w 0x1ec3e380670fa2 0xc445b2873100f2 0x197c33185ff058e 0x225c28084d903be))) (q (q (w 0x566084857709fe 0x1cc618886691725 0x1e0c3dc87370d26 0x13ac3b4876f0f8e) (w 0x56444983e90a1a 0x3c41e81370212 0x1fd41968b3f113a 0x2dc03341599112)) (q (w 0x73c3e8864f0bfe 0x11d423f88a10cbe 0x260c33485db00f2 0x2b4c34a846708c2) (w 0x1f1c3de87b90eba 0x43c27587690ed6 0x4f444b83e90a1a 0x5642bf857b1126)))))) (q (q (q (q (q (w 0x227400787f5065a 0x66205bc889167e 0x1c2c1b787c70e0e 0x17fc17181bb06d2) (w 0x197c33181710aa2 0x3ec07e84e11036 0x206a077c85f01de 0x7440ec816701f6)) (q (w 0xb1c1b3888a8e0f 0xeac188836f06ae 0x1f1c3c1873f0e6e 0x5c40dd870b0e22) (w 0x223456e8b939036 0x3bc0b38213040e 0x1292077c8890e0e 0x129606080c30c8a))) (q (q (w 0x1e433182c716c9 0x1a40d684a509ba 0x22340f28b9307b2 0xc9c0a6814f140a) (w 0x3c44d885f01de 0x6fa077c8971112 0x11fc0f18463151a 0x13fc07787d100f6)) (q (w 0x15dc5a48519112e 0x6ea0a6c8891122 0x5c40eb8461151a 0x22342cf881b08ea) (w 0x57c50284df01f6 0x14a444d885f02ca 0x6fc546846696cb 0x74410a87d100f6)))) (q (q (q (w 0x50408b83e916ca 0x20f40a688930b06 0x11444e8889001e 0x2cfc1ff8895016e) (w 0x3ec0ae414d9122 0x7bc446881b140a 0x11fc5c881d103f2 0x226c42f86fb0fa2)) (q (w 0x162a5b2c57b112e 0x153c40d888d03e2 0x31c4538069057a 0x22843e88617094a) (w 0x11844c1847508fe 0x1f1c3de877b0eba 0x73427587690ed6 0x2af45b28103038e))) (q (q (w 0x15ec449889707d2 0x11405b814d0afe 0x2cfc44e83ff07b2 0x11634588951122) (w 0x2b4a05bc2c70621 0x1e0c3dc87370e62 0x13ac3b4876f0f8e 0x225c1f4850d021e)) (q (w 0xcb42bf857b1126 0x2cfc44e87f502b2 0x54c0a5414d9112 0x146427f85770afe) (w 0xffc4488895029a 0x14f450a414b967e 0x1ec23f81e30a8a 0x2d240a580ef0fa2))))) (q (q (q (q (w 0x146441e889709fe 0x114444857f0aee 0x2cfc1ff8895029a 0x289405840ef9122) (w 0x193c45040b1842a 0x11a0a5c4750902 0x2c644d885f0162 0x6ec0acca410621)) (q (w 0x5c40eb82c7039b 0x1384446881b0cc6 0x57c1938a0501f6 0x1cc644d885f02ca) (w 0x1aac50ac617114d 0x2b7403d8aa1160a 0x85410b87d1111a 0x14a4058873103a2))) (q (q (w 0x20f42c18141022e 0x534444868b001e 0x3bc44983ff112a 0x2e5a058cb3f1122) (w 0x11c0ff86fb02a6 0xfa41ff8895029a 0x2cfc44e88911126 0x2c42bd8897157a)) (q (w 0x22320a9c68b01de 0x7c445080c7057a 0x16242c585dd08ea 0x15443bd87930b82) (w 0x206c3e387830b42 0x1a43b4876f0c1a 0x40c25284eb00ae 0xfa40ff86fb0106)))) (q (q (q (w 0x20e2bd88971122 0x103c2c780a508c9 0x1ef43aa877b0eba 0x17043c6878f0f8e) (w 0x17843bc87890b46 0x4640038b610dce 0x29623f83e90226 0x16241cc854f114d)) (q (w 0x206c3bd8a050776 0x7e40f787c7111a 0x13ac5b8876903a2 0x20c3e8847f014a) (w 0x15ec44b8abd02a6 0x3bc44983e90162 0x223c3458045029a 0x226c44c885f10ba))) (q (q (w 0x130c1ec85f70ca2 0x224444e88890096 0x11644a8b3f07fe 0xbd4041c61b0475) (w 0xc42052c6a1163a 0x17042ed869f064e 0x1dbc3c187370f26 0xb1c44480b189d6)) (q (w 0x14ac08787f481df 0x145c44983e901de 0x198c2d080a50a02 0x226c42f86730cbe) (w 0x2282077c89d1112 0x26c42c54113942a 0x11445241198ed6 0x11659f889101de)))))))) (q (q (q (q (q (q (q (w 0x2a6423a807908e5 0x15f4449858116e2 0x2d6a0a6c579112e 0x163c0b88785091e) (w 0x11cc03484751036 0x15f4449808700ce 0x15e444b81df112a 0x13a2033c581107a)) (q (w 0x1c4c3b481bb0a86 0x1e143bd87490f8e 0x44a207c11702a7 0x103c2c585730a9e) (w 0x1fd40ef80670fa2 0x17fc05285010a56 0x217c339865f0cc6 0x15e444b88951136))) (q (q (w 0x15f44498581107a 0x12544da88a080cf 0x77c043847308ea 0x160441e8579112e) (w 0x13a451c89f0894b 0x120c2398b7500f2 0x163a294c11708ea 0x1f4429486fb881e)) (q (w 0x5341f383ed094a 0x2174447832d03be 0x225c44a804b1132 0x160441e81170af2) (w 0x18e2252c57d1126 0x22843c085dd168e 0x11cc23a84950b1e 0x15e444b889d010e)))) (q (q (q (w 0x13a451c81be8a53 0x11cc5ba80790e63 0x1f4437d84750906 0x5341f383ed0a52) (w 0x183c44c885d111e 0x225c44a889d0096 0x160441e81170af2 0x572025c57d1126)) (q (w 0xefc07d8473017a 0x223440d8087140a 0x78c0f281d90fa2 0x12943fa804b03a2) (w 0x217c03388a5157a 0x20f42be889d1136 0x5042bc88970b02 0x1142be85810802))) (q (q (w 0x11659f8889001e 0x14ac3fa81df0df5 0x19cc33180a50a02 0x6ea025c89b10be) (w 0xe64590406796f6 0x206c24a8a050776 0x7940ec87d1111a 0x1fd403381d103c6)) (q (w 0x12c4528abd094a 0x225444e889b10be 0x20f408b8579112e 0x11d42be88930b02) (w 0x22242be840108e6 0x11402d8169167e 0x145c05286628097 0x11f431c40878ce6))))) (q (q (q (q (w 0x185c45085dd029b 0x1f1c3d186ab114e 0x2e521f3c60f0e16 0x1f4444687f5140a) (w 0x7440f181e503be 0x21c45283e70376 0x20f444a88971692 0x226c42f857f0aee)) (q (w 0xf9e448889d07b2 0x14ac3fa810f0161 0x198c16380a50a02 0x227444d885f0ce6) (w 0x28ec0dd40b19112 0x160a241c11707db 0x20f224ac585036e 0x44a24ac495168a))) (q (q (w 0x1e4c2e086ab0bba 0x167c2af8b888227 0x12d45b0846108ea 0x1fc0e885010a16) (w 0x7040dd84eb09da 0x1e0c38887610ede 0x225441e81170226 0x229424a88970af6)) (q (w 0xf9c44983e90162 0x130c44c885d111e 0x18342d081691112 0x22441ff804500c2) (w 0x11659f889d0096 0x12e3398b63010d 0x163a043c26d166d 0xb745c740b188f6)))) (q (q (q (w 0x206a24ac66307cf 0x168c2e044a583b2 0x21c5a145298f12 0xe641dd46fb808a) (w 0x198c16e8b428e23 0x1dae55f823a8eab 0x26c633183650cf6 0x217c44a8b8f05ba)) (q (w 0x11437d80611136 0x1bee5c5865e808b 0x28962fe8a15912a 0x17fc1b64045808a) (w 0x28ee5a189df0cce 0x19dc54ccb87114d 0x28ec0738663160b 0x11642f8045002a))) (q (q (w 0x206a51dc3ff09fd 0x15444538b3f871e 0x153c5a88b438a9e 0x2224207858b168b) (w 0x20f40ef8b8f05ba 0x3ba5a3c581112a 0x1fd45a388910eaa 0x2c5429584d7112e)) (q (w 0x198c44980a50a02 0x226c42f86730096 0x17fc4d8404b87b2 0x226c42f8b5d05ba) (w 0x2d12052c895171e 0x103c2c540ef8a92 0x1d561c18b72881f 0x1fd4446881b140a)))))) (q (q (q (q (q (w 0x7440ef81e503b2 0x222c5c580ef081e 0x2af405288891682 0x224c44a883d112e) (w 0x217c2be85810af2 0x2e0431c49b19136 0x3bc2ee847d0b16 0x229c30b86771142)) (q (w 0x1c1a5a0c60f0d56 0x223428c803d140a 0x78c0f287f50fa2 0x226c42f81d103be) (w 0x15dc44b857f107a 0x1ae45a0888a8a33 0x11f404188a08e0f 0x3bc16b858d0107))) (q (q (w 0x58a502c89b10be 0x281417189f301fa 0x168408987830f02 0xac5c5865f0cc6) (w 0x1fd409484ff07c2 0x146438385010a26 0x15dc44a8897014a 0x2244022800b10be)) (q (w 0x1d463a883d08a33 0x1622052c0a51111 0x44c3c187810106 0xb5c1f4889b10be) (w 0x572041cb8b01de 0x40c3e887f5007a 0x223427581f903ee 0x7443c183bb0ede)))) (q (q (q (w 0xbe417b87070226 0x168404182e313e6 0x22545c5865f0cc6 0x224c1f4800b10be) (w 0x162a041c30b1122 0x20c05244a5894a 0x198a041c8a5157a 0x22545c782dd1716)) (q (w 0x44c2d086fa814b 0xa342b080768227 0x85401e80c30b3e 0x11d403c807b0fa2) (w 0x1fd45b0846108ce 0x1404285850d096a 0x1d843b784eb09da 0x222408b81130f06))) (q (q (w 0x15ec44a883d014a 0x224c1f48083112e 0x22944d888910a32 0x226442e888f0096) (w 0x5c00484c307b2 0x5e512889d008a 0x2e342e980370ba9 0x11400b85a50cbe)) (q (w 0x1a5200bc89b10be 0x22842ee85c1137e 0x279c2e04045913a 0x20e320869c8097) (w 0x29608781f716e1 0x44e2ee847d0095 0x277a28cc7830edd 0x26a431c46fb84da))))) (q (q (q (q (w 0x227445085dd1372 0x1e143a38b668e0f 0x1ce63a487388ec3 0x1c1a3b7c3430d41) (w 0x1622383c8a108fa 0xeea4d8c6391702 0xd419149e7842e 0x10042394a05806e)) (q (w 0x18745c44a258afa 0x5e44d801707be 0xc7c1908033049d 0x2d1616e88889683) (w 0x6ea00bc0171129 0x1f0c3a54b47822e 0x2a623a5c3d10f0e 0xef44464b498c3a))) (q (q (w 0x1eca5a8c1d103ca 0xf44337874f0ef2 0x222c1c4823a96cb 0x229c30f86d50d72) (w 0x134c26888950d56 0x226c42f8b4907be 0x17742e04017802e 0x167c10a87d09693)) (q (w 0x15e444884750296 0x52e31c863b053e 0xc825bdca3709d1 0xd41924b8d81ca) (w 0xb4c3304b938bb2 0x241fe4b958cea 0x1d341e84b97886e 0x175401b83fc8e9b)))) (q (q (q (w 0x17625cdc5d31733 0x17d42e94b9d87f2 0x2e861828366973f 0x1b425d1c5e50d39) (w 0x4240334ba58ce2 0x14940ec81710fea 0x15ac58e881b0a02 0x1aac4538671174a)) (q (w 0x19c424a4ba79136 0x2e9c44486ab114e 0x20f4448889508fa 0x15dc2bf857d112e) (w 0x228444d83df002e 0x177c3bc8528892b 0x740038b750dce 0x139c275842d096a))) (q (q (w 0x1d6c3b4898308ca 0x1dec3c187c70f26 0x11f41f485890f02 0x19d41698662885b) (w 0x13ac08587f48a53 0x13ac52985888bbf 0x2402e8a24974f 0xd74216826f1122)) (q (w 0x14043048895112e 0x11242278563157e 0x1b4c3318b1d0a92 0x2e1c4538671174a) (w 0x217444784951126 0x17dc328889910be 0xf7c21e889d002e 0xf42216c8a11136))))))) (q (q (q (q (q (q (w 0x1de41f284958e9e 0x8bc2d0871d0b82 0x19ac33682550cbe 0x26e434a863f0cd2) (w 0x1e0c3df87930f56 0x26c42c486130f02 0x197a1f2c47d0bba 0x1a22309c6690b42)) (q (w 0x19ae32f866705f6 0x2c9a336c53d1305 0x18543de8b2784ee 0x1a3c38387990f76) (w 0x197c3c386690f86 0x217444785a10b46 0x17742fb86511132 0x1856450847d113a))) (q (q (w 0x1dec2c485490da1 0x27043c686690f8e 0x11f444e85dd0b82 0x152457547879142) (w 0x1dec3dc85891372 0xfa430a87868f33 0x9dc3794aeb9122 0x18fc288850f0de7)) (q (w 0x223c3d187990c72 0x1e6645385dd1132 0x19a42c489b30d1d 0x2e1e36b86d30a92) (w 0x2cd45d4cadd0755 0x6ec3c181030e8a 0x16240b881d90f02 0xe145a1881b111a)))) (q (q (q (w 0x8f45c3836f071e 0x229c2ee86150b86 0x1ae4445878d0e16 0x17dc23e87990f8e) (w 0x182230ac8a1113a 0x47c00a843304da 0x17041f084ff0252 0x1d3c3bc87890b46)) (q (w 0x144428787f507a2 0x222c30a85010a26 0x217c42e888f0d72 0x1e342ee86511132) (w 0x228423e87990f8e 0x1aac2fb889d087a 0x225c41e8891112a 0x22942bb857f0afa))) (q (q (w 0x198c1ae86d28867 0x15242b584a48c2b 0xe3c5a184a4970f 0x1ef43be8b870dae) (w 0x1854334868f0f76 0x10c441e8609171e 0x229c57585dd0b02 0x10f444e8abd0d56)) (q (w 0x10cc44988a51142 0x181c1ae888a894b 0x27042d086b90cce 0x22340eb8b848c2b) (w 0x222c1c783851036 0x1e343e3873f0d72 0x1c743c485a30b82 0x140c1e8874f0ef2))))) (q (q (q (q (w 0x19a41b786150a16 0x229c51186d10dae 0x224441e83e90d56 0x129444b85790af6) (w 0x194444c885d111e 0x22942ee843d0bee 0x10cc449889d1142 0x5c44d83df085a)) (q (w 0x126c32643d1912a 0x112417b876a885b 0x19c45d286630da6 0x118c543858c8867) (w 0x129623f81e300f6 0x2e2230ac3431399 0xf7c00b885f0866 0x2cfc44544339136))) (q (q (w 0x118a3a7c17902e2 0x1dec3af858d0a7a 0x1c2c38787c70f52 0x229c36b874f037a) (w 0x20f40f1807b0d56 0x12bc5b0470b8afe 0x139c2f08021096a 0x1da42e085c908c2)) (q (w 0x1e0c3e387930eb6 0x16245d387810ef6 0x275c56e402187d2 0x7e45158b71064e) (w 0x19a432c836f111a 0x206c36886d70732 0x842a78551114e 0x1c2c4498abd07d2)))) (q (q (q (w 0x181444b87d10b42 0x2cbc227849b1122 0x2c4423a8489088e 0x21744478433114a) (w 0xf7c44e80171132 0x6f21e8c3d11136 0x10ce3af87a90e1e 0x163a2f0c07b08ca)) (q (w 0xf4444a470b9512 0x223415e87d087a3 0x2e3a3adc1e503c6 0x1b4c17b823b071a) (w 0x226c42f86ab114e 0xf443398663002e 0x1da608b83108ebf 0x22323afc75f1129))) (q (q (w 0x18444d8476b9752 0x1d863b0858a8c23 0x181c3028065086d 0x22745a488a08f1b) (w 0xf9423e86108f77 0x1b144e043e58bba 0xf961f483e50226 0x260c308ca9b0f1d)) (q (w 0x1b42362c8a10f76 0x1f1e33b878f8abe 0x1e3e44a878f1711 0x22841f28787114d) (w 0x168444c885d111e 0xf9644e83e90cbe 0x15242a786d1114d 0x226442e888f0042)))))) (q (q (q (q (q (w 0x2c4423a88950f0f 0x1e3c44b8abd07ca 0x229444e889b1122 0xf9632f85a11126) (w 0x76420783e71111 0x1b442a485691036 0x225c55e86ab114e 0x16042bc8895107a)) (q (w 0xf443af866307ca 0xf445828893002e 0xf8408184fe87cb 0x1e4c38987bb0376) (w 0x1e043c287830e92 0x135c40d81d90b1a 0x1b442b4874f0a92 0x11f435588a70da6))) (q (q (w 0x1d6c55843e79142 0xb743b5440f9136 0x1d1435c888b070a 0x15242c687810f06) (w 0x229c36986d106de 0x2c4423a840f0d56 0x229444d866307ce 0x1e342d08b8b107a)) (q (w 0x15f444b8891112a 0x1d7c1f285770afe 0xf4600b83d107b2 0xf960c0838306cd) (w 0x1b421f3c5db0c95 0x1c4e54c840f9446 0x9ba3adc3e91305 0x2e223afc35d04fa)))) (q (q (q (w 0x169450a476b8dae 0x1d7c3b5478187a2 0x217c541866700ca 0x1e041ef88950892) (w 0x5c2d286051136 0x179432443d187a2 0x1dae11e85c28ebf 0x28aa3c0ca3f09cd)) (q (w 0x1ec0de478f866a 0xc84019831e90bf 0x2856031843693af 0x2a9a543c3410d41) (w 0x8b42d34a8981ba 0x936113824c8b4f 0x1a1a342c5bb0d09 0x8b42d546878b76))) (q (q (w 0xb9611582e48b57 0x9ca137c22904dd 0x8a413842738452 0x946113825084e3) (w 0xb8a341c5bb0d05 0x16ec4f142e38456 0x1a262dd868893c7 0x17ba316c5b90c59)) (q (w 0x16dc2f645ef8b6e 0x2a6e2db85f08bdb 0x18c22fac5b70be9 0x16e431546318b72) (w 0x17ce2db85f28c57 0x2ca24f9c22b13e5 0x16bc2f14aa789ba 0x19be2d9866e8bc7))))) (q (q (q (q (w 0x10ba1f7c3c107dd 0x88c166442f8786 0x9061108240859b 0x90a25bc3c5096d) (w 0x8942d142218442 0x90e0398aae844b 0x29722d1ca5b14c9 0x8b455d4a5b8762)) (q (w 0x29961e28b7494bb 0x292533c23114cd 0x3411d40a58a12 0x862838020801b) (w 0x1a373c6e7000d 0x1b7c00346e98dd2 0x1b8637080068dbf 0x8ba003c6e3000d))) (q (q (w 0x1c5c11746e38e2a 0x1c5e38c822e8e2b 0x8ba38cc71b045d 0x1ef437e422f8e3a) (w 0x1be63d486f88dfb 0x1c0237fc7830dfd 0x1d2438447018e92 0x1c6e3e187208e13)) (q (w 0x1c5236fc7c50dbd 0x1edc37047158f8a 0x1c5e3db87168dc3 0x1a38ec7b70e99) (w 0x1e8438c40078f42 0x1b9e3bc86e68e33 0x1c1224ac7790929 0x1cf439247058e7a)))) (q (q (q (w 0x1c9639e872e8e43 0x52374c73d0dd1 0x8cc00a4227844e 0x8b611680148467) (w 0x52114c2290029 0x8c400a422b8456 0x1cbe43680148463 0x5239ec83b0029)) (q (w 0x21fc00a47499102 0x1de640c80148e9b 0x523c1c8830029 0x1f3c00a47a190fa) (w 0x46008823a802b 0x892009c0130475 0x16aa112c5ad078e 0x16ec553423b8b6a))) (q (q (w 0x16b61c28a608b57 0x2df23d4c06114b9 0x16e400647b783c6 0x1f0e54785c08f7b) (w 0x1c4a3e2c40f1711 0x5c44d83df09a6 0x226c3e2471387a2 0x140c24a47c5802e)) (q (w 0x18d40a547cf8a16 0x1e943fa83ad08c2 0x2c2c28687471426 0x1eec4e087950f26) (w 0x224c2bc889107d2 0x227445085dd0aee 0x18d63c089b88297 0x1f3c0a587890449))))))))) (q (q (q (q (q (q (q (q (w 0x22842f686350a02 0x22441f4888f1132 0x22742bb88930af2 0x22340eb8b11114a) (w 0xdbc1c783851036 0x222c45383670ce2 0x111c22486b90d56 0x19a432b8605084e)) (q (w 0x17dc328889b0f8a 0x225421e84ad002e 0x3ac074857b107a 0xf4438983d9097e) (w 0xfec25f414b8aee 0x4a2f6c0eb0456 0x278c18086d704fa 0x176412683210d32))) (q (q (w 0x39407583fd0cc2 0xf6422484bf0016 0x15dc2bc8b9b086e 0x1694541860500ca) (w 0x226c00b83d10296 0x18d618c89f28297 0x8aa389c03107fd 0xeaa3c0c011001a)) (q (w 0x115432647c586e2 0x227c35a88949033 0xcd41d7414b8296 0x21b63118b109077) (w 0x62a43ec06104e1 0xd9a43fc36700c2 0x9f413848818316 0x18f2441c36d06ce)))) (q (q (q (w 0x1cb24e0c3ad0dde 0x28fc2744a5d8dce 0x268434a4a3f8d26 0x2a9e39c831094c3) (w 0x2d2a557c171168d 0x134c3334abb89a2 0xa2c3164aeb8cc2 0x6041b34b058daa)) (q (w 0x2cfe02b81ac9653 0x8b25a5c6731745 0xef25b0c131025a 0x2ae431e4b75872a) (w 0x2e1607284be96fb 0xc8a5c3c0eb097d 0x268c34a4b898496 0x192414f85db075e))) (q (q (w 0x1ba43b349a38c9a 0x4c0068aa29717 0x12b43314b8f8022 0x2eae1a983209753) (w 0x1ec240843308c5 0x2eb60b88b5a8867 0x10ca599c2c71665 0x4b41904baf83b6)) (q (w 0x173418f4bb185be 0x227a5dac69f1767 0x14345bd4bb78d6a 0xe1436b4b7b8e1a) (w 0x2eee1fd8aa29773 0x2d2a5dec10b16a9 0x43c51f4b4b8a4e 0x228c3588894947f))))) (q (q (q (q (w 0x2e3a5e0c14b177f 0x11825e1c89b068e 0x2c0a4e3c639138e 0xe1436b83bd0c1e) (w 0x6e651c81b89607 0x18c25e2c1bb1079 0x2f263068bc78502 0xee25e5cb9f1139)) (q (w 0x206a5e6c29f064e 0x42c5bd4bcf82e2 0x2f4608784e896f7 0x28fa5e9c02f044d) (w 0x76c3984a3f865a 0x1e325eac50d0216 0x1e9c3494bd78c2e 0x1d1c5ecc7b90756))) (q (q (w 0x178a5edc771147a 0x297a2f1c7150f2e 0x2f2a3cbc3e900f6 0x297e44d83e107d2) (w 0xef2546ca8d10bd 0x1b425e5c2b90702 0x186c3254b05960a 0xebc377863e97bb)) (q (w 0x260441d87f497bf 0x744108820b111a 0x2f8618286d69077 0x2dca41dc20f1075) (w 0x36c07f4b73867e 0x18125f1c1b50362 0x11d43c34be58892 0x169432b889d1622)))) (q (q (q (w 0x5c452889b0b42 0x2f943c6478787a2 0x2e3e44d8b8e97cf 0x2e3a5f4c1f114e5) (w 0x113c5774beb8506 0x2fb62d286571622 0x2fbe2a48b430dad 0xfa444e85a514bd)) (q (w 0x2fc61e884ad09ce 0x16941368bbb173d 0x12f400b889b1506 0x19e45c74bbb87a2) (w 0x11241318aef17e7 0x2fd63c686050c0e 0x15ac1ef4bf7802e 0x2fee36b8bf98ad2))) (q (q (w 0x79440d888d0732 0x206a5fec89b03b2 0x226c0b8874f17f6 0xbbc12a879a97f7) (w 0x26c434a863f04ee 0x2cea3cdc9b90bba 0x7dc3fa4b3b89ae 0x30060fb83aa97ff)) (q (w 0x300e1f985e70ba5 0x2232602c2bd0779 0xfcc2e94c078732 0x302e2d28c029813) (w 0x1922606c345171d 0x192a607c4150822 0x2232608c64d0836 0x16943354c13875e)))))) (q (q (q (q (q (w 0x305e2d28604982b 0x306634a82ef0cdd 0x306e33b84b90cbd 0x198260ccc190d1d) (w 0x743744c1d8cf2 0x762328461009e 0x13ac06984b70ece 0x8341de40d389ce)) (q (w 0xeec1c98b8e983f 0x7440f8888d144e 0x1c743bb855c9843 0x1184027842e8abb) (w 0x30343fa404f88ca 0x7c40f58c21111a 0x40c0928bc4885f 0x18fc22286f28eef))) (q (q (w 0x162a222c5dd0c72 0x6c2379c3ab141a 0x743ac4bc580d2 0x19a4580401d809e) (w 0x308633486608eb3 0x308e2ec84150ba9 0xd9a612c38506d1 0x2faa366c6630d9a)) (q (w 0x2bbc36b8c110cf2 0x2fae23e88a10c2e 0x1a225f4c37117d1 0x27445774c27860a) (w 0x1f456649d18c2e 0x30ae010889c9853 0x16223c3c78717ed 0x28443be84610a7a)))) (q (q (q (w 0x30b6273876d146e 0x2fbc2d085a51855 0x217444788990f1a 0x2e3a5f7c89508ba) (w 0x30ae2d2866705ae 0xfa42ee86130095 0x2284615889d0e0e 0x2fbc30786170c3e)) (q (w 0x12e1e883d317d6 0x185c577865717e9 0x3ac60e80128c27 0xf543c684bf0c3e) (w 0x22742d28a5f07a6 0x228423e8c2d07d2 0x226c02584ad0c26 0x2af444988a508ba))) (q (q (w 0x1ac445186b91116 0x1ad444f86ab114e 0x11243c6404b912a 0x1b4a309c5a5182e) (w 0x6041b387078cb2 0xf542b7878d071e 0x185c3c38a5f87a6 0x1e1e44a858508ba)) (q (w 0x17fc44e83f70ba5 0xd9c2ed85dd0df6 0x1b3c0c089b106d2 0xf5452f856f0c1e) (w 0x1dec51e8bf107a6 0x1e1c450847d0b12 0x227c02585490b06 0x1ad444588a3114e))))) (q (q (q (q (w 0x225435c86b10d56 0x229422e8893157a 0x1c6c120404b8b0a 0xda417b82e48df7) (w 0xf3c60c471b86da 0x1bac3cf87b50b62 0x1a5413b825505de 0x2ae44d0863f1372)) (q (w 0x16244d8877f0efa 0x1ccc0dd42558bba 0x106420f89f685df 0x222419683108f0f) (w 0x1b1252fc2c705ba 0x9544d885fb0bf2 0x177423e885d1132 0x30622fcc8a1113a))) (q (q (w 0x12543d287b31342 0x9542a6854b088a 0x10a43a544458bba 0x177408989c7044a) (w 0x26941d5411388fa 0x223456e81d90853 0xdbc1c783851036 0x17ee36886d70cd2)) (q (w 0x1eec2d88b0b164d 0x19e416b86608d8b 0x1e3430f8b8f0e97 0x1dda3ddc3d30b4a) (w 0x6c22c3c53f0b0e 0x1f440c28069071e 0x74421781e31036 0x123c50585870b1a)))) (q (q (q (w 0x187c31c87ad0f56 0x229c35c888b0c1e 0x20f435a889f0d56 0xe345c74125824a) (w 0x1dde36b86790b0f 0x1b424d2c61715de 0x229c00b87778eee 0x17ec0928aa2938f)) (q (w 0x222c08f812b0252 0x1fd435588a70d72 0x1dac01c41258a26 0x118c3c48079044a) (w 0x1ac42a6853d092a 0x17ee4c48a850d6a 0x7940b285a31119 0xfc2fd858d03a2))) (q (q (w 0x222c355888f1132 0xd922fdc4050d72 0x2c9e5a180ef0cb6 0x1f4450181851789) (w 0x10bc0f181e51036 0x9b4593858d03a2 0x1eac50585fb1546 0x183c30f86390f46)) (q (w 0x1ac445186b91116 0x1ad444f86ab114e 0x195c3c6442f88fa 0x13fc25e842f0da2) (w 0x22741e9857f107a 0x229c35a889f0f76 0x222c35888a30d56 0x10be22e88950d72))))))) (q (q (q (q (q (q (w 0xf84089860f0eed 0x144c3fa8125085e 0x177422285010a1e 0x271c20287bb113a) (w 0x20f44d288a108fa 0x217444788990afe 0x1ae444588a508ba 0x1ad444f86ab114e)) (q (w 0x12c44a86b11146 0x12e45f683de824b 0x185c44d83d117ee 0x111632b86d2885f) (w 0x9b43bbc18506d1 0x1e7411286c4938f 0x10f408984950f12 0xf7c2ee85110a1e))) (q (q (w 0x2eec25c889d0bf2 0x223c44c889b07a2 0x1ae444586ab114a 0x1ac445186b5113e) (w 0x271a089c8a108fa 0x117c2a345f9871e 0x1e644c58775037a 0xf7c44e847d087a)) (q (w 0x12b425c86131142 0x10bc0898bfd17f6 0x117444d83d1002e 0x228c35c888b114a) (w 0x227c35588a70d62 0x4942a488950d6a 0x44e025857f107a 0x19e43048263171d)))) (q (q (q (w 0x185c2fc86d3086e 0x2a8a217c38f07a6 0x3b222fc129023e 0x2a8c4ef818301e2) (w 0x1fd422f84ff07ea 0x11f412a85010a26 0x217444c842f1142 0x1eec44e8549114a)) (q (w 0x117402586b11146 0x1aac453838f138e 0xf542c283d30ade 0x1ad444f81250226) (w 0x10be44a86b91116 0x17ea222c4450f19 0x1e8c3d587f51416 0x95431c850f0a26))) (q (q (w 0x187c450847d0bba 0x2a8c222860f0c2e 0x12f427c84fb09de 0x22741c789c7085e) (w 0xf4c1ea87bb0ade 0x15242bf883d0226 0x228c453889f024a 0x1ac435586b51116)) (q (w 0x161402588950d72 0x229422e885d1132 0x140429785de8097 0x10dc00784be8227) (w 0x227c4d5889c824b 0x118c232842b07d2 0x106c20887d100f6 0xda212ac475093e))))) (q (q (q (q (w 0x179c2d4442f84c6 0x117e30b89f70f1a 0x8f42efc2dd063d 0xebc2e3832715ba) (w 0x1eb43d187471312 0x22344c3898103da 0x1b4a2fcc5dd0fa2 0x1e9430f89a1163e)) (q (w 0xa7c193863f0582 0x17ee59583bd0776 0xa94087810d0481 0xebc27585c70e42) (w 0x1d1c51e89890f16 0x1143e087b9044a 0x17740f483350d2a 0x2732022c8a1113a))) (q (q (w 0x2224081810d864e 0x75c55781bb075e 0x2fcc369424182e2 0x9044468b2b1796) (w 0x17043ca8747091e 0x168444e881b07d2 0x184c2ed8567053e 0x27dc2cf864d0f1a)) (q (w 0x222c44f87870c2e 0x117424e86b90d6a 0x52c1ea83d31532 0x20f42bb8893177e) (w 0x12c44b88950af6 0x95612a814a8483 0x22743d18b03130d 0x104412a89ab150a)))) (q (q (q (w 0x52c23a841b093e 0x26e42d08c2084ab 0x27143dc8a5f0b82 0x1dc43b68a3d0e72) (w 0x22742ee83e90226 0x107c3fa89ab0216 0x52c280852f0826 0x95612a859e8227)) (q (w 0x197c33082e1097d 0x14be30985a50d92 0x5940b380d90201 0x1fd428680448b8f) (w 0x1f4424085f8808b 0x57c54486cc8bf3 0x2c01a818b097e 0x10421284030012))) (q (q (w 0x17e402286c587aa 0x17bc40d8595111a 0xf54297889d07d2 0x44c12a856708ba) (w 0x20f435c888b113e 0x225435a88a50af6 0x15dc44982411142 0x2a645df86510296)) (q (w 0x17ea022c04b112e 0x17e645087d10902 0x14340e98ba91779 0x2e3c3fa867905ae) (w 0xef42fc82b70d8a 0x17742f780451656 0x206c0b8852f113a 0x44c12a85670b2a)))))) (q (q (q (q (q (w 0x1ae435a888b113e 0x20f444a82411142 0x11742bb857b1126 0xf541e98a99114a) (w 0x12c44b8bbf0296 0x222c4d2889e808b 0x2a6444a86b90d6a 0x1e9c1d54113977e)) (q (w 0x18fc2ed89aa8483 0xf841f48ab9113a 0x120442f85e10e1e 0x260440d87d102e2) (w 0x225c10b820b042a 0x1140e88bbf0096 0x16944d08b6a84ab 0xfa45ad889d0e1a))) (q (q (w 0x13ac256854307c2 0x1140e88bbf09d2 0x229428686b5113e 0x2f3c0dd452f8216) (w 0x1dc43a3848f1076 0x9543fa810b0a5e 0x1ad444f857b107a 0x12c44b88a5112a)) (q (w 0x44c450804503a2 0x44c2bb88928227 0x1142cb804b112e 0x2f1a022c04b112e) (w 0x12e302860d08aa 0x13e027875710e1 0x932089c3410771 0x9562ea85d3006e)))) (q (q (q (w 0xf7a297c6190c09 0x11dc61445f98bd6 0x148428b83de8bf7 0x1b362f485d28a2f) (w 0x2e6a390c5e91811 0xf7a3abc5d30826 0xefa295c5330a56 0x113c4c2478b8696)) (q (w 0xbf45c7479989ae 0x187c55f86d68f3b 0x1e9e30e83de8f4b 0xeaa3d5c34b0d45) (w 0xcf434f47bb86e6 0xe3436b483b8cfe 0xe2436a485d8c3e 0x88244cc67f10e3))) (q (q (w 0x39c17249818e46 0x2c624c2c36506d2 0xc924c3c3d50836 0xcf435049a585b6) (w 0xe1c16783669407 0x2a8e182868694bf 0x2b7630f839d0dad 0x2f02581cbff1119)) (q (w 0x43c4444b1f87aa 0x2cae30f8b8e964f 0x1bc25a1cb2f13ed 0xe745c74b6b88ea) (w 0x2b7440d4ba98736 0x22825ddc5490aa2 0x2f0623a847d13ee 0x104c3ab84f107a1))))) (q (q (q (q (w 0x280a278c9ab0b4a 0x98c1b24a038cea 0x5c3098ba4978b 0xa2c36a4bc78bd2) (w 0x2f3e5c0858c9797 0x2e225f5c1090375 0x282c2c74b89824e 0x2fc616e836697df)) (q (w 0x2fd633a82d70cc5 0xeac19389cd1679 0x1ae44458385111a 0x7ac2c587850e8e) (w 0x15242b5836f1036 0x2e94369889509e6 0x149430e83d10fea 0x225c44d85170a42))) (q (q (w 0x2a6402286710a02 0x27142e049cd977e 0x139c330876d0b42 0x133c25f83e901d6) (w 0x2f1c1e8889d095a 0x140422e85db083e 0x2c9a59ec8930ce2 0x198c29987f505ba)) (q (w 0x14e45d384ad07a2 0x140435c8c2d1116 0x13c45e0889d07d2 0x19c444b845d167a) (w 0x224c5df8a99008a 0x22545db8895139a 0x2f0c1a48b0289e3 0x1bc060489d971e)))) (q (q (q (w 0x2c0e1418364939b 0x2e94369838f0add 0x22745e74b278ce2 0x2c9c307861f0c72) (w 0x2f1c58e83d307aa 0x1ad435c889f1116 0x1a8444b889b112a 0x18cc338869d0bb6)) (q (w 0x13c444b845d08fa 0x22760228a99177e 0x161a59ec6250da5 0x185c369858785fa) (w 0x1ad435c889f1116 0x13c433886a1112a 0x22840228a99177e 0xa2c3ce489d913a))) (q (q (w 0x22742a48ba50daa 0x13c454c86710d42 0x1982278c045177e 0xee23cec65f170e) (w 0xb745a0489d8702 0x17fc17a83649143 0x222c2c386d31656 0x22543ce85a70d72)) (q (w 0x17a43508b1f0aee 0x14b454c86710d3a 0x1145df84f10296 0x52e30c83de808b) (w 0x2c72278c28104dd 0x304a296c3d50cfa 0x1b4a58fc3270696 0xaec3264b2b8c3e)))))))) (q (q (q (q (q (q (q (w 0x14245e84b878c36 0x2e8617d8ba09783 0x100401a802b02c5 0x10065c0863c8057) (w 0x10c42974bc78b1a 0x26ce4d9858a8a5f 0x1baa5e7c3d50add 0xd925e8c2a1054a)) (q (w 0x45c0df4bf7870a 0x206e603881a97fb 0x2c325ffc3410775 0x19cc32f4c078892) (w 0x304e26785349813 0xf7a56fc48915bd 0x308630b87871676 0x30a657784d107a1))) (q (q (w 0x2e9461485a71575 0x226c244808307be 0x19c434e85eb1746 0x30a608b89968107) (w 0x2c22615c029008d 0xb841b64b098bce 0x30be16c8662985b 0x1fd2618c449162d)) (q (w 0x303230ac8890c2a 0x7445a883bb056e 0x78c3e881df0fea 0x2d125a8c1e5111a) (w 0x12b42a18663168e 0x18525a2c6b91116 0x13a408181170216 0x19c435c888b168a)))) (q (q (q (w 0x1dec51e8785091e 0x43434946158b16 0x6ec33488890206 0x224c2a18b45168e) (w 0x222c2c0883d0afa 0x11444888950d72 0xcec5e28b8e821b 0x1fd416e83210b0e)) (q (w 0x40c08b810b1112 0x1ae4445810d09d2 0x28f44d08615114a 0x1e143bd877d091e) (w 0x160441e88930b16 0x22442be8bbf112a 0x14b42b7410d808a 0x18245418ba90862))) (q (q (w 0x187c4fa86d3174a 0x1fd43508349171e 0x140455e85090ce2 0x15f4449889b021a) (w 0x2a645df80451122 0x43644a8bb7112e 0x2cec16f84bf07a1 0xd0c35083210f0e)) (q (w 0x6ec44487f50206 0x1b4c3a78b4716b6 0x185c44a88930ce2 0x1b4c5d4856e8b0f) (w 0x176c347866915de 0xf4c1ea848d13ee 0x2fb458b46158c2e 0x151c213860513a2))))) (q (q (q (q (w 0x18541e88bfb095a 0x1dd44d08587114a 0x1e143bd877d091e 0x160441e889b0b16) (w 0x2efc0868617112a 0x22442be8a99112e 0x1cfc58f43d1808a 0x1934350898b053e)) (q (w 0x20c33885870fea 0xf442808abd0a12 0x20f42be88930c2e 0x2efc02288910b02) (w 0x2edc08688971532 0x206c5a84083912a 0x2a6404181e503b2 0x1144488581107a))) (q (q (w 0x2e042c74083912e 0xfe42eb410d8c72 0x153c44a43d18496 0x161e0418897114e) (w 0x18562e9841f173d 0x3ba366c3f10d99 0x2eec35c888b17e6 0x20c2c38bbf112a)) (q (w 0x20e44a8bb7112e 0x2b4a077c2f10d21 0x2e0431f4587935e 0x1dd624285730e9f) (w 0xd9a3c3c4b309d1 0x15e4448481b93be 0x1a82022c083008a 0x19fc36940838cfe)))) (q (q (q (w 0x225e33c86d49117 0x1b4a44dc6790da5 0x136434348a5850e 0x10042b949af8d3e) (w 0x16945cf4573890a 0xcc072822693a3 0xa6c12485a69533 0x1aac4594abd84d2)) (q (w 0x22f635a88bc962f 0x218a58fc26b0c11 0x156c3b04b4582fa 0xdec2ad8a728ec3) (w 0x2ea619a88c296a3 0x8a25dbc26906d9 0x16943064bbb8066 0x2f165768888977f))) (q (q (w 0xdb25a2c17f1689 0xcd43794bed84da 0x5dc37446f38a26 0x285c2a34bf382ea) (w 0x15841ef45478b1a 0x15445f44a178aca 0x30360eb83ac97f7 0xda4619c2f706d9)) (q (w 0x4c0088862986b 0xa541264c379172 0xe1c1b44c39805e 0x30f615982969877) (w 0x197a61bc00d186d 0xa6a61fc4d9099e 0xad414c4c418112 0x311613483689887)))))) (q (q (q (q (q (w 0x9a453d86450531 0x31262d28c3e988f 0x192a625c2af0531 0x133c25f4af595ea) (w 0x313e128829c989b 0xbdc36a4c5184d6 0x3156139829698a7 0xa6a54bc10b152d)) (q (w 0x133c5c24c57856a 0x316616b8364970b 0x1834303844b086d 0x183c2138a7a98b7) (w 0x30de45c8c3698bb 0xe4462fc3450775 0x2dd615b8b7498c3 0x2312631c2e106cd))) (q (q (w 0x319e4598c658d56 0xeea634c183035d 0x3d46344c6b8722 0x6c406d81b481eb) (w 0x305c2d28bc898d3 0x1d5c20f83de9793 0x19823abc5a51892 0xefa636c2d70cea)) (q (w 0x39c1b24c6f8406 0xa0c3264c7186d2 0x31d622a8b1098e7 0x6f263bc345186d) (w 0x1ab43374c7982e2 0xbac39687b3059a 0x118421f86388e5b 0x1e8c3c98a1308f2)))) (q (q (q (w 0x7bc40b44799312 0x2c6654d8b1898f7 0x170a172c2fb05c9 0x8f437a4c7d93ca) (w 0x31fe2e985d90bb6 0xe92640c2af1561 0x32161418c8385ee 0x8aa517ca2f075d)) (q (w 0xbec1714c8781c6 0x8ba644c6670cbe 0x91c191422f8546 0x8a4113829c8547) (w 0x28be1948a2e9917 0x200a646c24d0bb1 0x7b41d64c8f83ee 0x13c43024c9186e2))) (q (q (w 0x107c2eb44f18c1a 0x1b4c22a856e9927 0x2ad44b04c958daa 0x32661458630992f) (w 0x326e01780310bb1 0x3276098812d1411 0x175264fc66312a5 0xfc46494ca18bca)) (q (w 0x328e31486d69927 0x2e0a0a5cab70295 0x17ac3244ca58ce2 0x182c1ae82e2994f) (w 0x1b44369844905ee 0x145c3ce460b8c3a 0x198432f80eb0c16 0xd32654cc3f0ce2))))) (q (q (q (q (w 0xe143ce8b270a3e 0x16e464b82e30da6 0x1a2c61f8ca90472 0x198432f80eb0c16) (w 0xe34369460b8ce2 0x16dc3c08ca98c3e 0x1a8434e89f305ea 0x198432f80eb0c16)) (q (w 0x112c306460b8ce2 0x12042f0444b8c0e 0x32ae46587d51082 0x112656c4810c7d) (w 0x11f40864caf84d2 0x32c635588e8821b 0x1f5a659c11709d1 0x32d6475884303c6))) (q (q (w 0x30fc32f84ef0f39 0x23443568956996f 0x32ee2ad858a9973 0x5a65ec61b0c0d) (w 0x18c1158c9b0532 0xa1c145860d06d2 0x98c65e8b1d0c0e 0x1a844f982f50f02)) (q (w 0x1a742db866101d6 0x285200bc65f196e 0xf543ce83690afa 0x1834303828b002e) (w 0x1e044f982630896 0x1a742db86a105ea 0x198432f80eb196e 0x285623e8462802f)))) (q (q (q (w 0x112c3038c9906d1 0x1fa415888f49933 0x440068748996f 0xaac0064cbf92be) (w 0x330e1558cbe9983 0xa5a662c2ab0f01 0x89c008800d0452 0x219a663c011001a)) (q (w 0x332646a8011001a 0xa6414b805b17a5 0x33260098cc897a7 0x331a665cc7117a5) (w 0x332c1b44cc78026 0x331c666c25b1997 0x4439e4ccf909e 0x213c009884f001a))) (q (q (w 0x1b4c26e868499a3 0x44009886899a7 0x2f4a66ac8ed001a 0x49c1924cd7855e) (w 0x2bac4f14cd9848a 0x11443174cdb8cc2 0x8ca66ec64b0c9e 0x1a4a66fc091012a)) (q (w 0x9f41b34ce19366 0xc5c1a74ce386da 0x308c1fe4ce585ea 0x33a62d285d899cf) (w 0x33ae47783e911cd 0xd92676c5a50ba9 0x334c42e4cef85fa 0x170a669c38d0c3e))))))) (q (q (q (q (q (w 0xe344c24cf19312 0x33d626884be99e7 0x57a57fcaff0d09 0x2f2c3684cf7807e) (w 0xa7412f8ad69797 0x33ee3128c8099f3 0x97c67ec61f0c0d 0x96c57b836899ff)) (q (w 0x33be17a8cee9a03 0x2472341caff0d05 0x20e257fc47f090a 0xa72681c54f0aa2) (w 0x144c4014d05848a 0x2cbc3274d07928a 0x7d424289b49a13 0x23442a8881e9a17))) (q (q (w 0x343e30b864a9a1b 0x251a688c2450649 0x344e68188290ab6 0x1e1a68ac6710da5) (w 0x136c0ae4d178232 0xdfc1dd44db82ca 0x346e22a862c9a33 0x347636a86d304d2)) (q (w 0xd9268fc30119de 0x9a462d4d218712 0x3496134860c9a47 0x16d41eb85b71735) (w 0x2e9e2848ba69a4f 0x15d61e983d50ae9 0x198a2a9cd130aa5 0x1b52689cc6301d2)))) (q (q (q (w 0x337268dc6d31a36 0xef2694c29704d2 0x347c1dd4d2b870a 0x15dc25f4d1f86fe) (w 0x144c0fa85729a5b 0x34c6124829a9a5f 0x127c1ef4d339936 0xcc14d4d358932)) (q (w 0x34e66438d37805a 0x15ba69dc323063e 0x13745fc844f1446 0xa1c11a8cce9a7b) (w 0x97c65e4ccf8516 0x1a8420f85f09a7f 0xf6425345f18d3e 0x2de403083669a83))) (q (q (w 0xa5a6a1c2fb060a 0x16326a2c281050e 0x1aac4254d4788fa 0x288c6a5c85b1a93) (w 0x177431d4d4d909e 0x354632c85a89a9f 0x11826a9c04102bd 0xee2523c4e7148e)) (q (w 0x1ac44254d55870a 0x2f845774d5790ae 0x19e44384be18c2e 0x1abc35b88571082) (w 0x352442d8be110a6 0x1b4c69e86d69a93 0x35662e682969a7b 0x1b4a6adc6b91095))))) (q (q (q (q (w 0x214a6aec67f0712 0x185c6afc84b0d6a 0x358e6688d5d1ac3 0x21026b2c6170da5) (w 0x358e6b18d5b9ab6 0x20f2250c4a107bd 0xe6c36a4d6784be 0x35ae20f85f49ad3)) (q (w 0x35b620f84131355 0x10c460b861d1a95 0x1834135883c9adf 0x12ec39e84351ae3) (w 0xa046684d738b4a 0x35d62d28c170c1a 0x352a6bbc6ab10b5 0xf7c6b9865f0cee))) (q (q (w 0x213c1fc83f11ade 0x359c6684d6f8b4a 0x356c1aa89d49acf 0xff400584be9ae7) (w 0xfec25e873c9af3 0xbec30f8cd09af7 0x49432f86670cd6 0x35bc42783d507e6)) (q (w 0x16946b9844b0c0e 0xff460d8d76824b 0xf7c42584370012 0x213c6b9844b024a) (w 0x35d2092cd6f0b4a 0x169425c865f0cf6 0x16940928d709ae7 0x35cc3d3866a9ae3)))) (q (q (q (w 0x305c2d2884f1af6 0x187433547a7824a 0x35ce2d283df1af2 0x190c16b829b04dd) (w 0x305c1408bc90f7a 0x2bac1ec8c9b0c1a 0x185c2fa47bd8b4a 0xff42e78d730f7a)) (q (w 0x213c6b887a71736 0x49460b8d6f0b4a 0x1ef62868a3e8f4f 0x305c140867919a1) (w 0x20fa6b7c5a50c1a 0x1fc42868a3f0642 0x3ac54c80df02c6 0x35bc33589e3095a))) (q (w 0x35c439e879d0cd2 0xfdc20b8c231092 0x1e9c1ea841307e6 0x16944278859024a) (w 0x24b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406571143),(8,125356406571147),(9,125356406571155),(10,657604719695413264),(11,9187577560622870315190),(14,454634856302932895936409607748017654521874),(16,1349335297463611990350640413746811213680492578),(21,569517707961641409315949715604),(34,174),(37,9298240006267967611082),(39,454634856505781752285016908601761049657410),(51,29319698112917294823981078),(65,1139547609419415733),(67,8966176068551893532811),(82,29319661219450040407744537),(88,12986944725439193096224),(91,1396214294534086678),(105,3813882065134267505692918882532686877061300258),(119,13872496536163193389109),(122,66497856896848966259548307),(134,34156139369260888915304480),(137,1121502422705299632),(140,1544788004676763680),(146,74962366992199751054901278),(165,72846525446943617425506480),(166,13577312604388730871887),(169,106691061284777037918363670),(172,1292563883072307222),(198,102265185861787),(199,3383607),(220,12654610566797003505678),(230,16926990841650492131721238),(272,1324114368224616454),(274,194621209395299),(275,91819019944070),(276,94018043199622),(277,98416089710726),(278,124804368777350),(279,1000289707586574404255930925073),(280,95117554827398),(281,99515601338502),(285,16242262243),(288,96723400612527874823880736),(289,9334975834338937225364),(294,100067236438150),(295,126455515504774),(296,126456052375686),(298,1044962122311057582),(311,837765199746654346),(312,1053937981860438154),(313,1053944578930204810),(337,1040432681274695830),(358,11289920815357093109778),(369,837769598330101906),(370,1103514961828012178),(375,29319845686869884500394006),(442,7084252354570109820987),(488,1044962121035997319),(498,869297544366383261),(499,132506990280809),(502,26599578080260235488083990),(503,12027736550504451858438),(512,1589832798117167152),(519,9335151509363786260680),(532,36574286156377732552261664),(534,1085497266327126161),(535,1058449279075852442),(537,34155069322960886986653713),(546,626471110829865672536963514556),(549,129207784546474),(559,626470808782878207967497912521),(572,13245271208861257801798),(577,26599578080272879938953242),(581,1026937277300465809),(583,3547423),(586,14942313105852063088706),(592,8892357580805304320145),(594,3579082724901046706193),(603,12470512453668838203410),(621,455616342022563348727372857480),(632,8670987639222433071242),(651,1121521666105204940),(652,3514711),(660,1121529911972389045),(661,1121521666105114777),(662,76473745650164372365574357),(663,1085496717980852429),(675,240188176272891670371462545434),(681,138553498763357),(686,2515266406971510306941989988876316),(696,138553499295900),(697,34156139337730741036646417),(698,138553297805468),(707,10588976097642378879001),(712,299616551934913576221182001177),(721,7121285487298574753916),(723,15705358563),(724,16242229475),(725,136355885326525),(726,9334921798841869369497),(728,13429788191944845393964),(739,534854176828936409132123234440),(751,1094477526137757862),(752,24181431293125797785845777),(753,2271889873848535090615370251567138),(758,8523350641186648252554),(759,136355549880550),(760,9187577558973267345592),(761,136355080093896),(762,136355549880520),(764,9187564044325960188108),(765,1115169303443433507736411460740919381498912774),(773,9335174031210683580598),(776,2941263),(777,8966180598543021744334),(778,74962256293719262833090758),(789,1135039063399415980),(790,1080994218401956012),(791,1135037413930401964),(792,1135039063399170220),(794,837771247530205330),(821,76171477315282266889027794),(822,100949475338882491699814470),(823,13724936101522781667380),(833,9150688575525389566132),(834,1117027414004367540),(835,1135041812513849524),(836,1135043461982617780),(838,1020099166546597742856454406176),(866,12706343671712385549250950034960070573798883837979452551405713),(870,1121523315976560841),(877,14351864145614343323654),(878,1860017436120989718),(879,14499438098204019736582),(880,14647012050793696149510),(881,14315123789751604543522),(882,2312442300355490579888528234397714),(883,14942159955973048975366),(884,15089733908562725388294),(885,15089887040847405711394),(886,3449143),(887,3023169),(888,1932097572630560800),(889,36573585126059736060657689),(890,36573843362457421347078166),(892,3481873),(893,1751929944545746950),(894,3449113),(895,3514649),(896,3547417),(898,3350811),(899,9335147005764091478195),(900,3547421),(901,29319698112943135964528654),(904,1139516820946157725),(905,1035941177416278159),(906,14499591230488700059682),(907,14647165183078376472610),(908,14794739135668052885538),(909,8929066404872709161106),(910,14647165200672710262850),(911,846779546028261515),(912,1121523315976626377),(914,3350835),(916,3186995),(917,117659825176662),(918,14905496195391520399378),(919,80273610948675),(920,26599578134303431016497166),(921,1292586425543950368),(922,2941239),(924,3547447),(926,711649014735487006),(931,3547457),(932,1089951383434608754),(933,1139544311555645621),(934,1080944184179867760),(935,1589832797848731696),(936,15052993570294320398402),(938,869297544769020057),(939,601709892008019875145216278732),(940,1139531664957333621),(941,100949475365906288218857546),(943,1121528814205984976),(944,37782510927659966457446429),(948,11437373169657520209951),(949,1612380482799722594),(951,1121530462130856089),(954,34155991763778151360233489),(955,846779545692643467),(956,702641815480746012),(960,1026919683100868754),(961,1116972981198831736),(963,12618090910408166268950),(965,1121502421899804825),(966,1062978719843991756),(967,36574286084320138514137113),(968,1139544860908855477),(971,2089306092920087586909012038434833),(972,125359158403281),(973,281390219126316311108330459184358956596295704282497058),(974,1099011914909532372),(976,1053922586415644778),(978,1139539913106604205),(980,8929287106547042967691),(981,1121523865061171353),(987,3579064710499651502097),(989,11806479192865622130720),(990,4464634531228745654297),(993,1544791853705740358),(994,11806208973589243494429),(995,1139544312227045589),(999,122408203798455938494070850),(1017,684627416971264024),(1036,1085489020191482032),(1037,8965964399367460831366),(1053,1139547610493149365),(1070,1139539913106481325),(1071,10551893412126692425745),(1073,819735405792378934),(1075,837749804301860922),(1076,864771402066083904),(1078,626472622171585122908373622984),(1079,927821796849270862),(1080,1139544860908806325),(1082,80273610948698),(1083,1008886590141939808),(1086,1053937981860438171),(1087,56826413405905891104096402),(1088,56826413405898744144216202),(1089,8633918497494601515146),(1091,138550546104444),(1093,1139547610761625781),(1099,1139544311153000629),(1100,1139547609687875765),(1101,1139544312226742453),(1102,869297544769175725),(1104,8966153550553824026798),(1106,1139544858761240749),(1118,128655075008566),(1216,1765467131706925062),(1217,12322934001327489499206),(1218,8929070911221921120426),(1219,76171514204266814009647305),(1220,3383655),(1221,3383583),(1222,2629919),(1223,1445673074652561430),(1224,9150621011627119288416),(1225,1292568831210160160),(1226,9150666047626010296409),(1227,10551947470165694996502),(1228,708176662734954054389416337430),(1229,2941215),(1230,1292568830941724704),(1231,103366643826715),(1232,3449209),(1233,596758433233301074223644999712),(1234,842273746773524627),(1235,36574286156377732283760672),(1236,3088753),(1237,1094503917638443206),(1238,1026940026482163865),(1239,76171514204269013099806900),(1240,34156139369260889183813712),(1241,1697910392007360544),(1242,299615645461932312132019552281),(1243,36574286124865180886564896),(1244,13872496542763753201752),(1245,2892063),(1246,3088695),(1247,3088743),(1248,34156139261156903793066016),(1249,2028448957264014187371642338213922),(1250,3481959),(1251,1058449279075721355),(1252,128656485195914),(1253,1058448728514674830),(1254,53199119357155448965939336),(1255,828762948495417479),(1256,614091710584585833374241325254),(1257,96719821358681035907727392),(1258,1058439931279917086),(1259,101167352135815),(1260,1917114),(1261,10551947470165694996494),(1262,1008885485730537503),(1263,1094477525801844870),(1264,11437526296992653131814),(1265,1135043461982617785),(1266,3023207),(1267,1013416031648415897),(1268,36574175493949131160223792),(1269,8707921645472109117579),(1270,1085496714558021771),(1271,102816283074587),(1272,10551974489564368805902),(1273,837771247731761298),(1274,139104596893867),(1275,1139543212648366288),(1276,1121528814205984944),(1277,2028478670243140771177216585777168),(1278,1044962122311065775),(1279,1139547611231568050),(1280,19647258394216945615552526),(1281,1121529912375042229),(1282,109413756493959),(1283,1139513522008596634),(1284,963850593868234838),(1285,3514721),(1286,2892097),(1287,29319845686888028388589600),(1288,3481935),(1289,3514703),(1290,12322934001327489499150),(1291,1026944424931295389),(1292,16912957498),(1293,8264992611671437213754),(1294,707150362641645626),(1295,1134987379708313724),(1296,76169447916704787734986908),(1297,1139536065151606984),(1298,69520909405732027682111622),(1299,1139531664957218976),(1300,1040432131049119914),(1301,36574286084320138514333728),(1302,1400655221998616608),(1303,19647073926779507122053142),(1304,1544765462205054998),(1305,1292563883072208918),(1306,16980418780),(1307,3449175),(1308,2810143),(1309,569517707998579937309006938246),(1310,3383639),(1312,2547999),(1313,1292563332980850710),(1314,7896026205551691227270),(1315,26599578134329822517215302),(1316,4340945744509329376183600873127950),(1317,869298093920985248),(1318,1139516820342284448),(1319,9150548936445525671993),(1320,1040432131183337622),(1321,2892119),(1322,3514655),(1323,1121530462063755417),(1324,9150593972441799458873),(1325,69823878667341090608521391),(1326,11326598117525976858630),(1327,842273747780214938),(1328,1896081970556502072),(1329,16980418748),(1330,2028466291749516060052333485178886),(1331,56826413437437686706446470),(1332,1139547611231617208),(1333,869297544769192109),(1334,133606032556210),(1335,16309330098),(1336,103366643826827),(1337,29319845722916825407553568),(1338,824241204979908742),(1339,842260551895662682),(1340,1058448728581857446),(1341,1062978718233223343),(1342,1085473625686343855),(1343,1139547611231699122),(1344,1855549574715473976),(1345,1094504467595583658),(1346,3383631),(1347,1121530462130938039),(1348,116560246309013),(1349,1139547611231748312),(1350,12359674331350228484113),(1351,2941271),(1352,1139543209829310624),(1353,1044962120432017583),(1354,1040432130981970062),(1355,26599578080260235488075790),(1356,116009685147786),(1357,131957033582792),(1358,1134992872366907451),(1359,8929061886975671803965),(1360,19647110820264355939139598),(1361,1135041812513849533),(1362,121508115734677),(1363,1950089428668399638),(1364,1008892084880662555),(1365,16309330130),(1366,842269899086741643),(1367,86441553801710807428620317),(1368,9150670557827942875312),(1369,869297544702107818),(1370,16711983288),(1371,132505715417264),(1372,3481969),(1373,133605831188693),(1374,68613440138143526198296711),(1375,129206173802669),(1376,1135039063399211180),(1377,1080987070167130256),(1378,1116994424628682904),(1379,1116998273120780461),(1380,103366643761203),(1381,102816753819802),(1382,2028448957264014187361744988487686),(1383,2028404384168011861222355525255174),(1384,1693481561117065272),(1385,13872496542762679066649),(1386,119306676412550),(1387,8633913992245169733770),(1388,1441255788969918496),(1389,1116976274834137143),(1390,1139539913106366621),(1391,1085492868750647503),(1392,13872496542762075086873),(1393,129207784136843),(1394,72846488503903778604712080),(1395,129207784038539),(1396,1139543212648317098),(1397,133605831123122),(1398,1058448728581857422),(1399,1139544862318485724),(1400,19647258430258388293386262),(1401,139104060407989),(1402,8892375575410322546830),(1403,103915594293390),(1404,139104060145781),(1405,139100838338669),(1406,1085497268072218825),(1407,1080977166776803345),(1408,1139544860908855483),(1409,842270998732841130),(1410,9335151511563212128460),(1411,9150449786876590481433),(1412,1085494518957596873),(1413,3449191),(1414,1026942225639637192),(1415,1080969475833340048),(1416,74962293209726508034818248),(1417,7084401006900703273116),(1418,1121521666642092236),(1419,12214837302),(1420,5111783787408652626005325860470984),(1421,13872496542762007986201),(1422,75264635363109006095352008),(1423,1062978718233125003),(1424,9298240007366338158752),(1425,8486326530506415587462),(1426,106115020226720),(1427,626472924476854022259514900667),(1428,846779546229530781),(1429,1139544861915447469),(1430,74960522106096258303393944),(1431,1085492869623087313),(1432,9298280542513307254996),(1433,134156726853683),(1434,1094477526070509718),(1435,1094477526070542490),(1436,106115221528736),(1437,139104060383445),(1438,1139544862318100653),(1439,66497229585940075653529739),(1440,1035929081647349934),(1441,76473450479742294387597524),(1442,6715331001493094449206),(1443,10551929453568162258970),(1444,13208413754460270772294),(1445,9187573055923462873301),(1446,12986944727638752886809),(1447,101250895091998261088796686),(1448,37782510927659965920575517),(1449,16107044971),(1450,26599578134303431016529942),(1451,1292586425544015904),(1452,29319845722898681519357974),(1453,10551929440923711389721),(1454,1094498968359362743),(1455,828762948898046099),(1456,1022417731398590602),(1457,1099011915513651410),(1458,2515308503280075497729613917339700),(1459,11806479192865420607517),(1460,1693488165703065688),(1461,1932159145617358880),(1462,1121528813870252208),(1463,1544788004408262688),(1464,29319698144468883111936022),(1465,869298094457725081),(1466,869289846577012881),(1467,1026944424662892697),(1468,134702725243050),(1469,10588976081698453446681),(1470,1914091971287842864),(1471,10551803340134145040406),(1472,3023201),(1473,1099011914909311159),(1474,119311374639255),(1475,1085496716772614289),(1476,1040432681274515591),(1477,12507189738243388162054),(1478,950360688727310483),(1479,12081021100),(1480,29319698112943136233275424),(1481,8523413676186859257991),(1482,1121529913046130869),(1483,7896134317234737184967),(1484,70126220951341723301773511),(1485,8560329705974331457736),(1486,1040455772629418119),(1487,74962256293719262832951494),(1488,134702725243034),(1489,1121530463808970968),(1490,1139547611231781084),(1491,29319845718421472788291606),(1492,9150404751430072582169),(1493,74960485190089013101527190),(1494,86441553801698162977775641),(1495,34155069322960336895287313),(1496,1094475876803010707),(1497,8597223194669492920498),(1498,75264635322574957228515506),(1499,1058448728716075162),(1500,1139540462862344379),(1501,770207355635908746),(1502,26599578134303431016529945),(1503,1094503917571096746),(1504,12618009843415447429145),(1505,1121502422503899308),(1506,8670811987841177993270),(1507,34156139337732942207516704),(1508,76171292834334579537576138),(1509,139104597278893),(1510,106115489013809),(1511,1008927826257715356),(1512,123616834470152191827386402),(1513,792729753094414482),(1514,36573216146123571549315086),(1515,9335137998015013961932),(1516,8357145114802306061043868258205728),(1517,849303339624973870246088081440),(1518,1085496718383251629),(1519,34155991687204313848217632),(1520,1139543212648267957),(1521,544757697290793403921059741836),(1522,1062978719844114637),(1523,1062978719844114638),(1524,29319845722916825340444701),(1525,10551785325735635533849),(1526,1058448728715903115),(1527,1932097572362125344),(1528,1094478076094898330),(1529,123615100291544634567647238),(1530,1121529911972421813),(1531,1139516821147631786),(1532,1139536064882999453),(1533,29319808829428677921341469),(1534,10551929453568162258958),(1535,1121502422705299616),(1536,11806353092076122865689),(1537,1085494518957662409),(1538,1085473625686147217),(1539,1026942225639629000),(1540,1121529913046376658),(1541,8966203116541158547657),(1542,11806208974138462429213),(1543,132506990485703),(1544,132506990485680),(1545,8265118743802924302488),(1546,623996742166823858302160109778),(1547,1094504467595583690),(1548,931043344219167655751412547668),(1549,1139544311555875029),(1550,1139544311555596466),(1551,869298093987963025),(1552,9335137998015148269772),(1553,127008761258150),(1554,1139516821147566234),(1555,1135043461982617789),(1556,86441553801713007995387935),(1557,109962371137673),(1558,1094477525197996179),(1559,1099011913835520147),(1560,1026942225236975816),(1561,851283146058317978),(1562,102816485294234),(1563,100067639132214),(1564,100067437764751),(1565,842272647530389658),(1566,1085473624813813926),(1567,133605831155925),(1568,792729752825897095),(1569,1085463728873414798),(1570,1058449279075868826),(1571,72846451542859436610936974),(1572,1094503917571219669),(1573,1085463729074946190),(1574,119311374639250),(1575,8486322025257252274310),(1576,71032878224384719387189382),(1577,1139544860908757171),(1578,70729023428980979902234762),(1579,1085463728604979342),(1580,1094478076094881962),(1581,1058470171071824010),(1582,1058448728514207819),(1583,869298094323531929),(1584,869294244623523993),(1585,1094478076094660755),(1586,138550679658550),(1587,16912924726),(1588,8117414157133615882380),(1589,869295895300276381),(1590,1121529913046163637),(1591,869295894964723857),(1592,103366643761299),(1593,1085497266528559277),(1594,614091105752709613889171071176),(1595,7121276478450052571190),(1596,10551947455322220896270),(1597,5829873742162616893457),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1600,74962293209726508034547885),(1601,9298023808193931870364),(1602,9298023808193931911324),(1603,98416425255046),(1604,8966135548799832473746),(1605,788210208669253766),(1606,8523413684433464967302),(1607,684600475714592801),(1608,11806208973588706598929),(1609,1040450824827379878),(1610,9335151502765642449052),(1611,15369437304),(1612,76171182131347188388020378),(1613,127008760782983),(1614,7896030709700805869654),(1615,9003020029747459407968),(1616,1121528813870399654),(1617,1139531665762648237),(1618,9335174031210079281335),(1619,1121528814205796553),(1620,1139544861915439277),(1621,4178636939804741314811721683304474),(1622,13577312602188029493265),(1623,15772115115),(1624,12885925952),(1625,12617969311018801094687),(1626,8265006123021417054241),(1627,8929021365024385925136),(1628,138553499009120),(1629,12987070831177165439005),(1630,1085496717980573866),(1631,1089970077414080626),(1632,8412584591307564245127),(1633,73147133340642768407642226),(1634,68915892971992665942253714),(1635,1026919682899566764),(1636,1026922981702860858),(1637,846779546095444138),(1638,846779546095444141),(1639,8744598960287524306974),(1640,98967590518814),(1641,76473708765686170228523181),(1642,105565197271104),(1643,8892118868581959295122),(1644,824256600088977543),(1645,9298276039463032791218),(1646,9298244509318241452204),(1647,815247750492995727),(1648,36574286124867380446691360),(1649,102816283992218),(1650,1116998273120755879),(1651,69823804974949734867583110),(1652,1094503917571063974),(1653,8486466149785069477952),(1654,1094503917638443174),(1655,102816753819818),(1656,1860043827621675046),(1657,76473487157030168680571050),(1658,121510397894802),(1659,65289410570967669760229511),(1660,6862977020473640075402),(1661,76473708761179824573505709),(1662,1139539913509019818),(1663,1139539913509036205),(1664,842269349196808334),(1665,1134992874514653275),(1666,824254950485901447),(1667,1116976276981891161),(1668,8892375604000980631728),(1669,36574175471427282584936465),(1670,8264979100320718872634),(1671,1139543212648366256),(1672,824256600088952967),(1673,9003105586046356045971),(1674,1139547611231781052),(1675,284755528881373903497283764246),(1676,869297544769216672),(1677,9335151511563211866284),(1678,626471413208682846405227020459),(1679,626470202548864781949192208544),(1680,1139513522210095274),(1681,8670987641421523443850),(1682,1058470170803527855),(1683,127008962691278),(1684,623994626140594960057253593254),(1685,1139516821147615392),(1686,123709286932626),(1687,36574175493945280184918033),(1688,1040428282691043463),(1689,1040455770549117063),(1690,1026944424327389329),(1691,96768768532615),(1692,806241102067851402),(1693,6789226074625692450954),(1694,9335115476167445512380),(1695,1085496717980590253),(1696,8265100726655300206736),(1697,134702725243019),(1698,130303873360038),(1699,12987016787981905813536),(1700,1085488468623343646),(1701,16912728094),(1702,1013431425616298014),(1703,13577348635934797389872),(1704,134705611301043),(1705,65289410570967669760229521),(1706,1139516821147680944),(1707,16241639454),(1708,8597223194668955984042),(1709,12483543070),(1710,1139547610761617589),(1711,15704768542),(1712,1139543212781977630),(1713,9335174030106943537182),(1714,1139544862318485692),(1715,1058444879955476510),(1716,1139544860908757149),(1717,136355549880537),(1718,1094503917571219657),(1723,138549069045790),(1724,7896161342680993431751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088310,get4 s2088310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0a1fbc32305c5 0xb4c668861f13ea 0x1694338860b0cc2 0xf7a092c1251a96) (w 0x2f2220bc6190bce 0x19e420b85f507a6 0xb4c3308aeb0cea 0x99460b8c8d19a2)) (q (w 0x213c004806504d6 0x1e9e09289ab0b4a 0xb5c39e824904dd 0x28fe32f866101d6) (w 0x27526b7c3d30be9 0x28fc33c885b0d5a 0x4942d285d9046a 0x152436b47a78f4e))) (q (q (w 0x1e9e3d38d6693ab 0x19e433082d71ab5 0x1e9c303861f19a2 0x333c1714a3f8b4a) (w 0x20f641e8235048e 0x17d41ea86890cc2 0x8d409289ab0bb2 0x181c51f844b0c62)) (q (w 0x2baa667c5a50f4e 0x333c2f483df107a 0x17644d5884f0c62 0x1e9c2258607024a) (w 0x352241eca3f0b4a 0x32f420b8cd11576 0x4944d5884f107a 0x20f62d287a70c0e)))) (q (q (q (w 0x105c66882d915d5 0x4944d5884f197a 0x20f42d287a70c0e 0xf5433989d0947f) (w 0x19ac2f483de999f 0x197c668861f199e 0x26ac42780eb05b2 0x1e9c2258607024a)) (q (w 0x20f651f883d0b4a 0x333e668861f0d11 0x333c11a86790c61 0x198457583df0bd2) (w 0x181c2258a3f107a 0x169409289ab0f4e 0x14343fc4125909e 0x106c2fa47a791be))) (q (q (w 0x141c2868804907b 0x204c2848954947f 0x144c4004ccf947e 0x97414e4d49924e) (w 0xf541ec84a884bb 0x333c6a489329acf 0xaac1cb83b8999f 0x35ce02e82969ae3)) (q (w 0x35d61ca839119a1 0xa6a4f5c26b13d5 0x116403a4d739ae6 0x6d436b80551af7) (w 0xae46684d7d835e 0x36061a38cd09aff 0x52a6c1c12510ad 0x1a8c66e869f09b2))))) (q (q (q (q (w 0x2fae0e98bea8297 0x2ab26c2c34b13cd 0x99c6434aad8122 0x21326c3c36706d2) (w 0x27764ee87cd03f2 0x1da6c4c26916f1 0xadc61b4d8b80b2 0x363e01380469b1b)) (q (w 0x283e1b881f1141d 0x218e08d812110c5 0x2e126c8c3d90a69 0x4cc64e44f389e6) (w 0x2e1619f8c768267 0x31824eec9dd1969 0x28fc6a44c618412 0x218e0918862947f))) (q (q (w 0x1e0207ac38701e9 0x194c39647818026 0x1cb611b8cfa8ca7 0x344263bc25f1895) (w 0x16d43d44c9d826a 0x2eb60e98bac8f53 0x105a65ac23519a5 0x2aac33544178b72)) (q (w 0x14b61ee852c8cd7 0x17c2669c2351a3d 0x7c45a845f1956a 0x15d6362857496a3) (w 0x27604e8009013d 0x27e09d800b027d 0x320209dc2e11a25 0xf4c22f413f846e)))) (q (q (q (w 0x1b160fb86f288bf 0x202379c2810c59 0x2272040c6e10dee 0x235466446f7958a) (w 0x2bac34486609903 0x26ac2d28b989993 0x33ee56283b89733 0x344601b85cf04a1)) (q (w 0x344e19c83930771 0x347e491847f0fd9 0x1946a4c28104e5 0x35cc6a44d938c02) (w 0xce41dc4d49852e 0x331a6cbccc71b2b 0xf4c3174d998672 0x366e0968b5e8c5f))) (q (q (w 0x192a6cec447086d 0x36442534d9f9a92 0x364617b8320894f 0xf6c6d0c5b90f19) (w 0x192a6d2c5b51b47 0x25aa6d3c5b70b72 0x2ac26d4c92307d2 0x18bc2f94dab848e)) (q (w 0x18be12385f08be7 0x36b609682df0649 0x2082317c62f0645 0x308c2fa4daf83d6) (w 0x17744bf4db18baa 0x2aec3ce4db392d6 0x1814032826e9b6b 0x9ec1374db78c0e)))))) (q (q (q (q (q (w 0x36e65418c1700ca 0x3fa388c1fd0e21 0xc1434f4dbb89c2 0x1f8424089129b7b) (w 0x35d66ba83ba9b7f 0x3706303844b0c61 0x446e1c0131915 0x342a6e2c2ab1982)) (q (w 0x4c3c14dc78662 0x37264b0800d0022 0x332a673cce70bb1 0x26cc34a4dcb84d2) (w 0x3736070818a9367 0x1da6e7c25f052d 0xdfc6634dd188b2 0x3841b34dd38702))) (q (q (w 0x21f643e83669bab 0x336a6ebc12b0641 0x189436b4cdb85ba 0x18943418b3c9bb3) (w 0x377614083649bb7 0x3662149c2931b89 0x9a43034d998b6a 0x44009822c9bbf)) (q (w 0x36c26f0c5b5001a 0xb3c3c04de3848e 0x379e00982269bcb 0x247a44ec2ab1139) (w 0x1cea6f4c7e90902 0x18c0c5473b8e32 0x1a826f5cc7106d2 0x17743484ded96f2)))) (q (q (q (w 0x100624284009bdf 0xd926f8c0890539 0xcc1904df385ba 0x1b4a6fac2dd0bbe) (w 0x14343c34df78d06 0xbf41c68cd09bf3 0x169c1fd85d69bf7 0x37fe0cd818a9bfb)) (q (w 0x3806017802d0645 0x380e20d84190d45 0x381616e82cf0d0d 0xd941b6805b15ed) (w 0x38261418d729c0f 0xa5a705c0e10641 0xa1c3034e0d8506 0x17cc66e4e0f9b82))) (q (q (w 0x384609783208be7 0x211a709c247063d 0xfa40694e1587d2 0x143408786f481a7) (w 0x33bc6f046f5865a 0x386619e8de09c2f 0x1fca70dc34d0d41 0x3440480110026)) (q (w 0x343d04e1d9012 0x387e4ad80130022 0x8a2710c25b18e1 0x3322711c013001a) (w 0x2442712c3411bc2 0x344374e278afa 0x21be48b80130022 0x276c714c16f1051))))) (q (q (q (q (w 0x29f402249db837a 0x8a461e8b8e9c57 0x4c008800d044e 0xe4c1cb868b192e) (w 0x19c434f4e2b9c56 0x38a60bc8e289c5b 0x89c1148c3d1785 0x18940088013001a)) (q (w 0x2f0e71583470b72 0x331a61ec3850da5 0x2e3c1598e2f9b4e 0x2cf25c7ce2b068e) (w 0xae4715864b0d32 0x2e3e5e18b8f072e 0x2f0e35986af11b1 0x38ae08b81091001))) (q (q (w 0x44009800d10ed 0x6bc02a80749c63 0x9cc14c4e33836a 0x205a139c009005e) (w 0x207a0b9c17302f2 0x42c4584e3582e2 0x1f82715ce2b0fee 0x5271bc1db03be)) (q (w 0x252c7184e398022 0x38ee1c983ba9c63 0xc4a65fc013197d 0x80c1de4e3d822e) (w 0x170c3348b329c7f 0x1bb4585869113c2 0x98c67e4b339342 0x39061318df299fb)))) (q (q (q (w 0xeaa39ac7350b85 0x18c2721c32903ba 0x4a41144e4588b2 0x3754113411f823e) (w 0xc8401983051a86 0x391e17d8301063e 0x1a72392c7250f69 0x2dda724c5bb0b6e)) (q (w 0x147c49488270aca 0x392e00782e28a3f 0xa5a726c2b10779 0x198a727c365062e) (w 0x2346214e5185ba 0x394e15b83bc9887 0x1ad446f826912e1 0xfa42324e558d72))) (q (q (w 0x396611a83529caf 0x351272dc6b91249 0x1d1c6004e5d848e 0x398619a8c009cbf) (w 0x224a731c6b11249 0x2f443da4e658562 0x2f46156872a8f6b 0x2e72058c5110161)) (q (w 0xb541b34b9d8492 0x381e1338e069ccf 0x1632734c1831411 0x1d0c55c863d0d82) (w 0xa62360c7451416 0x24c14c4e6b84d6 0x39be04b8ad69cdb 0x39c604b82450535))))))) (q (q (q (q (q (q (w 0x1a82739c5e50d3d 0x105c3264e758a62 0x27e41408cdc9cef 0x39ee157872a9cf3) (w 0x39f630c84310c11 0x73a73fc2a71959 0x12fa08dc11b02fa 0xc52740c66715d6)) (q (w 0x9ac3064e83847a 0xef41ca872a9d0b 0xa6a743c20918c2 0x8f414b4e8980f2) (w 0x3184155872a9d17 0x107c6094e879d0e 0x19d41a386a09827 0x3a3e2bd89269d1b))) (q (q (w 0x307a36dc1150db5 0xbd453e4c1f8562 0x30445fc4e9185ee 0x2762749c6250dae) (w 0x183c4ea4e958c2e 0x2ae4505863d0b1a 0x2b423a1c7430e8a 0x396c46649d58cd2)) (q (w 0x59c078814095a3 0x16946114e5b82ca 0x5740148ad49d2f 0x3a6617e830302c2) (w 0x193274dc6b51249 0xbc1284e9d965e 0x262c1ad81ba9d3f 0x3a8e2f58d089d43)))) (q (q (q (w 0x14c433e8d350b3d 0x3a3e0fc8e8e9d4b 0x1b52753c27d073d 0xd144f34ea98ce2) (w 0x3aae18086d493cf 0xf7a756c47d1369 0x3abe3268ab708aa 0x170a36dc1110db5)) (q (w 0x1622758c789044a 0xd1c1dd4eb38a22 0x3ade2d2860a9d6b 0x193275cc0eb05c5) (w 0x38ac4244ebb8c2e 0x3abe26b8eae9d7b 0x24c275fc5a519cd 0xcf43954ec18d4e))) (q (q (w 0x9ec14386089d87 0x193c31385f89d8b 0x126c25045f98c9a 0xc7c6b98d388937) (w 0x1b4a250c2470546 0x34ea313c30105fa 0x35cc62a4d399ae6 0x38b420f8a9a98ab)) (q (w 0x107c5fc4d3b94d2 0x3b1e5348e2d1d52 0x19fc54d841f0d41 0xb4c60e483b9076) (w 0x19ba765c5a51d93 0x3b3634886950992 0x1a8a767c4e10d09 0x3b461a185e90a66))))) (q (q (q (q (w 0x3b4e17b82fd063d 0x192a747ce8f1091 0xacc5a0414b8296 0x25fa76ac3410bca) (w 0x3b664b88ed78d52 0x3b6e35586a9127d 0x23e276ec32b0755 0x1a9c4a14cb19962)) (q (w 0x297652e82cc9dbf 0x3b864bf86ab1289 0x3b8e4bf854f1289 0x1a4a35ec6bd1455) (w 0x1b1e3dc83ab0d8e 0x1dda515cd7b0365 0x290471e477784ce 0x4411383249483))) (q (q (w 0x35ee6f28013001a 0xd9c1b6827d0749 0x1b84381817a874b 0x1c0e2e68cdc8dc3) (w 0xa2c66ec28106d1 0x3b9e12d80449dcb 0x253a774c6a712f5 0x1aac49b4eeb8d52)) (q (w 0x3bbe55f83649ddb 0x12dc0bd87050ecd 0xf14276417b81ae 0xa6c02247058782) (w 0xa7c03c823d0ecf 0x88c06a8a5c9de3 0x88e04b8d3081ab 0x11252eccaf06c9)))) (q (q (q (w 0x5645a34d31852e 0x1cec1be4159822e 0x1cee29c8b5486fb 0x112779c6b112f9) (w 0x188430449cf939e 0x3b7e3558ede8c43 0x313277acd370089 0x1aac4144ef781d2)) (q (w 0xda4641836c9df3 0x9a46f84c8384d2 0x196c32e80169be3 0x3bf657680449df7) (w 0x156e681855b1051 0x340e145828313f1 0x2dc277fccaf06d9 0x14161f1850508f6))) (q (q (w 0x3a0a780c0970539 0x3a0e1b68297058e 0x2bfc3ed847d0fcd 0x3b7c779894695ff) (w 0x3c0e0b88b589de7 0xd9a776ceed12ad 0x25fa782c1a50336 0x43c5784ee99dd2)) (q (w 0x11fc4884f078652 0x3c262c5858f0a9e 0x135c785c41f0a69 0xa62786c6a10d3e) (w 0x3c4612d8f0f855a 0x1fda789c0890455 0x1fea5d4cadb1752 0x1fc256dcadb160e)))))) (q (q (q (q (q (w 0x2c1e2728e2b021e 0x1a82711c0111c45 0x1e7278ac67f0692 0x15445ab4f178ce2) (w 0x378453f4b57955e 0x4c008818a9e33 0x1ac435a896e9e37 0x187c6f586089e3b)) (q (w 0x4278fc58104c6 0x18ea790ca71071a 0x185c4b8463b8dde 0x10d430446ef92ee) (w 0x3c9619d8d7a9e47 0x3c8a6eec38d1bb9 0xe3478f4f2384da 0xe2472386d29e3f))) (q (q (w 0x3c9679283209c8f 0x253a781c5511e05 0x21f41b24f278d6a 0x32fe4af8cbe90fb) (w 0x3ca66f08e230c0d 0x3372217c38d085d 0x1ad448d4cdd871a 0xe346ec491b9222)) (q (w 0x2df65be870e9bb3 0x44795c227063d 0x33746fb4f2d801a 0x298c1b3878105ba) (w 0xf742b78a3499bb 0xe3466e4f2f87b6 0x351c5c0814c99bb 0x36c27081009703)))) (q (q (q (w 0x11f43a78d469e63 0x1fb42a787de8e9f 0x3cd602d818a9e67 0x3cde41981711281) (w 0x3ce63c08e2306d9 0x3cee7118f1b06d9 0x15562ac85550ea1 0x156647f86b5120d)) (q (w 0xeac3a883770dd5 0x155637485548dd7 0x1a8a79ecde51e49 0x1ab44a34f3f864e) (w 0x16cc2d7868e9e83 0x3c663c08f189e87 0x8b27a2c5e50d45 0xb746fa8e8114e2))) (q (q (w 0x249408b88b29e8f 0xd946ee8e229e93 0x3aec15d8f289e97 0x14fc39d4f4d8c2e) (w 0x1cee16b887c8a7f 0x162a35ec6c30d79 0xdf20a9c1530a7e 0x8b474040ef81de)) (q (w 0x250a29fc2dd1bea 0x1b0e78e893f0d5e 0x39a249fc26106d1 0x11d40614e69830a) (w 0x3d3e03781b09e3b 0x3d46004800b0315 0x3b9677282630c0d 0x6aa79dc7811e75))))) (q (q (q (q (w 0x3d4e1c5836904fe 0x277a49fc38b127d 0x38e27aac367138e 0x3ce271cc00d0026) (w 0x1e0279cc389071a 0x2c0c84f5785f6 0x1c40d64f598012 0x3d3e1ce8f4e9eb7)) (q (w 0x3227aec04702cd 0x3ec0d64f5f8082 0x3d8e07c815c9ec3 0x328e1ce856b1945) (w 0x6ba796c7811e59 0x3caa7b2c0f90736 0x1ae47a04f2b8456 0x3d9e35c89449e83))) (q (q (w 0xffa7b4c0690181 0x3dae21b84ff0012 0x34527b6c2dd1e49 0x375a7b7c61f073a) (w 0x8a27b8c33b05a6 0x3dce1b28a7113ae 0x3dd60c2818310ed 0xd9c538811d0315)) (q (w 0x38143504f779e4a 0x187c21b86089c0b 0x3de62be8ca304c6 0x24447bdc5811095) (w 0x7c40fc87ca9efb 0x1b542ff8db49eff 0x16842e44f818da6 0x3e16125822c9f07)))) (q (q (q (w 0x39047b64f878b4e 0x11ee23d8eb29f13 0x3ace1a486750d41 0x34a216c6190859) (w 0x25ca7c5ca85147a 0x25ce76d89470d6a 0x3b6e19585070d29 0x22ca5a9cb5312d9)) (q (w 0x1aac4a048bd917a 0x378462d4f8d92f2 0x3e3e2c08e230022 0x24827c8c32b1289) (w 0x1de27c9c8af0656 0x1de6008800d0026 0x3e561ce839b1901 0x4400680130e99))) (q (q (w 0x3e5e0f888248e9b 0x24e443988ff1385 0xe8414481ac9387 0x181c13e8db68743) (w 0x198407589f29f33 0x3ae433049f38cbe 0x15a41cf4eb98cbe 0x1c1e38383649f37)) (q (w 0x3e7665a838d1f11 0x27427cfc6750d3d 0x76441049d187a6 0x3e8e2a888209f43) (w 0x25ba7d2c27b1c45 0x25be5e188dd0d6e 0x1abe49886af1259 0x2f0e21581710865)))))))) (q (q (q (q (q (q (q (w 0x3e9e3c080131d01 0x235c46d8def11bd 0xe5c1c98de09bdf 0x15443998c789f53) (w 0x7640f187ca9f57 0x8d41c98d1a9f5b 0x25c435a89449f5f 0x3ece019815e9f63)) (q (w 0x3ed64b286b51279 0x3e9a7dbc7811d01 0xc143304fb98afe 0x13bc0b04fbb85ee) (w 0x2cc22d4fbd89f6 0x37847dc40b3817a 0x116e1bf8c5e817b 0x3ee642986a910b5))) (q (q (w 0x3cb262fc39318bd 0x8d41604f2d8026 0x3eb463d87cc8583 0x28667a08a1898f7) (w 0x3eb635986ad12f9 0x3eb447086a711b9 0x248c3558e269f5b 0x3f0635587de9f7f)) (q (w 0x3f0e6f08da31e75 0x378462d8da31c45 0x3f16355893c9b47 0x20aa7e0cfc10fd9) (w 0x7645ab4fc783aa 0x8d433c8d1a96af 0x3f2e1c08e529f93 0x3f361b38a710315)))) (q (q (q (w 0x1b527e7c2b90771 0x7dc4794fd19e1a 0x1ae446e4fd3901e 0x77c3fd4fd58d62) (w 0x1acc4a14fd783ca 0x1fc27eacfd5119e 0x1fe27ecc1e503ee 0x20427edc8030d72)) (q (w 0x22a27eec8030d62 0x54a7efc8b30d72 0x3eda0a9c10b0a12 0x21d27dbc0131bc2) (w 0x3f860098011001a 0x3f8e0ef81d90fdd 0x3f8c3f881eb102d 0xee415e821a9fc7))) (q (q (w 0x25743a64fe58776 0x1ffc28989208e9b 0x3f8649d8fe092bb 0x1f227f3c51311bd) (w 0x257423f87eb0a26 0x20a7f4c58b0b1a 0xadc71f4083867a 0x3fb67118bf69fd7)) (q (w 0x1f727f7ca631bca 0x38e27f8c80103ea 0xe5c7f547e38fc6 0x3fae06e80fe9c73) (w 0x3fce5df8281182d 0x3fd640a851312fd 0x347a7f3cfe70ff1 0x3fde2c7858b0a9e))))) (q (q (q (q (w 0x3fe67f4854f1fe9 0x3fee40a85091269 0x26527fbcff91fed 0x162c2c6895d08fa) (w 0x7d43f8495d8b0a 0x77c3e4499583c6 0x32fa4cac9950f9a 0x60452f4ff98d4e)) (q (w 0x6c426f80fe94bf 0x8346024ffd8356 0x36de30b8db69fff 0x2cd2800c3811c81) (w 0x341c7845003805a 0x3fa47fb8f33128e 0x2dd61068b749e13 0x8b2712c3391c49))) (q (q (w 0x221a799c12f026a 0x1ab44bf4fe99ff2 0x16dc2e94ff791be 0x401e136860ca00b) (w 0x2c8a7e7c3971f9d 0x379a804c781001a 0x1e026f3c011001a 0x229468d500b872e)) (q (w 0x2cae1cb8b2a914b 0x403646586b91221 0x235c46d8d0b0fa9 0x1acc640500f91be) (w 0x34344675011997e 0x404e0b888ce9a1b 0x4745af5015903e 0x2dfc4cb882896bf)))) (q (q (q (w 0x1de64168778a02f 0x1fe280cc04702c9 0x1074024500fa01e 0x3742024c0c1018a) (w 0xa3472240c1851a 0x37461838f30883b 0x24fa583c30b160d 0x15f47df493f830a)) (q (w 0x3cc61c78f949c8b 0x156a08dc1fb0235 0x38c6ea41fb8d76 0x337611a8cdc8ab7) (w 0x2ac26eac93f1ef1 0xf5c4c34ab19b4e 0x376e11a8dda930f 0x3d2a751c3d51d45))) (q (q (w 0x7545e14f4b8b72 0x17e611b85f89787 0x3a4a7bcc2371f39 0x369c0a54e93846e) (w 0x261e20c89868297 0x3c0a757cda71d5d 0x7c43b04f0383b2 0x3e560ec8faa8ec3)) (q (w 0x3502749c39d1d25 0x4b41144d4187aa 0xa047114f9d8262 0x3efe3c08fec9f57) (w 0x1fe23bac5dd0ee9 0x36527f6c7d503ea 0x1092160c3930582 0x9ec1384d9587c2)))))) (q (q (q (q (q (w 0x38ee19c8e3aa037 0x40261c28a632011 0x1f7a70ace1510a1 0x2dfa80ec7d50d72) (w 0x284472b4b7f8216 0x408619c8d18a03f 0x200a3d3c7a71199 0x408e42587df03b6)) (q (w 0x3722812c1d518f1 0x1a7a813c38106fe 0xd0417b83051daa 0x40a62408e569dab) (w 0x3892815c70511f9 0xa2c6e04e258702 0x4c1138ce6a05b 0x3fba817c00d0022))) (q (q (w 0xe146f983bd04f6 0xf743ce4fef9c76 0x26a44dc50318b76 0x5c40dc49a99a9e) (w 0x3d9e7b388de8373 0x2336466850711a1 0x2ac2819c4a10089 0x3f1c42645f38be6)) (q (w 0x38ba63dcc7b0fc2 0x38be02282b3164a 0x3f1e4ab85071269 0x23421cac3951495) (w 0x20aa4d9c8df1366 0x26243b54a4b83a6 0x40d612f82988ed7 0x31aa81bc2ab0771)))) (q (q (q (w 0x1ae449e4c6b8672 0x1e04330503991ae 0x2cac3698de10b72 0x236c3ba88d6a077) (w 0x1dd43e6503d91be 0x25423bac859109a 0x40fe4bb892f0a0e 0x19a436b860f1351)) (q (w 0x6e60dc8df8a083 0x253a6fcc8cd11bd 0x1e02821c8d10d6e 0xe5c72950459ae2) (w 0x411e16d8e109ca7 0x412618f829106c9 0x4122825c25b1c45 0x3fb481e50499bca))) (q (q (w 0x38427f6c7d51fce 0x2147354e1185be 0xa6413f80489cd7 0x3f5c7ec8842a07b) (w 0x413e0fa87d6a09b 0x414646381f70ff1 0x3caa829cae31931 0x269282ac22d19b6)) (q (w 0xe3478d424f849e 0x99c6f9836d0712 0x1ad44744f1b85ba 0xd9c16d8228a0af) (w 0x1ac4488505986d2 0x413c3fd505b923e 0x219c35c8874a09f 0x3e867d0884290cf))))) (q (q (q (q (w 0x417646386b911d1 0x23a282fc4b90cc5 0x79440b4fa39f46 0x3e867d0906183e2) (w 0x2b560b08ad502b9 0x418e43481e50e79 0x2502832c1e520b9 0x1e0a833c8db0d72)) (q (w 0x57a834c1870312 0x21b41ef506b843a 0x41b63558a1e90db 0x2e3209fc61b027d) (w 0xbec62940eb81d6 0x314e67588e4971b 0x23d2760cec11269 0x3a4333506f8d62))) (q (q (w 0x11ac21b507181ce 0x7e40fb87c888d7 0x41be83788e8a0e7 0x356a83ac1e519a9) (w 0x2aec2b65065a0ca 0x20840f787d6a0ef 0x7944764f7f9efe 0x410436a5079909e)) (q (w 0x412e825829ca083 0x103e1e9861d081d 0x199a82fc67720bd 0x109283dc2df097a) (w 0x16e432440438086 0x401430a44258b6e 0x401630789c08c2b 0x3af283eccaf0c0d)))) (q (q (q (w 0x37ac3064b07960e 0x19ac618804a9d7b 0xa1403b404b9576 0x3a5e11e8e96a0ff) (w 0x199626884dd0cc9 0x402840c267189d 0x420e0af816505fe 0x193256dcadb1155)) (q (w 0x75c3e54d499a92 0x38dc426508583c2 0x1124cac995100a 0x7944784e378566) (w 0x7944745087929e 0x1f7c0fc88e8a113 0x4226844884aa117 0x3ad2843d08710a5))) (q (q (w 0x75c41443918722 0x74c4214eb59096 0x1fba846c8210ff6 0x323c474508f83ba) (w 0x424603d89f0991f 0x263a849c32d18fd 0x3682721ce430212 0xf542b64da18b6a)) (q (w 0x19d45d1509587a6 0x20140f987e0a12f 0x115483b5073a0e6 0x217a83bc6130b4a) (w 0x3f82399c47f0e66 0x113c40c50998576 0x31d284dce371033 0x3b1440c4c75889e))))))) (q (q (q (q (q (q (w 0xe44718509d8892 0x2c0718a3aa13f 0x428625e82e29477 0x375a31ac0e30c69) (w 0x392458e50a38686 0x1a742e5865e963b 0x19841a390a0a14b 0x428654386a10cbe)) (q (w 0x3002847c1d7211d 0x11f44a050a7864e 0xe546f050a99222 0x1f6a855c20918c2) (w 0x42b6472884703c2 0x23a441481f1126d 0x20ac0eb884ca15f 0x27627d0cfa111d6))) (q (q (w 0x383436950b186aa 0xc9432c8e5d13ea 0x4ac1238de31bc2 0x6ea706c0451ee2) (w 0x13e42e94a339466 0x39762da85b71556 0x3042859c2b51821 0x306c2b750b58c2e)) (q (w 0x42de30985a508aa 0x42e635c8577126d 0x2ac25e7c3d3179d 0x2b3a85dc617056a) (w 0xcbc03f807d019a 0x1c241d589db0332 0xa941508747091e 0x351c50782ef0f0a)))) (q (q (q (w 0x11485d894108fa 0xdc47148733203a 0x251447488291096 0x23fc49c88731222) (w 0x15fc1aa85490d72 0x3362c28f41216e 0x1ae4488814d1281 0x58c4ae877f1572)) (q (w 0x108c27d878105f2 0x2d8c3308ce50bb6 0x187c3648c231356 0x169460583f30c1e) (w 0x15a41ef85490c26 0x42e4066856b1b42 0x37820cccf412162 0xad485a432f8cf2))) (q (q (w 0x42f615a80448e13 0x42fe1aa8733203a 0x1ec02290b32039 0xd5485f83591402) (w 0xe747f050b3853e 0x40c27f84450736 0x185c85a8c0f2166 0x42ce2bf884b1222)) (q (w 0x10fc5f9879f0b61 0xfac7788a15037a 0x1e342d085c10b86 0x2ae4150814d0c1e) (w 0x1d3c2478a851312 0x17743c2877b0efe 0x212c85989411a8e 0x24444a288e9127a))))) (q (q (q (q (w 0x66435c88ff10e6 0x15ac2b48da107be 0x152485c857f019a 0x42c42fb8f410d76) (w 0x23a40f888288333 0x22411e803887d7 0x16c635c8936887f 0x6642bf90652171)) (q (w 0x413c475419986aa 0x18d44ff479fa0e6 0x429427f463589f6 0x11246188f6a942b) (w 0x34543138f29157e 0x2f3c85b8b1d0c2e 0x15dc3388e4914d2 0xdbc307844497e7))) (q (q (w 0x1d1c55c83ab029a 0x25046a387850efe 0x16c435c891111d2 0x1a742ed8a69064e) (w 0x41342d844458ce2 0x3dbc78c8f15088a 0x2fe42f5841509fe 0x18d48588bf30ad6)) (q (w 0x392434e85770afe 0x15240cc867114d2 0x367a0cccf4106aa 0x38c27f85cb0ba2) (w 0x2aec82f8e9105c6 0x15dc15988190ade 0x199a222c355008a 0x11142d38c891476)))) (q (q (q (w 0x11162bb8bcf06aa 0x1114268909b0add 0x11162bb8f410332 0x417c1c98a3b05c5) (w 0x30c62b78d3d09a2 0x42dc30b8c751622 0x3cbc0cc8355088a 0x11162bb8bcf1e82)) (q (w 0x183c62f8a4d1e51 0x2ae4401814d0426 0xbbc3ef877f0212 0x11f471487331a8e) (w 0x22cc49e85dd03b2 0x24dc41489411096 0x3cbc35c8911128a 0x15242bf90b1216e))) (q (q (w 0x11140228f410aee 0x39344ca44458332 0x25764ae8d9f83a2 0x1e3436982b9065d) (w 0x2a9a197c617216a 0x1e143bd8aa79d42 0x367c4ae8109065a 0x212c49b89451006)) (q (w 0x31845268fe092bb 0x1141cc895d0412 0x2fe419786b91166 0x15ac1cc90b11b42) (w 0x6647a08549088a 0x3522222c57f0aee 0x3ea43c08d451a7a 0x2aec82f85a7048e)))))) (q (q (q (q (q (w 0xacc68988190ade 0x1142bb8bcf1e5e 0x34f24aecf4106aa 0x185c588878d1f52) (w 0x3cbc4ae90b718ea 0x25762bb8bcf1e82 0xcfc7b890450641 0xcdc5674d498256)) (q (w 0x26d403e82770662 0x276c31c8105020e 0x35242478ab91fb6 0xbbc3c2877f0e9e) (w 0x351c71485dd008a 0x212c49e81d908fa 0x251449b88291282 0x23fc49c88731222))) (q (q (w 0x257485890b70d72 0x3d041aa85491e5e 0x11142bf85770332 0x369c7498cc684ef) (w 0x2fe2198c2b31a26 0xe642b58da1065e 0x3d041988044865f 0xcc613b84450332)) (q (w 0x8ba31cc5a51bc5 0x26d46e3874f066e 0x1b9c3a983ef0bba 0x5dc0ba81070dbe) (w 0x1ec42f81bf08ca 0x307c2478a850fbe 0x101402287850ef6 0x2fe423e858903be)))) (q (q (q (w 0x25044258d071006 0x24ec4888945126e 0x1ae447f893910e6 0x9dc1cc8b730662) (w 0x13942bb857f088a 0x41e7a081990a92 0xf7c268863509fd 0x169c22a85e90b96)) (q (w 0x37847d48b2b1a2a 0x392434e90a1068e 0x664083867114d2 0x288a083cf4106aa) (w 0x3e5c47241998a36 0x2f3c85b8c74845f 0xcc635a895a84ef 0x26d449e8d6d13b1))) (q (q (w 0x24dc06690b0866f 0x164c2bf8fa10d72 0x11f419b40cd820e 0xebc14f8eaf1282) (w 0x162c19a87850e8e 0x23a449b90891006 0x26b435c8911128a 0x1e64066856b17f2)) (q (w 0x13bc2c9857f1556 0x14047a083550a92 0x15ac13b40cd820e 0x10f43cd43379842) (w 0x1aec85b856f127a 0x2ae42fb88731272 0x16243be89a10efe 0x24dc2a4891108fa))))) (q (q (q (q (w 0x26e457d89b087df 0x2fe46b6893d0bba 0x1df44d083ef0732 0xcdc4a0847d0b12) (w 0x25140cc89372162 0x33435c893b1222 0x135c2808f410a92 0x11f47e940cd820e)) (q (w 0x162c2c4822f0333 0x15bc2278eae845f 0x20a40f58a73053e 0xdbc49b85490a02) (w 0x3d0433884d7192a 0x33429288030a3a 0x34ea1f7c8e9020e 0x1e143a38c01064e))) (q (q (w 0x140447483ef045e 0x24dc292880306de 0x19c426b8c950d72 0x15247a090b1216e) (w 0x8be08380cd0a3a 0x8bc59583931fc1 0x147426b8c950d72 0x41c0668f410ce2)) (q (w 0x36845fc422fa162 0x1484858822f0ad6 0x3367a08107019a 0x423c3f881e9102d) (w 0x15dc2b84107a11a 0x20e40eb88f8845f 0x209463c884687df 0xb5c12d8780888b)))) (q (q (q (w 0x69478283690a37 0x1ddc40d41a58336 0xda428d83668a43 0x15c61248c408a37) (w 0x2cd231ac9df1105 0x8a236fc24b026a 0x37cc5f880610306 0x1e6e0c1822c8ea7)) (q (w 0x206e1fd82490bb1 0x277c0c1822906c9 0x14863bb852112b7 0x1d4a3cdc1850f35) (w 0x6144ad495d8dbe 0x26c649f801092b7 0xeac14f836f1995 0x11542248a7a9557))) (q (q (w 0x2bee09f8780959f 0xa7c3a38ad91995 0x7946a3874f0f0a 0x25fc6d9885b0656) (w 0x3e3447c8957118a 0x2b662bf8e450d56 0x2b6466283831995 0x198c16b82e115f6)) (q (w 0x368426884dd1ca2 0x15dc83b8acf0ada 0x25cc117854904d2 0xcac5994ad99432) (w 0x2b6656c80449657 0x2cce1ed83dd0ad9 0x2dce26884dd1ca1 0x6946f08cd71ea5))))))))) (q (q (q (q (q (q (q (q (w 0x2aec5fa866305c2 0x15b426884df09ba 0x6965998269159e 0x134426e8bf51c35) (w 0x310616b899e9803 0x286411781a50089 0x335e4b98ad90aee 0x15b428b84dd1639)) (q (w 0x112599cb33212a 0x335c5998d3b959e 0x25cc83b8ad91432 0x2b3c44a4ad98aee) (w 0x2bec44a4cd78ada 0x134426e866305ae 0x425449d8c750ada 0x9a4745456da0ee))) (q (q (w 0x1df444a829f1656 0x11f42ee8d4717be 0x15fc844856d1282 0x15dc83b8937127a) (w 0x25cc2a488e90656 0x22cc06688cf1222 0x1d3a57dcad9128a 0x42ac6cf8dcb053e)) (q (w 0x12c2ee88950706 0x24dc49e856d1282 0x15fc2bb909520ee 0x25cc117854915f6) (w 0x33446789111276 0x2cca025cad9128a 0x41dc44a8acf034a 0x25cc117804b0aee)))) (q (q (q (w 0x12e0668ad9119e 0x12c5b9857719ad 0x3344b98ad9119e 0x69603d87d48097) (w 0xdbc117c3291cbd 0x162c64a87f90f0a 0x152428084d70a4a 0x15b6468881f03e2)) (q (w 0x1f5456ccc1f0089 0x236435a88ce95f7 0x14443a386ea9667 0x1e1415082a50a1e) (w 0x17746a3874f1366 0x152421e827711b6 0x234c465886511aa 0x207c0f888df1192))) (q (q (w 0x12c85b88d711a2 0x17745c046eb819a 0x1b4c307861711b6 0x135c51d82e305ee) (w 0x15bc26884dd20be 0x42dc0f888d70dd6 0x12c2a48bcf103e 0x27642bb88d11196)) (q (w 0x237c45488c70656 0x1c2402246eb819a 0x282c2c6847f0faa 0x42d414f83af0e8a) (w 0x3a5c6f7470991a2 0xdf417482f1061e 0xebc1d582a1054a 0x1df43a387391342))))) (q (q (q (q (w 0x1c2446d8d470f0a 0x2fe42bf884103ca 0x231c19586eb0326 0x235402586bb0a92) (w 0x276446988cb10ca 0x15dc46888df1152 0xcdc61842e9819a 0x235430b82771622)) (q (w 0xba402590b7179e 0x1bae066857713b2 0x4444c486e71d61 0x1dec03e807f1de2) (w 0x351c7ca82ef0e9e 0x1bac46d847d0bba 0x15fc420817103b2 0x152440f90b711ae))) (q (q (w 0x233c432804b0ca2 0x27642fb88c91196 0x15dc46888df1152 0x151439946e7819a) (w 0x2bec2a2c4a503c6 0x1b9c1cc857f1082 0x233c025854905d2 0x3342bb88d11196)) (q (w 0x1d145b58eba85d3 0xe7c1d582830dcf 0x185c68a862706de 0x7c45348b1d064e) (w 0x15245e7881f0ada 0x15b6463867111a2 0x183c8288b8111b5 0x189c1a485db0bd6)))) (q (q (q (w 0x145c6f08a690d3a 0x15b42b58bf91ede 0x234445488d50a92 0x15b675b860b0ce2) (w 0x2c7426b8fa91929 0x1bae5c78671179e 0xe6476383472075 0x182c75b856d0dd6)) (q (w 0x15dc4ec82e90ce2 0x12c06688d51196 0xcc6198893a85d3 0x1ba22b6c6b511e1) (w 0x1d4403e807f0222 0x143c2888c790376 0x214c4a7898b02e2 0x1ad439f887b12b2))) (q (q (w 0x20644d1829f075e 0xcac21e844f08aa 0x45408885fa8dd3 0x6ec63c847b0b1a) (w 0x1cfc3a2898b1416 0x2cf470f447b82e2 0x253c23d83ab06de 0x1ad443d895910a6)) (q (w 0x130c26e905f05ae 0x15642bf86e90ade 0x20c223dc32b0a92 0x15b47d8847b0d6a) (w 0xba4025857f1f42 0x1f7a23dc91b0aee 0x1634173847f2132 0x1ecc4d08a0b1d9a)))))) (q (q (q (q (q (w 0xebc24a87410e8a 0xa7c2ed85110a1e 0x115440c86491346 0x23fc2a4843d089e) (w 0x35cc4ef42e79272 0x1f7c02283fb2132 0x8f4081847f09fe 0x282c4f083110b1a)) (q (w 0x24dc39f8745031e 0xb5c16389450656 0xdbc59e8fe08bf7 0x135c16b85fb0756) (w 0x15bc26884dd20be 0x23a449b832b05ce 0x3e8448d847b128a 0x1aec32885490afe))) (q (q (w 0xb9e2bb82e90096 0xa8415283770dc5 0x1d1c36d83af0756 0xbbc7ca878500fa) (w 0x25b40b8847d1a8e 0x21ec4ac883110a6 0x3ec41958f270d6a 0x11ee2ac8fa10ada)) (q (w 0x5a44f08ef10379 0x8a40658c63059a 0x1b8c2b882670e52 0xdbc1bb87df1996) (w 0xa7c15382a1054a 0x123c39c83af0756 0x351c44a87850e8e 0x212c4a089370656)))) (q (q (q (w 0x21cc414894511d2 0x11ec7d086511272 0x1524173857f1236 0x22f42bb82e9019a) (w 0x20c40f888f08197 0xcc45e7886c85cf 0x169c60d856f089e 0x15c62bb804b0196)) (q (w 0x270a23dc57f08f5 0x1a541bb85110a1e 0xa943a389a10756 0x1d3c3c2877d0542) (w 0x24dc2ee832b1a8e 0x2514474893d1282 0x3c9a23dc47b1052 0x11ec85786b505ce))) (q (q (w 0x169c60d856f087a 0x32c2b8891b0096 0x32e45e85490aee 0x11ee0258577216d) (w 0x143e40b81ed0f99 0x350421b82b51cd5 0x144630b8b1114f6 0x1e414f899d0889)) (q (w 0x15c613489cb052e 0x15c411e873513c1 0xb1c288891d0bba 0x15bc55d905f0b42) (w 0x22bc48c8045159e 0x2f3c48889211f26 0x1122b8cf2f0afe 0x2f3c13b856f0a22))))) (q (q (q (q (w 0xeba13bc04b1e5e 0x1c4c27f45119556 0xc4411e81031396 0x144439f818f13c2) (w 0x3f0a2fdc2690656 0x1ccc03c87eb1e22 0x255423e81711f2a 0x251441b897710b2)) (q (w 0x135c16382d70bf6 0x2b3c2b784d120be 0x15fc5e7804b0a92 0xa7c5e245fb808a) (w 0x17747ca874f00f2 0x22ec45f883f08fa 0x22cc461881d116a 0x15fc2b882770bf6))) (q (q (w 0x11ec174804b0a92 0x3e822b8c5770196 0x15dc2b885fb8afe 0x1e4576888c8ae3) (w 0x11f43a78f95053e 0x9dc42188f30bba 0x239447485490afe 0x23ac47b88ef1042)) (q (w 0x11ec17485710bf6 0x2032065c5770196 0x20fa13bc965136a 0x1c1a23dc8b503ca) (w 0x3f24006825b1a8a 0x92440d8dfd0bce 0x15c61c78a630a42 0x3c9c49b45fb808a)))) (q (q (q (w 0x1d2c396800c8db7 0x11f413b46e38b4e 0x1f9213bcb530d6a 0x15143be8b2b087e) (w 0x25b44b28d470bba 0x4a401f8d5f0d6a 0x9de1fa832b04ee 0x1d1c4d080ef0755)) (q (w 0x1e143be82a1054a 0x25042ee8d470e9e 0x9dc49c8873127a 0x1b8c36d8fb10656) (w 0x246c29081930d76 0x298c5fc80cd0bf6 0x12c2b3838f0afe 0x22f42a482e90196))) (q (q (w 0x1d2c00640ef808a 0x15c404485a71e22 0x1141c78a630a42 0x159c07789dd04ef) (w 0xe3c5318bf90afe 0x3be02580cb05d2 0xd94150c2d70f01 0x1141c782a584d2)) (q (w 0xe3c53180ef1baa 0x3be02580cb05d2 0x10ac25282770fad 0x210c47588e511e2) (w 0xa9402242778afe 0x3bc47482771baa 0x159c2a48a6317f2 0x12c17480cb071e))))))) (q (q (q (q (q (q (w 0x346c45286f68197 0x1ad440140ef870a 0x164445e4277901a 0x2fda152cfb104ee) (w 0x196c1fac38510fe 0xa8482f442b897a 0x298c1db88190ade 0xede1c28fe5158a)) (q (w 0xef459682b30e75 0xe147f28ac5076e 0x35521dbc57f0aee 0x86c02282b106a2) (w 0xe141db8fc9165a 0x15dc02582e90196 0x33342d643b78afe 0xe1453e82b3087f))) (q (q (w 0x16461558f3a894b 0x3f242c8843f1aa9 0x298c1db8045094a 0x12c17480cb070a) (w 0x15c437143b78afe 0x298c1db8bf90a42 0x12c17480cb070a 0x2bfc152443f808a)) (q (w 0x19a40e8820d0db6 0x10fc7e480ef165a 0xe141db85770a92 0x3be02582e90196) (w 0x1d5402283950b59 0xba41db80ef0412 0x1642077c04b0196 0x9a45fb8ccb05ae)))) (q (q (q (w 0x1812152c38514c6 0x306c2b7844908aa 0x32c1528044876f 0x3bc2bf804b05d2) (w 0x9a41508bf6854b 0x189a150c38514c6 0x11221fc74b0bfe 0x3bc1528dd50542)) (q (w 0x32e06582e90096 0x25443f08bc31099 0x3be49b882b129e 0x3cea152c4d71801) (w 0xa9464a8389071a 0x15dc797857f0ce2 0x34541438cca854b 0x11479d838d04b6))) (q (q (w 0x3cbc15285251e2a 0x32c17485770afe 0x13bc4ff42a58096 0x15fc7a881368ae3) (w 0x325458e84d1142a 0x30946388577179e 0x29a41a3834b1f56 0x30f453184550a2e)) (q (w 0xba41528b8f070a 0xa9602580cb0ce2 0x22943798ccb0089 0x298c28b869d0bd6) (w 0x385a2c8c671071e 0x1644305861f0bfe 0x298c5fc856b1d8e 0x15a42b38b27071e))))) (q (q (q (q (w 0xba406582a50ad6 0x1846f940cb8096 0x189c79d42a597e2 0x21b402282af1c26) (w 0x15fc5b982dd1032 0x2e7a174c455089e 0x3c6c59a84fd1e66 0x3c822b4c57f048e)) (q (w 0xb745d5459185ba 0x17ec097818a8bf7 0x15a472385910c6a 0x3cbc2bf86df1c1a) (w 0x15dc2b78455179e 0xa940c5456996e6 0x41ec5c185ab17e2 0x15bc17485690b4e))) (q (q (w 0x15dc2bf8f2f179e 0x32c4ec8b730096 0x1d4c64e804485d3 0x276416e82e9071e) (w 0x112174c0cb0096 0x3bc46784569a176 0x17747ca877b0e9e 0x15a446d847d1a8e)) (q (w 0x168446b87330faa 0x207c1db90b702e2 0x233c174804b0a92 0x21040f288df1196) (w 0x231c2bb88d10afe 0x176c0864569819a 0x26ac30788db1fce 0xfcc3098c0b1c1a)))) (q (q (q (w 0x234446580cb0096 0x13fa2c8c0cd0aee 0x1fe40958dd70cba 0x303c3c68327066a) (w 0x152430b8709066e 0x232c46a80cb0096 0x15fc42081e511be 0xcde066857711a2)) (q (w 0xc9414d82df1e25 0x3ccc2d085c3047a 0x11430789eb0f1a 0x262455c829f029a) (w 0x1dec3bf874f0faa 0x236c6a385dd0a8a 0x2fe42c888d7066e 0x21040f285690ad6))) (q (q (w 0x231c2bb857f11a2 0x235446788cb11be 0x32c02580cd0a92 0xe34720433785d2) (w 0x11547238f3a8ad3 0x15a45b98f2f0ade 0x15fc2bb804b0196 0x3e2421f83528b23)) (q (w 0x1d4c6f981351bea 0x16442b5838f1b42 0x32c02582e9066e 0x36ac6cc8d3885d3) (w 0xcde30b82b30e5a 0xc9c14f823d1a71 0x17744da863f0b86 0x235c19b88db08fa)))))) (q (q (q (q (q (w 0x232c1db90b70b42 0x1dfc55c877b1312 0x1fe40ef8fe70b16 0x235446f80451a92) (w 0x15dc468857f1082 0x12c46786b511b2 0x152406680cb05d2 0x3fb45e6900e866f)) (q (w 0xcbc1cc8639183e 0x23440228d49066e 0x233c35a88d90aee 0xba402580cd11aa) (w 0x14dc27f432f8196 0x269419f85a70ba2 0x10ac823812f20f6 0xb7464a8bcf07ea))) (q (q (w 0x3fba097c38516e6 0x15dc2bf812f1e0a 0xcbc16e804b05d2 0x4d4804412f8196) (w 0x3c144ae87531c76 0x4bc80082690b22 0xcbc16e838517ee 0x4be065804b05d2)) (q (w 0x3dbc28b8a031901 0x2fca174c8d50ad6 0x3aec4f587991e66 0xedc09780cb056a) (w 0x11402586170aee 0x32c09782e911aa 0xe7a197c0cd0096 0x13bc64a8abf0a52)))) (q (q (q (w 0xcbc58e84d7180e 0x41840b887330faa 0x23445e790b71082 0xba440f85770afe) (w 0x233c46588c713b2 0x32c066854911aa 0xba6025812f0ce2 0xcbe1c4838d1bc1)) (q (w 0x329436f822d054a 0xcde3388e51097a 0x386453484f30641 0x394419b85a70ad2) (w 0xcde3388ca505ba 0x34541c983971901 0xba4543851708aa 0x4bc338833711aa))) (q (q (w 0x12e066804b0196 0xc82065d0850a1d 0x3366bd8de519de 0x1c7a097c02d1a09) (w 0xa6402242e99c12 0x38ac583883e866f 0x10ae2da8b2e876f 0x10fe3ce86751f4d)) (q (w 0xa1c34e86751f6d 0x39247518ca70bd6 0x143e157804489e7 0x13b229bc9eb0089) (w 0x100c021456b9472 0x288c58a84f28087 0x158c3ce85b50856 0x288a201c6710abe))))) (q (q (q (q (w 0x1474724869d0bd6 0xa62201c6710806 0x26c14d442b9d3e 0x1e32279c2511ae6) (w 0x1a8228ec4970c82 0x10ac14b45918b36 0x6ec4cb8e348857 0xe141a389848bf7)) (q (w 0x1ec0df46359aaa 0x19061348ebc8c73 0x2e2a371c3010699 0x32dc45146e980fe) (w 0x1bce14f90328dd7 0x1bde1d683ab064e 0x6f2383ca931145 0x1c260b78c91131a))) (q (q (w 0xeba389cdd70435 0x23c3f447338e86 0x2400781388e6b 0x131c06b8acc8273) (w 0x1cee3af85a881af 0x2db23a7c62518e5 0x6ea3a8c75f050e 0x33e0828145019e)) (q (w 0x6d2082c1a10185 0x6245f647558172 0x203666188a28f67 0x268439f82411635) (w 0x206619a870d1316 0x1c2a436c73f17b1 0x1c94166470b88fa 0x2ddc2cf47258cde)))) (q (q (q (w 0x111c235487f842a 0x2366289858a88d7 0x12843c2822f1181 0x2fec451858b053e) (w 0x237441a81f70aa2 0xe241cd82fd11ea 0x250c1b78cbf0726 0x136426b86d50f4a)) (q (w 0x14ac1ef89531022 0x8be4af8501162a 0x215a250cd5d1fa9 0x20d44988b570b02) (w 0x14045fc89430afa 0x228a4a7c3d312be 0x5e403384850e6a 0x11cc2c0885703be))) (q (q (w 0x24c420c8413021e 0x14ac28b822f1022 0x32fa0bcc95f0a02 0x23740bc861d0942) (w 0x215a39ac9430f4a 0x228a4aec58103be 0xca4520496594f6 0x18d442b88f513e2)) (q (w 0x8f403c8c390b02 0x104c64985ff08e6 0x204449886cd0832 0x18742958517045e) (w 0x308220cc8c112be 0x10644b244898912 0x185c244875e8833 0x1cd44a781788913)))))))) (q (q (q (q (q (q (q (w 0x12244ba841911ba 0x1c1a0bcc8c112be 0x8bc0bc841f0826 0x5e64af8b1512a6) (w 0x23d41cc888b1b89 0xa7c5ab8a2f106a 0x228c54982991182 0x11c42c088570216)) (q (w 0x180c11e895d12be 0x107c2098c930bfa 0x2c544a985010d9a 0x145c498852b1022) (w 0x3f52117c17912be 0x2cec30f8cbf1132 0x5e41178c0707be 0x2afc65f417992be))) (q (q (w 0x1b5c69d8fd4845f 0x10c430e84a1045e 0x34820bcc94302f2 0x8be4af8cbf1bca) (w 0x29ec56787a9086d 0x187c42e8cfd085e 0x16a42388a948827 0x187c67e841314f6)) (q (w 0x1b0c134822f04d2 0x228c117cfd51de6 0x122676885a88833 0x3c42250c2451395) (w 0x12b47284517810a 0x3c04049822a8c6b 0xb6c070836c8e0f 0x1cd61348c4e85b7)))) (q (q (q (w 0x18d23afcd010021 0x91c2ec46358cd2 0x181c30d8c989117 0x237619d83209133) (w 0x15e43c685630dad 0x348c3bb8640929f 0x3d52320c5790af6 0x92c5c9495b92b6)) (q (w 0x12b42598c9e92bb 0x25b6625804492cb 0xb2e165816f02b1 0x1a844d2c2fd0da9) (w 0x189c35049b38cfe 0xa2406449b58cfe 0x1d3c6e442898506 0x27c622484369387))) (q (q (w 0x2856008800d1b85 0xabc57a4a3b98ee 0xbf413e8e229483 0x33bc4c24a878d42) (w 0x2aae1238044952b 0x2922562cba915b5 0x29ec0224a4998a6 0x2a365468462959b)) (q (w 0x234256dc50f0c99 0x2bee49b8af58d72 0x23ac46887c51055 0x405c2fd88ce960f) (w 0x2c1c1d58fa2964f 0x2cee30b8d3c960f 0x2dae30284470f19 0x33325b9c38d2019))))) (q (q (q (q (w 0x2dcc6f04b8b855e 0x40325b9cd150c4e 0x19c4330860b05ba 0x4240ee8a2e8c17) (w 0x246c305905a945f 0x17fc70b900c9727 0x16a45348b730c3e 0x182a5b9c91b1726)) (q (w 0x33bc350460b8b4a 0x416a5d5c67f1727 0x182e5b9891b0c16 0x25aa5b9c1dd1c85) (w 0x1aac4914bc39f8a 0x246a5e6c911178b 0xcd43ff4bd98af2 0x2fce134851097db))) (q (q (w 0x217433b88711f6d 0x1aac3588923123e 0xf7648883dd1236 0x21c65cd84110ba5) (w 0x10441fe80311395 0x1ac448f4b9b8ba2 0x24445ec85a517f7 0x20f44384bd98af2)) (q (w 0x2f662bc857717b2 0x2174600c74b10dd 0x1aac3588923123e 0x1654488900d1236) (w 0xbc04d4c0b8af2 0x9f457b89eb052e 0x2c947d4886f1642 0x169c2ce857b077a)))) (q (q (q (w 0x303e2bc8bd91816 0x3e4c3d1876b1a71 0xa9c5ef863f064e 0x15ec60788e5215a) (w 0x2f6448c85dd08ea 0x302c2d08921123a 0xeba3b5c5790fb6 0x177c47290ad1f26)) (q (w 0x248c42e8e170542 0x4034355823d04d2 0x1e8c3a389890b86 0x1dac14f863f0f5a) (w 0x165423a89110af6 0x248448e89190bba 0x16a42d385a10af2 0xa860228bd91816))) (q (q (w 0xa8469a83dd2019 0x15e42bb89170b2a 0xf7610c8d2a8543 0x75c3ca848f0889) (w 0xe3c2d088250b86 0x332c62d823d00f2 0x9a473582970532 0x248c1ee88e51122)) (q (w 0x1774806891b0d56 0x24842bd88471222 0x3e9a1eec29f0af2 0x247c2d2874b19fa) (w 0x246c35586b11246 0x244448b8577201a 0x15e41ee89190af2 0x21bc1c0900c87bb)))))) (q (q (q (q (q (w 0x15e410c83bd164a 0x1dae17e886e888b 0x247a5ecc5671789 0x1ac467789231f02) (w 0xc04806891b0d56 0x262c5d64c0b9222 0xebc3ff88250e7e 0x83e0e88215041e)) (q (w 0x15dc3b58c0b10dd 0x390448f476b8af2 0x2444806891b0d62 0x302c1c689229817) (w 0x1dac563900d0d56 0x11162bc8911088a 0x1e723b5c219077d 0x15e4309855f0d92))) (q (q (w 0x253a309c5a50aee 0x1874225866706ba 0x1d5c62486151af2 0x1694309859f1ada) (w 0x1aac3588923123e 0x245c2bb900d1236 0x15e448c82a11222 0x83e5f6820e86bb)) (q (w 0x1dac472835d042a 0x15dc4878911088a 0xf74490857b108e 0x23921aec579123a) (w 0x83e10c8215041e 0x1aac2d28c011245 0x15e4488900d1236 0x24642bc891117f6)))) (q (q (q (w 0x1042e344458af2 0xab402247579446 0xd761ae84450ed7 0x2174217806313e1) (w 0x2eb43ff44459d8a 0x159c51188250aea 0x243c48889170b26 0x15ec2bc88470aee)) (q (w 0x23946068824929f 0x2fb61b78385071e 0x30062cf85012081 0x30044a7c5ef129d) (w 0x1ac4491891f17da 0x1d1c247900d0d56 0x16f42ee863f0f5a 0x24741ee820f06ba))) (q (q (w 0x15ec423890f1222 0xa842bc85771242 0x165c150894e841f 0x26e45f68af886bb) (w 0x121c3b2871d0a06 0x24546a7860f0886 0x1b3c30443dd91f6 0x39ac13489f11996)) (q (w 0x246c1ee829f1122 0x262c4d08ab90e7e 0x247c1ae870d0e1e 0x161451184050d62) (w 0x243c488891d122e 0x15dc490857b108e 0x16f410780a30af2 0xf764f18e5086bb))))) (q (q (q (q (w 0x15e4488835d1789 0x247c309891a86bb 0xd7448c8bcd0d62 0x15e480685791222) (w 0x1ffc7b688ae86bb 0x245c081810b022e 0x2c047c988e4880b 0x1a5434786691ca2)) (q (w 0x10142758a3d0f72 0x246c355892310ba 0x10242058407201a 0x12b4490857b108e) (w 0x15dc48784b3123e 0x170a243c5791222 0x123c4c481c11de2 0x26e44d487c10f72))) (q (q (w 0x16842d289190bba 0x140e7288b5d0cd2 0x7741c78b2d11c9 0x2eb40dd882503a2) (w 0x19e458d87c1091e 0x22bc196810b0cd2 0x3c1a347c9210ffe 0xb1c472836f03ba)) (q (w 0x1a3c3318b010daa 0x150c4918503115e 0x42c806891b0d56 0x110c43f87ff0a1a) (w 0x247c24389fb087a 0x161425684b3095e 0x244448b88fb122a 0x24842bd8847121e)))) (q (q (q (w 0x110e05185790aee 0x2c0447281dd10d9 0xcb46598669147a 0x2a02243c50d0f7a) (w 0x32cc4728a3d1f26 0x187428086691772 0x85443f859f081e 0x245c45784870ffe)) (q (w 0x24842bd8847121e 0x248c48d900d0aee 0x121e2bc89110d56 0x103c38ec67910dd) (w 0x21742bc891710fe 0x17fc0c18e808ecb 0xe3c6f98bf10dae 0x1dc42478bad104a))) (q (q (w 0x1d943ff850d09d2 0x2174202848705ba 0x1aac3588923123e 0x243c488900d1236) (w 0x15dc490857b108e 0x42c27444878af2 0x110c24347658a1a 0x15e448e820f06ba)) (q (w 0x3de4202420f8542 0x1aac3588923123e 0x40c488900d1236 0x32cc27488af06bb) (w 0x2fb415388e48887 0x1c7436a4487870a 0x1aac491885d090e 0x1ac448f900d1236))))))) (q (q (q (q (q (w 0x211c48887710e8e 0x243c22185790af6 0x1f6c2bb857b108e 0x2fb47a344438af2) (w 0x3c9439f811d029e 0x247c0dd82dd1316 0x246c358835d10ba 0x7444878911122e)) (q (w 0x20940b885770e3b 0x15ec42389110416 0x15e410b88e5054e 0x3e4c4ce8aae8f7b) (w 0x1ef45e24891915e 0x23941538891201a 0x7441058217104a 0x244422185010b3e))) (q (q (w 0x15dc2bd8847121e 0x3d1a221c5790fb6 0x4741d78bed064e 0xb744c58f250e7e) (w 0xd7448f85690376 0x20940b886b11236 0x244448b8bc50ace 0x15dc2bd8847121e)) (q (w 0x2f64412435d8af2 0xa9c1ae88910f7b 0x15dc806890f1222 0xd762bc857b108e) (w 0xef42d684451235 0x2f142d6c3850776 0x1f6c488835d11ca 0xd762bc900d0b2e)))) (q (q (q (w 0x110c1ae81d50f79 0x1f6c2bd88471222 0x15e45e6435d8af2 0x15e42cb85ac8887) (w 0x15a42d58f768b5b 0x224448d8e5105ba 0x7542d688e5054e 0x245c2218567104a)) (q (w 0x12b43ed857b108e 0x83c1ae84b3123e 0x15dc487891d0542 0x1ffc80685791222) (w 0x15e480644438af2 0x1b5c30e891a8b57 0x15e448b8b77071e 0x2444105859f178a))) (q (q (w 0x1c7444845ad8af2 0x167c10b88e5054e 0x121c36b861d16ee 0x10140dd898b0e7e) (w 0x246c355892310ba 0x16b441281d502e2 0x12cc48f84430b56 0x247448b87ff06ba)) (q (w 0x15ec423890f1222 0x83c3ed82a10aee 0x26e448c42a18af2 0x39445ae86690b4a) (w 0x198c163815886bb 0xd74457868f065a 0x1aac4d0891f1246 0x1c3425684b31236))))) (q (q (q (q (w 0x24440b88bad177a 0x4034490850d0286 0x5a4281868e86bb 0x1d407f84bf0366) (w 0x19dc307861d0016 0x1b5c4e3895b0cf2 0x159c1c7885d0daa 0x1aac3588923123e)) (q (w 0x211c48789111236 0x15e42bb89210af6 0x42c806835d104a 0xa840a181db0a1a) (w 0x243c48e820f0fb6 0x15dc490857b108e 0x3eec00840758af2 0x316c320805f15ee))) (q (q (w 0x9a42bc85a5177e 0xa861c78364841f 0x2d6a1aec25f1e1d 0x103c58a440583ba) (w 0x248c3388a8b081f 0x244448b891b0d56 0x24445fd80750af2 0x27bc20244438af2)) (q (w 0x7743a3848f0756 0x19c42078a68880b 0x245c48d86ab1246 0x416c03a85791222) (w 0x103c35044878af2 0x21bc6578cee881f 0x15e44888bc51952 0x1d424386990b56)))) (q (q (q (w 0x110e2bc891b0886 0x121e16e8e0b0a7d 0x140e2b38211144d 0x16b618282f70cc5) (w 0xdfc44e90490771 0x1aac7f046418472 0x1c761088c6a8d1f 0x1f2c3f7810b0c71)) (q (w 0x1ef60e88219042e 0x2ce23edc17117d5 0x307a448c583042e 0x2fcc022490f8706) (w 0x245e3238d58922b 0xa5c2e68bdd0e55 0x31a48cc2691cf6 0x399a48ec089007a))) (q (q (w 0x1ddc48e8a091cd2 0x2e2c711494f856a 0xad44948ccb129e 0x15ec424494f83a2) (w 0x7c40eb899d924e 0x239c4a788271353 0x1caa4a7c1d11c9a 0x239c4d48827070e)) (w 0x24a44a7828b1ba6 0x4a7c2b50c9a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406571143),(8,125356406571147),(9,125356406571155),(10,657604719695413264),(11,9187577560622870315190),(14,454634856302932895936409607748017654521874),(16,1349335297463611990350640413746811213680492578),(21,569517707961641409315949715604),(33,38552277366826182375814960730726334598),(34,174),(36,53198639705774138227523718),(37,133605495595214),(39,454634856505781752285016908601761049657410),(51,29319698112917294823981078),(58,136355549814862),(64,193138594659002634868287946758),(65,1139547609419407541),(67,8966176068551893532811),(78,927837191354318991),(79,963870386419859607),(82,29319661219450040407744537),(88,12987052816778052313120),(89,71334740848004539675189385),(91,1396214294534086678),(94,1094500065857601695),(96,130302598029450),(101,711654512695713825),(102,8412557571358731878550),(103,708186330525489717430808944659),(105,3813882065134531181969828853543102339344777250),(106,282270278373146871828672757766),(107,16617236416925606785221221818539524102),(117,116010826260627),(119,594281949282282987292875030607),(122,8117409665079062012051),(130,547232367410423296172934414472),(131,864778000343957537),(134,34156139369260888915304480),(137,1121502422705299632),(140,1544788004676763680),(141,716158662683549838),(143,968367938397724810),(146,1094503917570736158),(151,824254950485975175),(153,824246153117778006),(156,963857191877664907),(157,1099011912359174291),(159,9150670557278186627245),(165,76171514199765411257778348),(166,13577312604388730871887),(169,3579078225696647274521),(172,26296202859679909463449626),(185,711654509138894875),(188,626472924439956034361094692978),(189,282277532887434866873424109578),(198,102265185861787),(199,3383607),(204,72542633411202530060918817),(210,6862837357200896417807),(220,20106906138682654987015912187284865038),(230,16926990841650492131721238),(253,85770296369245),(263,73450914551760239201837231),(272,1324114368224616454),(273,1040445325188653191),(274,194621209395299),(275,91819019944070),(276,94018043199622),(277,98416089710726),(278,124804368777350),(279,133053189316722),(280,95117554827398),(281,99515601338502),(285,16242262243),(288,96723400612527874823880736),(289,9334975834338937225364),(294,100067236438150),(295,69520134534379144305860742),(296,126456052375686),(298,1044962122311057582),(302,788225053686874251),(311,837765199746654346),(312,1053937981860438154),(313,70729023428980979902242951),(315,15704719384),(324,7674696810111240904840),(329,8412584591307564245163),(336,1139513522008703133),(337,1040432681274695830),(338,1094478076094898315),(352,76473413397076021429518480),(357,284752505349182113926925770781),(358,11289920815357093109778),(365,842273747041968275),(369,837769598330101906),(370,1103514961828012178),(371,8633941003393546592289),(372,842269349196906635),(375,29319845686869884500394006),(407,139103456174267),(408,1917157),(411,11812552846),(430,1058442131310518414),(442,7084252354570109820987),(446,2515266397298923014271456770277404),(456,1121502422235349149),(458,869290946961080477),(464,41875144472763757057525538908229812372),(466,76169411027718040785748122),(475,963870386419859479),(488,1044962121035997319),(494,623996742166720263963106812087),(498,869297544366383261),(499,132506990280809),(501,864776896872398881),(502,26599578080260235488083990),(503,9298023790048297885727),(506,76471679376108744644722834),(507,56221839824645732097507474),(512,13023910282176974159889),(513,9335174031211086225629),(514,1072112597870639041122626953241),(519,76473745668181519654199480),(521,76473487373216145403666605),(523,8892398125847945208020),(524,16241844338),(526,138554573168781),(530,16175112400),(532,36574286156377732552261664),(533,1035927981665935530),(534,1085496716571312273),(535,1139539910891774106),(537,34155069322960886986653713),(543,75264598415575463184990380),(545,16107970638),(546,9335110960471713652909),(549,129207784546474),(557,869297544567718041),(559,76473487400253687496032457),(565,114912589373578),(572,13245271208861257801798),(573,8264961087019841667105),(577,26599578080272879938953242),(579,73450139590326567721721994),(580,9187568544625240498329),(581,1026937277300465809),(583,3547423),(586,14942313105852063088706),(589,1085492868750647441),(592,8670811988390866698375),(594,9335137974922652278937),(595,554662729721712285920464666768),(603,12470512453668838203410),(621,455616342022563348727372857480),(632,8670987639222433071242),(633,569514684466392652438660317318),(641,1139534413736288413),(642,3579060206902842753046),(647,16174686381),(648,96720965439677298989531168),(651,842269349196734603),(652,3514711),(653,8966144543904526360730),(654,72846451650959024357777614),(655,8302030247994227081244),(656,8965964399368870273158),(660,1121529911972389045),(661,1121521666105114777),(662,9335174029561080512725),(663,1085496717980852429),(667,129758144102539),(671,73450139590326567721648266),(674,3579082731498452017169),(675,240188176272891670371462545434),(681,138553498763357),(682,16617317571321613030285861654378921990),(684,1916995),(685,103366643605651),(686,2515266406971510306941989988876316),(692,9335147005211651268781),(693,1292580927314640918),(694,128655746097216),(696,9335174031209475530930),(697,34156139337730741036646417),(698,1489759289743683247312242387753747607716418384246697304209),(707,10588976097642378879001),(712,1121530462734844065),(721,7121285487298574753916),(723,15705358563),(724,16242229475),(725,15101018190),(726,133604757184693),(728,15033172027),(739,534854176828936409132123234440),(751,1094477526137757862),(752,24181431293125797785845777),(753,2271889873848535090615370251567138),(758,8523350641186648252554),(759,136355549880550),(760,1121530463741853880),(761,76171477306278366437310636),(762,136355549880520),(764,9187564032779745624237),(765,86445058993852977741291542),(773,1139547609419595854),(776,2941263),(777,9335147005214604402909),(778,9150666051479267909830),(784,1058458625931321514),(787,139104060121269),(789,1135039063399415980),(790,1080994218401956012),(791,75264635363083714307678358),(792,1135039063399170220),(794,1094477526070108243),(796,10551893412126692392977),(797,1445717610041507888),(800,7121285486749557366959),(809,1819518576525467666),(818,1094498969097773234),(821,9298276039463033012434),(822,100949475338882491699814470),(823,13724936101522781667380),(833,9150688575525389566132),(834,1117027414004367540),(835,1135041812513849524),(836,1135043461982617780),(838,1020099166546597742856454406176),(839,12081004669),(855,133056612188246),(862,37783396393906147640672288),(864,97020909219052508233990176),(865,1982698),(866,4464548965583463874585),(867,8357145076113027251948350610014240),(870,1121523315976560841),(877,15705309280),(878,1860017436120989718),(879,8966158069546815512711),(880,1825580289944514897476308764278790),(881,1103487474238668952),(882,2312442300355490579888528234397714),(883,794833978671693847984507420704),(884,839347225355548572468436393994),(885,1089968424253653008),(886,3449143),(887,9335169524304802873450),(888,1932097572630560800),(889,127005942538289),(890,4464580488031405129753),(891,11806956639297712128032),(892,3481873),(893,1751929944545746950),(894,3449113),(895,3514649),(896,3547417),(897,623994626214580122773309718695),(898,188022327369750),(899,62568515887658852229988495),(900,160950038533970314825782403086),(901,34155733468823776454246414),(904,1139516820946149533),(905,4543792121052206900815565606322320),(906,14499591230488700059682),(907,14647165183078376472610),(908,14794739135668052885538),(909,8929066404872709161106),(910,1013416031312847005),(911,846779546028261515),(912,1121523315976626377),(914,307044495029234019142147137554),(916,3186995),(917,117659825176662),(918,9335169526511208620205),(919,80273610948675),(920,26599578134303431016497166),(921,5131915129334377353029298560565280),(922,71032878246906568029356166),(924,3547447),(925,9187568552324171063504),(926,711649014735487006),(929,794833976715789493584905240608),(931,3547457),(932,1089951383434608754),(933,1139544311555645621),(934,131953476337776),(935,1139543210836074669),(936,1121528813870252205),(937,8965964399369407144070),(938,544756790596415182150296567953),(939,2821354642521776052110289732651670548157505681),(940,1139531664957333621),(941,100949475365906288218857546),(943,68915671611061580860604555),(944,4612122915974116999197),(946,12618117929806504124441),(947,11812520078),(948,11437373169657520209951),(949,11879686289),(951,1121530462130856089),(954,41210611520316187947307356373102362654),(955,846779546028187787),(956,98967590502428),(960,125356406628524),(961,1116972981198831736),(963,12618090910408166268950),(965,1121502421899804825),(966,1062978719843991756),(967,36574286084320138514137113),(968,1139544860908855477),(971,2089306092920087586909012038434833),(972,125359158403281),(973,1022419930287661190),(974,1099011914909532372),(975,1008911879848984609),(976,1053922586415644778),(978,1139539913106604205),(979,9150548933144977547322),(980,1090000867430719627),(981,1121523865061171353),(985,1058448728715944075),(986,112736502093620529255030818),(987,3579064710499651502097),(989,11806479192865622130720),(990,5801326277998667512979586556354588),(993,1544791853705740358),(994,11806208973589243494429),(995,1139544312227045589),(999,122408203798455938494070850),(1005,10551947467966604615705),(1009,98967590404112),(1017,684627416971264024),(1030,8929093425371431452786),(1036,710654055225011278907630157849),(1037,1040455773166362759),(1053,76473745650164369412513973),(1054,136355549880529),(1070,1139539913106481325),(1071,10551893412126692425745),(1073,716156463526002742),(1075,102264380407942),(1076,864771402066083904),(1078,1020139065046356348182167224352),(1079,113261778665550),(1080,8560329705974331482318),(1082,80273610948698),(1083,1008886590141939808),(1086,8633923006042299809964),(1087,68917073743773313178738833),(1088,56826413405898744144216202),(1089,8633918497494601515146),(1091,138550546104444),(1093,1040455772025577647),(1096,64685132277236923945435289),(1099,1139544311153000629),(1100,76170997623352613229904026),(1101,1139544312226742453),(1102,869297544769167533),(1104,8966153550553824026798),(1106,9335151511563211866289),(1118,15704965174),(1126,8265105217604838694970),(1132,12987052816778924392473),(1134,824258249557745814),(1159,869297544165040273),(1162,11806974655895244832800),(1163,72846377854976078946623658),(1164,4888642616122358569327925799542870),(1165,15705161806),(1166,62870636662092568835793031),(1183,102815948316811),(1191,4888590615687909205387286002974753),(1197,8966176069101917806726),(1198,1040455771018903687),(1202,73752739939530917873901651),(1206,132502762373262),(1207,16242262202),(1209,2064618),(1216,1765467131706925062),(1217,12322934001327489499206),(1218,8929070911221921120426),(1219,1135044011537080521),(1220,3383655),(1221,3383583),(1222,2629919),(1223,1445673074652561430),(1224,9150621011627119288416),(1225,1292568831210160160),(1226,1008893188151312417),(1227,10551947470165694996502),(1228,708176662734954054389416337430),(1229,2941215),(1230,117654187327518),(1231,103366643826715),(1232,3449209),(1233,596758433233301074223644999712),(1234,1139544860908789941),(1235,36574286156377732283760672),(1236,963817603619627037),(1237,1094503917638443206),(1238,1026940026482163865),(1239,76171514204269013099806900),(1240,1026923531458551947),(1241,1139547609688113333),(1242,1139547610761855157),(1243,36574286124865180886564896),(1245,2892063),(1246,3088695),(1247,3088743),(1248,34156139261156903793066016),(1249,76473708761167727328395384),(1250,3481959),(1251,1058449279075721355),(1252,128656485195914),(1253,1058448728514674830),(1254,53199119357155448965939336),(1255,101167351931015),(1256,614091710584585833374241366214),(1257,96719821358681035907727392),(1258,1693488165703065656),(1259,101167352135815),(1260,1917114),(1261,10552240204141474078734),(1262,1008911880251637793),(1263,1094477525801844870),(1264,11437526296992653131814),(1266,3023207),(1267,1013416031648391321),(1268,36574175493949131160223792),(1269,1062978716488294539),(1270,1085496714558021771),(1272,121509860958346),(1273,9003105606937009922230),(1274,139104596893867),(1275,1139543212648366288),(1276,1121528814205984944),(1278,1044962122311065775),(1279,1139547611231568050),(1280,19647258394216945615552526),(1281,1121529912375042229),(1282,109413756493959),(1283,1139513522008596634),(1284,963850593868234838),(1285,3514721),(1286,2892097),(1287,29319845686888028321480733),(1288,3481935),(1289,3514703),(1290,1026919682832433294),(1291,1026944424931295389),(1292,2064570),(1293,8264992611671437213754),(1294,707150362641645626),(1295,1134987379708313724),(1296,76169447916704787734986908),(1297,1139536065151606984),(1298,69520909405732027682111622),(1299,1139531664957218976),(1300,1040432131049119914),(1301,4807475826508591366795195292188810),(1302,1400655221998616608),(1303,2398324453952576544793),(1304,1544765462205054998),(1305,16926990787607296603275286),(1306,16980418780),(1307,3449175),(1308,2810143),(1309,8892389114796842541198),(1310,3383639),(1311,1008923974476701785),(1312,1085495065290580110),(1313,1292563332980850710),(1314,7896026205551691227270),(1315,26599578134329822517215302),(1316,4665484109443461996503983555002382),(1317,8264843959342521901081),(1318,1139516820342284448),(1319,9150548936445525671993),(1320,1040432131183337622),(1321,2892119),(1322,3514655),(1323,1121530462063755417),(1324,9150593972441799458873),(1325,69823878667341090608521391),(1326,129205234262194),(1327,842273747780231325),(1328,1896081970556502072),(1329,16980418748),(1330,2028466291749516060052333485178886),(1331,56826413437437686706446470),(1332,1139547611231617208),(1333,869297544769192109),(1334,133606032556210),(1335,16309330098),(1336,103366643826827),(1337,29319845722916825407553568),(1338,824241204979908742),(1339,842260551895662682),(1340,1058448728581857446),(1341,1062978718233223343),(1342,1085473625686343855),(1343,1139547611231699122),(1345,1094504467595583658),(1346,3383631),(1347,9187577552375257735339),(1348,116560246309013),(1349,1139547611231748312),(1350,198094285300860488051325018126),(1351,2941271),(1352,1139543209829310624),(1353,1044962120432017583),(1354,8929070911222122463402),(1355,26599578080260235488075790),(1356,116009685147786),(1357,131957033582792),(1358,1134992872366907451),(1359,8929061886975671803965),(1360,19647110820264355939139598),(1361,1135041812513849533),(1362,121508115734677),(1363,1072180897788982561040507330582),(1364,1008892084880662555),(1365,15503646887),(1366,842269899086880907),(1367,86441553801710807428620317),(1368,1117025214578606256),(1369,869297544702107818),(1370,16711983288),(1371,132505715417264),(1372,3481969),(1373,133605831188693),(1374,68613440138143526198296711),(1375,129206173802669),(1376,1135039063399211180),(1377,1080987070167130256),(1378,1116998272919207993),(1379,1116998273120780461),(1380,103366643761203),(1381,102816753819802),(1382,129758144315579),(1383,1058467422225785007),(1384,14362820694),(1385,13872496542762679066649),(1386,55616491349509745386061958),(1387,8633913992245169733770),(1388,106115489833105),(1389,132506990543021),(1390,1139539913106366621),(1391,1085492868750647503),(1392,13872496542762075086873),(1393,129207784136843),(1394,72846488503903778604712080),(1395,129207784038539),(1396,1139543212648317098),(1397,133605831123122),(1398,1058448728581857422),(1399,1139544862318485724),(1400,19647258430258388293386262),(1401,139104060407989),(1402,123157785346139),(1403,103915594293390),(1404,139104060145781),(1405,15033909344),(1406,1085497268072218825),(1407,1080977169931051089),(1408,1139544860908855483),(1409,842270998732841130),(1410,9335151511563212128460),(1411,6490925728341436618936568745754656),(1412,1085494518957596873),(1413,3449191),(1414,1026942225639637192),(1415,1080969475833340048),(1416,74962293209726508034818248),(1417,7084401006900703273116),(1418,1121521666642092236),(1419,12214837302),(1420,5111783787408652626005325860470984),(1421,13872496542762007986201),(1422,9187577558973267247304),(1423,1062978718233125003),(1424,9298240007366338158752),(1425,8486326530506415587462),(1426,106115020226720),(1427,10552375365456609140758),(1428,846779546229530781),(1429,1042418959786412277015595376678),(1430,74960522106096258303393944),(1431,1085492869623087313),(1432,9298280542513307254996),(1433,15704997946),(1434,1094477526070509718),(1435,1094477526070542490),(1437,76473450479740094089068732),(1438,1139544862318100653),(1439,66497229585940075653529739),(1440,1035929081647349934),(1441,76473450479742294387597524),(1442,6715331001493094449206),(1443,10551929453568162258970),(1444,13208413754460270772294),(1445,9187573055923462873301),(1446,12986944727638752886809),(1447,101250895091998261088796686),(1448,4612122915974116933661),(1449,16108044400),(1450,26599578134303431016529942),(1451,29319808829440772280672285),(1452,29319845722898681519357974),(1453,10551929440923711389721),(1454,1094498968359362743),(1455,828762948898070675),(1456,1022417731398590602),(1457,1099011915513651410),(1458,2515308503280075497729613917339700),(1459,11806479192865420607517),(1460,1693488165703065688),(1461,1062978719844016334),(1462,1121528813870252208),(1463,1544788004408262688),(1464,29319698144468883111936022),(1465,2398346975798534291481),(1466,106114483200145),(1467,1026944424662892697),(1468,134702725243050),(1469,10588976081698453446681),(1470,1292595222710714416),(1471,86441406101644783734988825),(1472,34156139369260889183739936),(1473,1099011914909311159),(1474,869296444452053046),(1475,1085496716772614289),(1476,1040432681274515591),(1477,1085470876840091821),(1478,139102986346675),(1479,139104932995265),(1480,29319698112943136233275424),(1481,9187577545776241746090),(1482,1121529913046130869),(1483,7896134317234737184967),(1484,73450914556265487358607560),(1485,4766938253770728806273945974562991),(1486,1040455772629491847),(1487,74962256293719262832951494),(1488,134702725243034),(1489,1121530463808970968),(1490,1139547611231781084),(1491,29319845718421472788291606),(1492,1116992773347090489),(1493,9335174016364055011498),(1495,34155069322960336895287313),(1496,1094475876803010707),(1497,8597223194669492920498),(1498,75264635322574957228515506),(1499,1058448728716075162),(1500,1139540462862344379),(1501,770207355635908746),(1502,26599578134303431016529945),(1503,1094503917571096746),(1504,12618009843415447429145),(1505,16913317990),(1506,138552290271310),(1507,34156139337732942207516704),(1508,76171292834334579537576138),(1509,139104597278893),(1510,16913121358),(1511,123160135016604),(1512,7896017208799139078230),(1513,792729753094414482),(1514,36573216146123571549315086),(1515,9335137998015013961932),(1517,849303339624973870246088081440),(1519,34155991687204313848217632),(1520,1139543212648267957),(1521,544757697290793403921059741836),(1522,1062978719844114637),(1523,1062978719844114638),(1524,29319845722916825340444701),(1525,10551785325185745502233),(1527,1932097572362125344),(1528,1094478076094898330),(1529,96722736381154319414001696),(1530,1121529911972421813),(1531,1139516821147631786),(1532,1139536064882999453),(1534,10551929453568162258958),(1535,1121502422705299616),(1537,1085494518957662409),(1538,1085473625686147217),(1539,1026942225639629000),(1540,1121529913046376658),(1544,132506990485680),(1545,8597191663976556683416),(1546,623996742166823858302160109778),(1547,1094504467595583690),(1548,931043344219167655751412547668),(1549,1139544311555875029),(1550,1139544311555596466),(1551,869298093920854161),(1552,9335137998015148269772),(1553,127008761258150),(1554,1139516821147566234),(1555,1135043461982617789),(1556,86441553801713007995387935),(1557,109962371137673),(1558,1094477525197996179),(1559,1099011913835520147),(1561,851283146058317978),(1562,102816485294234),(1563,100067639132214),(1564,100067437764751),(1565,842272647530389658),(1566,1139544861982597307),(1567,133605831155925),(1568,1094478076094881819),(1569,1085463728873529489),(1570,1058449279075868826),(1571,72846451542859436610936974),(1572,1094503917571219669),(1574,119311374639250),(1575,8486322025257252274310),(1576,71032878224384719387189382),(1577,8486466157489234174016),(1578,8633913992795529773222),(1579,1085463728604979342),(1580,1094478076094881962),(1581,1058470171071824010),(1582,1058448728514207819),(1583,1139516820744831129),(1584,106115020071065),(1585,1094478076094660755),(1586,138550679658550),(1587,16912924726),(1588,8117414157133615882380),(1590,1121529913046163637),(1591,869295894964723857),(1592,103366643761299),(1594,74962293182703810289180872),(1596,10551947455322220896270),(1597,1008893188419747873),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1601,623992811276126011666770133146),(1602,9298023808193931911324),(1603,98416425255046),(1604,8966135548799832473746),(1605,788210208669253766),(1606,8523413684433464967302),(1607,864774697849143329),(1610,9335151502765642449052),(1611,15369437304),(1613,127008760782983),(1614,968374537145409671),(1616,1121528813870399654),(1617,139101979648157),(1620,1139544861915439277),(1621,4178636939804741314811721683304474),(1622,13577312602188029493265),(1623,15772115115),(1624,16913006656),(1625,12617969311018801094687),(1626,9335169527061300076717),(1627,8929021365024385925136),(1628,138553499009120),(1629,12987070831177165439005),(1630,1085496717980573866),(1631,133052987965554),(1632,8412584591307564245127),(1634,68915892971992665942253714),(1635,1026919682899566764),(1636,9298276039463032750258),(1637,846779546095444138),(1638,846779546095444141),(1639,1117015867252736089),(1640,98967590518814),(1641,76473413397078220452782240),(1642,105565197271104),(1644,824256600088977543),(1645,76171477315281164759933111),(1646,9335169496821240537242),(1647,815247750492995727),(1648,36574286124867380446691360),(1649,102816283992218),(1650,1116998273120755879),(1651,8523413693231168536710),(1652,1094503917571063974),(1653,8486466149785069477952),(1654,1094503917638443174),(1655,102816753819818),(1657,76473487157030168680571050),(1658,121510397894802),(1659,65289410570967669760229511),(1660,6862977020473640075402),(1661,74960522106096258035064984),(1662,1139539913509134509),(1663,1139539913509036205),(1664,842269349196808334),(1665,1121528813870096557),(1667,1116976276981891161),(1668,8892375604000980631728),(1669,36574175471427282584936465),(1670,1008908581582118970),(1671,1139543212648366256),(1672,128106460790951),(1673,1139516820879220912),(1674,1139547611231781052),(1675,284755528881373903497283764246),(1676,869297544769216672),(1677,9335151511563211866284),(1678,626471413208682846405227020459),(1679,9298086833846011830353),(1681,8670987641421523443850),(1682,1058470170803527855),(1683,127008962691278),(1684,623994626140594960057253593254),(1686,123709286932626),(1687,36574175493945280184918033),(1688,11812552870),(1689,1040455770549117063),(1690,1026944424327389329),(1691,96768768532615),(1694,9335115476167445512380),(1695,1085496717980590253),(1697,134702725243019),(1699,12987016787981905813536),(1701,16912728094),(1702,1013431425616298014),(1703,13577348635934797389872),(1704,134705611301043),(1705,65289410570967669760229521),(1706,1139516821147680944),(1707,16241639454),(1709,12483543070),(1711,15704768542),(1712,1139543212781977630),(1713,9335174030106943537182),(1714,1139544862318485692),(1715,1080981022584717456),(1716,1139544860908757149),(1717,136355549880537),(1718,1094503917571219657),(1719,136355549880525),(1720,1139516820946280621),(1721,96768768655499),(1722,7121271962754857803806),(1723,138549069045790),(1724,7896161342680993431751),(1726,626464157735231702525732356240),(1727,8892199937224012447774),(1728,9187347845151808798750),(1729,1058472916629209118),(1730,1121520015226929305),(1731,6936818041062713122950),(1732,1103511113872875695),(1733,918845935957803149),(1734,7121262966551994310710),(1735,109961297395849),(1736,851281496925184150),(1737,130305752514731),(1738,8560262142083443261511),(1739,68915893008023661917364396),(1741,828762948898119827),(1742,114912791191690),(1743,67706967188404633487999009),(1745,1058459174210732170),(1746,15772459214),(1747,16175112368),(1748,9298194954321929101383),(1750,1094475325906346131),(1751,7084252339176946802713),(1752,1117024664487215270),(1753,9298276032309361516649),(1754,1099011914909589718),(1755,76473450479738993033724076),(1756,73450951463264431780536494),(1757,1103480874954039442),(1758,1121523863249158325),(1759,8265069165717538734161),(1760,9298240006267967209642),(1762,8412584591307564245134),(1764,136351522848888),(1765,1058449279075877039),(1766,711654513434615946),(1767,1058442681200779430),(1768,134700644655253),(1769,8412584596256037666991),(1772,1139543211641364653),(1773,9335169527061702738093),(1774,1139541010403442861),(1775,1062978719843836079),(1776,15235186860),(1777,9150666051479267631279),(1778,1026923531660058796),(1779,125356406571175),(1780,8929151952371149840465),(1781,7490224873471770607772),(1782,9187451429043555442858),(1784,8670811983992216232071),(1785,1094478076094898346),(1786,1094477526137757831),(1787,9335169527061367193780),(1788,9150593984536695742522),(1789,9334903784443359772702),(1791,8154186046991450128522),(1792,101167351849095),(1793,136903225057464),(1794,623997043402050974995499638963),(1795,842270998598623371),(1799,9298240006267967250602),(1800,1094492919300546707),(1801,1040432681274720431),(1802,8486430102296889712670),(1803,1022419932166848682),(1804,1121521114201645228),(1806,98967590469656),(1807,128654941454442),(1808,846779546028318867),(1809,125356406571179),(1810,623995229164667742869735792818),(1811,14429143118),(1812,85765866643483),(1814,1139547611231748280),(1815,132504104566944),(1816,123157383315552),(1817,544755279439118145865691332752),(1819,16174817457),(1820,1139516820207952017),(1821,1139516820879220896),(1822,11437373169657520111647),(1823,869298093987979409),(1824,8966176069101918019757),(1826,16913195086),(1828,16711983320),(1829,837769598330101899),(1831,56826413437437686773571754),(1832,1099011913835569335),(1833,1139516820207960209),(1834,1116988926331912283),(1835,12322888959833724805134),(1836,1116998273120706712),(1837,35893496777464856511355680779783962758),(1838,133606166798551),(1840,11806461196059701379097),(1841,14362239062),(1842,963876435008823382),(1843,846779546430816403),(1844,7896048723000072126550),(1846,932341891634380939),(1847,70729798237268071574225031),(1848,932345739992227975),(1849,1121530463808970936),(1850,1121530462734844057),(1851,72846451650961772264423600),(1852,623997044324487282614945054891),(1853,8892294512816187367510),(1854,1085496716705767594),(1855,13577312602188029632529),(1856,1094498968627724434),(1857,767579348133044891700750114838),(1858,1058470170803429515),(1859,7896075754493575372886),(1860,96768768655375),(1861,96768768688167),(1862,1121529912375124149),(1863,7895593808851984695313),(1864,1085473625216540847),(1865,1139543208688459933),(1866,139104396091578),(1868,57128423450335020332531856),(1869,14362173526),(1870,8892393618399490113712),(1874,5132066197918555916760076021604497),(1875,7084401006900703223964),(1876,1139547611231649980),(1877,1139531664621772981),(1878,299615645461932311582263738393),(1879,1085489020795486384),(1881,1121529912375025817),(1882,711654509071835169),(1883,9335174031210683621558),(1884,9003105606937009897652),(1885,1139543212648169648),(1887,73450914551752541345202310),(1888,138554707198038),(1889,9187442420744721891414),(1890,129206173704365),(1892,1139544311555612853),(1893,9335147005214604058805),(1895,1117027414004105365),(1897,103916131229862),(1898,75264524470952838343073969),(1899,138555109081195),(1900,138555110015096),(1901,113643491624268673533354039),(1902,11806461178467179749408),(1903,1982589),(1904,16913465464),(1905,1135043453593067613),(1906,1058470169796780186),(1907,12550774955),(1908,138555110080632),(1909,128657893859424),(1910,16913268832),(1911,8670879544584502091946),(1912,3288653839),(1913,2064626),(1914,11812397191),(1915,119311374639259),(1916,10470006812),(1917,9187573052623585460403),(1918,129205167063182),(1919,129205167079578),(1920,932341341542989959),(1921,3579078226246335963158),(1924,871585959134056320822714048544),(1925,8597191663976556691608),(1926,75264635291046463315312792),(1928,842269349196734606),(1930,1139547609419391129),(1931,9335174031210079502548),(1932,9335174031210213441708),(1933,5132051337498636936644635561001099),(1934,5903611203607747166289),(1935,9335110961021469434012),(1937,1062978718568767627),(1940,1062978719977996460),(1941,828762946549137542),(1942,1026921882392625324),(1943,139103590678684),(1944,139100905775162),(1945,1022435325195247754),(1946,711654513434574991),(1947,1080949679992332315),(1948,1139536062735409306),(1949,8412557569709464338588),(1950,8412557571358731739286),(1951,136904768684089),(1953,206716307021912),(1954,1121528813870317752),(1956,963870381855465495),(1957,9335119957775363768498),(1958,76473450479740094021795985),(1959,76472675437228434505547921),(1960,86871888846983),(1961,6899861494274374975636),(1963,134705476690092),(1964,102265185853575),(1965,66498483964537087903039633),(1966,534850550051387489403224064134),(1967,62871559003799853940744332),(1968,66498779112442267255906444),(1969,55617266144289887205113992),(1970,76472675473257231524511897),(1971,16644522104),(1972,53198639728292136364368008),(1975,9335174031210683146397),(1977,6936818046012461826194),(1978,8264983604474263158880),(1981,13892272158),(1982,6040436766),(1983,864776900026572833),(1984,76473561196237181991485611),(1985,1612413468081176614),(1986,8523418179785748267146),(1987,8634098644228005576842),(1989,562165413741641321675455296180960576946210),(1990,16913399920),(1991,1058471268838637727),(1992,1116942189973676087),(1996,8707921672960839467182),(1997,626464460889113897805916045484),(1998,824252750724522122),(1999,1121529913448792245),(2000,1008911880251736097),(2002,125356406612139),(2004,139103456207037),(2005,130307430187179),(2006,16913416378),(2007,9335151511563211907253),(2008,16644915320),(2009,65288156192370657376403591),(2010,15705358438),(2011,1094500068139368620),(2012,138554169868318),(2013,133605830926517),(2014,7933050312382290796692),(2015,9335079428127496503468),(2016,16912613392),(2017,71031992803189930258055324),(2019,9298167937122211668057),(2020,9335147007963584495797),(2021,869297544030847121),(2022,6936818042712249041042),(2023,1139543209829400749),(2024,626472924513693461712236642456),(2025,8855301930079440609313),(2026,1982650),(2027,864774697848676383),(2028,711652310518341665),(2029,12483493912),(2030,16241590296),(2031,12483739702),(2032,12081004634),(2033,711654513232846881),(2036,138554706919596),(2037,954862089062776981),(2040,7895891089862395871265),(2041,1094503917571096749),(2042,9298275989428407902297),(2043,138555109621880),(2044,133052987965565),(2045,9298122867041077305433),(2046,465519862336850895076083253388),(2047,1085473625686122641),(2049,8965959893569615552647),(2050,71633024136651145304473632),(2051,1058470170803527819),(2053,9335079428127630721203),(2054,13825949774),(2056,133053390684332),(2057,837701418608730139),(2058,837755296490446875),(2060,534850550051387489403358281862),(2061,1053939631262097546),(2062,12483428368),(2063,15680196381248863199246),(2064,869297544702107808),(2065,711652313672663073),(2066,10551947454772330766350),(2067,1116998823145070712),(2068,100949475365900790123339790),(2069,188030850195478),(2070,76171182140359338062487722),(2071,69823878815973623750623404),(2072,133606032556246),(2073,127005942538416),(2074,1058442681200779406),(2075,869298094524981421),(2076,15436562534),(2078,435807790716356105807384920198),(2079,9150666047630171045977),(2080,626464157735001993102588837936),(2081,128657894359136),(2085,8412557569709665730702),(2086,864778000075071521),(2088,7084387477404552478753),(2089,76171182131347188388020363),(2090,623996742166607659126263726214),(2091,12885778496),(2092,6936818045460759527558),(2093,16242032718),(2094,12886425664),(2095,1139544310817661106),(2097,58034269170230913495998497),(2098,864793393640513569),(2099,16107651184),(2100,9150427321111833264248),(2101,37222765357868766613652257921465188488),(2102,1134987379708313691),(2103,16241918016),(2104,133605830647955),(2105,1008889889078911009),(2106,7084360466801904328735),(2108,1031429878388105249),(2110,129758144512187),(2111,918831641232777354),(2112,69520134529876093897367686),(2113,534854175943384603354314457224),(2115,8634085138376321482785),(2116,864777996384026657),(2117,864770299802632225),(2120,86441775126610894857117713),(2121,571996609764109550677863374870),(2123,9187573055923462799541),(2126,1085496717645291693),(2127,75263897281644984825782368),(2129,1121514516997619865),(2131,11806749426435853090841),(2132,1080977166776877137),(2138,1139543212648112304),(2142,16174686353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088310 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad44dccdd31809 0xa6c5dd81ce93c7 0x310c0468aad0236 0x79441388490302) (w 0x249c4f188e703e2 0x24a4568894f0946 0x26724a7c2b503a2 0x239a4cec1f703ba)) (q (w 0x744494899d1372 0x2b444a78801056a 0x30ec395494f808a 0x267603480c500ba) (w 0x1cac0e88e651649 0x26e60e88ad11f96 0x26a64dc89a911cd 0x278e2c98f5b16ed))) (q (q (w 0x285c2ca8bd11ebd 0x24a40d581ad070e 0x1046c3815e8357 0x1caa0d4ca170352) (w 0x3d4c0d581a901ea 0x3c449489e315a2 0x21240ee88011412 0x209c4dc88e70af6)) (q (w 0x3c644981d11352 0x6ac2ca82bf1339 0x20044a781d1035a 0x209c49f806903ba) (w 0x15ec4248ad11352 0x24d20d4c9b911ce 0x3e439541ab8d56 0x2b44078893f0352)))) (q (q (q (w 0x77440089a9104e 0x26e4473857b1092 0x30c044889281e3 0x3ec69a803d01f3) (w 0x15ec42481dd1002 0x26a441389b911ce 0x6a607881d11252 0x6a403881a710fd)) (q (w 0x209c49480fb1a6a 0x21240ee88011352 0x69e4dc88e70af6 0xcc016904b1125) (w 0x278c0b3815f1596 0x2004078803d034e 0x24a42bd884903ba 0x26e44738ad103a2))) (q (q (w 0x6d2078c9a9104e 0x34dc82580b9070e 0x57c019802d008a 0xf40e889290b32) (w 0x60442481dd1002 0x209c0788e6911ce 0x69e4dc8ad11352 0x6d4044838b057d)) (q (w 0x21fc03880c30192 0x253c0e88929034e 0x21240ee8801007a 0x3c473488e70302) (w 0x26e456889a9104e 0x57c01680c280e3 0x1c428f85950342 0x774400803d03a2))))) (q (q (q (q (w 0x39a447381811092 0x2b444d4882701e2 0x34d407c40719372 0xf403880fb033a) (w 0x60442481dd1002 0x74449480f11cd2 0x209c4dc88e715a2 0xe1c3af40719352)) (q (w 0x46c0908a091b0e 0x1140c0808d039e 0x7dc0f288011092 0x26a44138071124e) (w 0x24a44dc8ad111ce 0x3a1c022407183a2 0x239c0f7882701e3 0x249c7f887dd03f2))) (q (q (w 0x6041b440f980e2 0x209c07888008237 0x15ec42481d503b6 0x3c607c80710fba) (w 0x3c447381e11d1d 0x162a038c0710fba 0x3c7417740f18a9e 0xeba07cc103005a)) (q (w 0x23c2c1419d931e 0xebc31b858e834f 0x268439f877b0d2a 0x24b20d4c70d1316) (w 0x137c080451f9d36 0x137e17e8dbc8203 0x332a15fc235057d 0x153e12d83810556)))) (q (q (q (w 0x1a8a31bc3471f3d 0x2e2a371c69d0dc6 0x1aa449a494f9a06 0x12fa496cd15125a) (w 0x199c575899d81d2 0x26a616b8fbb06ce 0x26e614582871b95 0x224c1348a830e56)) (q (w 0x2b4428f85a51352 0x121403a892693c7 0x293c2ee8bdf0902 0x239c31980711266) (w 0x2caa03ac8e7054e 0x1f743a08bd11d16 0x293c03a85dd0a22 0x24ac45880711266))) (q (q (w 0x153c473825b13c6 0x1c656889a90e56 0xa0c14386071259 0x1cac12d80710856) (w 0x1c64f18ad11352 0x35444928ca90355 0x169c134828306ca 0x6ac492407595a2)) (q (w 0xb5c1b283890357 0x1caa458cad104d2 0x1c42d388b100ea 0x169c134842b13c6) (w 0x1c64f18ad100e2 0x163203ac52b14d1 0x345454a48b1890a 0x163a496c27b050e)))))) (q (q (q (q (q (w 0x1c449849e388fa 0x11c455f40719126 0x398c03849ef95ee 0x19f43ab8ea480e3) (w 0x19f610a8f150d42 0x1b4a3abc2491e01 0x2ba24fdc38916f2 0x179c6844a0984d2)) (q (w 0x178a2f3ca230abe 0x282435745e384ae 0x3b04038892f15a2 0x3b0430b89fa8d5f) (w 0x8ec2d4891904d2 0x1c44978ad10d5e 0xa7c2ed89a68d5f 0x224a48cc64d0c92))) (q (q (w 0x2e2c44946af8d5e 0x198c09d8cf4934f 0x33d43314a4f9602 0x147a540c13b05ae) (w 0x147a556c6d30c2e 0x19e473d8ccb04d2 0x24bc56886af155a 0xe24395451f80e2)) (q (w 0x147e4498ad10a3e 0xd9c3339071097d 0x147c1c689a68d5f 0x1c65688071125e) (w 0x169a28fc4d11339 0x6aa449c36504d2 0xd1453e407180e2 0xe2c1c38cc6933b)))) (q (q (q (w 0x212c7a481c0934f 0x274e4e988e88383 0xef2546c07b1519 0xe3c4b94aad9f4a) (w 0xf3c258801c9657 0x2a1451e8f8b09ce 0x163c3bd86b90d6e 0x2994273401d87d2)) (q (w 0x12c62d28c5a879f 0x1f1235bc90f0089 0x263c1d54a6583ae 0x2a642d38b5c931f) (w 0x99c13485df048e 0x26be4d786a2950b 0x231a59cceb511d1 0x207a5d6c8df0656))) (q (q (w 0x2f464148bbb8d72 0x274e4678b3913a5 0x2f6679d837f13cd 0x2ac25eecfd711d5) (w 0x10ac0224bed8c4a 0x1a4c32a84e897f7 0x2fac38689a1146e 0x1956286810902b2)) (q (w 0x1902600cdd31b2d 0xe0472746418672 0x301644e82ab04b6 0x24c2605c6410fc6) (w 0x11f448f85070afa 0x131425b491f92f6 0x3a1225bc4eb09da 0x2dbc27444c5886a))))) (q (q (q (q (w 0x303626a81b296df 0x3f82607c2071aa5 0x2a82618ccbf0d62 0x18f261dc3290212) (w 0xa9c6f4843318ba 0x2ae40b886c31faa 0x1ec4a18c790e1e 0xd92625c7e920b6)) (q (w 0x25ea635c389171a 0x1444193832b0cfa 0x164c7ea82691896 0x257c511845f12ea) (w 0x1cfc2bc85950d86 0x10644608aaf1316 0x3bcc2b3883503ae 0x24c44a1857b1aae))) (q (q (w 0xca47ee467d8aee 0x228c13485110cfa 0x2304557898b0e7e 0x250c7ea841903ae) (w 0x15dc498857b1aae 0x3bcc3618567106a 0x30c466980448cfb 0x41bc1c283bd088a)) (q (w 0x165c2ca845f0cfa 0x257c3618fd51446 0x261233ec5791de6 0x3f0a498c6d516f2) (w 0x9a4498838f0712 0x19f442e84191146 0x3bcc7ea85790af6 0x16a462d44198d86)))) (q (q (q (w 0xcac51689e08cfb 0x3f5442e8c309147 0x9a463586c31de6 0x28b63618ef31faa) (w 0x25d208dc38f0235 0x3bcc30786170c7a 0x28b40224c4b8d86 0xe241c68cbe945b)) (q (w 0x31ce0228c6b9b96 0x1b0c7798fd5053e 0x1dfc55c8c4a98ef 0x152420c89530b1a) (w 0x162a625cc77145a 0x247e3a28a0b123e 0x1b0c7798c731fa9 0x25d424286ea98e7))) (q (q (w 0x26144fd86171896 0x31cc20c89530d86 0x3f548378ef3070a 0x1bac559880c8dd7) (w 0x41bc1c28c7318e2 0x3f546578ef31faa 0x247c37846eb8d86 0x8bc46046f18e8a)) (q (w 0x254c37883af0656 0x31dc51685490832 0x1bc6022897b0dd6 0x25d430b89fb1bed) (w 0x1141348ef30de2 0x32fa378cfd50d86 0x3f5465a86f10712 0x30c2378c6c31de6))))))) (q (q (q (q (q (q (w 0x1fa40478f111756 0x3bcc6a388b120b6 0x3f54361804504d2 0x282c53985010de2) (w 0x1bac63b83ad0e8a 0x28b42a4841912a6 0x282430b873a901b 0x163423a880d12ea)) (q (w 0x3f541d687451416 0x10644a986c31de6 0x1bac63b8a2d0a92 0x30c2375c6f1008a) (w 0x3bcc30b82af13f6 0x1cee7ea86c304d2 0x16a44f887570e91 0x9a43038a7b0f52))) (q (q (w 0x17c40bc8baa8e93 0x11f482d8c3119de 0x1d2430f86c91896 0x3114638873b12ea) (w 0x9a437886eb06de 0x1b0c7798fd5008a 0x31cc516841912a6 0x7dc0fa8cb682f3)) (q (w 0xe1462f89848dd7 0x215c08d88348de3 0x1bc483781e503e2 0x31ac11786eb1022) (w 0x5e40e8804504d2 0x3bcc7ea841912a6 0x46c41441798d86 0x8be1d3908903e2)))) (q (q (q (w 0x159c1b28de51261 0x15ec2098eb5071e 0x3bcc11789370af2 0x9a40bc86b11276) (w 0x2a52117cfd50d86 0x41bc1c283bb067e 0x9a477981d1045e 0x22c2117cfd50d86)) (q (w 0x152430789370802 0x1f7c5c689fb13ce 0x250414f82b1198a 0x2fdc2528dcb18e2) (w 0x1006134893b070a 0xdf426e81930add 0x183c13c82590da6 0x1dfc55c863d0c7e))) (q (q (w 0xd542a48acf1162 0x96617684850b0a 0x96413cc85d0589 0x12143a18733075a) (w 0x41bc43989391dbe 0xa7c779822f0802 0x1b0c6e5873b1282 0x28c0bc86b11faa)) (q (w 0x9e613c8dca84b3 0xb9434284890c0d 0x31c41b286c916f2 0x187c16242ed84d2) (w 0x157c51182ed0da6 0x28c12c893704f2 0x3bcc11784011276 0x1ac43618dcb0e76))))) (q (q (q (q (w 0x59a051cfd502f2 0x8545118b770082 0x57407c8d5684b3 0x46c1038a1d0342) (w 0xd547798bcf0082 0x24dc2a481691faa 0x389a07cc1790d62 0x3d44177814108fa)) (q (w 0x58c0ff81031aae 0x25040b48c7102ce 0x24dc2a48de50e76 0x3e41ef84d717f2) (w 0x311467782f904b2 0x2e34567893b045e 0x28c3ef82ad1862 0x3bcc0bc86b11b96))) (q (q (w 0x3f54361826906ca 0x295c7c88a328343 0x50411e81031aae 0xf44e5816114ee) (w 0x135c0d080af0176 0x2b3c12c80f907be 0x33bc5bc82f91166 0xab46188de5171a)) (q (w 0x31c40b480a30fbe 0x24ec6e58c4506ca 0x8bc200906f04d2 0x3bcc36181790d62) (w 0x16a469140a39faa 0xe241c68c30815f 0x3f5477980a301f3 0x3bcc07c8fd48147)))) (q (q (q (w 0x1b0c14f8dcb01f3 0x11146f241a19faa 0x355c8118c3b1166 0x21d404a8df1012e) (w 0x3bcc03c829500b6 0x6840518fdd1276 0x31140bc86b11b96 0x9a407c8c7106ca)) (q (w 0x33fa117cfd50d86 0x9666f282470b52 0x1cfc41481e9075d 0xc3c425818f0236) (w 0x9644598329145e 0xb1c11789cb047a 0x24ec77980f906ca 0x1b0c13481790d62))) (q (q (w 0x6840518fdd1faa 0x135c3528d0681f3 0x32545e78a9b0ae6 0x29dc1028249126e) (w 0x66c0e88941070a 0x8bc2cb821a845f 0x2de467782b10fbe 0x334c6128b8d0336)) (q (w 0x33144fd860f0566 0x372c5fb893b18e2 0x62a117c269070a 0x8bc14e805b19be) (w 0x33146698b8d0336 0x2fdc6e58c710566 0x3e48378385184a 0x3f5413480a30342)))))) (q (q (q (q (q (w 0x1ac449d86c31de6 0x39c79a40a382f2 0xeec17a8aac81f3 0x686687894082f3) (w 0x5740b084211619 0x58c0568160845f 0x96602f846a815b 0x3f8213cc38f1651)) (q (w 0x28f45e042ed8676 0x77c6838b5885df 0x4160cd810486fb 0x682200c0bf0ea9) (w 0x1120d0c5db0bba 0x15ac5fe40a38146 0x1e647574413822e 0x1086086884c8833))) (q (q (w 0x2a6c1ea841f1c09 0x11ae16782dd135e 0xa5c244c2af0f01 0xb7405142cf859e) (w 0x15ae5608b6a894b 0x21444a681df1015 0x21340ee8bdc8ae7 0x202a342d04d100a)) (q (w 0x2144495894d02a6 0x2ebc49146a5927a 0x1bae4bc88150fda 0x2152378c44d1b15) (w 0x41e44a544218842 0x2bfc6df89508e67 0x1d0e13690528e77 0x126004806b0091)))) (q (q (q (w 0x114035c6411e59 0x3fe23a4c4a514d6 0x29ac11c85b51706 0x16ec2dc8c3d12c6) (w 0x3fa23a4c4a50e92 0x8dc2dc8b83187a 0x1d2419c85b50b76 0x388c1d883648eab)) (q (w 0x11419c8c051802 0x1d2625287490eaa 0xa442d4860712dd 0x344c17d831f1c26) (w 0x1d5636986790c4e 0x12a3d4cd711e59 0x19a4670480d8afa 0x2f2408c7a9064e))) (q (q (w 0x20440e88d9f149a 0x1ea419f880d199e 0x1b5c2a487550d06 0x1d563a48a630da6) (w 0xec666383b11e59 0xe5c1cc83931e5e 0xe4c1d847558eaa 0x38721d8c5b9072e)) (q (w 0xcfc3a687e31a5e 0x3cb414f82b30562 0xb4c05147a9998e 0xce441ac31f1023) (w 0x217657f8bc690af 0x36418486c91455 0x2d7c190821b01c2 0x36679582d11b36))))) (q (q (q (q (w 0x1874168cfc912dd 0x183c3d4833914fa 0x1d543a483b10b72 0x1640d987129163) (w 0x183457184c50b06 0x1b5433c83070b52 0x86a389c321038e 0x1b2418481a30292)) (q (w 0x52619081c70e26 0x16a42a484c510b9 0x18b40a482d3171a 0x91c14f81d11162) (w 0x91453e829101b2 0xce468982b110ae 0x16e430787a91c76 0x25d20d1c7550762))) (q (q (w 0xb440a482d30d66 0xa4406c81a311b6 0xac442b8245048e 0x38ec19c8d1314fa) (w 0xec430785b90f52 0x276206cc7490eaa 0x1d243aa80d90c3e 0x3643a48f6681b3)) (q (w 0x5260dd885881b3 0x23720d1c2f711b9 0x36450c41c785a6 0xb463a480450437) (w 0x86a184c6ad119d 0x35c450c421b8e92 0x86c1d8c7490682 0x1c4e12f89d88d67)))) (q (q (q (w 0x1ace3a486b315f5 0x3eb23aac74915f5 0xbec169862f01b2 0x1d543a483211d22) (w 0x86c3aa40d98672 0x18be3a48a188437 0x19fc27b81511fa1 0xed410d862f0106)) (q (w 0x18ba041c0d90672 0x86a041c0831a26 0xeec1828a5b0be2 0xce40418e2f077e) (w 0x3cb2041c6b30472 0x3663458341192e 0x20c3aa86b305a2 0x12042324083808a))) (q (q (w 0x86e5658e2282a3 0x38642e68f9f1bc1 0xd0c29886a285a3 0x2464d8cf88d67) (w 0xefa3aac24719ce 0x14d23d4c2190562 0x2db426c8ab7165e 0x14d66d38e731e8a)) (q (w 0x142442bc10f09d5 0x22c658a86a290bb 0x30945c6819b1bd5 0x20a460c38517ee) (w 0x165c5f045ab8b56 0x16aa46ec0831c76 0x11ac5a045ab8e92 0x2274035446b8682)))))))) (q (q (q (q (q (q (q (w 0x2cd2035c341156a 0x1123a4c037006a 0xbc801489d848a 0xb6c13e855a923f) (w 0x24c66f08a6c9257 0xb7459b827d0436 0x6f46a5494b85fa 0x32c24a9c73f1316)) (q (w 0x1124a9c9530756 0x156c11449639c42 0x252c5f8496f9be6 0x1124a5c2dd0642) (w 0x3c6c022497b84ce 0x27ee11a8cf2935f 0x28263a089a11db5 0x193a515c5070b15))) (q (q (w 0x129418f4a2d856a 0x1c344d08b1a945f 0xa9c5be885e94af 0x29ae666804494b7) (w 0x1b7c4b98a810da9 0x2e0c09d85a7045a 0x29b636182a50602 0x21f45368a850641)) (q (w 0x29b611a86c31be6 0x3b4c5c18aab0b4d 0x29b63618a6d060a 0x29b470f838d12e5) (w 0x29b412d8e1e94fb 0x1143618a7d1be6 0x25be152896e94db 0x91c16d892b04e1)))) (q (q (q (w 0x2a645ae85a7045a 0xc844bd892b8d86 0x25ee3618df50bbe 0x28744b9893b135d) (w 0x24ac4bd8b3714ee 0x1b0c6fa85df0642 0x24ae53686b506aa 0x212c4748b39131d)) (q (w 0xdbc4b9838512f7 0x5a41aa8a77143a 0x29f61d58cd4935f 0xc9c0dd898b0e7e) (w 0xe141c6810719a2 0x389447c4a9986de 0x2d6c4c5873f0756 0x20e449a881503a6))) (q (q (w 0x1aa43618a991f72 0xdbc495832714da 0x4d409381311656 0x2cdc6778169135e) (w 0x29b435a86c31be6 0x1aa6081892b064e 0x1b643218d6f0c59 0x169c5408abd1526)) (q (w 0x19e460e833d04e2 0x1d24004892b046a 0x412a36cc6c3123e 0xc6c13887499262) (w 0x1b0c48f80091256 0x4d41b089730db2 0x37fc5dc42718d52 0x8dc1408e59155a))))) (q (q (q (q (w 0x2c004892b04e2 0x25cc36c8131024e 0x4c6354813506c2 0x3454138c5b91f55) (w 0xd844b986d90262 0x4c609a86a90d86 0x2b2c441827d0e91 0x2448f813117e2)) (q (w 0x1aa4495831b0d86 0x4d64988e228263 0x4c44b782fd04fa 0x4c649586c30d52) (w 0x37cc677838d1fc1 0x4d42d38c1c8d53 0x4c459a825b048e 0x1aa402289730d86))) (q (q (w 0x1b0c4958a6d0d6a 0x1ed42f1413192e6 0x9d417884cd0cde 0x9d61d583af028a) (w 0x65443288c90dc1 0x5141ac804d0032 0xeac0df80cf028e 0x1dc43a3848f0e02)) (q (w 0x42c0ee8b5509d2 0x4c609889d88033 0x208442181d50fad 0x1ad417340cb8196) (w 0x1ad4843419587d6 0x16140ca82792112 0x19e47a5419593b2 0xe3c2b386d70daa)))) (q (q (q (w 0x214a173c9d90d86 0xb9c41881d70af6 0xb9e0ca86db11e2 0x3eaa178c57b1671) (w 0x1b5c36a83650cf2 0x24ec178838f0ace 0x65436d82e70d6a 0x334a0cac9d90d86)) (q (w 0x18480d8aad0566 0x2fdc1de8a6306ce 0x27640e88195070a 0x19c432f419592e6) (w 0xbc61318cbc85cf 0x2dfa2f1c80d1b69 0x16d481846a983a6 0x93e005824e8db3))) (q (q (w 0x10623a4c9b91bbd 0x109458844199b4e 0x214e5318d3c8f6b 0x31d2441ce491e31) (w 0x75c384492b87a6 0x24b6141892c8e13 0x6e20a9c1df02a5 0xf1406b41b98216)) (q (w 0x1d7e0c4875e81af 0x296a332c6650d5d 0x392458c46af8902 0xdf60a1837c9263) (w 0x1a924d7c3551fa9 0x12c2ba45738ae6 0xf6e1ed892a8aeb 0x20ea352ce49150d)))))) (q (q (q (q (q (w 0x74c0dc483b867a 0x1246248851c8373 0x1aba28ec0910ebd 0xab481e46af83c2) (w 0x226613488988ebf 0x2ff2495c9930379 0x52a370c6e1009a 0x3bac4ab414b8bca)) (q (w 0x26e682b88f09327 0xbac26680d10e49 0xcb457081450622 0x1ce4380850d021e) (w 0x34651e87b90ee2 0x61c53b86b50f41 0x198c28f86d4899b 0x3f82392c9730d86))) (q (q (w 0xe341c48e1f0d6a 0x4d252dc97306ca 0x19e43924a6d84b6 0x296c4b9836114da) (w 0x3ce41b343618d86 0x1b0c537897306c2 0x13a21b0c04509ca 0xd844ec44e597b6)) (q (w 0x19e41598fae86c3 0xef413d8aad10fa 0x27641c28bf714c6 0x293a392c9730d86) (w 0x141c670487d870a 0xa4e149901a949f 0x345252dc50d0031 0xcbc1ef86d508aa)))) (q (q (q (w 0x378222ac6710bd2 0x28345154a6d9bb2 0x26dc3a38240950f 0x9064f1847d0f0a) (w 0x35254cc32f0da9 0x1da41bb804d003e 0xeac5fe8b471c7a 0x7e3a3848f0e72)) (q (w 0x3f3206ac5770db5 0x225c09a4ab3897a 0x27640258365199a 0x4c41b0807112e6) (w 0xa7c022857d0d86 0x6541d583af06de 0x2ad6098836100e2 0x2c42a888ff0aa9))) (q (q (w 0x1f42bb86db0b16 0x44408a857d1236 0x262c50581bb037a 0x65455a873f0e8a) (w 0x2c6098836100e2 0x2c44ac86b51271 0x882058c131117a 0x1c5437287230002)) (q (w 0x16bc12b837706f2 0x1a4418883ab075e 0x262c4d086ed0e7e 0x60dd8a330e1a) (w 0x1194110c29f1d11 0x1c3c4c58a110d1a 0x3e9414e455588fa 0x15540de80790536))))) (q (q (q (q (w 0x174436d8a6d16a6 0x13fc2bb804507c2 0x246c02580010206 0x19e42d385bd0afa) (w 0x194433186670cd2 0x1c45378973032a 0x4c445e86c306c2 0x2c428089d906aa)) (q (w 0x1a3632b8a988aab 0x30746458e071e75 0x12c022868d1036 0x6540de80790afa) (w 0x27640db8a6f12e6 0xd8403886c3097a 0x2604187468d8262 0x16bc12b86e50e2a))) (q (q (w 0x43488111022a 0xeac1bc8377075e 0x278408882cc8003 0x1ca438c82531466) (w 0x132433787af0f62 0xddc1bc80010b66 0x1bb439f83ab075e 0x1a34386898b1342)) (q (w 0x65436186510b7a 0x22f40c989730d76 0x2c44ec83550262 0x35cc44040018aaa) (w 0x246a058c23d008a 0x6f4154807b0afa 0x2c44f0873714aa 0x177438b86e50e4e)))) (q (q (q (w 0xde414f85af04ae 0xebc348836f06ee 0x194439f87b90756 0x22f40db8193032a) (w 0x155425e89d906aa 0x169c33086691f6a 0x4c41b080710002 0xdbc7e641158d86)) (q (w 0x94e4ec81b70326 0x11439681350531 0x268434885dd16a6 0xa7c12983ab0e82) (w 0x30747da868b032a 0x169c330866912e6 0x3cea129c0790d86 0x17745a980450e5a))) (q (q (w 0xebc3a089a10d22 0x4544c581bd04a6 0x1a2c53781950222 0x22f44ec81b70326) (w 0x30747da8555097a 0x169c330866912e6 0x4c41b080710002 0xa7c05840018d86)) (q (w 0x1cfc1d583af06de 0x40dd8a331316 0x276445e8555097a 0x4c41b08071032a) (w 0x60db81930d86 0x443d86b510e5 0x4c419588bc8003 0xd842bf80708163))))))) (q (q (q (q (q (q (w 0x2c40008d5f0262 0x20c435a88288003 0x1b0c29080448163 0x4464b989d9071e) (w 0x96c36a86790019 0xe3c3618a6f008a 0x2c4088897313b2 0x27641c783650002)) (q (w 0x203400080b112e6 0x4c4361836100e2 0x1b6c2c38bea8003 0xa042d1857704ee) (w 0xa4c0258d551772 0x198c33486790afa 0x21d46af8829097a 0x29bc35d8a77143a))) (q (q (w 0x22f4361836100e2 0xd9c03083550262 0x25cc4ec8bf7070a 0x2b4a088c0011372) (w 0x15dc36d880d0eb2 0x4240dd870d1342 0x1b0c13b857f1abe 0x824556411593b2)) (q (w 0x15fc1fa425398c2 0x444005811504a6 0xd840388a6f032a 0x2fdc09888bd0d86) (w 0x25cc00089b9070a 0x15fc7a8411193b2 0x168a08ac38504a6 0x12c6aa8bb90502)))) (q (q (q (w 0x198c33c857d0526 0x1aec08a87a1097a 0x4c41b0807114de 0xe141b380610d86) (w 0x4564b989d917ee 0x1c344d08ad301a9 0x42433181bb0cd2 0x13343d08d5f097a)) (q (w 0x1b0c1b08071032a 0xd9c0308131117a 0x25cc4ec8bf7070a 0x44435a811504ee) (w 0x1eda030c0011372 0x8443f286db0a26 0x15fc6af8f51041a 0x9dc1b3857d1236))) (q (q (w 0x18408886b5022a 0x25cc1c28bf7155a 0x29bc00089b913b2 0x1b0c098836100e2) (w 0x15f40258b010cf2 0x25cc36189d91372 0x4098836100e2 0x11542778a8a8003)) (q (w 0x3ec453f89ff0b4e 0x25cc82f800113b2 0x4c41b0807114de 0x27644cf80018d86) (w 0x5a409a836c80c3 0x184361838d0712 0x6000897313b2 0x35dc46e8d7f1d75))))) (q (q (q (q (w 0x20c102859d1096 0x18604182051abe 0x344c668861f1abd 0x3545dc8d5a81ab) (w 0x35604182050b2e 0x28c088c1251abd 0xa7c1da904110a2 0x14342cb885501aa)) (q (w 0x216403085771092 0x20c10282170fe2 0x20c102884b1aee 0x8443de882680c3) (w 0x3560e88c790aee 0x205441c81b91269 0x40d4022411592fe 0xe5c794412580f2))) (q (q (w 0x185c2cb88dd0dae 0x1b4209ac929125e 0x16ec2dc895f0096 0x65619c8dc88097) (w 0x1bbc46e89c30dad 0x3ca2129c5f712ee 0x1bcc31e860f15e6 0x109c4b487a5032a)) (q (w 0x94c24084332052 0x31e43878ab91422 0x1fac4a2893302e2 0x8440e885ab106e) (w 0x16742bb80610432 0x18bc0418597146a 0xe5c1d98f2c832b 0x20c2cb8a350dae)))) (q (q (q (w 0x15dc7db42538c5e 0x187c0418597146a 0x94e051862f04a6 0x19e409c82910cf9) (w 0x1b54190831f1c26 0xe4c1608d13171a 0x117431982530672 0x86410282170b56)) (q (w 0x20c2cb85770c5e 0x24bc0dc8974840b 0x6e64a0880f1066 0x3aec30b83b50d05) (w 0x85c0dc88dd15de 0x15dc31780610422 0x654041859d0b2e 0xae47db41b9840a))) (q (q (w 0x2da44d542539d76 0x26841f0896716c6 0x1c3454b8797095a 0x354286810b17aa) (w 0x250479b880f0fce 0x864108821703a2 0x35446e825281ab 0x65410281b9026a)) (q (w 0x16742bb80610b56 0x18bc0418597146a 0x4c416e89d881ab 0x4d61c988968263) (w 0x35436180d50261 0x1f44605901c81ab 0x1842d580d500f6 0x3342030c0830432)))))) (q (q (q (q (q (w 0x286206ac7e300f6 0x11406a8e3b0c82 0x18404185ab0af6 0xaac57b83bc832b) (w 0x18402281950373 0x3694392419580f2 0x2c9414d8cc7062e 0x117415887a90372)) (q (w 0x65404180790b56 0x3efa0cac04500c2 0x42102c38514c6 0x221a10ccda31b4a) (w 0x112129c2050d1e 0xe0412bc3bd0556 0x184810825300c2 0x94c35d8a1884a7))) (q (q (w 0x288419f81148527 0x1844a3885b12fa 0x15ec2bb8253032a 0x3eda08ac2930106) (w 0x15dc36c80611ca6 0x38a480941958106 0x28c0ca8a188553 0x2934808419584a6)) (q (w 0x1840228253022a 0x38ec4d788e0822b 0xa4c1298061022a 0x18471d8a18822b) (w 0x1b647db429384a6 0xa4c50c8a4d0583 0x94c0308045022a 0x3b3a08ac0830aee)))) (q (q (q (w 0x298c36a8d7d1f6e 0x15dc1cc85670a06 0x1c7412980611432 0x1c740ca8083022a) (w 0x364030c083022a 0x28ba08ace3b01b3 0x1841a08a191556 0x184035846a832b)) (q (w 0x1642035c1951432 0x35c408a80d90cfe 0x1ac0308341008a 0x340c0a5406b8106) (w 0xa0c76a80d8822b 0x1841a08bff077e 0x38dc035414b80d6 0x94e1d88060832b))) (q (q (w 0x84425283a3008a 0x6540898b8f05ee 0x18403580830296 0x36418285908423) (w 0x65408980830296 0x2d02041c0610682 0x84408a808304a6 0x1ac5c781950226)) (q (w 0x26a030c0610682 0x9644b6406b8936 0x9f414186090c9a 0x414446840838516) (w 0x3f8c525880481b3 0x213446c88588227 0x2e943128d62822b 0x21346a3811510aa))))) (q (q (q (q (w 0x210c8538e2c822b 0x21040a68b010bb6 0xdbc6b186b910aa 0x2e94754860f0516) (w 0x2ae43c287470ce2 0x444428414b8efe 0x216442384210bba 0x18441f411190aa)) (q (w 0x19a47308ad31086 0x53636b86d106de 0x5343078d610221 0x26840a588590a26) (w 0x4543c2877d0e8e 0x213440b8551108e 0x3f8c4068d771096 0x212c2bb884d0afa))) (q (q (w 0x1e02088c57f0fe2 0xa1c7078115971a 0x2b9c5418299082e 0x206c4d5822b04d6) (w 0x12f427c84b90cc2 0x36944068b630b4a 0x34fc10c414b8afa 0x12c47258cc8829b)) (q (w 0x378c12f874919fe 0x6562d2814d0432 0xabc3268d9d0c11 0x84630d825f13da) (w 0x1e32129c7431a45 0x383c14c42938c62 0x1932187cae7059b 0x112c30c8b6b1f4a)))) (q (q (q (w 0x15f40a680448673 0x316c5738336867f 0x306c31882870502 0xcde1ec857d0f1a) (w 0x1e3419b861b0431 0x22ca19bc57d07b2 0xda21a0c8030212 0x412a1b0cc5b15c6)) (q (w 0x4a427f8031006e 0xdde128871e8253 0xcde60d833712e5 0xe521bcc3a1035d) (w 0xe0c59642098412 0xe860e8904d1fc6 0x13e4646814b12e5 0xb7419b866b0d12))) (q (q (w 0xec66ec87808747 0x9044db87591371 0x22f4196851308fa 0x9dc7d88b531236) (w 0x15f467e82188483 0xfcc30a84fe8767 0x203458283df0cb6 0x15f412043b59cba)) (q (w 0xecc1d882dd101a 0xb741d08e5d101a 0x13fa120c3a30afe 0x1a821d0c65f0d2e) (w 0xd341d084ef0cb6 0x1e042e98c8d0a9e 0xb8416e81371cba 0xba402241378afe))))))))) (q (q (q (q (q (q (q (q (w 0x153c37143a38b9e 0x4dc27a83a304aa 0x3974120878113be 0x11c835413785ba) (w 0x1d2417389728483 0xe8e0228e5d0f02 0x26c428b8a890481 0xe8c27d89df0a9e)) (q (w 0x15fc39085250f02 0x4dc0228e5d066e 0xa1c66642418aee 0x19ac1d1c38d0dae) (w 0x2a2410e8ce51f7a 0x26c417485170a9e 0x11419b880d0afe 0x277c1d8c7810aee))) (q (q (w 0x4de12081371cba 0x1d244a7851701dd 0x1143c083b11362 0x15fc2be89131cba) (w 0xb842bb813710ee 0x23ac194851081df 0x262c39f80450a9e 0x98455481130376)) (q (w 0x21dc72e87811362 0x3bc402810905c2 0x4dc42682dd116a 0x112077c5770afe) (w 0x1b5a077c0ef1036 0x12c209bc38d1bba 0x4dc4b98ae304c6 0x13e42ec8de719c6)))) (q (q (q (w 0x20342be80ef0cce 0x29fc50c40ef9cba 0x3e6436b424181de 0x332400081950c3e) (w 0x13e42ec8de70482 0x3974406857d0cce 0x2aac2ec424181de 0x90427c84bd05c6)) (q (w 0xc741da42e381de 0x1894314861f1b62 0xece51480448763 0xec436b827d0506) (w 0xc8a1d8c80d0ce2 0x17542ec869909fa 0x13d42e786a287eb 0x105c1d085d2882f))) (q (q (w 0x197c1fa831d062e 0x1a241d887808743 0x90472e83370742 0x34c21d0c2e30cbe) (w 0x18a436b827d0506 0x203461183df0f02 0xec61208e5d066e 0x2bda1fad00b19c9)) (q (w 0x1e04126874f00d6 0x300c1ef86230dae 0xeac4c689da80d7 0x26e459980ad1752) (w 0x3e8403c809b1abe 0xdbc1fa839715ee 0x18a45cf86d709ea 0x33fc1da83d30486))))) (q (q (q (q (w 0xec40358781049a 0x20342bb857d0ce2 0x15fc32f8e5d066e 0x374838800f0016) (w 0xb8c1d08c8901c6 0x12c2035c24101de 0x1ac50c40dd84be 0x97c215406b81de)) (q (w 0x2862120c21901df 0x90e022857d04a6 0x93622c844d0c09 0x94e4ed90150379) (w 0x316a171cae30321 0xcde12f830f861e 0x642121c33f0485 0x90c4b9433f80b6))) (q (q (w 0x97612e8ad68487 0x26a1d0d071067d 0x3fc1d8c00b001e 0xa2c3c0437986f2) (w 0xed653f8ea9174a 0x8621facbad1151 0x90c4ec804519fe 0xce45eb44178afa)) (q (w 0x1f341968d0a8673 0x20fc42c87f110aa 0xdda210c84d10a2 0x3cea1bbc18b1ea2) (w 0xa863c08e230542 0xb7436b82870855 0xa8409b838d04b6 0x90c0258417008a)))) (q (q (q (w 0x15fc2be865100d6 0x87c0da404b901a 0x1edc3ba406b81fe 0x3e345e18e451f82) (w 0x2a3207fc5770afe 0x244c4a887e11b7e 0x1404094421f909a 0xf64035821f01fe)) (q (w 0x256c4ee8427086e 0xab41428ec5127e 0x33342a78377053e 0x16d42bb857d0422) (w 0x15fc170865d1bc2 0x5a440686591532 0x11416e804b0b4e 0x16944b940ff86d2))) (q (q (w 0x196454c80ff0253 0x1aa07fc80d0096 0xf4c1ec8b1d0a4a 0x3b141bb8063086e) (w 0xab414289730b4a 0x15f4666854f1716 0xb741708de10aee 0x12c32c8a990afe)) (q (w 0x1ae07f8369101a 0x154304844d086d 0x1ac0224055851a 0x1ae0258de11dce) (w 0x203432c8a9912e5 0x90402240ff8096 0x321407f85a5043f 0x2a6403583810716)))))) (q (q (q (q (q (w 0x20342be865905ba 0x87a035c04b1bc2 0x1a2427f869b0642 0xf4c1ec866307fe) (w 0x8b421b8dcd097a 0xa0c55f8f5100c6 0x98c2d283650716 0x203409b857f0afa)) (q (w 0x12c6f0806b19c6 0x1ac406813712e6 0x112035c04b1bc2 0x136434440ff8a9e) (w 0x90e2d28240826f 0x112150c06b1431 0x13fa170c1d1072a 0xd440ad83f3029e))) (q (q (w 0x19dc2d383b907be 0x187c31482870cae 0x289c36b86d51d52 0x203403082a1072e) (w 0x53e0258de10b6a 0x56e754828b1749 0x27621bbc32b0f75 0x1b5c50c439580d6)) (q (w 0xe5412182870506 0x3784406857d008a 0x2762121c06b0096 0x40cc2d343958b4a) (w 0x2d021ffc61f050e 0xa0c4ec85a513d6 0xc8479983ff0dae 0x56c72c8bcb0cb2)))) (q (q (q (w 0x1dac3ef43ff901a 0x286220bc07b024a 0x55414443ff87fe 0x89c04d80ed02ae) (w 0xa0c57b89eb04b2 0x1b5c1908c9d064a 0x187c32c8657031a 0xa845e587a515ba)) (q (w 0x11409583950b4e 0x1ac0a7824307fe 0x20342bf857d1bc2 0x1ae4463404b8096) (w 0x3b6355895680d7 0x136a095c1691295 0x1aac683414f843a 0xcb475641559fea))) (q (q (w 0x6362bb8eec82af 0x2e343308a9915e9 0x12c406818d0cf2 0x26ca0c6c577126e) (w 0x12c4068b8d0ae2 0x19d433c897e8487 0xb5c1bf8a5c84b3 0x251c35c88e112e6)) (q (w 0xa86025880d0f22 0x84c2a985450fd9 0x154a1ffc94718c2 0x26dc6708d1f041a) (w 0xffc40a8ff5065a 0x231449183bb03a2 0x19e4182825910b6 0xa8433486750602))))) (q (q (q (q (w 0x12c2bb857f0afa 0x36244b9420d831a 0x1aec02282a19432 0x28621ffc04b041a) (w 0x310450c444d86fe 0x2b642a9437d86fa 0x424355844d06fa 0x1aac401437d8d76)) (q (w 0xdf658b837d089b 0x22cc40190910fbd 0x3c243c2848f0d56 0x2f3435d837d132a) (w 0xdf635d8d4b0d76 0x3a342778bf51431 0x12c2bb857d06fa 0x15fc10686bb031a))) (q (q (w 0xc2616b830886fb 0x12f450c837f1f99 0x31842bf83090cc6 0x3f32184c6bb0096) (w 0x1aac18444558276 0x8361ff837d041a 0x283a059c0b31359 0x23a441488cf2152)) (q (w 0x15f435d85530d56 0xad414f820d031a 0x4012184c577008a 0x25048548af306e2) (w 0x23a44a38829119e 0xbf41818fbc86fb 0x2e3436a866307ff 0x238222cc04b101a)))) (q (q (q (w 0xc241be84590d72 0x634025880d0afa 0xa7c106857f1f42 0xc262bb8045056a) (w 0xc24150c6790541 0x2ca184c0450096 0x5840ae862b0876 0x350c5bc811f04d2)) (q (w 0x15f418083070cf2 0x12c11c8235101a 0x3f32059c045056a 0x2cc33184bd07fe) (w 0x12c2bf830905ae 0xbf418181628167 0x13bc27d84bd1f9a 0x12c2bf82d70cc6))) (q (q (w 0x13bc27d81628613 0xffe36a8a1886fb 0x10ee025880d0b5a 0x10ec1be830307fd) (w 0x10ee184804b101a 0x10ec1ffc2fd07fd 0xa84025880d0612 0x11402580b30176)) (q (w 0x57427b81668167 0x13bc27d81648177 0x2ec18382f90cc6 0xc0c7e640bb8096) (w 0x198c184c4bd1f7a 0x12c22c8a1905ae 0x15fc2bb80b3043a 0x148c023443b841a))))))) (q (q (q (q (q (q (w 0x3f3408f800b02c2 0xbec2bf8d4316f2 0x10ea08fc305060e 0x10ee022804b0542) (w 0x11643318ab31431 0x10ec18082fd05ea 0x12c2bf80b3043a 0x1152059c577041a)) (q (w 0x10ee16b830105fa 0x12c21d82d70611 0x47c33143098afe 0xb5c21d80bb0612) (w 0x87450c804b0afe 0x2ee106857f0aee 0x47e01480250535 0x87405d867908b1))) (q (q (w 0x83402585770afe 0x8cc13580008177 0xdf4056803d0532 0xc0c27784fb097a) (w 0x2e3436a866305fa 0x2cc022804b101a 0x9a450c40ad8176 0x2cc022814b0856)) (q (w 0x12f461740b3815a 0x2cc4b940bb8096 0x12c02282a1015a 0x2ce3a38914815b) (w 0x5542c58cb10f0a 0x15fc7d0818d1432 0x154c056820d158a 0x237a0a5c9730aee)))) (q (q (q (w 0x41743628b731c52 0x5561b78fdf1fb6 0x262c0dd86b90681 0x34345838e290e7e) (w 0x1b541b7838902aa 0x2034562814b0cf2 0x15fc7d0818d0096 0x2b40888577041a)) (q (w 0x207c1bd88e0815b 0xbf43504111953a 0xb5c5fa8fcd09de 0x19d412180bb1432) (w 0x2b62bf804b015a 0x12c50c838714b9 0x35a205dc001015a 0xb5c05d414b8cf2))) (q (q (w 0x12c056814b1432 0x22743a940ad901a 0x13ec19082fd064a 0x2ee02580ad05a6) (w 0x13ec190830107fd 0x2b4025880d05a6 0x3f3450c40bb8176 0xc0417e86d50176)) (q (w 0x203427d84bd0642 0x15fc056804b05a6 0x38447b98a188177 0x16b433183010cf2) (w 0x12c05682d30176 0x2b61f484e68097 0x31ea05dc7070539 0x18320aac99518c2))))) (q (q (q (q (w 0x167a0c6c60504e2 0x43c5d3420d97ce 0x24ec35c88d48487 0x2a6c7658eb68543) (w 0xbd46f0430989be 0x13b2173c2e713fe 0x6642c44341951e 0x3c5478c41998b16)) (q (w 0x28a1bec3d70a66 0xffe36786271e32 0x20ac47581ed0fc1 0xe542f1443b9efe) (w 0xe560518a190ce2 0xdf65e78f6f06f9 0x115630f8abf1a29 0x32547ef81031b21))) (q (q (w 0x135c22ccb571e06 0x3edc78a83490a02 0xdf45fc881f08aa 0x23446ad81531fb6) (w 0x232c2bc8581119e 0xe5446b85a707d2 0x178c46a804b15a2 0xe560518a190ce2)) (q (w 0x140426b8459103d 0xdf478a834917f2 0x23446ad81531fb6 0x12c56885790b02) (w 0x28c50c867111aa 0x29ca22cc8cf13b2 0xa7c15a88c70876 0x325420c8b8f06de)))) (q (q (q (w 0x38b45fc88d11536 0x135c2998531008a 0x152478a83490a02 0x178c4ec85a511aa) (w 0x11ae0518a190ce2 0x3594121847d11b5 0x3c3470c82fd1fbe 0x12c568854911a2)) (q (w 0x28c50c86710bc6 0x3f6c22c900d13b2 0x1e542e0424388d6 0x176c4638107003e) (w 0x3a3440f83271fbe 0x103c6ad883b1516 0x15ec20185930ace 0x2b44328846b0486))) (q (q (w 0x168446a88c90096 0x178c4ec85a511ae 0x3c640518a190ce2 0x286446a89d908aa) (w 0x2fea121c3950146 0xd2c1a18f311626 0x112446a846b00ea 0x17f468a85a50c06)) (q (w 0x90c33885e313b2 0x32aa1cac0a31432 0xaa47db81d30512 0x26d440f842307d2) (w 0x40346ad88db1516 0x165c2c985671446 0x15e42ca857b0806 0x235c46a804b15a2)))))) (q (q (q (q (q (w 0x27642fe8d150b4a 0x28c50c86710bc6 0x116612183951fb6 0x3cc42b780830a59) (w 0x3c3417e85a51f6e 0x3dbc1ff446b8ce2 0x3c3423584d70ade 0x17f468a839508b2)) (q (w 0x178c121844913b2 0x12c46a8a190ce2 0x4645e042438146 0xb9c31b84ad191e) (w 0x3c3470c8fdf1f6e 0x3dbc1be841f1fb6 0x12c568854917f2 0x90c35c893713b2))) (q (q (w 0x19c42f185b50a02 0xa7c5f441198146 0xc241c9841920ba 0x276405182430a92) (w 0x112422a8fe10a02 0x32542b78bcf1052 0x19c44ec84d70232 0x90c35c89370146)) (q (w 0x14b437387c48233 0xa0c2b7882907d6 0x3f8482e8449073a 0x1a9417e8fa90c12) (w 0x27642d285490d9e 0x90c35c89370bc6 0x46453483270ce2 0x2e047be43958146)))) (q (q (q (w 0x323c82e85090032 0xdf41a384ad1fb6 0x2c744a0888305ce 0x34546b2860f0c3e) (w 0x29a42ed8327072a 0x152449b81191516 0x90c35c804b15a2 0x19c42f189d90b4a)) (q (w 0xd2c7ed40198146 0x1d1c24789d30d52 0xfa42ed85c10f2a 0x356c5458829064e) (w 0x164c2b3840f201a 0x40e400c85790af6 0x12c56889d90b4a 0x16d42d082430d72))) (q (q (w 0x6605186710bc6 0x63208cc2e714d1 0x6450c42438b4a 0x19d45ca80168033) (w 0xdf6509875a85cf 0x420f86170611 0x2e944d98b8d09be 0x56c78c83099d52)) (q (w 0x28c50c8019146a 0x3a407389fe8033 0x7dc2d880d8872b 0x2b206cd05d1fb6) (w 0x3d9a1f5c9e314a6 0x18ec1d443ff8032 0x3f7c215832b053e 0x103e1ff85dd0b7a))))) (q (q (q (q (w 0xfa414f8e6d2019 0x14643d184ed1a9e 0x8f42e187931312 0xc8418f88670206) (w 0x11420789d701d6 0x30741b785a10bfe 0x3edc33c8b8d0daa 0x183c2dc804b15a2)) (q (w 0xffc2ee84ad0c3e 0x340098866881f 0x103c82e44198022 0x106433c86d50726) (w 0x3072207c5b90c3e 0x103c81c85a5171a 0x103e2dc861f0832 0x419c2078b8d0cc5))) (q (q (w 0x187c2dc84190cf2 0x27945a4440f8c2e 0xab466844499a9e 0xd9c2708fea88ab) (w 0xb5c0514459835e 0x126e124829c88d7 0x1326044803d1399 0xffa266c3431ce9)) (q (w 0x386428f8efb06d6 0x3c5c53481190bfe 0x1b3c2af868b0c3e 0xdae1c989e68233) (w 0xa1c26ccd150145 0xb2c42544df8506 0xcac48c42cb9166 0x13be10b8a2689c3)))) (q (q (q (w 0xb5c7e48f8106c9 0xec6ca44f58712 0x39fc05381510bb6 0x120455c86f91422) (w 0x4ac7a4403b854e 0x1c3c0df81bd0206 0x1c2446780a30076 0x17e2053c07b054e)) (q (w 0x3ce479e8ddb09be 0x40c7a481691296 0x159c12981bf037a 0x15ec42585950abe) (w 0x3f32095c93b0aee 0x171c0b38a8901e6 0x3f8454080a282a3 0x108c32486c90c4a))) (q (q (w 0x233c193836f02a2 0xa7c38483af075a 0x2ce4053894100f6 0x212c488882911d2) (w 0x13e63ce80a289ef 0x42d432685a70d92 0x262c39f84f70bce 0x1ec05389410256)) (q (w 0x165c2ca855f0aee 0x15e4488884b0b26 0x159c59c88e91052 0x29e49d8a230af6) (w 0xdbc1b88151119d 0x20a41d783ad064e 0x3372095cb3911d2 0x5a40b28f3d0686)))))))) (q (q (q (q (q (w 0x6fc0de81031e92 0x274a27bc93b04a6 0xa2471085c7064e 0x247403b8231046a) (w 0x31c064889500a6 0x262c39f812b053e 0x158c2af857709ee 0x212c2c985970b2a)) (q (w 0x1042bd85671672 0x24ec51180a70fbe 0xb4c4f08fde89ef 0x19e433184f5058e) (w 0x251411e818f0146 0x3c5425f829d0e7e 0x3f8400780570256 0xa1483f829f056a))) (q (q (w 0x1e406180c7112a 0x29c3ef804109ee 0x15dc49d88e91446 0x16542b1855f0ace) (w 0x29e2bd85930b2e 0x4ae0b282ff02bd 0x1aa27bc56717a1 0x2c9c035c4f703ae)) (q (w 0x210227dc98b0ace 0x40c27d84fd8d72 0x31c83f800f2106 0x159c2bd80790186) (w 0x165c2ca85630abe 0x94a27dc0a70b26 0x159c27d8d5b00d6 0x1ae4c580a70af6)))) (q (q (q (w 0x1e74129c6c90f19 0x176c27dc5c10b42 0x15d44778c5309ff 0x159c2bc857b0c26) (w 0x165c2ca85630abe 0x23b451185770b26 0x29c35a88f10146 0x144e2b380b08a07)) (q (w 0x4ac84182850025 0x1e408180c3018e 0x5c40eb8c790376 0x176c1f484fa8a2f) (w 0x288c3098575105e 0x1b6428b88250a26 0x159c2bb85790146 0x165c2ca85630abe))) (q (q (w 0x262c053857b0b26 0x13ee4c4806b0a06 0x13ec4948517104d 0x157c2b385770a06) (w 0x29c2c985970b2a 0x13ee03589891316 0x15d470a84ff10a1 0x158c2af85670c26)) (q (w 0x21242c985970b2a 0x15ec2bc8d4d0aee 0x28c4c4857b1abe 0x2b1a035c06b09f6) (w 0x345427dc5c71be6 0x30411a828904fe 0x31c064805300ee 0xa0c13d84fa89ff))))) (q (q (q (q (w 0x3f3227dc23509be 0xe2416b85038ab6 0x13fc27d8f3b0256 0x158c2af85670146) (w 0x213c2c985970b2a 0x13fe2bd8d5b0af6 0x1ad45998ccd113d 0x18244dc80b114ca)) (q (w 0x1dc060828904fe 0x15e402980a913e2 0x165c2ca85630ace 0x3ce47d2836880a7) (w 0x5c40b9881f1596 0x3e41b240a982d2 0xab405040c186d2 0x420c3bc800b001e))) (q (q (w 0x3045e840a18256 0xd9c5dd40f99f4a 0x3e419d82f5148a 0xea41b780a1005a) (w 0x28614f83271042 0x39407cc6630145 0xbd4180802d0282 0x165c2bb812b0676)) (q (w 0xeba144c57b0b26 0x17c4f843a983ae 0x145c76289b88a2f 0x28414483a919aa) (w 0x15e402980c9053e 0x16542af85670aee 0x29c2bd85930b2e 0xf5c27f806b0e7e)))) (q (q (q (w 0xcec0a04053864e 0x2400780112106 0x30c063828520fe 0x159c2bb857b00a6) (w 0x165c2ca85630abe 0x16a2029c3d70b26 0x185c30682bf1c26 0x1ac85e862c80d7)) (q (w 0x1bc400480570282 0x8d406180c700ee 0x8cc042804480af 0x12fc3318057005a) (w 0xc1c54480f30da6 0x59c0b285c70606 0x157c2b3857700a6 0x164c2cb85950ac6))) (w 0x1ac44af40538af6 0x14c51180578db2 0xb12029c0a70aee 0x35c237084a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(3,14794586003383372562438),(6,125356406571143),(8,125356406571147),(9,125356406571155),(10,657604719695413264),(11,9187577560622870315190),(12,2039994),(14,1271282688770091462077457424766480533688680471),(15,589388002770738417019819339684221330645021),(16,1349335297463611990350640413746811213680492578),(21,569517707961641409315949715604),(29,70619618791591853543300132922932207630),(33,38552277366826182375814960730726334598),(34,174),(36,53199119357152700186869899),(37,1990871),(39,454634856505781752285016908601761049657410),(41,76472860120859545632383112),(42,8670897551285893161101),(43,15369683035),(48,1581239),(51,29319698112917294823981078),(53,1031438676763484304),(56,14362787926),(58,76473745663674070125183129),(64,193138594659002634868287946758),(65,132506923278509),(67,8966176068551893532811),(78,927837191354318991),(79,963870386419859607),(81,242),(82,29319661219450040407744537),(83,9335065932722112503898),(84,5132014186301136766897210226106395),(86,12618036865563303231567),(87,73148683092340885102649482),(88,15704752156),(89,15975938816553603498016),(91,1396214294534086678),(93,7637758287067730985106),(94,1094500065857601695),(96,6936818038314202529935),(101,864778000343892001),(102,8412557571358731878550),(103,708186330525489717430808944659),(104,6957173539756478022558477596229657),(105,3813882065134531181969828853543102339344777250),(106,6641602572542429224975),(107,2028471242300489109506482273075206),(108,1008911882130751521),(110,73450914551748141218373770),(117,116010826260627),(118,138553498271835),(119,8671005642625155195053),(120,12987070831177367224352),(122,8117409665079062012051),(124,16376283314),(127,12953542829),(128,995394484165582994),(130,66800826086393288456257672),(131,864778000343957537),(134,34156139369260888915304480),(136,1135009371148263485),(137,8264852999535111446559),(138,1139536064815718572),(140,5132066197314425093384837353111766),(141,1139513521471742109),(143,96768768417927),(146,129204428840975),(148,138554774446307),(149,7969808679346279465096),(151,824254950485975175),(152,16309371063),(153,824246153117778006),(154,1139544311153041589),(155,1135043461982658740),(156,963857191877664907),(157,1099011912359174291),(159,9150670557278186627245),(164,86447346399141259898994710),(165,1139544311152943261),(166,8892389113699075784879),(167,304924905965468774488509382595634906923144),(168,35893456222550681565025116658213265544),(169,436899197472727065),(170,8265010639266368323617),(171,299615645461932311582196629529),(172,26296202859679909463449626),(173,1139547611231649965),(185,711654509138894875),(188,8412584595705744941216),(189,282277532887434866873424109578),(198,129207784521908),(199,3383607),(202,74962366992199751524843695),(204,871582330290318916059782643791),(206,19647110820264355939172374),(208,76473228853040000707387482),(209,851280947034923158),(210,6862837357200896417807),(211,8265105211560008229007),(212,710614156725252678529719926816),(213,16913186902),(220,869290946961080462),(224,86446092128651533319618574),(227,1094475326912929942),(230,16926990841650492131721238),(253,85770296369245),(258,1139516821147648172),(260,869290946961055897),(262,584378731273543599210492444832),(263,73450914551760239201837231),(264,1085496716638412973),(268,129206442164396),(269,8412557572458243514522),(271,8671005655819697422512),(272,96218407903247),(273,1040445325188653191),(274,194621209395299),(275,91819019944070),(276,94018043199622),(277,98416089710726),(278,124804368777350),(279,564567458592767445992035500180),(280,95117554827398),(281,99515601338502),(285,16242262243),(288,71032878332474961285218479),(289,1094503917571096756),(294,129207784546445),(295,8486344547653704138899),(296,126456052375686),(297,76473598053691585059209420),(298,1044962122311057582),(299,106115489964192),(300,1103515511516266616),(302,8633913992245639692430),(311,837765199746654346),(312,15906275499),(313,70729023428980979902242951),(314,16071096930394177003813740830624659815781379848096108085714966),(315,15704719384),(316,1139513522008613021),(329,76171182131347189663367340),(336,1876154),(337,1040432681274695830),(338,1094478076094898315),(340,837755294678491163),(352,133605025546412),(357,3691789771676956317024731282014237),(358,76171182131347187582713998),(359,596756014607177867081553363110),(360,75264598429086809742213287),(365,842273747041968275),(368,106114483200033),(369,8670987630424460845202),(370,1103514961828012178),(371,1121529913650462901),(372,842269349196906635),(374,833266547921461338),(375,15237447501882203758617),(376,1085496717980688557),(388,1139547611231649973),(391,76171182131347189663129770),(407,139103456174267),(408,1917157),(411,76171182131347189663129773),(412,76473450479740095229968564),(415,837756402512576655),(416,1616840100485316630),(430,1058442131310518414),(432,8670987641421590651050),(437,1139534413736353945),(442,7084252354570109820987),(443,96718677800160054364004384),(444,188588885266655133653271311550552672586842278590546063),(446,129661463581753731118129226),(456,1121502422235349149),(458,1139547611231117459),(464,8966135535603813671055),(465,1139531664554582189),(466,76169411027718040785748122),(468,11806208971939439173661),(472,927828394523099279),(473,127005875372202),(474,76473745663674071601873076),(475,963870386419859479),(487,465522895143708307142464802077541291606022),(488,1044962121035997319),(493,1117025214175879373),(494,623996742166720263963106812087),(498,869297544366383261),(499,132506990280809),(501,279805582297415733729571758112),(502,26599578080260235488083990),(503,9298023790048297885727),(506,9150449853955188408377),(507,56221839824645732097507474),(511,1523832),(512,66498631664601462463430801),(513,9335174031211086225629),(514,1072112597870639041122626953241),(519,76473524275727437210796216),(521,26297162157928485549760526),(523,8670748886862349459471),(524,125356809289900),(526,138554573168781),(528,5030631862445970836599073125040158),(532,36574286156377732552261664),(533,1035927981665935530),(534,1085496716571312273),(535,1139539910891774106),(537,34155069322960886986653713),(541,1008911880117420065),(543,75264598415575463184990380),(545,16107970638),(546,9335110960471713652909),(548,36574175493948582075613232),(549,129207784546474),(550,10201571352),(554,6641625099887354978334),(556,4969735103338358236095075157491864),(557,869297544567718041),(559,76473487400253687496032457),(565,12550840499),(572,13245271208861257801798),(573,8264961087019841667105),(577,26599578080272879938953242),(579,73450139590326567721721994),(580,8892357563211104788655),(581,1026937277300465809),(583,3547423),(584,8892389117548709028049),(586,14942313105852063088706),(589,1040427732599685255),(592,8670811988390866698375),(594,12550856883),(595,554662729721712285920464666768),(600,8966176092742692978826),(603,846853145309220564801958363154),(610,1058470171138973835),(612,435807790716356108556700885127),(614,1121530462734835865),(620,139104932954300),(621,455616342022563348727372857480),(623,139104932470957),(624,596758433233301089616807780384),(626,42041297796418856933272514776873041942),(631,9335065932172423962777),(632,8670987639222433071242),(633,569514684466392652438660317318),(634,76473561196239930770546869),(635,1139534415615442972),(636,134155586945236),(637,2821375057968227212044956382720731129348038792),(638,102265185329182),(641,6936818042712249041047),(642,3579060206902842753046),(647,16174686381),(648,96720965439677298989531168),(649,1139539363686490140),(651,121509860958351),(652,3514711),(653,8966144543904526360730),(654,8412557569709665673355),(655,121510397894811),(656,8965964399368870273158),(660,1121529911972389045),(661,1121521666105114777),(663,1085496717980852429),(666,75264524642103368145567896),(667,129758144102539),(671,73450139590326567721648266),(675,240188176272891670371462545434),(679,106115422871725),(681,138553498763357),(684,1916995),(685,103366643605651),(686,2515266406971510306941989988876316),(692,9335147005211651268781),(693,76171182131347189864710316),(694,128655746097216),(697,8486511197881273352294),(723,15705358563),(724,16242229475),(726,133604757184693),(739,534854176828936409132123234440),(751,1094477526137757862),(752,24181431293125797785845777),(753,134156727894237),(755,76473450461725696653500592),(758,8523350641186648252554),(759,136355549880550),(760,1121530463741853880),(761,76171477306278366437310636),(762,136355549880520),(765,86445058993852977741291542),(773,1139547609419595854),(776,2941263),(777,9335147005214604402909),(784,1058458625931321514),(787,139104060121269),(792,1135039063399170220),(794,1094477526070108243),(795,1121529913448865973),(796,10551893412126692392977),(809,1819518576525467666),(810,20106906128769766346185588702034739225),(818,73450582465323217091780786),(822,100949475338882491699814470),(834,1008911880251703329),(835,1135041812513849524),(836,1135043461982617780),(850,1121530462130905259),(855,34156139256653302219358225),(857,1121523865665069209),(859,106115422724241),(862,37783396393906147640672288),(864,97020909219052508233990176),(865,1982698),(866,4464548965583463874585),(867,8357145076113027251948350610014240),(870,1121523315976560841),(876,16309330134),(877,15705309280),(878,1860017436120989718),(879,8966158069546815512711),(880,26125345419253054536899987026500122338348511674374),(881,9187523502581048852632),(884,839347225355548572468436393994),(885,5111761493604366098304990133346330),(886,3449143),(887,9335169524304802873450),(890,4464580488031405129753),(891,11806956639297712128032),(893,1751929944545746950),(894,3449113),(895,3514649),(896,3547417),(897,623994626214580122773309718695),(898,188022327369750),(901,34155733468823776454246414),(904,1139516820946149533),(905,102266326851755),(909,8929066404872709161106),(917,117659825176662),(918,9335169526511208620205),(919,80273610948675),(920,26599578134303431016497166),(921,1031447472856350753),(922,71032878246906568029356166),(924,3547447),(925,1080987069696835665),(926,711649014735487006),(929,9298240006267967332491),(931,3547457),(932,1058470169796796589),(933,1139544311555645621),(934,131953476337776),(935,1139543210836074669),(936,1121528813870252205),(937,8965964399369407144070),(938,571996610354788220889556443309),(939,1040445325121503367),(943,52896887902249042893193350),(944,4612122915974116999197),(946,12618117929806504124441),(947,11812520078),(948,11437373169657520209951),(951,1121530462130856089),(955,846779546028187787),(961,1116972981198831736),(963,12618090910408166268950),(965,1121502421899804825),(966,1062978719843991756),(967,36574286084320138514137113),(972,125359158403281),(973,1022419930287661190),(974,1099011914909532372),(975,1008911879848984609),(978,1139539913106604205),(979,9150548933144977547322),(981,1121523865061171353),(985,1058448728715944075),(986,9150670557827942711496),(989,11806479192865622130720),(993,1544791853705740358),(994,11806208973589243494429),(995,1139544312227045589),(999,122408203798455938494070850),(1005,10551947467966604615705),(1017,684627416971264024),(1032,12282405043),(1036,710654055225011278907630157849),(1050,101167352160422),(1054,136355549880529),(1065,1139540462124204220),(1067,12617969311017995788313),(1070,12618009843414642122777),(1071,10551893412126692425745),(1073,716156463526002742),(1075,102264380407942),(1076,864771402066083904),(1078,1020139065046356348182167224352),(1079,113261778665550),(1080,8560329705974331482318),(1082,80273610948698),(1083,1008886590141939808),(1086,76473561196225635710099634),(1087,68917073743773313178738833),(1091,138550546104444),(1093,1040455772025577647),(1096,64685132277236923945435289),(1097,8486524694388450672815),(1100,76170997623352613364146330),(1101,1139544312226742453),(1102,12282290311),(1104,8966153550553824026798),(1105,36572404367797585294180384),(1106,9335151511563211866289),(1112,9187523509180333392056),(1118,15704965174),(1120,626459019985033346628990541982),(1126,8265105217604838694970),(1159,869297544165040273),(1163,72846377854976078946623658),(1167,1094477526070321287),(1173,19647258394216945615585294),(1174,76473745411448850015985837),(1176,623997044361407791259610415304),(1183,102815948316811),(1189,1094477526070411414),(1193,623979814068614534807878320142),(1198,1040455771018903687),(1201,103366643785875),(1202,73752739939530917873901651),(1207,8965964399369407094918),(1209,2064618),(1213,475416733411250311366615187478),(1217,12322934001327489499206),(1218,8929070911221921120426),(1219,1135044011537080521),(1220,3383655),(1221,3383583),(1223,19647258430245742634549270),(1224,9150621011627119288416),(1225,138554170409056),(1226,1008893188151312417),(1227,10551947470165694996502),(1228,708176662734954054389416337430),(1229,2941215),(1230,8892199941622327533721),(1232,3449209),(1233,596758433233301074223644999712),(1234,1139544860908789941),(1235,8412566580757278351517),(1236,1094498968627798197),(1237,1094503917638443206),(1240,1026923531458551947),(1241,1139547609688113333),(1242,1139547610761855157),(1244,15705047104),(1245,2892063),(1246,3088695),(1247,3088743),(1248,34156139261156903793066016),(1250,3481959),(1251,1058449279075721355),(1252,128656485195914),(1253,1058448728514674830),(1254,53199119357155448965939336),(1255,101167351931015),(1256,614091710584585833374241366214),(1258,1693488165703065656),(1259,101167352135815),(1260,1917114),(1262,1008911880251637793),(1263,1094477525801844870),(1265,12987016787981637378080),(1268,36574175493949131160223792),(1271,1058459724570550445),(1272,121509860958346),(1273,9003105606937009922230),(1274,139104596893867),(1275,1139543212648366288),(1276,1121528814205984944),(1277,9335142475223409205418),(1278,1044962122311065775),(1279,1139547611231568050),(1280,19647258394216945615552526),(1281,1121529912375042229),(1282,109413756493959),(1283,1139513522008596634),(1284,97020761604567522381144119),(1285,3514721),(1286,2892097),(1288,3481935),(1289,3514703),(1290,1026919682832433294),(1291,1026944424931295389),(1292,2064570),(1293,8264992611671437213754),(1294,707150362641645626),(1295,1134987379708313724),(1297,1139536065151606984),(1298,69520909405732027682111622),(1299,1139531664957218976),(1301,12987052816778924843040),(1302,1085495067505189009),(1303,102816686727334),(1304,1544765462205054998),(1305,16926990787607296603275286),(1306,16980418780),(1307,3449175),(1308,2810143),(1309,8892389114796842541198),(1310,3383639),(1311,1008923974476701785),(1312,1085495065290580110),(1313,1292563332980850710),(1315,26599578134329822517215302),(1316,4665484109443461996503983555002382),(1318,1139516820342284448),(1319,36574286124867380379582496),(1320,1040432131183337622),(1322,3514655),(1323,10588976097641707798553),(1324,9150593972441799458873),(1325,3772827794972758805009603550765081),(1327,842273747780231325),(1328,1896081970556502072),(1329,16980418748),(1330,11806208973589243486237),(1331,56826413437437686706446470),(1332,1139547611231617208),(1333,103366643810477),(1335,16309330098),(1336,103366643826827),(1337,29319845722916825407553568),(1338,824241204979908742),(1340,1058448728581857446),(1341,1062978718233223343),(1342,96721149929637133397983264),(1344,73753441109525380510212277),(1345,1094504467595583658),(1346,73449143452635238231269527),(1347,11843354684208932642848),(1348,116560246309013),(1349,1139547611231748312),(1352,1139543209829310624),(1353,1044962120432017583),(1354,8929070911222122463402),(1355,26599578080260235488075790),(1357,131957033582792),(1359,8929061886975671803965),(1360,19647110820264355939139598),(1361,1135041812513849533),(1362,121508115734677),(1363,1072180897788982561040507330582),(1366,8412584595705812050080),(1367,86441553801710807428620317),(1368,1117025214578606256),(1373,133605831188693),(1375,129206173802669),(1376,1135039063399211180),(1377,1080987070167130256),(1378,1116998272919207993),(1380,103366643761203),(1381,102816753819802),(1382,129758144315579),(1383,1058467422225785007),(1384,14362820694),(1386,55616491349509745386061958),(1389,132506990543021),(1390,1139539913106366621),(1391,1085492868750647503),(1392,13872496542762075086873),(1393,129207784136843),(1394,72846488503903778604712080),(1395,129207784038539),(1396,1139543212648317098),(1397,133605831123122),(1398,1058448728581857422),(1399,1139544862318485724),(1400,19647258430258388293386262),(1401,139104060407989),(1403,103915594293390),(1404,139104060145781),(1405,15033909344),(1406,1085497268072218825),(1408,1139544860908855483),(1409,842270998732841130),(1412,1085494518957596873),(1413,3449191),(1415,1080969475833340048),(1416,74962293209726508034818248),(1417,7084401006900703273116),(1418,1121521666642092236),(1421,13872496542762007986201),(1422,9187577558973267247304),(1423,1062978718233125003),(1424,9298240007366338158752),(1425,8486326530506415587462),(1426,106115020226720),(1427,10552375365456609140758),(1428,846779546229530781),(1430,74960522106096258303393944),(1431,1085492869623087313),(1432,9298280542513307254996),(1433,15704997946),(1434,1094477526070509718),(1435,1094477526070542490),(1436,864778000343449633),(1437,76473450479740094089068732),(1438,1139544862318100653),(1439,66497229585940075653529739),(1440,1035929081647349934),(1441,76473450479742294387597524),(1442,6715331001493094449206),(1443,10551929453568162258970),(1444,13208413754460270772294),(1445,9187573055923462873301),(1446,12986944727638752886809),(1447,101250895091998261088796686),(1448,4612122915974116933661),(1451,29319808829440772280672285),(1453,10551929440923711389721),(1454,1094498968359362743),(1456,1022417731398590602),(1457,1099011915513651410),(1458,2515308503280075497729613917339700),(1459,11806479192865420607517),(1461,1062978719844016334),(1463,29319698144469983294652438),(1464,29319698144468883111936022),(1465,2398346975798534291481),(1466,106114483200145),(1468,134702725243050),(1469,10588976081698453446681),(1473,1099011914909311159),(1474,869296444452053046),(1475,1085496716772614289),(1476,1040432681274515591),(1477,1085470876840091821),(1478,139102986346675),(1479,139104932995265),(1480,29319698112943136233275424),(1481,9187577545776241746090),(1482,1121529913046130869),(1483,7896134317234737184967),(1484,73450914556265487358607560),(1485,4766938253770728806273945974562991),(1486,1040455772629491847),(1487,74962256293719262832951494),(1488,134702725243034),(1489,1121530463808970968),(1492,1116992773347090489),(1496,1094475876803010707),(1497,8597223194669492920498),(1498,75264635322574957228515506),(1499,1058448728716075162),(1501,102265051111452),(1502,26599578134303431016529945),(1503,1094503917571096746),(1504,12618009843415447429145),(1505,16913317990),(1506,138552290271310),(1508,76171292834334579537576138),(1509,139104597278893),(1510,16913121358),(1511,123160135016604),(1513,792729753094414482),(1515,9335137998015013961932),(1516,564568667112772208395887542425),(1519,34155991687204313848217632),(1520,1139543212648267957),(1521,544757697290793403921059741836),(1522,1062978719844114637),(1526,9335169526511208628397),(1527,1932097572362125344),(1528,1094478076094898330),(1529,96722736381154319414001696),(1530,1121529911972421813),(1532,1139536064882999453),(1533,126456052449450),(1534,10551929453568162258958),(1539,1026942225639629000),(1540,1121529913046376658),(1542,66498779342142890883367052),(1543,65289410557456870878118033),(1544,132506990485680),(1545,8597191663976556683416),(1546,623996742166823858302160109778),(1547,1094504467595583690),(1548,931043344219167655751412547668),(1550,1139544311555596466),(1551,869298093920854161),(1552,9335137998015148269772),(1553,127008761258150),(1555,1135043461982617789),(1556,86441553801713007995387935),(1557,109962371137673),(1558,1094477525197996179),(1561,851283146058317978),(1562,102816485294234),(1563,100067639132214),(1564,100067437764751),(1566,1139544861982597307),(1567,133605831155925),(1569,1085463728873529489),(1570,1058449279075868826),(1571,72846451542859436610936974),(1572,1094503917571219669),(1574,119311374639250),(1575,8486322025257252274310),(1576,71032878224384719387189382),(1577,8486466157489234174016),(1578,8633913992795529773222),(1579,1085463728604979342),(1580,1094478076094881962),(1581,1058470171071824010),(1582,1058448728514207819),(1583,1139516820744831129),(1584,106115020071065),(1585,1094478076094660755),(1586,138550679658550),(1587,16912924726),(1588,8117414157133615882380),(1590,1121529913046163637),(1591,869295894964723857),(1592,103366643761299),(1596,10551947455322220896270),(1597,1008893188419747873),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1601,623992811276126011666770133146),(1603,98416425255046),(1604,8966135548799832473746),(1606,8523413684433464967302),(1607,864774697849143329),(1610,9335151502765642449052),(1613,127008760782983),(1616,1121528813870399654),(1617,139101979648157),(1622,13577312602188029493265),(1624,16913006656),(1625,12617969311018801094687),(1628,138553499009120),(1629,12987070831177165439005),(1630,1085496717980573866),(1632,8412584591307564245127),(1634,68915892971992665942253714),(1635,1026919682899566764),(1636,9298276039463032750258),(1637,846779546095444138),(1639,1117015867252736089),(1640,98967590518814),(1641,76473413397078220452782240),(1642,105565197271104),(1644,824256600088977543),(1645,76171477315281164759933111),(1646,9335169496821240537242),(1648,36574286124867380446691360),(1649,102816283992218),(1652,1094503917571063974),(1653,8486466149785069477952),(1654,1094503917638443174),(1658,121510397894802),(1659,65289410570967669760229511),(1661,74960522106096258035064984),(1662,1139539913509134509),(1663,1139539913509036205),(1664,842269349196808334),(1665,1121528813870096557),(1668,8892375604000980631728),(1669,36574175471427282584936465),(1671,1139543212648366256),(1672,128106460790951),(1674,1139547611231781052),(1675,284755528881373903497283764246),(1676,869297544769216672),(1677,9335151511563211866284),(1678,626471413208682846405227020459),(1681,8670987641421523443850),(1682,1058470170803527855),(1683,127008962691278),(1684,623994626140594960057253593254),(1686,123709286932626),(1688,11812552870),(1689,1040455770549117063),(1690,1026944424327389329),(1691,96768768532615),(1701,16912728094),(1702,1013431425616298014),(1703,13577348635934797389872),(1704,134705611301043),(1709,12483543070),(1711,15704768542),(1714,1139544862318485692),(1715,1080981022584717456),(1717,136355549880537),(1718,1094503917571219657),(1721,96768768655499),(1722,7121271962754857803806),(1724,7896161342680993431751),(1728,9187347845151808798750),(1729,1058472916629209118),(1730,1121520015226929305),(1731,6936818041062713122950),(1732,1103511113872875695),(1734,7121262966551994310710),(1735,109961297395849),(1737,130305752514731),(1742,114912791191690),(1746,15772459214),(1748,9298194954321929101383),(1750,1094475325906346131),(1751,7084252339176946802713),(1752,1117024664487215270),(1753,9298276032309361516649),(1755,76473450479738993033724076),(1756,73450951463264431780536494),(1757,1103480874954039442),(1760,9298240006267967209642),(1762,8412584591307564245134),(1764,136351522848888),(1765,1058449279075877039),(1766,711654513434615946),(1767,1058442681200779430),(1768,134700644655253),(1772,1139543211641364653),(1775,1062978719843836079),(1776,15235186860),(1778,1026923531660058796),(1779,125356406571175),(1782,9187451429043555442858),(1785,1094478076094898346),(1786,1094477526137757831),(1788,9150593984536695742522),(1789,9334903784443359772702),(1792,101167351849095),(1793,136903225057464),(1795,842270998598623371),(1799,9298240006267967250602),(1801,1040432681274720431),(1803,1022419932166848682),(1804,1121521114201645228),(1806,98967590469656),(1808,846779546028318867),(1809,125356406571179),(1812,85765866643483),(1814,1139547611231748280),(1816,123157383315552),(1817,544755279439118145865691332752),(1820,1139516820207952017),(1822,11437373169657520111647),(1823,869298093987979409),(1824,8966176069101918019757),(1828,16711983320),(1832,1099011913835569335),(1834,1116988926331912283),(1835,12322888959833724805134),(1836,1116998273120706712),(1837,35893496777464856511355680779783962758),(1840,11806461196059701379097),(1843,846779546430816403),(1844,7896048723000072126550),(1846,932341891634380939),(1847,70729798237268071574225031),(1848,932345739992227975),(1849,1121530463808970936),(1850,1121530462734844057),(1851,72846451650961772264423600),(1852,623997044324487282614945054891),(1854,1085496716705767594),(1856,1094498968627724434),(1857,767579348133044891700750114838),(1862,1121529912375124149),(1865,1139543208688459933),(1866,139104396091578),(1868,57128423450335020332531856),(1870,8892393618399490113712),(1875,7084401006900703223964),(1876,1139547611231649980),(1877,1139531664621772981),(1878,299615645461932311582263738393),(1881,1121529912375025817),(1883,9335174031210683621558),(1884,9003105606937009897652),(1885,1139543212648169648),(1887,73450914551752541345202310),(1889,9187442420744721891414),(1890,129206173704365),(1892,1139544311555612853),(1893,9335147005214604058805),(1899,138555109081195),(1900,138555110015096),(1902,11806461178467179749408),(1904,16913465464),(1905,1135043453593067613),(1906,1058470169796780186),(1908,138555110080632),(1910,16913268832),(1911,8670879544584502091946),(1912,3288653839),(1914,11812397191),(1915,119311374639259),(1916,10470006812),(1917,9187573052623585460403),(1918,129205167063182),(1919,129205167079578),(1920,932341341542989959),(1921,3579078226246335963158),(1925,8597191663976556691608),(1926,75264635291046463315312792),(1928,842269349196734606),(1931,9335174031210079502548),(1932,9335174031210213441708),(1933,5132051337498636936644635561001099),(1935,9335110961021469434012),(1937,1062978718568767627),(1940,1062978719977996460),(1942,1026921882392625324),(1944,139100905775162),(1949,8412557569709464338588),(1950,8412557571358731739286),(1951,136904768684089),(1953,206716307021912),(1954,1121528813870317752),(1956,963870381855465495),(1958,76473450479740094021795985),(1959,76472675437228434505547921),(1960,86871888846983),(1963,134705476690092),(1964,102265185853575),(1966,534850550051387489403224064134),(1968,66498779112442267255906444),(1969,55617266144289887205113992),(1970,76472675473257231524511897),(1972,53198639728292136364368008),(1978,8264983604474263158880),(1981,13892272158),(1982,6040436766),(1984,76473561196237181991485611),(1985,1612413468081176614),(1986,8523418179785748267146),(1987,8634098644228005576842),(1990,16913399920),(1991,1058471268838637727),(1996,8707921672960839467182),(1997,626464460889113897805916045484),(1998,824252750724522122),(2000,1008911880251736097),(2002,125356406612139),(2004,139103456207037),(2007,9335151511563211907253),(2008,16644915320),(2009,65288156192370657376403591),(2011,1094500068139368620),(2013,133605830926517),(2016,16912613392),(2019,9298167937122211668057),(2021,869297544030847121),(2022,6936818042712249041042),(2023,1139543209829400749),(2024,626472924513693461712236642456),(2025,8855301930079440609313),(2028,711652310518341665),(2029,12483493912),(2031,12483739702),(2032,12081004634),(2033,711654513232846881),(2041,1094503917571096749),(2043,138555109621880),(2045,9298122867041077305433),(2046,465519862336850895076083253388),(2047,1085473625686122641),(2051,1058470170803527819),(2054,13825949774),(2056,133053390684332),(2060,534850550051387489403358281862),(2062,12483428368),(2063,15680196381248863199246),(2065,711652313672663073),(2066,10551947454772330766350),(2067,1116998823145070712),(2068,100949475365900790123339790),(2069,188030850195478),(2070,76171182140359338062487722),(2071,69823878815973623750623404),(2075,869298094524981421),(2076,15436562534),(2079,9150666047630171045977),(2081,128657894359136),(2090,623996742166607659126263726214),(2091,12885778496),(2092,6936818045460759527558),(2094,12886425664),(2097,58034269170230913495998497),(2098,864793393640513569),(2099,16107651184),(2100,9150427321111833264248),(2102,1134987379708313691),(2104,133605830647955),(2105,1008889889078911009),(2106,7084360466801904328735),(2110,129758144512187),(2112,69520134529876093897367686),(2113,534854175943384603354314457224),(2117,864770299802632225),(2121,571996609764109550677863374870),(2123,9187573055923462799541),(2126,1085496717645291693),(2127,75263897281644984825782368),(2129,1121514516997619865),(2132,1080977166776877137),(2138,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088310 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54446d803b0fa9 0xeb4193836f06e2 0x1c3c4c5873f0752 0x13ec162407798f2) (w 0x1ec35887e9203a 0x164c2cb855f00ee 0x159c0658a23053e 0x14c035857b014e)) (q (w 0x33aa03bc4430b2a 0x1ac42f088f50c26 0x1f5c47984810ada 0x5c42bb844300ee) (w 0x29c02985670196 0x314c2e040778af6 0x184c2d085db11de 0x117c5eb8b431616))) (q (q (w 0x1ec812856d0e1a 0x15dc2bc87d711ca 0x288c2ca85630abe 0xc1c6b28b328143) (w 0xdc40b385c702a2 0xea41d6832706de 0x31e63c898b0e7e 0xdc40a881a51195)) (q (w 0xea41d6832706de 0x40c0dd898b0e7e 0x1141578a150256 0x5c403b80a1018e) (w 0x164c2cb855f0af2 0x159c2bd80cb014e 0x1654029806b053e 0xdbc0a88bba80ef)))) (q (q (q (w 0x2861d783ad064e 0x13ec79d81030255 0x262c05184f70c72 0x32c2c985970abe) (w 0x1f2c2ca806b0af6 0x159c2bc882500a6 0x31c39f80a0818f 0x165c2af80771042)) (q (w 0x15ec06580a70b26 0x1de029829f0ace 0x59c2e3830302a1 0x3344496834e8143) (w 0x37ec28182f50632 0x420c7d28c70818f 0x2846fd80c70256 0x15ec03580771ab6))) (q (q (w 0x165c2ca855f0ace 0xd9a035c0530b26 0x57c0958a89154a 0xc6477a814080ef) (w 0x28403b855b0a06 0x15dc6ad80a11bf6 0x15ec2c985970abe 0x3e2063c06b0ace)) (q (w 0xc1c54480f3097e 0x165c2af81670b8e 0x3262bb85670b26 0xa6c14c87131bcd) (w 0xa647538a6305fe 0x5462b382ff008a 0x207445587c51151 0xc9c11e831b1c7a))))) (q (q (q (q (w 0x262c376873f0ece 0x57c08185fb0e1a 0x15dc56880c902a2 0x32c05385930b2e) (w 0x1ac2b3857b00a6 0x35443740c9818e 0x31e40dd81030256 0x15e44c5851302e2)) (q (w 0xa6412d8aed0196 0x159c2cb8593008a 0x1ac06380c90af6 0x86a063c0a700a6) (w 0x28453180771b9a 0xdbc17e8a7c80ef 0x99c063873f00ee 0xc9c022829904b6))) (q (q (w 0x157c03580c90142 0x14c06585930b2e 0xdb2035c5670af6 0x276203bc0a10632) (w 0x3e2050c33b0432 0x59c2e383071512 0x15e403583b1097e 0x157c2cb859300a6)) (q (w 0x31e2bb857b0ace 0x28414b8ec513b1 0x17403b80c70636 0xb40a0809b00b6) (w 0x2741d885172106 0x15dc2bc805300d6 0x164c2cb855f0ace 0x2d0c46d40538af6)))) (q (q (q (w 0x1ec3878b330076 0x5cc40f403b90be 0x23b4511405d82e2 0x159c4168a2280d7) (w 0x27646a8a2280ef 0x108c020803b0fa9 0x2104463809d02e2 0x15e446a881f1196)) (q (w 0x164c2ca855f0ace 0x1ae402980a70af6 0x75c03b403b814e 0x32c0208d4d00d6) (w 0x15dc02b406b8ace 0x1de0538a2300af 0x27611982311e75 0x27479d838d12c5))) (q (q (w 0xec03b83d7007e 0x15ec2b3805300d6 0xc0428f80f88143 0xb542ad816106ce) (w 0x274050838901e6 0x164c2cb85670aee 0xf5c2bd806b0076 0x2760298077007e)) (q (w 0x379417a8141045d 0x8d41c48fcd1512 0x29e6f980a28143 0xe34080822f0282) (w 0x3c0508f3b04c2 0x157c2b18597007e 0x1dc1eb85670aee 0x15ec029806b0076)))))) (q (q (q (q (q (w 0xfc5338044818f 0xf5c2b38f3b071a 0x15ec035803b00ee 0x2a2c1a740c980a6) (w 0x98406380c913f6 0x27400780a11e76 0x158c2af85670aee 0x1ac01d85930b2e)) (q (w 0xfc21183d70af6 0x11201dc05300ee 0x404201fc597149a 0x15ec01f8bd91f6e) (w 0xec1b585670aee 0x38a402e88ce8077 0xec02b893a807f 0xef426f8b2c8077))) (q (q (w 0x14e0308235072e 0xc04051887d09f9 0x33441c983bb05ea 0x74c5de40579096) (w 0x1ae47ed881f0f4e 0x28c331887d095a 0x14c02b80710152 0x8e42bd85670076)) (q (w 0xd1c18082f5164a 0x15dc2cb83930776 0x2dec593405d80c2 0x1c4331887d095a) (w 0x5a432a406b80c2 0x250c16588cf06ce 0x251440181d300d6 0xc0402e88291166)))) (q (q (q (w 0xeec193834705ea 0x1841db80710726 0x165c01d805300ae 0xb042bd85770ace) (w 0x15dc2cb803b00a6 0x96c06040538146 0x5a401f8d01071a 0x111402a828e80af)) (q (w 0x15e430f842f04c6 0x356c6af8055871a 0x28c36c8fb70af6 0x2c6c13b405d8aee) (w 0x22f47d8801f0f82 0x41c2ac89b90162 0x3c5c33482dd06aa 0x19442b3879d0cca))) (q (q (w 0x28c02e838d00aa 0x157c01d80530af6 0x15c022406b8aee 0x445e82c702b2) (w 0x3374152848680af 0x41c1a9805700ef 0x17a45454057871a 0x159c03585a700ae)) (q (w 0x3edc02a8a230b26 0xec029857b00ba 0x15e2bb80a30db2 0xc9c53480771589) (w 0x4c4038406b871a 0x164c02a806b00ae 0x1b647db80530076 0x288a02ac0a30aee))))) (q (q (q (q (w 0x1544ec40578bd2 0x97c4f8860880d7 0x19641908b410272 0x187c68a86d306a6) (w 0x14dc4f840778b4a 0x1540298abf1626 0x1b647db861f0ace 0x1ac05185790aee)) (q (w 0xffc52b8fda813b 0x1dc33483b70376 0x187c106809d0da6 0x165c2ca857900d6) (w 0xec02981070b26 0x2b4405186d91f6e 0x17402a803f0aee 0x10a02ec57b0ace))) (q (q (w 0x17c2f780090092 0x2afc589874f13e2 0x8342d280771446 0x159c2bc857b0c3e) (w 0x1b647db85970b2a 0x29a456280550aee 0xec0518593064e 0x1544ec805d00a6)) (q (w 0xf8c43c82748087 0xfb434a83e919d6 0x1d142868f431636 0x19e427a40498f7e) (w 0x19e454040558146 0x10c2bb83890146 0x122035c9d900bb 0x29541ff8fdb0dfa)))) (q (q (q (w 0x356c01f8b270e1a 0x41c35d83b7158a 0x14345de404995a2 0x356c01f83ff1fb6) (w 0x41c1698663095a 0x403203bc67915a2 0x12632880770092 0x184c02481191369)) (q (w 0x15dc2bc857b00d6 0x14c01d85930ace 0xee051805d0086 0x237a021c33507fd) (w 0x19a458d883714ca 0xdbc54f86d51d52 0x268401d80430756 0x2d6c4c5873f0e1a))) (q (q (w 0x41c01f857715a2 0x194405140438af6 0x3f6c82e80430093 0x14e1f48b488087) (w 0xfa423386111691 0x2a0c21385a12072 0xa2c09287a50c0e 0x1761ff827d0506)) (q (w 0xe7c57982fd081d 0x251202ed06700ba 0x172029c93d00a6 0x28c2bb8ad10076) (w 0x21fa02ec9d90886 0x1abc80e406b9a6a 0x110c035905d20ce 0xec51a86770c1e))))))) (q (q (q (q (q (q (w 0x1ac30e89d880d7 0x1b5c021857b007e 0x28c01d805d0daa 0x3a7202ece950087) (w 0x1b5c57987c71626 0x28d4051804300ba 0x10e2bd8d5b0076 0x184277828719f5)) (q (w 0x28d47db803b0dae 0x15dc338803b026a 0xe5c7db405d8086 0x4d42bb8a3500ba) (w 0x3eda02ec03b0086 0x28d409a805d1796 0x28c02185770076 0xec56e89d88087))) (q (q (w 0x28d40a58fb70086 0x10e2bb80430076 0x176401832911d1 0x1f7a021c0430145) (w 0xd92035c8e903c2 0x3cec08a8e231e62 0x1c6a03bc355146a 0x104a04ec00b1ea2)) (q (w 0x1da050c4670a82 0x10c01d857b0712 0x2c608b88c28153 0x31e1b2865906c1) (w 0x1da064c3630001 0x28c05486d50cf2 0x1de021803b0af6 0x1dc01d83a30085)))) (q (q (q (w 0xc044d2403b808a 0x1de36083ae8087 0x192c32689170c0d 0x2bdc0d18a148153) (w 0xda416b8aac8197 0xd1c68c40d586ce 0x1b0c16b80008203 0x392417e8f18820f)) (q (w 0x41c208acea914d2 0x27cc35041198b4a 0x20140f887fa824b 0x7a4415412b8fde) (w 0x1ec80f870e8273 0x2eda0a5c63908fe 0x56c08a415193be 0x185c5f28bd6822b))) (q (q (w 0x68e02580a282e7 0x3c320d2c37f18b1 0x19c403a8a69162a 0x31246b683de80eb) (w 0x7a601e8fb283af 0x3c4414d81071bcd 0x1604342420d95da 0x25c250421b80c2)) (q (w 0x133c0af4239808a 0x9d6738804484c3 0x2772144c50709cd 0x212a147c0610b02) (w 0x4c405142bf80d6 0x16dc6f283248263 0xb0603083231cb2 0x216211cc2390261))))) (q (q (q (q (w 0x62165c81303ba 0xcec7b142d58472 0x57c26b84008633 0xa0c061848b01f6) (w 0xc6400689cd00de 0xf42c08fa10e66 0x1840e8828f0116 0x1354130408b824e)) (q (w 0xcd44e78fda84c3 0x3e6a147c3ff064e 0x2b7c59d8aef13ea 0x11cc1698659091a) (w 0x18470089d7140a 0x185c30486050472 0x3ca413d8bec8633 0x182460b83190c4e))) (q (q (w 0xb5411c8a190c2e 0x4fc02243198146 0xb4c4eb413f85aa 0x36e409f431b8c4e) (w 0x3aec18d84191476 0x185c18c847108d2 0x28c11c8a190542 0xa7c13a413f8262)) (q (w 0x17741e8903884eb 0xffc09f90670bb6 0x22e045821a827f 0x1f043a38275075d) (w 0x2bec56885070d2a 0x15e4025828f0116 0x28c1ff905d027e 0x252a045c23900c2)))) (q (q (q (w 0x3a0409fc0e901ca 0x285210dc2dd16ba 0x3a42d6827595ee 0xb6c1b68df3049e) (w 0x10d4238822d0c06 0x86c2d28a6f0116 0xa3e16e80010096 0x93c79d82691ddd)) (q (w 0x121c07081830602 0x86c2d282dd14de 0x2052127c00f0096 0xc6e40183198d56) (w 0x3bfa191ca3f0f1d 0x42c08e51049e 0x4fe09f828f05ba 0xf645128c470c61))) (q (q (w 0x37842d684bf07aa 0x61402d80451e36 0x29c479180870516 0x1694147813f045a) (w 0x12c53780010436 0x28c04582dd0b02 0xbf42ff86d2810f 0xc840098ec90cf2)) (q (w 0xb7c0008a6f04be 0x28c02280871432 0x4a09fc08b0452 0x187c537824f8cf2) (w 0xb7c00080871432 0xc840218012851f 0x2864304861f14de 0x4fc43382df0002)))))) (q (q (q (q (q (w 0x28aa1b0c08b010e 0x170c83287931416 0x15e411e858115f6 0x40e41ff8061064a) (w 0x2b441b08549010e 0x17741478663097a 0xffc304861720ce 0x169481c85a11432)) (q (w 0x4fc43382df0002 0x2be2147c0870116 0x2b441a98a4f0196 0x12c238862720ca) (w 0x15e41938afb0b02 0x1842a483211646 0xffc53780190116 0x17f42d280871432))) (q (q (w 0x1b5a065c2df0002 0x2c8c021847104ea 0x21c50c808b0642 0x169414785fd0196) (w 0x219c16f800114de 0x4a065c0870116 0x32c3038ec90c3e 0xb7c53780011432)) (q (w 0x22c043813f10ce 0x131402240cb8146 0x27a209fc0cb0262 0xb4c2ee8321064e) (w 0x183c30b801120ce 0xa64304829f050e 0x141c022809304d6 0x15e40258afb15a2)))) (q (q (q (w 0x10d409f85a52072 0x4c41ff82a11432 0x32e04380cb0146 0xa7c11e8c7d1a9d) (w 0x131414c829d0b42 0x4fe2ee809304d6 0x9d6467835916b5 0x1b240a983231032)) (q (w 0x4743318fdb0cd2 0x4fc43380e301ca 0xffc065808b0c1e 0x12c5688d5b1432) (w 0x2bec83280450146 0x4c482e85810af2 0x9d2071c061010e 0xcd40a983230352))) (q (q (w 0x4743318fdb0cd2 0x41744338c8701ca 0x2bec28380a300c2 0x2c7a09fc3ff15a2) (w 0x38c09f8275886a 0x28c02580cb0116 0x2bec83280451ab6 0x21c09885810af2)) (q (w 0x93c33140e380c2 0x9d44338c8701ca 0x38c833872d0c2e 0x640459039008a) (w 0x28c50c82a10196 0x1932071c0870262 0x2ba460b8fa508d2 0x93e76585a50c2e))))) (q (q (q (q (w 0x22c60b8435027d 0x41946ad804b0196 0x1604030857915f6 0x2864071824f20ce) (w 0x21c05181310542 0x22c30f8fb68117 0xa8402580e31d96 0x4c405180871432)) (q (w 0x240499080810f 0x32e1248db08117 0x1b1a071c24b1b61 0x4fe3b88a3d0e8e) (w 0x3702125d02d0c0d 0x1eea127c2690e92 0x99c6194275941a 0x3282133cd870a3a))) (q (q (w 0x3a02147cde71bc2 0x6942d442a185a6 0x2bb41598dc5059a 0x340c21542cd84d2) (w 0xe3c6f9436184fa 0xd9e049878286c7 0x3ffa1b8c5071975 0x141c275439f8706)) (q (w 0x230466943a387d2 0x1841348d25130a 0xcc01689ca8753 0xf5e286885687a3) (w 0xc821f1d0b51675 0x9a436143ed8686 0x136026817a8803 0x1832054c61b0151)))) (q (q (q (w 0x39e2207c29908e2 0xf8c75d44198bca 0xa0c1bf82c487c7 0x10961418e168847) (w 0x10aa054c25f0151 0x19cc69a445f8c86 0x384c212836488d3 0x21a2212c247052e)) (q (w 0x1094070812f15c6 0x9a42528a51176e 0x2234030905d00c2 0x76c31c40e180c2) (w 0x23c40309056825f 0x6ea070c06101c2 0x1344331448b8dc2 0x15c54544a189ba))) (q (q (w 0x91c5174057822a 0x73c0c080d889bf 0x3641e8827689df 0x13de1c3855a89eb) (w 0x36227dcce90145 0xe9c095813d09ee 0x4f64028fd90afe 0x20243f9826701b1)) (q (w 0x20147ec81c9074e 0x4b409e8e1c89ef 0x2340e8875f09ee 0x4b64028fd920e6) (w 0x73c0bf817d0fe5 0xe9c09581d1025a 0x20147ec9073011a 0x744277812a825b)))))))) (q (q (q (q (q (q (q (w 0x3f64839808d074e 0xe9c09684f5100a 0xe4470e412b8fea 0x324665412d96ea) (w 0x22d2064c3851b96 0x32428d413d8076 0x3472064c38514c6 0xaac10281a50cf2)) (q (w 0x3261c280c90566 0xe1462281c50751 0x15e45e784aa82fb 0x2ec14a85d108e6) (w 0x160a0bfc5a904d2 0xe1462281890076 0x272c0e1809c834b 0x5fc0d2822b0492))) (q (q (w 0x31c40be85a90bfa 0x3114134819b06ca 0x30f45808d1b0c3a 0xac4064838500c2) (w 0x276159820519a6 0x27417d8d890001 0x100454a409d840a 0x32404e83b900c2)) (q (w 0x96c4fd409d870a 0x27603080c9013a 0x11fc5b840c9808a 0x16ec7ab417d87d2) (w 0x696429864c82ff 0x28a0e1c6670145 0x3044429420584b2 0x19e47d7422b8c9a)))) (q (q (q (w 0xe162d28a9a84b3 0x25521c8c07b2051 0xea641b81d90af2 0x313c365847114f5) (w 0x21c331811912fe 0x31c405180010d56 0x251407380e90016 0x409c1d688f68233)) (q (w 0xc54163836506de 0x1c344c586ed0e7e 0x10062c08858862b 0x2162238c1690376) (w 0x12ae03c8099037e 0x1cfc4c5847106d9 0xa7c6e483ad05ee 0x23dc1b7829915ee))) (q (q (w 0xa7c74142f7a04e 0x1c3408c8a010dda 0x25c255878310b2 0xbdc03c80930132) (w 0x409c47b836f1186 0x52204cc369010e 0x230c11e8581062a 0x2f4c14f8169010e)) (q (w 0xa720a4c0990232 0x4640a48f0106ce 0x30b405140998132 0x8c208cc1190293) (w 0xa0c57b8e6d012e 0x46461a83691b92 0x334058893285ef 0xea404c81030afa))))) (q (q (q (q (w 0x25841418dc9070e 0x24ca058c11917a6 0x26604c81170afa 0x76c47b82b10fd5) (w 0xa40ae88130596 0xea43bb87830066 0xbe4461809903a2 0x25846e48de505ea)) (q (w 0xd9405d81b717a6 0x33608c82f70162 0x78404c80a71185 0x153c15688f70fd6) (w 0xbdc5e980b1019a 0x3ec204cc4010232 0x12044e0860f14f6 0x1fac47b897703c2))) (q (q (w 0x17c14f8cc50912 0x248414e8297010a 0xdbc1b68c2d0132 0x30d428e885906d2) (w 0x2459b825112c2 0x2bb41c68ed880bf 0x30d414b802f1b92 0xa0c6e4402f86d2)) (q (w 0x277c61a8369005e 0xbe051836d00be 0x30d41b4838d1b91 0xab40bf88a480bf) (w 0x17dc76b83651996 0x11ac6e440858c66 0x25c46e58365055a 0xcbc7704085810a)))) (q (q (q (w 0x21613480850163 0x25dc15a80b11b95 0x16947744085810a 0x372444c8269005e) (w 0xbe1348c3500be 0x2f7a02fcced0145 0x25dc2ed83270902 0xb3c54982a303c2)) (q (w 0x264490896101c2 0x42409740b190b2 0x58c3d68813091e 0x176c4bb8d6b195a) (w 0x4666b28ee8819b 0x248408c80cd0bad 0xf446e5829f0132 0xbe44618a950fd6))) (q (q (w 0xb941348ce9130a 0xa7c1348ce90162 0x1fac42c83d11b96 0x362416b81188163) (w 0xd7c6e589610912 0x317435740cd805e 0x331447b81e10866 0x3344bb80af05ae)) (q (w 0x39c490816912c2 0x2164017835f1b96 0x2c413480990fd6 0x2540448031004a) (w 0x39c6e58783052a 0x96017805b06be 0xc647b81e11255 0x2f4c14f84231982)))))) (q (q (q (q (q (w 0x1e442c809b0762 0x16c0b4809912c2 0x941b2836f005e 0x41a2044c7eb04d2) (w 0x214691409b812a 0x26402d8089010b 0x226017809b04d2 0x9a404c805b0109)) (q (w 0xacc0184085805e 0x1fac1d88bd3053e 0x26403c8089010a 0x941b2836f02d2) (w 0xbc04d885904d2 0x3a427140259f62 0xc607b8c3516f2 0x2163a89097051d))) (q (q (w 0xec1f786ab1671 0xec6a540899f42 0x2267d080890137 0x160a057c03b1961) (w 0x2c6057804b010e 0x23e44638f1f1e31 0x160c47486ab0d72 0x142447b87fb1d66)) (q (w 0x23ac47685010a0e 0x12c47380af1372 0x3345ab88e8819b 0x2bc47580b11156) (w 0x12c47388211086 0x2c615a842c815f 0x1722066c03b12e5 0x40c11e81bb1336)))) (q (q (q (w 0x39e16e83210bbe 0x105c08582ed1005 0x39c193895312f6 0xec044821b0b42) (w 0x24941f4809b019a 0x3de2bc89110096 0x22cc7a4832b12f5 0x3de07b8a188233)) (q (w 0xec057804b0232 0x2b2c45041198136 0x2cdc16e8269074a 0x12dc37481be82bb) (w 0x7c39f87711316 0x22cc7a4832b16ce 0xaa40b6816b02ba 0xfa408c816902de))) (q (q (w 0x2494488893d128a 0xdec35588ff10e6 0x2bc02580890ca2 0xec04d80cd0af2) (w 0x3dc49e401f9df2 0x2bc77c837b0d56 0xa7c10f40f78076 0x140439f8eb3075a)) (q (w 0x2d1c24188031316 0x15e4057808916e6 0xfa404d88b3019a 0x4660258071127a) (w 0x35447728c830089 0x14c473a8eb3074a 0x58e01d832700ba 0x58c57882c71dfd))))) (q (q (q (q (w 0x3d2408c81690552 0x2241bd86ab1166 0x7c04d80cd015e 0x145200fcef90096) (w 0x2fcc3b9832b0652 0x118402280070812 0x12d4257807d00fe 0x1cfc27680a10a82)) (q (w 0x262c50c8a371422 0x2abc241870d0e1e 0x23146d48171022e 0x22144868839128e) (w 0x16140578089003e 0x26c066803b0af2 0xec5e6804b00e2 0x57401f40078af2))) (q (q (w 0x26c066803b02d2 0x1e44a9401f800e 0x385c1b7807d95ee 0xec04482691be6) (w 0x1c10d801f019a 0x39c02283270096 0x26c044821b0b42 0x24d42bc8da912d6)) (q (w 0xec003801f01ee 0x1e01d8a190096 0x3afc7db82d312b9 0x86c02282470eaa) (w 0x16942bc8da50096 0x1e3200fc0cd000e 0x12fc06583d90c86 0x3a046448ced1df6)))) (q (q (q (w 0x12c0058d330492 0x190c14c407f8b4a 0x9ac5738b9f0f1a 0x1e7411983d507b2) (w 0x36940ca82fb05b2 0x12c75f8d110b4a 0x179419b817e8143 0x32e2d280a1002e)) (q (w 0xbec0a68271061d 0xf4c1ea878d0f3a 0x12c2d280cb1732 0x34241e982928197) (w 0x369401d804b1732 0xa4a073c5a50af2 0x3de2d28da513a2 0x344407b84911ced))) (q (q (w 0x374148843f01ce 0x2bac740800f0962 0x11403f8ebf0196 0x15e46d2803b0096) (w 0xbc47db40cb8b4a 0x39e2d2804b1352 0x15e46d2820f0089 0x334003801f0196)) (q (w 0x178c61f8114800f 0x12c4b986711e2e 0x178c51a83b4803f 0xa1c535404b8ce2) (w 0x32e6f0832f0da6 0x41c00f865912e6 0x35200fc0010032 0x4ac3fd40d58706))))))) (q (q (q (q (q (q (w 0x77c6c08d748233 0x3f8c4ca82e1025a 0x1152096c58503a2 0x1120aec2ad20ea) (w 0x11a458e4163834e 0x127c2518e490486 0x34d40318f6082d7 0x5b624c843700b2)) (q (w 0x5be1a486811ce9 0x1120b8c2ad1429 0x33410c81a78422 0x5be2bc8d6702de) (w 0x90e2cc8e49165d 0x3b14135c0631b39 0xa1414181b1019a 0x1eac75980071f6e))) (q (q (w 0xec2bc857b1662 0x39242ce85950aee 0x25ca147c16f0b32 0xec1a48fa50c12) (w 0x111c22885991c92 0x90c147841b0952 0x97214ac57902de 0x15ec19f8c890b9a)) (q (w 0x92464d829c84bb 0x9741b285210cb2 0x1c63481b11a5a 0x3e9434382831d8a) (w 0x15ec1618b0f058a 0x2a6c2ce85950076 0x106c2548453088e 0xc147db425d8af2)))) (q (q (q (w 0x9746c288911546 0xec2bc857b1cea 0x90c2cc8e490aee 0x97614a828f02de) (w 0x384c34386591115 0x2e241618b0f07fa 0x97403084cd0686 0x90c147841b1536)) (q (w 0x5bc2bb803b0af2 0xa3e32c8bb284bb 0xa3c333831d0bb1 0xff480c811d1a5a) (w 0x16642bb85791712 0x1a1c54d841b0b3a 0xd0c266816f0076 0x3d72147c6b30836))) (q (q (w 0xa5617d830713ae 0x106c14a8b2f051d 0x167435984cd0686 0xa3e0b785991c92) (w 0x3bd40b2811f0089 0x47e2cc859d04ba 0x1c08f80471cb5 0x167412e878b0af6)) (q (w 0x16647018577051e 0x5846c78166823f 0x380c08f8687060e 0x16742cc803b1cea) (w 0x1694066411f82de 0x5862bb86990f3a 0x15dc2bc812910e1 0x92402241298076))))) (q (q (q (q (w 0x28c0b08128852b 0x3222094c11f02de 0x10ac005825b1a5a 0x15ec2d3804509e6) (w 0x5862bc821f0af2 0x15dc2cc8e491f6e 0x261c1218930843f 0x47c1a48129043e)) (q (w 0xec0b7825d051e 0x11a473a411f8b32 0x1664051811f1c92 0x5b40b580cc8253) (w 0x3acc094834b000e 0x15e42bd811f0146 0x1664724859d0b2a 0x1a942e68d30823f))) (q (q (w 0xadc7e583bd1d72 0x1a7408f859d069a 0x3edc251849f163a 0x4a62cc8e490aee) (w 0x166414186a50765 0x3d643af804482d7 0x5ac63481b1067e 0x2c7408f859d0b2a)) (q (w 0x1bc2cc84a3093e 0x5ae2bd8061000e 0xe2c72884d50369 0x184003806f02d6) (w 0x15ec3398fb70252 0x39242ce85950aee 0x16647248d350b32 0x15e40d38d668253)))) (q (q (q (w 0x39242bb8fb70252 0x2cbc1c241298b32 0x1a7420d81290f3a 0x4a62cc8e490aee) (w 0x16742bd8257000d 0x18c03681b082d7 0xa3430440639b3a 0x5ac0318be304fe)) (q (w 0x18e2ce85950af2 0x2afc14585371b39 0x18e2bc80630506 0x15ec1c58381000d) (w 0x15e413180c700db 0x19cc08f8062818f 0x39242bb81291f6e 0x18e01d89730b32))) (q (q (w 0x28a094c38b17c5 0xe4116406380c6 0x1a405580b501d2 0x6d40d785cd0b96) (w 0x15ec00386610cc6 0x2c74051859d0b2a 0xbfc17a83470946 0x15dc19e809f05fa)) (q (w 0x1a7420d857b023e 0xe62cc80630602 0x6d4055c0070145 0x16542bc84a908a6) (w 0xbf417f83470b3a 0xc0434e841b0af6 0x2d601c859900c6 0x130400584f30089)))))) (q (q (q (q (q (w 0x191c71984e3000e 0x2d424b8ba30486 0xbf419e869d0072 0x8d41a3830105fe) (w 0x15ec2bb857900c6 0xe62ce85990b2a 0x90c031c6730145 0x2d601c85990d42)) (q (w 0xefc1dd82831f6d 0x19d4724859d0aee 0x166401c86a10146 0xa141418be282d7) (w 0x1cc03784a882db 0xe8469a837880df 0x11414b82990b9a 0x1bc5f1812904fa))) (q (q (w 0x15e454d8fb702da 0x16742ca803b0aee 0x380c351811f1c92 0x1a843398675016a) (w 0x5ac00385990072 0x1f2201cc57b0146 0x1fc2037c7cd03ba 0x1be03781f303c2)) (q (w 0x2d62d284911731 0x47e0af8c2b0649 0x3f02094c03b1431 0x9ac53d415f8076) (w 0xc461a8bd30c8a 0x9a42cc85950af2 0x4a41088b2f0432 0x3192018c5791b4a)))) (q (q (q (w 0x395c5a7816b822e 0x2d45e1416d87d2 0x11205ac49d0146 0x2d3c23240318062) (w 0x2f0c7f980f682df 0x6be01d85790146 0x6bc2d287431b39 0x5bc1f080a31786)) (q (w 0x1ec0b681290af2 0x15dc038803902be 0x5ac018803b08ea 0x25cc01d857700e2) (w 0x7540bd40318076 0x7045fe84ed00a2 0x1d8c3ae848f146e 0x2cbc1f48e570986))) (q (q (w 0x1ec0388475016a 0x1a9c7a488b31276 0x3fcc0b04051928e 0x2b345608287046a) (w 0x15e421380511ace 0x28c1aa857b0076 0x15dc0af8031019a 0x35441440518252)) (q (w 0x2ff40b481d500d6 0x118c3b1848f0382 0x24ec45980a300a2 0x11d42bd807b0062) (w 0x15dc03881290b3a 0x15ec01d8d4b02be 0x244401d8bc48063 0xc601880518af2))))) (q (q (q (q (w 0x1f043b286351635 0x28c16e84050ee2 0x2cfc59b406b866a 0x49c08e822d0f36) (w 0x127459780fb023e 0x1c2ce85990b2a 0x16d416e857b00c2 0xc42bb81290436)) (q (w 0x309c6968e50816b 0xec4a58bf1023a 0x121c69683dc81ab 0x359c06a8183030a) (w 0x15e42bd8007016a 0x4a401c85770076 0x2d6051803100c2 0x143408580e11491))) (q (q (w 0x1f5c47b87fb00f6 0x8ea06ac06111ce 0xb044fe85d71736 0xe42bb8579166a) (w 0x3ee01882470252 0x1f743f5806b0f91 0x36a40b7411f8aee 0x86c49a810b0b4a)) (q (w 0x28c09886ab0636 0x354094811f00f6 0x11d401c803100a2 0x2d42bc803b0aee) (w 0x34dc1d88874823f 0x91c07d8d730536 0xfa4022829f127a 0x1ec0858a971542)))) (q (q (q (w 0x1f7c401850d066a 0x1bc08f8925128a 0x15dc2bc80b501aa 0xc401c84750af6) (w 0xec2bd8d4b00a2 0x146355896a8063 0x1c62d893f1431 0x2dac2b58b210502)) (q (w 0x167401d85790af6 0xec4b980310946 0x15dc0d540078146 0x14c492406f8076) (w 0x25fc6d48b4880a7 0x2f0c02986ab126a 0xa7c106804480a7 0x36cc72b863f00f2))) (q (q (w 0x142c02740b5926a 0xfa406985dd08f2 0x251449c88ff10e6 0x1e8c05a86ab124a) (w 0x1e4c4c48a130a32 0x17dc2d28bc300a6 0x25cc50c8f8d0ca2 0x13e2da85a10146)) (q (w 0x13a05ac3871bc1 0x1c2da8d350986 0xe401884a30886 0xec2bb857908ea) (w 0x305433d8b62800f 0xe61578dce8063 0xb9a027ca830145 0xb6405140d38b4a))))))))) (q (q (q (q (q (q (q (q (w 0x3ee33a80a281ab 0x28a08fc6790145 0x197c051415f8cc2 0x5ae2d280a282c3) (w 0x28a0b6c9df0145 0x19c4051416f8cb2 0x6ae33b80a282f7 0x28a0d7c4b90145)) (q (w 0x12f405141b58976 0x75616f80a28383 0x28a0f9cb350145 0x1f1c051420d8a52) (w 0x8ee60a80a2843f 0x28a121cb4b0145 0x2ec405142579356 0x9ae55d80a284bb))) (q (q (w 0x28a13fcaeb0145 0x280c0514285982e 0xa3e61f80a2851b 0x28a00bc0170145) (w 0x31b405142a39792 0xade63180a28553 0x28a09dc13b0145 0x332405142c199b6)) (q (w 0xb165cc80a28587 0x28a165cdf50145 0x307405142cf9706 0xb5e71680a285a7) (w 0x28a16ccbf50145 0x390405142dd9912 0xb963a580a285bf 0x28a176ca690145)))) (q (q (q (w 0x2e5405142f79d96 0xbee74080a285f3 0x28a17eceb70145 0x14fc05142ff977e) (w 0xc164ff80a28603 0x28a183c9f30145 0x3e04051430f9f76 0x2f605e80a2862b)) (q (w 0x28a18ecb630145 0x41c40514325a0aa 0xd7e36f80a2867f 0x28a1b3c5210145) (w 0x1d4c05142a5854a 0xde628d80a286db 0x28a1c0c5690145 0x2cdc05143859df6))) (q (q (w 0xe967db80a28743 0x28a1d4cf170145 0x100c05143b19516 0xef674680a2876b) (w 0x28a1dfc9a90145 0x2a14051420f841e 0xfbe31b80a287bb 0x28a200cbf10145)) (q (w 0xb4405144038b5a 0x10162f180a285a3 0x28a204c94b0145 0x247c051441792de) (w 0x108e60480a28837 0x28a0adc15b0145 0x3740514395872a 0x4d609a80a281bb))))) (q (q (q (q (w 0x28a173c2e70145 0x65405143098612 0xd8e1b180a2832b 0x28a03ac0750145) (w 0x75c05142a18542 0x45608a80a283af 0x28a0a8c1510145 0x86c0514125824a)) (q (w 0x10b66d680a28437 0x28a219cebf0145 0x15c051443f8942 0x111e44d80a280af) (w 0x28a12cc2590145 0x3acc0514085810a 0x71e0e380a288a3 0x28a057c0af0145))) (q (q (w 0x284051407f80fe 0x3de07b80a28143 0x28a073c0e70145 0x7c051404b8096) (w 0x1b603680a2803f 0x28a063c0c70145 0x34c05140318062 0x3f7c19583fe8147)) (q (w 0x240488c5081a7 0x24dc28389448123 0x38c40fb812a88a7 0x11f45c8446399aa) (w 0x30dc526834e88cb 0x11c606488c488d3 0x11e61cc8c1f1111 0x7ac45587d3103a)))) (q (q (q (w 0x20fa240c1f703ea 0x159c40e81d30af6 0x12063fb8481116a 0x31bc1dd83931b19) (w 0x2222243ce39170a 0x22d41b58c37149a 0x74424387d303de 0x7c409e44898902)) (q (w 0x125e0ec813c8923 0x22ac24b8489107d 0x11a444444898922 0x22ac3888c610696) (w 0x7440f181f9107e 0x20742b388b50902 0x1a443144698912 0x1a608280c3039e))) (q (q (w 0x218c09082671fbd 0x30e04688b9039e 0x30c0cf81c9181d 0x11404680690f32) (w 0x10645c8bf90082 0xe641dd8b751709 0x1f4c020847b1156 0x122440e856708d2)) (q (w 0x22aa020c1d10902 0x1a601d847b08f2 0x2d147a78f65186d 0x3da4431403d807a) (w 0x2347b281cf02e2 0x5c44e68c368187 0x10c7b141059172 0x23406181c9020a)))))) (q (q (q (q (q (w 0x744034803d008a 0x20fa01ec8b90082 0x124424b88ab090e 0xf60e8803d103a) (w 0x1fdc40e81eb0279 0x3aac6c64069807a 0x30e1cc87111c7e 0x30c45581f70279)) (q (w 0x1a401e87f70082 0x20fc0ef813c80d3 0xf601e87f700d2 0x1f4c41f81e30279) (w 0x289c5c24069807a 0x7d409e40c38fee 0x1f4c02081d10186 0x1a60348711007a))) (q (q (w 0x1a445581f90279 0x30da034c03d0fa6 0x22d4455836b144e 0x79c0f781ed0fee) (w 0xf43e98069103a 0xf663381d10082 0x319a020c16b0809 0x93c12a40698076)) (q (w 0x4160b5824e8187 0x4864dc84e11f61 0x276209ec72d0089 0x9f40e7cbed009e) (w 0x79e312838d0506 0x7b631282bb0455 0x328c2c0850f15c9 0x79c0f6843b13ba)))) (q (q (q (w 0x744312803b1522 0xa0c1b0804483cf 0x79c26c81e70616 0x143c74941e78c4a) (w 0x85c5e781a483db 0x8d436b8fcf06a2 0x2a4415c8b8f0c4a 0x2d5c42041a5872e)) (q (w 0x207c46788d1119a 0x6920f7c30b00e2 0x10aa0fac1ed0616 0xcac214421784b6) (w 0x417468785db0457 0x7d40f383ff13b2 0x8aa127c50f06aa 0x1b5c46f828307ce))) (q (q (w 0x8ae0f386251bb2 0x13742b7844f0241 0x18944ec838d0da6 0x8ac0fa81ed03ce) (w 0xa0c5f64121849e 0x6ac2688d65063a 0x8ac090909d0ade 0x26e2090c24f03da)) (q (w 0x1b4c26e856f213a 0x484463838d0dae 0x93c0fa81ed0c4a 0x13641c680188243) (w 0x73a090c6250242 0x1894141838d13ea 0x640908669167a 0x4843348b3d071a))))) (q (q (q (q (w 0x6ae1da815a8243 0x6ac11b85e70279 0x3a720d5c50f0242 0x8dc0d586d70506) (w 0x4860908625043e 0x288c5978afd0279 0x1b4c26e84d9046e 0x1894090836f0dae)) (q (w 0x15bc2278ada827b 0x1b5c36984dd027a 0x18940f6812106de 0x35947d48db68243) (w 0x5560aa89dc827b 0x6ae022816318ad 0x5643b81e30029 0x23aa09cc1f70271))) (q (q (w 0x46608c81391b5e 0x70a0e7cfe31099 0xf5416240df81be 0x38c4086874c83cf) (w 0x176c280860f10de 0x1a7c35086d11796 0x25424d410d9e1a 0x7d615d853483db)) (q (w 0x349c19e8e19205d 0x4441ba88f8843f 0x1ae483e88d48457 0xcc449d85b90b6a) (w 0x93e5438edc846f 0x85624982150b3d 0x231a133cfc712fd 0x2dba088c22b0222)))) (q (q (q (w 0x15e4561422b8a0e 0x1b4450c42b988e6 0x11478083d11b26 0xcc00482b90872) (w 0x21c0a0802d006a 0x12fc26983d919ea 0x49458842bb81ca 0xb423986031b26)) (q (w 0x8dc01a803309f6 0x16342838ee2824b 0x262c51b877b09d2 0x266447b43318e1a) (w 0x32e4115c3310456 0x49423a86470d3a 0x34dc78082b313ba 0x1141e880330206))) (q (q (w 0x15e41ea8071095a 0x134c15d8aef189a 0x3940a08cf5097e 0x169c1df4125810e) (w 0x191c7d285d70663 0x11469b8f011cde 0xcc004843908e6 0x49411b802d006a)) (q (w 0xf6404381410576 0x6aa092c0e5097e 0xcc473741ab8066 0x141c53942bb8012) (w 0x154c05781111fee 0x2e340b381d1040e 0x446228827f060e 0x2fc11581ad0111))))))) (q (q (q (q (q (q (w 0x11cc36884750172 0xa7c08886030bfe 0x1140b884510562 0x64457d8237042a) (w 0x17d42eb82bb07a2 0x34dc780817108a2 0x49410a81ab008a 0x12fc1ea84d509a6)) (q (w 0x9c0168c4d19ea 0x27c0048033006a 0x12b4081814100e2 0x15f411b808701ca) (w 0x5600a873c804f 0xc7a013c581004d 0x824663402d864e 0x8dc1ef409f846e))) (q (q (w 0x2fe11b8b148173 0x4a072c2370475 0x8dc0084013846e 0x3611b800c8023) (w 0x14aa088c2371841 0x8dc6034125846e 0x64611b8d0882cf 0x3ca20d5c237198d)) (q (w 0x8dc79e41ad846e 0x85611b8f3a840f 0x3e3a115c2371e99 0x8dc796423b846e) (w 0x2f611b80bc8577 0x26c2183c23706f1 0x8dc50b431f846e 0xd4611b8a3a8663)))) (q (q (q (w 0xe921b0c2371429 0x8dc59d436b846e 0xde611b851c86eb 0x83a1cbc237134d) (w 0x8dc5ec420f846e 0xe9611b8fa48733 0x379a117c237045d 0x8dc45843b5846e)) (q (w 0xce611b833887bf 0x75a03ac23700e9 0x8dc16641d7846e 0x5e611b8178859b) (w 0x39a02bc23700ad 0x8dc0b840e7846e 0xc611b803082e3 0x2121f1c23707c5))) (q (q (w 0x10641284085846e 0x27211bc061171e 0x27682189930346 0x9466a580c91ab5) (w 0xf9e47e81172055 0x23fa20cc6b511fd 0xe1c1da44298d72 0x11462289cb1a02)) (q (w 0x1e4464882302d2 0x104c6148aaf168e 0x106448383c50782 0x1c143b8848f11fe) (w 0x10e62be88fd022e 0x318415e809f0089 0x238c3ec88230ffa 0x7940f181d903be))))) (q (q (q (q (w 0x318404f41d98872 0xe5c6e5409f8566 0xe5e0d1858283cb 0x76648081d9036e) (w 0x10e648686ab11fd 0x23220ecc1d90076 0xdbc1f1444f8d5a 0xcac1d78edd053e)) (q (w 0x10a621488c887c7 0x1aac48682e50671 0x8ea234c16b11fe 0xbc40ec8845077e) (w 0x15fc20c890702d6 0x76621481d9108a 0x272c4648c2911fd 0xf141e0841300f2))) (q (q (w 0x104e4e5842885e3 0x1f640f185791201 0x8f41788413011e 0x1dc424787391c7a) (w 0x160442281172056 0x28b43ec441391fa 0x170403d84750bb6 0x28444e2846708c2)) (q (w 0xf0408b902b0eda 0x241447e83c70786 0x1ab4486407b83b2 0x176c4e589f71192) (w 0x170411e807908ea 0xc4c23384610833 0x1db439c8a11138a 0xf0c1e0902b0ee2)))) (q (q (q (w 0x11e60ec8905078e 0x119c23084190b91 0xf043b68a11138a 0xd4220cc3c70786) (w 0x2404283890b08a2 0x10e21a8c5010af6 0x2c2c2e085db13ee 0xd4403c84670eba)) (q (w 0x106427383c70786 0x113a1a8c3c1078a 0x113e687890d1a52 0xebc0fc857b1201) (w 0xacc15a88e30fb2 0x176c01c844f053e 0x2c2c2e485c1047a 0x11843b1875d0e8e))) (q (q (w 0x43c3fe835108ea 0x23ec03d884508f2 0xf0c1e088fd0826 0x68c0ec8905078e) (w 0xc2c2154039911e 0x1a8a03dc26903b2 0x9a473e8351824a 0x2e403186a08827)) (q (w 0x1ff409284130bd6 0x238c19583291216 0x9a473e807b0566 0x1ee01c8327111e) (w 0xca448583510ff9 0xacc30c88e30656 0xe4193864f0c92 0x39d423f890086a3)))))) (q (q (q (q (q (w 0x2de4230890b0ffa 0x3784509832b0652 0x377c3c988e30fb2 0x170415782b3056a) (w 0xf042ed842b08be 0xc9c18583c70786 0x104e13481d9120a 0x172418681a32055)) (q (w 0x11d4230875d1616 0xf0420c841306a2 0x241401c83c70786 0x1ec47d888f03b2) (w 0xa2201cc5590852 0x1f6203dc3c50782 0xbc44e581e3011e 0x642bc801f1202))) (q (q (w 0x2d242e4890b047a 0x1dc43b6848f138a 0x23f42c0884507ce 0x223c1e383c10afa) (w 0x76601c8909120a 0x24041f3857b1089 0xf0450985191306 0x23ec01c89090786)) (q (w 0x5420f1c1a303b2 0x24404a872f030e 0x1d7451b83e7108a 0xf0c4e5807908ce) (w 0x76447d888f0616 0x172411e81a30852 0xf041e381e30f26 0x36c20ecc559120a)))) (q (q (q (w 0xbf41728cfd076a 0x10a4082c16b020a 0x156444780390616 0x1294000403983b2) (w 0x242c08183ec83b3 0x1424283902b0ffa 0x11f43ae8a47146e 0xf141e183c11306)) (q (w 0x78e47e8039115a 0x4c435c84691191 0x23fc01c88ad010e 0xb9670b82c08513) (w 0x1a543d783330df5 0x27143dc85c51832 0x141c03d876d147a 0xf3400183c70782))) (q (q (w 0xe4456806111c6 0xf1c1e087c280f7 0x14243b787fc85e3 0xc3601c88ad0a02) (w 0x5ec18682f1079d 0xf042ed807b1216 0xc43589030796 0x241447f83c9000a)) (q (w 0x13e2001c6bb0512 0x4442d38005851e 0x162203dc3b102f6 0x27dc57784750a92) (w 0xe6c21f856e8223 0x47c36886d31022 0x1cb42ac8617035a 0x23f4144800300f6))))) (q (q (q (q (w 0xe4456803b1202 0x1ee35c88c88007 0x23fc27c86d3065e 0xe001862307b2) (w 0x5ec08f872d06d5 0x2432001c2890006 0x223c47f80030d56 0x21c47d40038346)) (q (w 0x78c01d8900835b 0x10e400189090346 0x6b401c88ad094a 0x23fc03d8039115a) (w 0x271c82c40038092 0xebc11081be8073 0x23aa03dc747091e 0x13ea0d6c9570192))) (q (q (w 0xe1405041e3852a 0x8860b582dd05f6 0x28c13f8e7701ed 0x316c10c829101aa) (w 0x83c110800f01ba 0x68c00385790076 0x13ec12b816b191a 0x37c0d940dd83c6)) (q (w 0x9347cc81d5067e 0x10dc4f886010452 0x68c10d84f118b6 0x34b467a8c0c81bf) (w 0x6cc1058dba83ab 0x17a434441b18362 0x5840d8826b0662 0x19465e824b03aa)))) (q (q (q (w 0xa840c683b500b2 0x2ac06f800f15c6 0x68c2bd85790076 0x1840f1825702d6) (w 0x16627d80dd048e 0x5fc1ef861f01c9 0x2e4611804f062e 0x30a06ec16b0896)) (q (w 0xb7401d80e5010a 0x3c17d84bf01ba 0x10541f9843709f2 0xbfc05c83f10822) (w 0x1640b5844b03ae 0xb8c0d980aa810b 0xb3c20e80610af6 0x92c0da838509aa))) (q (q (w 0x90c211806300ae 0x9fc22581d7009e 0x15e0b5808504d6 0xdc11384350589) (w 0x30e0b58db10bea 0xbfc0d78579172d 0x2141ea80590896 0x32f40bf40dd82d6)) (q (w 0x5ac0b0808504fe 0x68c06140dd81ba 0xf5402c82ff01ba 0x10da02bc057010a) (w 0xbfc02b800f0af2 0x2e202bc16b0896 0xfda042c3f10862 0x2c01b80350d32)))))))) (q (q (q (q (q (q (w 0xff416280c70386 0x15dc1b584f91af2 0xd602c816b05ce 0xb0c1fd81c10465) (w 0xd407285ed1af2 0x5ac042878d07a6 0xa14032803b00b2 0x15e43c6406580ae)) (q (w 0x1960b5806507b2 0x190c073829b09e1 0xb140048c9b006e 0xf5402c81a307fa) (w 0xec1ec82a30af2 0x5ac02b80650c02 0x3940d18d78806f 0xdc01d8059006a))) (q (q (w 0x86c007826e806b 0xa440bf825505f6 0xfcc151819109f2 0x5ac1e98c23082a) (w 0xa04300803b00b2 0x3e01b805700ca 0x3e00785790069 0xe1c733403592e6)) (q (w 0x15e05a8306806f 0x60c1aa906d1439 0x40c4c74059830a 0x89c53a81dd005a) (w 0xc9417d90a30fe6 0x5a43cd873d10d2 0x1840c081850306 0xe1c1c5800d094a)))) (q (q (q (w 0xb6053836306de 0x9a46808c3506c1 0x103c12f81aa80cb 0x2e2042c16b0146) (w 0x3e0c0e140b5836a 0xfac3bd84ad1312 0x15ec1f4893713c6 0x68c492884b1efa)) (q (w 0x24dc2bd884a8187 0x23a44018c8f03ba 0x3760e58150818f 0x2540e58149044d) (w 0x37e5768a7904d2 0x1aac18d815312ad 0x68c14783a881cb 0x160d1800481cf))) (q (q (w 0x5461f5854108c9 0x129418087b30b4d 0x58612e81a30436 0x36cc1958a0917e5) (w 0x3e344ab88f9118a 0x152c5b241858d56 0xb0a0c6c0030a9a 0x112c05c419182d6)) (q (w 0x86403185e904c6 0x5e0b5801704aa 0x8f44e5809501b9 0x21743b689c50b92) (w 0x1142c080911b52 0x251c49a815310b6 0x25ac18589731432 0xca40ee807a80c7))))) (q (q (q (q (w 0x3f0411e890f11f2 0x1f6c09785c91072 0x1dc43b6848f138a 0x1baa04aca19128e) (w 0x221c12082af055a 0x150c2a0897f05b2 0x25427683d7095a 0x25cc50c89470286)) (q (w 0x248c4b5810f0616 0x15e442d88a71b52 0x5ac03189570af6 0x68c49a89730b42) (w 0xefc3a4836a80c7 0x18c45380958346 0x57a031c9731432 0x40b5805f13aa))) (q (q (w 0xc4418982c7047a 0x3e1202fc6ed1342 0x100410d81f30306 0x188206ec127054a) (w 0x1d42d3841f02ce 0x101416b82ed13ea 0x10a03ac17b02b6 0x204419080f90a3e)) (q (w 0x5cc5f04043823e 0x7e42a98546824f 0x109c47c81690302 0x1114183873b1f82) (w 0xa0c15782ad1d8a 0x4be355857b0b02 0x4bc1b58e171bd9 0x25404880df04d2)))) (q (q (q (w 0x592097c57f003e 0x7140e480291c2e 0xbc39a89cb088a 0x395404a809101be) (w 0x3ec4012897f1026 0xffc355812f004b 0x142428385810a02 0xbe2de857f00e2)) (q (w 0x1aac1ff85810049 0x5bc1e98b1c804b 0xabc7628365086e 0x37c1348de10506) (w 0x7c16c80950122 0x12b42c083ff004a 0x141c28085bd005e 0x962bf80710a12))) (q (q (w 0xbe018811f0639 0x79a018c6ab0409 0xc40af84f90142 0x5ac04a807f032a) (w 0x15fc03885070b02 0x1c428389691f62 0x7c018c0250afe 0x53419b80bc8143)) (q (w 0x160417e816b0146 0xa1c26c805081bf 0x114405e82410506 0xc405080df1016) (w 0x16042808509004a 0x3b2012c57f00e2 0x904141828709b2 0x15ec06f8581017a)))))) (q (q (q (w 0x17044b283408063 0x1a842ed810f05ea 0x3ec37188050b42 0x15ec45a845105ce) (w 0xfa4018857f00e2 0x1c42bd80df129a 0x1b6a018c01f0afe 0x10f43e740518af6)) (q (w 0x1684112878d0f12 0x3bb2050c0030bee 0x3140bf817105a6 0x1e341ec824d09f2) (w 0x15fc2bd858116d6 0x316046835d03fe 0x19a456786d104cd 0x1ee43488afb0d56))) (w 0x25544c88b491312 0x12f929a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(1,67),(2,16376414425),(3,1843409),(6,12081004679),(7,15772475617),(8,12081004683),(9,12081004691),(10,67705675727151245697269793),(11,616565172479345342757381505198),(12,2039994),(14,1271282688770091462077457424766480533688680471),(15,2040042),(16,1349335297463611990350640413746811213680492578),(18,58035154744562383137235033),(19,14161666199),(21,569517707961641409315949715604),(22,842273747042017435),(23,1117021915708014773),(24,5050854839441391964404005062008911),(26,16913326305),(27,842272646657949843),(28,71031328720404924974973062),(29,2072801),(30,12214255649),(31,837756402578743323),(32,134156191064285),(33,9335016372234752319638),(34,174),(36,115),(37,139104932872372),(38,282277532887434866873424109583),(39,129758144553130),(40,15704776800),(41,7261726634848985125696157883580495),(42,1139542661482897589),(43,8375664078813266157722),(44,1135009920971923590),(46,864774697379110967),(47,15533198908101577072662),(48,1581239),(49,138546787049497),(50,1058448728514576526),(51,29319698112917294823981078),(52,15100985398),(53,56524034120298279643373593),(54,123707743232173),(55,1843286),(56,14362787926),(58,9335174024062448369837),(59,309519165554777856006695551008),(61,1072108970650359255324858507286),(62,41874576557862982854958255443076710426),(63,71032915225965307861786759),(64,193138594659002634868287946758),(65,132506923278509),(66,9187537021627274756271),(67,1695927),(68,105563720744993),(69,8486434621845811880075),(72,8671005642625087955083),(74,129207784399023),(76,9150517408498885935224),(77,15100788766),(78,1053965471060451424),(79,1085473624813707417),(80,4787230560544402684465333846876247),(81,136904970133685),(82,29319661219450040407744537),(83,103366643867818),(84,8892389116445841547437),(85,123707944321180),(86,12618036865563303231567),(87,105563720745024),(88,1085496716571304081),(89,15975938816553603498016),(90,116012168577171),(91,1396214294534086678),(92,14228750536),(93,7637758287067730985106),(94,12081004703),(95,136904298930380),(96,6936818038314202529935),(97,440740809940434142669966671902),(98,584378731273318387889351041120),(99,105563317551137),(100,139102583791803),(101,1139544861378568372),(102,1917153),(103,708186330525489717430808944659),(104,6957173539756478022558477596229657),(105,102266795728953),(106,12148170899),(107,2028471242300489109506482273075206),(108,1008911882130751521),(110,571992982618013115125203148935),(111,9187537021625597026463),(112,15503646784),(113,9150666051479267631239),(114,9298167903035136335903),(115,139104932872409),(117,116010826260627),(118,138553498271835),(119,8671005642625155195053),(120,12987070831177367224352),(122,8117409665079062012051),(123,623996742056143393858426290348),(124,16376283314),(125,16712114357),(127,12953542829),(128,1121502422638174368),(130,8855495628299160699055),(131,15705006261),(134,344407132494860752749085832416253409689632),(136,871586261218094943512927412312),(137,8264852999535111446559),(138,139104932823256),(140,1008911880117485601),(141,1139513521471742109),(143,16980549813),(144,139104395567159),(146,136903761952921),(147,9335137998015013961909),(148,1843386),(149,1008889883777048600),(150,9187347830307059146785),(151,1520412194173173904076922039732102753077925138064124461112),(152,1917111),(153,824246153117778006),(154,139102986444981),(155,1135043461982658740),(156,1008892082800304153),(157,134153036587155),(158,626471413245788007034405634220),(159,849264650346164774728439889952),(164,102815746965651),(165,255044967754003262176997064721),(167,304924905965468774488509382595634906923144),(168,2292167330180540375683442506514464),(169,436899197472727065),(170,1008905832937685025),(171,299615645461932311582196629529),(172,26296202859679909463449626),(173,139104932823213),(174,475423383278404302773246763041),(176,1035930730981941407),(177,1008923974879551631),(181,15772475619),(182,102816350814342),(183,16443531443),(188,869298094189404320),(189,16980582645),(190,255044967790932804960025493521),(194,188591443206770374581973462104282970779146884372684832),(198,2515308503280075556285756197109812),(199,3383607),(200,9298276035065321783474),(202,9150643533479788576943),(204,871582330290318916059782643791),(206,19647110820264355939172374),(208,76473228853040000707387482),(209,215),(210,9335137974922316718236),(211,132506923417773),(212,710614156725252678529719926816),(213,98967859093676),(214,8265105218154795892800),(220,869290946961080462),(227,100617461899414),(230,16926990841650492131721238),(231,8264852999535111446558),(236,15705006263),(242,1058448728581857437),(244,65288156192370657376477319),(246,1040427732599824519),(247,554661821994100195746759786551),(249,102816619479190),(250,616566985868110791848290877585),(253,85770296369245),(259,842273747176202390),(260,869290946961055897),(262,136903292018869),(264,1085496716638412973),(266,842272097908801692),(267,8486344547104082747565),(269,124259176767671),(271,75264155630656302309892268),(273,1040445325188653191),(276,94018043199622),(277,9335137998013805789329),(278,124804368777350),(279,66800678634040638034854036),(280,95117554827398),(281,99515601338502),(283,616566985978696676300192800902),(284,113812004331655),(285,129204697268383),(295,299610809352780439751368302624),(296,117660697477150),(297,76473598053691585059209420),(300,1139542662825124021),(304,7859263322892843270280),(307,9298276029016866521177),(312,15906275499),(313,70729023428980979902242951),(314,13023964301730452537376),(315,15704719384),(316,1139513522008613021),(326,136903694672053),(329,76171182131347189663367340),(340,136904365793461),(347,103366643630227),(348,72543408422209337580191886),(349,101167352152236),(351,864777999538143265),(352,9298276030114566709431),(353,1135043460707287218),(354,8671014676764995207368),(357,102816686727303),(358,76170997641370311213834382),(360,9187519005028131373223),(362,136903090692231),(364,136903292051637),(365,842273747041968275),(367,1058449279075934381),(368,106114483200033),(370,76171477063057045370273962),(372,842269349196906635),(374,139104932790456),(375,15237447501882203758617),(379,1139539913844646069),(380,136904365760693),(386,139104932741298),(387,103366643802266),(388,139104932823221),(391,15168151733),(394,9335151508813090619563),(396,138548666392600),(397,16912678936),(398,134156191064274),(399,102816418078859),(401,4543789635498434097596882393235481),(411,76171182131347189663129773),(412,9335137998015013961908),(415,15167873171),(430,1058442131310518414),(431,1040449723973427335),(432,98967791960206),(435,846779546028187782),(437,14362771628),(438,846779546565058694),(440,106390084357094681826557981),(442,9335137998013873062076),(443,96718677800160054364004384),(444,842272098110136459),(446,129661463581753731118129226),(448,1139539910891856045),(456,100949475365900790123454481),(458,139104932290707),(459,15034073246),(460,68009198638803041886896281),(463,1085473625619013777),(464,102816619511962),(465,103367622153040725921095702),(466,12081045675),(473,127005875372202),(474,12081004711),(475,963870386419859479),(478,136903694753973),(479,124259176767669),(488,1058448728514551943),(491,12618117929805699014681),(493,1117025214175879373),(494,6899911046515867869335),(497,792358098593123057195991621664),(498,869297544366383261),(503,136904768495797),(506,9150449853955188408377),(511,1523832),(513,14094409909),(514,16376414429),(516,102816619380886),(519,8670987641970541060266),(523,846779546565009542),(525,102816619290759),(528,5030631862445970836599073125040158),(529,136904366006482),(530,69823841746828046554751146),(533,1035927981665935530),(534,100616455315603),(535,1139539910891774106),(537,8671010163818981802118),(541,1008911880117420065),(543,14832804018),(545,16107970638),(547,139104060145845),(548,36574175493948582075613232),(550,10201571352),(552,136903694655641),(553,1117015858930720855),(554,6641625099887354978334),(556,4969735103338358236095075157491864),(557,869297544567718041),(561,8265006135117924728865),(565,12550840499),(568,7896075761092322623542),(577,26599578080272879938953242),(581,26125345419253054536899987026500122338348176130054),(583,3547423),(586,14942313105852063088706),(594,12550856883),(595,554662729721712285920464666768),(610,1058470171138973835),(612,435807790716356108556700885127),(620,139104932954300),(621,455616342022563348727372857480),(623,1040434330609311919),(626,42041297796418856933272514776873041942),(636,134155586945236),(642,3579060206902842753046),(648,96720965439677298989531168),(652,3514711),(655,121510397894811),(663,1085496717980852429),(679,106115422871725),(681,138553498763357),(686,2515266406971510306941989988876316),(697,8486511197881273352294),(723,15705358563),(760,1121530463741853880),(761,76171477306278366437310636),(762,136355549880520),(773,1139547609419595854),(809,1819518576525467666),(822,100949475338882491699814470),(834,1008911880251703329),(836,1135043461982617780),(859,106115422724241),(862,37783396393906147640672288),(866,4464548965583463874585),(870,1121523315976560841),(877,15705309280),(878,1860017436120989718),(887,9335169524304802873450),(890,4464580488031405129753),(891,11806956639297712128032),(895,3514649),(896,3547417),(897,623994626214580122773309718695),(901,34155733468823776454246414),(917,117659825176662),(918,9335169526511208620205),(920,26599578134303431016497166),(924,3547447),(931,3547457),(936,1121528813870252205),(939,1040445325121503367),(944,4612122915974116999197),(948,11437373169657520209951),(955,846779546028187787),(963,12618090910408166268950),(973,1022419930287661190),(975,1008911879848984609),(985,1058448728715944075),(986,9150670557827942711496),(989,11806479192865622130720),(1032,12282405043),(1050,101167352160422),(1054,136355549880529),(1070,12618009843414642122777),(1075,102264380407942),(1078,1020139065046356348182167224352),(1091,138550546104444),(1097,8486524694388450672815),(1102,12282290311),(1105,36572404367797585294180384),(1106,9335151511563211866289),(1118,15704965174),(1209,2064618),(1221,3383583),(1223,19647258430245742634549270),(1225,138554170409056),(1227,10551947470165694996502),(1230,8892199941622327533721),(1232,3449209),(1233,596758433233301074223644999712),(1241,1139547609688113333),(1244,15705047104),(1245,2892063),(1246,3088695),(1247,3088743),(1252,128656485195914),(1253,1058448728514674830),(1260,1917114),(1262,1008911880251637793),(1265,12987016787981637378080),(1271,1058459724570550445),(1272,121509860958346),(1274,139104596893867),(1276,1121528814205984944),(1283,1139513522008596634),(1285,3514721),(1288,3481935),(1292,2064570),(1293,8264992611671437213754),(1295,1134987379708313724),(1301,12987052816778924843040),(1303,102816686727334),(1304,1544765462205054998),(1305,16926990787607296603275286),(1308,2810143),(1310,3383639),(1312,1085495065290580110),(1313,1292563332980850710),(1318,1139516820342284448),(1319,36574286124867380379582496),(1322,3514655),(1324,9150593972441799458873),(1325,3772827794972758805009603550765081),(1327,842273747780231325),(1328,1896081970556502072),(1331,56826413437437686706446470),(1337,29319845722916825407553568),(1341,1062978718233223343),(1357,131957033582792),(1363,1072180897788982561040507330582),(1367,86441553801710807428620317),(1368,1117025214578606256),(1378,1116998272919207993),(1380,103366643761203),(1381,102816753819802),(1384,14362820694),(1386,55616491349509745386061958),(1392,13872496542762075086873),(1398,1058448728581857422),(1403,103915594293390),(1405,15033909344),(1409,842270998732841130),(1412,1085494518957596873),(1413,3449191),(1421,13872496542762007986201),(1426,106115020226720),(1428,846779546229530781),(1443,10551929453568162258970),(1444,13208413754460270772294),(1446,12986944727638752886809),(1448,4612122915974116933661),(1451,29319808829440772280672285),(1453,10551929440923711389721),(1456,1022417731398590602),(1464,29319698144468883111936022),(1466,106114483200145),(1475,1085496716772614289),(1477,1085470876840091821),(1480,29319698112943136233275424),(1481,9187577545776241746090),(1486,1040455772629491847),(1488,134702725243034),(1492,1116992773347090489),(1498,75264635322574957228515506),(1499,1058448728716075162),(1502,26599578134303431016529945),(1504,12618009843415447429145),(1505,16913317990),(1506,138552290271310),(1509,139104597278893),(1511,123160135016604),(1519,34155991687204313848217632),(1520,1139543212648267957),(1521,544757697290793403921059741836),(1527,1932097572362125344),(1529,96722736381154319414001696),(1533,126456052449450),(1534,10551929453568162258958),(1545,8597191663976556683416),(1564,100067437764751),(1569,1085463728873529489),(1574,119311374639250),(1575,8486322025257252274310),(1577,8486466157489234174016),(1578,8633913992795529773222),(1583,1139516820744831129),(1584,106115020071065),(1592,103366643761299),(1597,1008893188419747873),(1599,571996609764109550677930729494),(1610,9335151502765642449052),(1617,139101979648157),(1624,16913006656),(1625,12617969311018801094687),(1639,1117015867252736089),(1644,824256600088977543),(1648,36574286124867380446691360),(1649,102816283992218),(1659,65289410570967669760229511),(1663,1139539913509036205),(1665,1121528813870096557),(1669,36574175471427282584936465),(1675,284755528881373903497283764246),(1701,16912728094),(1709,12483543070),(1711,15704768542),(1714,1139544862318485692),(1729,1058472916629209118),(1732,1103511113872875695),(1742,114912791191690),(1748,9298194954321929101383),(1766,711654513434615946),(1768,134700644655253),(1776,15235186860),(1788,9150593984536695742522),(1793,136903225057464),(1795,842270998598623371),(1799,9298240006267967250602),(1804,1121521114201645228),(1806,98967590469656),(1808,846779546028318867),(1816,123157383315552),(1840,11806461196059701379097),(1844,7896048723000072126550),(1849,1121530463808970936),(1868,57128423450335020332531856),(1878,299615645461932311582263738393),(1889,9187442420744721891414),(1890,129206173704365),(1904,16913465464),(1912,3288653839),(1915,119311374639259),(1918,129205167063182),(1920,932341341542989959),(1921,3579078226246335963158),(1925,8597191663976556691608),(1926,75264635291046463315312792),(1928,842269349196734606),(1935,9335110961021469434012),(1951,136904768684089),(1953,206716307021912),(1954,1121528813870317752),(1956,963870381855465495),(1978,8264983604474263158880),(1981,13892272158),(1982,6040436766),(1987,8634098644228005576842),(1990,16913399920),(1998,824252750724522122),(2000,1008911880251736097),(2008,16644915320),(2016,16912613392),(2019,9298167937122211668057),(2021,869297544030847121),(2024,626472924513693461712236642456),(2025,8855301930079440609313),(2029,12483493912),(2031,12483739702),(2032,12081004634),(2045,9298122867041077305433),(2046,465519862336850895076083253388),(2051,1058470170803527819),(2054,13825949774),(2065,711652313672663073),(2075,869298094524981421),(2076,15436562534),(2079,9150666047630171045977),(2094,12886425664),(2097,58034269170230913495998497),(2098,864793393640513569),(2099,16107651184),(2113,534854175943384603354314457224),(2117,864770299802632225),(2121,571996609764109550677863374870),(2127,75263897281644984825782368),(2132,1080977166776877137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088310 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15fc09780b1207d 0x29ec57d40b18af6 0x25341f480b1086e 0x284062816b0122) (w 0x255403889490b02 0x2862bf857b199e 0xfa414f8449207d 0x17fc4a682991886)) (q (w 0x25542bf85a102d6 0x2c6307808d0af6 0x2c4062c09515f5 0x1c42bd80510142) (w 0x31402840a18afe 0x9a457d40b18af6 0x1ed481f40c58af6 0x367421b83d3025e))) (q (q (w 0x4be2c0857b0afe 0xfa409780c50c11 0x1122062c57b129a 0x99c30b903f054e) (w 0xfa4062860f0d56 0x16840b58091129a 0x14405087e10162 0x1404018895514b2)) (q (w 0x1c42bd802511d6 0x9602280490afe 0x160430585811789 0x244c28385811242) (w 0x15ec2c08501004a 0x1da012c57f00e2 0xf4c4a38a9b1e7e 0xa0c845843709b2)))) (q (q (q (w 0xa7c1568ec5050e 0x84407789412152 0x23a42c080df0122 0x3f8400f857b126e) (w 0x2514401804508a2 0x9449b85070a12 0x14042bd857f00e2 0x97c143804e804b)) (q (w 0xe2c1b54031810a 0x1460d1836d070e 0xce2042c5090b1d 0x5a40324091824e) (w 0x1965fe8b4700f2 0x1a4a050c16b0001 0x91c21640b1937a 0x49e15580ee818b))) (q (q (w 0x3e3483381a30191 0x3c4175818c825f 0x26843bd86930b16 0x564386898b080e) (w 0x45c5a3848300ce 0xbac205818c8287 0x1a4c34a858b01e2 0x1c344c589a10ef6)) (q (w 0x5360dd8067039a 0x1572010c0030041 0xc24a415f8006 0x76001801c82cb) (w 0x122a040c0030101 0xb41d040038006 0x59e39c80b6805b 0x2b420b8c187056d))))) (q (q (q (q (w 0x68c1df41739cd2 0x44e0db811282ff 0x2aa01fc1b7007d 0x44c0e740ab8af6) (w 0x6be1398c548227 0x14a0d8c1a30629 0x15e47d0405388ba 0x123c032801e8367)) (q (w 0x6d608b84eb0ee2 0x83419e80eb1899 0xf7402240eb851a 0x70601684a50642) (w 0x169c1b6835f01b9 0xb0c443826304fa 0xb40e083430676 0x6dc0ee8089102a))) (q (q (w 0x37603088f9094a 0x6f60de80791df9 0x7060c3889d143d 0x1f20e1c1d911c1) (w 0xb9403ec36f02d2 0x1141348365176e 0x23842528061036e 0x10220e6c1c3064e)) (q (w 0x1ecc5b081f30382 0xb040e181cd10b6 0x3bf20e0c8e1094a 0x1ecc0c38a1f0836) (w 0x216a0e1c3a1094a 0x1cfc4c581c3037a 0xdbc14181690756 0x23e413182df0742)))) (q (q (q (w 0x105c19041bd80c2 0x20e1c4a50596 0x1cfc1d6829f15da 0x287c0dd805b1316) (w 0xdbc1d082db02d2 0xc840e1810307ba 0x18447c84a50596 0x6f4000405b808a)) (q (w 0xc9c0e0833d110e 0x16e252835500b6 0x154c16886c512fd 0xdbc0288ce3102a) (w 0x70c0b081c90246 0x129451782cb0642 0x68c10d806111f2 0x7ca0e1c57b12ae))) (q (q (w 0x6240c381c91f0e 0x70470c8ce3037a 0x68c10d81c3064e 0x16c42d84a506aa) (w 0x15ec0fb895680b7 0x23e42048123102a 0x16c06e885b00c2 0x7c42bd89568313)) (q (w 0x216c0c481811072 0x18447c805b01ba 0x1142a7888680b7 0x5f206ec20108b6) (w 0x205408789351ff6 0x18446280dd126a 0x28f405640dd92d6 0x163c5c8877b0a82)))))) (q (q (q (q (q (w 0x24d406e8025128e 0x251a056c96b0616 0x11fc05688e10d72 0x2b649a83e90b7a) (w 0x2b442d81170295 0x16c46240ad926a 0x2862056ca19015a 0xec01a40dd80b6)) (q (w 0x33420d89ca8297 0x3360948045048a 0xf941c1817906d1 0x6c00141798302) (w 0x14640a380cf09d6 0x1da439b86ff14aa 0xa0c1b440038212 0x33fc19b401b84f6))) (q (q (w 0xab415589dc819f 0x574264800c8213 0x7447d089dd20c6 0x77c42c415d808a) (w 0x4400a41899026 0xe9414e400d801a 0x419457d40118536 0x20611f8080802b)) (q (w 0x27640d180c912e5 0x11d45058084837b 0x1ce405b80f88387 0x162c52787850cd2) (w 0x251c5a88936816f 0x333a0e6c82911d2 0x20147fd81a302f6 0x2f2c70e41cf8346)))) (q (q (q (w 0x6466741d59366 0x9c405341d78346 0x147c16c41d9867a 0x10140d180cb1596) (w 0x1a840ea81d703c7 0x20147fd81cf0a02 0x73e22681a3199e 0x2b440388a6709bd)) (q (w 0x5cc78f41d58346 0x79e0d18ad1085e 0x78a0eac1d50089 0x56c0f8c2ed02f6) (w 0x1c4568828d0e56 0x1aac7fd41f98346 0x24942808ccf03f2 0x73e0e785090346))) (q (q (w 0x3b408ac1f10229 0x333c280893703ae 0x1a820e7c1a3039e 0x2e4a0ebcacb1742) (w 0x73a0f8c2691b12 0x143477041f980de 0x7e60e7803b03f2 0x1e6c67141ff8032)) (q (w 0x129410d80ab06d6 0x68c03080cd051a 0x83603188c4840b 0x86601d820f8d56) (w 0x7c47f04221840a 0xe443ef42118422 0xdac4a08a11055a 0x7c4108870f0856))))) (q (q (q (q (w 0x2f0c022806504d2 0x22cc488801f006a 0x15e401d81a30442 0x352c01ac20500de) (w 0xec28081f903fe 0xec18d81cf0af6 0x2dd41b54211839e 0x31c8118829077a)) (q (w 0x8442bd85010346 0x8140e98219039e 0x14040e781f903fe 0x15ec01d8d4b0422) (w 0x73c01d831b039e 0x57e220815e839f 0x12cc68b854909c9 0x268c0e1874483f3))) (q (q (w 0xdb20e1c61707c6 0x10c1a941ff871e 0x8460438396840b 0x7cc20480430769) (w 0x24d43d983810266 0x129410886ab0262 0x10e0d18ad1124a 0xed430f8265009d)) (q (w 0x240d182f70866 0x13e13a80f08013 0xffc030833520b9 0x11406288668267) (w 0x5ac004809101c6 0x2e42004c5810262 0x8623a80210a7a 0x185c04889a30b42)))) (q (q (q (w 0x40e41f48ead20ce 0x403443288d30012 0x41742c081310d72 0xffc02180610266) (w 0x2dc2062c1cf0422 0x185c4d18475003a 0x40e41f48ead20ce 0x233c19a81310012)) (q (w 0x314439891111d2 0x16041ff804300c2 0x28640e780490422 0x58410284088013) (w 0x763d9816b16c2 0x2514355805b0262 0x68c10d84a500c2 0xcd407081608087))) (q (q (w 0x18400e40c5864e 0x760d1821b094a 0x2071c4a50002 0x6042048f9d04da) (w 0x1aac3b08829005a 0x3140718cb100b6 0x84400484a50086 0x3982004c061039e)) (q (w 0x2141b787850e8e 0x268c23a848d06ea 0x132016c3350c2e 0x2d6c0df8359032e) (w 0x33843e084c7091e 0xc7433486930646 0x42c19a8a5b095a 0x1b1435f8a4e8087))))))) (q (q (q (q (q (q (w 0x702026c3350d7a 0x21340b0801d0d56 0xd5410d806b02d6 0x25540d1892715f6) (w 0x2449b806111d6 0x362004c0090db6 0x297c6f0405b80c2 0x23402d821b1e22)) (q (w 0x4643cf81a3008a 0x13e202dc0610d0a 0x68c0b582c507aa 0x16c004408d8b02) (w 0x360c0a980428013 0x202021c1cf0346 0x2ff437a817702ea 0x6a42ee8d0b168e))) (q (q (w 0x54c4a08873119e 0x28647ef8d5b0386 0xe5c22e80430ae6 0x1c45d483ff0092) (w 0x10e0e780090346 0x278c81c805f0ef9 0x70c087906702ae 0x16048068a191fbe)) (q (w 0x73c5d483ff0086 0x10e0d1800900e2 0x2d1c42e835b1461 0x17c849870d07c2) (w 0x206196810f02d6 0x3163e08aa70f71 0x36609082b30279 0x364071c5dd20cd)))) (q (q (q (w 0x2b8434a86690342 0x233c0408573018a 0x73c0d1825102a6 0x206196810f1432) (w 0x40e4062c16b18fd 0x43c42e83a307c2 0x11dc0b240d9865a 0x2b8426582c90ca6)) (q (w 0xc44042858b1e86 0x1ce43bd87b9028a 0x1dc451e80d10e02 0x1604806850501b2) (w 0x1aec087832d0102 0xffc82e8a191fbe 0x1c402481cf0086 0x10e4ec81a30012))) (q (q (w 0xbba040c16b0121 0x162c05b877b095a 0xbcc206818c816f 0x162c0788f431636) (w 0x1dec3dc8145028e 0x2dc43b88a3d0e02 0x2162085c10f10ba 0x20fa090c94502a6)) (q (w 0x2bb2098c8b302a6 0x1084022808f08aa 0x4f603280448267 0x4cc0a989410352) (w 0x217402a83e1018a 0x4c403180d1005a 0xe5c1db8121009a 0x68c0388049039e))))) (q (q (q (q (w 0x245d4804306aa 0x4ce04a8044805b 0x1bbc1158389088d 0x5443f5847512ee) (w 0x25a41f4817d014a 0x43c4bf813302d6 0x251446189210d56 0x5162fb81a300e2)) (q (w 0x22fc30b80211345 0x5ac45d83e91d5a 0x22bc46281330b42 0x1c40268861116e) (w 0x144402240218346 0xdbc33487470362 0x2d343628a4f0f0a 0x3440318bc10a72))) (q (q (w 0x1c402683550042 0x24f2010c1cf0346 0x21741d183e1018a 0x2444459810f01a2) (w 0x16040a2804d0042 0x1c402481cf005a 0x2ea402183550346 0x1b7443640218012)) (q (w 0x43c05b8549058e 0x3ec44b988bd0002 0x2ea40d18071039e 0x352a010c0210012) (w 0x5b2016c8430192 0xfe42378191200e 0x1360b580c502fe 0x12b407c866915c1)))) (q (q (q (w 0x1c34398816d1342 0xb340328079012e 0x68c06480710116 0x23a4064804d008a) (w 0x4c4196802d02a6 0x73c1cb83b70242 0x10c0d1800900e2 0x3244bf404d8042)) (q (w 0x1e64a288f70d56 0x36a2090c4711155 0xf840628c530192 0x484087832d0216) (w 0x42e0d180710d56 0xf841638a3110b9 0x5ac062817f0586 0x162a098c32d021e))) (q (q (w 0x4bc3bd839f03f6 0x5f47568a3d1f82 0x251c098893d0746 0x23a4087832d0192) (w 0x160408589111166 0x8403c8049009a 0x73c00480710086 0x3244dc404d8346)) (q (w 0x154c0fe81788217 0xcb405b810b1962 0x1aac0168121021e 0x10c010807902a6) (w 0x68c0e7800900e2 0x6f4474402d809a 0x86010804d005a 0x28cc38685bf14c1)))))) (q (q (q (q (q (w 0x244c2c0884d168e 0x150c062894d07d2 0x3441eb84e907c2 0x24dc36d86b90d56) (w 0x255445a810f065a 0x1c402481cf0042 0xc1a010c1a30012 0x10e02b802d8716)) (q (w 0x20dc47b817907fd 0x7dc0f581d10312 0x38c81c404d8042 0x19a42ed808d0222) (w 0x1dec3dc8ae10d2a 0x160480680d9147a 0x15e1968d5b1432 0x66203cc2510d09))) (q (q (w 0xf847e988e90cda 0x2443be875d0192 0x5ac02f8131018a 0x1e42c0805703ee) (w 0xf4026810f065a 0x77c0e7800900e2 0x1dc202fc1a30042 0x46442e827902ce)) (q (w 0x7dc08780c918a6 0x31c0bc8828811b 0xf40e880630d56 0x77c03c81eb0012) (w 0x2392031c1a30042 0x18c064808d00be 0xcb402b80790b02 0x1c401e81cf009a)))) (q (q (q (w 0x7dc0ef81a30012 0x6f44dc40098042 0x840fb8009007b 0x116422b82528013) (w 0x11ac0d88ffd02de 0x6042c0811b02e2 0x4e43428a1b04f2 0x1aac4ab81ad0192)) (q (w 0x7440d18afb0d72 0x1b6c0108009126e 0x86445940098012 0x4a40358d4a8043) (w 0xec0308cb10af6 0x1bc01d8ee10042 0x28e41eb404d8012 0x2f0c48883e9027a))) (q (q (w 0xec09482191a96 0x3b8418585790af6 0xec037804d001e 0x77442d400f8012) (w 0x31c026c6ab11f2 0xec2bd800f00c2 0x86406340578012 0x74c35b882880bf)) (q (w 0x8646a58a192046 0x15c02f857b0076 0xec4b98009001e 0x8e401c40098012) (w 0x265c0b487f9071e 0x2ea43b8848f0376 0x200440981f90f0e 0x73c78187ef0346))))) (q (q (q (q (w 0x8e40ff400f8012 0xc4433480b08073 0x281c1b482c70362 0x1fdc562814d02d2) (w 0x1ae43fc838f0072 0x1fec4098807001e 0x73c4018f030fde 0x3e004831b0012)) (q (w 0x160c0078087076d 0x1fec0d188050256 0xc6a007c0090fe2 0x2400780398076) (w 0x1fe43a38bf2801f 0x747ed4057808a 0x200c18c8009001e 0x414022401d8012))) (q (q (w 0x16040b580911fb6 0x17e00e8009001e 0x268c3a2847517dd 0x544407861707c6) (w 0x73c02f880b07d2 0x20140d188011026 0x1ffc3fd857b0256 0x1fdc00788030b02)) (q (w 0x17e00e8ac50012 0x3c402780570f09 0x74562805f102a 0x15ec402812b1006) (w 0x240e787fb001e 0x3c0648fda801f 0x2418d80090346 0x752004c00904ee)))) (q (q (q (w 0x1c40db858305aa 0x2b441c6803b0012 0x1d84413400f8346 0x338c1908173064e) (w 0x15e416a8927094a 0x2b440388009039e 0x2200ec1a3126a 0x144413404f8032)) (q (w 0x249c2c18f0305aa 0x240e7892500de 0x68c5688071036e 0x79c00785a680af) (w 0x86c2c182d5003a 0xc84761806f036e 0x2b4425280570206 0x239c0d180710012))) (q (q (w 0xe54626400f8346 0x760d18115060a 0x3ec17c88111769 0x15e0d1821f0576) (w 0x7d47a28e03094d 0x17e00481a30ea2 0x3aa031c1b70421 0x144027406b8346)) (q (w 0x18e03180ab019a 0x2b2c2678f0b0d3d 0x12b45de816903ae 0x73c0d1801905b2) (w 0x3132037c00901f6 0xb642c9859b01ea 0x1bc0558019006a 0x1e600780090346)))))))) (q (q (q (q (q (q (q (w 0x68c0bd838d1fa1 0xe2c564408d8012 0x1743b088290006 0x23a449b88b3128e) (w 0x7c072826310e6 0x73c00c8355011a 0xd340d1836b001e 0xe004806300f2)) (q (w 0x149c5f18073017d 0xd403685930b36 0xdac00180ab009e 0xe00481a300f2) (w 0x3e02283e90369 0xd603d823d0625 0xba414b816d1605 0x3bdc0f8404f84b6))) (q (q (w 0xb6415485a7176e 0x357a02ec1a308d6 0x18e02480031b06 0x338c355801d1269) (w 0x2b444928057094a 0x7600481a300e2 0x15e00480a3003d 0x1d1c1d7829f0765)) (q (w 0x3c342c583270f0a 0x5ec0ad89f50a92 0x1b600481cf0346 0x24025816b0db5) (w 0x68c0bd810c8097 0x37c02240738012 0x1b406e40798012 0x3b203dc6ab01c2)))) (q (q (q (w 0x2f42bd807b0096 0x17c039820e8097 0x2f42bd804b069a 0x24da025c06300ae) (w 0x7644fc406d80da 0xebc3dd829f119e 0xc9c04287850e8e 0x1d4402f8d0308ea)) (q (w 0x7649b801d0012 0x20a446784a51651 0x1bdc1b7837b06e6 0x25044f187850e8e) (w 0x73c0368947003a 0x762bd89371efa 0x23a400e8079003d 0x18c02b80bd0096))) (q (q (w 0x160a00ec0030012 0x12e0d180030136 0x3c3402bc1e30031 0x240d1817b02b6) (w 0x1ac0d3836a80bf 0x2400f80090346 0x248c0a8897880c7 0x1aac49a8da912d6)) (q (w 0x18e0e781a300c6 0xdac00c808305bd 0x1b600481a300d6 0x30c3858ef100ed) (w 0x12944a090a9064e 0x7c00c806d02c2 0x3df449e894707d2 0x73c0d18063124a))))) (q (q (q (q (w 0xc02f8cb10012 0x68c035836b003a 0x18e025857b0012 0x5ec0ad805700e9) (w 0x24dc07681a30012 0x12c2bd806300af 0x240d1806b06d6 0x8642c1404b803a)) (q (w 0x3c32031c1a31096 0x68c00c830903c6 0x62035c00901f6 0x21743b8801f0166) (w 0x24f445983e90652 0x32c410686ab1efa 0x15ec0d1807100d6 0xc00e804b00c6))) (q (q (w 0x1ac4ab406d8012 0x15ec03689370d56 0x1b6001804b00c6 0x42a400f8b871f81) (w 0x43c052817d08ea 0x3df449e88b307d2 0x17c658820d0d56 0x18c2bd8071039e)) (q (w 0xdac001801d0096 0x15c00481a300da 0x18c2bd806d06d6 0x68c025801d0006) (w 0x17c035836a803b 0x15e47bd86ab10b6 0xc00e85810346 0x5ec1ce8fd08007)))) (q (q (q (w 0xa00ec0090346 0x1ac107404b80b6 0x15e001804b018e 0x118c1a6801d041d) (w 0x31c08c804b00ae 0x15ec026401d8006 0xc063801d0076 0x7606480188007)) (q (w 0x12e355815310b5 0x13649b80e51099 0x760d1801d0011 0x1bc7f080ff0031) (w 0x68c038804b1096 0xc00e800900c2 0x68c038801d009a 0x5a00ec00300c2))) (q (q (w 0x7c00c80a301be 0x18400480178b02 0x2f2025c01d0006 0x2e1c10182bd164a) (w 0x5f423a90a91f82 0x22cc1f4810f16e2 0x2f0c35589371222 0x7c00c80c9041a)) (q (w 0x73c00e85810096 0xc03080710012 0x12e0a5801d8346 0x8645e1800f1221) (w 0x12c01080630032 0x7401d857b0af2 0x1840388009039e 0x427a007c1a30006)))))) (q (q (q (q (q (w 0x24096811305c2 0x7600781d10006 0x861a384030775 0xc00e8061002d) (w 0x304c010401d8012 0x240d183bd07de 0x8600781d10006 0xc0228061024d)) (q (w 0x68c010836b003a 0x6200ec009003e 0xc00481d10202 0x3f2c00c4021801e) (w 0x76c010836b1f82 0xec2bd857900c6 0x18400781d1003a 0xe00481a30006))) (q (q (w 0x205402f806b1c39 0xe400188030d56 0xabc05440038006 0x33fc707840e8013) (w 0x760c18036801f 0x3a010c34309bd 0x11b4326400f84be 0x96c5c582990516)) (q (w 0xabc10b4037855e 0x2c941ae83608073 0x12e0d182b102c6 0x31ec10480130019) (w 0x17ca006c00302aa 0x2fec0d78c55046e 0x18411a899d0726 0x4e00180450566)))) (q (q (q (w 0x9f4558834b206d 0x1845fd81ab04e2 0x13600180450566 0xc123833b1069) (w 0xd2407d8e7280af 0x7bc46f405b8006 0x11b4520405f9152 0x263a031c7510bca)) (q (w 0x56408b81ef06ae 0xffc04380d31fbe 0x68c56880af007e 0x2d4119406b872e) (w 0x13142978b9d1612 0xd2017c16b005e 0x3c1b540358e72 0x35a007c1a302d6))) (q (q (w 0xc4c2c784070046 0x63c50584eb1966 0x1d1409f855702ee 0xddc127898f0e7e) (w 0x28aa011c32b06e6 0x1dc43c28cb30a76 0x37e408b8143006a 0x231c46988df07ea)) (q (w 0x11402488d11152 0x84435c81a315a2 0x101c263815e8093 0x13ac659858f1456) (w 0x8c01a87710f0a 0x233c4a284530656 0x24e449b88b31e92 0x11402488e910e6))))) (q (q (q (q (w 0x1ac0c981a315a2 0x18c1b540238422 0x3ba01ac1a300b6 0x640114049855a) (w 0x1c0a00acd5b002a 0xbc62a830f0726 0x8d400182b3133a 0x4d408f80408047)) (q (w 0x1140118a1904b2 0x2d5a011c015072e 0x231441c897f1f8e 0x1060d18ad10d5a) (w 0x251c5a389bb06e1 0x1044598829128a 0xfc03081a315a2 0x694004805f013a))) (q (q (w 0x68c04f82b30356 0x540308003008a 0x3c0de40098046 0x1141cb80230012) (w 0x8241b54009802a 0x2c940dc81aa801f 0x74400682b102c6 0xc3a006c0450346)) (q (w 0x4c5fd8ab10bfe 0xc02282b3133a 0x30e415c401380c2 0x135c06a802b0176) (w 0x17f42ff80fd087e 0x84c1dc8447192a 0xe4c08f8bcf080a 0x68c12c813518be)))) (q (q (q (w 0xd146308061008a 0xe5c0098a190006 0x4e00a800d0012 0x5400680090099) (w 0x84c02540098026 0x19c24287df007a 0x1ae47a484531282 0x2b441d38003008a)) (q (w 0x17c01f8009001a 0x2bec0d1801500c2 0x1140d18013001e 0x68c12880150006) (w 0x31840074009802a 0x22006c0030346 0x2044ec40098032 0x3e50c80090b02))) (q (q (w 0xc3c08f84050da9 0xa4c1e983fc8027 0x5ac03f801301ee 0x276402b82350346) (w 0x3c0048581008a 0x3c0ca89d8801f 0x3e0048581008a 0x560018123038d)) (q (w 0xf6c2b784d10805 0x286408f8be11aca 0xe6c6b24023801e 0x27640118a19023e) (w 0x2764396823a8047 0x3c00480451432 0x26fc5a440238046 0x34c2ee83e90d2a))))))) (q (q (q (q (q (q (w 0xffc806903920ce 0x4c50c402ba0ba 0x1604568802b0b42 0x9401181a3001e) (w 0x1e4a009c009002a 0x18245a4842706fa 0x97c30f83e90b42 0x276481c9067019e)) (q (w 0x2b4402283ff201a 0x3c00485810346 0x2405e8afb0046 0x2862007ca190026) (w 0x3c004820118be 0x293450c40138006 0x3c1008013017a 0x640048003008a))) (q (q (w 0x47404982288013 0x8e40f98011084a 0x91c02b821b094a 0x2007c0030346) (w 0x241cb846b005e 0xdc10a4001808a 0xe5c00480450002 0x3c08281068003)) (q (w 0x460228009072e 0x3744009c21d15a9 0xc1c0a08f11114a 0x1d5c63880c10532) (w 0xd3c10a825b071a 0xe5c00781050346 0x25cc00180450012 0x3c00081050022)))) (q (q (q (w 0x60228009072e 0x240bf846b0141 0xdac1c58b8a802b 0x68c0228009002a) (w 0x272423940198002 0x9242eb883d0bea 0x1ddc1b383f9012e 0x8e0078105070e)) (q (w 0xe2c015c75706cd 0x8c0d1836b04b6 0xe5c00080190047 0x522000c009008a) (w 0x96c0f68231030e 0x541bc81a306d6 0x400cc009008a 0xbe021817e8003))) (q (q (w 0xa6c009c08f0025 0x17341b78a73053e 0x154c005813b01e6 0x9c2808c4d0d3e) (w 0x114407d834900aa 0x240d182d902fe 0xe5c01a80af0112 0x2e00180450002)) (q (w 0x4540bd80cb01cd 0x338c03e8364806b 0x1a8c34e832702de 0x2bda01bc25b0112) (w 0x37340c580db0026 0x5bc6718e0706ca 0x1d1c28883270d3e 0xdc280858b0f0a))))) (q (q (q (q (w 0x2bc044804f0b9a 0x68c1b5825b0eae 0x2c01a8553072e 0x240008003008a) (w 0x420c13084228027 0xde00181a30282 0x1201ec33f0291 0x11c01b814f0d36)) (q (w 0x96c01e8141043a 0x24001804506d6 0x58c78840378346 0x1d5c00986cd006e) (w 0xe5c005836b04b6 0x2402280210346 0x8400b80010006 0xc00480450002))) (q (q (w 0x7462684508017 0x4e00181a305b2 0xe2c12d802b072d 0x2c009836b008a) (w 0x60400081a30012 0x4c1b5838b060e 0x1140d180010016 0x81c04540018012)) (q (w 0x3e407480270316 0x11ac2d38d89176e 0x2e001823502fe 0x86c05389ef0b4d) (w 0x62a00bc25b0346 0x10ac00d82831c42 0xdac12d80170116 0x1141cb800b0346)))) (q (q (q (w 0x76000800b8012 0x3a641818c4d03d1 0xa741b280f9045a 0x61c0e581c9038a) (w 0x1ecc5db82691b12 0x68c0bf846b0b4e 0x61c11640218006 0x86c2528cd90742)) (q (w 0x136a013c0030346 0x714627829d0052 0x6c0c381cb0392 0x96c013834f0856) (w 0xde400181a306d6 0x11400e801b8042 0x248a00ec0010012 0x2f0c7e086ab015a))) (q (q (w 0xa7c15681cd0876 0x9c01a80250856 0x96c005858106f2 0x68c00e805d06d6) (w 0x760008009008a 0x5fc23583871125 0x228c0c288b2804b 0x2ec369823d1962)) (q (w 0xe471085a702de 0x741c58365058e 0x5c038825b0132 0x68c02280090002) (w 0x67c0cd822e804f 0xe2c0018ca30dae 0x8c405d803312e6 0xc1c1a78027012a)))))) (q (q (q (q (q (w 0xe2c710815d06ca 0x10ac143829f063e 0xdac12d8397002e 0x400e80250346) (w 0x9e00180450012 0x3f042428bdf1961 0xa7c18f815d1f1a 0x17c41938035055a)) (q (w 0x1a742ed80391c42 0x10ac7628431024a 0x5bc1cb85a7002e 0xdac12d838b06ca) (w 0x400e80250346 0x9c0048003008a 0xa404a801e8053 0x9e0228009004e))) (q (q (w 0xa60d1802d06d5 0x94013802b8302 0x240228001003a 0xd401889928003) (w 0x23ac12d851114b2 0x40228009001e 0x262c39f8015042a 0x249c41581b3155e)) (q (w 0x22d442689370346 0x1140048397001e 0x27740ce40158002 0x8c111829f056a) (w 0x4c1b3816914b2 0x45c4758387005e 0x241cb800f116a 0x21340d18927008a)))) (q (q (q (w 0x1d5a007c0150002 0xa47188f7504b6 0x40048045001e 0x2c007c015072e) (w 0x45c5218b46802b 0x22d4084823d058e 0x5c2158f0106ca 0x5a47ba825b0716)) (q (w 0x21341cb80291c62 0x2401281a3124e 0x40078015008a 0x3b200ac019001f) (w 0x449b801b006a 0x11400480150042 0x54010802b001e 0x60048045001e))) (q (q (w 0x1141bf899d0021 0xdac00080090006 0x2400080450a9e 0x4006800b0346) (w 0x116c1b5400b808a 0x42a7800b0402 0xc02281a30012 0x2004c1290003)) (q (w 0x334028400b8296 0xe41b5400f8002 0x14c7c640118346 0x1c3458580110886) (w 0x25cc04a80650b42 0x1a40d180710076 0x40558025001e 0x33da008c00b0012))))) (q (q (q (w 0x1640cf80b907a2 0xa42b08565003e 0x9400885310b3e 0xc105803b000e) (w 0x2c00480010156 0x153c1cc4011808a 0x4001857b001a 0x24008800d808a)) (q (w 0x46000857b0136 0xec2b086890809 0x4dc00240158002 0x23e2002c0150b3e) (w 0xafc7e086ab03c2 0x44000857b0076 0x54024836a802b 0x2ac012800f0346))) (q (q (w 0x3e00580090002 0x9400785a70009 0x440e8803b000e 0x2c00480010156) (w 0x7940224005808a 0x27c40d1836b1d8a 0x2ac0048013063e 0x14298859f0af2)) (q (w 0x440e880070006 0x352c002801f0002 0x6000857b0076 0x800d0011) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h59 h61 h84 h95 h97 h109 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088310 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,Z809,(R Z1796 u97 97),Z2736⟩,⟨⟨(R Z323 u23 23),Z4012,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1109 82),Z2021,Z3007⟩,⟨⟨(R Z510 u66 66),Z4085,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1329 82),Z2223,Z3439⟩,⟨Z647,Z1528,(R u127 (R u111 Z2428 111) 127),Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3946,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z2789⟩,⟨⟨Z352,(R Z4030 u23 23),Z352,Z352⟩,Z1197,Z2056,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z543,Z4112,Z543,Z543⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3498⟩,⟨Z706,Z1548,Z2488,Z3823⟩⟩,⟨⟨⟨Z185,Z3965,Z185,Z185⟩,(R Z938 u23 23),(R u34 Z1916 34),Z2897⟩,⟨⟨Z400,Z4047,Z400,Z400⟩,(R Z1231 u84 84),(R (R Z2116 u97 97) u109 109),(R u61 Z3185 61)⟩,⟨⟨Z564,(R Z4129 u109 109),Z564,Z564⟩,Z1427,(R u61 Z2293 61),Z3616⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3983,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,(R u98 Z2163 98),Z3321⟩,⟨⟨Z614,Z4150,Z614,Z614⟩,Z1481,Z2368,Z3686⟩,⟨Z785,Z1746,Z2655,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3933,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z332,(R Z4017 u23 23),Z332,Z332⟩,(R u82 Z1119 82),Z2040,Z3017⟩,⟨⟨Z518,Z4095,Z518,Z518⟩,Z1337,Z2230,Z3458⟩,⟨Z658,Z1533,(R (R Z2456 u47 47) u64 64),Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3951 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z862 65) 82),Z1854,Z2799⟩,⟨⟨Z382,Z4034,Z382,Z382⟩,(R Z1205 u23 23),Z2060,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,Z1400,Z2262,Z3553⟩,⟨Z717,(R (R Z1628 u31 31) u64 64),(R Z2538 u97 97),Z3830⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3970,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z962,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1247,(R u34 Z2131 34),Z3220⟩,⟨⟨Z592,Z4133,Z592,Z592⟩,Z1436,Z2329,Z3620⟩,⟨(R u111 Z763 111),(R u34 Z1714 34),(R (R Z2620 u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨Z275,Z3988,Z275,Z275⟩,Z1064,(R u111 Z1986 111),Z2965⟩,⟨⟨(R u65 Z450 65),(R Z4069 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R (R Z1497 u95 95) u125 125),Z2374,Z3716⟩,⟨Z789,Z1763,Z2681,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3937,(R u65 Z29 65),(R u65 Z29 65)⟩,Z819,(R u98 Z1826 98),Z2767⟩,⟨⟨Z340,(R Z4022 u23 23),Z340,Z340⟩,Z1156,Z2045,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z524,(R Z4104 u109 109),Z524,Z524⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3465⟩,⟨(R Z670 u109 109),Z1538,(R Z2461 u64 64),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),Z1881,Z2805⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,Z1216,Z2068,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,Z1410,Z2268,Z3572⟩,⟨Z721,Z1643,(R u34 (R u18 Z2560 18) 34),Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3975,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z967 u84 84),(R u98 Z1943 98),Z2912⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1264,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z598,Z4137,Z598,Z598⟩,(R Z1444 u84 84),Z2333,Z3641⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2636,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z288,Z3996,Z288,Z288⟩,Z1072,(R u111 Z1999 111),Z2992⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,(R u18 Z1306 18),Z2198,Z3337⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,Z1503,(R Z2378 u109 109),Z3724⟩,⟨Z793,Z1778,(R Z2696 u84 84),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3942,(R u1 Z89 1),(R u1 Z89 1)⟩,Z823,(R u98 Z1836 98),Z2782⟩,⟨⟨Z346,(R Z4026 u23 23),Z346,Z346⟩,(R (R Z1179 u95 95) u119 119),Z2052,Z3112⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,Z1370,Z2253,Z3491⟩,⟨Z694,Z1542,(R u111 Z2466 111),Z3810⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,(R u82 Z914 82),(R (R Z1903 u97 97) u109 109),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z395,Z4043,Z395,Z395⟩,Z1223,Z2093,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z560,(R Z4125 u109 109),Z560,Z560⟩,Z1421,(R u61 Z2282 61),Z3579⟩,⟨(R Z746 u47 47),(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3979,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z985 18),(R u98 Z1950 98),Z2947⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1271,(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨⟨Z608,Z4143,Z608,Z608⟩,(R u61 Z1457 61),Z2344,Z3670⟩,⟨Z781,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3904⟩⟩,⟨⟨⟨Z300,Z4005,Z300,Z300⟩,(R u18 Z1094 18),Z2014,Z2998⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,(R u82 Z1322 82),(R u111 Z2207 111),Z3395⟩,⟨⟨Z634,Z4164,Z634,Z634⟩,Z1514,(R u127 (R u111 Z2416 111) 127),Z3756⟩,⟨Z797,Z1791,(R u61 Z2705 61),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3930 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,Z811,(R Z1798 u97 97),Z2745⟩,⟨⟨Z328,Z4014,Z328,Z328⟩,(R u82 Z1113 82),Z2026,Z3013⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R u82 Z1331 82),Z2226,Z3445⟩,⟨Z650,Z1529,(R u111 (R Z2430 u109 109) 111),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2793⟩,⟨⟨Z353,(R Z4031 u23 23),Z353,Z353⟩,Z1198,Z2057,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z544,Z4113,Z544,Z544⟩,(R (R Z1392 u95 95) u123 123),Z2258,Z3500⟩,⟨Z710,Z1551,Z2513,Z3826⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3966,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R Z940 u23 23),(R u34 Z1917 34),Z2898⟩,⟨⟨Z401,Z4048,Z401,Z401⟩,(R Z1233 u84 84),Z2117,(R u61 Z3187 61)⟩,⟨⟨Z565,(R Z4130 u109 109),Z565,Z565⟩,Z1430,(R u61 Z2295 61),Z3617⟩,⟨Z752,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3984,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,(R (R Z1982 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2166,Z3323⟩,⟨⟨Z615,Z4152,Z615,Z615⟩,Z1490,Z2369,Z3688⟩,⟨Z786,Z1751,Z2670,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R u34 Z1811 34),(R Z2751 u125 125)⟩,⟨⟨Z333,(R Z4018 u23 23),Z333,Z333⟩,(R u82 Z1120 82),Z2041,Z3071⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,Z1341,Z2231,Z3460⟩,⟨(R Z666 u109 109),Z1534,(R (R Z2458 u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z864 65) 82),Z1866,Z2801⟩,⟨⟨Z383,Z4035,Z383,Z383⟩,Z1210,Z2063,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,Z1401,Z2265,Z3559⟩,⟨Z718,(R (R Z1629 u31 31) u64 64),(R Z2539 u97 97),Z3831⟩⟩,⟨⟨⟨Z194,(R Z3971 u109 109),Z194,Z194⟩,Z963,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,Z1248,(R u34 Z2135 34),Z3221⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,Z1439,Z2330,Z3632⟩,⟨(R u111 Z765 111),(R u34 Z1715 34),Z2623,Z3896⟩⟩,⟨⟨⟨Z276,Z3989,Z276,Z276⟩,Z1065,Z1988,Z2977⟩,⟨⟨(R u65 Z452 65),Z4070,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨⟨Z619,Z4157,Z619,Z619⟩,(R Z1498 u125 125),Z2375,Z3719⟩,⟨Z790,Z1765,Z2690,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z820,(R u98 Z1827 98),Z2768⟩,⟨⟨Z342,(R Z4023 u23 23),Z342,Z342⟩,Z1158,Z2046,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3467⟩,⟨Z671,Z1539,(R u111 Z2462 111),Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),Z1888,Z2859⟩,⟨⟨Z391,(R Z4040 u109 109),Z391,Z391⟩,Z1217,Z2076,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,Z1412,Z2269,Z3575⟩,⟨Z722,Z1644,(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3976,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z971 18),(R u98 Z1944 98),(R u61 Z2919 61)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,(R Z1446 u84 84),Z2339,Z3644⟩,⟨Z778,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨Z293,(R Z3997 u109 109),Z293,Z293⟩,Z1074,(R Z2007 u119 119),Z2994⟩,⟨⟨Z488,Z4075,Z488,Z488⟩,(R u18 Z1308 18),Z2200,Z3339⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,Z1504,(R Z2379 u109 109),Z3729⟩,⟨Z794,Z1780,(R Z2697 u84 84),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3943 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,Z825,(R u98 Z1837 98),Z2783⟩,⟨⟨Z348,(R Z4027 u23 23),Z348,Z348⟩,(R (R Z1180 u95 95) u119 119),Z2053,Z3113⟩,⟨⟨Z539,Z4109,Z539,Z539⟩,Z1375,Z2254,Z3493⟩,⟨Z701,Z1545,(R u111 Z2468 111),Z3813⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R Z1904 u97 97) u109 109),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z396,Z4044,Z396,Z396⟩,Z1224,Z2100,Z3177⟩,⟨⟨Z561,(R Z4126 u109 109),Z561,Z561⟩,Z1423,Z2283,Z3602⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3980,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1051,Z1955,Z2948⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,(R u98 Z2158 98),Z3317⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,(R u61 Z1466 61),Z2345,Z3680⟩,⟨Z782,(R u98 Z1740 98),Z2647,Z3906⟩⟩,⟨⟨⟨Z309,Z4007,Z309,Z309⟩,(R u82 Z1103 82),Z2016,Z3001⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,(R u82 Z1323 82),(R u111 Z2209 111),Z3432⟩,⟨⟨Z643,Z4165,Z643,Z643⟩,Z1516,(R u127 (R u111 Z2418 111) 127),Z3758⟩,⟨Z804,Z1792,(R u61 Z2708 61),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3931,(R u1 Z14 1),(R u1 Z14 1)⟩,Z813,Z1799,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z329,Z4015,Z329,Z329⟩,(R u82 Z1114 82),Z2031,Z3015⟩,⟨⟨Z513,Z4091,Z513,Z513⟩,(R u82 Z1332 82),Z2228,Z3449⟩,⟨Z652,Z1530,Z2435,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z840 1) 18),Z1850,Z2794⟩,⟨⟨Z358,(R Z4032 u23 23),Z358,Z358⟩,Z1200,Z2058,(R Z3123 u128 128)⟩,⟨⟨Z545,(R Z4114 u109 109),Z545,Z545⟩,(R (R Z1393 u95 95) u123 123),Z2259,Z3506⟩,⟨Z713,Z1552,Z2525,Z3828⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3967,(R Z189 u66 66),(R Z189 u66 66)⟩,Z960,(R u34 Z1922 34),Z2901⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,(R Z1234 u84 84),(R u34 Z2119 34),Z3194⟩,⟨⟨Z588,(R Z4131 u109 109),Z588,Z588⟩,Z1432,(R u61 Z2296 61),Z3618⟩,⟨(R u111 Z754 111),(R u34 (R u1 Z1668 1) 34),(R Z2618 u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3985,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,(R (R Z1983 u47 47) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,Z2170,Z3324⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,(R (R Z1495 u95 95) u125 125),Z2370,Z3691⟩,⟨Z787,Z1752,Z2678,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,(R u34 Z1812 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z334,(R Z4019 u23 23),Z334,Z334⟩,(R u82 Z1121 82),Z2043,Z3091⟩,⟨⟨Z521,Z4101,Z521,Z521⟩,Z1349,Z2233,Z3463⟩,⟨(R Z667 u109 109),Z1535,(R (R Z2459 u47 47) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z866 65) 82),Z1867,Z2802⟩,⟨⟨Z384,Z4036,Z384,Z384⟩,Z1211,Z2064,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,Z1404,Z2266,Z3560⟩,⟨Z719,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3972,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z964 u84 84),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1260,(R u34 Z2137 34),Z3222⟩,⟨⟨Z594,Z4135,Z594,Z594⟩,(R Z1441 u84 84),Z2331,Z3635⟩,⟨(R u111 Z768 111),(R u34 Z1716 34),Z2624,Z3897⟩⟩,⟨⟨⟨Z281,Z3991,Z281,Z281⟩,Z1069,(R u111 Z1993 111),Z2978⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨⟨Z620,Z4158,Z620,Z620⟩,(R (R Z1499 u95 95) u125 125),(R Z2376 u109 109),Z3721⟩,⟨Z791,Z1766,Z2694,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3939,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z821,(R u98 Z1828 98),Z2778⟩,⟨⟨Z343,(R (R Z4024 u23 23) u109 109),Z343,Z343⟩,Z1161,Z2047,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,(R (R Z1367 u31 31) u59 59),Z2249,Z3488⟩,⟨Z677,Z1540,(R u111 Z2463 111),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z910 82),Z1894,Z2875⟩,⟨⟨Z392,Z4041,Z392,Z392⟩,Z1218,Z2077,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1413,Z2271,Z3577⟩,⟨Z723,Z1646,(R u98 (R u82 Z2577 82) 98),Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3977,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z981 18),(R u98 Z1948 98),Z2922⟩,⟨⟨(R u1 Z423 1),Z4058,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z603,Z4139,Z603,Z603⟩,Z1447,Z2342,Z3652⟩,⟨Z779,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3998 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1087 18),Z2011,Z2995⟩,⟨⟨Z491,Z4076,Z491,Z491⟩,(R u82 Z1316 82),(R u111 Z2201 111),Z3341⟩,⟨⟨Z630,Z4162,Z630,Z630⟩,Z1510,(R Z2380 u109 109),Z3733⟩,⟨Z795,Z1781,(R Z2699 u84 84),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,Z827,(R u98 Z1838 98),Z2787⟩,⟨⟨Z350,(R Z4028 u23 23),Z350,Z350⟩,(R (R Z1181 u95 95) u119 119),Z2054,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,Z1381,Z2255,Z3495⟩,⟨Z702,Z1546,(R u111 Z2470 111),Z3816⟩⟩,⟨⟨⟨Z172,(R Z3963 u23 23),Z172,Z172⟩,Z917,Z1905,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z398,Z4045,Z398,Z398⟩,Z1228,Z2106,(R u61 Z3183 61)⟩,⟨⟨Z562,(R Z4127 u109 109),Z562,Z562⟩,Z1424,(R u61 Z2284 61),Z3613⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2594,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3981 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1052,Z1958,Z2958⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R u98 Z2160 98),Z3318⟩,⟨⟨Z612,Z4146,Z612,Z612⟩,Z1478,Z2354,Z3683⟩,⟨Z783,(R u98 Z1742 98),Z2652,Z3907⟩⟩,⟨⟨⟨Z315,Z4008,Z315,Z315⟩,(R u82 Z1107 82),Z2019,Z3003⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,(R u82 Z1325 82),(R u111 Z2214 111),Z3434⟩,⟨⟨Z645,Z4166,Z645,Z645⟩,Z1525,(R u127 (R u111 Z2425 111) 127),Z3760⟩,⟨Z806,(R Z1794 u97 97),Z2732,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3932,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,(R u82 Z1115 82),Z2033,Z3016⟩,⟨⟨Z517,Z4093,Z517,Z517⟩,(R u82 Z1334 82),Z2229,Z3451⟩,⟨Z656,Z1532,Z2448,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z859 65) 82),Z1852,Z2795⟩,⟨⟨Z378,(R Z4033 u23 23),Z378,Z378⟩,Z1202,Z2059,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z546,Z4115,Z546,Z546⟩,Z1394,Z2261,Z3547⟩,⟨Z715,Z1606,(R Z2537 u97 97),Z3829⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3969,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z961,(R u98 Z1932 98),Z2904⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,Z1235,(R u34 Z2122 34),Z3196⟩,⟨⟨Z590,(R Z4132 u109 109),Z590,Z590⟩,Z1433,(R Z2298 u47 47),Z3619⟩,⟨(R u111 Z757 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨Z244,Z3986,Z244,Z244⟩,Z1063,(R (R Z1984 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨⟨Z617,Z4154,Z617,Z617⟩,(R (R Z1496 u95 95) u125 125),Z2371,Z3706⟩,⟨Z788,Z1754,Z2679,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3936,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,Z1824,Z2753⟩,⟨⟨Z336,(R Z4020 u23 23),Z336,Z336⟩,Z1126,Z2044,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3464⟩,⟨(R Z668 u109 109),Z1536,(R (R Z2460 u47 47) u64 64),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R Z900 u2 2) 18),Z1877,Z2804⟩,⟨⟨Z385,Z4038,Z385,Z385⟩,Z1212,Z2065,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z554,Z4120,Z554,Z554⟩,Z1407,Z2267,Z3561⟩,⟨Z720,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3974,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z966 u84 84),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4055 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,(R u98 Z2145 98),Z3223⟩,⟨⟨Z597,Z4136,Z597,Z597⟩,(R Z1442 u84 84),Z2332,Z3639⟩,⟨(R Z771 u95 95),(R u34 Z1723 34),Z2630,Z3899⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,Z1070,(R u111 Z1995 111),Z2990⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R u18 Z1303 18),(R u111 Z2197 111),Z3335⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1500,(R Z2377 u109 109),Z3722⟩,⟨Z792,Z1770,(R Z2695 u84 84),Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3940,Z88,Z88⟩,Z822,(R u98 Z1829 98),Z2781⟩,⟨⟨Z345,(R Z4025 u23 23),Z345,Z345⟩,(R (R Z1177 u95 95) u119 119),Z2051,Z3111⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1369,Z2252,Z3489⟩,⟨Z681,Z1541,(R u111 Z2465 111),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z912 82),(R (R Z1900 u97 97) u109 109),Z2878⟩,⟨⟨Z393,Z4042,Z393,Z393⟩,Z1222,Z2089,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z559,(R Z4124 u109 109),Z559,Z559⟩,Z1414,Z2275,Z3578⟩,⟨Z724,Z1649,(R u98 (R u82 Z2583 82) 98),Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3978,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z983 18),(R u98 Z1949 98),Z2946⟩,⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1268,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,(R u61 Z1454 61),Z2343,Z3661⟩,⟨Z780,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4000,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),Z2013,Z2997⟩,⟨⟨Z495,Z4077,Z495,Z495⟩,(R u82 Z1319 82),(R u111 Z2203 111),Z3385⟩,⟨⟨Z632,Z4163,Z632,Z632⟩,Z1512,(R u127 (R u111 Z2414 111) 127),Z3745⟩,⟨Z796,Z1782,Z2700,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,Z828,(R u98 Z1839 98),Z2788⟩,⟨⟨Z351,(R Z4029 u23 23),Z351,Z351⟩,Z1182,Z2055,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z542,Z4111,Z542,Z542⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3496⟩,⟨Z704,Z1547,(R Z2487 u128 128),Z3817⟩⟩,⟨⟨⟨Z176,Z3964,Z176,Z176⟩,Z937,(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z399,Z4046,Z399,Z399⟩,(R Z1230 u84 84),(R (R Z2112 u97 97) u109 109),(R u61 Z3184 61)⟩,⟨⟨Z563,(R Z4128 u109 109),Z563,Z563⟩,Z1426,(R u61 Z2286 61),Z3614⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),Z2604,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3982 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1053,Z1971,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,(R u98 Z2161 98),Z3319⟩,⟨⟨Z613,Z4148,Z613,Z613⟩,Z1479,Z2367,Z3684⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2653,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z318,Z4010,Z318,Z318⟩,(R u82 Z1108 82),Z2020,Z3004⟩,⟨⟨(R Z509 u66 66),(R Z4083 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1328 82),(R Z2220 u123 123),Z3437⟩,⟨⟨Z646,Z4167,Z646,Z646⟩,Z1527,(R u127 (R u111 Z2427 111) 127),Z3761⟩,⟨Z808,(R Z1795 u97 97),Z2733,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
