import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 68723570860061) (lf 1908965) (lf 3375485)) (node (lf 1204243) (lf 1663051) (lf 16175194347) (lf 11677417518)) (node (lf 1400995) (lf 8855446076609772716176) (lf 16577650871) (lf 1400995)) (node (lf 1071953480082833550) (lf 121510733439179) (lf 3195205) (lf 1071953480082833550))) (node (node (lf 13355901063) (lf 1581121) (lf 66527500755017) (lf 15369109520)) (node (lf 47830433718279) (lf 7315628109) (lf 132507192074449) (lf 14362001466)) (node (lf 127005875314855) (lf 1089988771796639890) (lf 2072701) (lf 127005875314855)) (node (lf 132504104607913) (lf 68725987057741) (lf 3424599) (lf 132504104607913))) (node (node (lf 11476885643) (lf 1745101) (lf 1630362445917470794) (lf 10469457948)) (node (lf 1286173) (lf 114912858300559) (lf 133605898215603) (lf 138552827412566)) (node (lf 15637881001) (lf 1540278906820018198) (lf 2023647) (lf 15637881001)) (node (lf 12685090997) (lf 14967070935) (lf 3162467) (lf 12685090997))) (node (node (lf 43433863553039) (lf 963883583378350214) (lf 68727060930605) (lf 827422)) (node (lf 53328528793625) (lf 62128917192721) (lf 139104664576181) (lf 53328528793625)) (node (lf 12685025453) (lf 66526426865689) (lf 3473695) (lf 12685025453)) (node (lf 9076626847213796245654) (lf 1013431976714764448) (lf 3506545) (lf 9076626847213796245654)))) (node (node (node (lf 1204363) (lf 139101174472885) (lf 57731273482311) (lf 3473789)) (node (lf 12013723795) (lf 50033081278475) (lf 16040943847) (lf 123156980039726)) (node (lf 1384611) (lf 63228026200147) (lf 1693419988130267192) (lf 1384611)) (node (lf 62125695639569) (lf 999920078253867162) (lf 3375433) (lf 62125695639569))) (node (node (lf 109962438189190) (lf 106115288670369) (lf 136905372803303) (lf 10469212184)) (node (lf 117657878806662) (lf 15906480331) (lf 1085498367919587504) (lf 1876026)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 1711436585663037500) (lf 8486285992611741450374)) (node (lf 133602945179827) (lf 123709890977997) (lf 3391835) (lf 133602945179827))) (node (node (lf 15944059559947) (lf 47834058006599) (lf 130307900137643) (lf 138548935098396)) (node (lf 85837127663781805736230924) (lf 8191291231262545068174) (lf 9076897096180008894642) (lf 138553095848026)) (node (lf 58827026571307) (lf 122609976631447) (lf 3187075) (lf 58827026571307)) (node (lf 9002857885867424759956) (lf 1585320401323098192) (lf 3457383) (lf 9002857885867424759956))) (node (node (lf 113811198713999) (lf 4899528713) (lf 139104396091627) (lf 16107044894)) (node (lf 53328528777233) (lf 132505178595529) (lf 9298276040563618513076) (lf 53328528777233)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 3227941) (lf 8707709976289488486540)) (node (lf 66524279119897) (lf 63229100089443) (lf 3473779) (lf 66524279119897)))) (node (node (node (lf 4764803079) (lf 1135011022027194524) (lf 1612345298024710182) (lf 9663873040)) (node (lf 14161436819) (lf 120410282221707) (lf 16040911023) (lf 131953073193006)) (node (lf 1482921) (lf 63228026183699) (lf 136905641238745) (lf 1482921)) (node (lf 132503030849709) (lf 1810525) (lf 3359055) (lf 132503030849709))) (node (node (lf 5033517067) (lf 106115221553312) (lf 136905372803241) (lf 475160)) (node (lf 1269787) (lf 15906480269) (lf 1990771) (lf 16241279034)) (node (lf 3825541159) (lf 16443449557) (lf 139104664527037) (lf 3825541159)) (node (lf 3825639475) (lf 123709890928797) (lf 3318163) (lf 3825639475))) (node (node (lf 95117487743115) (lf 47834057990151) (lf 8781713157805590528170) (lf 12214255646)) (node (lf 8117414155484147122316) (lf 8781650092016033906830) (lf 68727597867123) (lf 16644874360)) (node (lf 129204361732267) (lf 9076798002144061571222) (lf 3482023) (lf 129204361732267)) (node (lf 101717107957911) (lf 12986944727638820388896) (lf 3391851) (lf 101717107957911))) (node (node (lf 1187857) (lf 14564270279) (lf 139104127639725) (lf 11678277678)) (node (lf 123708011454621) (lf 123709085556881) (lf 16712130803) (lf 123708011454621)) (node (lf 97318524477583) (lf 136904298930389) (lf 3309863) (lf 97318524477583)) (node (lf 106115288719529) (lf 1053968771944571042) (lf 3408249) (lf 106115288719529)))) (node (node (node (lf 10134610055) (lf 483375) (lf 9076870068535266164902) (lf 95667175669776)) (node (lf 1237015) (lf 129206509461643) (lf 1657386792527921232) (lf 12214288438)) (node (lf 1026919682631073954) (lf 133605361377491) (lf 1121531563521933496) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 51133398294557) (lf 3490127) (lf 132504104607919))) (node (node (lf 13624254603) (lf 11953940565911115726914) (lf 9150666052579048063144) (lf 1875992)) (node (lf 120407060603019) (lf 1504246261309063182) (lf 1666395641519685682) (lf 131955220676686)) (node (lf 11879653543) (lf 1540279456911474758) (lf 139104597278908) (lf 11879653543)) (node (lf 12416622771) (lf 9298154428528259072156) (lf 3473761) (lf 12416622771))) (node (node (lf 1171471) (lf 113812943986823) (lf 1941613) (lf 13825064990)) (node (lf 18144022470681) (lf 53331750412305) (lf 112434676543674628493180980) (lf 18144022470681)) (node (lf 11879686315) (lf 66526963769431) (lf 3522841) (lf 11879686315)) (node (lf 135801968320663) (lf 123709890961569) (lf 3408241) (lf 135801968320663))) (node (node (lf 114909770817679) (lf 15638077641) (lf 9298240007368016167084) (lf 15704809578)) (node (lf 352291) (lf 132506252353681) (lf 16577880279) (lf 352291)) (node (lf 131403384938639) (lf 1558296054712647754) (lf 3309875) (lf 131403384938639)) (node (lf 136902151184553) (lf 860261) (lf 3506553) (lf 136902151184553))))) (node (node (node (node (lf 1138823) (lf 68723570810909) (lf 1941733) (lf 3391869)) (node (lf 1812127763) (lf 50033081294923) (lf 16175194343) (lf 113261375242286)) (node (lf 1466531) (lf 1728595) (lf 9150697582724241866934) (lf 1466531)) (node (lf 1071952929991475342) (lf 121510733439131) (lf 3227973) (lf 1071952929991475342))) (node (node (lf 22541666230281) (lf 106115557171377) (lf 66527500754985) (lf 131951059927056)) (node (lf 118209782145171) (lf 100344827939109294114947084) (lf 132507057856721) (lf 14630469690)) (node (lf 100617059360903) (lf 1089990970819895442) (lf 68727329366077) (lf 100617059360903)) (node (lf 1466419) (lf 68725987057693) (lf 3473751) (lf 1466419))) (node (node (lf 13624369291) (lf 1876173) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 85835946946058649289785356) (lf 114912858267791) (lf 1108019665061036242) (lf 123159932829786)) (node (lf 15637749897) (lf 119311441748119) (lf 1958111) (lf 15637749897)) (node (lf 16443187381) (lf 14967070927) (lf 3359079) (lf 16443187381))) (node (node (lf 43433863667727) (lf 1035941177416278150) (lf 62129722466349) (lf 1875998)) (node (lf 53328528793617) (lf 123709085573325) (lf 139104933028053) (lf 53328528793617)) (node (lf 15906250925) (lf 66526963769369) (lf 3522847) (lf 15906250925)) (node (lf 1107986675685179542) (lf 1013431976714698912) (lf 3359091) (lf 1107986675685179542)))) (node (node (node (lf 1335435) (lf 106115557073053) (lf 1612345848116297798) (lf 3506557)) (node (lf 14161207443) (lf 99740291179273090748661770) (lf 16040943823) (lf 15369355310)) (node (lf 1417379) (lf 63228026216531) (lf 1693419988130136120) (lf 1417379)) (node (lf 91880723694654925561987088) (lf 999920078253801626) (lf 3162443) (lf 91880723694654925561987088))) (node (node (lf 1138699) (lf 106115490054320) (lf 132506789404841) (lf 245784)) (node (lf 31337759301653) (lf 14832771277) (lf 1085498367919390896) (lf 15435874362)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 1711436585662906428) (lf 8486322021408760414342)) (node (lf 133602945163411) (lf 139103322218715) (lf 3440987) (lf 133602945163411))) (node (node (lf 24740957921293) (lf 56630151028807) (lf 129207851638955) (lf 286750)) (node (lf 103914654638235) (lf 8781587041621250719886) (lf 1099011914909499570) (lf 136354475212896)) (node (lf 58827026554891) (lf 118211661586583) (lf 3293443) (lf 58827026554891)) (node (lf 1499191) (lf 1585320401323098144) (lf 3506535) (lf 1499191))) (node (node (lf 113811198697611) (lf 5973352521) (lf 132507057873101) (lf 16241279006)) (node (lf 53328528744465) (lf 132506252353743) (lf 9150688575524852891828) (lf 53328528744465)) (node (lf 1433647) (lf 123709622509769) (lf 3309861) (lf 1433647)) (node (lf 66524279021593) (lf 106993846205060452603936802) (lf 3309941) (lf 66524279021593)))) (node (node (node (lf 4764852231) (lf 532539) (lf 128108608413863) (lf 85771570872336)) (node (lf 15944596496403) (lf 129206375243915) (lf 16040714415) (lf 133052584837166)) (node (lf 1482925) (lf 102158438002440724053245970) (lf 136905641238713) (lf 1482925)) (node (lf 106114751783081) (lf 53332555817037) (lf 3408207) (lf 106114751783081))) (node (node (lf 9597722763) (lf 614467) (lf 132506789159081) (lf 14362001432)) (node (lf 50029859676187) (lf 8707854109071898132620) (lf 64329148555347) (lf 16643981370)) (node (lf 2751782921) (lf 16443482325) (lf 139104664395965) (lf 2751782921)) (node (lf 4094074931) (lf 139103322218701) (lf 3375457) (lf 4094074931))) (node (node (lf 112711552835723) (lf 56630151012359) (lf 1071986469458493610) (lf 475166)) (node (lf 2080563215) (lf 1712209) (lf 66528306159701) (lf 16913309820)) (node (lf 129204361715851) (lf 9076798002144061472918) (lf 3547567) (lf 129204361715851)) (node (lf 101717107859607) (lf 123710025212065) (lf 3457387) (lf 101717107859607))) (node (node (lf 26939175854093) (lf 15638012103) (lf 139104396091565) (lf 475171)) (node (lf 123708011454609) (lf 132505178579089) (lf 16712130775) (lf 123708011454609)) (node (lf 131403519221927) (lf 136904298930377) (lf 3162411) (lf 131403519221927)) (node (lf 136902151184567) (lf 1089997568963535010) (lf 3424633) (lf 136902151184567)))) (node (node (node (lf 11208351879) (lf 483359) (lf 9076870067985174806694) (lf 9664151568)) (node (lf 17044108140563) (lf 981897982156300426) (lf 1657386792527921200) (lf 12885426234)) (node (lf 1368103) (lf 120410953375891) (lf 1121531563521802424) (lf 1368103)) (node (lf 106114751766673) (lf 51133398229021) (lf 3162451) (lf 106114751766673))) (node (node (lf 10403045515) (lf 1679561) (lf 8855486620552901755048) (lf 16643981336)) (node (lf 85772310036618) (lf 1504246261309030414) (lf 1666395090623021106) (lf 138552290541646)) (node (lf 15637749927) (lf 1540279456911474710) (lf 139104060407996) (lf 15637749927)) (node (lf 12685058227) (lf 15101321435) (lf 3490145) (lf 12685058227))) (node (node (lf 43431850270727) (lf 127008023060679) (lf 68727060930667) (lf 14362001438)) (node (lf 18144022470673) (lf 62127843434513) (lf 139104933028083) (lf 18144022470673)) (node (lf 12684992683) (lf 53332287348761) (lf 3522845) (lf 12684992683)) (node (lf 828762948696850582) (lf 123709890896033) (lf 3441009) (lf 828762948696850582))) (node (node (lf 7674638247921714299016) (lf 15638143177) (lf 8855504637150434525356) (lf 16107462768)) (node (lf 417827) (lf 8855378520966094717072) (lf 16577880247) (lf 417827)) (node (lf 792729753094504590) (lf 1558296054712647706) (lf 3522875) (lf 792729753094504590)) (node (lf 33539064487979) (lf 893029) (lf 3539321) (lf 33539064487979))))) (node (node (node (node (lf 1204359) (lf 68723570745373) (lf 2007269) (lf 3416479)) (node (lf 10134659219) (lf 58829979623499) (lf 16175194319) (lf 117659421818926)) (node (lf 1859747) (lf 50033618231379) (lf 2039929) (lf 1859747)) (node (lf 1450033) (lf 999920078253867210) (lf 3293509) (lf 1450033))) (node (node (lf 40133852274697) (lf 106115557171361) (lf 66528037642313) (lf 133050571571216)) (node (lf 118209782145159) (lf 14027432139) (lf 132507057660081) (lf 15033172026)) (node (lf 127005875364007) (lf 5973385299) (lf 68727329235005) (lf 127005875364007)) (node (lf 92484965266054652776169490) (lf 68725718556701) (lf 3490135) (lf 92484965266054652776169490))) (node (node (lf 13624500363) (lf 125358554317000) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 85837127663781805736280084) (lf 122609573945487) (lf 1108019665061036210) (lf 133055537627226)) (node (lf 8560118009301034123400) (lf 122610110881943) (lf 16510730462) (lf 8560118009301034123400)) (node (lf 16443220149) (lf 14967038159) (lf 3408231) (lf 16443220149))) (node (node (lf 96216999387275) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 15435874334)) (node (lf 18143888220177) (lf 132505178595533) (lf 139104933028021) (lf 18143888220177)) (node (lf 12684992653) (lf 66526426767385) (lf 3178789) (lf 12684992653)) (node (lf 1107986125593821334) (lf 1013431976446263456) (lf 3391859) (lf 1107986125593821334)))) (node (node (node (lf 1335443) (lf 139101174472877) (lf 1612345848116297766) (lf 3539325)) (node (lf 12013756563) (lf 113813212455051) (lf 16040943791) (lf 126455514972206)) (node (lf 1482915) (lf 50033618214931) (lf 1693419987324829752) (lf 1482915)) (node (lf 106114751783085) (lf 990912328639266970) (lf 3244363) (lf 106114751783085))) (node (node (lf 5033287691) (lf 106115490054304) (lf 136904835915977) (lf 1335320)) (node (lf 84628054252200188107210772) (lf 15906513101) (lf 1085498367650955440) (lf 15704342586)) (node (lf 1384489) (lf 16443416787) (lf 1711436585126035516) (lf 1384489)) (node (lf 1089970077883973778) (lf 139103053766861) (lf 3473755) (lf 1089970077883973778))) (node (node (lf 42333143965709) (lf 56630687899719) (lf 1071986469458690250) (lf 1335326)) (node (lf 121506840682645) (lf 8781650092566125297806) (lf 1108019114164240562) (lf 138553498501216)) (node (lf 90067113590792198824411146) (lf 122609976533143) (lf 3350935) (lf 90067113590792198824411146)) (node (lf 30239992635415) (lf 1585320401323032608) (lf 3539303) (lf 30239992635415))) (node (node (lf 113811198697607) (lf 99135754527527676485877768) (lf 132507057873069) (lf 16643981342)) (node (lf 106113677893777) (lf 132505178595473) (lf 9298262528114529304756) (lf 106113677893777)) (node (lf 97318524510375) (lf 136904298930391) (lf 3326245) (lf 97318524510375)) (node (lf 106115288719541) (lf 106994141370980030466244642) (lf 3252619) (lf 106115288719541)))) (node (node (node (lf 4765048839) (lf 532511) (lf 9076870068535266394278) (lf 9663922192)) (node (lf 29139004497941) (lf 129207314800843) (lf 8855513644349823500462) (lf 136351119769646)) (node (lf 1876141) (lf 120410953392339) (lf 136904835801273) (lf 1876141)) (node (lf 97318524493969) (lf 68725987057755) (lf 3440975) (lf 97318524493969))) (node (node (lf 10403029131) (lf 680003) (lf 136904835670185) (lf 14630469656)) (node (lf 50031738724379) (lf 1695823) (lf 1666395641519816786) (lf 16912449594)) (node (lf 3825606697) (lf 9003002018649834406036) (lf 139104597410012) (lf 3825606697)) (node (lf 7852171315) (lf 139103322218653) (lf 3408225) (lf 7852171315))) (node (node (lf 95118293082253) (lf 56630687883271) (lf 1062978719843958954) (lf 12885426206)) (node (lf 10551681742394114621454) (lf 44535523123217) (lf 68727597867093) (lf 133057014022256)) (node (lf 1053936882281627786) (lf 9076798001593970114710) (lf 3383707) (lf 1053936882281627786)) (node (lf 135802102669479) (lf 123710025179297) (lf 3244397) (lf 135802102669479))) (node (node (lf 44533509398541) (lf 13490512009) (lf 132507057627309) (lf 1335354)) (node (lf 123156108116112) (lf 132506252353737) (lf 16712130743) (lf 123156108116112)) (node (lf 131403384971431) (lf 1008925627905638600) (lf 3309867) (lf 131403384971431)) (node (lf 136901614297257) (lf 1089999767986790562) (lf 3449251) (lf 136901614297257)))) (node (node (node (lf 13355835527) (lf 450591) (lf 1908841) (lf 113259361976336)) (node (lf 47830433718291) (lf 1053955576194228362) (lf 1657386792527724592) (lf 548922)) (node (lf 88858040197222780681601030) (lf 133605361344659) (lf 9187586568371679461560) (lf 88858040197222780681601030)) (node (lf 132504104607917) (lf 68725718605853) (lf 3359063) (lf 132504104607917))) (node (node (lf 11476787339) (lf 1745097) (lf 9150634525732254580904) (lf 10469228572)) (node (lf 119857237680274) (lf 1504245711217672206) (lf 134706483716275) (lf 123159664394326)) (node (lf 12416589993) (lf 12617969311018801217558) (lf 1139544861982818492) (lf 12416589993)) (node (lf 12148170901) (lf 15101321431) (lf 3514795) (lf 12148170901))) (node (node (lf 25840603766799) (lf 127008023109831) (lf 62129722712109) (lf 14630469662)) (node (lf 53328528793629) (lf 62127843418129) (lf 136905641320661) (lf 53328528793629)) (node (lf 11611234445) (lf 48934106505241) (lf 3408159) (lf 11611234445)) (node (lf 1107986675685277862) (lf 123709622460577) (lf 3457393) (lf 1107986675685277862))) (node (node (lf 7674638256168252850316) (lf 14564270217) (lf 9298226494919463764140) (lf 16912769148)) (node (lf 811043) (lf 8855446076609906966672) (lf 16577781975) (lf 811043)) (node (lf 1071953480082866342) (lf 1558296054712582170) (lf 3547567) (lf 1071953480082866342)) (node (lf 11584825526706189451290) (lf 958565) (lf 3187075) (lf 11584825526706189451290))))) (node (node (node (node (lf 1335431) (lf 106115557138589) (lf 1892455) (lf 3441021)) (node (lf 10403111059) (lf 58829979639883) (lf 16175194287) (lf 119858445107246)) (node (lf 10773348927599370633250) (lf 63227757764691) (lf 1693419988130267224) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 8191345281055680184474) (lf 3342661) (lf 62125695672337))) (node (node (lf 109960827576454) (lf 106115557105825) (lf 66528037642281) (lf 138548129792016)) (node (lf 100065692762246) (lf 14832738507) (lf 132506789224625) (lf 827450)) (node (lf 127005338427527) (lf 5704933397) (lf 1711436585663037532) (lf 127005338427527)) (node (lf 100617462112403) (lf 123709890978005) (lf 3359067) (lf 100617462112403))) (node (node (lf 7453250302387237781643) (lf 1630279) (lf 130307900334251) (lf 123155772080156)) (node (lf 85837127663781805736280076) (lf 8781650092566125297862) (lf 1108019665060905138) (lf 136354072559706)) (node (lf 1400875) (lf 119311441649815) (lf 3162371) (lf 1400875)) (node (lf 16443154581) (lf 1843297) (lf 3424615) (lf 16443154581))) (node (node (lf 96216999387271) (lf 5973286983) (lf 110016824868412175078228012) (lf 15704342558)) (node (lf 53328528777241) (lf 123709085573321) (lf 136905641074869) (lf 53328528777241)) (node (lf 15906349229) (lf 123709622509781) (lf 3195173) (lf 15906349229)) (node (lf 1515577) (lf 1859683) (lf 3424627) (lf 1515577)))) (node (node (node (lf 89070240874630) (lf 139101174472861) (lf 1612345848116068390) (lf 3383707)) (node (lf 14161240211) (lf 129207314784459) (lf 16040911055) (lf 128654538260526)) (node (lf 1417385) (lf 63227757748243) (lf 136905775554793) (lf 1417385)) (node (lf 97318524526737) (lf 999919527894007962) (lf 3490125) (lf 97318524526737))) (node (node (lf 5033385995) (lf 106115489988768) (lf 136904835915945) (lf 11677319192)) (node (lf 84628054252200188107210760) (lf 15906611405) (lf 1085497268139327664) (lf 16107044922)) (node (lf 3288670247) (lf 14832836821) (lf 139104664527069) (lf 3288670247)) (node (lf 1482805) (lf 139103322218709) (lf 3539291) (lf 1482805))) (node (node (lf 42334217707533) (lf 56630687948871) (lf 1071986469458690218) (lf 11677319198)) (node (lf 121508719763613) (lf 8781650092566125265038) (lf 2007157) (lf 16108003440)) (node (lf 96218878664843) (lf 9076798002144061571270) (lf 3449251) (lf 96218878664843)) (node (lf 101717107957927) (lf 1585320401054597152) (lf 3359083) (lf 101717107957927))) (node (node (lf 927820697673220230) (lf 14027399367) (lf 139104127639757) (lf 16912449566)) (node (lf 123705863938193) (lf 132506252353741) (lf 9298276040562678857908) (lf 123705863938193)) (node (lf 97318524510351) (lf 136903762043081) (lf 3211559) (lf 97318524510351)) (node (lf 136901614297269) (lf 133606435250403) (lf 3375481) (lf 136901614297269)))) (node (node (node (lf 9597689991) (lf 483383) (lf 9076843046387410583718) (lf 10939924496)) (node (lf 10182981059645553156114) (lf 120410416439435) (lf 1974385) (lf 138550143057966)) (node (lf 1876149) (lf 133604958691475) (lf 1121531563521933528) (lf 1876149)) (node (lf 106114751783057) (lf 53332555816989) (lf 3457359) (lf 106114751783057))) (node (node (lf 11476770955) (lf 811075) (lf 9150666052579048063176) (lf 15033171992)) (node (lf 120407060603027) (lf 1504246261309063238) (lf 1666395641519816754) (lf 128656685744206)) (node (lf 7046897705) (lf 1761367) (lf 139104597409980) (lf 7046897705)) (node (lf 7852204085) (lf 9298167940976811344076) (lf 3440993) (lf 7852204085))) (node (node (lf 918828891648401546) (lf 118211393167559) (lf 1071985919098699946) (lf 548894)) (node (lf 1318945) (lf 62128917192783) (lf 68727597867061) (lf 138554572243056)) (node (lf 1417261) (lf 1777753) (lf 3293461) (lf 1417261)) (node (lf 100617327796375) (lf 123710025113761) (lf 3375473) (lf 100617327796375))) (node (node (lf 44533509398537) (lf 14564335817) (lf 139104127393965) (lf 15033720928)) (node (lf 319523) (lf 123709085524113) (lf 16577880295) (lf 319523)) (node (lf 131403384971407) (lf 1794139) (lf 3211569) (lf 131403384971407)) (node (lf 136902151184565) (lf 827491) (lf 3473785) (lf 136902151184565)))) (node (node (node (lf 11208417415) (lf 385055) (lf 66528037642343) (lf 123154966773776)) (node (lf 47830836387863) (lf 7315497035) (lf 1657386792259289136) (lf 13825065018)) (node (lf 100617059377319) (lf 981902380739747986) (lf 1121531562716496056) (lf 100617059377319)) (node (lf 106114751733905) (lf 68725987057749) (lf 3408215) (lf 106114751733905))) (node (node (lf 13624270987) (lf 1876169) (lf 9150666052578913616040) (lf 10940022812)) (node (lf 119857237680266) (lf 114912858300615) (lf 134706483585203) (lf 136353804124246)) (node (lf 15637815465) (lf 1540279456911376406) (lf 2023663) (lf 15637815465)) (node (lf 16443154611) (lf 15101321423) (lf 3539297) (lf 16443154611))) (node (node (lf 43432789811215) (lf 127008023044231) (lf 68727060930637) (lf 15033171998)) (node (lf 18144022437905) (lf 62127843385361) (lf 136905641320629) (lf 18144022437905)) (node (lf 15906218155) (lf 66526426882073) (lf 3440927) (lf 15906218155)) (node (lf 1107986675685277846) (lf 1013431976714764496) (lf 3482023) (lf 1107986675685277846))) (node (node (lf 7674638256168252833928) (lf 15638012041) (lf 9298240007367613317292) (lf 100067235512366)) (node (lf 1368227) (lf 8855446076609906933904) (lf 16577781943) (lf 1368227)) (node (lf 1071953480082866318) (lf 1558295504352788506) (lf 3178821) (lf 1071953480082866318)) (node (lf 1548349) (lf 1876195) (lf 3219847) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a36cc2770489 0x17d42f946db8c1e 0x17cc2fa85da8dbb 0x16da370c49f0dbf) (w 0xf3c371c5f30bea 0x141a373c50b0dcb 0x1b6c2f746e9883e 0x17262a885c88dd7)) (q (w 0xe12319c3630c65 0xa9436c46ed852a 0x1bbe30785d6854b 0x158a378c2b30489) (w 0x17b42ea45638aa6 0x119e11c84670b06 0x18da2c1c6e10dd1 0x3ac1e746e186be))) (q (q (w 0x104c21e46f385c2 0x70c277441384e6 0x170e37785c28deb 0x107c20786ef8932) (w 0x1b7c24d46f788b6 0x1be622d841f0a1a 0x1bee0bf803f08a5 0x1bf60ad815f0a6d)) (q (w 0x1a6a37fc5010a89 0x16d2380c6b5041e 0x1802381c6030c0a 0x83c33747058aaa) (w 0x16f42dd47078caa 0x165e2ef85968e13 0x1662385c1a10461 0x85c32945998b7a)))) (q (q (q (w 0x2dc05c800e8e1b 0x169e30785a68e1f 0x1c3c35147118b66 0x169c300470f8cea) (w 0x1c5633e800e8e27 0x3a33bc677001d 0x58410846758cea 0x161a38bc22d0462)) (q (w 0x1c662b682390a9a 0xece1d983af0489 0xd3a38dc12502f9 0x2f238ec31909f2) (w 0x91205ec0bf0012 0x14040ef40bf85c6 0x16862fa85a08e3f 0x183c2ce455f8abe))) (q (q (w 0xcfc390c5ef0b3b 0x86c32a47238a16 0x16842ca47258426 0x1ca615d833f0e4f) (w 0x8ba395c14f02fd 0x1cbe106872d831a 0x180a398c59d0b65 0x63408c46038c0a)) (q (w 0x1b4c33e86970e67 0x19f40c986968cfb 0x1a5e2bf82388cfb 0x1536083854d0ad9) (w 0x146a2b6c4fb0a89 0xef42a246d389b6 0x1cce0c987328e6b 0x8aa39bc4930a89))))) (q (q (q (q (w 0x136c26247398332 0x1cf638285908e77 0x151239fc3ef089d 0xeac1c44741877e) (w 0x164630785908e87 0x1d1e15d87458b66 0x167c2d4c6050b51 0x1d2e2cb85608e93)) (q (w 0xcfc20785c90b45 0x3fc08181dc8e9b 0x1d460dd81dc8e9f 0x1d4e3a7873302e6) (w 0x1a02023c0bd008d 0x194a340c64f0436 0x1a0410fc21f0432 0x1d5e2fa85948eab))) (q (q (w 0x1d3c09287510e65 0x49424884188e67 0x1d6609281828e9f 0x644255815f02f9) (w 0x107c207475b85d6 0x1d7e33286690ebb 0x107c3af85c3093d 0x3a3afc6650cd2)) (q (w 0xfa433346718ce2 0x1d7c33647618cd6 0x4a607f81288ebf 0x12ac25482790879) (w 0x47c0c981808ec7 0x100420285188ecb 0x15462a885dc8ecf 0xe7436145dd893e)))) (q (q (q (w 0x114a323c6470d9a 0x11fa361c15b02ce 0xc02366c403055a 0x173a180c23d0482) (w 0x1dae2f787698c1e 0x178a2f3c5f50bcd 0x1db62eb860f8c1e 0x1432382c7050bc5)) (q (w 0x153c303476f8bde 0x11f22a7c5f30a56 0x180c2f8447d8806 0x1dc62fe85468be7) (w 0x1dce08380010aca 0x19b20a4c1490296 0x18142f2414b89a2 0x12dc30785ee8bcb))) (q (q (w 0x15542f184b68eeb 0x52e0a5866e8bc7 0x151e2a485470001 0x110a2a4c26f04c9) (w 0x17622aac5550b9e 0x8416745cf8c06 0xb442a482cc8eef 0x5660ac81548a93)) (q (w 0x15ea3bcc2e90489 0x134429545538aa6 0x4141ff83f28af7 0x10402184568ef7) (w 0xf401f84568efb 0xf44371850c8eff 0x14dc26784b687a3 0x1e0e26785348f03)))))) (q (q (q (q (q (w 0xfce27d84ff07e5 0x13aa3c2c3630c55 0x66433447878662 0x12d422c87828f13) (w 0x174e2ef85d28f07 0x177e0ad816102fd 0x14ec29a81c509d5 0x174630285d08f17)) (q (w 0x181622c84cf0a6d 0x11ea3c6c1f10455 0xccc29d44a5894a 0x15fc2fe859a8f1f) (w 0x162e2fe858a8b37 0x9d613a82730289 0x14b23c8c3ab0295 0x9c4131479388b6))) (q (q (w 0xe3a3cac35506a2 0x116c24e47978632 0x17d62fa85c68f33 0x1e6e1b383a707bd) (w 0xe123cec32f0489 0xa9c1c4479f87b2 0xd9c1b582448f43 0xdce1b982448f47)) (q (w 0x13b23d2c1a303c9 0x1e9e28b851f0386 0x5ea3d4c35f0a15 0x1e0c22047ab82b6) (w 0x146c0a0843a8f07 0x4fc28f41418a2e 0x1ebe0a981828f5b 0x3a05fc2e7017d)))) (q (q (q (w 0x704117462d8c5a 0x1dc42bf47b18462 0xfc22bfc2390002 0x3a3b8c491091a) (w 0xbd412241098212 0xf9415583e08f67 0x1c6638c81068f6b 0x9923dbc4db0a69)) (q (w 0xe7429647b984ea 0xfc61ff83f08f77 0xf3a3dec27104c1 0x16f42f047bf85c2) (w 0x1b4e27886d28f83 0x122c3e1c295058d 0x1f1e1d585388f8b 0xe3a39fc4890e7d))) (q (q (w 0x7ac05747a18f42 0xa242bf40238046 0x9bc20c47c98506 0x10c14e47cb84f2) (w 0xbea3e6c389070a 0x8f41ef83e101de 0xd1c19a40ef8482 0x116c220434b8696)) (q (w 0xcfc39883ce8f9f 0xc34182857e8fa3 0xdce1b88372860b 0xdf22bfc2ef0f65) (w 0x11423d9c2870166 0x9dc1528245055a 0xd8c372850c8fa7 0x18a23eac41f0dcb))))) (q (q (q (q (w 0xa23ebc61101b6 0x5e03f807d002e 0x1f661bd87110795 0xf2a3e0c7c10b75) (w 0x4e409447db86c6 0x1f7e05481de8fbb 0x15122c3c5870471 0x122c2a247e189f2)) (q (w 0x102c375850c8fc7 0x1bbc20547e5883e 0x170e2e1840a8fcf 0xcfa2d2c5bd0b49) (w 0x9c0a247e98132 0x5161698498804f 0x1fae1a7802106a1 0x1fb6166801d058d))) (q (q (w 0x14b23f7c1e70461 0x16ee2dd85bd0c16 0x1fc63f58263069d 0x1fb616387ed04c9) (w 0x4a23f9c36d07bd 0x1fd60ee81df003e 0x1512388c7110799 0x122c3f647f78902)) (q (w 0xabc15683de8fdb 0x1fee20f840a8ff3 0x1ff62db85a10675 0x15123ffc08b03bd) (w 0x173c29348018912 0x35c1e748038932 0x201e0f981e2900b 0x131a404c13b0875)))) (q (q (q (w 0x149a405c4df0352 0x1cc41e4480d899e 0x161411c480f867e 0x204637185068b0b) (w 0xf32409c36d0fe1 0x205602f82b90e8a 0xf3a2cdc59b0471 0x11414d47478e8e)) (q (w 0x171a14dc44f089a 0xecc29a45c78eae 0x205e12782b68eaf 0x151240cc3bb0a89) (w 0x46c206481b89ee 0x207e3908338903b 0xfc2410c1f30a35 0x40c0d643f1820a))) (q (q (w 0x13ae20284ea835b 0xfd2276c40509d9 0x4040aa43f5820a 0x4ae07f812a82ab) (w 0x13a2209c4010825 0x101437a44e9880a 0x13be20284ee8deb 0x10e223dc40308f5)) (q (w 0x100421b44398802 0x10ee200843a886f 0x11fa21fc401087d 0x100c23c447f8806) (w 0x10f6200843c88f3 0x1e5a3a7c4ff0e9d 0x10143c347978782 0x56608081588f0f))))))) (q (q (q (q (q (q (w 0x1dc21f9c10507e5 0xef43f94771820a 0x13661fe84d88fe7 0x692145c2330515) (w 0x3dc08e40fb81f6 0x4761fd846481ef 0x5320d2c2350625 0x3f41f5414d81f2)) (q (w 0x3f607e83ec8627 0x1bb21f5c4030949 0xef43cd43ed8786 0x1296242875a88cb) (w 0x1d4a376c2230e65 0xec407747338a7e 0x52607c814881df 0xc12119c2330f91))) (q (q (w 0x152c0004305846a 0xec62b281068003 0x41a2a5c567020d 0x15ac08345658ad2) (w 0x8e62c08238820f 0xa8a136c58904d9 0x1562151c5bd0b1e 0x15f42ad45598afa)) (q (w 0x159e2fe85c08ab7 0x152a2b4c5fd0ae5 0x17fc11c454b8bfe 0x15962f685648473) (w 0x22abc5b10aad 0x16c42c240018b62 0x3fe07f800e8ad7 0x3a086c10d001d)))) (q (q (q (w 0x4040074105820a 0x40e081800e8203 0x3a085c10b001d 0x19ec00745738c9a) (w 0x160631f800e8afb 0x3a2c2c679001d 0x1c08c400f8c2e 0x2e0058118800f)) (q (w 0xc4a006c00d0231 0x8dc07e4119846e 0x4661fb811881fb 0xfd207ec3f701f9) (w 0x4ec209423787fe 0xfd61ff87708627 0x1bb21f5c2ad07d5 0x88c39943f789fe))) (q (q (w 0x162640f86e88827 0x164a2c7c287102d 0x1c08145b18b52 0x42bc45bd8016) (w 0x131419684cc8af3 0x17b6389837c8b83 0x8041ce80b50a5a 0x17fe105822e8bfb)) (q (w 0xc7a30bc39d0f65 0x173c294431f8116 0x3400386708b9f 0xc0c263463f8016) (w 0x19c612483048c9b 0xaea2f3c5e70b29 0x8ca33cc05b04a6 0x16c41bc43118622))))) (q (q (q (q (w 0x1bb630185c48cf7 0xcea389c71306f5 0xd7c04f837b0e92 0x1c4c29547338616) (w 0xaf2389c201016a 0x2cc39947538b2e 0x157e2af80d48eb7 0x115c3b8c15f08fd)) (q (w 0x79c115479b889a 0x205e2d4837e8f93 0x3fa40fc4590931 0x153c28548238036) (w 0x1d6e1ce875a8a9f 0x1512412c09f0675 0x20a6241882789fe 0x1f3a413c489104d))) (q (q (w 0x13441f486e90ed6 0x1f3e16983e28ed7 0x1c62389c39d0e25 0x126222fc46108be) (w 0xefc3f1471988b6 0x1e6e14a879a9057 0x20b6059839d06f5 0x14d429d81c509d5)) (q (w 0x18fe345863e905f 0xde20d2c59b0349 0xd3a2cdc303050e 0xc8a345c2470606) (w 0x20c61a9834f0116 0x12da08ec5d50239 0x6dc26c41198232 0xd4a26cc5070a1a)))) (q (q (q (w 0x1c0c1e545d5848e 0x9cc20a48338a56 0x1ff41e548358836 0x20de10485368ffb) (w 0x97e27e825f06a5 0x20e61c5808f0641 0x20c241dc24f0671 0xae241ec23d04de)) (q (w 0xabc3b8474b8e96 0x8aa3b8c44d08ae 0x16ec1e6483f83e6 0x1e0a420c3a30402) (w 0xe241c583030502 0x78c0dc81ac8f07 0xda4122484383ca 0x29412f484586de))) (q (q (w 0xcbc15586d884bf 0x1b6641c83848557 0x146205bc0b70711 0x15c241cc4e503de) (w 0x15a40a645718002 0x7bc28d48478762 0x212e0e284ec9093 0x213621d811109d9)) (q (w 0x20ea188c3090621 0x137c424483b8616 0x1f041e6484989e2 0xabc1548384909f) (w 0xeb61d687b690a3 0xc641e088511089 0x1c6616b87188f6f 0xeb642287b70759)))))) (q (q (q (q (q (w 0xec23dbc551103d 0x1b6207ec0fd0ace 0x1b663cd87710482 0xa2a3b8c13f0875) (w 0x14da2c5c6970b16 0xcb41f6479b88e2 0x3a41e6481f8666 0xa5436c40e985c2)) (q (w 0x12763e0849c8db3 0x11bc4174851879a 0x1b8c1e5482f848a 0x214e0f9822c8dc7) (w 0x1de2153c2a70f39 0x74426442e585ca 0x1de6301880c83a3 0x17aa3cec28105a1))) (q (q (w 0x1f041e745eb8ad6 0xc7405b480d8932 0x21561e28544816f 0x127a408c811079d) (w 0x215e17087bf0f82 0xce242cc30b0675 0x1d241a0485b8616 0x68c0ee485d86f2)) (q (w 0x2186272851a90bf 0xf2a171c2e306e5 0x13b22ddc3a30b76 0x1efa431c5190662) (w 0x20ca24ec2e1093a 0x107c2c148338746 0x46c1f3840c8b07 0x135422f4865898a)))) (q (q (q (w 0x6c408c486789ae 0x116c34b845f0ace 0x14a41cf83a1084a 0x14ac28585070dd2) (w 0x180c2d9860f09a2 0x4662db86dd0b6a 0x6c621381eb0a19 0x14aa1cfc0b506f5)) (q (w 0x13d428f43a18406 0x7c04580fe8acf 0x16e420f85dc8d2f 0x1094213845e8bbb) (w 0xcc419484c2884b 0x21a60338180884f 0x60a435c1bb0a71 0xe12436c18102b2))) (q (q (w 0xc7a437c38b011e 0x132c281431f8652 0x16743b7450387e2 0xdfc3a483388edf) (w 0x1d163a282b88e93 0x17fa26cc5eb09b1 0x81c11645eb8336 0x14fc03481808bff)) (q (w 0x1434375840e90e3 0x50c13f80168dd7 0x4ec095407f80fe 0x4ee08d81828257) (w 0x17462e885e50f05 0x5063d3884d0281 0xd4a2c6c5650b19 0x40a3c1c34f0d2e))))) (q (q (q (q (w 0x1d8a3d3c0890032 0x40a426c10f0322 0xc6426648738112 0x130c0df84cc90eb) (w 0x61c08348778632 0x21ee243817e90f3 0x78a43ec12310d9 0x3fc0c1487f824a)) (q (w 0x7b40d648818202 0x126a441c1e503c6 0x146c20e84cf0b9e 0x1d9c36845cf8a3e) (w 0x15a62b483b08da3 0x221613d827306a5 0x1152299c5331095 0x212e147838b055e))) (q (q (w 0x221e00d801d0835 0x11ea444c4cf0dd1 0x222e115853702c6 0x106a2f9c5f30a51) (w 0xa9c1f1488d846e 0xf8e08d87a4854f 0x14a23d2c27304c9 0x6ec0d6488f88b6)) (q (w 0xb8c199851a9123 0x12c3b942e3817e 0xaa422b47738092 0x18c30a4893889e) (w 0x17430e406380c2 0xaea02ec0630cb2 0xb6c24f4063849e 0x203616b880c912b)))) (q (q (q (w 0x1d1616b8745079d 0xeec14783a90715 0x1204236844e851f 0x226616b82b8912f) (w 0x147613b82790a39 0xdf23d7c48d0f5d 0x15d2388c3970e22 0x1a2bac14d0002)) (q (w 0x16f244dc193031a 0x55244ec193031a 0x8ac0be889f82b6 0x19d2450c1dd0a7e) (w 0x228e354800b000e 0xae2386c70d0ca1 0xb6c2d8c37d0b62 0x121c35686af050e))) (q (q (w 0x3fc0be48a5891a 0x229e00580070202 0x5fc0be803b1045 0x1f6618587d89047) (w 0x87610e821b0d31 0x1c3234cc00d1145 0x3445348a3843a 0xe0c1958322914f)) (q (w 0x1c00585729153 0x22ae331800d0cc6 0x17b614385ed0f25 0x14223bac7750a11) (w 0x131433548ad8be6 0x208a457c4cf0296 0x22b20c8c4870322 0x1bd2411c45b083e)))))))) (q (q (q (q (q (q (q (w 0x5f22e0c4c50b82 0xab423e48ad890e 0x142a458c4a9095a 0x20d413046e38dc6) (w 0xfbe1f7841484c3 0x1032459c30b0e25 0x1e3c27548b58db6 0x2136243884c8f1f)) (q (w 0x1e3c27448b788e6 0xb6417086b889d3 0xe541cb86488f1f 0x22e6427849e8c93) (w 0x17f245dc3f50989 0xd8c31a45fd850e 0x221421e46358d8e 0x221616c87468d8f))) (q (q (w 0x1f5245ec4910a89 0x1bc245fc0eb05c2 0x15542d946f185fe 0x1a941cb86408aab) (w 0x14fc24887949183 0x21e62b588789187 0x10623a9c7530b59 0x19ec15e44898912)) (q (w 0x7c40f6800a857b 0x19141d186c88cf7 0x134431246458c92 0x18439446258c4e) (w 0x9b2030c24f05b6 0x9421082bb0b22 0x1d4c1be402585aa 0x1154240847e84db)))) (q (q (q (w 0xfc01e884b0efe 0x189e157847a85ab 0x140a324c73d0571 0x133c326450389ee) (w 0x8ec11e83b88c9b 0x191e32286468773 0x199a39ec1f90461 0x116c33347539046)) (q (w 0x14dc31385389097 0x23161de865e8c4f 0x231e1b180eb0939 0xbc617882f70489) (w 0xbde00c801f0301 0x78c0ee88730a86 0x54444b48c98a82 0x146c13d8808912f))) (q (q (w 0x202428f48cb8a32 0x232c2768331047a 0x1974459866a8663 0x13b62a083bb098e) (w 0xbf617e823b05fd 0xbfe32d83590dcd 0x150c0af816302f9 0x233e16b83cc919b)) (q (w 0x1b0a468c41f0935 0x10c05d48d38502 0x12bc241843c91ab 0x15fc1ef44838956) (w 0x23660fa856691af 0x1c3246dc4310e1a 0x7dc39248dd89ea 0x237c46e851a91bf))))) (q (q (q (q (w 0x194c46d88ab09ca 0x1c94104873891b7 0x145445588dd8eaa 0x145646d86530862) (w 0x237246dc2ed01e9 0x1c36329870d03da 0x236a46fc28706f9 0x15fc0a048db85d6)) (q (w 0x204e1de881291c3 0x196c18587130ca5 0xcb433584cf1026 0x9e4331851111c2) (w 0x116c333882b0a42 0x133c169839d1006 0x15d2389c669083a 0x6cc0fd82050292))) (q (q (w 0x14a412a8031061e 0x110422184b5096e 0x1da430786030cb6 0x91c2eb85d9069e) (w 0x1d8422d87e70932 0x1c4c32e881f0cce 0xb4c33086570c96 0xefc288841d099e)) (q (w 0x9e421d812d065a 0x138c33782eb0cd2 0x198c05f84dd0cd6 0x84c329412d8cca) (w 0x4b431e80f10caa 0x198c1df82e307c2 0x1f9a096c5110a26 0xa6c333876108b6)))) (q (q (q (w 0x18f436680ef0a86 0x19a421d8713021e 0xdc4120837705a6 0x13743bd84e30cde) (w 0x204c32d824f083a 0x4b432c823d065a 0x102a077c6650a1e 0x199c3b0858f0b8e)) (q (w 0x5443274149849e 0x128402e88ab08a2 0x3bc17c84310946 0x3be287812d09ce) (w 0xab4327848d0899 0x3bc178824500ba 0x198c15b82bb0502 0x4b432c827905a6))) (q (q (w 0x194202ec77b0a1e 0x68c04c81cd03c2 0x46c18584b90682 0x20c4002826281df) (w 0x204c1de832d0646 0x17d4077840e839b 0x164c2ca85e50b42 0x3bc02e814881df)) (q (w 0x19ac0e6865b049e 0x10741bb84cf05a6 0x199428882790a26 0x176287812d0cb2) (w 0x3be31e80e70c55 0x1954290822f0e0e 0x5260b088aa825b 0x1404581df0255)))))) (q (q (q (q (q (w 0x15cc3bf817e8257 0x21bc2b941cd8246 0x2fc035806d074e 0xefc33187c305a2) (w 0x19c43940bf852a 0x7860c081e303ba 0x7ee16485430595 0x18c214dc1f303b9)) (q (w 0x1a12164c6b306be 0x13d4280869506be 0x196a165c67f0c5e 0x19b2168c8a30a02) (w 0x18ac10d82d106be 0x13d445142d18436 0x9e421f42d185a2 0x8c40e9817a85c7))) (q (q (w 0x22ac08d875085e3 0x6640b083f70ebe 0x198c1168231030a 0x15cc0a782f085f3) (w 0xbea178c18d0146 0xbc403288ad00d6 0x28c0e9810b02b6 0x22ac0c6822f06a2)) (q (w 0x1fac12382f903da 0x19b41af865b069e 0x914199832b1042 0xb4410d86630c56) (w 0xb4c1f087b51146 0x1d4a178c35707ca 0x1dec335845509a2 0xee41a7871d0702)))) (q (q (q (w 0x56c0b3865b0cde 0x22ac1af820b041a 0x7cc0f681ff0cda 0xd5c118822f03ce) (w 0x104c2a242f98cca 0x63445581ed045a 0x8fc315866905f2 0x7cc2b3423f8e9e)) (q (w 0x9e4137823e85f3 0xf941f082f105ea 0x228c168821b06ae 0x8c40e28148847f) (w 0x5260f9851b045a 0x18ac32d835f0cda 0x86c1ab823f077a 0x1b8211fc8a305a2))) (q (q (w 0xd6c36542f186b2 0x1af2178c2f10c76 0x1e1432f430f8c66 0xd5c11f81490cda) (w 0x52645182d10436 0x64c11fc1f10461 0x1c9445181490657 0x12fc04881ac8293)) (q (w 0x9e44044333837e 0x21ea1b8c3df11ae 0xe0613c843b094e 0x1512136c28104d9) (w 0x90417d43e1891a 0xc3c35f42fb847a 0x7cc33642f185e2 0x32c32f822b06c6))))) (q (q (q (q (w 0x32e31580bd01e2 0x19bc24f8395109d 0x208417c84e5083a 0x197c1b182e10cda) (w 0x2f4455866901e2 0x61406b83570c56 0x32c0c681990326 0x86c16888a30292)) (q (w 0x65c30a40bd8e4a 0x86c06580bd061f 0x2f639281491146 0x772065c2db056d) (w 0xccc38f4455837e 0x2f432e44a186a2 0x9fc03d40bd8436 0x124408f88090702))) (q (q (w 0x65c0bf817b090e 0x10401a803b01ea 0x29405185730172 0x20841e084050942) (w 0x19b432d81f305f2 0x197c1ab836306b6 0x116c40140358c56 0x199c1c882db0173)) (q (w 0xe14334866f0cb2 0x64426d8493091a 0x6b42a280410086 0x6fc19985730b7a) (w 0x77c08f8123011a 0x236267866303c6 0x21c05480030175 0x208417c841d011a)))) (q (q (q (w 0x196c1af866d03e6 0x912046c62b06ae 0xe0c1d4834f04e6 0x6461dd83df08ca) (w 0x5ea1c1c4910eb1 0xe04232c11f0326 0x10401d81910706 0x128405280a30ae6)) (q (w 0xeec0f9882105f2 0x52c2f141918cc6 0x19ac3b087c70bae 0x68c43b81bf093e) (w 0x77445582db083e 0x89c0c686590cd2 0x124c24381850452 0x1ebc0c1817b07e2))) (q (q (w 0x199433680f30c2a 0x1512232c4650706 0x12e61dd84a782e6 0x1c7436d87610819) (w 0x1bdc24c82470bae 0x12fe20f866708b6 0x1e2c20684590ddd 0xe1418c83150ec2)) (q (w 0x107c25f866f0756 0x121c32c866905b6 0x12e40bf8493091a 0xe0c33284650236) (w 0xeec02080430076 0x19b407986150cc6 0x28c04783508087 0x2340c880430176))))))) (q (q (q (q (q (q (w 0x3cc07883bb0c2a 0x86c1ab80bd006a 0x1c940a488a305a2 0x1fac0518572806b) (w 0x294441404386a2 0xc6418d85730246 0xeac33740438086 0xb6c13784bf07be)) (q (w 0x121c32c82630cd2 0x19941de8493091a 0x23608d81250a8a 0x19bc2e283ab0ba1) (w 0xb6c20f84bf081a 0x196433387610cd2 0x1cd4249848d090e 0xef408d81250cca))) (q (q (w 0x5ea05ec3190cd6 0x11ec022803f031a 0xeac3c5838b0552 0x14a20c8c487091a) (w 0x116c25a826f8e0a 0x644337814b0402 0x121c33387610cd2 0x86c3358663091a)) (q (w 0x19920c8c3030a8a 0xc5405e8191117a 0xef4021866d0632 0xa441c340bd8436) (w 0xfc23241918752 0x2341de838f008a 0x10c00180bd069e 0x3cc07886150c7a)))) (q (q (q (w 0xd8c32d865f077a 0xb441ab866d06be 0xd439281491146 0x204a046c21b0c56) (w 0xafc022803f0706 0x9141d383df070e 0xbe41a7819104e6 0x5cc11540bd8776)) (q (w 0xdc429981918a8a 0xc5419981dd024a 0x198c02180bd0632 0xeec17c882103e6) (w 0x22c09180a88087 0xccc0ef81dd017b 0x93c39b86588523 0x93c06542a9881e))) (q (q (w 0xe3c32c86690502 0x16642a28493090e 0x49433282a90b96 0xa72065c21b0236) (w 0x1e840018493091a 0x2240548545071e 0xa4406581e303ba 0xeec30a80430cb6)) (q (w 0x20840f9821b01e6 0x1fc2065c2f9083a 0x103215fc34f04e6 0x12d408d85e90b92) (w 0xccc335876103ba 0x199415f83030632 0x133c249848d0922 0xf042a283c1083a))))) (q (q (q (q (w 0x32c32f835b0cb6 0x2340f9882105f2 0xb4410d83570c56 0xd439281491146) (w 0x236376840c806b 0x32e11387ab0421 0x136c065889d0455 0xc560eb81bf035a)) (q (w 0xdc60c6820d0455 0x6fc26d81ad001a 0x185417088b88707 0x8ac3348185032e) (w 0x215432c43a78e72 0x59c45343a9919e 0xea433484310956 0x182c38483cd05a6))) (q (q (w 0x7fc11381c50a56 0x198c06b8395074e 0x5f21d3c41d099e 0x1d940f0803d807a) (w 0x83407a88ab023e 0x78633782270e0e 0x8ac0c9818d1155 0xe9c33784e503c2)) (q (w 0x2e20f0c1f30cbe 0xc8c39d866f072a 0x28c199832d05ae 0x196415f86670cd2) (w 0x121c24883f50942 0x7842a18493091a 0x208417c84cf083a 0xd6c336865b03e6)))) (q (q (q (w 0x18ac1ab865f06c6 0x17b433440b98cba 0x123424386590cce 0x99c15d41e18926) (w 0x200c0c4807308be 0xa2a039c2db112a 0x127c22d81890b1a 0x116c2e742679006)) (q (w 0x99c13580750b16 0x18042c8835700e6 0x1ce29586090aa2 0x12ac2bf84dd00b9) (w 0x10a40e2821102ce 0x1cc33481990e72 0x12c04a832703c2 0xe7c1be804d0092))) (q (q (w 0x156c2d380c7018a 0x804295860d0c02 0x192c3318521073a 0x18f405a86610cae) (w 0x12620e84cf0436 0x12e28a820d0e71 0x78c0ee80890359 0x47c1b888aa809b)) (q (w 0x19bc26d84e5009a 0xd5c41082f90092 0x3c432e862b01ae 0xd405c80f30c2a) (w 0x1c9410982d11146 0x22aa024c21b0292 0x77202ec04d023e 0x6fc1158073894e)))))) (q (q (q (q (q (w 0xef410d805d038a 0x9d43f8407586e2 0x64c0ee8333069e 0x22ac2498491023e) (w 0x86c03a84e10fc2 0x5ea03ac371077a 0x7f415c814700b2 0x16bc2d685530b2e)) (q (w 0xb6c143830306fe 0x196433386690986 0x121c1fa81a303fe 0x7741158493091a) (w 0x17408f81930fc2 0x3161b8821b1156 0x31e0d488bb0fc1 0x9041d7847b0a79))) (q (q (w 0xf7c1f5853c84cf 0x1d842e1889484d7 0x95c3328659083e 0x91c13583b304b6) (w 0xef433182671062 0x31c1f081850cd2 0x31446e82090456 0x19b432e837100ea)) (q (w 0x151203ac3bd0436 0x19bc1ce820103c2 0x196c1de8075018f 0xd5c024866d06be) (w 0x2d407986150c56 0x228c05c80f10c7a 0x1c940a4821305a2 0x12601a821b0cba)))) (q (q (q (w 0x5f4252814f00dd 0xef412f81250302 0x18f405a80c683c3 0x196c1de865d01e2) (w 0x1240f9866d06be 0x1c9401a80b90c56 0x86c16888a30292 0x78445b40c78426)) (q (w 0x1a2c1bf41e1890e 0x96e2c885a7056e 0x17bc24c86050a11 0xa1c20f825b0bae) (w 0x1964333866505b6 0x1cd4249848d0922 0xef406381e10cd2 0x19b4455835f0cb6))) (q (q (w 0x8a411281ed03e2 0x2d402481e703e6 0x3cc07886150c7a 0x198c315865d0172) (w 0xd5c0a48725006a 0x228c168821b0426 0x81c45540358eaa 0x54c37d40498416)) (q (w 0xf601e81808173 0x133202bc2b100ad 0x13e443a40c789e2 0xd3c139851e8293) (w 0x93c3e841e189e6 0x97e248881a84b7 0xfaa133c3ff07e5 0xd0c18f416382c6))))) (q (q (q (q (w 0x23e04788a884d7 0x20e213ac4011011 0x13d4405428b89ea 0xb4627c88768563) (w 0x2082191c00d0b79 0x45445b432789ea 0xe9e13b883c869f 0x2e21d4c5431185)) (q (w 0xdbc0f040b9891a 0x69611a81a483c3 0x117a11ac7671195 0xfe4212436f87f6) (w 0xece24586d8875f 0xb521f5c3fb10cd 0x92c01242d58076 0x73624681cc804b))) (q (q (w 0xea21f9c3c30f89 0x45442643a98926 0xece1e183b2884b 0x15e2012c3650049) (w 0x2840da80fb005e 0x12d41bd83790106 0xfa418588590976 0x20e3548698805f)) (q (w 0x3ee45181231085 0x2ee00180050175 0x5ea0dac3a506dd 0x94415d4379913e) (w 0x13f445e405b80b6 0xd405a87d884a3 0x59c453863e88bf 0x119625684ab0802)))) (q (q (q (w 0x18641f282d90d11 0x12bc241807f04f6 0x18fc341816502ce 0x11942a18487090a) (w 0x8bc3d881f103e6 0xb4c45182190462 0xe8c38483ca80ff 0x82411544838bf2)) (q (w 0x8042dd448583da 0x12860af81548917 0x12be30086db081d 0x1282245c0350915) (w 0x1d82250c17d007a 0x17bc36d840d098a 0x19b411e850d09de 0x7b40ea81cf087a))) (q (q (w 0x12411581e703e6 0x49408f866507e2 0x228c01a84a10236 0x122c31e841d0eaa) (w 0x12e610d84590cde 0x229c25fc1ed0455 0x13be331804909c7 0x112446486ff0fd9)) (q (w 0x10ac219806b02fa 0x13bc3b281f1023e 0x12e416c846d0cb2 0x122c31e80ed0c2a) (w 0x12b403f80d71146 0x1d5424384ab08b2 0x10ae10d866f05a6 0x140403787a5058d))))))))) (q (q (q (q (q (q (q (q (w 0x77400c854109fe 0x8ac10881bb03b6 0x7c40f688a68867 0xf4224843289e7) (w 0xc9a219c18102fa 0xee446b437386e6 0x13f611e83bf07e6 0x196c296824f095d)) (q (w 0x1fdc46b85010722 0x107410d86631146 0x121c2558459095a 0x52c27644af8eaa) (w 0x1314095865b0cd6 0x111c2578541077a 0x13f432c806f02fe 0xc4c21e823d04f6))) (q (q (w 0x18f4100857306e6 0x6ec0e2846b0cde 0x46c11582110222 0x10cc09286650246) (w 0x12ac236866309e6 0x1d544518487095a 0xef43ef412b8436 0x99c2a243138a82)) (q (w 0x235c1dc82d5095f 0x10f411e827b0626 0x240a9837302fe 0x10cc09281230256) (w 0x8440e281bb0222 0x11b423584f30456 0x12b410d86631146 0x4ae3aa84870956)))) (q (q (q (w 0x59c1dcc23b08f9 0x75427a822b087a 0x1284092811f0a8a 0x11ae4518755090e) (w 0xefc32e85fd0cb1 0x199c235821b0776 0x3cc078863d0256 0x86c337842b0cbe)) (q (w 0x12ac22c84ad00fe 0x1fe1698755090e 0x1c34250811f114d 0x12ac03f847308d2) (w 0x86c3aa8663090e 0x1fe39282d31146 0x229c11581bb03bd 0x20fc3b1442b89e6))) (q (q (w 0x5fc08a815f0bbe 0x121c0c081250eca 0x6b4002812889db 0x100420184a88253) (w 0x143e0ea854489fb 0x1d8426783030991 0x17d4208850b0672 0x46c0e786dd0b42)) (q (w 0x11b4250859507e2 0x101c12787630576 0x79c336807f006a 0x13cc276805903e2) (w 0x1d5410d8663090e 0x12aa288c8a30e4a 0x57c037822f00f2 0x4940be803d02b6))))) (q (q (q (q (w 0x196428886650a27 0x198c24384f309da 0x228c39287550436 0x8dc161841a8a23) (w 0x5440af81ab0956 0x121c092817d03ca 0x19ac18b84c88a2b 0x197c17f84cf0296)) (q (w 0x19b433182eb05ca 0x197c1df846a85ff 0x35c17f84ad0972 0xfc4250822f039e) (w 0x1d8c1a7846d02ce 0x144403585730a2a 0x7c40f3807f0cb6 0x198c24384f309da))) (q (q (w 0x228c39287550436 0xd54194878285ff 0x12b425082c305ca 0x14543b186c708da) (w 0x198c03583c50ae6 0x12e446242c3890e 0x86c33187630d8e 0xb963928755090e)) (q (w 0x1e8c17a826306a5 0x22bc37342f5877a 0xb9425682f50cbe 0x128411781cf01ae) (w 0x11b40b3847507e2 0x1fc01a8763069e 0xbfc16181e70cda 0x198c24384f309da)))) (q (q (q (w 0x228c392875503e2 0xbfc16185130436 0x121c27984ed03e2 0x1c943aa821b0cc6) (w 0x12843b142c39146 0x13fc13381d5112e 0xf3c32f42e5890e 0x151438483d705ff)) (q (w 0x35c20e850d0bf2 0x57c11784a90956 0xb0c091817d02b6 0x79c336807f006a) (w 0x7c424384f305ca 0x1c943aa821b0cc6 0x1c2417f42c39146 0x143403785f9094a))) (q (q (w 0x12ac06b841d00f2 0x56c0af822f0952 0x640e9817d007a 0x79c27984ed0586) (w 0x1c9403f88a3006a 0x19b43aa84870cc6 0x1c6c21242c38436 0xbfe243816702b6)) (q (w 0x121c092811f0ec5 0xb04257844c862f 0xf40c0806f058a 0x76c27d8890858b) (w 0xca6002801903c6 0xf403c8155058a 0x12ac18b818102fa 0xb1617f84870cc6)))))) (q (q (q (q (q (w 0x3cc25682eb00dd 0xf3c283865f083a 0x182c30387090dba 0x13ec335814b0a52) (w 0x19bc19488c90a8a 0x60401e84a108d2 0x19b4243807f006a 0xb1422c81ff01ae)) (q (w 0x1d5416182310456 0xd5610d88a30e4a 0x102432e83110969 0xae415d867905aa) (w 0xbac1eb865900de 0x107421084ad1162 0x164430786dd0a0e 0x52c29486010c0e))) (q (q (w 0x192c01a866b0ef6 0x48c0ff866d0cc2 0x3cc30a81250cca 0x1c3433788410cbe) (w 0x116406b8663114e 0x47c277863d058a 0x121c11582ff06aa 0x8c403f88a30eaa)) (q (w 0x16410d87250586 0x10861eb854485ab 0x12b409583b90879 0x210432f80f3024a) (w 0x198c453870d0cde 0x18f4162845901ae 0xbfc1aa811f09de 0x228c3aa84870456)))) (q (q (q (w 0xb0c118821b00fe 0x13ec210412b8e4a 0x197441d865a8773 0x1514437859d0a02) (w 0x54c22486010ae6 0xb540a5817f0a52 0x11f432c83b90cd6 0xab417583db07ae)) (q (w 0x19bc420865f0256 0x13bc453863d0e1a 0x49408f81230cca 0xbfc162845906aa) (w 0x8c411580d703fe 0x1fc45180350586 0x121c10d86630e4a 0x121c210412b8eaa))) (q (q (w 0x8c427a8755055b 0x1c94451812b03e6 0xb1603c80f48587 0x1d5402e84ed0416) (w 0x86c161822b09ea 0x228c09581f30462 0x28c32d405d8e4a 0x1d840a9824f0ae6)) (q (w 0x103c206817f0cb2 0x3d4332807905da 0x7c20e84290236 0x81c215851903ba) (w 0x44408981c50376 0xf3c2d986db00ba 0x1fc01a82c30cbe 0x1d54243821b0cc6))))) (q (q (q (q (w 0x8c406b822b09ea 0x1c94451812b03e6 0x197c1ea8544803f 0x18f40e2848b064e) (w 0x59c27784650cde 0x12ac218804b08b2 0x121c10c821b095a 0x35c11584f50eaa)) (q (w 0x228c09581f30462 0x13d4156404b8e4a 0x22ac16284ec80bb 0x12c02e84310092) (w 0x8c410d87550456 0x1c94451812b03e6 0x136c294866e855b 0x12a428c8459099e))) (q (q (w 0xb1643281dc8587 0xab433281c50376 0x180c161841d0852 0xf3c2d985b50db6) (w 0x12c00f805d0cbe 0x8c411580d703fe 0x121c09581f309ea 0x86c03f87250eaa)) (q (w 0x9d200fc8a3006a 0x146428e81dd024a 0x12e27a81c50376 0xca402ec0890ae5) (w 0x60401e81e303ba 0xe742f6866680ff 0x1bc32e80b9016a 0x3cc1df83bb0cb2)))) (q (q (q (w 0x7c33487250eaa 0x197c09185450436 0x47c024863d1066 0x1fc0928235099e) (w 0x7fc00f84f50eaa 0x7cc11880d70456 0x86c01a87251146 0x71410885df02ce)) (q (w 0x8d402484db0cde 0x8ac03f8125023e 0x86c3aa872503e6 0x4ae45184f5003e) (w 0xab627a81250469 0xb0e18183e70991 0x22aa16ac45b0885 0x47c0e28331041a))) (q (q (w 0x1d5403f82ad024a 0x1c940f9883f0da2 0x141400f821b0256 0x192203fc8a309ea) (w 0x116c32e8529050e 0x136c199866f071e 0x2a2095c21b099e 0xc9c1a1c4c30686)) (q (w 0xfc30a82db0256 0x6b42b980650076 0x6ec33486670cb2 0x78c0ee83290112) (w 0x123424983f502f2 0x7cc2a184f50436 0x1d5402c81ff1146 0x5e61cb845e8257))))))) (q (q (q (q (q (q (w 0x5540d680030685 0x5ec04481bb02b6 0x13d419382ad03ba 0x1bc21a1c1f3107e) (w 0x3b406781e108f2 0x11426d84dd01e2 0xc54199815b006e 0x8c40ee817b009a)) (q (w 0x141427a81f30da2 0xd56051883f038a 0x116c0a485fd0cb9 0x18f41b8866f0662) (w 0x47c0eb80491156 0x28c052857306aa 0x141427a86d10a86 0x196433384910cd2))) (q (q (w 0xd0c0e2821b0926 0x4ac3aa848d07ea 0x20fc00f807f03e6 0xa4406341499146) (w 0x46c0eb84110ec2 0x1d5445181f309ea 0x26419f85a30b92 0xa4601a821b0cb6)) (q (w 0x22418a888f0e0d 0x167c301829103ba 0x52432d824f067e 0xd404c8343099e) (w 0x141427a86d10426 0xfd4334812b03fe 0x123433384910cca 0x86c3aa84930cb2)))) (q (q (q (w 0x228c41f81f30462 0x1e7a095c01f00fe 0xadc17c865d0502 0x103c16d841d0b1e) (w 0x3cc2c886db0c2a 0x93c294865f0c02 0x19bc32d845b1066 0x1241c183a90c7a)) (q (w 0x47c0918333099e 0x78c0ef811b055a 0x199433386590256 0x19a4248848d0926) (w 0x1b440ff80d70eaa 0x86c0f9883f0462 0x13d4282801f006a 0x1fe03f85431146))) (q (q (w 0x4ae27a82ad03c5 0x22f203fc07f0e49 0x20d421f414989fe 0x206432e4291882a) (w 0xae437982870cbe 0x17bc2fc85910e12 0x196420e82db0a1a 0x19a4336862b0cce)) (q (w 0x19c036874f0c2a 0x8dc0d58101003a 0xa441ff84f302a2 0x78c0f281e703e2) (w 0x1fc00f80350436 0x5f445184ff0e4a 0x12440c08059007a 0x35c371865e862b))))) (q (q (q (q (w 0x1514117839107a6 0x110c22d866f0a76 0x133c28585ef0ed2 0x19a43928035098e) (w 0x1fc10d866d003e 0x57c1f382370cce 0x22ac148815102b6 0x22c0f381f103da)) (q (w 0x64439810103ba 0x5f401e8147062a 0x86c27f84910302 0x1c9403f801f1146) (w 0x78c3d381dc862b 0xfc40a884f30667 0xf40be818107fe 0xf419981808687))) (q (q (w 0x7b40f888aa8667 0x196c3cb865c86ab 0x2ec1278281050e 0x164407882bb0572) (w 0x197c28685ef045e 0x196445f841f05b6 0x19b431586650cce 0x19c03686150cd2)) (q (w 0x1fc00f80350436 0x56c08080590e4a 0x228c10d835502a2 0x1332080c1e70e4a) (w 0x4040d581e50116 0xf40be81810666 0x228c39283150686 0xcec18382388203)))) (q (q (q (w 0x28c07b865b0ade 0x2bc2b9813304d2 0xd410c80990032 0x198432b88a3042e) (w 0x1e02099c0150436 0x35c09981e50346 0xa7c22d866f045e 0x183c20684450886)) (q (w 0x15642ce86db0ed2 0x1f9428685fb0bde 0x19ac3b08667083e 0x19a4336862b0cca) (w 0x7c45180350436 0x57c0f3872500fe 0xf418a815102b6 0x4040be81470302))) (q (q (w 0x86c0f881ed1156 0x172080c7251146 0x4040f181dd0032 0xf40c088a30436) (w 0xce4259840a80bb 0x5e414a865c8203 0x83c22c863d089a 0x20442a8814b0932)) (q (w 0xd43df82e10b72 0x19b400f86690e4a 0x76a099c07f0436 0x7f442c81a30132) (w 0x16bc2d585530b42 0x9a0bcc8a3006a 0xa0416382e7086e 0xc2c05a817906fe)))))) (q (q (q (q (q (w 0x51c3dc80bf0cba 0x3c431e81ff0a82 0xca403781330cbe 0x19b420f86150302) (w 0x199400f866900fe 0x19ac280865b062a 0x5f40ad815509f6 0x99c11580d7007a)) (q (w 0x17439282311146 0x22cc32e41798436 0x824337814b0766 0x3c431e81791156) (w 0x185403781330cbe 0xca411880d704ce 0x8ac0ad81550302 0x19ac01e817d0e4a))) (q (q (w 0x174280865b09f6 0x1fc336841f1146 0xc54332801f0cd2 0xb5c3a341338436) (w 0x196432f824f02f3 0x196c099887101e6 0x8c406b86690cca 0x1c9400f80350436)) (q (w 0x14040c08059062a 0x19ba099c8a300ba 0x17bc37e876905aa 0x14343b0866709d2) (w 0x107c0a8815b02be 0x19a433686651156 0x1fc00f80350436 0x79c0f881ed028e)))) (q (q (q (w 0x5f402e84fb0266 0x17618a87251146 0x93c20f876f067d 0x7f616b825a8267) (w 0x56c0aa80030151 0x79c0ee822b0112 0x228c01a865b0266 0x19b400f86690e4a)) (q (w 0x26410d865900fe 0x203422d870684d3 0xb5606b865f01ea 0xf743d185310565) (w 0x2d403a80c507b2 0xb54078863d0196 0x150c10980350c2a 0x196424686670cc6))) (q (q (w 0x1fc336841f0926 0xc54332801f0cd2 0x14fc45181dd0376 0x197402e87250456) (w 0x2d438840758436 0x3b432f863d05ae 0x1974143807501e6 0x8ac0dd81ad0f2e)) (q (w 0x14fc39288a303ba 0x1234333801f0cd2 0x174249821b0cb2 0xdc022867b01ae) (w 0x2942b98041029e 0x228c0bd82690146 0x124c246853f0e4a 0xc54332866300ba))))) (q (q (q (q (w 0x1edc2fb40418436 0x89428688ab02d2 0xd40f381f103da 0x7c33487251146) (w 0x1d603f821b0cda 0xe641ce86dd09b1 0xae42d885950736 0x197431e8287016a)) (q (w 0xb54258879701e2 0x77411581bb035a 0x185416d802500ea 0xec01f803300ca) (w 0xd4051862b0ae6 0x14fc39288a30426 0x123433386610cae 0x19b420f84930cb2))) (q (q (w 0x199400f866900fe 0x5dc02c821b062a 0x1d6020801900ba 0xb6c32f80f30c29) (w 0x62c24f40c585ae 0x16e42a585510aee 0xf3c0f581e908ba 0x197c31587d5101a)) (q (w 0xd410c861501e6 0x107c330864b0426 0x32e10d80c501ae 0x133c33782d50a6d) (w 0x2034408845908b6 0x19a410980350cbe 0x1c406b821b0cb2 0x22400c80a880e3)))) (q (q (q (w 0x78c0ee804100ea 0x10602e853f1146 0x197414380b506f9 0x19bc29d83910756) (w 0x154424c845908b6 0x14342f785f70b4e 0x18f402081e7044a 0x314065807101e2)) (q (w 0x12343338725006a 0x107c02e84930cb2 0x7c334807f0cda 0x10610d83150cca) (w 0x197c038c3910f9d 0x116c38c87930932 0x83430185510cde 0x143445585f10bee))) (q (q (w 0x1ec40f381f103fe 0x107c0208231045e 0x19b433286670cb2 0x150c24684930cd2) (w 0xd410d831500ba 0x1c9403f801f1146 0x5941b580168083 0x18541de822f06a6)) (q (w 0xb4c16b82db0cbe 0x1f4c1538450802f 0x19bc22d8667091a 0x56c106836b06ce) (w 0x198c1de822f06a6 0x5440b4405d88b2 0x116c02480550cce 0x4b4073866f0c7a)))))))) (q (q (q (q (q (q (w 0x197c37983cf0c2a 0x5c24c845900ba 0x84c01a824f0cb6 0x17e438485f70aa2) (w 0x103c123840d07ce 0x107c08d85ef0db6 0x7c334807f0cda 0x7540e981250cca)) (q (w 0x1c940f688ab0c56 0x86c4518041023e 0x116c0a88666802f 0x4b4034866f02fe) (w 0xd437983cf0c2a 0x86c00f86690426 0xaa432d40558926 0x15432f83bf00ba))) (q (q (w 0x1c242fb85510932 0x91c20683e70bf2 0x46c2f786db081e 0x22ac31581d503a6) (w 0x196408f872503da 0x19a420f850d002e 0x1040928665003e 0x1fc33680351146)) (q (w 0x57403e40558436 0x1bcc30a806902fe 0x15416987410cbe 0x22ac00b86590926) (w 0x1c940f681d50c56 0x14342fc8709023e 0x1fc336841f006a 0x494332801f0cd2)))) (q (q (q (w 0x8c410d88a30082 0x5e39287ef0e4a 0x1ba408c81b701f9 0x1f5202ac5b70dba) (w 0x3c432f862b0f92 0x19b406b811f0092 0x104092866500fe 0x19a400b80c51146)) (q (w 0x17610d8725003e 0x8ac03ac2091155 0xfac337807d86e2 0x1434125813503ce) (w 0x154436e875d093e 0x16cc2dc85b70db6 0xd41e78811101a 0x195c06b811f0236))) (q (q (w 0x1fc336841f0c96 0x228c02081250cca 0x7c3348017018a 0x212a065c21b0e4a) (w 0xdc40a7866f039a 0x1c7c11581bb1156 0x5a207ec009023e 0x894455814f00a6)) (q (w 0x13043bd405383da 0x3f6092871f01fa 0x14c37587a30ba9 0xd422c80fd03ce) (w 0x198c00b811f0236 0x199403f866d083e 0x7c3348041024a 0x228c28087250436))))) (q (q (q (q (w 0x1eec32e4053877a 0x6b41b883190cde 0x8ac0ff81bb1156 0x1b7428681e70e3e) (w 0x12642ec85db0c06 0x47c01a879500a6 0x1fc336841f0246 0x31402081250cca)) (q (w 0x18f400f8669002e 0x228c280872500ba 0x1964065865f077a 0x1312029c0090436) (w 0x1d8207ec8a30a02 0x133c07e811987c2 0x1b7420686e907ce 0xd42eb85db0db6))) (q (q (w 0x1fc336841f0236 0x7c33481250cca 0x32c32f83bd0a02 0x10445181d70436) (w 0x1d61b8807481fb 0x19bc22d80b90ccd 0x3f424c845900ea 0x47c02981d30456)) (q (w 0x199403f866d083e 0x3144518041024a 0x196400f8669002e 0x8ca029c7250436) (w 0x169c1bf839f0732 0x1bac2f7824b04a6 0x19740f380b50a1a 0xc0c048831b0e3e)))) (q (q (q (w 0x15cc04080a30f2a 0xd428083bd00a6 0x198432581230236 0x199403f866d083e) (w 0x19a44518041024a 0x197c02e863d003e 0x14e10d86590196 0xadc15d802d0001)) (q (w 0x2840f48599020e 0x61c0c485cb013a 0x1d7c3ae874d0dd6 0x1854029865b049e) (w 0x32c32f80f30c56 0x1c9401a8659018a 0x192c32b80170236 0x1fc336841f0cc2))) (q (q (w 0x228c02081250cca 0x610d801f0cd2 0xe7405883890cb9 0x32406183030722) (w 0x156c2d287730672 0x172c04e80a10156 0xd43ae874d0b9a 0x107c330864b0cae)) (q (w 0x19bc33681e903d6 0xb7443c40538436 0x13541f584990936 0x107c2eb85ef0dd2) (w 0x19ac27d82a880bb 0x19b420f88a30296 0x6d429540818436 0x1ba42f886030a52)))))) (q (q (q (q (q (w 0x93402e86db0102 0x7fc03a866f00a6 0x79c0f581e90456 0x35c08f811b006a) (w 0x19a4330864b0cae 0x199403f866d003e 0xefc4518041024a 0x3cc30a862b0002)) (q (w 0x5c39280f10c7a 0x2fc32e40538436 0x208c2a78667073a 0x124c33780810402) (w 0x1b6c3758247077e 0x107c01a850d0bde 0x1f202ec21b0cda 0xefc249811f0a1e))) (q (q (w 0x3c431e805300ba 0x1fc00b811b0e4a 0x228c02081250cca 0x410d801f0cd2) (w 0xe5c1e1865c80a7 0x3b4034863d059e 0x1efc1e582d30c2a 0x17e41238709079e)) (q (w 0xd410d850d0dd6 0x176249841f01ae 0x1a432e83c3059d 0x91c1698615072e) (w 0x1d741e787bf0796 0x17bc2fc86db0e12 0x1d624980350436 0x11842d980551169)))) (q (q (q (w 0xe8c24583cb08b6 0x20620f80350402 0x1d404081b10c55 0x192c32b80d7006a) (w 0x1d602e821b0cc2 0x1d7424c824d07d5 0x16cc2dc86db0aa2 0xb8437981eb1022)) (q (w 0x18f407686150c56 0x79c03e866f00ea 0xd4029865f00ba 0x35c08f811b0e4a) (w 0x107c3258657002e 0x494332807f0cda 0x7c33488a30082 0x15200bc0010436))) (q (q (w 0x12640c3845b0a46 0x1b6c2a8840d093e 0x7ac40885b30b72 0x185431582e10de6) (w 0xd403a863d01da 0x1984325865701ae 0x1cda00fc41f0436 0xf1445180418a02)) (q (w 0x410d80170cb6 0x5e2b780f68003 0x76a000c0010ea9 0xc3c3924053834e) (w 0x1d54000821b05c2 0x1d6185874880ab 0x216c37487910cb9 0x1b6c1ef85a50bde))))) (q (q (q (q (w 0x99420782710b96 0x46c0b882cf048e 0xd400281a703b6 0x63445581ed05a6) (w 0x19641df84930326 0x1c940cb861505b6 0x15432f87550002 0x140432d84fb0cd6)) (q (w 0x199427a866d083e 0x1f610d88a309fe 0xa5c14a887d0ae5 0x15ca03fc493059a) (w 0x14e2040c06d00d6 0x52c31e8209076a 0x1d42c480b5099e 0x91c140865d0616))) (q (q (w 0x20416782cd00fe 0x63445582d3006a 0x19641df84930326 0x1c940cb861505b6) (w 0x15432f87550002 0x13ec33584ff0cca 0x140432d84f50cda 0x52a03ac21b1146)) (q (w 0x1ba422c84cf106e 0x16742a885ef0936 0x22ac0c280350b46 0x1d543928193031a) (w 0x107c27d866b0002 0x13fc33284f50cda 0x19ba03fc21b1146 0x199c14083ab0ed6)))) (q (q (w 0x197405f82c70712 0x1fc19f8859048e 0x1f404c80870116 0x19ac336865b00ea) (w 0x13ec27a85010cca 0xb4c451803509fe 0xb6c32c83bf0926 0x439281970c2a)) (w 0x86c02a865f0eaa 0xeb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1441851),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,14462490573459618586630),(15,2308389855115310644905547201941573699585384486),(17,693282995252667918627511648273),(18,36573806428446221117038606),(19,574464631308591724591334948998),(23,2268352339660451890939053325606752926706107784534572679193),(26,729147),(30,1071953480082833547),(32,999917328669270191),(33,338962115778209539621372971454697798058014),(35,65893910419300776770896011),(36,869298643206905886),(37,616566682824886558957763993775),(38,9076888056542275207334),(41,6789226077373867409555),(42,62128917192763),(43,1067447679351627914),(45,12322816898391328563207),(46,281785870985755692748975667365402621968422),(48,279805581965369832402776670225),(49,12322888959833724805134),(56,1013431972687224913),(57,74357129089431369982288047),(58,135797269995579),(64,932341339932188702),(65,98967590600762),(70,1715928639545819174),(71,133055739748507),(91,8966117539901095518355),(93,10470252679),(94,7896156823686122627223),(99,1121529913046352050),(116,12987016787981905403921),(119,85768416796702),(123,10846928735012546469894),(125,9076888051592258011271),(127,91819019944070),(128,7261949424459492655176995520045126),(129,98416089710726),(130,124804368777350),(131,14905419600110310195234),(132,92918531571846),(133,95117554827398),(134,99515601338502),(140,74357867130326701124116510),(142,14610325769466728251436),(148,73148498399705322359160999),(149,75264635363083714307678358),(153,299615645461891783585207615510),(157,1071952929991278631),(160,41875732796355807458372374233542721736),(162,1657439569421631592),(164,127008492675247),(165,1135043453391888414),(166,10994520702001000833034),(170,128654404575370),(172,128654740119690),(177,130307833077937),(188,34155733468823776454246414),(200,74357129129966515810328743),(210,282280555275775397087943393298),(216,13872496541112807530521),(232,609140252769539136429791568023),(240,9187478466036227449016),(253,936862535504150670),(254,279805582297415733729370046486),(270,1490975),(271,47),(282,75264709168105197135134887),(283,16242262243),(284,14499591248083033849922),(287,869295345208991904),(296,127008492937391),(301,255044967790932805512935505942),(303,133606166741167),(304,4990062091780815740251610667073670),(307,16577749175),(309,119861331779735),(310,61356379956222994671681550),(311,1670904189016703036),(314,1080992019110232231),(325,1139547610493149365),(327,1058469622188712090),(328,614092617278964055144869986470),(333,9187586540330844307622),(337,129661279064764051601571852),(338,1026940026280878283),(341,125359158403281),(342,75264635363083714307678375),(344,1121529911972389045),(350,27808651527896491276943374),(351,609136927743901839185151672526),(353,9076897096176786759763),(354,7261711778360067361743517525016679),(356,136345415245882),(357,1112484771445260334),(360,1094498968963571893),(369,1117024664621293736),(370,41211078221260508556003622977206067368),(376,136354475982937),(378,334877896709095246146440566453944355831942),(379,1071953480082710663),(380,1121523865061171383),(381,1080981022584717456),(382,1080987069898670224),(383,74962292998031483535220909),(384,1080987070167130256),(386,2028466291749516060052333485178886),(392,2332724719933924086383570313297926),(393,68010305429942714233929862),(395,614091105974070521880817033383),(399,981904030141407383),(401,1026919683100868776),(403,1121530462130938039),(404,6973698022810101866631),(405,869295345141883040),(408,41875732796355807458372374231394975911),(421,73752592532275843088703636),(423,9335169526511208620205),(439,2535581007851665260734022372622370),(440,1139516820946280621),(441,75264635309063060177035447),(444,70729134109445421756694666),(448,70428415436174596618125454),(464,14020088509750529400861),(467,74357867130350348141207753),(470,76473745663674071132086487),(471,2535600816102142132265419658395682),(472,14315123789751604543522),(473,623994928667413969166757707983),(488,299612925157454736733382311968),(496,135255702618287),(497,1107986123713830951),(502,1058466873409683663),(503,74357904095905436588105894),(504,15705358563),(505,1058466322915647686),(507,69823878667341090608521391),(521,72241730306570348957933743),(528,1108016365318054049),(530,9150670557827942441133),(531,1108019114164297941),(533,40878588648430827526583838492031516822),(537,1544933619587448221433771068863425678618645020299555471504),(540,1117024664621465768),(541,1080992019110232232),(542,1117020816129196200),(543,1117024664621220008),(554,9076901567341157327014),(562,596759037696517176897878425646),(563,2515288693821595292415957181939756),(573,1080994218401956012),(575,1135039063399170220),(577,13909408034862643019805),(578,1139516820879220912),(580,9076856557736384053414),(590,34156139337730741036646417),(592,8781717660852106420390),(595,1108007566003527847),(607,869298094457921712),(620,511805285337479959051515661745160391819330),(625,4827778044664619290737872855204008),(628,9150688575525389566132),(629,1117027414004367540),(630,72844901899249360240484494),(633,589328374592835523715018383532),(638,132507124932784),(641,5030649197838462411066895628681394),(650,334877896729325649573282145774457268101263),(675,14351864145614343323654),(676,589328980125787104889837568134),(677,14499591230488700059682),(678,15089887040847405711394),(680,3481969),(682,1589830049271136298),(683,3318037),(684,3547417),(687,12654610566797003505678),(689,3547423),(690,14647165183078376472610),(691,1121523865061097655),(692,11031603344631304355874),(693,14942313105852063088706),(694,133606636503223),(696,10883876259756947619846),(697,80273610948638),(701,14020088512500852293692),(702,1080944184179867760),(703,1085492869623087313),(704,702641815480746012),(705,36574286196931021798768688),(706,1053922586415644778),(707,15052993570294320398402),(712,3383631),(715,3481935),(717,12766097217358431739983),(718,3383639),(720,3449175),(723,3383643),(724,3416411),(728,27808651518889292021841934),(733,37782916796574629366071325),(736,76171477328801312108126386),(745,3481963),(750,13023946313723175108656),(751,1071960626908471438),(755,3039567),(757,869289846577012881),(758,309519165923766794971609792538),(761,1697925786780926012),(767,869295895300276381),(769,3416445),(775,3383667),(779,104576695564619044209549341),(786,9298248963432396005392),(787,9335151511563211866284),(790,80273610948632),(794,1117012560865607769),(802,1135026963334570077),(803,1135030266030686301),(806,1108019110942253139),(824,16617195862012035674647215093927985158),(826,80273610948666),(827,1008886590141939808),(828,12322888955985366491143),(830,9298028306845622304814),(832,1425454),(843,116009685147786),(865,1071985917487980717),(867,614092617020673604367376777366),(872,135255299653752),(873,1139547611231617208),(877,3383655),(878,3449209),(879,3088753),(881,36574286124867380446691360),(882,36573843403003012200005657),(883,36574286124865180886564896),(884,13872496542763753201752),(889,12987016787981636935697),(890,1135043461982617785),(892,309521583996834513706558095408),(896,851266649557827642),(897,3121505),(900,3514721),(901,1085473625417785504),(903,707150362641645626),(906,1134987379708313724),(907,9298028309044847181980),(908,111225787599529900205940815),(911,968375087236792470),(912,3088727),(913,36574286084332233813327894),(914,1572923),(915,2810191),(916,26599578125322072902254606),(917,8781442908839042203787),(918,869298093920985248),(919,1139516820342284448),(920,2892119),(921,299616249518986732073845473305),(922,135255903969495),(923,135254830080175),(924,1085473625686343855),(926,1121502421899878560),(927,1094504467595583658),(928,135255903969487),(929,9335065933273680724122),(930,34155733468823776722681870),(933,1292577078822649870),(934,31435871735624143372337174),(935,1044962120432017583),(938,174),(939,9335151509363786260680),(941,309521584070549423607439925273),(943,614090803520588094463159877662),(944,1089999759597133854),(945,614091106047893552814687125672),(946,8781519474430888452238),(947,136905708314808),(948,3383659),(949,309521584070648513799190675530),(950,3039601),(952,1080992019110232241),(954,36574286205938771480215602),(955,71939277558301695017074823),(956,1878135743177392220),(957,16242229475),(958,1071985919098314891),(963,1117027414004408500),(964,869292046606532638),(965,76473708765686722736128212),(966,869298094457880745),(967,1080977166776803345),(969,14020088508102268911676),(972,13577366650333239574576),(973,1139544861915447469),(974,8781650092015765012555),(977,1026944424662982860),(980,13872496542762007986201),(982,9187586552975295127721),(983,1058442130840731787),(984,106115020226720),(985,104576031414278396255133725),(988,569517102945257209550647640198),(990,977398780709625990),(991,12987016787981636993041),(992,3023201),(995,1139544861244612796),(997,9076870067984033980582),(998,70730351792736862400528588),(1000,29319698144468883111936022),(1002,299615645461932312132019552281),(1003,702640708921843736),(1005,12987052816778924392473),(1006,1035925232752582790),(1009,135255702618319),(1012,1540314091594899526),(1017,1121520017039089872),(1018,74357424237336549335089320),(1020,1067476821644869837),(1021,13208413754460270772294),(1022,29319845722928921511723030),(1023,9076748444953826705555),(1024,135255702692062),(1025,37783212016548400826384464),(1026,1585355586030731344),(1027,9187586540330844209302),(1030,34156139369260888915304480),(1031,29319845722928921377816598),(1032,36574286156395326617550880),(1034,240188175867049786649616834577),(1035,1878051077896093722),(1038,1612380482799722594),(1041,309521584107542001946609549368),(1042,12617969311018800898073),(1043,129208120230071),(1044,132506655113399),(1046,12765709898993713274909),(1047,626472622208501129054734942408),(1048,609139647531830052522932469958),(1049,37783211944479808718897181),(1055,1121502422705299632),(1056,37782916796570231252451357),(1058,1121521666105204940),(1059,2028384577127457100133599765872650),(1060,1121529912375042229),(1064,34156139337732942207516704),(1065,1121502422705299616),(1067,34155991763778151360233489),(1068,12618090910408166268950),(1069,12618090910408166268998),(1070,27808651550416138681237526),(1071,1107986675685179443),(1072,9335174032858675609781),(1073,623997044508990752148120076468),(1076,8781442908838572466311),(1077,1139544860908757171),(1078,8781704117616959930506),(1079,999920078253801619),(1081,98416425255046),(1087,9076838516946374090902),(1088,8781438389294415822982),(1090,29319698108434585984573454),(1091,9076870067985174356103),(1092,13873054991866326212696),(1093,626471413208890021335142990008),(1094,74357867202416739345809574),(1097,1071985919098724522),(1098,13577312602188029493265),(1100,12322934001327489499150),(1101,8412584591307564245127),(1104,4746561747726995048331190035857546),(1105,182),(1106,4847929202095150628793752051916814),(1107,71939498793112749145948328),(1109,98967590600734),(1110,1085464278964977830),(1112,76171219038350535755694252),(1118,135255434182831),(1119,36574175471427282584936465),(1120,1008892084679827514),(1123,36574175493945280184918033),(1124,67404403669590202182320266),(1126,1067475718978773158),(1127,12987016787981905813536),(1128,13577348635934797389872),(1129,1071985916615434315),(1130,111610900471954),(1132,1121523865061089449),(1133,1085482423054246044),(1135,12765628834750780792858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6249806d0eed 0x124c1df80750a89 0x65c30a82db0cb2 0x86c02a87250cbe) (w 0x1d7a02ac7550002 0x10ec17c80450276 0x95c12e83470ae6 0x614451821b0146)) (q (w 0x1c940c98055092e 0x91c3aa84930002 0x1fe39b875480eb 0x246332841f0cd9) (w 0x154427f84f5093e 0x196c19f85a300fe 0xb3c166824700ea 0x61445180350436))) (q (q (w 0x26424980550002 0x52a03fc75500fa 0x2164283865d0e86 0x175c2ed859d0dba) (w 0x19ac336841f093e 0x13fc27d84f50cca 0x21c045865b03ba 0x5c404080a3034e)) (q (w 0x1540c2803500fe 0x64c0c688ab03da 0x228c10d80010eaa 0x19b203fc0990e4a) (w 0x13d437986650bba 0x69c0ee862b09fe 0x61401a81710102 0x7b40cb861500aa)))) (q (q (q (w 0x1d540c9818d1156 0x1c94451821b0002 0x286075862a813b 0x1d432d80ab8fa2) (w 0x27416782cd048e 0x26403e807f0cbe 0x65c30a8055006a 0x124c10d80010e4a)) (q (w 0x13fc43f40758eaa 0x6fc11a875e80fb 0x6140f181df0236 0x7b403e8055092e) (w 0x40c9818d1156 0x228c3aa87250436 0x196c42d865c80ff 0x564280859d052a))) (q (q (w 0x127c0c185d7008a 0x19b43af841f0236 0x1fc27d84f50cd6 0xd416782cd048e) (w 0x124c02a8497030a 0x7b403a807d0cca 0x40c9818d1156 0x86c45187550e4a)) (q (w 0x5c40298080808b 0x22ac0f68075008a 0x43aa8193031a 0x11639288a30436) (w 0x174445801f0cdd 0x7ec3368299051a 0x91c11682350ae6 0x48c0dd81bf034e))))) (q (q (q (q (w 0x1fc332811b02e2 0x125c03e81e303be 0x64c0c688ab03da 0x1c9445180010eaa) (w 0x1141df865f0a82 0xe4c182401f8436 0x1674384833b0792 0x19b2029c5d70bc2)) (q (w 0x107420f866f0516 0x199c029849f0f32 0x95412681fb0532 0x6144518035048e) (w 0x22ac330864b00aa 0x1d543928193031a 0x196c1e1865d0002 0x7c04e8099078a))) (q (q (w 0x86c02283bf0cbe 0xa2c33740538056 0x1d343af8395083a 0x125c0c28035101e) (w 0x64c0c688ab00aa 0x199408d80010e4a 0x86c3aa88a3024a 0x107c158866c80bb)) (q (w 0x154442c849f0cd6 0x1bcc2d985b90b3a 0x17402986970c56 0x228c01a81250cca) (w 0x65c30a8055030a 0x1c940c9818d1156 0xefc32f80010eaa 0xf1432d83c30cba)))) (q (q (q (w 0x7c04c821b008a 0x16742d987be80a7 0x19ac116885901ae 0x14c0ee81a90376) (w 0x197432d801f0132 0xefc1e183c50cbe 0x185401a80450a82 0x63445581ed032e)) (q (w 0x86c00087550326 0x8b200fc7251146 0xe5c06b863d0092 0x7b401a83c9079e) (w 0x1d540c9818d1156 0x1c94451821b0002 0x93c3a78664808b 0x20141164049848e))) (q (q (w 0x17840dd80538e12 0x107c08d849f03b6 0x1fc27a866d0ebe 0xd403e8665049e) (w 0x7b402a8497030a 0x1d540c9818d1156 0x1c94451821b0002 0x185401a80aa80bb)) (q (w 0x43aa8725032e 0x178203ac0990436 0x10741fb849f00a6 0x1d412780490cca) (w 0x1540c2803500ba 0x63445581ed0cc6 0x86c00087550326 0x1142029c7251146)))))) (q (q (q (q (q (w 0x199c0b681730526 0x211422d877b03ba 0xbe433784df037e 0x107c336828b0a32) (w 0x127c20e874f0cca 0x16e424e855108b2 0x15cc31586f301d6 0x61401a80a50146)) (q (w 0x65c30a866300aa 0x64c0c688ab03da 0x1c9410d80010eaa 0x19b202ec8a30a02) (w 0x1d620e841f0a32 0x1c24040c6f30c55 0x6fc03a849f0bc2 0xd403e871f0cca))) (q (q (w 0x65c30a8055030a 0x64c0c688ab03da 0x1c9410d80010eaa 0x8da055c8a30a02) (w 0x10540ee87af0352 0x107c3328491024a 0x127c20e82f90cda 0x16e4442855100b2)) (q (w 0x91c1a386f301d6 0x28c02e85730c56 0x196c28080ab014a 0x1540c2803500a6) (w 0x22ac0f681970c2a 0x43aa8193031a 0x14e39288a30436 0x840d387350151)))) (q (q (q (w 0x49403e874f03ba 0x63445581ed0922 0x86c00087550326 0x129a058c7251146) (w 0xbe40ee822d07aa 0x1d433681bf038a 0x7b40588665083e 0x1d540c9818d1156)) (q (w 0x14c32f88a30002 0x1c9410d801f0cb2 0x13d40484075883a 0x228c10d807509fe) (w 0x1ba4024810080eb 0x19ac33684390cb6 0x13ec27a85010cca 0x125c451803509fe))) (q (q (w 0x19643aa87250326 0x1b6c2ce821b003e 0x127c2ed86dd0bae 0x154000818500ea) (w 0x1fe3f4807e8123 0x1d5445180350092 0x167410d801f0cb2 0x61403a849f0bae)) (q (w 0x12604880550002 0x46c08c81a903b9 0x22ac0f6840f0816 0x43aa8193031a) (w 0x2c639288a30436 0x7b4039c1a900e5 0xef4451818d1156 0x125c21c80490cb6))))) (q (q (q (q (w 0x101c3aa87250326 0x14c32f80010122 0x2d610d801f0cb2 0x13c1cd84630545) (w 0x12ec2a582390622 0x3c40d1856f0c7a 0x8b432e81dd01ee 0x8243e3811b0262)) (q (w 0x464269814b081a 0x2c412580b50cd6 0x133c024865b077a 0x19b421c86e90a1a) (w 0x125c10b80350432 0x6bc330864b0cae 0x64c0c688ab03da 0x1784029865f1146))) (q (q (w 0x176c36e860f0db6 0x164433c84070122 0x61403a849f0bae 0x439281970c2a) (w 0x86c00f86590eaa 0x23c021404980aa 0x139c0f082731062 0xbe419388490876)) (q (w 0x7b41de87f306da 0x196c127807e8087 0xd420380490086 0x63445584971146) (w 0x197c3aa87250326 0x86c00f865900a6 0x1d424f85d70b3a 0x24402a8001030a)))) (q (q (q (w 0x1974147886c8087 0x216400180190176 0xc9c1b6865b0152 0x12604c866306e6) (w 0x52c2a283d30a71 0x19ac024866d0a0e 0x6a40df81a701e2 0xfdc03e81dd045a)) (q (w 0x10c3328491024a 0x176c2ce86dd0122 0x197c03a849f0bae 0xd400f865900a6) (w 0x7b43318055030a 0x1d540c9818d1156 0x1c94451821b0002 0x12dc2f382ba803f))) (q (q (w 0x1ebc0a5865900b2 0x8dc1a5882f04ba 0xf6c05488730cd6 0x6a40df81a7037a) (w 0xf9c12380210346 0x1d3c3e581dd045a 0x4941fb807d0522 0x7b433180550922)) (q (w 0x228c10d818d1156 0x64c00f849705c6 0x10e39280010eaa 0x82411683db0a71) (w 0x19ac0d482c48093 0x141c26780490296 0x175c2ed86db0dba 0x10c332841f093e))))))) (q (q (q (q (q (q (w 0x7b402a8185006a 0x1d540c9818d1156 0x7c39288a30002 0x1032021c21b0cda) (w 0x167436d833b0586 0x17424f865b0bae 0x1d7c3328247083e 0x77404c811b024a)) (q (w 0x61401a81a903be 0x22ac0f68055092e 0x43aa8193031a 0x197c33687251146) (w 0x141a027c21b0086 0x1b7419d840d0966 0x175c2ed859d0db6 0x107c02e849f0cb6))) (q (q (w 0x4943af8665048e 0x61445180350236 0x15424b87550002 0x14e04c821b0cda) (w 0x197c30a80350101 0x439281970436 0x1ebc2b940758eaa 0xa443a782370042)) (q (w 0x154424f841f0cca 0x7740d380750b72 0x1540c2809d00a6 0x228c0c688ab03da) (w 0x197c0c982e30cda 0x65c02182fd0926 0x7c24b80010e4a 0x14e10d866b0eaa)))) (q (q (q (w 0x1d841c883ed0cb9 0x1c2420683c9008a 0x127c2eb85e10db6 0x46c0d38321083e) (w 0x78c0ef80ab0cca 0x61401a805300fa 0x63445581ed00aa 0x197c33688a30326)) (q (w 0x10c18082fd0436 0x1c940cb8497003e 0x1992021c7550002 0x77426781250b06) (w 0x19b402181a9009e 0x7b402a8185006a 0x1d540c9818d1156 0x1c94451821b0002))) (q (q (w 0xdd41a3805c8087 0xbe41ee82770cbe 0x5b4156838109ce 0x77c0ee8171024a) (w 0x10c00f804b045a 0x63445581ed092e 0x86c00087550326 0x1d2022c7251146)) (q (w 0x10741ee849f0f82 0x1140df8519064e 0x614021804b045a 0x22ac0f68055092e) (w 0x43aa8193031a 0x7c39288a30436 0x197c06b87be8087 0x52c1048049045a))))) (q (q (q (q (w 0x1c2436e86e9099e 0x107c24f85e10bb6 0x13d4332866b0cda 0x7c02184ff09f6) (w 0x64c30a88ab03da 0x86c3928197031a 0x40c288a3006a 0x11fa00fc0550eaa)) (q (w 0x220201ac44f1126 0x64c44d800b001a 0x98420d4043831a 0x7c3c48724808b) (w 0x610d80010eaa 0x47c041401f8ca6 0x894103820b1142 0xe441e840498002))) (q (q (w 0x12ac068841d05a6 0x22b4250815d0952 0x1acc0f384f303a6 0x13f4024883f0e72) (w 0x21c00484870332 0xd6c06b80850112 0x431880a30d42 0x74c0a888ac8093)) (q (w 0x121c0cc84fd09e6 0x1ff41ca87008097 0x13ec35186b10616 0x47c03781dd07da) (w 0x33c10580830eca 0x1240258739040e 0x121c17b822101da 0xd6c06b80090332)))) (q (q (q (w 0x22c05186310d42 0x12600080990112 0x116423485bb0d69 0x96c355404f8002) (w 0xbb40c0869f024a 0x121c00082d300f2 0x82435a405381ae 0x1ce40ff84650b76)) (q (w 0x5ac000811f03a6 0x121c0cc84ab08b2 0x13c0ff873880ab 0x12ac02a84a10096) (w 0x12432080f500a6 0x121c0cc86a506b6 0x28c31886a101ae 0x10ca024c0010132))) (q (q (w 0x12840a8804b08d2 0x66425584ad115a 0x1d0434f404b890e 0x764355874d049e) (w 0x1074025811b024a 0x6642438099095a 0x1ce2029c0010d42 0x1d942798083038a)) (q (w 0x15fc037833509da 0x417583db07ba 0x3cc243819909fa 0x146c0e2846480ab) (w 0x7641ab82c90e72 0x12c029811f03a6 0x12407880f300aa 0x5ac00080a30d42)))))) (q (q (q (q (q (w 0x240cc848705ee 0x1d2a024c0850116 0x228a025c0d5050e 0x7cc17f40498092) (w 0x8c4117821d09e6 0x14e243819909fa 0x40e9803d0ce9 0x1560cc848705ee)) (q (w 0x2a41b9832d057d 0xc4c17783dd0afe 0x1ac09281d701ea 0x13d445684a900f2) (w 0x59c10584650cea 0x43c27682ff02b6 0x13f40b580010226 0x1ce40cc848705ee))) (q (q (w 0x7c029804900aa 0x764189854480bb 0xbdc33a803d03ae 0x12402a8199090e) (w 0x1d6000801f00a6 0xc9a03fc27f0051 0xbcc21e824506d2 0x22c403f807b04f2)) (q (w 0x1940bf8153006e 0xbdc27e80a901ea 0x121c01e8125023e 0x81c10480750332) (w 0xf408f8083038a 0x121c17b80010cea 0x12402a87390332 0x29c02e801f00a6)))) (q (q (q (w 0x121c0cc82f70092 0x1b9201bc01f00a6 0x10242aa404985b2 0x15616c8885079e) (w 0x1a7a02ec06900f5 0x107412784ad11b6 0xb2404f8507067e 0x1b7400086b30c62)) (q (w 0x14a430086070b3a 0xc5c35084d108b2 0x140435a86b10d66 0x81c10484fb09ea) (w 0x66427e80830856 0xdc00f8053090e 0x228c09286ab023e 0x3d203ac1ff0002))) (q (q (w 0x119427a80790842 0x44c27682ff0416 0x6640b5873900ea 0x47c00f8053090e) (w 0x1d0407a40759146 0x1d32040c48700d2 0x18c412782c9013e 0xf04363408b8002)) (q (w 0x1aac20e808b0d42 0x1c9c19e408b8002 0x93c164809f0576 0xbd41c386a10606) (w 0xf5c1ed803b007e 0xb4c03c80f500de 0x1aac27e808b095a 0x434f80590c62))))) (q (q (q (q (w 0xfa42e086b0807f 0x185c2d685d30882 0x1a7c01f86a3050e 0x46c24386410102) (w 0x435686b50d56 0x135c2b4403f87e2 0x108c02a86e7029a 0x1bc02482d90056)) (q (w 0x16435386730d3e 0x1561b180010c36 0x133c26884c50d61 0xfa435840818d6a) (w 0x10741e1840d016e 0x17bc25686a30db6 0x142c1698391072a 0x19d404086e70dc6))) (q (q (w 0x1a941b1805500d6 0xfc401f80ed01e2 0x116423684750d5a 0xd3c21286b30d6a) (w 0x73c318815709da 0x79c27981f303aa 0x48c09286ab00ea 0x5ac000811b023e)) (q (w 0x35c243819909fa 0x228c01b801f00a6 0x14540af8424807f 0x13f427981f105ca) (w 0x9a02ac4870332 0x112416384a305d2 0x12ac160844c804f 0x20c3dc802700eb)))) (q (q (q (w 0x99c28081a702aa 0x78c0ed88c902b6 0x19d402a873900fa 0x22b4000806d00d2) (w 0x664243803d0302 0x1a9402784aa804f 0x3cc03c82c90c82 0x55403786a101da)) (q (w 0x7fc0ad83290a02 0x35c000873903c6 0x121c01e8181115a 0x228c01f80270332) (w 0x13e00f8053006e 0x12435283d71051 0x1d8c20e80790c36 0x18c40af84a90956))) (q (q (w 0x13c0f384f303e2 0x435980270d3e 0x7c02980d709fa 0x60445688a3006e) (w 0x9e0cc8487007e 0xfc01384f5100d 0x3d2013c0371146 0x6843c6403781a2)) (q (w 0x9e0138754807f 0x116c1f4808d0a51 0x2c00681048093 0x3fa027c3ff000e) (w 0x134436a4053801a 0x1db424d40558dae 0x1b61f4841f096e 0x1422040c1930455)))))))) (q (q (q (q (q (q (q (w 0x124c3a0408b883e 0x13e418c84c2811b 0x2461b680a8811f 0x78a04ec35f10b1) (w 0x147a053c01b0032 0x7ea055c27904ee 0x48c0c140b184b2 0x2de2468456816b)) (q (w 0x126268841f0091 0x77200bc54b002d 0x167404e40b9824a 0xdec326852a8177) (w 0xf2c381857a817f 0x31643182f88187 0x12da03cc07900dd 0x3431640c984de))) (q (q (w 0x18e400386390016 0x33e0d381dc8197 0x20a075c0010ce9 0x136c28c40fd8002) (w 0x13f4453410189e2 0x194c04f86a0820b 0x38430f41198c62 0x2c007412d81be)) (q (w 0x4c6104822c801f 0x1a9205cc5410171 0x85400f41358002 0x101420085168277) (w 0x3cc0cb822e8297 0x566000869e829b 0x23320aec19b045d 0xa842334169824a)))) (q (q (q (w 0x6ac3ff80c682ef 0x60e14a886e818f 0x190a0c5c8870089 0x39c2dd419b8746) (w 0x4762b2811c81cf 0x2fa0d0c0010d41 0x8b205fc6030b52 0x7dc28d41ad81e2)) (q (w 0x6e439c41b589be 0x120425541b78376 0x8dc20b41b988d2 0xbdc43941cd8912) (w 0x49403e81dd007a 0x75e0e0853683a7 0x75a0ecc3171159 0xf446441c38386))) (q (q (w 0x40413d877083af 0x9ec28d41db8da6 0x13d414584e50876 0x6ec0e081dc83c3) (w 0x80608f804c8383 0x188a02bc05701a1 0x84e3c7861d05ae 0x1464197827b06e9)) (q (w 0x47c0c042158a36 0x3fc0ee4195832a 0x85e003800b01ff 0x141a10cc1210099) (w 0x3a10ec3fd07f2 0x85a007c007001a 0x3fa10bc5410646 0x15040c540ff8206))))) (q (q (q (q (w 0x116c35c41038a86 0x93c355418b8d6e 0x1c006857c8467 0x59c22742398016) (w 0x92e26f8518848b 0x1aca126c3970f65 0x22e35586af0116 0x94e08982090c4d)) (q (w 0x86e35a821b0cdd 0x1aba10bc00d042d 0x85429c4255912a 0x38406e8628842b) (w 0x1b3c11c40dd81de 0x8e61b186b281df 0x3a12bc1ef10c1 0xf1434f400f8c42))) (q (q (w 0x8e431842598d42 0xbc41e086348473 0x66c360425b878e 0x66e1e386470782) (w 0x1842050c0e30141 0x286050861501c2 0x13212ec1f10e15 0x1b4419142618382)) (q (w 0x109c21a837484cb 0xfca134c1010da6 0x3b42f5426f85a6 0x9ce00086b284e3) (w 0x86608884ff0431 0x14e005800700a5 0x136c369826b0985 0xa2e106879a84d7)))) (q (q (q (w 0x1aac35788bf0c35 0xcb43e6428d8d66 0x14e429d84eb08ee 0x11c4274828a851f) (w 0x2304351428b841a 0x841a387bc8527 0x1d9c198804c852b 0x4a402642a189ea)) (q (w 0x435541298fea 0x18c41ad86a08547 0xa361468630854f 0x56203fc14300fd) (w 0x13d414d4143877e 0xa2e089828a82b3 0x74a00dc01b0651 0x150c0eb41d38922))) (q (q (w 0x1600280fa83af 0x47207cc0f9108d 0xfec0bb40fb87f6 0x5de278826a823b) (w 0xcc2062c1f30189 0x4452426b8ece 0x87610e84d88537 0x74a017c001005d)) (q (w 0x143aa41d389fe 0xaa620f8856800b 0x16742d3860f005d 0x1a8c14987db0b66) (w 0x1ac433986b30c62 0x1ab4350869d0d56 0xbe1e382f10002 0x4c211fc19f047d)))))) (q (q (q (q (q (w 0x6ac46a413183da 0x13ec2668389070a 0x18c405d86a28527 0x2ee2bd80010c02) (w 0x1902159c2c90d41 0x184a15bc6a3073a 0x7c407e40df81be 0xb063eb862a857f)) (q (w 0x37e16080d901bd 0x13d4088813f0189 0x18e16d8062818b 0x3aa161c0010d5d) (w 0x1e003800b001a 0x7c408882010ea9 0x46c42f80c8801b 0x124268845b07d2))) (q (q (w 0x32607882108093 0x3ae46886df0dd1 0x1a34268845b0596 0x1a4c34886950d1e) (w 0x4440c281930cfa 0xf40aa817c858b 0x43c3aa811f0597 0x3427f82c50a7e)) (q (w 0x1ba2006c1cb043e 0x2cc2af42c58be6 0x91c1378682859b 0xcfc44a849f0d0e) (w 0x17dc2ce8551013a 0x107c04f86e90bde 0x18bc346864f06be 0x1a1430c84d1104e)))) (q (q (q (w 0x67c34986910d2a 0x87c0c281930cfa 0x2ea0cfc00d0222 0x1a9408c86a3072a) (w 0x435087010d62 0xecc139822103fe 0x84400d80ed00de 0x47c2468181007a)) (q (w 0x8ac08781110eaa 0x444064877b03e2 0x67c115800d021e 0x36006882703e2) (w 0xbe000802f0d49 0x2ee22d84d101d5 0x13fc09284910521 0x186c15486a48193))) (q (q (w 0x67e00086af0d56 0x88635083590d49 0x2ea137c001033e 0x1ac435786ab06be) (w 0x1ab431886a10d6a 0x51416340bb8002 0x17dc12384930aa2 0x1ba4391869f0502)) (q (w 0x134420f81330ed6 0x1aac08c82c908b6 0x1a8435a86b10d5e 0x8ac0f380010d5a) (w 0x1a0413980bb030a 0xecc34f40bb843e 0x216419f86a3049e 0x134437485ef0b3a))))) (q (q (q (q (w 0x1abc355811906be 0x18c435086b50d62 0x516000877b0d66 0x32434040bb8176) (w 0x2ec27f8801046e 0xb12006c00d043e 0x1aac22d82c909a2 0x1a8435a86b10d5e)) (q (w 0x7fc00080bb8d5a 0x1a020a2c14504e6 0x894113814503a6 0x36013821f001a) (w 0x1a9432080e70c61 0x3f2073c0010d6a 0xaa60c6819303da 0x13c1fb81ed0459))) (q (q (w 0x6340c980c907fe 0xb16246844e809f 0x13c15481450459 0x516006821f0d02) (w 0x1dec00082c50175 0x8440ff816702b6 0x1a0415f820b04e6 0x8c411787b1043e)) (q (w 0x1a040a4800d028a 0x1ec408240bb843e 0x9743408199090e 0x59c0ad81d8820b) (w 0x4540ce822f0d02 0x87c00680bb020a 0x2ee0cb819e801b 0x13ec00080730105)))) (q (q (q (w 0x1a040c681930452 0x1902039c21f001a 0x107c076850d0906 0x1abc35286ab051a) (w 0x51635980d70d6a 0x12620a4c2f10002 0x2bc37c845b00ee 0x1f8c2ac85510d5a)) (q (w 0x143434f85fb0bee 0x186c164841f0266 0x1abc35586310232 0x435986a10d6a) (w 0x4ce246856c80ef 0x79c0a480f300ed 0x1cc06b84fb0456 0x1cdc34f4073801a))) (q (q (w 0x116c352880d0293 0x435686af0d6a 0x1a7c249856c833b 0x167419f824f033f) (w 0xb7426a858683b3 0x17bc24c86e905be 0x55c2a681d90bae 0x116c339869d0d4e)) (q (w 0x76620f81330d5a 0x7040ef80bd0991 0x76410881c50352 0x1dc30d81e903d6) (w 0x67407880f30232 0x1aac31882b3083e 0x1acc35086b50d5e 0xfc406b84fb0002))))))) (q (q (q (q (q (q (w 0x3410f86810266 0x15aa039c073044a 0x97c039407785be 0x1ce006821f0d02) (w 0x1ab422d880d033d 0x104c2b640bd8266 0x6763548231045a 0x7fc3c980710931)) (q (w 0x17dc11786030aa2 0x1be428681850be2 0x672038c41f08b6 0x1ad4359807103ce) (w 0x4cc35682b30d5e 0x7a038c0010d56 0x1c435280bd01c2 0x1cc34086ab083e))) (q (q (w 0x18c435786b50d66 0x87c00680010566 0x7c40ad808280e3 0x74c3d8822f02fa) (w 0x1c402781250922 0x1cc10f86810002 0x1c6105872c809f 0x87c34084870ad9)) (q (w 0x772006c00d009e 0x175c0d186db103a 0xfa422d849b00da 0x12a027c41f09a2) (w 0x64c07e404b8166 0x13c355406d831a 0x1ad435886af0d5a 0x3428081850002)))) (q (q (q (w 0x124355404f84e6 0x435886af0d5a 0x86c13981ff0a02 0x126027800d0456) (w 0x13e0f6806d0ea9 0x2344097803101f1 0x154420684410886 0x17dc0d986db0ed2)) (q (w 0x55c04587750bde 0x107c22d83e91046 0x1ab4355808309a2 0x1ad435886af0d4e) (w 0x79c3aa816b0002 0x9cc02481f103da 0x124c406869e8063 0x21cc352803d0472))) (q (q (w 0x7740f180f1014a 0x1404087811f0422 0xd8c352404981ae 0x1ce000863101ce) (w 0x14b4267808f056d 0xb6c0cf408b8a52 0x22c30485510932 0x82c03980f30c36)) (q (w 0x8ac0ff80490106 0xc41f8806d0462 0x1ad4356845b083e 0x12600687550002) (w 0x185c1be879d0d3d 0x1a8c32082b70166 0x1b410381ac80db 0x1b6c352840f048e))))) (q (q (q (q (w 0x186c2eb88c70b4e 0x65c0b9817111a2 0x46c22d841f030a 0xc0c2d3882c80db) (w 0x190404584c90c02 0x8ac0ff8207038a 0x774351801f00da 0x18c402481a905a2)) (q (w 0x116c01883f10a02 0x1d5400086b50d5a 0x12616182a3001a 0x8e40a2404f809e) (w 0x7441a8406d8d4a 0x23c351882d0606 0x169c36e8509099e 0x23441ab85d70bb6))) (q (q (w 0x107c0f385010df2 0xe94293407388b6 0xb7403b40bd89aa 0x2cc142837c80ef) (w 0xd9404785870d46 0x142428684cf0a4a 0x175c2ed85a70dba 0x41c2a680770932)) (q (w 0x1a74353845b0406 0x194c03981890ce6 0x186c32080bd0116 0x79c03680f301e2) (w 0x55c318845b083e 0x1b60f881ed0106 0x8bc0ff820b0115 0xc41f8800d00da)))) (q (q (q (w 0x7b4041845b009e 0x41a018c04903e2 0x3cc30d818900ee 0xd5c1b186a507ca) (w 0x143416984d509ae 0x1b7424d84990a12 0xc430486070aa2 0x19cc041863102ae)) (q (w 0x7b40f386a70d3a 0x116c20f804903e2 0x435640318002 0xb0c151821b0062) (w 0xf84340403184e6 0xc40068501043e 0x12608882008063 0x13e105818d0455))) (q (q (w 0xe12036c1f10431 0x36402540738632 0x1ab4318869f0d46 0x9443aa40778c82) (w 0x360138031001a 0x122018c1ed0bfd 0x107c406408b83e2 0x121c1a784e2817b)) (q (w 0xa4a01fc03f0332 0x185206cc3190756 0x37c160863d01ca 0x413786b281bf) (w 0x20c0c2848481cb 0x202072c00101ca 0x35c07a80e5041e 0x1a9414681e706e2)))))) (q (q (q (q (q (w 0xa5c0aa40e58002 0x48c0ea854906e2 0xbc0c0817f0a8a 0x3940cb80ed00d2) (w 0x4640fe869f0926 0x1abc35080d70396 0x1acc11086a50d56 0x14fc165402f8002)) (q (w 0x1260c9811f0092 0x14fc0b984550c4d 0x2741d586a281cf 0x17bc22c859d0a76) (w 0x189c267850701d6 0x20c104822b030a 0x107c35883710092 0x4400b40f98d5e))) (q (q (w 0x2bc19f840d012a 0x167436d8023015a 0x17ec2f781570ab2 0x7b40f8850d000e) (w 0xacc30d80f903ce 0x3cc32086310232 0xfa420f802f01e2 0x1a9c33986ab0d5a)) (q (w 0x1aa435086b10d5e 0x340e580010d66 0x1e06b875502d6 0x82403481950105) (w 0x65c0fe822b0d3e 0x1abc35586a50232 0x35c00080e50d42 0x1c145848d05e2)))) (q (q (q (w 0xafa008c00d0eaa 0x1c145801103da 0x222429c4011801a 0x1ccc2ce83910bde) (w 0x3aa00bc09d0166 0xeac267853b08b2 0x89c00b86a30f8e 0x3c43208631030a)) (q (w 0xbe166809c802f 0xbc35183ab0305 0x16400d806f0212 0x229c08f8765007a) (w 0x1aa4246822b0412 0x464320801709e6 0x1ac435786ab0c62 0x7c35986a90d42))) (q (q (w 0x123414580d70002 0x1c3aa80f301e2 0xaca003c011001a 0x1e00380118002) (w 0x1a9434f811903f9 0x35c00086a10d56 0x88435940178586 0x5e1788016805f)) (q (w 0x93c16d805f0e51 0x1aac34f81190c36 0xb0c0d08001003e 0x15b4249801701e6) (w 0x1e0088755000e 0x3f2008c1f10091 0x1d5439780178656 0x1e00680070262))))) (q (q (q (q (w 0x5e3978131002d 0x522024c1850175 0xdc40f387d505ae 0x1acc35586a50106) (w 0x1acc02484850c62 0x1d54045800d0002 0x151204ac0070a02 0x2be104848501ce)) (q (w 0x25205dc1ed0226 0x166a04ac2c301ae 0x14d426186a30722 0x16cc26785a7011e) (w 0x20341e7881108b2 0x1a9434f841f05ae 0x435986ab0d5a 0x2542b6849307e2))) (q (q (w 0x14043aa83e101ae 0x5c161800d000e 0x18c2047c00d0eaa 0x4d404783630002) (w 0x12ec1f18410811f 0xd441a98303048e 0x23c13940958a02 0x24c0158570811f)) (q (w 0x8c056867501ee 0x5404c80a50146 0x183c3fd840d012a 0x17ec2f785590db6) (w 0x1a7420f81cb0a1a 0x2bc04140158ce6 0x5ac00a81e706e2 0x1ab435883e90116)))) (q (q (q (w 0x14f200ac50107c2 0x20c3c3820d08ee 0x541ec87a30176 0x1aa431886410c36) (w 0x22c07980f101ae 0x4006850107c2 0x1d54003808f0546 0x1b7410e401584e6)) (q (w 0xae41cd83990b2a 0x17c14380250536 0x1a8c34f80b305b6 0x18c432986410c36) (w 0x107c249869d0d5a 0x9cc25885210002 0x542b680d90546 0x1c28083e107e2))) (q (q (w 0x3cc078800d0eaa 0xe9c1ef4015811e 0x141a9839104c6 0x1dc05980990536) (w 0x1a7c02f86410d46 0x83414740058ca6 0x58c3fc848508f6 0xeac1ef82fb0f16)) (q (w 0x1aa428083e1000a 0x3c428085450c36 0xd5c020869f05b6 0x343aa8007002a) (w 0x404780f30c36 0x26c0d28816800b 0xae403b839b0b26 0xa1c02f82db0536))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c1b083650166 0x194c320861b0d46 0x124c35386ad0c62 0x14041f083370002) (w 0x12c42b680d904e6 0x3c40798015000a 0x1c28083e107e2 0x5c047800d0eaa)) (q (w 0x16161800d0eaa 0x11a40dc807500f1 0x1d94008803d0036 0xfc3bd81f1023e) (w 0x12142b688a7020a 0x664243834f09fa 0x34002875502d6 0x1e106815c800b))) (q (q (w 0x1427f88bd0ea9 0x3629f81e2800b 0x1092008c0010d45 0x6fc435401588da) (w 0x8ec2378756802f 0x10c395800a8037 0x9628184c68017 0x28431b812d0cbd)) (q (w 0x8ec11e83b68057 0x7e43d6873c807f 0x1d616c88148083 0x110a03bc12710d1) (w 0x1e635d86b70316 0x1d614380e300e9 0x2d2047c13d03b5 0x6a413240198032)))) (q (q (q (w 0x25627881b48127 0x26e2a083d50a35 0x2860f784550a35 0x5f40228151046d) (w 0x116248818f00ee 0x2600180090151 0x7ec20d844b046d 0xa613e802880ef)) (q (w 0x1de0b7816d00ed 0x28e15e80d310b9 0x106a057c0190151 0x1c843d440b589fe) (w 0x1a6a04ec09d09a2 0x1cc419f40bb8002 0x5dc1d686d281a7 0x16e42a8871881b3))) (q (q (w 0x14641ab841d0796 0x99c01240e38a36 0x2ea012c4cb098e 0x13d412b40bb8276) (w 0x39e1af882481cb 0x10e2a180430301 0x18c408c809d0d65 0x27600081e703e6)) (q (w 0x85c10880f10655 0x7140dd84c681d7 0x54412240f78a82 0x7c407540f98a86) (w 0x9b2075c6a90106 0x16405986ab049e 0x177c32082b70e7e 0x54410581670d86))))) (q (q (q (q (w 0xc2c35880f701d6 0x50c00f85430606 0xef435088a30eaa 0x435a83bb0d46) (w 0xa0411980a28213 0x59c36182b70e7e 0x435181510416 0x93c2cf83408147)) (q (w 0x1aac04c80b3017e 0x2e40ef8641056e 0x3ac0f681bb040e 0x7c2a185410146) (w 0x1a8445187550286 0x1ad41dd86a3077a 0x28e08481ff0002 0x1904318875b0d65))) (q (q (w 0x3ac0e28207055a 0x984092877b01f2 0x150405186b1013a 0x228c3aa8027003e) (w 0xeec35183bd0d42 0x19c204ec0010d6a 0x165c41682bb00b6 0xa242ae85610b52)) (q (w 0x2cc2d880d50506 0x1a9c3398641056e 0x28e02f80010d46 0x1c419580310105) (w 0xb6c05140eb81e2 0x2742f686ac8147 0x9c357814303fe 0x7c35186410166)))) (q (q (q (w 0x1d5445180eb056e 0x2761dd80010d6a 0x37c30d81190145 0xeec35a809d029a) (w 0x9c3578143003e 0x228c07583bd0d42 0x47204ec0010eaa 0x225424c8399030e)) (q (w 0x1d3c182841d06f6 0x91c12482830512 0xaec02d82b90d56 0x16a42a8859700c6) (w 0x12c06a855d0ac2 0x435386730d3a 0x36c02f82db0166 0x16e1de81188097))) (q (q (w 0x8fc00381310105 0x16c025861b01e6 0x3ac320809d0a42 0x228c35786a10d46) (w 0x41de83bb0eaa 0x1e0138143003e 0x92a025c1f10101 0x1cc442c405b83ee)) (q (w 0xec2040c35b079e 0x1204ec203040a 0x13dc1f740a389ea 0x37e13d843a81b7) (w 0x3ae14c8153016d 0x1fe03f838100f5 0x1b8a048c0910a35 0x1cbc0f380d70472)))))) (q (q (q (q (q (w 0x12207cc00106e2 0x42600080b90472 0x121406b8739037e 0x3e404181310386) (w 0x14dc267804b0002 0x75a041c53b0722 0x3e60c9811f03e2 0x150c4538223042d)) (q (w 0x83410480fc8237 0x46a041c08301f2 0x100c106820901f2 0x3c46380ca8237) (w 0x6140cc819701de 0x122007c543114e 0x6417884470522 0x35c0258543014a))) (q (q (w 0x94c09881e3090a 0x20c08d8739037e 0x660f6854103ba 0x1ac077c21310a1) (w 0x116400c80ff0f5e 0x12140cb818501ae 0x6fc1298131019e 0xe44041811b0e72)) (q (w 0x7b42a081dd002e 0x20c08d87390586 0x14bc02b401983da 0x3d404380850392) (w 0x150407f81a703be 0xabc00b810880af 0x1ce4242813101ae 0x1164025800f03da)))) (q (q (q (w 0x1ae041811b0806 0x2dc3be8039006d 0x14e427081c70ef6 0x33407a40378a86) (w 0xde01b852f0392 0x1dec1c880eb01dd 0x11ec01b81a9002e 0x4940c280d700d6)) (q (w 0x48c39c816d00ae 0x7b424281970032 0x1164025800f0262 0xb0c041811b0806) (w 0x100c00781ed0e72 0x20c08d804b08b2 0x186c45f8630801f 0x11cc16180010d56))) (q (q (w 0x1a7a00bc37103ce 0x1aac3578239017a 0x5c03480010033 0x5a40af80d702fe) (w 0x3c397818d08e6 0x9cc2a1808308b2 0x32c07088aa801f 0x35c195803100e2)) (q (w 0x3f200bc68101ba 0x1a04195803100e2 0xe607c80fc806f 0x91c09280db0399) (w 0x107420f81790d56 0x150c2a0889500be 0x1ac40d481088097 0x12c12c80e70616))))) (q (q (q (q (w 0x1abc17087990d5a 0x1ce4318861b030a 0xdc10380ed0456 0x16cc2ce803903da) (w 0xe541e585b90aa2 0x9cc00b80010d6a 0x12201bc681001e 0x3dc05c822b0e72)) (q (w 0x3ea025c1ed0352 0x4dc14f83af11be 0x141c293820504b2 0x30c18583090dc6) (w 0xdf402586b109a2 0x190441680b30606 0x1a7401c81af006e 0x180c2d985a70ce6))) (q (q (w 0xf2c2db86dd0b6a 0x5c00086b5072a 0x194c340800f04e6 0xde00082390002) (w 0x9341be88d30d59 0x13c11586410166 0x194c12c818d0a86 0x5a423680188097)) (q (w 0xa040a8845308b2 0x2cc126837d0d5a 0x1f5435740198a86 0x5f409286ab002a) (w 0xb6403a86ad02a2 0x6432082710c36 0x194c318804b03ce 0x150c3508259078a)))) (q (q (q (w 0x155c04b4015831a 0x135426b830d020e 0x1ea40738023015a 0x79c30d86310232) (w 0x55c060804f04e2 0x16fc2ac86730d4e 0xcdc2db86dd0b3a 0xf2c2d985a7002a)) (q (w 0x1a0400b86b5072a 0x73c04e80be8033 0x10c2a381b10456 0x4c01686af0bbe) (w 0xcfc06a802700b2 0x150c2a086310232 0x1a9c0c681150226 0x2cc19b86730d3a))) (q (q (w 0xdf4185830d0d62 0x6432080b3105a 0x16742df85630b6a 0x169c00a85b70dba) (w 0xe5411c83cb0b66 0x9cc00b80370d6a 0x43298681001e 0x93c06983ca8027)) (q (w 0x1a7c318811901c2 0x5635586a10ca6 0x5e06b807101b9 0xf0c000802f0029) (w 0xb0a00cc0110782 0x12a4123807902f2 0x1b74286841d0832 0xf2c2d985b70ed2))))))) (q (q (q (q (q (q (w 0x5440f383e704b6 0x75c02c8103028e 0x5a4092804302fa 0x441e183c10032) (w 0x44c13985430a82 0x3c00b818d022a 0xe34120829c8033 0x79401280870dea)) (q (w 0x8e2a0831d0356 0xf3c16984ab0425 0x107428686dd0b6e 0x79c033801d0e9e) (w 0x76092854303ae 0x19141e080230089 0x74085806f04e2 0x75c01e81690722))) (q (q (w 0x150c0be81510a82 0x4540928043031a 0xf0c008401d8226 0x4612d8017003a) (w 0x79c10987d50c61 0x9c02782710d5e 0x441e186410d56 0x1ad400c86a30746)) (q (w 0x3c1398013002e 0x1a7a008c00102d6 0x2ac13f861b00ba 0x1c2413a80e9119e) (w 0x14ac1ab860b05f2 0xab435784cf1066 0x1ad432080270746 0x75c0ff8165002e)))) (q (q (q (w 0x20fc1b8804f03a6 0x1504000801103e6 0x322008c135031a 0x2843d781a9046e) (w 0x7b42a081250172 0x1a8c1e0802e802f 0x4c00cc0010092 0x6ec09584bf04e6)) (q (w 0x77c03e81b7037e 0x7b409a816b0a82 0x4c0cc8018803b 0x6609a816b04e6) (w 0x1abc34f81fd0d41 0x415340238002 0x4d41e183c10046 0x35c00e80990332))) (q (q (w 0xb8404086308047 0x1ac4351861b0d42 0x2122012c0010d5e 0x4d401282b1063e) (w 0x740cb81990132 0xe5403a402581ae 0x186c329869f0d5a 0xd400086b50d46)) (q (w 0xac4050877b02da 0x941e28349068a 0x442a185410046 0x640cb8199026a) (w 0x852011c0d7003a 0x150407284e5068a 0x9401182a2804b 0x740f682270032))))) (q (q (q (q (w 0xe8c00a402381ae 0x1a8c01786410786 0x5ac00980010d6a 0x12141158207026a) (w 0x8d200ac1ed0046 0x15040e08015004e 0x7b4011822b038a 0x1b1412d80c2802b)) (q (w 0xc9c13980130d92 0xd241a2819b01ee 0x71400a83370782 0x121411581ff040e) (w 0x7b409a816b0046 0x152009c0d7003a 0x84c408862510ae 0xbc421f82e30162))) (q (q (w 0x5620e813504e6 0x434f82550c35 0x84c1e785b90aa2 0xd5c1ba830100ee) (w 0x14dc00a8327085a 0x2d420e84470896 0x29c010886d0e9e 0x4d40548009015e)) (q (w 0x33c08b83f70222 0x6a40df8199030a 0x65c06b801d0172 0x4942a1854103a6) (w 0x342004c1ed0026 0x5c01d803f0066 0x284086800f087e 0xd341a280a50e9e)))) (q (q (q (w 0x6f407a80090782 0xfdc0678199032e 0x4c09281d30172 0x4d42a080d7003a) (w 0x260f681170222 0x7141fb82350031 0x8c411680dd0382 0x7b40048031020a)) (q (w 0x440b58541022e 0x4401c4009826a 0x3e3aa80098012 0x4609c808f0099) (w 0x124c04680090a89 0x562a080a28027 0x543aa80130d3d 0x4e00080bb1146))) (q (q (w 0x8c413081610125 0x7cc282823f10a6 0x9ec13a401582b2 0x6a404a805b02b2) (w 0x704116401789ea 0xf04039401983da 0x6e121801a803b 0x502010c4f50141)) (q (w 0x13c413440238296 0x105c14a88d8804b 0x105424781f5001a 0x3621784f50242) (w 0x78200ac4f50029 0x3c002402d83de 0xbc0038004805f 0x7cc27a8010800b)))))) (q (q (q (q (q (w 0x1b2008c111000a 0x140f9842f0202 0x99402981dc805f 0x13d40f985050da2) (w 0xbc0084031800a 0x5540bd84948023 0xc053856d0036 0x136c048809b06e6)) (q (w 0x5640f1804d0112 0x14143688013056a 0xc401784f503e6 0x1441f820d090a) (w 0xce06c81e28037 0xbc1f880250115 0xcc00281f309ea 0xbc1f8808b023e))) (q (q (w 0x1b441b883e10062 0x1427a81f30a0a 0xa54248888c804b 0x444430802d0352) (w 0x78c0ac8013056a 0xbe00281f309ea 0x640e282ad0ea9 0x8c40b084f50062)) (q (w 0x66002885303e6 0x186c35580610d41 0x12f400682c30002 0x5640f185190132) (w 0x4fc340835706da 0xcac0208139018a 0x4c1188019047e 0x3600281f309ea)))) (q (q (q (w 0x43c09f8211107d 0x9e4011843b002e 0x13d400982b505f6 0x6600281f30ace) (w 0xe440c483a106dd 0x10741ef88950932 0xc9c2b38019099e 0xcfc1ab835d064a)) (q (w 0x180c2d085d70682 0x18c2c985950b22 0x1c0f9809f049e 0x18c407886410d6a) (w 0x1aac34e8673000a 0x430d805f05b6 0x3400f801301e6 0x8e1f086ac803f))) (q (q (w 0x1fcc1c8880308b6 0x159c00c84cf083a 0x7c350836d064e 0x1c35a861b05b6) (w 0x13d40f980010eaa 0x3407880f3000a 0x22f2006c2c30026 0x1427a8755000e)) (q (w 0x1d52006c00d000f 0x20fc1068031023e 0x34118801b090a 0x4a200cc00503e6) (w 0x44016803106e2 0x140f981db09ea 0x1c00680190037 0x3c0128754800f))))) (q (q (q (q (w 0xc2006c007090a 0x49400483e1005e 0x140f984f506e2 0x3400d8011000e) (w 0x54015400d8eaa 0x1427a88bc8023 0x1c00483e0802b 0x6600284f50eaa)) (q (w 0x6fc01080df0a31 0x7cc27a82a10116 0x1c0048015001a 0x6e00281590eaa) (w 0x6444d8379107d 0x7cc28286d1014e 0x5400d801709ea 0x143aa80070012))) (q (q (w 0x5640f1808901fe 0x6600281f309ea 0x140f984f5018d 0xb5c22d88408037) (w 0x15f42c286750b02 0x35c00d86770e2a 0x5c018804f0e2e 0x3400281f30026)) (q (w 0xfc400c8123023e 0x1d540038009002a 0x8d40e28190802f 0x2400a801704d6) (w 0x3400c8755000e 0xf8400284f503e6 0x1427a87550012 0x1c09a4015800e)))) (q (q (q (w 0xe5403a8022802f 0x1d5400284f50d46 0x194c009800d0d6a 0x175c20e87188033) (w 0x22641ab85910ace 0x140f980130e8a 0xe2c38786408037 0x7e1bb83910746)) (q (w 0xf3407187790b69 0x116c00d8281003e 0x17c00c83e10d5a 0x1abc35a861b0ca6) (w 0x5c10987550002 0x7cc27a8013056a 0x54001800d000a 0x11a000c007001e))) (q (q (w 0xaac1528375003a 0xbe4014807b04ee 0x13740ba805100fe 0x714150800b0062) (w 0x14143688235023e 0xc006800709ea 0x3b441f801500ca 0x140f981970462)) (q (w 0x53c108400f8002 0x3b400781c102f6 0x65c032883f0462 0x3400281f309ea) (w 0x63aa8001002a 0x5c409c81c50015 0x1b4411a87dd02e6 0x8c400880030a0a)))))))) (q (w 0x7cc00080d710a6 0x54003800509ea 0x1d5400488bc8003 0x4003800509ea) (w 0x5d88a3004e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h55 h59 h61 h76 h79 h93 h95 h97 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1510,(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z406,Z1852,(R u127 Z2834 127),(R Z4018 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2063,(R u127 Z3063 127),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1180 u95 95),Z2307,Z3633,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),Z1606,Z2655,Z3911⟩,⟨Z521,(R u34 Z1922 34),Z2891,(R Z4054 u93 93)⟩,⟨Z952,(R Z2114 u97 97),Z3177,Z952⟩,⟨Z1226,Z2343,Z3719,Z1226⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),(R Z3945 u93 93)⟩,⟨Z671,Z1988,Z2958,Z4123⟩,⟨(R u82 Z1011 82),(R (R Z2196 u47 47) u59 59),(R u127 Z3258 127),(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R u127 Z2420 127),Z3765,(R u82 Z1325 82)⟩⟩,⟨⟨Z310,(R Z1794 u97 97),Z2768,(R Z3973 u79 79)⟩,⟨Z784,Z2031,Z2998,Z784⟩,⟨(R u82 Z1113 82),Z2239,Z3464,(R u82 Z1113 82)⟩,⟨Z1391,(R Z2484 u128 128),Z3831,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1539,Z2597,Z3877⟩,⟨(R u65 Z446 65),Z1867,(R u127 Z2843 127),Z4025⟩,⟨(R u82 Z901 82),Z2070,(R (R Z3093 u59 59) u64 64),(R u82 Z901 82)⟩,⟨Z1201,(R Z2325 u125 125),Z3652,Z1201⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1649,Z2678,(R Z3918 u76 76)⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1937 98),(R Z2907 u128 128),(R Z4058 u93 93)⟩,⟨Z966,(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64),Z966⟩,⟨Z1265,Z2357,Z3735,Z1265⟩⟩,⟨⟨Z249,Z1751,Z2736,Z3960⟩,⟨Z697,Z2006,Z2962,Z4132⟩,⟨Z1027,Z2209,Z3318,Z1027⟩,⟨Z1337,(R (R Z2456 u47 47) u64 64),Z3789,Z1337⟩⟩,⟨⟨Z336,(R u34 Z1803 34),Z2781,(R Z3977 u79 79)⟩,⟨Z792,Z2043,Z3013,Z792⟩,⟨Z1126,Z2252,Z3491,Z1126⟩,⟨Z1410,Z2499,Z3839,Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1551 u93 93),(R (R Z2620 u55 55) u59 59),(R Z3895 u76 76)⟩,⟨(R u65 Z452 65),Z1887,(R u127 Z2850 127),Z4030⟩,⟨(R u82 Z907 82),Z2083,Z3111,(R u82 Z907 82)⟩,⟨Z1212,Z2329,Z3680,Z1212⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1657 u95 95) u128 128),Z2691,(R (R Z3924 u76 76) u93 93)⟩,⟨Z618,(R u98 Z1950 98),Z2912,(R Z4062 u93 93)⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3221,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),Z2368,Z3756,(R u18 Z1290 18)⟩⟩,⟨⟨Z276,Z1764,Z2749,(R Z3964 u79 79)⟩,⟨Z722,Z2010,Z2966,Z4150⟩,⟨Z1053,Z2219,Z3335,Z1053⟩,⟨Z1370,(R Z2461 u64 64),Z3803,Z1370⟩⟩,⟨⟨Z353,(R u98 Z1827 98),Z2788,Z3982⟩,⟨Z819,Z2052,(R u127 Z3045 127),Z819⟩,⟨Z1161,Z2261,Z3505,Z1161⟩,⟨Z1425,(R Z2537 u97 97),Z3859,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 (R u31 Z1568 31) 63),Z2645,Z3900⟩,⟨Z512,Z1894,(R (R Z2880 u55 55) u64 64),(R Z4034 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2102,(R Z3119 u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2336,Z3686,Z1217⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R Z1729 u2 2) 34),Z2695,(R Z3933 u76 76)⟩,⟨Z653,(R (R Z1982 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z4110⟩,⟨(R u82 Z997 82),(R (R Z2191 u47 47) u59 59),(R (R Z3226 u125 125) u128 128),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2380,Z3761,(R u82 Z1316 82)⟩⟩,⟨⟨Z300,Z1779,Z2753,(R Z3969 u79 79)⟩,⟨Z778,Z2020,Z2990,Z778⟩,⟨(R u82 Z1103 82),Z2229,Z3439,(R u82 Z1103 82)⟩,⟨Z1387,Z2474,Z3827,Z1387⟩⟩,⟨⟨Z388,(R u98 Z1837 98),Z2801,Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),Z2057,(R u127 Z3056 127),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1174,(R (R Z2297 u47 47) u61 61),Z3560,Z1174⟩,⟨Z1438,(R u34 (R u18 Z2557 18) 34),Z3863,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1519,(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R u1 Z417 1),Z1854,(R u127 Z2837 127),Z4022⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3068,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1181 u95 95),Z2309,Z3635,(R Z1181 u95 95)⟩⟩,⟨⟨Z158,Z1643,Z2656,Z3914⟩,⟨Z554,Z1929,Z2897,(R Z4055 u93 93)⟩,⟨Z960,(R Z2115 u97 97),Z3195,Z960⟩,⟨Z1235,Z2345,Z3721,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z692,Z1991,(R Z2959 u125 125),Z4124⟩,⟨(R u82 Z1012 82),Z2200,(R u127 Z3260 127),(R u82 Z1012 82)⟩,⟨(R u82 Z1329 82),(R u127 Z2422 127),Z3784,(R u82 Z1329 82)⟩⟩,⟨⟨Z320,(R Z1795 u97 97),Z2769,(R Z3974 u79 79)⟩,⟨Z786,Z2039,Z3003,Z786⟩,⟨(R u82 Z1115 82),Z2242,Z3467,(R u82 Z1115 82)⟩,⟨(R Z1392 u95 95),(R Z2485 u128 128),Z3833,(R Z1392 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1540,(R (R Z2615 u55 55) u59 59),Z3878⟩,⟨(R u65 Z447 65),Z1875,(R u127 Z2846 127),Z4027⟩,⟨(R u82 Z902 82),Z2076,(R (R Z3094 u59 59) u64 64),(R u82 Z902 82)⟩,⟨Z1203,(R Z2326 u125 125),Z3661,Z1203⟩⟩,⟨⟨Z194,(R (R Z1654 u95 95) u128 128),Z2680,(R (R Z3919 u76 76) u79 79)⟩,⟨Z568,(R u98 Z1942 98),(R Z2909 u128 128),(R Z4059 u93 93)⟩,⟨Z967,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64),Z967⟩,⟨Z1277,Z2358,Z3737,Z1277⟩⟩,⟨⟨Z261,Z1752,Z2745,(R Z3961 u79 79)⟩,⟨Z700,Z2007,(R Z2963 u125 125),Z4139⟩,⟨Z1039,Z2211,Z3325,Z1039⟩,⟨Z1341,(R (R Z2458 u47 47) u64 64),Z3791,Z1341⟩⟩,⟨⟨Z342,(R u34 Z1810 34),Z2782,(R Z3978 u79 79)⟩,⟨Z795,Z2045,Z3015,Z795⟩,⟨Z1129,Z2254,Z3495,Z1129⟩,⟨Z1414,Z2511,Z3848,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 (R u31 Z1557 31) 63),Z2630,Z3896⟩,⟨Z460,Z1888,(R u127 Z2852 127),Z4031⟩,⟨(R u82 Z910 82),Z2088,Z3112,(R u82 Z910 82)⟩,⟨Z1213,Z2331,Z3682,Z1213⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1666 1) 34),Z2692,(R Z3929 u76 76)⟩,⟨Z622,Z1955,Z2920,(R Z4063 u93 93)⟩,⟨(R u18 Z973 18),(R u98 Z2160 98),Z3222,(R u18 Z973 18)⟩,⟨(R u18 Z1293 18),Z2369,Z3758,(R u18 Z1293 18)⟩⟩,⟨⟨Z283,Z1765,(R Z2750 u125 125),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u31 Z741 31),Z2011,Z2968,Z4152⟩,⟨Z1065,Z2221,Z3339,Z1065⟩,⟨Z1375,Z2465,Z3806,Z1375⟩⟩,⟨⟨Z356,(R u98 Z1828 98),Z2794,(R Z3985 u93 93)⟩,⟨Z823,Z2053,(R u127 Z3050 127),Z823⟩,⟨Z1162,Z2266,Z3517,Z1162⟩,⟨Z1427,(R Z2538 u97 97),Z3860,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 (R u31 Z1569 31) 63),Z2646,(R Z3902 u93 93)⟩,⟨Z513,(R Z1900 u97 97),(R (R Z2881 u55 55) u64 64),(R Z4050 u93 93)⟩,⟨Z917,Z2103,(R Z3120 u128 128),Z917⟩,⟨Z1222,Z2338,Z3697,Z1222⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),Z2696,(R Z3938 u76 76)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z1983 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z4113⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R u127 Z2411 127),Z3762,(R u82 Z1319 82)⟩⟩,⟨⟨Z307,Z1780,Z2755,(R Z3970 u79 79)⟩,⟨Z779,Z2021,Z2992,Z779⟩,⟨(R u82 Z1107 82),Z2230,Z3458,(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),Z2476,Z3828,(R Z1388 u95 95)⟩⟩,⟨⟨Z402,(R u98 Z1839 98),Z2802,Z4010⟩,⟨(R u18 (R u1 Z838 1) 18),Z2060,(R u127 Z3057 127),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),(R (R Z2299 u47 47) u61 61),Z3596,(R Z1176 u95 95)⟩,⟨Z1452,(R u34 (R u18 Z2560 18) 34),Z3864,Z1452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1520,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R u65 Z434 65),Z1860,(R u127 Z2840 127),Z4023⟩,⟨(R u82 (R u65 Z866 65) 82),Z2065,Z3071,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R Z2323 u125 125),Z3639,Z1182⟩⟩,⟨⟨Z159,Z1644,Z2664,Z3915⟩,⟨Z558,(R u98 Z1932 98),Z2901,(R Z4056 u93 93)⟩,⟨Z961,(R u34 Z2119 34),Z3196,Z961⟩,⟨Z1256,Z2348,Z3722,Z1256⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨Z694,Z1993,(R Z2960 u125 125),Z4130⟩,⟨Z1021,Z2203,(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128),Z1021⟩,⟨(R u82 Z1332 82),(R u127 Z2425 127),Z3786,(R u82 Z1332 82)⟩⟩,⟨⟨Z329,(R Z1796 u97 97),Z2776,(R Z3975 u79 79)⟩,⟨Z788,Z2040,Z3004,Z788⟩,⟨(R u82 Z1119 82),Z2243,Z3488,(R u82 Z1119 82)⟩,⟨(R Z1393 u95 95),(R Z2486 u128 128),Z3835,(R Z1393 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1541,(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u65 Z449 65),Z1882,(R u127 Z2847 127),Z4028⟩,⟨(R u82 Z903 82),Z2077,(R (R Z3096 u59 59) u64 64),(R u82 Z903 82)⟩,⟨Z1210,(R Z2327 u125 125),Z3665,Z1210⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1655 u95 95) u128 128),Z2681,(R Z3921 u76 76)⟩,⟨Z588,(R u98 Z1943 98),(R Z2910 u128 128),(R Z4060 u93 93)⟩,⟨Z970,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64),Z970⟩,⟨(R Z1286 u93 93),Z2363,Z3738,(R Z1286 u93 93)⟩⟩,⟨⟨Z262,Z1754,(R Z2747 u125 125),(R Z3962 u79 79)⟩,⟨Z710,Z2008,(R Z2964 u125 125),Z4140⟩,⟨Z1044,Z2214,Z3328,Z1044⟩,⟨Z1355,(R (R Z2459 u47 47) u64 64),Z3792,Z1355⟩⟩,⟨⟨Z345,Z1824,Z2783,(R Z3979 u79 79)⟩,⟨Z817,Z2047,Z3016,Z817⟩,⟨Z1156,Z2255,Z3496,Z1156⟩,⟨Z1421,Z2513,Z3854,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 (R u31 Z1563 31) 63),Z2642,(R Z3897 u79 79)⟩,⟨Z471,Z1892,Z2855,Z4032⟩,⟨(R u82 Z912 82),Z2091,Z3117,(R u82 Z912 82)⟩,⟨Z1214,Z2332,Z3683,Z1214⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1668 1) 34),Z2693,(R Z3930 u76 76)⟩,⟨Z628,Z1958,(R (R Z2933 u59 59) u61 61),(R Z4064 u93 93)⟩,⟨(R u18 Z981 18),Z2166,(R (R Z3224 u125 125) u128 128),(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),Z2371,Z3759,(R u18 Z1297 18)⟩⟩,⟨⟨Z287,Z1766,(R Z2751 u125 125),(R Z3966 u79 79)⟩,⟨(R Z746 u47 47),Z2018,Z2977,Z4162⟩,⟨(R Z1074 u93 93),Z2222,Z3341,(R Z1074 u93 93)⟩,⟨Z1376,Z2468,Z3813,Z1376⟩⟩,⟨⟨Z369,(R u98 Z1829 98),Z2795,(R Z3986 u93 93)⟩,⟨(R (R Z825 u76 76) u79 79),Z2054,(R u127 Z3051 127),(R (R Z825 u76 76) u79 79)⟩,⟨Z1168,(R Z2271 u76 76),Z3524,Z1168⟩,⟨Z1429,(R Z2539 u97 97),Z3861,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R u31 Z1572 31) 63),Z2647,Z3906⟩,⟨Z516,(R Z1901 u97 97),(R (R Z2883 u55 55) u64 64),(R Z4051 u93 93)⟩,⟨Z938,Z2109,Z3121,Z938⟩,⟨Z1223,Z2339,Z3716,Z1223⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),Z2697,(R Z3940 u79 79)⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z1984 u47 47) u55 55),Z2947,Z4115⟩,⟨(R u82 Z1007 82),(R Z2194 u59 59),(R Z3229 u128 128),(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),(R u127 Z2414 127),Z3763,(R u82 Z1322 82)⟩⟩,⟨⟨Z308,Z1789,Z2757,(R Z3971 u79 79)⟩,⟨Z781,Z2027,Z2994,Z781⟩,⟨(R u82 Z1108 82),Z2232,Z3462,(R u82 Z1108 82)⟩,⟨(R Z1389 u95 95),Z2479,Z3829,(R Z1389 u95 95)⟩⟩,⟨⟨Z403,(R u98 Z1840 98),Z2804,Z4016⟩,⟨(R u18 (R u1 Z840 1) 18),Z2061,(R u127 Z3061 127),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1177 u95 95),(R (R Z2300 u47 47) u61 61),Z3620,(R Z1177 u95 95)⟩,⟨(R Z1472 u61 61),(R u34 (R u18 Z2561 18) 34),Z3866,(R Z1472 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1538,Z2594,Z3876⟩,⟨(R u65 Z443 65),Z1866,(R u127 Z2841 127),Z4024⟩,⟨(R u18 (R Z900 u2 2) 18),Z2067,(R (R Z3092 u59 59) u64 64),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,Z2324,Z3641,Z1198⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1646,Z2665,Z3917⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1936 98),Z2904,(R Z4057 u93 93)⟩,⟨Z962,(R u34 Z2126 34),(R (R Z3198 u61 61) u64 64),Z962⟩,⟨Z1264,Z2356,Z3733,Z1264⟩⟩,⟨⟨Z244,Z1746,Z2733,Z3952⟩,⟨Z695,Z2005,(R Z2961 u125 125),Z4131⟩,⟨Z1023,Z2205,Z3317,Z1023⟩,⟨(R u82 Z1334 82),Z2435,Z3787,(R u82 Z1334 82)⟩⟩,⟨⟨Z332,(R u34 Z1801 34),Z2778,(R Z3976 u79 79)⟩,⟨Z790,Z2042,Z3007,Z790⟩,⟨(R u82 Z1120 82),Z2250,Z3489,(R u82 Z1120 82)⟩,⟨Z1394,Z2488,Z3837,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1542,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R u65 Z450 65),Z1886,(R u127 Z2849 127),Z4029⟩,⟨(R u82 Z906 82),Z2080,Z3099,(R u82 Z906 82)⟩,⟨Z1211,(R Z2328 u125 125),Z3677,Z1211⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1656 u95 95) u128 128),Z2682,(R Z3922 u76 76)⟩,⟨Z590,(R u98 Z1948 98),(R Z2911 u128 128),(R Z4061 u93 93)⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3220,(R u18 Z971 18)⟩,⟨Z1288,Z2367,Z3741,Z1288⟩⟩,⟨⟨Z263,Z1763,(R Z2748 u125 125),(R Z3963 u79 79)⟩,⟨Z713,Z2009,Z2965,Z4146⟩,⟨Z1052,Z2217,Z3333,Z1052⟩,⟨Z1369,(R (R Z2460 u47 47) u64 64),Z3801,Z1369⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1826 98),Z2787,(R Z3980 u79 79)⟩,⟨Z818,Z2051,Z3017,Z818⟩,⟨Z1158,Z2257,Z3500,Z1158⟩,⟨Z1424,Z2525,Z3858,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 (R u31 Z1566 31) 63),Z2644,Z3899⟩,⟨(R Z484 u2 2),Z1893,Z2859,Z4033⟩,⟨(R u82 Z914 82),Z2100,(R Z3118 u128 128),(R u82 Z914 82)⟩,⟨Z1216,Z2333,Z3684,Z1216⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1669 1) 34),Z2694,(R Z3931 u76 76)⟩,⟨Z651,(R (R Z1979 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z4109⟩,⟨(R u18 Z985 18),Z2170,(R (R Z3225 u125 125) u128 128),(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),Z2376,Z3760,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1777,(R Z2752 u125 125),(R Z3967 u79 79)⟩,⟨Z777,Z2019,Z2978,Z4164⟩,⟨Z1076,Z2223,Z3418,Z1076⟩,⟨Z1381,Z2470,Z3826,Z1381⟩⟩,⟨⟨Z372,(R u98 Z1836 98),Z2799,Z4000⟩,⟨(R u18 (R u1 Z833 1) 18),Z2055,(R u127 Z3055 127),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1171,Z2276,Z3546,Z1171⟩,⟨Z1433,(R u34 (R u18 Z2551 18) 34),Z3862,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 (R u31 Z1573 31) 63),Z2652,Z3909⟩,⟨Z519,(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64),(R Z4053 u93 93)⟩,⟨Z948,(R Z2112 u97 97),(R Z3122 u128 128),Z948⟩,⟨Z1225,Z2341,Z3718,Z1225⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1737 98),Z2699,Z3942⟩,⟨(R (R Z668 u79 79) u93 93),Z1985,Z2948,Z4122⟩,⟨(R u82 Z1009 82),(R (R Z2195 u47 47) u59 59),(R u127 Z3257 127),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R u127 Z2416 127),Z3764,(R u82 Z1323 82)⟩⟩,⟨⟨Z309,Z1792,Z2767,(R Z3972 u79 79)⟩,⟨Z782,Z2030,Z2995,Z782⟩,⟨(R u82 Z1109 82),Z2233,Z3463,(R u82 Z1109 82)⟩,⟨(R Z1390 u95 95),(R Z2482 u128 128),Z3830,(R Z1390 u95 95)⟩⟩,⟨⟨Z405,(R u98 Z1841 98),Z2805,Z4017⟩,⟨(R u82 (R u65 Z859 65) 82),Z2062,(R u127 Z3062 127),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1179 u95 95),(R (R Z2302 u47 47) u61 61),Z3632,(R Z1179 u95 95)⟩,⟨Z1500,(R u98 (R u82 Z2577 82) 98),Z3868,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
