import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2538730 : Store4 := (node (node (node (node (node (lf 90119) (lf 7852204085) (lf 1859683) (lf 102264245534736)) (node (lf 47832447000599) (lf 851282596235411612) (lf 7852679251) (lf 10604183582)) (node (lf 35736342732825) (lf 5436448781) (lf 3424537) (lf 1876032)) (node (lf 128654538801323) (lf 16443482325) (lf 3490127) (lf 15436021862))) (node (node (lf 5033517067) (lf 1396146674501828630) (lf 2007269) (lf 12214255640)) (node (lf 50029859676187) (lf 1876181) (lf 66528306159701) (lf 100067235512366)) (node (lf 434221) (lf 113813078204559) (lf 3309861) (lf 983107)) (node (lf 1433647) (lf 53332287348809) (lf 3539297) (lf 1433647))) (node (node (lf 43433863667727) (lf 66524816023593) (lf 66528037642313) (lf 95667980976156)) (node (lf 33537051025429) (lf 1646665) (lf 876603) (lf 12214337590)) (node (lf 100617059377319) (lf 114912858316945) (lf 3359031) (lf 128657222615126)) (node (lf 62125695688745) (lf 51133398212635) (lf 3342701) (lf 62125695688745))) (node (node (lf 1728661) (lf 103366643826842) (lf 129758144512170) (lf 10603487262)) (node (lf 1288046537603203086) (lf 50033081294923) (lf 3227907) (lf 117660227125306)) (node (lf 11342766217) (lf 1744981) (lf 3178821) (lf 917600)) (node (lf 11289920815357093109794) (lf 53332555767837) (lf 3449251) (lf 11289920815357093109794)))) (node (node (node (lf 2617319431) (lf 12416622771) (lf 133606435250403) (lf 117657408552976)) (node (lf 47832446984199) (lf 1441187618913386528) (lf 7718199347) (lf 524323)) (node (lf 35736342700049) (lf 14832738507) (lf 3326235) (lf 16241279040)) (node (lf 7315234859) (lf 1540279456911474758) (lf 3359063) (lf 16241279088))) (node (node (lf 112161729937549) (lf 828762948696850582) (lf 1612345848116297766) (lf 13825064984)) (node (lf 10404369013426366930954) (lf 56630151028807) (lf 16443662517) (lf 113261375242286)) (node (lf 1876137) (lf 113813011087502) (lf 3326247) (lf 13825253454)) (node (lf 1360113478899417102) (lf 66526426882073) (lf 3309923) (lf 1360113478899417102))) (node (node (lf 113811198828687) (lf 4094124083) (lf 128108608430249) (lf 10469531676)) (node (lf 85835946946058649289785356) (lf 7047094345) (lf 2007261) (lf 119858981978166)) (node (lf 100067236446375) (lf 50033618231379) (lf 3522871) (lf 14630518874)) (node (lf 62126769446957) (lf 121510733439179) (lf 3457393) (lf 62126769446957))) (node (node (lf 1466523) (lf 1548349) (lf 13429720636300764741676) (lf 10603724830)) (node (lf 87971601793166) (lf 120410416455883) (lf 3326211) (lf 15369453626)) (node (lf 15637815465) (lf 6241853525) (lf 3293509) (lf 15436914790)) (node (lf 133603213615283) (lf 121510733455517) (lf 3162491) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 12416622741) (lf 1876069) (lf 128652524994576)) (node (lf 118209782210711) (lf 680003) (lf 134706483716275) (lf 14630469667)) (node (lf 88521357631633) (lf 15906513101) (lf 3440927) (lf 14630469699)) (node (lf 7315365933) (lf 118211661586583) (lf 3244381) (lf 7315365933))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 127558852821190) (lf 827416)) (node (lf 12550643867) (lf 98531217821732469624815622) (lf 1693419988130267192) (lf 11677769774)) (node (lf 125356406571176) (lf 53331750412361) (lf 3440943) (lf 13825343566)) (node (lf 792729753094504590) (lf 53332287234073) (lf 3457383) (lf 792729753094504590))) (node (node (lf 113261375897743) (lf 3959840795) (lf 7315742795) (lf 10469769244)) (node (lf 103914654638229) (lf 14027399367) (lf 1810621) (lf 126456051843126)) (node (lf 3288670247) (lf 133605092925651) (lf 3350935) (lf 128657491050586)) (node (lf 97318524526737) (lf 120960977617098) (lf 3359091) (lf 97318524526737))) (node (node (lf 29139004497941) (lf 35738221977629) (lf 62129722695729) (lf 119857371365406)) (node (lf 18144022470681) (lf 119860593524939) (lf 3514795) (lf 133053390143546)) (node (lf 1400875) (lf 6241820693) (lf 3342663) (lf 1876080)) (node (lf 16308953267) (lf 14832803997) (lf 3342715) (lf 16308953267)))) (node (node (node (lf 1812062219) (lf 1499191) (lf 958565) (lf 10469212184)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 134156727894194) (lf 15704342563)) (node (lf 352291) (lf 1504246261309063238) (lf 3178789) (lf 15435874371)) (node (lf 11611234445) (lf 118211594469526) (lf 3440993) (lf 11611234445))) (node (node (lf 43433863536651) (lf 35737953558553) (lf 1908841) (lf 917528)) (node (lf 14698143899) (lf 127008023109831) (lf 942187) (lf 11677859886)) (node (lf 56628003266567) (lf 62127843434513) (lf 3162419) (lf 14362083414)) (node (lf 96218677297294) (lf 14564360392) (lf 3342697) (lf 96218677297294))) (node (node (lf 7674566190327676371080) (lf 103916399648923) (lf 130307900334251) (lf 128653330300956)) (node (lf 17044242358287) (lf 15638077641) (lf 15906611389) (lf 12214796342)) (node (lf 7046832169) (lf 133605361377491) (lf 3473729) (lf 827488)) (node (lf 1466419) (lf 1810525) (lf 3342709) (lf 1466419))) (node (node (lf 116560313417877) (lf 12685107373) (lf 1657386792527724592) (lf 126454441230366)) (node (lf 53328528793625) (lf 6241755211) (lf 3522833) (lf 14362001472)) (node (lf 129204361732267) (lf 16443416787) (lf 3391821) (lf 1876088)) (node (lf 4094074931) (lf 1585320401323098192) (lf 85771570872336) (lf 4094074931))))) (node (node (node (node (lf 548875) (lf 4094074901) (lf 63229100089443) (lf 9664200720)) (node (lf 30238650327047) (lf 35738222010417) (lf 7852679219) (lf 11677319203)) (node (lf 53328528777241) (lf 7315628109) (lf 3490073) (lf 15435874368)) (node (lf 128655344107691) (lf 16443416725) (lf 3539279) (lf 15704391786))) (node (node (lf 1155085) (lf 1396146674501730326) (lf 1892455) (lf 12482723864)) (node (lf 32437673615371) (lf 125358554317000) (lf 66528306159669) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3326245) (lf 117661569302606)) (node (lf 26941189316623) (lf 66526963769431) (lf 3162467) (lf 26941189316623))) (node (node (lf 96217938927759) (lf 66524816023577) (lf 66528037642281) (lf 100066027552796)) (node (lf 51129237069845) (lf 5436416071) (lf 745531) (lf 12214362166)) (node (lf 127005338443943) (lf 114912858284177) (lf 3424567) (lf 14362214486)) (node (lf 35737416622097) (lf 6241869851) (lf 3285391) (lf 35737416622097))) (node (node (lf 1269911) (lf 103366643761306) (lf 129758144315562) (lf 95668115193886)) (node (lf 87421577519247) (lf 43435877294091) (lf 3285391) (lf 119859250413626)) (node (lf 15637749927) (lf 5973385299) (lf 3195205) (lf 16241279072)) (node (lf 102816619602099) (lf 53332555702301) (lf 3473785) (lf 102816619602099)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 128658297356515) (lf 119856431841296)) (node (lf 12282224791) (lf 1441187618644951072) (lf 63228563054643) (lf 548899)) (node (lf 53328528744465) (lf 15906480331) (lf 3391773) (lf 983104)) (node (lf 4094042157) (lf 1540279456911474710) (lf 3424599) (lf 983152))) (node (node (lf 112161730035853) (lf 101167352135846) (lf 1612345848116068390) (lf 14362001432)) (node (lf 10671595675) (lf 56630687948871) (lf 1103514964915290292) (lf 117659421818926)) (node (lf 1482925) (lf 1712209) (lf 3162411) (lf 15369617486)) (node (lf 1360113478899384334) (lf 66526963769429) (lf 3342691) (lf 1360113478899384334))) (node (node (lf 95668115996815) (lf 4094124075) (lf 128108407095464) (lf 113260167282716)) (node (lf 85837127663781805736280084) (lf 5436416009) (lf 2007229) (lf 12214599734)) (node (lf 126455515512999) (lf 63228026216531) (lf 3440955) (lf 14630559834)) (node (lf 35737416572945) (lf 121510733439131) (lf 3482023) (lf 35737416572945))) (node (node (lf 1728667) (lf 35738222026805) (lf 15906726093) (lf 10603749406)) (node (lf 87971601760398) (lf 129206509478091) (lf 3350935) (lf 126456320278586)) (node (lf 12416524425) (lf 7852466261) (lf 3342661) (lf 15704342629)) (node (lf 16308936883) (lf 14832853197) (lf 3187075) (lf 16308936883)))) (node (node (node (lf 4765048839) (lf 16443187381) (lf 827491) (lf 9664593936)) (node (lf 31338296188951) (lf 811075) (lf 134706483585203) (lf 786467)) (node (lf 10805821596) (lf 15906611405) (lf 3473695) (lf 786499)) (node (lf 7315234829) (lf 118761685926086) (lf 3318163) (lf 7315234829))) (node (node (lf 43433863553039) (lf 1515577) (lf 127558852821158) (lf 1875992)) (node (lf 14698127515) (lf 118211393167559) (lf 1693419988130136120) (lf 15369355310)) (node (lf 1368103) (lf 62127843434569) (lf 3457327) (lf 133054732320846)) (node (lf 96768768688294) (lf 66526963769369) (lf 3506535) (lf 96768768688294))) (node (node (lf 44532435656719) (lf 3959775259) (lf 7315742763) (lf 10469810204)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 16443613405) (lf 128655075131446)) (node (lf 3825541159) (lf 133605361361107) (lf 3375425) (lf 14630649946)) (node (lf 97318524493969) (lf 120960977617050) (lf 3178869) (lf 97318524493969))) (node (node (lf 46731190542357) (lf 35738221912093) (lf 62129454063665) (lf 10603986974)) (node (lf 35736342749213) (lf 128656686547147) (lf 3547567) (lf 12483231802)) (node (lf 32438747504683) (lf 7852433429) (lf 3162443) (lf 16241279077)) (node (lf 16308986035) (lf 995415378645057692) (lf 3416479) (lf 16308986035)))) (node (node (node (lf 2885804043) (lf 31339772698647) (lf 1876195) (lf 10603446296)) (node (lf 1269787) (lf 1745097) (lf 134156727763122) (lf 917539)) (node (lf 417827) (lf 1504246261309063182) (lf 3195173) (lf 15704342595)) (node (lf 15906218155) (lf 1777753) (lf 3473761) (lf 15906218155))) (node (node (lf 25840603750407) (lf 66524816023607) (lf 66528037642343) (lf 16241279000)) (node (lf 120409073901723) (lf 117661570236615) (lf 942171) (lf 133052584837166)) (node (lf 88858040197222780681601030) (lf 62128917192781) (lf 3277107) (lf 14362124374)) (node (lf 1450033) (lf 1794139) (lf 3178861) (lf 1450033))) (node (node (lf 7674638256168252850316) (lf 103916399583387) (lf 130307900137643) (lf 10469900316)) (node (lf 1288047087694594070) (lf 15638143177) (lf 134156258083004) (lf 12482773050)) (node (lf 7046897705) (lf 14698602707) (lf 3506497) (lf 1876064)) (node (lf 32439284441139) (lf 53332555817045) (lf 3252619) (lf 32439284441139))) (node (node (lf 1237015) (lf 12685107357) (lf 1657386792259289136) (lf 128653464518686)) (node (lf 35736342749201) (lf 7315497035) (lf 3293461) (lf 14630469696)) (node (lf 129205167038635) (lf 14832836821) (lf 3359055) (lf 128658296356966)) (node (lf 7852171315) (lf 1585320401323098144) (lf 86871082516496) (lf 7852171315))))) (node (node (node (node (lf 1161964990027087878) (lf 7852236853) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 47830836371463) (lf 1441187618913452080) (lf 64329148424243) (lf 12214255651)) (node (lf 53328528777233) (lf 100344827939109294114947084) (lf 3522841) (lf 15704342592)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3293523) (lf 133056611369066))) (node (node (lf 42333143932939) (lf 1396146124410372118) (lf 57731273252903) (lf 524312)) (node (lf 50029859659787) (lf 1630279) (lf 13724904574675183108148) (lf 11677466670)) (node (lf 1417385) (lf 114363102478478) (lf 3162407) (lf 119860592590926)) (node (lf 25841409253391) (lf 53332287348761) (lf 3228003) (lf 25841409253391))) (node (node (lf 113810124972175) (lf 12416614568) (lf 108807456308923179341512744) (lf 102265050841116)) (node (lf 51131384569883) (lf 5973286983) (lf 1702423338423107642) (lf 113261912113206)) (node (lf 127005875314855) (lf 114912656949392) (lf 3473719) (lf 133055269191766)) (node (lf 62126769446959) (lf 6107586587) (lf 3375473) (lf 62126769446959))) (node (node (lf 1466519) (lf 846779546229620890) (lf 129207784521898) (lf 100066161770526)) (node (lf 720663361889681550) (lf 50033081278475) (lf 3293443) (lf 12483035194)) (node (lf 12416589993) (lf 6241820755) (lf 3227973) (lf 983136)) (node (lf 133602945179827) (lf 12839352759550854397980) (lf 3506553) (lf 133602945179827)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 133056343867619) (lf 9664462864)) (node (lf 14429708439) (lf 581699) (lf 13651113095330339110962) (lf 13825064995)) (node (lf 53330676293657) (lf 13758980237) (lf 3359007) (lf 13825065027)) (node (lf 3288702989) (lf 1540279456911376406) (lf 3473751) (lf 16241328242))) (node (node (lf 1171471) (lf 101167352135830) (lf 1612345298024710182) (lf 14630469656)) (node (lf 102815008792731) (lf 47834057990151) (lf 66527500640313) (lf 119858445107246)) (node (lf 1876141) (lf 53331750412365) (lf 3326251) (lf 126457662455886)) (node (lf 1360112928808026126) (lf 53332287332377) (lf 3359079) (lf 1360112928808026126))) (node (node (lf 113260302041231) (lf 4094124059) (lf 1925227) (lf 117658213859356)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 1941725) (lf 12214640694)) (node (lf 126456052383911) (lf 12470512453668838203458) (lf 3473723) (lf 15369715802)) (node (lf 62126769446953) (lf 121510733373595) (lf 3506545) (lf 62126769446953))) (node (node (lf 1728691) (lf 35738222026797) (lf 15906726061) (lf 113260301500446)) (node (lf 87421510402190) (lf 129207314784459) (lf 3449251) (lf 128655343566906)) (node (lf 15637881001) (lf 5973385237) (lf 3162439) (lf 15705350250)) (node (lf 12550856883) (lf 121510733389981) (lf 3219847) (lf 12550856883)))) (node (node (node (lf 2885787659) (lf 12685058197) (lf 860261) (lf 133050571571216)) (node (lf 48930482233367) (lf 696397) (lf 133605898215603) (lf 1876003)) (node (lf 10805805200) (lf 8707854109071898132620) (lf 3490079) (lf 827459)) (node (lf 11879686315) (lf 118761685926038) (lf 3375457) (lf 11879686315))) (node (node (lf 25840603750411) (lf 35737953558581) (lf 127558852591782) (lf 15435874328)) (node (lf 120409073885339) (lf 127007486189767) (lf 1693419987324829752) (lf 126455514972206)) (node (lf 30239724216359) (lf 62128917192783) (lf 3506479) (lf 13825409102)) (node (lf 96768768688270) (lf 14564376788) (lf 3539303) (lf 96768768688270))) (node (node (lf 82209907429036952849072140) (lf 11584825526706189451290) (lf 7181262891) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 16443613373) (lf 12214730806)) (node (lf 3825606697) (lf 14698586323) (lf 3408193) (lf 133055537627226)) (node (lf 97318457409704) (lf 120960977551514) (lf 3277173) (lf 97318457409704))) (node (node (lf 1243039680132481045) (lf 11658617006051033448476) (lf 1657386792527921232) (lf 10604027934)) (node (lf 53328528793629) (lf 128657491853515) (lf 3383707) (lf 548928)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3244363) (lf 16242221170)) (node (lf 1482805) (lf 53332555800657) (lf 3383707) (lf 1482805)))) (node (node (node (lf 5033287691) (lf 30239992635415) (lf 1908965) (lf 286744)) (node (lf 17044376608779) (lf 1876169) (lf 133605831098546) (lf 16241279011)) (node (lf 811043) (lf 1504246261309030414) (lf 3227941) (lf 917571)) (node (lf 12685025453) (lf 53332287348821) (lf 3490145) (lf 12685025453))) (node (node (lf 43432789794823) (lf 66524279136281) (lf 62129454243913) (lf 983064)) (node (lf 14698373275) (lf 126457663258823) (lf 942139) (lf 11677925422)) (node (lf 88859811084653856798556166) (lf 62128917192777) (lf 3309875) (lf 15369683030)) (node (lf 35737416622125) (lf 6241869907) (lf 3244397) (lf 35737416622125))) (node (node (lf 7674638256168252850312) (lf 102816351084699) (lf 129207851638955) (lf 133051376877596)) (node (lf 1288047087694594062) (lf 15638012041) (lf 3162371) (lf 12482797626)) (node (lf 11879653543) (lf 16309215443) (lf 3522881) (lf 15435874400)) (node (lf 63225610018867) (lf 53332555817037) (lf 3375481) (lf 63225610018867))) (node (node (lf 30238650343447) (lf 12685058205) (lf 1990771) (lf 10604118046)) (node (lf 53328528793617) (lf 6241787981) (lf 3326229) (lf 786496)) (node (lf 129205167055019) (lf 16443449557) (lf 3440975) (lf 15435956326)) (node (lf 4094107701) (lf 1585320401323032608) (lf 95667175669776) (lf 4094107701))))) (node (node (node (node (lf 1006706695) (lf 7852171285) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 47832447049751) (lf 1441187618913452064) (lf 7718330451) (lf 12482723875)) (node (lf 53330676293661) (lf 14027432139) (lf 3244315) (lf 917568)) (node (lf 4094009387) (lf 1761367) (lf 3342675) (lf 15704457322))) (node (node (lf 112711552868493) (lf 101717107859607) (lf 1612345848116297798) (lf 548888)) (node (lf 50031738740763) (lf 47834058006599) (lf 16443662549) (lf 11677491246)) (node (lf 1482921) (lf 114363102445710) (lf 3211559) (lf 13825212494)) (node (lf 1360113478899417126) (lf 66526426882121) (lf 3260771) (lf 1360113478899417126))) (node (node (lf 113811198713999) (lf 1531963) (lf 108807751456828358694338600) (lf 10469507100)) (node (lf 51131384569877) (lf 5973352521) (lf 2007277) (lf 117659958689846)) (node (lf 127005875364007) (lf 1728595) (lf 3506487) (lf 14362280022)) (node (lf 62125695688721) (lf 6107521051) (lf 3441009) (lf 62125695688721))) (node (node (lf 1728663) (lf 102816283967642) (lf 1941613) (lf 102265185058846)) (node (lf 87971601793174) (lf 99740291233316286277107722) (lf 3318163) (lf 12483076154)) (node (lf 11879653513) (lf 7852433491) (lf 3260741) (lf 15435874405)) (node (lf 12550840499) (lf 14832853205) (lf 3539321) (lf 12550840499)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 133056612303075) (lf 126453501706256)) (node (lf 14429905047) (lf 614467) (lf 134706483716307) (lf 14362001443)) (node (lf 53330676293649) (lf 14832771277) (lf 3408159) (lf 14362001475)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3539287) (lf 7315267629))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 127008828350631) (lf 786456)) (node (lf 120407194837147) (lf 98530627489893313900199942) (lf 1693419988130267224) (lf 11677728814)) (node (lf 1876149) (lf 62127843434573) (lf 3359023) (lf 128656685744206)) (node (lf 96218744414351) (lf 66526963769417) (lf 3424615) (lf 96218744414351))) (node (node (lf 113261375783055) (lf 3959840811) (lf 7315742819) (lf 119857237147676)) (node (lf 103914386186389) (lf 7047028745) (lf 1941693) (lf 15369420854)) (node (lf 1384489) (lf 120410953392339) (lf 3277117) (lf 126458467762266)) (node (lf 62126769446929) (lf 120410684874907) (lf 3539313) (lf 62126769446929))) (node (node (lf 945853788618670228) (lf 35738222026781) (lf 1067481769849749676) (lf 117658348077086)) (node (lf 1318945) (lf 129207314800843) (lf 3482023) (lf 12483166266)) (node (lf 15637749897) (lf 7852499029) (lf 3211591) (lf 917605)) (node (lf 133603213631667) (lf 14832853149) (lf 3244411) (lf 133603213631667)))) (node (node (node (lf 5033271307) (lf 16443154581) (lf 893029) (lf 9664659472)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 134156727894226) (lf 15435874339)) (node (lf 319523) (lf 1695823) (lf 3522847) (lf 1876035)) (node (lf 12684992683) (lf 118761685827734) (lf 3408225) (lf 12684992683))) (node (node (lf 43432789794827) (lf 35737953558569) (lf 127008761233574) (lf 15704342552)) (node (lf 12550660251) (lf 127008023060679) (lf 13872496542763149099064) (lf 128654538260526)) (node (lf 56628540203047) (lf 53331750412305) (lf 3522863) (lf 119861129461846)) (node (lf 96768768655502) (lf 14564376776) (lf 3211625) (lf 96768768655502))) (node (node (lf 82209907429036952849072136) (lf 103916399648939) (lf 130307900334283) (lf 126454307012636)) (node (lf 1302559) (lf 14564335817) (lf 16443482301) (lf 133053121708086)) (node (lf 3288670217) (lf 16309199059) (lf 3440961) (lf 14630715482)) (node (lf 97318323159184) (lf 120410617757850) (lf 3309941) (lf 97318323159184))) (node (node (lf 1243039680132513813) (lf 12685107381) (lf 1657386792527921200) (lf 15369224222)) (node (lf 35736342749209) (lf 1679437) (lf 3457297) (lf 13825065024)) (node (lf 102816082665643) (lf 14832804051) (lf 3342667) (lf 983141)) (node (lf 3825639475) (lf 53332287299617) (lf 9663873040) (lf 3825639475)))) (node (node (node (lf 2885902347) (lf 1396146674501828646) (lf 1941733) (lf 11677319192)) (node (lf 32437673631771) (lf 1745101) (lf 2007157) (lf 983075)) (node (lf 434217) (lf 1504245711217672206) (lf 3260709) (lf 16241279043)) (node (lf 15906250925) (lf 66526426882133) (lf 3514795) (lf 15906250925))) (node (node (lf 43433863536647) (lf 66524816023605) (lf 66527500755017) (lf 86871887822876)) (node (lf 1286173) (lf 126458200129735) (lf 876635) (lf 102266795671606)) (node (lf 88859811120682653817520134) (lf 62128917192721) (lf 3326259) (lf 126458199326806)) (node (lf 35737416622121) (lf 6241869899) (lf 3309933) (lf 35737416622121))) (node (node (lf 1466517) (lf 103366643826858) (lf 129758144512202) (lf 10469965852)) (node (lf 1288047087694561294) (lf 1663051) (lf 3187075) (lf 113262180548666)) (node (lf 12416524455) (lf 16309248211) (lf 3547567) (lf 15704342624)) (node (lf 63225878470707) (lf 53332555816989) (lf 3424633) (lf 63225878470707))) (node (node (lf 47830836387863) (lf 12684992669) (lf 7852679267) (lf 133051511095326)) (node (lf 53330676293663) (lf 7315529805) (lf 3375385) (lf 827456)) (node (lf 102266259734699) (lf 14564368533) (lf 3457359) (lf 133056342933606)) (node (lf 3825639445) (lf 1585320401054597152) (lf 100065222246416) (lf 3825639445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a23c7c3590725 0x73c3524791882e 0x7143014793838e 0xc623cac7930bfa) (w 0x90c31c4797866a 0x1e6e16b82a28f33 0x1e76194832705d6 0x1e7e19482d10649)) (q (w 0x11ea3d0c2a5084d 0x109c3c047a38f2a 0x183c01781a88f4b 0x16b421386790d6a) (w 0x11ec2e284f50a5e 0x17d42d6402f8f2a 0x10b43d4c5530f4f 0x4dc0e1828b0f57))) (q (q (w 0x1ae430984ad01fe 0x1df43b086d50cfa 0x17d428647ad8f16 0x36c3d8c5530f5f) (w 0x3fc053828b0f67 0x10ec3a786790dd6 0x178429847b5895a 0x69c3dcc5af0f6f)) (q (w 0x1b6435e8137085a 0x1ed43ae47bb8f02 0x1eb43ca87bb0876 0x5fc0cc83150682) (w 0x5c4046806304c2 0x10ec3b2419980f6 0xecc31a47ad8eba 0x154a3dec43b0f6b)))) (q (q (q (w 0xecc31c47bf8bea 0x6623e0c78b0ec2 0x117c2008463011e 0x29c06d419985d6) (w 0x1a0437980ff0f87 0xcac01747c58eae 0x1f040b8804b064a 0x1f1e0318260805f)) (q (w 0xd0418a802702fe 0x117c2008199005e 0x9e1758463011a 0x11c017c3410649) (w 0x12c427785e28333 0x109c11d87c98b62 0x1f2e3ae87650d96 0xa2c2aec4f30ab9))) (q (q (w 0x8ec0e785b50f9b 0x18842fb842701fe 0x1f3e1d986350c36 0x1f142d785e10a21) (w 0x1e963e587cf0f4a 0x1ed63c087b50eb9 0x145414584f10ab5 0x3fc11c81cf0f97)) (q (w 0x1a0431e86170f8a 0x1e943d6843b0db2 0x5f404781990f6a 0x1ec3e0808d004e) (w 0x123c248839507a2 0xbac231845f0802 0xa9415c82b30546 0x1324263849f0842))))) (q (q (q (q (w 0x9e1cd84a70996 0x1f140ccc09b04c1 0x154c27a850d01b6 0x3fc11c81cf0516) (w 0x1b64340863d0c2e 0x1f162f085de8f4b 0x1f4625887cf8aae 0x1f4e2ef85e10b8d)) (q (w 0xd741c947d588f6 0x1b92013c39b004e 0x3dc06d87d7814e 0x234031867304c2) (w 0x1f6603d82ef0e92 0xe4c3edc2d70771 0x131c22f8323091e 0x13cc2f347dd894e))) (q (q (w 0x1943ec85170966 0x10c23ecc243093e 0xd741cc47df8812 0x9c31784cb0fb2) (w 0x14ba3ecc7dd0eca 0x6a42ee87e18bea 0x18d430f843b095e 0x12dc21d86b48fc7)) (q (w 0x13b429785df0352 0xa2c2a9855709ea 0x1f8e3f1810d0486 0x37c3f2c7af0bb9) (w 0x17842cc47e78966 0x1fae1ff87e98bbe 0x1fbe07f87ed8966 0x1e2c36a867d0476)))) (q (q (q (w 0x1fce07f83fe8fe3 0x17ec21d81cf08f5 0x16642e387f30cf2 0x10ec12184b68bf7) (w 0x12ba25bc6790c36 0x29c37547f58876 0x26c13087f50e9e 0x165427a850d01b6)) (q (w 0x177c25b80ff0fe6 0x1fc43d285fb09da 0xe64032849c896f 0x1ebc2ca47a586ba) (w 0x198a3fcc0df0fef 0x1fcc23d8047038a 0x13b42cc85c70bf6 0x17ee21d87f50bbe))) (q (q (w 0x1d5c3fdc4c30de5 0x12ca3ffc7f50ffb 0x1ffc3c586d50476 0x37c28684f50bba) (w 0x130c33347ff81fe 0x1ffe3ff88018ce2 0x1f9a401c5f50bb9 0x18d433c810d0486)) (q (w 0x23c3f3c7ff0f02 0x1e7403d802d011a 0x11741c9839904be 0x1e94204848f0922) (w 0x10843ee87d905de 0x9c25384cb093e 0x18d412184b28f3b 0xd0425b47a58fea)))))) (q (q (q (q (q (w 0x1f9c01683250656 0xee41ca807b011a 0x17d42ca44b787a2 0x1f763d385dc8fb3) (w 0x1f9e21d87f5084e 0x183e3be833f0c1d 0xae4265849f096d 0xacc15182eb0992)) (q (w 0x1f3c14544b78842 0x71407f87ff8966 0x1b4435a86790476 0x16c2402c77d0f02) (w 0x178c216880789de 0x8ec35c84b3026e 0x7143dd48098fce 0x1b523ddc78b0d7a))) (q (q (w 0x1eec404c7e71012 0x9840be80b7100a 0xa94265849f096e 0x100423181710572) (w 0xacc15182eb08be 0x8b225bc4c70842 0x5e40a547bb82be 0x8c4116815f0262)) (q (w 0xae425b808f1017 0xa8c17584c708c6 0x1d7225bc4210566 0x12dc3b087650fce) (w 0x117c200848f0922 0xae415982a305d6 0x1084013879d054a 0x12a425384c7093e)))) (q (q (q (w 0x12de26186e0804f 0x7c40a4479d83e6 0x10c40b1813102f2 0x1cda406c2b5086e) (w 0x117c01382ef0f3a 0x98425b479d898e 0x132c3ce849d00d6 0x9c22f82ef0e6e)) (q (w 0x1efc29744b7898e 0x15023dfc28b0f3b 0xecc315480f9006 0x204e17783d09023) (w 0x1aac370817d04bd 0x16b421481370986 0x8ec25885dd09ea 0x12c43f280da902b))) (q (q (w 0x90c37080a70fcb 0x18ac130866f021a 0x205e03d80630116 0x8cc3e4c7c90851) (w 0x205c118822d0266 0x204c39b88150d8e 0x123c248873f0876 0x1d0c25b84010812)) (q (w 0x127c01387470e72 0x8b2013c4cb0992 0x58c22544b78466 0x205e1ae849c902b) (w 0xf423edc7db0645 0x1a41e9481986b2 0x2076183879a9037 0x130c376481f864e))))) (q (q (q (q (w 0x206c3a881f31043 0x208e01384c9093a 0x2082412c5f50b89 0xd74411482184c2) (w 0xbd2411c0270e82 0x18c1dc83d30532 0xe4c3ed83990726 0x208c205848f0572)) (q (w 0x132421080270e82 0x6ac35b4027894e 0x1b4c21a8133028e 0x12bc3bd823b0872) (w 0x14bc2ef87f50966 0x16542cc84f509da 0x1f6e08781cf07fe 0x208e1a083430545))) (q (q (w 0xb419587db0c22 0x127c21083290646 0x4c40c28122904f 0x8bc27381450a42) (w 0x110414b86d30ad2 0x56c119823b047e 0x12bc1a4807b0ef6 0xe241c687f50966)) (q (w 0x13d427685890bbe 0x43c1ff85950b32 0xa8c17b83410c22 0x127c210832b05a2) (w 0xe8c3b5871b0d32 0xc5415144e7854a 0x1543bd8023056a 0x13bc2ef84f70fea)))) (q (q (q (w 0xffc2cc859b09da 0x127c210810f039e 0x3741e283888047 0x13d418ac50d0b12) (w 0x19ec07f87f30b2a 0xe8c0118611008a 0x8b2011c02d054a 0x90c31b44f783e2)) (q (w 0x13d42a9828b1053 0x19ec0e280ff062a 0x184402380450d6e 0xc940168023067e) (w 0x1d4441382a509ce 0x129c26484c707a2 0x1e1c1d187830952 0x12ca011c0270ebe))) (q (q (w 0xc5624f85dd1052 0x8cc11d84f70da5 0x1274217823089cf 0xef41fd44f783e2) (w 0x12cc2ef84ed0b32 0xe3403d849f09ce 0xc5427a85890712 0x9c3af87870746)) (q (w 0x1a424e4315854a 0xba415182b50816 0x2ac074482787a6 0x3fc083867b0cb2) (w 0x209c3a8831501de 0x129c26484210642 0x1fba18ac0230ebe 0x2e4031867b09ce))))))) (q (q (q (q (q (q (w 0xcac18382f507a6 0x12cc03d84e68fdf 0x13b428685df01be 0x1fcc2ca859909ea) (w 0x1844022867b01fe 0x1ffa273c02d0fb6 0x19ec0e280ff1052 0x184402380450d6e)) (q (w 0x1fbc19384e7067e 0x132424f8023062a 0x1d7c3c383a30f06 0x20843a84023804e) (w 0x124c265835f00d6 0x1e7c15f40238046 0x13cc28b43158652 0x1f6e2ed85bc89cf))) (q (q (w 0x147609184690a3a 0xa5c23487db0ac9 0x1fbe0be81b88fb7 0x1fd23ffc137034d) (w 0x10ec0e7833f0faa 0x20860f7822c8fab 0x117a413c7990965 0xbbc247c3d1091e)) (q (w 0x1712414c4c9098e 0xea4317482b8fc2 0x20be04d8262905b 0xa2a418c1ef04bd) (w 0xf7c32d4833838a 0x91411648358ea6 0x4c40bc8149106f 0x10dc24e816300ce)))) (q (q (q (w 0xa8c15a880d0862 0x1084204845f05d6 0x203626384a9094e 0x117441cc02d0629) (w 0x202c033849d0fc6 0x5c424f842103e2 0x3a405886568fc7 0x130c07781070dd6)) (q (w 0x155c0d4828b005a 0x177c27a84ed0a5e 0x201411d84b30bba 0x1ad40e287e30da2) (w 0x1df40b884a9093e 0x20a43a7875d0f02 0x5f426186ea8fc7 0x1d743a783a30fc6))) (q (q (w 0x203441483870f02 0x18c13086228fc7 0x130c31081f11016 0x12a4414862d0996) (w 0x2034121823b0842 0x18c13087fa900b 0x1fee3ab81f11016 0x20ee29985cb0a25)) (q (w 0x1fec36c82390c79 0x12a42658421100a 0x1d5a402c80d1052 0x1efc0d3483d8986) (w 0x18f40e28137021a 0x20f4379817d0d7a 0x5c43c587fb0db2 0xcac2fd87f08f7f))))) (q (q (q (q (w 0x20222fdc3290646 0x100422e85fb054a 0x18c05b849d1016 0x7cc0be826100d6) (w 0x12a4265849f0842 0x3fc04387c28bf7 0x1fc6137865a8f87 0x1fee3a984c30ddd)) (q (w 0x93406d807f0c59 0x130c33880ff050e 0x11c15283269013 0x7141de86a30712) (w 0x1fcc14583fb0656 0x1b8c300866701fe 0xa941c448099012 0xfec19583bd064e))) (q (q (w 0x18c074483f87fe 0x20fc077884181d6 0x20fe3718601008a 0x444143826f0c9d) (w 0x182c022884101de 0x1f54404883f0986 0x155c2cc85fb0ff6 0x13d4276850d0b12)) (q (w 0xe8c25985dd0bbe 0x127c21088050f7e 0x203441484a90996 0x2dc13045fb8fc6) (w 0x130c37247bf83e6 0x1f923f1c4cb0f7e 0x3cc365823b010e 0x2c403186511016)))) (q (q (q (w 0x1b940f982610136 0x1d243f186730986 0x17ec3b087650f5a 0x12a4265849f0842) (w 0xc9a2fdc80d1052 0x18043f1c0450686 0xe8c3f387d5054a 0x1b9437586f30dde)) (q (w 0x130c3f1860a8fcb 0x1f8e3f387d5054a 0x1f8c402c4c30e9d 0x1f8e24f883d0746) (w 0x1d4a404c5570515 0x1f8e3f1880b8986 0x1f8c406c4c30e91 0x1184200849f0fca))) (q (q (w 0x1f8e265825f098e 0x1ab412981c50351 0xc9c016804701ba 0x182c338834301fe) (w 0x1f543f382a50986 0x13d4286852f100a 0x20f41d187a50bba 0x13b40dd88088f4b)) (q (w 0x12cc0a585df036a 0x8c4116823302be 0x37436a807b005a 0x3fc1d187c301b6) (w 0x177441347c3814e 0xe8c3e1850d09ea 0x1e943c587530cfa 0xf0c06e47a5901a)))))) (q (q (q (q (q (w 0x14342cc802d07f6 0x13d42768343064e 0x17742ef8601054a 0x3fc25787d50fce) (w 0x1bbc333843b0746 0x1b9437586f30dc6 0x97c15187e30f4a 0x1004204849105d6)) (q (w 0x10842fd846108c6 0x9c25384cb093e 0x8e0118829098e 0x984013c4c30db5) (w 0x9a286c49d00d6 0x42c31245fb83e6 0x132c2fd850c8f4b 0x8c38288290df6))) (q (q (w 0x117412f80268a1b 0x9c4118322804f 0x19a402481b6804f 0x11ec07e81bb0f26) (w 0x9c301833f07fe 0x16642e384290266 0xa9427a84ed0b5a 0x1fd43f385dd0bbe)) (q (w 0x10ec200849f0842 0x3f61d98624804f 0x10242488703004e 0x1c2c41486fb0a1a) (w 0x8c37e87050e0e 0x1b8a011c4a70996 0xf4a013c4bf0982 0x29c06e44918172)))) (q (q (q (w 0x17ee40f83288a1b 0x11ea3c9c43b0f45 0xa2c1ff84ad895a 0x1e8e2a985950b8a) (w 0x1f0e39b82b90e9d 0x3b229cc5eb0a71 0x8ec10f47d58122 0x70422184768fc7)) (q (w 0xb4416b83968383 0x11d441285ac8fcb 0x207e3e984769013 0x662413c83b01b9) (w 0x144c14380dd04d2 0x14cc27a84ef0aa6 0x1f406f44f58a5e 0xbbc32c452f81f2))) (q (q (w 0x2072414c64f0c96 0x51c219481d86ea 0xa243d880de907b 0x210e13d86da907f) (w 0x1b12422c27b04c1 0x1672423c6a10092 0x212e2ad88498b3e 0x172c2bf484d87fa)) (q (w 0x16062cf85808aff 0x13b42a1484f8a6a 0x214e3fb83fc90a3 0x215605880b30dc5) (w 0x15aa426c84d0511 0x215e291829709d6 0xf5242cc2b90645 0x1c9242dc3eb05d2))))) (q (q (q (q (w 0x14ca42ec6ad0092 0x14ce2ac81ab09de 0x12ca42fc5f50a81 0x217c2a948618f9e) (w 0x151a432c22310c7 0x219e28a822309e2 0x14442c5c5e10b15 0x1622435c38d10d3)) (q (w 0x21be2ee886d8bea 0x14da438c8510a21 0x14de0d584f389e6 0x1d1a439c58b0af9) (w 0x21d637c86c70476 0xa8a43bc1470461 0xe8c36c487987d6 0x21f6365887b8d8e))) (q (q (w 0x145243fc86d0b29 0x8ec3b244f189e2 0x14ea28ac6cb0dfa 0x138e28f81e109c6) (w 0xa5a29dc73d0261 0x13ac29148818ac2 0x7fc2b584eb8246 0x108424c41ff852e)) (q (w 0xa22441c41b0a47 0xd6c1ca48859096 0x22260be8462910f 0x1182445c04901d9) (w 0x14cc144488d8812 0x22462fa857a911f 0x225618e88938b2a 0x10aa44bc4090939)))) (q (q (q (w 0x15fc28948998b5e 0x13b627688989137 0x150a44cc8070b19 0x21ac06f45438f6e) (w 0x1bb426187508f6f 0x17842be486b804e 0x227e0a38434913b 0x195a450c1470371)) (q (w 0x1bc2451c6eb04de 0x10aa452c65d04de 0x1f2c06f48a78876 0x106c21084969153) (w 0x6ac41d80de9157 0x22be27785c8915b 0x22c635583a30d79 0x1742183c30705e9))) (q (q (w 0xc2417945d18bea 0x1d3a459c3d307ae 0x97a45ac6c9026e 0x177425a48b783b2) (w 0x22ee19583269173 0x22f6104820f04c1 0x6b245fc10d0c55 0x17ac26e45438a86)) (q (w 0x48c00285191183 0x231621c84b09187 0x1802463c4a10965 0x232636f8667008a) (w 0x18ba465c3b30965 0x1e7414448cd8486 0x137400248cf8352 0x203c25a44dd89be)))))))) (q (q (q (q (q (q (q (w 0x6540c144df8446 0x203e121862a8307 0x234611c823b0c79 0x234e350823b0d49) (w 0x186a46ac0bb07a5 0x8f425948d7847a 0x236e177845e91b3 0x3b2465c23d1195)) (q (w 0x4dc21648dd80f6 0x103620d840c91bf 0x1182470c4ef0a89 0xca2471c17108ce) (w 0x218c3f148e585de 0x8ec14548e78516 0xcfc0e3847a91d3 0x23b621d84b491d7))) (q (q (w 0x1562412c8250af5 0x5f40da44ef89de 0x13be27785c891df 0x8f431445c98516) (w 0x23ce26c845e91e3 0xf4443cc3e710f1 0x2f41ad83d691eb 0x23e61be84aa91ef)) (q (w 0xa1c47dc8630441 0x23fe05e83d291fb 0x24060cb819d0369 0x16c2481c15d0369) (w 0x20ac0d448e191c2 0x15ce2f585729057 0xf5a482c0b90ead 0x10e425a490785de)))) (q (q (q (w 0x1ae40e186129213 0x24360d081c51217 0x1712485c7951215 0x8f4385490f90da) (w 0xe5416982bc9223 0xacc1cb49138732 0x245e1ac83d6922b 0x52a48cc5e10b5d)) (q (w 0xae419447bb8f76 0x24761bd82a29237 0x247e18787e5072a 0xf4a401c8030af5) (w 0x2e407649218612 0x207640e83969247 0x12ca492c1250489 0x238411149278752))) (q (q (w 0x127c25848e18856 0x20ae41584789253 0x8c20a5c15f0295 0x39c034892b8f76) (w 0x171c23d492d8116 0x144608560925f 0x100424c48c1852e 0x24ce0f782309263)) (q (w 0x48a49ac1ef04cd 0x4dc31a485790ae 0x102e20d840a926f 0xffa442c88507f5) (w 0x167c2e64939867e 0x24f61ac83949277 0x24fe1f582ed07a9 0xd4c1e98381092d))))) (q (q (q (q (w 0x250e17783229283 0x48a4a2c3a507f5 0x7ec24184e389c6 0x1e241ac8752928f) (w 0xe2a4a4c4bd0986 0xfea4a5c0db10d2 0x253e06d894d8fee 0x36a490c92107ad)) (q (w 0x7bc24e495180fe 0x2556217840c92a7 0x255e16c82d10869 0x2566110887101bd) (w 0x124e10684930955 0x982430c861050d 0x1174133495b8176 0xc6c44983f892bb))) (q (q (w 0x21fc1ff495f866a 0xd244604961871a 0x259617983d692c7 0x3744b3c7f707fd) (w 0x25ae04f80da92d3 0x10ec1d987eb0969 0x210608888408fd7 0x126a4b6c2b90731)) (q (w 0x240c0dc496f8046 0x25bc0f786a29207 0x117a4b8c4bf0986 0x25d6175897388d6) (w 0x1e4c49dc93b0b39 0x17f419f810f1272 0xba401747938d4a 0x25de0f78498805f)))) (q (q (q (w 0xc624bcc0af01d1 0x19024bdc3ff1126 0x984351497d87be 0x2606438822092ff) (w 0xe2a4c1c0810c3d 0x145c2c480db078a 0x16842ca855f0bea 0x36a28bc087078b)) (q (w 0xcd423a498592ce 0x262619883fe930f 0x262e2d48407084d 0x19024c6c4c30d45) (w 0x26461ef898f84f6 0xfea4c9c23310c1 0xecc30f45178a2e 0x15ae2b58296932b))) (q (q (w 0xfec1c680930c3d 0x1a94086861e8127 0x26662538496932f 0x1f7425a499b8812) (w 0x1ad435c843b084e 0x15063ec8540933b 0x26323ecc809084d 0x1ab4253849b03e6)) (q (w 0x20408689609013 0x268607780e6933f 0x1f6621d83350fb1 0x202640483e707a1) (w 0x115e40484571331 0x10ec3fa87d308e9 0x15223e9c6b50d72 0xcd43e945498abe)))))) (q (q (q (q (q (w 0x24ec1fc47d38d72 0x9a4417480988ea 0x1e5c4128474905f 0xaf41c949a3866a) (w 0x17f40228662934b 0x26a615f8322934f 0x115c4d5c46b0545 0xcd423c44578d66)) (q (w 0x11d44878388935b 0x36a487c3350556 0x90c30f49af810e 0x168c2f585609363) (w 0x164c2eb4561852e 0x26ce14b84a50ad2 0xe2a4dac43b084d 0xa5a4dbc5990b16))) (q (q (w 0x1acc4d545658aca 0x26ee15d84309373 0x115e22b83571371 0x20562188815086d) (w 0x17d42c489830715 0x26e617589a89307 0x139421e85931315 0xb94005800512c6)) (q (w 0x1e5c18e8389071a 0x17d42d9857b0b12 0xfe42ce85950b3e 0xa5a21ec3350556) (w 0x100424b45698ad2 0x7cc4b74589893e 0x1e5a2cec98d089a 0x16542be83f9077e)))) (q (q (q (w 0x16b42d785f50bc2 0x63c497498b866a 0x16ec2ef84690bc2 0x127c2f584af0fa6) (w 0x100420384970b46 0x11f435886830d4e 0xcd435a843b089a 0x262c21344698d72)) (q (w 0x16ee35c86b50876 0x177e2ce83b91349 0x1e4a3e9c2ed11e9 0x1ad417589a90682) (w 0xaac23485ba8683 0x1ad445883410d52 0x1ab435e86b905ee 0x1abc35987d30d56))) (q (q (w 0xa8c3e986ad0bbe 0x63c3ed43418d66 0x177e3f484ae88d3 0x1f4e07f810f134d) (w 0xc6c497c89307f9 0x2844c786a2934f 0x22541ff498f814e 0x26a60438220912b)) (q (w 0x200e3cb88030fe9 0x172c2ca858d0125 0x109c2d685b10bea 0x1ad435c843b133a) (w 0x145e07f85168127 0x16b635a82ab0b75 0x1abc28b89710d41 0x4343f545178d4a))))) (q (q (q (q (w 0xc9c30f832b0486 0x198c0498045054a 0x1e4c35286ab0a2e 0x24e35a86b90d5e) (w 0xf6426d89911319 0x22c42d686a90126 0x115c24b84010d5e 0x117a049c6ab0d7a)) (q (w 0x26c4352451785e2 0xd0425380928b5b 0x1ad44da86b88127 0x24c2ce89a48b63) (w 0x12d43e782868127 0x9a4121810d0b3b 0xe6c1bd84db0c3e 0x1abc352843b0126))) (q (q (w 0xd0422b84a70d72 0x25ea049c6b50d7a 0xaac19a8641020e 0x1a9416f86a9019e) (w 0xf441e9881309b6 0x115c35c83e7070a 0x1aac35788b10d6a 0x129c1a080930d5a)) (q (w 0x22742d740cf8682 0x1ae42d88797070b 0xb7c35482ab0b5f 0xf4440984010d5e) (w 0x33c1be837b092e 0x1af41a086b50d56 0x2692067c0930d5a 0xdec40d45bb9026)))) (q (q (q (w 0x24c35680cf134a 0x204a2e5c49b0682 0x1ab41a085cb07ce 0xe042dd45cb8126) (w 0x1ab406785cb06fa 0x1e5a049c3410126 0x65c0bf40cf8556 0xae41c9434184ae)) (q (w 0x172e4cd80928b77 0x17c1fc80d512f9 0x17d42ca899500d2 0x205415287970af6) (w 0x1ae419a86b30d7a 0x1ab424e83410d52 0xbb418482eb061a 0x1acc35785cb0546))) (q (q (w 0x2234204845f05be 0xe2202fc4570126 0x90c430409390de 0x115e01880dc861b) (w 0x12aa2bdc2390515 0x107c23744ab8842 0x112e20e844a88df 0x124a2e5c42111f1)) (q (w 0x105422244938842 0x129620c84a4888b 0xb9a158c28d0561 0x4640ba42e7851e) (w 0x111e20a844682eb 0x4ea0f0c11b03c1 0xa441a6413b822e 0x4fe08b813e869b))))))) (q (q (q (q (q (q (w 0xaba09ec1170279 0x47420242af851a 0x101e08e8406880b 0x258a2fac419128d) (w 0xe944cf47938522 0x13962728004913b 0x12274c4e90009 0x1464091400589c2)) (q (w 0x146628d812289c3 0x48a28dc51f0245 0x158c14b41238a42 0xa5e2b382968a3f) (w 0x1312182c5790609 0x17c426245218bde 0x13162f484c48ac7 0xc12285c5f30a15))) (q (q (w 0x178428043058be6 0x140e2cf85028a03 0x141227cc55f09f1 0x17ac2d145058abe) (w 0x159e2f5856c8abf 0x14aa292c5eb0a49 0x17ac262452b8bd6 0x14662f68518898b)) (q (w 0x169228fc5ed0a3d 0x176c002456d8bb6 0x15962ed8564800b 0x146a2bcc5c30b4d) (w 0x170c14b451b8b86 0x13ee2c984fa852f 0x13922c2c5930b09 0x164c2b444e58b26)))) (q (q (q (w 0x13f62a884fc8ad3 0x14a2284c5510a11 0x154429645298aa2 0x14fe2a8853e8a5b) (w 0x1012274c55109d1 0xa4c20344058526 0x10162098404880f 0x103a203c413080d)) (q (w 0xde4249440f8836 0x124e08d85f48827 0x15461d3839f0ad1 0xa1a049c0930fe9) (w 0x19c495459384de 0x9840cb81808b3f 0x169603585a384ce 0x169e14484ef08f1))) (q (q (w 0xe2a29ec4e50a79 0x26ba2e1c4b310de 0xde424e45db8142 0x226c06e45e18932) (w 0xc8a2f5c31f0bd3 0x2b413045ed85ea 0x17c615288148bdf 0x12d22f9c4bf0d6d)) (q (w 0x10d22fac28b0f9e 0xa9421c886f8266 0x17a62f4831a91f3 0x24c24a3c0310672) (w 0x22c116496383b2 0x12ec356497183e2 0x170e04085c292fb 0xa1a4c6c0910cc5))))) (q (q (q (q (w 0x26c4145499b8f62 0x267e233845e933b 0x170a4d8c8150d69 0x16dc22245c3847a) (w 0xaac4d844458a32 0xf4a4d8c6b3054a 0x16a24dec39500c6 0x1ec07545518aa2)) (q (w 0x270603d80e6937f 0x270e1a382df07a1 0x271614584ef08f5 0x26722cfc06d0b3d) (w 0x1acc098499d8f2a 0x27260838884938f 0xac24e5c35d00bd 0xc6c3cb89cd801e))) (q (q (w 0x4cc21949cf866a 0x160a4e9c43913a3 0xa7c1dc49d58aba 0x2766086828693af) (w 0x276e1cb80670725 0xc624eec9950d79 0x117a4e6c31b139a 0x17c43cb49df8812)) (q (w 0x117c28b82df0532 0x12922f8c3170812 0x125a4f0c4b50402 0x12ba1a8c4a706a2) (w 0x12a424c49e193c2 0xbf417c831893c7 0x7400584e893cb 0x161c005c31d0632)))) (q (q (q (w 0x279e1c4838d069a 0x17a4f4c30b05e5 0x27ae35982a306a6 0xf962b2859107c9) (w 0xc7418c801d05cd 0xee616983b88acb 0x23c24d839906fa 0x11ec18184688b23)) (q (w 0x26f2234c43b08ea 0x13ac2dc49bd86b2 0xa1c42583fa8b73 0x10e443787e293db) (w 0x234c25984b50906 0xc12437c6a50d42 0x13741f182e3004a 0x153c2b482ad04ea))) (q (q (w 0x138428d81230712 0x73423884810882 0x12d446382050316 0x1f14143828b0966) (w 0x165c2cc855d10da 0x90c1ff85a10b2a 0xcd4352861f021a 0x1a0c35386b10d72)) (q (w 0x12f445886ab0d7a 0x2c2bb40258d76 0xc1610684aa8017 0x11d415284390fbd) (w 0x166c43688af0712 0x7cc24e44718b2a 0x206e40d849c8b2f 0x234e012835f0812)))))) (q (q (q (q (q (w 0x27be21b82d50865 0x27c620484c9092d 0x234e01288d306be 0x1adc26088ff0d45) (w 0x27ce012835f11a6 0x198c07a894d135d 0x1a844b2809b0176 0xc5c264849b03de)) (q (w 0x1a8c01288b10d56 0x19041f583d90982 0x234c35b89f307de 0x126c26b8260929b) (w 0x27d6268826092cb 0x26dc1fd49f783de 0xfe44c18594936f 0x27dc35086b9066a))) (q (q (w 0xf644a683470796 0x1adc26086a313e6 0x9445886ab11a6 0x16bc2c4880291a7) (w 0x1ad41e882df0d72 0x9446986b50556 0x162635e86ab1162 0x279c1c483670fe9)) (q (w 0x1664448886d0f8a 0xaac19a83f90b2a 0x253605a82609007 0x1ae24c1c26f1391) (w 0x1ad42c483d91006 0xeec012847d11a6 0x1a0c35e86ab1162 0xd7c01245898d4e)))) (q (q (q (w 0x131c28b40258b12 0x17c14c8409092e 0xfe43f489e08b13 0xd2625d83bd0692) (w 0x166426d899107f1 0x243c2c5849f08ce 0x174c1a483890126 0x262c21384070abe)) (q (w 0x162435a82ab0876 0x1a8c18b86b9066a 0x1adc25d86bb0986 0xfe21a4c6ad097e) (w 0x15fc2cc8319077e 0x16261c4858d0b16 0x131c401c06d0931 0x10244d882990a2e))) (q (q (w 0x1adc25d86bb062e 0x1ae419a8589097e 0x1ab435e8349068e 0x234e35588b1004a) (w 0x162446982ab0d69 0xd241a386b9066a 0x1ab445886ab0d7a 0x134c24b4349804a)) (q (w 0x33a2f8c4090be2 0x17c435a843d05c2 0xcd41fc85951122 0x1a9c35886b30d72) (w 0x1aec45886ab0d06 0x1ab425f86b70976 0x10f61a483d9004a 0x10244ef83090a2d))))) (q (q (q (q (w 0x17c423384708be3 0xfe42c482ab0d6a 0x10f41a386b9066a 0x1aec45886ab062e) (w 0x1ab425f86b70976 0x961a483d9004a 0x2614152807b0731 0x190433180f512f6)) (q (w 0x26c05a80bb05be 0xd6c1a4c3d307a2 0x12f435186b9066a 0x1af44ca80250d76) (w 0x11c60318398887b 0x130435b805f05a6 0xd2419a86b880bf 0xd261ac89bd0736))) (q (q (w 0x1a8a2c4c29913ad 0x26f41e9805f0692 0x17e012843d06b2 0x17643c8829513c1) (w 0x55410084eb0b82 0x11ec3fa84b5031e 0x166c2cc88af0f8a 0x63e21d83f91012)) (q (w 0x63a100c85301b5 0x1ad435c8335132a 0x1aec35b835913e2 0x1a0c35884bd0982) (w 0x120c110434987b2 0x26144c6886e887b 0x25c3f580c10d6a 0x1ec2d6861f050e)))) (q (q (q (w 0xcd44cb83990d4a 0x11fc3fa45c18d72 0xa9415b85b10d6a 0x15243d387c50b82) (w 0x16542cc855d0a0a 0x1ae419a83f90b42 0xfbc320835b132a 0xf6435986bb10f2)) (q (w 0x16c635e802500be 0x7bc350823d0441 0x132424d45c183b2 0x16842a485c110df) (w 0xe6c03d83f90c3e 0xcd41ec83930732 0x114422785ae8727 0x1a0c358818f1012))) (q (q (w 0x1ae435a843b066a 0xe4c15282b7132a 0x11f41ac86b910f2 0xf641a486a30b62) (w 0x9435e86b300be 0x175c3e289e080bf 0xf6c23485690b8e 0x265421d818f07ba)) (q (w 0x1adc4e58024831f 0x1ab425d86bb097e 0x7a424c434980be 0x11b44e383938952) (w 0xadc3ef85170892 0x1ad2224c2990812 0xd241608449031e 0x1a9c35886b9066a))))))))) (q (q (q (q (q (q (q (q (w 0x9435e83170d06 0x12ec35d84c30d46 0x17c35684bf0d6e 0x10e41528430804b) (w 0x63e1a3838880bf 0x63a1a4c06d0b49 0xadc4ed418f90da 0x113e16f83d48893)) (q (w 0x1aba2d2c1ef0455 0xfa41514025804a 0x15cc44043e987da 0x209423c43ed8aca) (w 0x16c60a484328b5f 0xb9a2e0c2330515 0xc3c3cd45778aee 0x2cc1e9468386f6))) (q (q (w 0x209617689728f37 0x234e12f806904c5 0x8c2487c2df133d 0x262e047897383da) (w 0x36a4c6c35f0939 0xc3c151499180fa 0x267e0f78260932b 0x125a2b0c561080d)) (q (w 0x157c27048039006 0x44407449b1880e 0xae421849c7808a 0x272e1ba88129393) (w 0x5fa4ebc2eb0545 0xde440949db8336 0x21042fe49f18702 0x3fc08786410cc6)))) (q (q (q (w 0x11e23e9c7d3020e 0xfa41ea48419276 0xae4033839687d3 0xdec4e549f38b76) (w 0x27de20984da9397 0x204a4bec97d0d75 0x19c2dd49f986b6 0x27e443c86830fca)) (q (w 0x1aa417788590d66 0x5fa3f2c97d004a 0x117c232819b11ee 0x25f43f2840d05de) (w 0xf523f2c0250d52 0x27e6177881300d6 0xc8c4fdc2b510f2 0x1acc25d86ad05de))) (q (q (w 0x27f601286a90d76 0x27e443c83431339 0x157435986a50fa6 0xfe425d86ad0b42) (w 0x1ae401286a90656 0x27e2359c6bb13fa 0x1f4e177845f099a 0x1acc20684bb0d5a)) (q (w 0x9435487e51162 0x1ace35e86bb0d5e 0x15ba3f2c7e907f5 0x12e435b47e98a3e) (w 0x1ace35d86b31163 0x13aa4cec29b07e5 0x8824fec1c9039a 0x21c06f4485890a))))) (q (q (q (q (w 0x2806184891c93ff 0x200a501c99707f5 0x113401286a90046 0xc8a2f9c5f30812) (w 0x27ac15a87df05b2 0x27ae20482ef104a 0x1a8c1e981f312c9 0x1a8c05e835f0982)) (q (w 0x1ade4f586b70982 0x17cc35680250d52 0x16b425a46b38d66 0x280c2d6c5990f8a) (w 0x1acc35c86b50876 0xe52359c6af0d7a 0xf5a4f5c35d011e 0xaba501c35f017a))) (q (q (w 0x1aca502c4290026 0x26e2359c6af13ba 0x1f342d049b98532 0x277624f849a8f9b) (w 0x175a503c1f304cd 0x29c4bf4a098ad2 0xffa4bfc09b131e 0x282e23a898f9276)) (q (w 0x22ea506c3a307fd 0xf644fc48bb854a 0x9435486b3141f 0x1e6e1af879a9423) (w 0x1a8c35081ed12fd 0x143606e850d0a5e 0x1a8e035806312d9 0x114331850d0c3d)))) (q (q (q (w 0xebc234450d805a 0xb6c40a43f587ea 0x177c1ff461f8862 0x22c4508897c8bbf) (w 0xc4415146638d76 0x22c650284268623 0xfd420385c50f4e 0xfd621d83af0746)) (q (w 0x17ce35685f30cc5 0x12fc19384070f41 0x177427387a70a1a 0x157c2eb89e10bce) (w 0xcf42fe88810ad2 0x16b41ff89390656 0x9435486a70d62 0xf6c1ee866308fa))) (q (q (w 0x10ec35786b30d5a 0x1af435c85f30d6a 0x159c25f83f48a1b 0xf741d788810abe) (w 0x17cc35a850d07b6 0x1ac435686bd0d72 0x1acc35780250d4e 0xf421fac66308fa)) (q (w 0x1adc331450d80d6 0x9601286a907ea 0x24e42d6c93b08f5 0xd7c40d45f3867e) (w 0x1acc1ec8a110816 0x9601283f50cc6 0x921fac34b0715 0x982012c6af132e)))))) (q (q (q (q (q (w 0x22c07345fd83e6 0x1aa6159878e8cc7 0x24e2356c07d12b1 0x1882358c33f1082) (w 0x1e4c1c546b3821a 0xf5c36482e105ca 0xc6c15382ad05be 0x1654448886d063a)) (q (w 0xb86366868507fe 0xb84172c3350da9 0x2343638621074a 0x38c02286c500ce) (w 0x38e359807b005a 0xb8635f84c30d91 0x9a435ac2630d7d 0x1f341ff46b78496))) (q (q (w 0xecc31046b98486 0xdb40ff47938db2 0x32c0aa818d0602 0x5c40d44155819a) (w 0x7fe0e386d4831b 0x1e86177835f07ad 0x6a414481710d6d 0x1e8c2d087e10aba)) (q (w 0x21f436a833f1272 0x7fc1c3802d0db2 0xb820ffc6cb0d66 0x7fc35bc0b9016e) (w 0x9bc0b886b483ff 0x13cc14481a904d2 0xe941ff85a10aba 0x39c08886210c86)))) (q (q (q (w 0x71435980e3066a 0x11436286b70daa 0x1b2c0ff85ff005a 0x7fe0be8a0681c7) (w 0x230a35ac6d30dae 0x8fc1208191002e 0xa2c1448055055a 0x157427c831d0636)) (q (w 0x1ac43d185a11122 0xcfc0e786b307fe 0x1b0c36c86d50d96 0x188200bc6cd0d0a) (w 0xb400b86d90752 0x1a8402185ff108e 0x190a00bc6c101c6 0x3bc08280e70156))) (q (q (w 0xe6419083d681c7 0x90c36c42ad86b6 0x9040fe81228643 0xa2c23c84e50322) (w 0x22bc01080130512 0x6ac18e831b0aba 0x22442d0859b0352 0xcd43d183ff0fc2)) (q (w 0x1b3434286c30d8a 0x244614021838a 0x15c12081fd002a 0x624144828b00aa) (w 0x6a40d5855d09f2 0x1ac449c87e10b42 0x17fc19f81c50f46 0x1b043598021008a))))) (q (q (q (q (w 0x1a1436186d90daa 0x1b22004c02d0d9a 0xd7436b835b0976 0x2341cd8395002b) (w 0x1b2c00480170d8e 0xe6c15288948013 0x99a010c3950732 0x54010405582fa)) (q (w 0x10c2ff833701c6 0x1a84046802d108e 0x1b2c00b86c70012 0x5608186208013) (w 0x1b1200bc40908c9 0x23b4368405785ca 0x1b4c25f86c881c7 0xf7c24886c885cb))) (q (q (w 0x4441fd864307b2 0xcfc43685ff0b2a 0xe9436a8961071a 0x19c04686210d8e) (w 0x3a407780ed00f6 0xc9c15286cb0d6e 0x23443d44f98012 0xd2c17786c88d67)) (q (w 0x126c21886d7081e 0x10e424f86d10652 0x12d425987eb054a 0x1f1412189610716) (w 0x166431086c710da 0x19c032808d0b2a 0x1b643c986d507fe 0x3b403d84f90656)))) (q (q (q (w 0x2435b80e901de 0x1b5a1a5c6cb0d82 0x12cc24f849b0902 0x166443687c50716) (w 0x90c19a83ff0b2a 0x3bc03d86d90daa 0xd2c36286c101d2 0x1b2c359806500ce)) (q (w 0x3b404686c70c42 0x27b2004c0090d6e 0x6a21a5c3b30486 0x28c27444f98f3a) (w 0x6f40df84e08147 0x6f40df81228d67 0x98c10582668247 0x1e4e36781308d6f))) (q (q (w 0x125a40dc0b504c5 0x25821bac37d06ea 0x1fc31040d981b2 0x211e0be82629083) (w 0x6e21bac40906e9 0x199243dc903029a 0x21fc3f9497d8012 0x6dc0c181b892ff)) (q (w 0x143628683d48307 0x10ca3dbc07f0f6d 0x21b445c49978286 0x118418582f09173) (w 0x1ea421449ed88ca 0x2816449831a8f53 0xed61da829b076d 0x6da1dbca0913c1))))))) (q (q (q (q (q (q (w 0x10ec2fa49e1808e 0x1f7421545f5838a 0x282621d87dd896a 0x6ca508c1f31319) (w 0x28406e4a138286 0x7ec2eb84a4942b 0xc6417d84748baf 0x17142d98581065e)) (q (w 0x21e41e942fb8f4e 0xa8c1bd83d2942f 0x10e409984de9433 0x286250dc431086e) (w 0xe541698a199242 0x2344914a1d8732 0x2196432828a9247 0xf5c1ea83771329))) (q (q (w 0xc1c19342d185a2 0x207640e8326860f 0x230a4cac3590939 0x51c1174a1f830e) (w 0x219611c88649443 0x10c421b81630291 0x288e086862c8293 0x117a512c1010c5d)) (q (w 0x10044edc46513b6 0x28a604680e6944f 0xb4619482d10649 0x522515c2b70545) (w 0xbbc2324a2d8572 0xa343f482ae945f 0xd1618783448fd3 0x1da2518c1df043d)))) (q (q (q (w 0x272620d841d1392 0x25b22bdc1c50af5 0x207615c891b103a 0x10d23cec79d034d) (w 0x217c10f491b8572 0xadc50c4a338aa6 0xd6c50cc399072a 0x28de15b8396946b)) (q (w 0x3b251cc269119d 0xf5251dc0b900ce 0x8aa51ec0af07de 0x4dc3ae4a3f80ca) (w 0x290e033849a9483 0x29161518353142d 0x234a523c02d01d9 0x127c4304a4982e2))) (q (q (w 0x118418584649497 0x293e155831c949b 0x1b2a505c3351415 0x28141ff4a419482) (w 0x21c1c54a05866a 0x294e03e88a894a3 0xc6a52ac08712b1 0x71437b4a57866a)) (q (w 0x13b6276857c94b3 0x19a252dc2ab019e 0x1e5a52ec6f70082 0x118416f84670b5e) (w 0x109a2d7c33508ca 0x21b43d38389090e 0x2ec13344278556 0x298633b813094bf))))) (q (q (q (q (w 0x4c2531c1770261 0x1f942594a658e02 0x29a64f782ba94cf 0x1be2535c409086d) (w 0x10ca536c7030556 0x83c12f4a6f8812 0x5940af81b294e3 0x29d63d3842894e7)) (q (w 0x118253bc27911a5 0x29ee0bc8a7988da 0x24060bb890104c5 0x1cc2538c20914e1) (w 0x186253ec337067e 0x18b253fc65f0766 0x1912540c7570766 0xc6a541c6e507be))) (q (q (w 0x2ac5144a859122 0x2a261ae8912950f 0x98a514c0b71451 0x1941304a8b8176) (w 0x2a3e15586c4951b 0x27b2548c27704bd 0x5f423249ed82fa 0xa7420e89ba9527)) (q (w 0x2a5e2338888952b 0x2f41eb806d04c1 0x2a6e51982849533 0xff254ec3b30c35) (w 0x10ec23b4a9f866a 0xc62551c1c51543 0x206a439c38910e6 0x12ec338481b84f6)))) (q (q (q (w 0x43430d4aa58cfe 0x2aa605a83d2954f 0x2aae31f81030c35 0x2ab616d82d30fbd) (w 0xbae175846b13bd 0x4940bc844b0b61 0xa8c1ab8998955f 0x102433b82b505d6)) (q (w 0x130c50c867085d7 0x5fc0a189ef0576 0xbac204867714c2 0xb5455743578cce) (w 0xd5c09281790b62 0x7ac0f8806900ca 0x7ae0f9840900da 0xaec14c835f0a2d))) (q (q (w 0x116c0f5849d06ba 0xbc20f5c2eb0812 0x131c24b42f186be 0x293423082eb05e2) (w 0xd420f5c40903d6 0x277c33b89ab0812 0xcbc1db42f183d6 0x22bc2ee84750666)) (q (w 0xea41c4858d10da 0x19f424b83470c36 0x10e44d58361094e 0x19dc178866f1376) (w 0x102423e86750cd6 0x1a04175866d054a 0xbae0f589df08ce 0x186c178c3a90b85)))))) (q (q (q (q (q (w 0x276c0f9849d068e 0x29840a281430cca 0x11944ef819b0952 0x19bc401849f0812) (w 0x7ac17582b713de 0x200a0f5c4090d02 0xd5e53082eb8952 0x102421b81630336)) (q (w 0xbaa0cdc1eb0fbe 0x7c40a442eb8812 0xa64011851686c3 0x12640cd844d0896) (w 0x5e41b0849d06be 0x10dc0b182eb14c2 0x66e0f587df0812 0x10dc0b1846d06ad))) (q (q (w 0x66c23081eb0fbe 0xbbc192419b8812 0xbae1d4862283d7 0xe8c41643578de6) (w 0x18f41d2876486c3 0x204439c44a786c2 0x170e25387470a2f 0x204631483a50e45)) (q (w 0x1d8a416c06b0729 0x12724ccc63b074a 0x28fc11749ab8816 0x66e0cd867e9377) (w 0x6da4efc0810c35 0x1e7a0b1c16902c6 0x264217ac29905ea 0x104362499181e2)))) (q (q (q (w 0x210642086c6949b 0x213613781071099 0x175a1b0c3610a2d 0x4341a545178906) (w 0x175e37481308697 0x1f7a46ec02d11b9 0xbbc16847df8576 0x2ac6009813a955f)) (q (w 0x2ace2fc83370c95 0x8b255ac2ab0855 0x2ac331420b8416 0x22c0f88230956f) (w 0xafe17a82be9573 0x112a17ac1030c8d 0x127255dc43313de 0x149c09d4abd80ce))) (q (q (w 0x16e62dc84468277 0x1c9a55fc2a50869 0x10a2560c60d0672 0x10ec3c649319262) (w 0x10ec3c34ac38efe 0x1de40984ac58ef6 0x29a65348436958f 0x12d2564c17d11a5)) (q (w 0xde41ca4acb8fca 0x2b3e20d8130959b 0x153a0f1c1e30261 0x10ec258451b8a36) (w 0x2b461ac84968a9f 0xf52569c09d09d1 0x18c1334ad5816a 0x2b664fe856a95af))))) (q (q (q (q (w 0xe541cc82d31239 0x2b6e155838e923b 0x8b209dc5190275 0x51c1154add811e) (w 0x2b86155866c95bf 0x137a4f3c2ab13cd 0x137e11e83a90102 0x2b3a0efc1df0441)) (q (w 0x982571ca7114e6 0x1db40984ae584ee 0x2ba60bb88d295cf 0x2bae39681370d89) (w 0x193a3dcc7b90355 0x1bb2576c0a7013e 0x18aa577c4bd0972 0x2382578c08700fa))) (q (q (w 0x40c2fb48e1826e 0x2bc44204105820a 0x4dc03e86349083 0x2bce3ad813095e3) (w 0xc6a3b4c7690261 0x1e02427c1a9109e 0x287257ac6d9026e 0xb6c3c74a1d86b2)) (q (w 0x19424d42d585aa 0x287416a82a30702 0xb561ac83d31242 0x88a16dc041063d) (w 0x1a44ca4381810e 0x125c26483d095ef 0xcbc2a8840695f3 0x1f1418c89b50fea)))) (q (q (q (w 0x152c155857f100e 0x2bdc12a87390a9a 0x118439382df02e2 0x1d243af802315f2) (w 0x1d6438984c30982 0x127c24e81d908fa 0x1d9424b84c70136 0xd843fa42558ec2)) (q (w 0x152e3b087650f8a 0x11da2a6c3610ec9 0x9ac13689fd0f22 0x16ac2b682550b7a) (w 0xd1c200840707a6 0xcbc2a680930fce 0x152c2be85c70632 0x1d94349875905be))) (q (q (w 0x1eb437e84c30e92 0x132424f84230ec2 0x8c39387390556 0x24e25e87630982) (w 0x1d943f382a508e1 0xd641e9849f0ec2 0x132424784010126 0x1d24260875f098e)) (q (w 0x95625e87630986 0x2bda238c0630729 0xf4c238839b04aa 0x1324247809306b2) (w 0x1d2425e8763098e 0x24e260875f0986 0x1d6c03480651439 0x130c3a483590936)))))))) (q (q (q (q (q (q (q (w 0x95604984bd0ec6 0x71409981b30d5d 0x152414287e30376 0x9bc4da85b50aba) (w 0xfbc39386510556 0x1b2c28a82ef08ba 0x1a40f883d707a6 0x1d7c26187490eca)) (q (w 0x1ce43b086fd0982 0x76424b840104aa 0x24c25e87630936 0x1d2425e876306be) (w 0x172455140938986 0x7cc3724255838a 0x1ac02a448f8126 0x4dc3d482848a97))) (q (q (w 0x102c2a586af038a 0x123c24c849b0802 0x1d8421d86fd0846 0x9a428a86cb0eca) (w 0x123e04986e50996 0x71409b879d0509 0x11840b8817d0d5e 0x1d8c20684b90ebe)) (q (w 0x108c13484cf091e 0x1d8437e80930dca 0x10a2247c5150d96 0x24642a5c4b108fe) (w 0x238c23b454d8f8a 0x153429885c7034e 0x1d8c20684b90ebe 0x7143b2843b0846)))) (q (q (q (w 0x1d7a2a6c7610dfa 0x119c229840108c2 0x22bc40384770852 0x97c0ec821f0a8a) (w 0x10ec04986e502e2 0x71424785150eca 0x1b2c09b87610dfa 0x10a424f89628aa3)) (q (w 0x214448c84b10fc6 0x69c29885bd8f8a 0x71409b854d0aa2 0x1d943b0843b0dfa) (w 0x17f22a6c5150d96 0x12e43a48763017a 0x1abc564875f097e 0x24c372848f0a9a))) (q (q (w 0x1d8c1af8952891f 0x12fc25c840b0e92 0x57c579454d889a 0x9dc13c8231045a) (w 0x5f402a88d300c6 0x15360f6854d0ebe 0x15462e180f70be9 0x19ca2e4c17b14f1)) (q (w 0x170c04585f501ee 0x1abc56e822d0c5e 0x7b421187610a9a 0x1d9437e848f119a) (w 0x19ca3d4c0930dca 0x18bc045808f0aa2 0x23343d4814b12e6 0x1d84247854d0d5e))))) (q (q (q (q (w 0x1b9421187650dfa 0x71414440938126 0x123e07b862e8297 0x153611c80f7050d) (w 0x15460f88a430459 0x1c9a357c0651485 0x10445647a98082 0x238e24786fc919b)) (q (w 0x1c1a4b1c53f0bb1 0x7523cac90d0f2a 0x59c0ea490d82ca 0x126a02cc05b00b2) (w 0x1164418405b83de 0x23ec2bd416792ee 0x4ac49241d58472 0x273e4e7872288b3))) (q (q (w 0x1ce43a385c30d71 0x2a8c37c46b98c56 0xbbc3914a438e86 0x2b7612189d894f3) (w 0x18aa54dc1e11535 0x1f3c142462b95ba 0x2bde40787cf896a 0x11ec23f833b0ac1)) (q (w 0x15643e288af0962 0xebc1d582850aae 0x11fc2a887448ac3 0x155c3e287f5093e) (w 0x2bda57cc7470e86 0x1d1c3a1843b0b86 0x2bee0be881a95ef 0x26c625e826d1361)))) (q (q (q (w 0x12d41198af910e9 0x1d0c21d85570f8a 0x2b243704af98e8e 0xa2c120823f1362) (w 0x9a42e18af9117e 0x1a3c39d873915ee 0x39a4d8c7470e82 0x2bf60568af7951a)) (q (w 0x1cda2b0c5610f9d 0x16a417784070976 0x119c2b4872308be 0x11ec551833b066a) (w 0x1d04200873b0e1e 0x22bc1d783ab0876 0x12c23e7c55915f2 0x1f3c3a3481f903e))) (q (q (w 0xa2a3e7c7390e86 0x1aac39c87cf117e 0x1f3e3a3880f1362 0x26c619d846907f9) (w 0x2be61d583af0ad6 0x101c2d489b10ad1 0x12c41d583af08fe 0x1f144578849096a)) (q (w 0xa1c2ab85590ab6 0x133c469447f8876 0x11fa2d4c17d08c2 0x16ac275823f04d6) (w 0x16a437084bd080e 0x7343558739117e 0x1c3c3e781c50392 0x1d1c200868f0e76)))))) (q (q (q (q (q (w 0x11fe37c87430e82 0x12d23e7c5c30969 0x17624d8c28b07ee 0xeac10284a513fa) (w 0x2bfe14384b50962 0x41c3378afd0c99 0xa2c13480ef01fe 0x19c4a94afd850a)) (q (w 0x208611988751042 0x13be23b84ef15f9 0x1b84508ca110e6d 0x1d1420084c1097e) (w 0x5d2201c47f0806 0x6e0d381ab0036 0xa2a23fc3af1311 0x3409f4989901e))) (q (q (w 0x2882580c1a70352 0x2aec0b68a3f947e 0x1004581c83d028e 0x14ea582c4030e7e) (w 0x76c4f184eb030a 0x4cc0a187e303b2 0x1d1421c84430866 0x1cec38784bd0ac2)) (q (w 0x1d0c39f84010d1e 0x10142d586c70e8e 0xa2c2a9885f0806 0x1ce445f8b0510ea) (w 0xeac51884a4830b 0x2aec25a84b10266 0x9ac275814f0886 0x217c3e2818504da)))) (q (q (q (w 0x1cec14585530aae 0x1d0c39f84010d1e 0x1b1c39c88bf0e8e 0x17542d58b0510ea) (w 0x61620184050af2 0x8842bcc0110279 0xa1c2a9885f0fc6 0x7344fe826b03b6)) (q (w 0x10142d58529030a 0x1d0c201868f0e76 0x1ce445f81a10e8e 0x130458288750d8e) (w 0x16bc53c41858dc2 0xa940d3817108ca 0x100421984310266 0x1d0c39c84030e7e))) (q (q (w 0x2c040b984ea8b5f 0x158411f823b0482 0x130c39b85af0872 0x1a3c39d870f0fc2) (w 0x71437087470e72 0x1d043a181850d56 0x100c20285ab0a52 0x28c42a9862a9463)) (q (w 0x11ea518c7470e72 0x1f142a985c51362 0x92c0d385310fc2 0x9042218abb0266) (w 0x9b413584eb029e 0x1cec20285ab1462 0x100c39f84010d1e 0x71437087470e72))))) (q (q (q (q (w 0x13043a181850d56 0x10042d441858dc2 0x133c26381669363 0x1d1454d84610d8e) (w 0x69c25d812102e2 0x16bc09987370036 0x1c3c2b084390866 0x1ce439f84010e76)) (q (w 0x14fc29682470e8e 0x1f8420184050b56 0x6143a089b10d56 0x53c55d41678e86) (w 0x14b400d84eb0266 0x81446284328a7f 0x14b400d853f0266 0x13bc4e981a68037))) (q (q (w 0x59c00d8191030e 0x1cec14585570f8a 0x1d1c39f84010d1e 0x16ac39c88bf048e) (w 0x26c43558403080a 0x1f843a181850e82 0x2bf200dc747101e 0x6c2a98167901e)) (q (w 0x6e39c81850e8e 0x6c0e285a90d55 0x6143a184010e82 0x100e50887448037) (w 0x61420084b9097e 0x58c55d401b8036 0x210433741638866 0x2aec0b689ba830b)))) (q (q (q (w 0x6c37c416d8866 0xc0c1d583e48037 0xa2454f83ff04de 0x1e5c2ae88490552) (w 0x11ec44885cf0b9a 0xbbc39183350f46 0xb7c37084c30e6e 0x119c230845f02fa)) (q (w 0x22fc21d873b0e1e 0x15744c444058e72 0x10ec20284770b9e 0x1cfc39c88bf0e8e) (w 0x127c3e8452d9606 0x1d14410897715fa 0x1d0426084b90dc2 0x1cfc21d87390a5a))) (q (q (w 0x14b637c87471606 0xcd43cb805f08f5 0x1cfc39b82ef0e46 0xb7c37084050986) (w 0x119c230845f02fa 0x156445785531122 0x1d0439c88bf0516 0x12ec2f0874480bf)) (q (w 0x87c151873703b2 0x11c09982b503d6 0x1824219843112ea 0xcd419f873f0e46) (w 0x11e421c843b0656 0x1cf43a0805f08ee 0x1564457855310be 0x17e39c88bf0516))))))) (q (q (q (q (q (w 0x12e425f84030dc1 0x17c202c4c10807 0x14b4363874710ea 0x109439f405f8df2) (w 0xcd43cb816d08f6 0xbbc0d387230266 0x118422f817105be 0x14ea212c8910fc2)) (q (w 0x1cfc0f2816d028a 0x11b42638a430932 0x1cdc3a2842508ce 0x1d1c39c84c3097a) (w 0x5b42cf895283cb 0x69c25d81330e8a 0x118421281710e6e 0x79437087e10e72))) (q (q (w 0xb40f544258d56 0x4cc39b81ab0863 0x1d140b687230976 0x25dc39f832b066a) (w 0x119c2638a4308f2 0x22bc0f286e1084a 0x1aac45f82890ab2 0x5b63f087470e72)) (q (w 0x4cc09b8abb0e7d 0x5c40bf81a7024a 0x200a296c6ab08c2 0x12f43a2852d098e) (w 0x1f3a29fc6c70dc2 0x4dc39f84330872 0x11840b881a70266 0x69a2b0c7e10e8e)))) (q (q (q (w 0x10e421981331492 0x290c23b85a98e7e 0x14fc2b08467099e 0x155c2ac87c5115e) (w 0x5b43638875050a 0x1aac3f087470df2 0x36c337416d80be 0x157440788328a7f)) (q (w 0x22fc3a381e50b9e 0x15740b341e58e72 0x1ce421281678b9e 0x27e439144258e8e) (w 0x1ce423c83350b5f 0x1d1425d873702ce 0x119c26684c712ee 0x1aac0f286e1084a))) (q (q (w 0xa8a0b3c7470e72 0x4dc1a9873f13de 0x1d143f184970266 0x92423584c70e6e) (w 0x1b8429684c3097a 0x7963a386ab0e7a 0x119c27782550b51 0x2bf42ab87c50ac2)) (q (w 0x1b1c43a81e5117e 0x217c0b6826902ce 0x17c35586f90fc2 0x1cda02fc7470e72) (w 0x22fc4c441678986 0x154c3a3873902db 0x17e3a086f900be 0x79627085251601))))) (q (q (q (q (w 0x1cfc21d81370851 0x17e202805e84ab 0x7b44b9806300a9 0xcd44a18722880b) (w 0x9b409d44258656 0xa2c144823f0482 0x109423d85cf0aba 0x26d421482a50026)) (q (w 0x1d14204873f0876 0x1cec26184bd0e6e 0x4ee45f801b0d1e 0x1692202c1470809) (w 0x10a413c813315c6 0x1cfc206843b1062 0x4ec370817d080a 0x6c10c87390e8e))) (q (q (w 0x4ee35587410f4e 0x1822277c39b0fe5 0xcac19f8327008e 0x182402381ea8a5b) (w 0xcac19a833f0e46 0x11ec21d873e8ac3 0x1cdc3a285610812 0x273a2d4c4c3097a)) (q (w 0x22242b382df05de 0xf8422084671102 0x11ec23c83fd07c6 0x1cdc57d85610c9a) (w 0x1d1420684bb0846 0x16a4370873b0e1e 0x1fa22d4c7390e8e 0xdac1d7833b066a)))) (q (q (w 0x12c425a847b0026 0x1cfc21d89b50852 0x22bc42485a90812 0x155c2ac855b0f8a) (w 0x1d1c43a88bf0516 0x1cec355813b0e72 0x224402f86f90036 0x95209dc7410f4e)) (q (w 0x21e440942558812 0x25544b980670b53 0xcd42128723056a 0x1cdc35c840d0e7a) (w 0x1d1425e84bb0dc2 0x173639c88bf0e82 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(4,12215115830),(5,827043987806042008848248881175),(10,819708462119526429),(11,1094503917571096746),(13,14362107990),(16,532377691032703401500782886926),(17,134706483552362),(18,1425454),(19,14631256171),(23,986402131606118542),(42,1058448728716075162),(43,927841585306673206),(44,62870562861605474578579596),(45,1099011913835569335),(47,1017931171113910320),(73,843872),(81,123615100291544634567647238),(103,100949475365906288218857546),(108,1967611635298214628990811881299983),(113,931000429492393648415188647990),(126,66526963769408),(130,79171347030045),(145,122105197422654854925770786),(157,124829486590639047757398062),(158,10847144907794660253702),(159,10847144912192706764806),(164,1040455772025569454),(165,11806425149670160719904),(170,212523165492200682788326650029407069528578917757329434),(177,1040455770481934478),(179,119861129429051),(182,96721961320622768662257712),(186,10994736881380184383498),(193,1053944579131490446),(194,963870386419318807),(198,1360181098931675150),(199,1860102650487038022),(204,103366643826715),(205,1058472916629209118),(224,13577348635934796931113),(234,279794095952431733781381193750),(239,11437499272096421175318),(240,1378164162030895155),(241,8412557571359201657000),(242,411078048925814595148352666896638757109794),(245,1058466322915647630),(255,1094503914618085530),(256,29319845686869884500394006),(261,851281496925184150),(298,487324729498084192817165973663294641594415),(331,14794739153262386675778),(342,8080642292014457733263),(343,12027664488512367419398),(344,12027736550504451858438),(351,70730646931632093518160014),(360,8412701699742960402574),(362,8966167083895043580058),(365,12322780866295170981919),(368,119859251167286),(370,128657491673142),(371,12175328519691929477130),(373,837736057117794362),(376,4464634531228745654297),(378,702614872478982169),(381,13245271208861257801798),(386,134706416484531),(387,8634058125027915120782),(390,36574286084320138514137113),(392,1067478470241165512),(394,1035945575932575886),(400,819690870134980633),(416,103915862737067),(418,121510062260368),(420,128657021952174),(421,4464548965583463874585),(422,1522279352254496851),(424,133605831139541),(427,102260554784826),(432,14362288217),(442,1094503917571219669),(448,11437373169657520111647),(450,2941263),(457,133605830910133),(474,1777878),(475,62476170255734852596722090179832643650),(476,14564360391),(482,106691061284777037918363670),(498,247616118703174372530829410332),(500,8412701696994047139994),(502,454634856505781752285016908601761049657410),(506,12618090910408166268950),(513,1017931170711257146),(514,1058472918575931567),(515,194621209395299),(517,15705358563),(518,16242229475),(519,16242262243),(521,16443400371),(530,581898015048850868552728232017),(531,124825834094778407486939215),(536,1058466322915647503),(542,11437508310082001494038),(546,2271889873848535090615370251567138),(547,13282196222757367775272),(548,127008090284233),(549,15638003880),(551,120960977158219),(555,10551893412126692425745),(556,1515693),(564,500915750973232424705161973518060919259202),(567,130307833036972),(568,118761685926043),(575,12987052816778052313120),(578,93696068076206599713513494),(583,52780920479775),(584,120960977617055),(585,526953045662466088),(594,1675403390463148084),(595,729175),(597,134706416484532),(598,111225640025567413313937456),(603,100617260548153),(610,1751962934324183098),(622,1751936541212622854),(623,4464580488031405129753),(624,14315123789751604543522),(625,282280554242613596177798856738),(626,1823994135250550790),(627,3547423),(628,1842008533760032774),(629,15089887040847405711394),(630,1508763056686546982),(631,12987485162342346924063),(632,3514655),(633,3547439),(634,750248187656341085507639566350),(635,8966158066798841749654),(636,1445681871819456526),(637,3318037),(638,3350805),(640,3449113),(641,3514649),(642,3547417),(644,3350811),(645,3416349),(646,14765744330),(650,12214599737),(651,222109201236019),(652,14499591230488700059682),(653,11695686131284848214050),(654,269902968788123804504984715298),(655,14499591248083033849922),(656,1783488131715776570),(657,133606032556210),(658,3186983),(660,3350823),(661,3186987),(662,529900906031006659969305722961),(663,10551974489564368805902),(665,1445681871819423758),(667,1950085030084919310),(668,3186995),(669,963869287847886934),(670,1382641371768242182),(671,86446092020525555951812630),(672,2892087),(673,1400645325454360590),(676,3547447),(677,931039112868091513011654033446),(678,11806208974138932191257),(679,13872496542763753201720),(680,134156727550135),(686,3547457),(687,3187043),(688,581898015048747285761298710609),(689,1837531327244222522),(690,827043686533867342118183862342),(691,3187015),(692,14942313105852063088706),(693,15052993570294320398402),(694,3252579),(697,3187019),(699,15053020595190619529226),(700,10847144907794660253719),(701,96718234826095207838384153),(703,3481935),(704,3514703),(706,3318099),(708,1777869),(709,3449175),(712,8966095019153575829682),(713,11806208973589243494429),(715,133605831098555),(718,36573843362462369485094944),(719,126457998663854),(721,1053945129088696474),(722,1094477526137757862),(723,34156139261156903793066016),(724,8670996655769147531464),(726,1589832797848731696),(727,8670960626972396011598),(728,8560329705972183711912),(732,2434149150677748454006948261855266),(733,1040450275608510671),(734,8539496118570289373311757392994342),(736,1441253589946597408),(737,1753177),(740,129207784399021),(741,134706416525492),(742,4908905213545823171918715337318448),(744,3383667),(747,837768498281513018),(749,86441553801710807428620317),(751,36574286156395326617550880),(752,133605831123122),(756,24181431311140196295327758),(757,23879015370781403396653070),(758,8634058125577939419334),(759,846779546229530781),(760,73450951463264434129682638),(761,34155991763778151360233489),(762,299615645461891771489036132384),(765,8412692695292820635790),(766,133603280773274),(775,1035907085978312785),(783,1040456873416532166),(789,96721961320622768662257724),(817,100616052662426),(833,125359158403281),(849,127008023109787),(852,8966104026902922125513),(854,16926990841650492131713038),(855,16376553623),(856,34156139337730741036646417),(857,117269494144196338226946082),(858,56523997470041349030756406),(859,102816485294234),(860,7895593817100469534752),(948,1035926881885814886),(967,1094495120471548102),(968,1639370194860736556),(969,819754099772031030),(970,95667175694383),(971,12322934001327489499206),(972,66527970205753),(973,133605428519069),(974,1445681871819456550),(975,113813011112078),(976,1094503916765831322),(977,1020099166546597742856454406176),(978,53330609184785),(979,3383655),(980,927794302950825999),(981,1445712111812001830),(982,126451421356128),(983,3383583),(984,2629919),(985,1445673074652561430),(986,15435874393),(987,26599578080260235488075790),(988,1616818657659502606),(989,8486326530506415726742),(990,8486047271590759768153),(991,133603280773279),(992,917593),(993,8043712770668483002454),(994,3449209),(995,103366643826839),(996,36574286156398625823326246),(997,1292568830941724704),(998,1589806406348177440),(1001,129207784661199),(1002,968374535870169230),(1003,837722313356206107),(1004,299615645646426784365235789894),(1005,269902968788159846498022473772),(1006,36573843430029008950460454),(1007,73450914556265487358607560),(1008,3383599),(1009,11437526296992653131814),(1010,1697910392007360544),(1011,36574286196931022469922886),(1013,299615645461932312132019552281),(1014,36574286124865180886564896),(1015,1058448728514674830),(1016,702623118883528763),(1017,12986944725439260139551),(1018,13872496542763753201752),(1019,2892063),(1020,1589788262728384526),(1021,14631256176),(1022,14631256184),(1023,11142297321521979711530),(1024,119859250970654),(1026,126458467762235),(1027,3481959),(1028,34156139369260889183813712),(1029,14630649915),(1030,14630518843),(1032,963883576465236046),(1033,1058466873409683663),(1034,1040456873416392902),(1035,133605831139506),(1036,1094495670428688586),(1037,120409073991837),(1038,8523422700980246069390),(1039,36574286196933771651383344),(1041,1026937277300465809),(1042,129207784661197),(1043,1364608281359892494),(1044,7490080713748104462364),(1045,34156139261147557071765518),(1046,118761685475478),(1047,102815746203675),(1048,1094478076094898346),(1049,11806425149669892284448),(1050,981870488190722141),(1051,824257699802054806),(1052,1035945575932575759),(1053,2482463),(1054,1044962122311065775),(1055,19647258394216945615552526),(1056,117659958239255),(1057,103914385440826),(1058,102816283861146),(1059,1058449279075868826),(1060,3514721),(1061,2892097),(1062,29319845686888028321480733),(1063,24181431311148993462222862),(1064,3449143),(1065,1292586425543950368),(1066,86322065391674),(1067,2028448957264014187371642338213922),(1068,1040449725382910154),(1069,120410416455834),(1070,8043496567099238236206),(1071,3383607),(1072,36574286084320138514333728),(1073,2629943),(1074,19647073926779507122053142),(1075,1292563883072208918),(1076,2810143),(1077,15705260218),(1078,3383639),(1079,133605495554226),(1080,2547999),(1081,26599578134329822517215302),(1082,117659958689849),(1083,1040432131183337622),(1084,125359158419656),(1085,1035927981598785678),(1086,117659958714422),(1087,2892119),(1088,14315123807345938333762),(1089,16309330098),(1090,29319845722916825407553568),(1091,120411020517526),(1092,1062978718233223343),(1093,932341340804694166),(1094,1094504467595583658),(1095,19647258394225192422604814),(1096,3383631),(1097,2892111),(1098,29319698112943135964528654),(1099,1094503917571162290),(1100,2941271),(1101,2744607),(1102,29319661219450040407744537),(1103,1044962120432017583),(1104,1040432130981970062),(1105,8486340029205837258813),(1106,8929061886975671803965),(1107,13208413754460270542886),(1108,19647110820264355939139598),(1109,16309330130),(1110,14508844000472858901004302),(1111,3481969),(1112,886463599420017561080559157320),(1113,1053962723422486682),(1114,8486484158686758821927),(1115,103366643761203),(1116,1544801199621603384),(1117,113808983597127),(1118,102816753819802),(1119,963823652343128097),(1120,247613398103517356855681695750),(1121,247607957051759260403119505414),(1123,13872496542212319518776),(1124,6862832853051513225232),(1125,13872496542762679066649),(1126,23878056036510077672480790),(1127,19647258394225192691040270),(1128,4362543159),(1129,12617998506),(1130,990912328639144095),(1131,711635265403674654),(1132,13872496542762075086873),(1133,1062978719844098255),(1134,87421509361679),(1135,13208332681418425950255),(1136,31435871654542306642878486),(1137,6442721311),(1138,1058466322848465038),(1139,299601136617913825975664427040),(1140,11806461178466844147744),(1141,13577312602189237444625),(1142,13872496541113814548536),(1143,1058448728581857422),(1144,927808048926761015),(1145,1058470172078719165),(1146,1026941125658230984),(1147,120410953302203),(1148,127000640020519),(1149,1445686270402904086),(1150,19647258430258388293386262),(1151,120960977617083),(1152,842269349196808334),(1153,96218677321870),(1154,87421577265242),(1155,1058466323049865370),(1156,1693481561116835896),(1157,95667175825457),(1158,101716705263788),(1159,129207783759947),(1160,35188197744665),(1161,1035946125889749142),(1162,972895730905194646),(1163,1094495120404332698),(1164,3449191),(1165,1044962121573064870),(1166,8412710711340798935190),(1167,8412710711340798976150),(1168,120410617782426),(1169,120410952949902),(1170,12416614573),(1171,13872496542762007986201),(1172,1693488158186733624),(1173,1035928531555958934),(1174,1035928531287408799),(1175,1508759207657734176),(1176,108207863961089854363459622),(1177,1094477526070509718),(1178,1094477526070542490),(1179,1035858154019414040),(1180,12987016787981636993041),(1181,3023201),(1182,1094495120471548054),(1183,129207314784410),(1184,1094498968963555482),(1185,1058466322915647686),(1186,12986944727638752886809),(1187,34155069322960886986653713),(1188,118211660873787),(1189,26599578134303431016529942),(1190,986391685037965469),(1191,29319845722898681519357974),(1192,10551929440923711389721),(1193,1094498968359362743),(1195,127007620407462),(1196,16926990841650492131688462),(1197,986391685037965471),(1198,8670992143371883397274),(1199,34155733486843123370377230),(1200,29319698144468883111936022),(1201,3055923),(1202,8966113030801762697370),(1203,1292586425275514912),(1204,29319698112917294823981070),(1205,10551803340134145040406),(1206,1040449725517127830),(1207,1094490172064940138),(1208,133603012305055),(1209,102816619479190),(1211,1099011914909311159),(1212,986376289995956366),(1213,29319698112943136233275424),(1214,12214255646),(1215,12654903332112488210463),(1216,1292563883072307222),(1217,29319845722916825340444701),(1218,29319698112917294823981078),(1219,13577312604388730871887),(1221,118210050842790),(1222,133605831172274),(1223,1661881594719895584),(1224,10551785325185745502233),(1225,55917283791708376690819104),(1226,1094498968963571890),(1227,1044962122311000233),(1228,133048558100567),(1229,1292568831210225696),(1230,995415378108162204),(1231,1094478076094898330),(1232,87421510402081),(1233,34156139369260888311283782),(1234,8486475169637500305608),(1235,29319845686895725909377038),(1236,11437373169657520209951),(1237,1094503367748239538),(1238,13577312604388260962352),(1239,10551929453568162258970),(1241,289712427268365160154757873716),(1242,13208413754460270772294),(1243,29319845722928921511723030),(1244,8671005660219488985293),(1245,12349530278),(1246,1094495670428696791),(1247,87971601694743),(1248,87971601793047),(1249,120960976576587),(1250,34155991687204313848217632),(1251,932332544577454225),(1252,125908511481958),(1253,1058466323519676623),(1254,827042477460455760500823244872),(1256,127558852821031),(1258,2744641),(1259,8670996651920655474888),(1260,11806353092076122865689),(1261,1058470170803519662),(1262,133604757094517),(1263,711616573571579927),(1264,932341891634348177),(1265,133605830860978),(1266,1504253408134668358),(1267,3813882065134531181969828853543102339344777250),(1268,130307833053387),(1269,133605160050871),(1270,8670987648019868377263),(1271,127008761258150),(1272,1103511116020621519),(1273,127008090284239),(1274,121508585685146),(1275,1062970472500002995),(1276,129207382008015),(1277,8671010171516435947719),(1278,123616834470152191827386402),(1279,10551929453568162258958),(1280,1026942225639629000),(1281,133605361270971),(1282,34155733468823776722681870),(1283,133603213525146),(1284,36574175471422335722389542),(1285,34156139369260888915304480),(1286,12987052816778589241376),(1287,129207314800733),(1289,1040428282691272873),(1290,10551947455322220896270),(1291,1026941125658214554),(1292,69823878784448976383066262),(1293,571996609764109550677930729494),(1294,8966144560948835467414),(1295,2028404386888390116774549011906566),(1296,1040432681274695830),(1297,981838051121045537),(1298,52780920479773),(1299,1058456975590146147),(1300,118210050654367),(1301,8523422700980582056135),(1302,8523413693780991590574),(1303,1058470171944542378),(1305,1445686270402904102),(1306,8523422703179806228630),(1307,1040450275608436886),(1308,57124143269719434202447886),(1309,120410684514446),(1310,120410080534685),(1311,1040432681274695846),(1312,1035927976296177703),(1314,8966144560948097646746),(1315,87421510402063),(1317,74051170959814380025741344),(1318,7600878243190485016591),(1319,12322888959833724805134),(1320,12617969311018801094687),(1321,160949132097932079029763121166),(1322,26296202859679909463449614),(1323,12322934001327489499150),(1324,927803650880184367),(1325,279805884750272098667825020966),(1326,927828388952268815),(1327,986391134678106271),(1328,810742502202261534),(1329,8412557569709665771688),(1330,98967590600768),(1331,36574286124867380446691360),(1332,1040455773099507878),(1333,1094503917571063974),(1334,1035945567341568064),(1335,1094503917638443174),(1336,102816753819818),(1337,101716571013289),(1338,1860043827621675046),(1339,12550774954),(1341,129207784300717),(1342,113256207884305),(1343,85768417255452),(1344,119853277724761),(1345,837755298839748666),(1346,1860030631871332366),(1347,118208238706845),(1348,1094501167718318230),(1349,986391685037899935),(1350,103366643630231),(1351,7600878270131204579382),(1352,102816485359786),(1353,1058470170803527855),(1354,1040457423172321486),(1355,1058456975657263213),(1356,120410080772283),(1358,711635268088307742),(1359,12987016787981905813536),(1360,13577348635934797389872),(1361,111225640025577860217970735),(1362,133055537987614),(1363,711622071800832030),(1364,990912328639144093),(1365,711654509541335070),(1366,1094503917571219657),(1367,8670996655768945770638),(1368,10847005300604660940839),(1369,7600761199081552486428),(1370,13208337187767973437478),(1371,100616052662429),(1372,133602945056927),(1373,127008760987814),(1374,133605830836375),(1375,127558852329543),(1376,927820695659610193),(1377,1089997561312190569),(1378,1053968764226060393),(1379,98967590600824),(1380,129205234262191),(1381,36573843403009611417452576),(1382,1103500670391722134),(1383,124806650757288),(1384,1099011914909573335),(1385,123615100178952994481725446),(1386,990912328102273181),(1387,102816283967639),(1388,18777373889419200718953653516160606242),(1389,12618036865013211848726),(1390,11806461196059701379097),(1391,1040432681274720431),(1392,7600770183740147687454),(1394,102816485359770),(1395,1053941280395296874),(1396,103366643802285),(1397,8486430115490425069607),(1398,981870484633411611),(1399,15704998003),(1400,8485749997727039873047),(1401,98967590600800),(1402,1035927977906790439),(1403,846779545021571226),(1404,4549852974632841008196334088126635859291684896),(1405,1058466321506099357),(1406,792346309573511938610876055600),(1407,34348856761223592858333197618753032431353007980576),(1409,127008761110703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538730,get4 s2538730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c39b84250d71 0x1f3e1528739117e 0x169411985c30be9 0x10a409987cf0dc2) (w 0x102439f843b136a 0x1e9c00d88bf0b9a 0x17363a387390e82 0x3415883ed0b5d)) (q (w 0x6440c488cf034e 0x22042df85670f22 0xeac1ec83030ad2 0x11e41ff83fd0882) (w 0x1f8439d870f08f6 0x1cdc21187411122 0x27ec39145af917e 0x21242d78335084a))) (q (q (w 0x2bf42ac855b115e 0x12f425d86e10e6e 0x1d0439e8745081a 0x21d412a87470e72) (w 0x4ec3a385cd0d8e 0x1e9c02f86f90036 0x127c357413b8e82 0x155c3e283610966)) (q (w 0x24cc2d282330516 0x17c205840f028e 0x1ce437c88bf0e8e 0x1ce445f86b884ab) (w 0x6ac0168326884b 0x14fa2d7c133085e 0x1ec2d1809b0176 0xcd439185af1266)))) (q (q (q (w 0x95435584250656 0x103c3f087af03de 0x1cdc02f844d0816 0x130437088bf097e) (w 0x95639c86f90276 0xf64212c35f11fd 0x1b84226840f07fa 0x14fe25f87370982)) (q (w 0xbc15a80bd1489 0x1c8c304852d008e 0x1cf429f8335067e 0x1ce4226840b081e) (w 0x12fc39b84c10dc2 0x7cc05e85a2805f 0x156c424802f081e 0x22fc12a88750516))) (q (q (w 0x130425f86e10e6e 0x4ec22686f90e72 0x5b437c402f80be 0x1d1c39c802f0aa6) (w 0x17e02180e8805f 0x10ec4da8ab10851 0x4cc4f087228277 0x6c4da84290552)) (q (w 0xc0c3ed416d8876 0x131c0bc888c84ab 0x7644f184990a76 0x10cc09981430fc6) (w 0xebc12a84750872 0x21241fe83ff0756 0x15642ad885f115e 0x1d0439d870f0aa6))))) (q (q (q (q (w 0x1e6a154c739117e 0x9bc326843387de 0x1d142b082a9050e 0x21d426184bd0e6e) (w 0x1d1c0e48b030d8e 0x1aac3a08739117e 0xaa601786f9038a 0x2be2296c3ab04a9)) (q (w 0x212409d84b50a52 0x156c3d387c5115e 0x10ec2a985570ab2 0x1e9c292813a8a53) (w 0x2bfc13585dd09c2 0x7140e48529050e 0xffa294c43b039a 0x21242e2853f95f2))) (q (q (w 0x149409d85b30f4e 0x14a411f89fd09c2 0x4ee0e681c50392 0x12d423a852d07f9) (w 0x1f14457884902da 0x155c2ac855b0f4e 0x10ec39d870f0aa6 0x22bc424853e8a53)) (q (w 0x9ac2f185e513fa 0x8ec294828715fe 0x130c39b85610276 0xaa439f843b097a) (w 0x6c347873b0e1e 0x73c30481c90376 0x1ce445f87470e82 0x1be401781c50d56)))) (q (q (q (w 0x14b625e87448553 0x15840b3453f8812 0x7240dd852902cf 0x22fc3a381cf0c12) (w 0x1be401781c50d56 0x1ce4154853f0e7e 0xcd415745618e82 0x10a40b683ff0026)) (q (w 0x21242b88af9136a 0x17944fe87a7115e 0x2bfc13585dd0bc6 0x1cec3878561050e) (w 0x18240dd801b0d1e 0x71435588bf039e 0x1d1c21d86f9005e 0xaa429f873f097a))) (q (q (w 0x4ea009c7410e72 0x12f4009823b02ce 0x1c3c154853f0e7e 0x1d0400d868f0e76) (w 0x1aac39c88bf0e8e 0x4e37c802f038a 0x1cfc43a85290c55 0x1c8c0a18141066a)) (q (w 0x9e413b80470a76 0x234c0d981b504d2 0x22fc00986e102fa 0x7240dd87470e72) (w 0x73c30481c50d56 0x4e3a086f9005e 0x4c201801b8982 0x2f44b28424805f)))))) (q (q (q (q (q (w 0x12fc39b81f306be 0xbc207801b0dc2 0x295a009c013089a 0x4c3a1401b85be) (w 0xbe22e83d68027 0x89209dc2ed08c5 0xb40db41678266 0x1ebc2ca8a9e82db)) (q (w 0x6c609981b08553 0x2b62157c08309b9 0x149427044038676 0x14fe26087408a53) (w 0xd163cf83450649 0xfe22b0c3350fd5 0x17542524571875e 0xec01a84e48b5f))) (q (q (w 0x5ce0b981a689cb 0x29a22dfc83b0351 0x67c23145cd8812 0x51c51f45d5832a) (w 0x12d41b584a48c13 0x7c44c6436b8962 0x1a3e0a089ba8c57 0x190a355c07b045d)) (q (w 0x14f40f046b98476 0x70e0e188e88a7b 0x2a2363c7f907fd 0x6b2283c0050a0e) (w 0x161a391c0df1076 0x2a61a680a90a12 0x14261468291071d 0x68c39dc1b70049)))) (q (q (q (w 0x1cf60dd802d0266 0xa2a29ec11b0a79 0x26044d741cb8396 0x146c13a4791810e) (w 0x146e1de894a84eb 0x1fba3e7c2ab11bd 0xcc44b047d18266 0x59a153c2a70742)) (q (w 0x184a3edc51110a2 0x1fa653e8607066a 0x8823fcc0a1129d 0x20447e48038a82) (w 0x20447d480f8472 0x20ee0e881b49043 0x188243aca4d0cc9 0x1892190c8d10642))) (q (q (w 0x2afa45fc8d11222 0x1a4428348c58266 0xe1c42089de91d3 0x244602080de91f7) (w 0x12fc3c2494f80fe 0x275c22f49558976 0x25d653a859492cb 0x1fe24c0c1fb0a79)) (q (w 0x22ac3ba47f987be 0x262625f875e9157 0x263639784b90e65 0x1cba4d8c7750261) (w 0x22124ddc725097e 0x116c4f449cf87be 0x275e25c878893a7 0x1db24d6c1c51359))))) (q (q (q (q (w 0x24ec4c349df8972 0x71452e493b953e 0xcd42d68a9e93c3 0x2a7c42588328b5b) (w 0xf8c1f0856a93d3 0x1c4425f871a93f7 0x15ac13884ea9423 0x13a44fd4a31850e)) (q (w 0x10ae3dc842a947f 0x12ba3dcc32b0fe5 0x8ba20cc419082a 0x6ac14581330466) (w 0x1cdc04386c8845f 0xfec1e1851a895f 0x12e43aa43c5878a 0x1afa28dc9550ea2))) (q (q (w 0x12f43994751814e 0x150e2a1822492ab 0x15c2521c4b90cfd 0x21b44f343318662) (w 0x4dc55a45719122 0x8ec1d184b4948b 0x1e0c25f87529493 0x29d6155842c949b)) (q (w 0x29e6144884b153d 0x1cd235cc6b90cbd 0x2b1a53ec6c50476 0x175a54dc7930476) (w 0x192a13ec27f04fa 0x1c7442b4ab1820e 0x259242bc69b0ede 0x191a4b2c2a308d6)))) (q (q (q (w 0xf7c3234ab581ea 0x2b6625e86da957f 0x2b9a571c1950261 0x1e1257cc5d70982) (w 0x2bf657786f10982 0x2bfe3a284b90e81 0x2c0636f84c10e5d 0x1bac377854f0de5)) (q (w 0xf7c4298a14960b 0x1bcc2608786960f 0x19ec26086669613 0x1e1c25f87569617) (w 0x1dec25f874e961b 0x1afc26086d2961f 0x1b7c02086669623 0x2c5625e867e9627))) (q (q (w 0x20ae0b884671055 0x2c5e31c810d0e0d 0x2c6625d84c30de1 0x2c6e07f80f90c49) (w 0x2c6437184bd0ea9 0x2a9e07f8aa6963b 0x2c7e31684c30c45 0x2c8631684bb0c75)) (q (w 0xf1603f83a50789 0x2aac07c80f50c31 0x2c8e03f873e9557 0x259a592c7710261) (w 0x1df24a7c94f066a 0x253c3db89678556 0xecc39a494f8082 0x290c33d4b278c52))))))) (q (q (q (q (q (q (w 0x2ca63a681309487 0x17e2595c3b30de5 0x41608286190216 0x188a596c43b0e05) (w 0xcd43e04b2b9656 0x2cbe1fd83fd164e 0x2cc631c81030cb5 0x276a599c0ad04c5)) (q (w 0x13043774b3585de 0xaac3db4b378f06 0xe9407c894e8f6f 0x1ede02087b6929f) (w 0x2ce637584c10ef5 0xe5a217c42f0731 0xae44e484950c3e 0x216259dc42312da))) (q (q (w 0xcdc30a4b3d8656 0x1045024b3f8e66 0x187c22488149683 0x112621182b91392) (w 0x187e02083350d8d 0x1b1e2ca83371509 0x192a29fc53f0dc1 0x20d419a87250ff2)) (q (w 0x195c3fc874e9393 0x1b7c2618724950b 0x25264a486ee9687 0xee61ca83b90731) (w 0x1b8a2fdc2b90bf5 0x2b342554a839506 0x109c2ca45cb8b96 0x1b8a213c33507fe)))) (q (q (q (w 0x10ec4754acd8142 0x71e0e385f291d7 0x17ce3c484bb0ea5 0x196a413c8270351) (w 0x1e525a2c5f9067e 0x107416a47958342 0x23ee10c88fa85ab 0x1f1a13ec27b04f9)) (q (w 0x83c10547c780ca 0x16e620a85b88417 0x23a212ac41704a9 0x10641db48e98e22) (w 0x2d1e2048496876f 0x2c1a3fcc0f50ff1 0xa944a140f581ea 0x2d26049875c960f))) (q (q (w 0x182a570cae10cf1 0x18025a5c6150976 0x2d3e30a8b4d897a 0x188a5a8c8130e65) (w 0x2d5631d8b53897a 0x2d5e31b84c10c45 0x2d6630084c30c15 0x196a5adc3570dc1)) (q (w 0x25aa5aec67d01e2 0x142438740f181e2 0x1d041d486368a13 0xbae17586e096bf) (w 0x1b863798acb0dc9 0x1942565cb5d0c71 0x20143754a7f94fe 0x25564aa86de900b))))) (q (q (q (q (w 0x14ec56383a315e5 0x2c5658a866695e7 0x175e2eb84bd1361 0x2d7637284bd0ec5) (w 0x1bba5b0c02d11c9 0x2d963c48b63897a 0x1e2c3a183a30ec1 0x2da625e86f296cf)) (q (w 0x14b41754b6b8f1a 0x14b65ae8b6b0746 0x2d6c58484c116bd 0x2dbe260875e96db) (w 0x28743ab4b718dca 0xede3e283b696e7 0x16425bac2a51369 0x16461ae89eb03e2))) (q (q (w 0x17d2443c08f110d 0x2a9c3344b778486 0x42c3014b799636 0x69c4f081ac8217) (w 0x2dee05b866293c3 0x1f144198b2d0969 0xffc2d085990aba 0x3bc5bd8b7896fb)) (q (w 0x1b6c086862296f7 0x7bc3dd893296ff 0x2e0e08886629703 0x2e160f6808f1255) (w 0x25ca5c3c06d0461 0x4523ddc1ed0f76 0x132c35741158086 0x12ec37d4b898f8e)))) (q (q (q (w 0x1bdc48386fa9717 0x168c37c894f078a 0x7b4047806300ce 0x94312808b0cd2) (w 0x2dc02280ec929f 0xbbc479850c971b 0x1bec05e85a304c2 0x1bdc5c68669078a)) (q (w 0x7b45c286f9084e 0x253c5c0840d0e12 0x10ec01281c70c06 0x109e31283b30e06) (w 0x253e05b827b15ed 0x3bc0818b790c8e 0x17da081c625084e 0x10ec2fa81c70486))) (q (q (w 0x183c1218b7c884f 0x136a213c4270c6a 0x27243364b7d88ce 0x23fc02c802b1372) (w 0x1ec04580670226 0x172015c32b07b2 0x44c486824502d6 0xcd401580ed0452)) (q (w 0x69c1ff81330656 0x156c01687e11092 0xa2444288cf0aa6 0x5c4134827b084e) (w 0x99c572826102f6 0x7140f68b850b46 0x18b2015c0250206 0x16630d86190ff2)))))) (q (q (q (q (q (w 0x90c2fa8a850cf1 0x2c8c33c405980b2 0x16459082430bea 0x2f405880b71702) (w 0x940158b8500c6 0x2e142e1402b8206 0x253c30c402b8056 0x3bc083810d16f2)) (q (w 0x28e2015c1030056 0x99c130805982e2 0x44e0f682608207 0x5ae39984bb0e49) (w 0xf4a213c9df0ee9 0xd2c1ec88350b3e 0x1e763ce82888ff3 0x9a413d87f90c71))) (q (q (w 0x1fe601587070226 0x18c05e8b810be5 0x2c7a015c02b0ff2 0x18ea3fcc5f50486) (w 0xf644db490d8486 0x26de1eb83d5068e 0x1b6c4dcc4c30df5 0x263e4c7847a9393)) (q (w 0x22124efc4bd0e11 0x28e61ec83ef1146 0x1892542cb410e59 0xab4009410b8216) (w 0x11430181c70746 0x25c43844b238116 0x18943f58233097a 0x1bec59186f7066a)))) (q (q (q (w 0x9404580ed0986 0x1c22591c43b0db6 0x130425e87050f42 0xf5c1af87089703) (w 0x1bdc50282df097a 0x1bec07e8b8114ba 0x1b6c0128b230986 0x3bc3318b789647)) (q (w 0x2c8e01587031646 0x18a45aa87a116ad 0x103459a8afc8f43 0xcd43d08b1e9703) (w 0x7142fa898f0486 0x2c723d0c0250876 0xe8c009888713d6 0x4a3d0c7a10736))) (q (q (w 0x28e41cd83a313d6 0x1d3c3bf835f07a6 0x1e8437584c3097a 0x9459181c50056) (w 0x221e33188008f43 0x198c44384331629 0x41c07f86630c7e 0xac59187a101de)) (q (w 0xe8c1ca80128f43 0x250c37b48878736 0x1f9c1958335054a 0x126c200849f0bbe) (w 0x1bec3828709093a 0x221c26184c1097a 0x1b6c034806300d6 0x19a2591c7030876))))) (q (q (q (q (w 0x26e405c80b3156a 0x1fe255ac6db1646 0x2014031806b110e 0x2c1c3f347f9804a) (w 0x126c200840b093e 0x155a583cb81093a 0x260c14483e1076e 0x1c3432584bd04de)) (q (w 0x1a40358b070dbe 0xcec19e80b30876 0x10ec4c7832b066a 0xb7c54243b7838a) (w 0x2e428688130cf2 0xedc59c8a3900d6 0x221a1dbc025038a 0x1fe41db806300d6))) (q (q (w 0xede01587a1156a 0x24b440080b30c7d 0xedc077810701fe 0xede01587a1156a) (w 0x18e23d0c9491225 0xfbc32d826f0696 0x1e241af83d307b2 0x1c1c26184bd0ea6)) (q (w 0x12dc43047f98dde 0x126c32d849f04de 0x12f43a987890166 0x18c03588870986) (w 0x1bbc38387f900d2 0x19f2015c3b70056 0x41c07f865b156e 0xedc383802b01de)))) (q (q (q (w 0x90c2b08b428057 0x12de0f68266876f 0x131c23047f982fa 0x504098492d8932) (w 0x25dc033842112e6 0x12e4384494992a6 0x12e431d49838e0a 0xf641a58a398c6e)) (q (w 0x1672542c06711fe 0x7b454282290466 0x4c40a089830746 0x252428d8aff084e) (w 0x2b94205826904f2 0x2a160f687f90226 0x19c58f896f076d 0xede58e81f1004e))) (q (q (w 0x2d0c3d380231261 0x1f7425a82ab0bba 0x8c411681330466 0x9c0f889c9076e) (w 0xede1d1843b163a 0x24c61af886f07a5 0x18ac57e4ab583e2 0x33c4aa4b078816)) (q (w 0xf641fd85951122 0xf5c1e982df05de 0x2022591c06d03e2 0x11c2338b4f067e) (w 0x143418a845f07b2 0x25ea404c40d05de 0xcd41558a0b121e 0x2e0625e86de921f)))))))) (q (q (q (q (q (q (q (w 0x1034404890f12a9 0x2c1c59189311013 0x2a1400983a3076e 0x252421343b78876) (w 0x102c13c81410262 0x1fe4089897315ca 0x244a487c08f03da 0x9c0f8835d12de)) (q (w 0x244a498c08f163a 0xd6c58383d705de 0x24c6047890f1262 0x9e425c89490efd) (w 0x44c572840b0ef6 0x1dfa4aac1ed0ff2 0x1bac40284bd156a 0xac49883b712aa))) (q (q (w 0x24c655f86fa876f 0x8a24aac44d12dd 0x107c098814114e6 0x234c230827704f2) (w 0x8a6206851b02fa 0x102c0be84cb11a5 0x2f4114895300b6 0x8a6035806300d2)) (q (w 0x4cc11984010f91 0x8c4116849d093e 0x202400947c98936 0x117a404cafd163a) (w 0x244c1778813099a 0x103458e8afd1012 0x2026443843b0f92 0x126c116849f1325)))) (q (q (q (w 0x12f4059877f1146 0x202438186eb100a 0x18c0358229110e 0xede01583b700d2) (w 0x202608380ff0c7d 0x44a451c3ef07a5 0x43430c499384f6 0x10ec3e44a85820e)) (q (w 0x1ac05c8b1d100a 0x2dec331806900c6 0x3fc4e447c981de 0xedc3e48b78957f) (w 0x1e0c4a489d6876f 0x1fe413b82790816 0x2ad43c447c98226 0x1bbc26184bd0ea6))) (q (q (w 0x1f261db802b0f92 0x2ad61cd839516cd 0x21823d5c2ab0f55 0x196c24f823304de) (w 0x2cc24d822d156a 0x1e24034806300d6 0x1bbc26184bd0ea6 0x1c1c01587c90452)) (q (w 0xae1db8b17076e 0x9121dbc3c50c79 0x170c4e742118422 0x9a435e865f038a) (w 0x1bcc08987f91326 0x1f263ab8b0d0986 0x15da4c9c2ef0629 0x2a7c06784e913ca))))) (q (q (q (q (w 0x264c39a80390556 0x154c2ad88911092 0x1134144802d0272 0x6040e281030f3a) (w 0x1e04390869f0d7a 0x99c0b883bb0e8e 0x1e3413b89488273 0x1fe420587870972)) (q (w 0x9a413381970272 0x1c2c3e4811303da 0x33a09cc02b0f16 0xbbc39a8a9f1126) (w 0xf4c1eb83d905be 0x4e45848b6b06be 0x1e043c587470f92 0x2e12067c02b0e16))) (q (q (w 0x130c5b94139921e 0x23c09c86f316d6 0x33e0158779019e 0x2dc34083b70e8d) (w 0x4e60158757019e 0x33c09c82291709 0xa1a09cc0cf017a 0x8cc09987350f56)) (q (w 0x1d1c116823112de 0x9bc2c887810e16 0x2cc24e865f0802 0x1d5c034806300d6) (w 0x1bcc5b584c30982 0xac38580cf0272 0x197c55b8680819f 0x33c077810701fe)))) (q (q (q (w 0x3b2015c02b0e16 0x72a067c0e7022a 0x2b7431d41158482 0x72e44582f28273) (w 0x1dea114ca6d0ded 0x1272179c77f0972 0x17da1dbc06900d6 0x20022bbc10f021a)) (q (w 0x3fc38045f7957e 0x23c50e46bd8cee 0x6e40b28a628ef7 0x2ec3ea47ab836e) (w 0x2f40f685a28f93 0x20cc0e285328fab 0x243e1ad88fe8a67 0x6124a4c1c508ed))) (q (q (w 0x4dc3f1418591f6 0x273e05d8af691f7 0x1df24f2c3a90c51 0x1e3a47dc6d511f6) (w 0x107c22f4a2b9456 0x4043224a638836 0x22fc3604a6d8c46 0x19c425f867a956b)) (q (w 0x1d7c07f8704956f 0x2c1e07f86fa957f 0x2c5e305810f0df5 0x19ea583cb070ce1) (w 0x288c37d4b23957e 0x1c1408686369447 0x286e11e8a1a96e7 0x1eca5bdc2430c51)))))) (q (q (q (q (q (w 0xff25c6c54d00fa 0x42430646c78d8e 0x27622bbc5770c5e 0xcd43a9460d8472) (w 0x10742d849d98e4a 0x1d7a5c7c41b0252 0x3cc3394b7396e6 0x2e4655586fd0ca2)) (q (w 0x2de437e848f0ce5 0x2e4e123886a891f 0x17c25cac86701b5 0xd441f94b97899a) (w 0x17c62f884090626 0x18b24cec2991339 0x8ec3a983350fd6 0x130c5a182e10eae))) (q (q (w 0x2e5c01588051392 0x2e4e4068b93048e 0x2e6633683350cf9 0x2e6e37d81070c9d) (w 0x288a5cec1c50509 0x2e4e5c9880d0986 0x42e2bb810b0df9 0x1bda5cfc9b50cf1)) (q (w 0x12fc3b64ab19562 0x1fc63f887069743 0x209a5d1c3210515 0x7cc2d14ba582e2) (w 0x2ea65bf86e4974f 0x16b2058c0b10bf9 0x9a44694bab838a 0x22225d7c287175b)))) (q (q (q (w 0x2692189c3130612 0x16f21bbc37706f6 0x3ec22b45bd8476 0x1df409b86d481f7) (w 0x43411c89e888af 0xebc2ae8a30934b 0x16840e481cd0756 0x10ec54f85ad0dc2)) (q (w 0x1a1c1ec82f70dde 0x1bcc36e86e70dbe 0x1bac3728645020e 0xfca370cb930be2) (w 0x26742f886e106ee 0x1afc36d823b10d6 0x9d2370cb930de6 0x1f141438b05040a))) (q (q (w 0x16640e481cd0aba 0x10ec54f85ad0b42 0x2e5c3758ba90dde 0x1b9c36f868707b2) (w 0x1b6c11d86e510d6 0x2fc5c986f30d7e 0x2e843a645ad8dc2 0x219e43389108dc3)) (q (w 0x155a518c4bf0e09 0x13443df4b978a02 0x2ec6083875e9743 0x16b25d9ca310df5) (w 0x9c42704ba19742 0xa2c14381c9039a 0x168401b855d055e 0xcd454f820101ea))))) (q (q (q (q (w 0x196433d87830142 0x262425f86990ed6 0x2e445188b0d0476 0x1cf406e4a119422) (w 0x17f40f0809b0fc6 0x9a413884e10a72 0xa2c14381c9039a 0x16842ae84e70a92)) (q (w 0x1d4c3a4823b153e 0x193c3ab86fb0ce2 0x2e4423e874b0d22 0xf645d089bb1422) (w 0x14e617285ad1726 0xfc01c83ab1181 0x21240d5843f07f6 0x155c2ad87e10b7a))) (q (q (w 0x8ec09b828b0aa6 0x19640838704887f 0x20cc2de85568ce3 0x1cb421d86c515d6) (w 0x284639a8a7d0e62 0xcc413883ab10ad 0x155c2cc828707f6 0xaf615e83968663)) (q (w 0xaf41cd84930965 0x214447d822300f6 0x6fc0de83310f8a 0x1d8411d8137087e) (w 0x1a6c38e865b0efa 0xbdc1ec878b0ede 0x4dc2de42f79422 0x20cc3ae87ad0aae)))) (q (q (q (w 0x27a2198c23b13d2 0xbdc1988765117e 0x28444ce8b9307b2 0x1b5421d8baa85ef) (w 0xbdc36c86cb0da2 0x2ac439342f79422 0x196c08387608663 0x124e5128650887f)) (q (w 0x186217bc3d905ed 0x2424989a5020e 0xbdc5c88331087e 0xfcc189802507b2) (w 0x14e42f8899d06ee 0x23415e42f78b5a 0x21244f083f90736 0x10a42da85b309e6))) (q (q (w 0x1c1c09b843b066a 0x1c0c38586c10dfa 0x5c420082f70dee 0xc4c231845f004a) (w 0x13341bb83f30612 0x14e42f885ad07b2 0x26243a442bd933a 0x16b413d80b085ef)) (q (w 0x10044ba40b1857a 0x18dc25f862c857b 0xc4e3d8814a8613 0x6c2058c5910161) (w 0x37c11181bb005a 0x157427385490516 0xcc604782308363 0x61642081850cc9))))))) (q (q (q (q (q (q (w 0x1b421bbc869071d 0xfce39f867914aa 0xeb61d683b10ad5 0xffa1d8c3db04a9) (w 0x1824012443f9096 0x124e0a582870466 0x18ea29cc7b101b9 0x16b63c685918766)) (q (w 0x295a2f8c0410639 0x27c06e48699136 0x16fe2df80de91f7 0x18ea4bac27303c9) (w 0x26763b18989821a 0x23024d2c153034d 0x2e5c04b437186e2 0x54c50f4a119066))) (q (q (w 0x6ac0d4801f0022 0x139c27980df01ba 0xd6c4b64a1f83fa 0x4400f84e8944b) (w 0x244406e81ab0352 0x4602087af0fc2 0x244a00fc90d0f19 0x56c2dc459f8b3e)) (q (w 0x7964d281e48b73 0x15741458a1f0511 0x1574279822e934b 0x287e21c8a48845f) (w 0x26263b189890e11 0x136a014c1110051 0x5f44814305860a 0x136a518c0251207)))) (q (q (q (w 0x2ac6095846d0956 0xa606a802901a5 0x37a069c335087d 0x9fc55840d589ce) (w 0xf7c05c875484ff 0x20cc2ad884907f6 0x44432e863b0486 0x1144c480ed01d6)) (q (w 0x81c19d89b29563 0xffc1fd844106de 0x1f1442484b50966 0x20cc50885570ab6) (w 0x1ec31d82078486 0x262438f87731562 0x24344194ab18d76 0xcd41ff85a10aba))) (q (q (w 0x1e344c48ab10e66 0x16463c685910d76 0xf441a788250545 0x1d8a558c77510f2) (w 0xf543aa4b93866a 0x5c4413809b078e 0x2624228878508c6 0x158a228c46705be)) (q (w 0x37422a83c704a6 0x13cc27380110352 0x114423c85cf0b8a 0xc6c4c4869d0e3e) (w 0xf1e19a88948023 0xa244d6826916f9 0x16842cd855d115e 0x114619a81c507fe))))) (q (q (q (q (w 0x786252896303c1 0xf7c30a81110cb9 0x156c42483fb1272 0x40c0f686d70af6) (w 0x26243c481c5163a 0xb407387090eaa 0x11563a2808d01da 0x71403681031639)) (q (w 0x11541cd8789072a 0x1d1404680ed005a 0x1e2222ac7091312 0x27cc3a24895838a) (w 0x258e1cd83a31273 0x2df628888510701 0xb5e16b82d31285 0x2a425cbc1ed0455))) (q (q (w 0x78e3ba89b103c6 0x1c2a548c0bb07a9 0x21b41c54ba18752 0x1bea5d5c5dd068e) (w 0x7b456b43f587ea 0xc1e183832895af 0xca605e80671165 0x8b25dac0bd0ff2)) (q (w 0x5f443d4bb783da 0x1b1e19b86c690f7 0x1b025dcc88b1165 0x2ad25ddc6250102) (w 0x270c18f4ab58642 0x144c2c5857f071e 0x270e4ff80870a22 0x41608285770df9)))) (q (q (q (w 0x21922bbc3d907f9 0x2e325dec07d01ee 0x218c1c04b8d81ee 0x2dee5bd86f690c7) (w 0x2eba5dfc1c51389 0x29f437b4baf82fa 0xea403f838a9783 0x20ee0bc883a9787)) (q (w 0x3725e2cbaf0049 0x11cc1ff47cb8f96 0x154c2ca84b50516 0x2f1e28887af0f8a) (w 0x714419804109f1 0x1cf639e82229793 0x2ef25e5c14d0365 0xcfc1fe4bbd838a))) (q (q (w 0x2f3e0fc84e2979b 0x22225e8c33507fd 0x11125e9c46b05da 0x1cf406f444582b2) (w 0x37c0418ad28e7b 0x60412f4ad381ba 0x2f5e06f866497ab 0x1c225ecc9b50e05)) (q (w 0x38c36c4b8b9716 0xccc197856a81c7 0xcce0328054865f 0x1ad625f84bb0d69) (w 0x15c414a800b0ac9 0x165426184c11122 0x230a005c2ab07fe 0x55c003818b0406)))))) (q (q (q (q (q (w 0x37c04c828b012e 0xc9c1698a0082af 0x3cc2c94203864a 0x51c0158760852b) (w 0x55c143457192e6 0x2806045857082af 0x1f1c06f82691335 0x1ec3b887ab005a)) (q (w 0x280433e80f70466 0x15c411387070c72 0x1eac10787c68f57 0x1ecc14347ab8ae2) (w 0x266e56b85708f67 0x51c033840b12a5 0x275c500c17d0b4a 0x5f43c185710f56))) (q (q (w 0x8ec36d45719336 0x29c37747ab8de6 0x8ec419499b8ea6 0x275e36b87090f1a) (w 0x69a5edcb1b0df9 0x2b0c4584bdd838a 0xe8c20389630efe 0xeac44085670abe)) (q (w 0xcec16387730e3e 0x157e3c683350e66 0x22c658e81eb15f9 0xe341c783630699) (w 0xa2412587fe86c7 0x18ea4b1c55d09e6 0x233a5efc49f1196 0xa225f0c827049a)))) (q (q (q (w 0x2f8412582530a72 0x22ca29cc1c50082 0xa25f0c0bd0692 0x2b525f1c4db08da) (w 0xfbc2864ad587de 0xd6c4514be5963a 0x2e1a5f3cb1d0166 0x14e436b86bb028e)) (q (w 0x28ec1c5867f010e 0xaac016886d0efe 0xffc4398a050b2a 0x2c7438487630a5a) (w 0x19c1a387450de2 0x26243c48b930f12 0x2f94177873305be 0x2c744518be715fa))) (q (q (w 0x1fb2502cb1d0166 0x2f965aa8b2b0486 0x2f9e1518855127d 0x228a5f4cb1910a9) (w 0x12f458e8be906aa 0x2bf458c8be7140a 0x281425e86e9163a 0x281425e8be897cf)) (q (w 0x2b7442587f297d7 0x2fb65b58b551656 0xcd45bf843f15b9 0x1bbc5ae8b6b1656) (w 0xf5417786df16aa 0x2bf4134884317d6 0x281425e8b1d07de 0x210e0578028887f))))) (q (q (q (q (w 0xbbc36f833517c9 0x3fc5b58afd07aa 0x210e58e8843162a 0x210a56ecbe516d5) (w 0x1b6c255821717d2 0x136c3778b5d093e 0xa6450284bd087e 0x2bf45f3829b04fe)) (q (w 0x1e7a10bcb1d07de 0x131c10b427f85de 0x231c17e83e4887f 0x2c64595834b17da) (w 0x1f1425e86dd0dce 0x2dac12182870aae 0xa2a263cb5501ee 0x168413a855d0392))) (q (q (w 0x2b741ff84430946 0x1a1c37383351416 0x2cac5aa8b6b0486 0x21541ea4843897a) (w 0x131c42186df05de 0x2fc5ae86db01fe 0xb0458e83ef1632 0x85c377846717ce)) (q (w 0x131e50284bd15fa 0xa641f7806117c5 0x2bc451843f17ce 0x2c7457e84c7162a) (w 0x2d2a030c217099e 0xb401980e90222 0x26b42e784f30352 0x116c0128a3d038a)))) (q (q (q (w 0x9ec1318171108e 0x2b52019c467015a 0x3a64c18b8b08b6 0x28f428d80330be5) (w 0x98c074831713a6 0xce03080ad04f6 0x1d4c58b8a810d61 0x3a448584670c16)) (q (w 0x9ec28d884704c6 0x266422a4217815a 0x18543c486b10c76 0x242c10b84bb1312) (w 0x211c012816b138e 0x98c07484670a36 0xcc03080ad04f6 0xfbc0368aa88067))) (q (q (w 0x9ec05682610066 0xde426d403380c2 0x9ec1f78aa9060a 0xa7c1c1802881d3) (w 0x4a014c30509b6 0x2455a8ba31042 0x1f1c03681ed0772 0x2e2c590890b03b2)) (q (w 0xfc457b80ef0222 0x146c423817b0052 0x98c130803301d2 0xa6030827b015a) (w 0xce4d884bb1651 0x3a61fe83bf0635 0x168210bc171109d 0x1040e28a9f134a))))))))) (q (q (q (q (q (q (q (q (w 0xe0e26c88d2853f 0x2a5a1f8c23914a5 0x4221fc47905be 0x1a7402089a50b06) (w 0x464c487730e3e 0x284c20684cf08c1 0x1dd456482790262 0x115658e851b02fa)) (q (w 0x197422dc27b11a5 0x1e2430a833f01ea 0x1d8c3aa89b103a6 0x3d658e851b02fa) (w 0x115407a827915d1 0x9dc56440f5963a 0x3d658e851b01ea 0x76422ac23b11cd))) (q (q (w 0x78c12f878d0dae 0x1d8c07f812b04ee 0x5f40da81bb1206 0x3d401687ef0266) (w 0x4c20f1cb1d0a36 0xb448181e314ee 0x146c0be877501ea 0x5f453b40f5963a)) (q (w 0x6ec1ef8a7883c7 0x9ec509865d0f12 0x43c469840d04d2 0x12430a816b13da) (w 0x1d8c3aa89030086 0x131e58e851b02fa 0x146c58e81e30065 0x78c13b88d283c7)))) (q (q (q (w 0x5f407a867f098e 0x25d207ac51b163a 0xa240e1811511d6 0x16842cd855d115e) (w 0xa432e83df179a 0x43c19f87a30fc2 0x19fc3b9869d0c2a 0x3d42c887628053)) (q (w 0x11e41d883fc822b 0x156c22088af1092 0x8fc41989c50ab2 0xa4087833f0242) (w 0x11343c681150c2a 0x22543b187550e3e 0x5c433f80f5004a 0x1852014c7890a36))) (q (q (w 0xa2208ac33f022a 0x16842ae81c3975a 0x2c7407a8025112a 0x4543b141e38052) (w 0x2cca08ac7890cfe 0x4541fe43b184f6 0x19741ef810703c6 0x2c7433f80290762)) (q (w 0x2c72014c7630eaa 0x1574144826911a6 0xf7c44a83fd0b42 0x3fc3aa80f5004a) (w 0x230208ac7630052 0xd401d830106da 0x142c50a80cd0196 0x154c2aa82c70f5e))))) (q (q (q (q (w 0xf7c07f8289110a 0x2c7408a8bad0142 0x1d543b9871f0d3a 0xa407a8025112a) (w 0x116c58e40a18ec6 0xa2a050c0a10cba 0x1e2200fc55d003e 0xec27440cb8abe)) (q (w 0xf6c413856b006a 0x1dcc38f869d0786 0x3d401288950eaa 0x2840b8802901fe) (w 0x1d8c3c4833d0676 0x336486828a8143 0x16d406580a107f5 0x3fc28d844d0b42))) (q (q (w 0x225400f87630052 0xa407f80f5004a 0x24e456140a18ec6 0xffc23d839b0746) (w 0x5ac00f85a10b9e 0x9444a80110f1a 0x1d8c01480ff01ea 0x465c580a10f12)) (q (w 0x26c42308a130819 0x2b2413b827909b2 0x22545c5401f82fa 0x2c740dd801f004a) (w 0xfea00fc0110a36 0x156c3d388490abe 0x21241fe40298aa6 0x1e34066855b0052)))) (q (q (q (w 0x113400f87891716 0x441ec87630a36 0x444ce8b8a8023 0x284c20689ec8023) (w 0x240c0be81d3008e 0xce421f831a803f 0x9dc13c80328053 0x73c3a94033963a)) (q (w 0xcc5c5801f0c16 0x146c00884bb1592 0x224401440a1963a 0xa62ac88af0aa6) (w 0xfc404d87f90d91 0x68442e8aa501ba 0x424481802d0142 0x2c7428d801f0c16))) (q (q (w 0x1ebc59080110976 0xb405085530052 0x146c00f860b1206 0x4425d8753163a) (w 0x7c30581090386 0x146c0be80110976 0x7e0508b21163a 0x5f400f803311a5)) (q (w 0x7e5c58b1d0a36 0x2c72014c0f70d59 0x86c447403383da 0x3dc59040a1907e) (w 0x2c8411c80288197 0x2e2c0168029954a 0x12ec01986c903b2 0x11443a440cd8022)))))) (q (q (q (q (q (w 0x13441cd816b0ea6 0x1cdc2e5839512da 0x4dc3a78b21101e 0xa1c2a9885f043e) (w 0x2e2c01287570476 0x79c01986c903b2 0x1a403289a100da 0x9a400884bb003e)) (q (w 0x33658e80cd11a6 0x1f842a9857b1641 0xb401281c50352 0x5c401986c91716) (w 0x33412e80651342 0x4425d801f163a 0xa400884bb0ea6 0x12ec0ec80330d92))) (q (q (w 0xa65c5802d0022 0xce55280cb1715 0x40c12f809b1749 0xa40168b1d0197) (w 0x945c581c5154a 0x40a066c033003e 0x154c3d780dd0136 0xcc06682690296)) (q (w 0x7c0128b1d038a 0x2a940148b8b005a 0xce00884bb0ea6 0x26c134831301b9) (w 0x32e0e281030196 0x17ba066ca230e91 0x2dc08140f584f6 0xcc0668753038a)))) (q (q (q (w 0x2c740168b8b0052 0x7c01280110976 0xce05b8b1c8053 0x8e424189270ead) (w 0x22c39b86c9101e 0x1f1425d80ed011a 0x1d4c0e282890aae 0x12ec0198b21019a)) (q (w 0xa400f80250022 0xe2a019cb8b04d2 0x122417840cd8902 0x1f1c07641098906) (w 0xcc58e8029016e 0x45611c82228067 0x12ca0e1c43b0ea5 0x78e4d483a30906))) (q (q (w 0xcac19a832702d5 0x4425d87490052 0x212406189448053 0x156c01a803b11d2) (w 0xa2c4548a1101b6 0x71407b8243178e 0x91c590807f074a 0x2a9400f8025163a)) (q (w 0x1d243a98b8b0066 0x30e00884bb0eae 0xcd401487c302d5 0xa2c2ad88490fe6) (w 0x2a9412183b316ee 0x2e2c3a981c50eae 0x1d24583801f004a 0x30c00884bb0066))))) (q (q (q (q (w 0x71439d40119642 0x17740f1401f8376 0xa62c7886d0a92 0x12041e983d914cd) (w 0x26c0148a51068e 0xa61d18bc7135e 0xce2da85e70a95 0x30e043837713fd)) (q (w 0x1be20b5c0f717b5 0x1cc20f1c70907ea 0x226c16d421b94b2 0x10433c43019222) (w 0xdb635e875a8627 0xdde3f48ac10ec1 0x1b921fac17d08c1 0x18c43b443f901a))) (q (q (w 0x57c45e813088a3 0x1226040838c88b7 0x132c24d44c7874a 0x157e0a289728a97) (w 0xae41ae808f0731 0x154422d82308b23 0x24d40cb81ef0d5e 0x154602d806b133e)) (q (w 0x172e56b81970f8d 0x116c291cacf0a45 0x57c0f78935032e 0x132c24c4197841e) (w 0x9122f7c1ef041f 0x57c20d85510426 0x17ce0f78231045a 0x182e2f783b7133d)))) (q (q (q (w 0x2c6c47145f38be6 0x106c26585508d63 0x17be2f987c70bde 0x8b41188197133d) (w 0x135412f419783de 0x152439e828a89ab 0x29245e385e70aba 0x2b0c04983a30476)) (q (w 0x26243c489830f1a 0x32a049c2f3010e 0x6843ea45f38082 0x20ca35ec51b15fa) (w 0x1ffc17947379466 0x2a8c22987fe8e7b 0xad450b4453838a 0xbcc0a48be10692))) (q (q (w 0x15643f088af08a6 0x1b5c3c689d70aa6 0x1e14213840f0d7a 0x2bf405e89890f12) (w 0x114e38481a10a36 0x21cc35ec2ab05e5 0xaec4c68b93102a 0x109c207829910b6)) (q (w 0xb7c1e983470f12 0x1d8c1d180bd07aa 0x146c57e890f15fe 0x24c36b42bb8f1a) (w 0x50c4f747558056 0x72c52187550f0b 0x26c43b182bb0546 0x2bfc1308ae504f2))))))) (q (q (q (q (q (q (w 0x243c036835500ce 0x109c20783d307aa 0x114c012851b017a 0x1e1404942bb95fa) (w 0x290c4d8891d15fe 0x72c36b81e700da 0x2ba408982611532 0x2f420784d1151a)) (q (w 0xfac57e8453004a 0xaec28d842710f2 0x72e1d183fa8127 0x33215dc0411349) (w 0x2ec44c140cd90da 0x24c25c827b0cb2 0xd3c50b445395fa 0xd2c3af429b8536))) (q (q (w 0x1f5428d434b87b2 0x5044c5475595fa 0x2bf413b827915ce 0x1e1604984b90eaa) (w 0x222c41e86bd1319 0x1ec52184390176 0xe241c58bc3096a 0x154c2ab886d0f8a)) (q (w 0x90c43082870902 0x1e1457f8a3916be 0x9a428d840f08a6 0x12e43c38afd1306) (w 0x1e1a229c7550126 0x1b4c57f880f0212 0x9ec32c810108a6 0x260c13480930972)))) (q (q (q (w 0xd2c487445395fa 0x12e428d84530f0e 0x2bf44c182690126 0xd261a488d48697) (w 0x18da229c2ab1385 0xd2e04984b90696 0x1cbc3f084490e79 0x20cc5e480130aa6)) (q (w 0x5c45218abf0052 0x1b4c46983490476 0xd2c57e851b081e 0x940e2875f0f0e) (w 0x24c25c87831306 0xd2657e851b0faa 0x104c26d830b08dd 0x9841e983d502ee))) (q (q (w 0x2c0c015430b84c6 0xd2405e830a8827 0xc2e1a58afd0a36 0x24721a4cbc701b5) (w 0xa400987c706b6 0x1e0c1a58afd084e 0xfbc32c810707d6 0x8ec3af851b0616)) (q (w 0x24c25c87870da6 0x1f1c5dc40299306 0x290c05d826100da 0xd2c57e851b0052) (w 0x12e43af840f0826 0x104e3aa80298126 0x1ffc09989ef05e5 0x20cc2a987e1034e))))) (q (q (q (q (w 0x1b4c469823b02e2 0xa401281c50826 0x21e41f78659020e 0x109c28d840f0616) (w 0x1e0c4c1834b15fa 0x24c25c875f0f0e 0x24e05e82608053 0xbce04b80c7050d)) (q (w 0x1542185ca010459 0x20c45ea830b0426 0x9dc095876d0052 0x1d045af838a8617) (w 0x83e205820e8697 0x24ca209c25b0b45 0x109e014815f15ae 0x109c2d28145041d))) (q (q (w 0xa4209827915ce 0x1144205420f8616 0x104e1078029076e 0x21b402d83470695) (w 0xa1c4308553093e 0x1e1c31b80f716be 0x116c33d83310e0a 0x5dc500808b0466)) (q (w 0x104c0cb893500f6 0x1db40148269041e 0x5043e3893280b7 0x20c4185817715ce) (w 0x2f520a0c02900b6 0xc2c02d8141124a 0x5043e3822c8283 0x172c0c0405b80b6)))) (q (q (q (w 0x254c205814715ae 0x1694116802900ce 0x2e2401441418052 0xc2e2918130841f) (w 0xa410780bd032d 0x29c413c8b288697 0x4ac12244139062 0x24cc0af84130302)) (q (w 0x12fc014820f0282 0x278a213c34b00b6 0x5dc0a3830b0816 0xa4107893302be) (w 0xd2c20984270282 0x504107893302be 0x16e014805b097e 0x50636d84c10e09))) (q (q (w 0x127c24e8bab124d 0x1b94086820682ef 0x83e36e86e70dde 0x1e0c3af8b73040d) (w 0x83c260876b0e36 0x1ec23e8147004a 0x2d5c0a0809116da 0xa41158b09045a)) (q (w 0x5dc24c420780b6 0x2db412182070816 0x2440098b571612 0xa40a0822d00f6) (w 0x14cc3c1417780b6 0x39c260802d01de 0x9405c820f01da 0x9144f1840b028e)))))) (q (q (q (q (q (w 0x11f4099822702be 0x16c014886b0282 0x8c2103c1770466 0x126a103c2070116) (w 0x57c12284a906be 0xa402d886b0462 0x2db4103417782ee 0x16c0bb807b0122)) (q (w 0xe8c5b78b5a82ef 0x10bc20542078026 0x2d5a107c99506b2 0x16c584805b02ee) (w 0x1a1c36e850682ef 0x93400c80070182 0xa1c06f8099012e 0x163c2ae84e70a0a))) (q (q (w 0x1fc07b894b0716 0x3043438506844f 0x25c1268019000e 0x141406d80df0132) (w 0x12cc43085e709ce 0xa4424d849f1612 0xa403f8227068e 0x2c2c07b886b0776)) (q (w 0xcc2115c05b02ee 0x126c109824502be 0x504115801306b2 0x16c5ab886b0052) (w 0x27ac01442458466 0x9141cd8b6d0617 0x90c115424580b6 0x2c245ab853f16da)))) (q (q (q (w 0x2cda115c05b0282 0x157430480251066 0xe6c24f84b30bce 0xd64185840b0936) (w 0x3dc121822b132a 0x21ac0148b090282 0x16c5ab81771616 0x228c5c8405b848a)) (q (w 0x163c27380e082ef 0x5040868b5681c3 0x130432c422b96e2 0x9ec4a642458c8a) (w 0x98426884248617 0xa41858b910176 0x12fc338434b8456 0x12fc59144139736))) (q (q (w 0xbdc20980f5160e 0x2e0a115c34b0456 0x3dc1f8434b8156 0xa6e150829a87e3) (w 0xf12150c4150889 0x40417943c581f2 0xa7e07f829e85e7 0xf4a209c08f0b3d)) (q (w 0x2602213c26109ae 0xe044d484b3001a 0x19c2a5442f8032 0x1116130802901da) (w 0xe2c04086b50d91 0x16c014849b068e 0x127c4368b0d0752 0x2ecc14388610aa6))))) (q (q (q (q (w 0x8ac1848b0d0752 0x98402d8ab504d2 0x11441af88b288a3 0x111601484450092) (w 0x8840fd837303c1 0x20411e88d9012e 0x163c2a485050752 0x11120f0c86d0bba)) (q (w 0x15ec5264445816e 0x127c25985e70aba 0xe2c5d983470936 0x2c341d4823d03c2) (w 0x91c115802908fa 0xb940408445004a 0x602228c30900b6 0x2ec4ad826704f2))) (q (q (w 0x9120c0c44508a2 0x14141e982f3015e 0x179c1a383d90aba 0x21ac49382f114ce) (w 0x882178c2390102 0x15742a482870492 0xd1c1c5858f03c2 0x2dc4178849f0936)) (q (w 0x20411c8b0916da 0x8ac014847d16ae 0x16c0c08b11070e 0x1dac26086e685e3) (w 0x111626086dc85e7 0xdbc4d944518e36 0xfec1ff82c305fa 0x1f1442483890966)))) (q (q (q (w 0x154c2ab855b10da 0x2045ab42c38746 0x604178814088df 0xbc61d18a668303) (w 0x2d5c113c3a9044d 0x2c2c43583bb068e 0x16c588823b0302 0xe1c5b645078282)) (q (w 0x45c0fc88c28a37 0x62c0a88019001e 0x27fc1118221071a 0x1524436828b135e) (w 0x179c2ee855d09ce 0x127c28d88610966 0xa411d85070936 0x50422882f30456))) (q (q (w 0x2c440c08b0b010e 0x2b3a283cb0900b6 0x2c3228dc27904ee 0xa2291c02906be) (w 0x14fe58684c9084a 0x141a2a8c86901bd 0xa4291849b0a7e 0x15ee46b86648a47)) (q (w 0xa822cfc05b1569 0x212c0e542a1837a 0x16960438ada8b47 0x141a2e5cbd10ce5) (w 0x21ba31bc029084a 0x141c0148a030792 0x3429e46378c6e 0xe044d482710032)))))))) (q (q (q (q (q (q (w 0x152414389ff135e 0x138a338c55d09ce 0x54433dc1f904e6 0xe044d482870516) (w 0x14443d788510aa6 0x176e2ed86b58476 0x7e40c5815104e9 0x1ebc2a982870516)) (q (w 0x21c3c88b95135e 0x19640c5c27b0332 0x8ac014847d0bb6 0xb9411d8507048e) (w 0x2adc2918bb300b6 0x1dac34c81810c6e 0x54427141f9897e 0x8ac0c5864e82a3))) (q (q (w 0x2ecc11d8507048e 0xb940c08ab70a46 0x7e43a5869100b6 0xe8c17b418b8c6e) (w 0xa1c2a9885f085e 0x19c42f3826104d2 0x8ec0fc87110316 0x2ecc02d82e50a46)) (q (w 0x91c0c08637156e 0xa423e822b0a0e 0x1ad44ff442f8136 0x62c3a58691085e) (w 0x16c172852303f2 0x60431b8ab71766 0x11f41158507048e 0x1ad44d7442f8052)))) (q (q (q (w 0x1a443a5818b085e 0xb945d98ab703f2 0x141c12385230c6e 0xa423e805b0302) (w 0xfec17b41818456 0x17641ac84a506de 0x56424f84eb0936 0x16542ee84b50966)) (q (w 0xa40c0801308fa 0x205a0c5c22b0516 0x68c09e84230816 0x14642718527043e) (w 0xa40c0801308fa 0x293410781b6827b 0x4f40e681bf004a 0x37403d8083005a))) (q (q (w 0x62c3d7885f01b6 0xa2c13882730376 0x604009822b050e 0x1c4451f413d8052) (w 0xbdc1fd847f07be 0x102c40e89bb006e 0x127c24d849906b2 0x12cc03d8083005a)) (q (w 0x1f1442480db01ba 0x154c2ab855b0f5e 0x4c441822b027a 0x287209ec0290302) (w 0x68e03d818b817a 0x7e627381bf81b6 0x106425f85e70e96 0x8ac09e876b0dce))))) (q (q (q (q (w 0xa40c080131106 0x21841ac89dc827b 0x8ac123826f10d6 0x106601481810026) (w 0x127c25981f90bcd 0x1afc17283590936 0x220c1158419027a 0xa402d81810026)) (q (w 0xadc0318a16827b 0x26543c783950816 0x604009888306b2 0x56433d41f98052) (w 0x884143828b082a 0x1f1442885530962 0x56606d85110f5e 0xc220b6c1bb02d9))) (q (q (w 0x126c24f815900fa 0xb94014822b08fa 0x7e4435824700b6 0xa209ec13d0736) (w 0x4f40c0801306ba 0x1a440c58686827b 0x2e5425f84c100f6 0x4f408b86850d32)) (q (w 0x60400988830456 0x88209ec02900b6 0x15240a8c22302a2 0x19940d186750cc2) (w 0x28720acc47d12b6 0x1ec0a8418b8172 0xbcc58586870316 0x152414581591622)))) (q (q (q (w 0x9a413882730aba 0x106425988610bce 0x7e424d839b093e 0x220c115847d06b2) (w 0xa402d81810026 0x1efa0a8c59f027a 0xa41ae849b0996 0x2adc43581810026)) (q (w 0x4f62cf813d02a2 0x3d432c84bf0c9d 0x228c122415190d6 0x544046818a82b3) (w 0xa40c080131106 0xa4219824482a3 0xc2c0df863e8317 0x12cc2f384e70316))) (q (q (w 0x7e424d839b093e 0x4c441822b06b2 0x5442cf80290302 0xd24526418b827a) (w 0xbdc184807d0766 0x16c172859f0456 0x4f40c58151156e 0x24c0a8cbb3027b)) (q (w 0x24c26b890e8127 0x60400983590936 0x4f40a081510052 0x2c2429f849a8127) (w 0xa40c0801306b2 0x24e0498b0d027b 0x5463cf83110649 0x62e43581990125)))))) (q (q (q (q (q (w 0x4c0c5835d0a95 0xa1a0c5c0290302 0x141404b86fd0182 0x179c328862f0aba) (w 0x4f411584b314ce 0x287403d839b1146 0x26c44183d307b2 0x126c24f81f90126)) (q (w 0x604009818b06b2 0x8f45ab40c18052 0x126c06084271622 0x26c0c58359027a) (w 0x16c0c080130126 0x7bc43540938052 0x2bb4566405b80b6 0xaac2768a4e8183))) (q (q (w 0x62e03e8628827b 0x666316807d0d91 0x68e31182430de5 0x6fe4cb81691425) (w 0x19b439280a70dbd 0x8ae0bc8bca83f3 0xbce52b8893153d 0x14f217bc35d0b2d)) (q (w 0x15ec340431183ee 0x10663d586be8693 0x1b54383823b0f15 0x10be12187ea884f) (w 0x1c2c31285610e0d 0x129637e86f70e06 0x19ca275c07d10cd 0x2c9c5bb44ed8f52)))) (q (q (q (w 0x1cb439886290e6a 0x148e03e86248a0f 0x149e33e80410e61 0xe2229fc23d0ac1) (w 0x8ec47e45978556 0x17660f980928b3f 0x1bf22edc01110d6 0x19404946378056)) (q (w 0x19ee05c888b120e 0x19ee33d80491475 0x1cc234cc0810c69 0x21c33c46b592ce) (w 0x12f436b46bd8da2 0x4b42eb47058d7e 0x1b6a2ebc12f0252 0x130c374472f93be))) (q (q (w 0x1a6436846e98e9a 0x1bda34cc5970716 0x1bba39ec707066a 0x3e43db4741866a) (w 0xbe414783ec8e97 0x20345d442f98632 0x1d364e48b1f021a 0x1af2161c2c3050d)) (q (w 0xe2c1c48a51151e 0x1cd235ec38915c2 0x11e419a872d1542 0x2f4443f85968eab) (w 0x186c12186808ebf 0x8cc11680910ed7 0x55616381548f0b 0x7c41ae85911355))))) (q (q (q (q (w 0x164643e80e2858f 0x24a3c3c7990f15 0xa942f8479983b2 0x1d44364479f886a) (w 0x1ea65708b9e8ea3 0x1eae33e80f30cb5 0xfea3dbc2430c8d 0xa2414383fd02aa)) (q (w 0x1ebc28585530b2a 0x2c20aac26f0a1e 0x84403740b1922e 0x25c4045823102be) (w 0x143e3db86188423 0x8dc359817309c1 0x12141c54173846a 0xeda359c86d10be))) (q (q (w 0x41c31247b78812 0x19423dfc6190c5e 0xb5c15141018202 0x1f4436d47c39396) (w 0x14bc11181df005a 0x77e03e84e70a92 0xfec1ec89f90e79 0x1bec0ef85a107fe)) (q (w 0x1b0438583b30976 0x77e312816b156a 0x120c0f5802d0d59 0x232c39e84bb0df6) (w 0x1f46195816b0bce 0xd43eac2cb06e1 0x26404b8223001a 0x139c28285490a5e)))) (q (q (q (w 0xffc1fd82fd0fa2 0xecc34486f50dfe 0x145a0b5c07d02d6 0x88446588c709ca) (w 0x139c2a487c50a5e 0x940b585a10b32 0x1a2437a807d03be 0x1b0438586250766)) (q (w 0x72c385416b956a 0x139655a822083bf 0x1bdc1af80b9120d 0x1fa652b87068fa3) (w 0x22442ca873d07f9 0x2c23f5c3170fd2 0x6bc02740b18172 0x8a400b8409086e))) (q (q (w 0x5e18b82a50162 0xd1c37c89c1071d 0x41405783d7122e 0x162c2ca83fd01de) (w 0x5c18e857d1122 0x180c19b83d9005a 0x1e9436340178dfa 0xb4301801705be)) (w 0xbc6fd07b2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231586822),(4,12215115830),(5,1271282688770091462077457424766480533688680471),(8,1982682),(9,1753174),(10,819708462119526429),(11,4929207432307051965512446523334720),(13,12323339334091253866510),(15,747675611052908593),(16,532377691032703401500782886926),(17,134706483552362),(18,1425454),(19,14631256171),(20,1982698),(21,15436537953),(23,8670992152169519866010),(25,130568453148416927244681254),(42,1058448728716075162),(43,927841585306673206),(44,57128054056024804384047118),(45,133606368034999),(47,788217906391629969),(48,16241868957),(73,1917106),(80,1318505194271295110744755803512846),(81,123615100291544634567647238),(84,282277532887434866873424109578),(96,8043618171432042995739),(97,26297162157928485549760526),(101,463043376060961994285355622414),(102,15237537589268316872726),(103,788217356434489494),(105,11843318655411645177888),(106,1950076232918024206),(108,1967611635298214628990811881299983),(112,1544751716363321358),(113,113647513365766309310562358),(116,871610736541923756916582121486),(120,10551803339584254976022),(122,102816283877533),(125,10551893430268634284049),(126,66526963769408),(128,702614322790277145),(129,463043377573595008880301309966),(132,4464630027627306311705),(133,1179681),(137,103366643867802),(138,11437274089914821189654),(145,122105197422654854925770786),(156,96722994338300242984181820),(157,1062978719374221482),(158,31435871731116696058249230),(159,10847144912192706764806),(160,15704997952),(164,1040455772025569454),(165,11806425149670160719904),(168,8744783628215493673102),(170,390660774542806199975480254115423709274138),(171,239478555724302879372056982676053456799775627191435274),(172,8634062630275668721692),(177,1040455770481934478),(179,1396207697397170198),(181,8670789433004099371039),(182,96218407903247),(185,64473683330876377718920003313610309666),(186,10994736881380184383498),(187,986403777719517217),(192,15704932439),(193,1053944579131490446),(194,117659959279639),(197,927784407883046935),(198,1360181098931675150),(199,1860102650487038022),(203,1094477526070411414),(204,981884780364947479),(205,1058472916629209118),(209,102258943934521),(216,8782716688776668839248514517295126),(223,1040455770481967273),(224,13577348635934796931113),(225,981851246267523162),(227,34155991763778151293124625),(229,12987052816778924843040),(234,279794095952431733781381193750),(239,12986944727638753148960),(240,849263441162063704976221536281),(241,103372086783084842277404694),(242,411078048925822023393198867443441444667426),(245,1058466322915647630),(252,8043708259925788049435),(255,1094503914618085530),(256,29319845686869884500394006),(257,8412710712440176369806),(259,1053959973032108121),(261,103916131229846),(263,73450877604221746274427030),(264,8966063476361850511514),(267,51684530623402246461054990),(269,113254932553775),(275,3772827794972758805009603550765081),(276,1035945575864393792),(277,71032878224385271357874344),(279,1072111387911702669827462397966),(290,128655343976476),(298,32947139713123221101887532),(314,247606446115881701997610811420),(318,103915124400186),(319,1058466322848489614),(330,11806208973589243486237),(331,14794739153262386675778),(333,120410953392282),(335,18777373921610477701906416211834716191),(336,2271889873847502041422045460684834),(339,3579060206902842753046),(340,10588940058399664103456),(342,8080642292014457733263),(343,117570471175457090184601610),(344,12027736550504451858438),(349,71946493708433412669367604883407241247),(350,1589895470011703334),(351,70730646931632093518160014),(353,1349350269887736204471605127866178319371632672),(355,1094503366741582007),(360,8412701699742960402574),(362,1094502817254269082),(363,1058466323519627465),(365,12322780866295170981919),(368,119859251167286),(370,128657491673142),(371,12175328519691929477130),(373,963872582959571002),(376,36574286124867380379582496),(377,34155733486838175232163854),(378,702614872478982169),(379,133605831139515),(380,55497419007054343473973257905663180870),(381,13245271208861257801798),(384,23879015370789649801011222),(386,8929287102147990094003),(387,1053962173465280654),(388,15705260056),(389,120409074057373),(390,36574286084320138514137113),(392,34456821090474779031453702),(393,8486213898727913283599),(394,1035945575932575886),(400,12214345785),(404,1053962723153895575),(407,123314603015258981840576578),(408,118209782366374),(409,1058448728514576535),(416,103915862737067),(418,995409330659524750),(420,100066161795102),(421,100615985537169),(422,1522279352254496851),(424,133605831139541),(427,102260554784826),(432,14362288217),(433,103375628089504463476801558),(437,113652751966364216383176756),(438,15369224225),(440,2028471240184721324206693374050310),(442,1094503917571219669),(443,13825605713),(448,11437373169657520111647),(449,130306960482474),(450,2941263),(457,133605830910133),(470,123314123386405014953541657),(472,102815747006621),(474,1777878),(475,16309305499),(476,118211728785558),(482,436899197472727065),(483,34155733468823776454246414),(498,247616118703174372530829410332),(500,8412701696994047139994),(502,454634856505781752285016908601761049657410),(504,2398324453952106733582),(505,4665484102188652763256395961466894),(506,1062978719843836079),(513,153824247165813226898073070772647151149090),(514,1058472918575931567),(515,194621209395299),(517,15705358563),(518,16242229475),(519,16242262243),(521,1035946125621125294),(524,102266795671609),(530,133605428519099),(531,12214730809),(533,31435871654537908059422734),(535,299615645461932312132623532057),(536,1058466322915647503),(537,16309248157),(542,11437508310082001494038),(543,14631256160),(546,12483125315),(547,13282196222757367775272),(548,127008761372879),(549,15638003880),(551,120960977158219),(552,15704997955),(553,4462672361673624434188937089769486),(554,36572404367797585294180384),(555,1035927977369919527),(556,1515693),(557,8412557572458243481754),(564,500915750973232424705161973518060919259202),(567,1053944573225000983),(568,118761685926043),(575,12987052816778052313120),(578,93696068076206599713513494),(580,12617969311017995788313),(583,1294369),(584,120960977617055),(585,96722588789153246367678496),(594,1035941168288301088),(595,729175),(597,134706416484532),(598,111225640025567413313937456),(599,8043744286519219970071),(603,102816619511962),(610,1751962934324183098),(611,12618009843414642122777),(618,1103512213384478890),(622,1751936541212622854),(623,4464580488031405129753),(624,14315123789751604543522),(625,282280554242613596177798856738),(626,1396215943734378518),(627,3547423),(628,1842008533760032774),(629,195611453197918226425913270297),(630,927828391099752463),(631,12987485162342346924063),(632,3514655),(633,3547439),(634,750248187656341085507639566350),(635,8966158066798841749654),(636,1445681871819456526),(637,3318037),(638,3350805),(640,3449113),(641,3514649),(642,3547417),(643,69520835123291595051753504),(644,188030850195478),(645,3416349),(646,14765744330),(647,85770027606044),(650,12214599737),(651,222109201236019),(652,14499591230488700059682),(653,124807254859944),(654,269902968788123804504984715298),(655,14499591248083033849922),(656,1783488131715776570),(657,35188063330327),(658,3186983),(659,927828392173494287),(660,10884029392041627942946),(661,3186987),(662,133055269781593),(663,10551974489564368805902),(665,34154552733070276633559054),(667,1950085030084919310),(668,34155069282443334821085215),(669,963869287847886934),(670,34456821090472030252384262),(671,299615645461932311582196629529),(672,2892087),(673,16624574905800796888285198),(676,3547447),(677,133604757184690),(678,11806208974138932191257),(679,13872496542763753201720),(680,279803768244540444497489870862),(686,3547457),(687,1040434330542088342),(688,299615645461932311582263738393),(689,1837531327244222522),(690,827043686533867342118183862342),(691,3187015),(692,14942313105852063088706),(693,15052993570294320398402),(694,3252579),(696,102816619552880),(697,3187019),(699,1585388571379499040),(700,10847144907794660253719),(701,819742001720664094),(703,3481935),(704,3514703),(706,3318099),(708,1777869),(709,3449175),(712,113647513509919432215298102),(713,11806208973589243494429),(715,12618036865563303231567),(718,36573843362462369485094944),(719,36572404390318332344270870),(721,11843354684208932642848),(722,103366957998188231465033759),(723,34156139261156903793066016),(724,8670996655769147531464),(726,133048558166105),(727,1801504180029521972),(728,8560329705972183711912),(732,297137347494716231541116469282),(733,1040450275608510671),(734,1042418959786412277015595376678),(735,14508844018487257410486286),(736,1441253589946597408),(737,1753177),(740,129207784399021),(741,106391301806169801298804766),(742,8966176092743230144678),(744,3383667),(746,129206173704365),(747,16242221242),(748,16309371067),(749,1917146),(751,36574286156395326617550880),(752,133605831123122),(756,24181431311140196295327758),(757,23879015370781403396653070),(758,8634058125577939419334),(759,16308986039),(760,12322785372643577421855),(761,463043376061025054576750100511),(762,299615645461891771489036132384),(763,981886983952146465),(765,69823878775441777262977166),(766,133603280773274),(772,127005942538415),(773,133605830910135),(774,11806353092076122857497),(775,1035907085978312785),(783,279803768576604364068803043350),(789,133605831172279),(795,15436537920),(817,100616052662426),(824,589388002770738417019819339684221330645021),(829,120410416210079),(833,125359158403281),(839,101167352111273),(844,103371643899028217363316815),(849,127008023109787),(852,8966104026902922125513),(853,101167352037399),(854,16926990841650492131713038),(855,16376553623),(856,270367),(857,1022573837773095336522956595222),(858,1035941171509780551),(859,102816485294234),(860,819740898450939932),(862,846820507706706249576388157522),(880,15705350362),(884,15369715898),(898,133053390700598),(913,14206428078128464511811598),(919,16241868864),(923,279794095989347741577211330592),(925,96768164479022),(926,113256207884352),(928,837722862441324602),(933,255044967790932804961032200217),(934,14631256097),(936,8043618185727237677083),(938,111229661834623443360555056),(943,279805582297415733729571758112),(948,1035926881885814886),(949,86865781137438),(957,8966144560948835704986),(962,7932924208287813410846),(963,7516725305),(967,1094495120471548102),(968,26296202859679909463449626),(969,819754099772031030),(970,9664077871),(971,12322934001327489499206),(972,1916979),(973,133605428519069),(974,19647258394225192691089440),(975,827014072463315075702471385119),(976,8486470661088459538544),(977,1020099166546597742856454406176),(979,3383655),(980,7261672152790878712977948169396254),(981,711654510548230177),(982,126451421356128),(983,3383583),(984,2629919),(985,19647258430245742634549270),(986,15435874393),(987,133606435250331),(988,12987449133545864831007),(989,1035930730914758806),(990,8486047271590759768153),(991,10469253144),(992,917593),(993,8670996655769617293516),(994,3449209),(995,12617998487),(996,8080642281021287686286),(997,19647110820264355939172366),(998,1589806406348177440),(999,108202661326189092844003375),(1000,8966176086142468341824),(1001,129207784661199),(1002,16617236411973846406574649498386112518),(1003,837722313356206107),(1004,299615645646426784365235789894),(1005,1292624905967648790),(1006,36573843430029008950460454),(1007,73450914556265487358607560),(1008,3383599),(1009,11437526296992653131814),(1010,1697910392007360544),(1011,36574286196931022469922886),(1012,12322861933837511294990),(1013,29319845682389376831848462),(1014,36574286124865180886564896),(1015,1058448728514674830),(1016,85769423659067),(1018,13872496542763753201752),(1019,2892063),(1020,1058448729051619482),(1021,14631256176),(1022,14631256184),(1023,11142297321521979711530),(1024,119859250970654),(1025,1589801458478759958),(1026,126458468450406),(1027,3481959),(1028,711654509541597217),(1029,14630649915),(1031,26296534923593984359268377),(1032,963883576465236046),(1033,1058466873409683663),(1036,1094495670428688586),(1037,120409073991837),(1039,36574286196933771651383344),(1041,1026937277300465809),(1042,129207784661197),(1044,7490080713748104462364),(1045,71635164107590728847581198),(1046,118761685475478),(1047,102815746203675),(1049,11806425149669892284448),(1050,981870488190722141),(1051,824257699802054806),(1052,1035945575932575759),(1053,1058442131310518414),(1055,19647258394216945615552526),(1056,117659958239255),(1058,102816283861146),(1059,1058449279075868826),(1060,3514721),(1062,29319845686888028321480733),(1064,3449143),(1065,1292586425543950368),(1067,33853022344527157685223464),(1068,1040449725382910154),(1071,3383607),(1072,36574286084320138514333728),(1073,11843201539279130247199),(1074,19647073926779507122053142),(1075,195611453197918226425913270294),(1077,15705260218),(1078,3383639),(1080,2547999),(1081,26599578134329822517215302),(1082,7600878300365559554063),(1083,1040432131183337622),(1084,125359158419656),(1085,8671005645374336917646),(1086,117659958714422),(1088,14315123807345938333762),(1089,16309330098),(1091,945838393240854617),(1092,1062978718233223343),(1093,932341340804694166),(1094,1094504467595583658),(1095,19647258394225192422604814),(1096,3383631),(1099,1094503917571162290),(1100,2941271),(1102,29319661219450040407744537),(1103,1044962120432017583),(1104,1040432130981970062),(1105,120410617389210),(1106,8929061886975671803965),(1107,13208413754460270542886),(1108,19647110820264355939139598),(1109,15369650290),(1110,14508844000472858901004302),(1111,3481969),(1112,1089985472926007438),(1114,8486484158686758821927),(1115,103366643761203),(1116,1544801199621603384),(1117,113808983597127),(1119,466999),(1122,127558851551271),(1123,13872496542212319518776),(1124,6862832853051513225232),(1125,13872496542762679066649),(1126,23878056036510077672480790),(1127,19647258394225192691040270),(1128,4362543159),(1129,12617998506),(1130,990912328639144095),(1132,13872496542762075086873),(1133,1062978719844098255),(1134,87421509361679),(1135,13208332681418425950255),(1136,31435871654542306642878486),(1138,1058466322848465038),(1141,111225640025575111036100625),(1142,13872496541113814548536),(1143,1058448728581857422),(1144,927808048926761015),(1145,1058470172078719165),(1146,1026941125658230984),(1147,120410953302203),(1148,127000640020519),(1149,10551803340134145040398),(1150,19647258430258388293386262),(1151,120960977617083),(1152,842269349196808334),(1153,1058448728514699406),(1154,87421577265242),(1155,1058466323049865370),(1156,1693481561116835896),(1159,120960977658043),(1160,10551893420373096783894),(1161,1035946125889749142),(1162,972895730905194646),(1163,1094495120404332698),(1164,3449191),(1165,1044962121573064870),(1166,8412710711340798935190),(1167,8412710711340798976150),(1168,120410617782426),(1169,120410952949902),(1172,1693488158186733624),(1173,1035928531555958934),(1174,1094503917235355818),(1175,1508759207657734176),(1176,981870487184056384),(1179,1035858154019414040),(1181,34156139369260889183739936),(1182,1094495120471548054),(1183,129207314784410),(1184,1094498968963555482),(1185,1058466322915647686),(1186,12986944727638752886809),(1187,34155069322960886986653713),(1188,13577312604388730609711),(1191,102815075917981),(1192,10551929440923711389721),(1194,1094503916161851570),(1195,127007620407462),(1196,16926990841650492131688462),(1197,986391685037965471),(1198,8670992143371883397274),(1199,34155733486843123370377230),(1200,29319698144468883111936022),(1201,1072087206259336866963938205728),(1202,8670996659617572446408),(1204,29319698112917294823981070),(1205,10551803340134145040406),(1206,1040449725517127830),(1207,1094490172064940138),(1209,102816619479190),(1211,1099011914909311159),(1212,986376289995956366),(1213,29319698112943136233275424),(1214,12214255646),(1215,12654903332112488210463),(1218,29319698112917294823981078),(1219,13577312604388730871887),(1220,16241279009),(1223,34155991763778153507848224),(1224,10551785325185745502233),(1225,8671005662968670707854),(1226,1094498968963571890),(1229,981886980864598043),(1232,87421510402081),(1233,34156139369260888311283782),(1234,71946493676246668789299004826024402958),(1235,29319845686895725909377038),(1236,11437373169657520209951),(1238,111225344855148633803726895),(1239,10551929453568162258970),(1240,1089970077414260850),(1241,289712427268365160154757873716),(1242,13208413754460270772294),(1243,542278793642921171429886263318),(1244,14630256699),(1245,128657491869774),(1246,1094495670428696791),(1247,87971601694743),(1250,34155991687204313848217632),(1252,14631256128),(1254,827042477460455760500823244872),(1255,986391685037818015),(1256,127558852821031),(1257,130305953980587),(1258,2744641),(1260,981897974974726225),(1261,1058470170803519662),(1264,91281500151093737711550502),(1265,133605830860978),(1266,927808049665204302),(1267,3813882065134531181969828853543102339344777250),(1268,279803768724178326555694850080),(1269,133605160050871),(1270,8670987648019868377263),(1271,127008761258150),(1272,1103511116020621519),(1273,127008090284239),(1274,121508585685146),(1275,1062970472500002995),(1276,129207382008015),(1277,123314123386407213708361757),(1278,123616834470152191827386402),(1279,10551929453568162258958),(1281,133605361270971),(1283,133603213525146),(1284,36574175471422335722389542),(1285,34156139369260888915304480),(1286,12987052816778589241376),(1287,129207314800733),(1289,1040428282691272873),(1291,1026941125658214554),(1292,69823878784448976383066262),(1293,571996609764109550677863374870),(1294,8966144560948835467414),(1295,113647623771502378138214455),(1296,1040432681274695830),(1298,1040451924875927702),(1299,1058456975590146147),(1300,118210050654367),(1301,601708682971479263127449272524),(1302,8523413693780991590574),(1303,1058470171944542378),(1304,1058448728111824942),(1306,8523422703179806228630),(1307,1040450275608436886),(1309,120410684514446),(1310,120410080534685),(1312,1035927976296177703),(1314,108202698242195238399959087),(1315,87421510402063),(1316,113643491624268673533354039),(1317,74051170959814380025741344),(1318,15705260144),(1322,26296202859679909463449614),(1323,12322934001327489499150),(1325,279805884750272098667825020966),(1326,927828388952268815),(1327,986391134678106271),(1328,810742502202261534),(1329,15772459210),(1330,98967590600768),(1331,36574286124867380446691360),(1332,1040455773099507878),(1333,1094503917571063974),(1334,837755296960430113),(1335,1094503917638443174),(1337,101716571013289),(1338,13208332681419566997542),(1339,12550774954),(1341,129207784300717),(1342,927841584031473721),(1343,10469711900),(1344,119853277724761),(1345,981886983817895994),(1346,85768417058849),(1347,118208238706845),(1348,1094501167718318230),(1349,986391685037899935),(1352,990912328102273183),(1353,1058470170803527855),(1354,1040457423172321486),(1356,120410080772283),(1357,6715425585332478287929),(1358,711635268088307742),(1359,12987016787981905813536),(1360,13577348635934797389872),(1363,86867928686625),(1365,86871888371745),(1366,1094503917571219657),(1367,8670996655768945770638),(1368,599234011744941140361359196274),(1369,7600761199081552486428),(1370,1491001),(1372,133602945056927),(1373,127008760987814),(1374,133605830836375),(1378,1053968764226060393),(1379,98967590600824),(1380,129205234262191),(1381,86871888494625),(1384,1099011914909573335),(1385,8296213649545309759541139105619982),(1386,120410080764061),(1387,102816619511959),(1388,12483190848),(1391,1040432681274720431),(1393,1026919682966642856),(1394,102816485359770),(1396,103366643802285),(1397,8486430115490425069607),(1399,15704998003),(1400,8485749997727039873047),(1401,963869287847886937),(1402,1035927977906790439),(1403,846779545021571226),(1404,1053944579467083944),(1405,1058466321506099357),(1408,128656686399566),(1409,127008761110703),(1410,13872987473606244515896),(1412,15704998008),(1413,128655343992862),(1414,15705260152),(1415,128658297274470),(1416,128655344189494),(1417,7600896314764337471503),(1418,133053390503966),(1423,14631256088),(1425,128653464518689),(1426,98967590600816),(1429,102261091672122),(1430,1035894442332856384),(1431,1585380325042389024),(1432,85769423953953),(1434,8670987648569691291822),(1435,15704998000),(1436,128658297012326),(1437,8966158069548157657238),(1438,1040449725315760209),(1439,8929151952371149709393),(1440,279803768576604378913216659487),(1441,119860593377358),(1442,702640713217220636),(1443,1099011915513651410),(1444,1884256),(1446,102264246001680),(1447,133053390389264),(1448,73148683047312037197529166),(1449,12483190808),(1451,15704997912),(1452,119859250855952),(1453,117660227149882),(1454,16241868896),(1456,1058466322848464911),(1457,12483190896),(1458,16241868912),(1459,14362214489),(1460,12483231859),(1464,15704997984),(1465,15704342561),(1466,13208765039629923311714),(1467,299615645461891771488432029721),(1468,10603995169),(1469,113257818472505),(1470,10588822942266880737311),(1472,113262180851790),(1474,1035946124346056878),(1475,116010759012502),(1477,16242131008),(1478,2398346975798534291481),(1479,127008962429102),(1480,10604478497),(1481,1089933789570408527),(1482,16926990787607296603275286),(1483,102816686727334),(1484,927828391167139870),(1486,11806425149670160793647),(1488,48934106431513),(1489,1441251940679155744),(1491,1094503364862263450),(1492,12482723873),(1495,96722736381154319414001696),(1498,8080601748624641482903),(1499,102816686727318),(1501,100061397123095),(1502,34154552728566677006180377),(1503,34155991687204313848209440),(1504,113261912113209),(1506,96722736381093845670412320),(1507,710614156725252678529719926816),(1508,279798327561762288056119066655),(1510,12987016787981905428497),(1511,282280554353321082217820389410),(1512,12987016787981637378080),(1513,1058466322714157231),(1515,86444911428887246354432014),(1516,108207346902780901425987648),(1518,11142342363015744405542),(1519,113648067038308898031018039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be41d1895f0e0d 0x13e3808065143a 0x1be43f483850f9d 0x2c40468a1c8163) (w 0x127420084090e06 0x1c2c02782110d82 0x941af83d705be 0x1c0400b80430172)) (q (w 0xf4c37e83d9005a 0x5e05c87d106be 0xb7c37e8aab0fd5 0xf4c1eb86f707b2) (w 0x5c016835f120e 0x77c37e404f8866 0x165428680b187b2 0x23ec2f587af05be))) (q (q (w 0x1bdc1148b910db6 0x108c1c38669005a 0x165405841058c8e 0x204c5c888fb0f5e) (w 0xd7c05e86db020a 0x10cc323804f0136 0x13e00b8669005a 0x50c446846d14c9)) (q (w 0x29a4028820d035e 0x1edc4838b47093a 0x13c381840906be 0x2872027c017070e) (w 0x10244ca80650f6e 0x2c602786f90e02 0x24f448982d70b51 0x1be41ac870100c6)))) (q (q (q (w 0x299a058c0b1009e 0x2ad437e83b316f2 0x189424d849f0e16 0xf4c1ec80650ef6) (w 0x1be41ac80b1143a 0x5e3808017009e 0x13e22f882b08c9 0x2c61ba8aad0545)) (q (w 0x41604981f30051 0xe8c1c441af91de 0x1e04506875c83bf 0x16c008420d8e7e) (w 0x8465bb862e80b7 0x108420d89770021 0x4a40968af886eb 0x10ce0e2898e870b))) (q (q (w 0xf5a186c3610619 0xbbc56b825b00ce 0x1f1c2f780290022 0xd8605e84b684b7) (w 0x4c4479855f0819 0x298c1ea81130416 0xbbc12d836102f6 0x2f42f780290022)) (q (w 0x92105c5ef0022 0x4cc2d081cf0a6e 0x255c1fc8b4f113e 0x2d94195882305b2) (w 0x27cc15a852d1286 0x9fc16b802b005a 0xf641f3887916ba 0x175c39782ef0a1a))))) (q (q (q (q (w 0x96e10580290022 0x7c41af89550125 0xac21f42d984b6 0x82c0f8887706c3) (w 0x4940958836886f 0x7c416c843702fe 0x118a0bfc25b0416 0xbbc409849b09a6)) (q (w 0x5fc0f8809306be 0x24c204820b06c2 0x82c1b0425b83e2 0x24c12d892c8417) (w 0x143212dc17f03e2 0x441778463099a 0x5fe0bf825b0052 0x82c20480651579))) (q (q (w 0x16e0bf801100b6 0x82e0338063120d 0x24a02dc05b02fe 0x96e014817f83e2) (w 0x130c327405b80b6 0xd86193864a85b3 0x194221bc133003d 0xac0a6446d950a)) (q (w 0xa9401680c2829b 0x125c26483d28187 0x17f224bc3b706be 0x130c32284b78996) (w 0x193c1db806d0932 0x130c32244c9892e 0x193c264849d03e6 0x143c32f44c9892e)))) (q (q (q (w 0x134e0e789c4899b 0x14de32d85f9168a 0xd86195833506c1 0x5be16e816f0895) (w 0x2a2216ec5d90489 0x126c4b784cb0f8e 0x1862225c35d03e6 0x2a240468b910a7e)) (q (w 0x132e32b865f0c96 0x1abc0348a1d05b1 0x1914265802312de 0xd7401586430896) (w 0x102c226865b0caa 0x5840a642d98992 0xe8c16c8012829b 0x14da225c6510cbe))) (q (q (w 0x192c02480471722 0x193409b82ab0c82 0x194401582d90c86 0x26d421484230c8e) (w 0x112c25a85dd0f4e 0x100432f84230876 0x102416e42d98992 0x132416c865705bb)) (q (w 0xd8400f847a85b3 0x26d421482a50266 0x17742f187a7115e 0x197c21d8a7f096a) (w 0x191c32884c90802 0x10dc3f142d985b2 0x11b432343618516 0xb7616e84c8886f)))))) (q (q (q (q (q (w 0x143c16e82d90cad 0x13dc1cc42d98cbe 0xb6432d42dd86ba 0x197425e864485b3) (w 0x116c4b9444b85b2 0x11665db8459016e 0x1162069c0d31065 0x1166225808b0caa)) (q (w 0xfec164833b07c9 0x212446384b507fe 0x12ec2ab855b0f8a 0x10dc19dc1c50516) (w 0x192432986510cb6 0x29fc16c865d0cbe 0x116e32384590d72 0x157414581cf0cb5))) (q (q (w 0x17e455983ff0b42 0x11b653f80430092 0x191405d833301d9 0x19740088029097a) (w 0x194421b846d05b2 0x190432384590d72 0x7ac325433388b6 0x21241ff8bd10656)) (q (w 0xa45d7855b0ca2 0x29fc16c844b0022 0x197c28786470cb6 0x194c19d865a886f) (w 0xb6432e865f0c92 0x133419dc65114fe 0x10de32384370c82 0x13445e8882907a9)))) (q (q (q (w 0x26c2ad88471092 0x12ec25c80dd175e 0x112c5e380110052 0xcec32086510cb6) (w 0x29fc32f82d90cba 0xb4199863f0c8e 0x2e4432f850f086e 0x1f431e42d98666)) (q (w 0x18bc26f87648667 0x16141a6433b8d96 0x241c008434d8a2e 0x27e439944378052) (w 0xfec225cbd107b2 0x20cc2ad80291092 0x1c24121810d0d76 0x116631d87890766))) (q (q (w 0x1e3222dc07d1221 0x11663b1801108b2 0x11b615583a30719 0xf4c16f83d9134d) (w 0x15dc1e844c987ae 0x17a43d782df0b2a 0xf46264809b01ba 0x1e32265c0611149)) (q (w 0x211c37844cd8f46 0xdac22184e089ef 0x174c13882730f8a 0x2ebc262865d0aae) (w 0x132c123817d1036 0x441dd87090486 0x1dcc34e878d0c76 0x26243c4844d08b2))))) (q (q (q (q (w 0xbfe17f851c86d7 0x1222221c23d0445 0x37433f43a98752 0x122622c802d0092) (w 0x22c2262c5ad07fd 0xcac19a87330912 0x1d8c32e8155109a 0x1c7c34e83d907de)) (q (w 0x1c243c482470ee6 0x11c45844898022 0x13f403a80c88a1f 0x9544fd83b30326) (w 0x142c424847f17a2 0x169c1f085550ab6 0x1974452884d0512 0x1e243b9871f00c2))) (q (q (w 0x1e3422681f50e12 0x2e4c03ac763048e 0x1e2422c850f0e66 0xb0c3a240c9848e) (w 0x1d8c1a3834f0476 0x208c40986d706d6 0xcac03a873300b6 0x443c684890192)) (q (w 0x1c243ba87730e3e 0x75c4d8802903ea 0x124433f40758376 0x1ccc255894706f2) (w 0x4424482ef09b6 0x1854014846305be 0x6540ce81d1033e 0x1e2422c80750256)))) (q (q (q (w 0x1f145ef40758376 0x1b5c2ab846709b6 0x1a3c14485a70502 0x49c22c836b00c2) (w 0x1e343848763024a 0x1e243b1833f0f12 0x74c30a81650376 0x6ec244824708b2)) (q (w 0x37a03ac02900ea 0xb40d981d90fb6 0xa40d7817d00aa 0xa412684f68193) (w 0x4ae134809b08b2 0x26c2054c0190151 0x64e22c81d103a6 0xaa0cac20910ed))) (q (q (w 0x4173419f828e 0x159c2b982b1139a 0xf8c234888107da 0xffc1fe847f0756) (w 0x156c44888af1092 0x6be19a85530ab2 0x209455887c31229 0xbbc3ba8a25081a)) (q (w 0x4410580290022 0x4e40d787330052 0x132c030865d0f1a 0x11344c487730e3e) (w 0x1c2400883bb0052 0x1b448341f5870e 0x1322104c0110052 0x824399833500da))))))) (q (q (q (q (q (q (w 0x23bc05e802d00aa 0xa4008898903ea 0x1dfa0fac78908b2 0x16c30487330ebe) (w 0x1c7c161823b0dae 0xa064c484590ee6 0x72c5e883d916a1 0xac600880291312)) (q (w 0xac42d0855d0271 0x132c3c48281068e 0x212415841398f1a 0xa1c161855b068e) (w 0x1dcc38f81390466 0x4e63c684cb1312 0x156c424844b0395 0x1e2409c823f050e))) (q (q (w 0x2624265878d0a5a 0x1d1438480290022 0x21c064413983ea 0x1b5c59f80430cfe) (w 0x1ccc3fc806d0992 0x2f401682670412 0x1d1409c88ef02fa 0xa4008898903ea)) (q (w 0xcd43c4413988b2 0x4e413b819283eb 0x67409381d68327 0x224400d8888824f) (w 0xb42d384cd08ce 0x49c4d889030e12 0x6ec014898908b2 0x7d40c9819d04d2)))) (q (q (q (w 0x15200dc7890272 0x6c39980bd0412 0x6e22c80290022 0x116400d80bd108d) (w 0x1c2200dc0110052 0x4e40dd89890512 0x156c42484c4824f 0x7d44c4812b024e)) (q (w 0x1bc409c898900ea 0x27c03a41278036 0x197437881391312 0x2aba00dc01b00c2) (w 0x6c33f80490172 0xa400881270e66 0xffa00dc4590eea 0x162c2ca838d1176))) (q (q (w 0x1d8a03ac5110f5e 0x124534401b8036 0x4ae2c38362824f 0x744026820b1371) (w 0x78c05380e08273 0x126c39740a78df6 0x19c09c8a650426 0x22840d98a730116)) (q (w 0x2b7c20286db028e 0xbc53440e190ee 0x19c0a38331120e 0xbe43b80e100c6) (w 0x29a09ccba10df1 0x1b6c0178139112e 0x51c198807b080a 0x1894045866900ce))))) (q (q (q (q (w 0x2e2a053c02d10ee 0x4c41098b47005e 0x19c05381b702ca 0x51c38080e102f2) (w 0x1cbc0f88adf10ee 0xa4017c6a5080a 0x6a017c02f02fe 0xf7444040a794d6)) (q (w 0x253c3a640e187b6 0x1efc3178aa701de 0x19c45141398776 0x4e431680af01ce) (w 0x18bc55387bf01de 0x5fe4ca801a8273 0xc62ff80310d89 0x1d743b0843b0675))) (q (q (w 0x1b520c9c7651482 0x6a0cec6390102 0x100424581d7893a 0xb7c10b41e3868e) (w 0x25ba0fac45f08c2 0x1ac3ab8011097e 0x99a10bc0bd00d2 0x85e10b8a070412)) (q (w 0x1d1c04381d30191 0x41c4818681009a 0x1c2c3b288d5121e 0x29dc26c865f158e) (w 0x4401484611036 0x1b4503840d042e 0x234c0f686d903ce 0x9e456340c984ce)))) (q (q (q (w 0x2b1a0f3c6b704c6 0x5f435b89031202 0x79e0be81e684ef 0x268400884c90ec9) (w 0x99c026806500da 0x5a45378277005a 0x185c3c583390286 0x79c0648a1303a6)) (q (w 0x79e0be82170e6a 0x152c008421780d2 0x85c12f806b017a 0x4140f3c1e702fa) (w 0x9de503801a842f 0x1262140ca890035 0xac60f983b7096e 0x150a09cc1390c49))) (q (q (w 0x46e08c811b022e 0x1c1a173cac50f05 0x223400d433197b2 0xcee54e86808673) (w 0x6a1acc3590035 0x12a400d41e983d2 0xdae24c801a86c7 0x6a1bcc49b0035)) (q (w 0x7cc00d43ed8812 0xff623e840e83e7 0x6a202c4950035 0xd4c00d40238046) (w 0xd7e1af801a86a7 0x6a1aec35d0035 0x7c400d41ef83de 0x102648b801a83e3)))))) (q (q (q (q (q (w 0x6a206c47d0819 0x25bc00d440f9282 0xd461a8801a8897 0x6a22cc5e10035) (w 0x27ac00d44638f1e 0x1226501801a88ff 0x6a245c6a90035 0x17f400d44918f36)) (q (w 0x12663ef801a892b 0x6a24dcad10035 0x278c00d449d92ee 0x12ae49e801a8953) (w 0x6a16ac2d50035 0xe4c00d44b7943a 0x1096212801a8727 0x6a262cb3b0035))) (q (q (w 0x11f45ae44cb968e 0x1366315801a899b 0x14b227bc47d1629 0xedc00d44fd88fa) (w 0x142e40c801a876f 0x6a287ca2b0035 0x2e9c00d451d8b7a 0xc1623e83048a5b)) (q (w 0x6a29bca6f0035 0x65c00d45438bde 0x83e107801a832f 0xa2008c47d0021) (w 0x220c00d402988fa 0x15564de801a8a97 0x1822afc47d0e09 0xb1c00d406188fa)))) (q (q (q (w 0xbde17b801a858f 0x6a2b3c47d0bad 0xb7400d45738f6e 0x2c6058801a85bb) (w 0x6a00bc0170035 0x11f421b41ff83fe 0x15de305801a886f 0x6a24bc4970035)) (q (w 0x11f410445859572 0x11f62e6801a8413 0x1ff200dc2b10035 0x1ffa158c2e10476) (w 0x1fc437741898312 0x169e268890e8b0f 0xdfc068821500f1 0x12541ae839500de))) (q (q (w 0x1be0468a2903e6 0x7fc42385a70021 0x28d203cc0b7020a 0xe8c3ab40d18172) (w 0xcf420142158e92 0x100e19a897a86ff 0x1b0455a89e91789 0x21e416b86d50d8a)) (q (w 0x168400880290aba 0x1b2c1cd83d907f6 0x190c36580150d9e 0x1f0c0d786c48b4f) (w 0x2f4c5d786d50d96 0x4401484bb0972 0xe1c36786c30d9a 0x1e433280f30db2))))) (q (q (q (q (w 0x3ce36083210c86 0x1b5436081c51745 0xe6c1fd85a10aba 0x1b22079c0f3004a) (w 0x190c07983df121e 0x1b2c32180150b4e 0x110412a40158abe 0xa2423d847904e6)) (q (w 0x5600a83b481e7 0xde21dac0f912f9 0xed4365444180d2 0x29b436d43b58c42) (w 0x16a608681388b4f 0x138e10f81fb09c5 0x15e61108579043d 0x4022d6c3ef0021))) (q (q (w 0xbd437e4101821a 0x16b4080c1390202 0xf6417986fc821b 0xbce21d84de8273) (w 0x1fd4200849f0935 0x143c15286d1136a 0x38a17ac6cf08c6 0x1b5417a80b1156a)) (q (w 0x1e9c36783e707d6 0xfec2cc87c50b2a 0x38e36c83b507b2 0x5fc1db8065096d) (w 0x1a821dbc6cf05eb 0x17ac01688750306 0xba417686c5041e 0xa94169837d0546)))) (q (q (q (w 0x19941cc84ab06f2 0x109405c806300d2 0x142c1e982df0136 0x83e1ac86cf076a) (w 0xca2169c6cf10f2 0x24741cd86cb01c6 0xd6410782d30532 0xfbc32140e38d9e)) (q (w 0x190c078897c85d3 0x2f442d084e707de 0xed41cd86c50d96 0xa6448e807b0c42) (w 0x1b3c1ac820f05a6 0x38e36a80e30d7e 0x12dc03d808d17ad 0xfec2d084e7079a))) (q (q (w 0xe6c1da86cf0d96 0x3c6016820f07b2 0x26c06e80b90cc9 0x80c01680f10812) (w 0xfec2d084e70d06 0xe6c1da86cf0d96 0x38e071820f07b2 0xd642dd820b0815)) (q (w 0x3c607184ab076e 0x80e07180630955 0xf401b84e90759 0xc6418f83fb065a) (w 0x144c3d7857f0b2a 0x1afc4b582e88417 0x82c48886a103fe 0xed436186850d9a)))))))) (q (q (q (q (q (q (q (w 0x1ec152820f07b2 0xb7c07884630d8a 0x102404686650c42 0x1b2c07184ab0406) (w 0x102c15b887881e3 0x1b3c0718463076e 0x2104071c0f1041e 0xa43e1801081e3)) (q (w 0x56c0fe82748407 0x20cc0a584330322 0x16842ae8335135a 0x1b045e8859b115e) (w 0x1b1457d86d50d42 0x12f401480110406 0x1a14366839b0abe 0x5405f86cf076a))) (q (q (w 0xbb41f4415b8d96 0x157c0148011016a 0x56c14c80150d9e 0x56e4088726802b) (w 0x58a101c5c11441 0x1940674127824e 0xff40be80550762 0x58e01280b7024e)) (q (w 0x234c28d84cf07e9 0x58c0a1802902fa 0x4e43834163804a 0x8ec14341398dee) (w 0x1ba2107c5a30417 0x106c46d427586ea 0xaac5044299883e 0x1de45798a9b026e)))) (q (q (q (w 0x14ec24c86cf0ed2 0x108414e849b093a 0x4bc0948a65083a 0x106c1fa8025025a) (w 0xa7614c872b083e 0x1da4155889d0c65 0x106c1fa8219171e 0x1cac19a8a65083e)) (q (w 0x14ec3b8875b0532 0xb4e094812f025a 0x1eea174c02d0991 0x107c20d83f50116) (w 0xaec2c185f0865b 0x1a54208836d14c2 0x4bc0948a650e2e 0x1da4155832d025a))) (q (q (w 0x107c20d83f5004a 0x4b429d82990e56 0x1b3c54a8129025e 0xfd401281c505a6) (w 0x4a4532841f0836 0x1cac19a812d025e 0xb4e3b8875b0532 0xb402087c90ced)) (q (w 0xfd401281c503ea 0x4a4532841f0836 0x1cac19a812d025e 0xca0fac75b0532) (w 0xa6621d87ff09e6 0x11843bc8a9b02e2 0x1b3c5c78769026e 0x71414e82d303ea))))) (q (q (q (q (w 0x107c20d83f5004a 0x4b4097812914ca 0xd7c45541f58ee2 0xdb20fac1f50ace) (w 0x95c12e80ef15ee 0x4dc3bc846108aa 0x7640128769038a 0x152c1fa86cf171e)) (q (w 0x7d400886e904ea 0x4a4532841f0836 0x7d63b8812d025e 0x1cac01280bb1115) (w 0x165c03d81370cee 0x21b4110821f1352 0x12d42f385dd0a92 0x1de454d8af30876))) (q (q (w 0x4bc096853b14ca 0x1dc43b486cf0252 0x1b8424d809303b2 0x22ac1a38129025a) (w 0x106c2108029093a 0x9d609781f5070a 0x47c42f89d109c5 0x218416185530242)) (q (w 0x9f432a81070416 0x1a5420e841104d2 0x1db4260875b0e2e 0x1b3c45583470a76) (w 0x299454d877904ea 0x4bc5798385093a 0x1b8421080290936 0x4a4096841b03ea)))) (q (q (q (w 0x136c1e58494823f 0xa41c288ab023e 0x108409781f50dc2 0x22e41c5411f883e) (w 0x4a64bf838a8243 0xa8a096c16b0cd1 0x47c48f412f823e 0x7d608f887882d7)) (q (w 0x1a0a098c11f0261 0x47c1684275823e 0xa7608f88f484fb 0x2862151c11f142d) (w 0x47c48e42c3823e 0xb4e08f84b685a3 0x2b8a196c11f0bf5 0x47c411436d823e))) (q (q (w 0xdf608f896486eb 0x2aba0a8c11f02a1 0x47c0584385823e 0xeb608f87c28163) (w 0xbd2068c11f01a1 0x204221411f823e 0x25c3ea809885eb 0x21c28443b185fa)) (q (w 0xe9431343b78e1e 0xf360ef870e8797 0x4ba1f4c4d706f1 0x1ec10043fd93de) (w 0x10e4494416b82d6 0x106e11c86268823 0x19ac20ec0ff0e25 0xa140778269139e)))))) (q (q (q (q (q (w 0x1c7437a81c51066 0x1c3426283cc883f 0xa44147828d0f2e 0x1ec38987210e3a) (w 0x217c448886d0442 0x154c20f43cd83b2 0x1c8437a823b079a 0x1c8220fc0930052)) (q (w 0x10b42da85490fc6 0xa3420f8719026e 0x24c0ec86f50526 0x107e25f8711089a) (w 0x1086149828d11bd 0x1c32221c8b70fc5 0xe14386445593e6 0x22440d48797005a))) (q (q (w 0x3bc14585530fc2 0x2a2c4e780bb02e2 0x11860e2828f051a 0x27cc42c839b0f71) (w 0x1084386871905de 0x1e9c42482db076e 0x154c2ad889110da 0x1184335841d0516)) (q (w 0xa3c14680110e26 0x1c8411d871d038a 0xb6c22a83b688c3 0x21b4448828f051a) (w 0x11563d384210e32 0x87401689230a11 0x297c0b88bdd0352 0x7641cd84550cd6)))) (q (q (q (w 0xa44149848d0966 0x1f8411d871d038a 0x1c3210ec5d110da 0x3bc18f81030412) (w 0x2ec07680e7005a 0x1236008828f051a 0x1c341cd89091235 0x19ac16d83b708aa)) (q (w 0x884099807b091a 0x1c6410e84830fc6 0x21b43d387c50842 0x154c2ab885f1122) (w 0x118413482850022 0xa3c14687210476 0x1c6c37a871d038a 0x110a10ec6a7083e))) (q (q (w 0x2e743ff826902e2 0x16d42ae84f30a92 0xa4c1468137136a 0x115611d871d038a) (w 0x138421c8205103d 0x1c5409981350a6e 0x17209ac71d0d16 0x14dc2d8815d02c2)) (q (w 0xcac02984390c0a 0xb4457847908ee 0x86422181ab0a8a 0x3bc1f6871d038a) (w 0x115438c833908ce 0x7045e7415d8d4e 0x1f8442885c5043e 0x14ac09a815d0a62))))) (q (q (q (q (w 0x61c19c817508ce 0xc345871502e2 0x8ec38e81c5048e 0x1a9c38d84550e32) (w 0x254313400384d2 0xdac24f84b3012b 0xfb4111821f03b2 0x1c4a09ac8510f8a)) (q (w 0x10e423d84b507ee 0x171409a81330a6e 0x1c7429887e10f8a 0x76404a822082bb) (w 0x12c425a849f06d6 0x2561f687c510a2 0xcac029805d0c09 0x5a404a85c708f6))) (q (q (w 0x14dc55d843902de 0x69c0d48133005a 0x1c740e2800302ba 0x115438c83ed0476) (w 0x3bc38d86a70e42 0x14dc21c80948007 0xa142ab81350266 0x8ec38e81c50006)) (q (w 0x1a9c39084550e32 0xf341b540038e36 0xfb439084b1093e 0xce426a836a80a7) (w 0x2f7410f817103b2 0x14c21c85370266 0x155c3f0885f0f8a 0xfb4001828b0aa6)))) (q (q (q (w 0x1c8411d84550e32 0x1c6c38e86f5038a 0xe10e86a7083e 0x1c42029c3a90c4d) (w 0x1e5c38940958986 0x5762d98581026b 0x47c1f687190842 0x1a9c147828d012a)) (q (w 0x111438d86dd0e3a 0xc36e84bd0006 0x5a625e86dc82c3 0xa34029416f8006) (w 0x15fc09a40538e1e 0x58439080530b1a 0x58638e828f051a 0x1c440d3c3ed1669))) (q (q (w 0x108438d84c30e32 0x1b74353844502de 0x201c0b0870d0006 0xa340ef41c18b1a) (w 0xfb451641df8522 0xce613f829c843b 0x1c44022835905de 0x171447584c30c0a)) (q (w 0x87438c84210f4e 0x1c6c39081df0e1e 0x864222816f0382 0xc36e871d0d4e) (w 0x77e38981610e1a 0xbbc14e82d70915 0x130c388821d86b2 0x5bc0e0871b076e))))))) (q (q (q (q (q (q (w 0x1c340ef866b088a 0xe00186dd02c2 0xd64177848b0539 0x20b204ac6dd012a) (w 0xc04a81ff00c6 0x114420582f6812b 0x112a04ac09502c3 0x7fc0f9816f80d6)) (q (w 0x1c820e0c44d0006 0x1a41bc849f0fce 0x1c7438c8293051a 0x241c1ae80950736) (w 0x1b74261871106ba 0x14a04ac1610382 0xa3439089b51132 0x25438c871d0526))) (q (q (w 0x441778a92812b 0x10340b480030052 0x5744da4095812a 0xa4c147828d0e42) (w 0x254386871d0e32 0xcd4083892e812b 0xfbc38986490f2e 0x576147828d07b2)) (q (w 0x10742c7841b0361 0x1bd433583b7010e 0x2540d0870f02c6 0x27545d741618006) (w 0x1c84389823b0f2e 0x1e433586f5083a 0x1c74147828d02c2 0x12f436e802902fa)))) (q (q (q (w 0xe0c4fc41618006 0x58438682ef1112 0xa400886dd02fa 0x4c20b0c003097a) (w 0x5f41c985c9037e 0xa3409a416987da 0xd7c4834135851e 0x4d438681b18ae6)) (q (w 0x47c029858d0afe 0x1b7426187210e22 0xc38e83ed02d2 0xc08284508007) (w 0x47a001c09502c2 0xf2c439405387da 0xa44147828d066a 0x4d602d870c812b))) (q (q (w 0x1c4c00186c3012a 0x11fa04ac71d0e1e 0xf4c05c866b09de 0x165419a86f502ba) (w 0xa3c38987971122 0xc361871d051a 0x13620aec09506b2 0xcac0b5416187da)) (q (w 0x16541fd416b87b2 0x37423f87af0736 0x3fc0b581eb005a 0xf6404d80b90cd6) (w 0x1b0c37a8813120e 0x2541ac87130006 0x1c34163815d0e1a 0xc361809502ba))))) (q (q (q (q (w 0xc2a186c2812b 0x57426186dc82bb 0x25ea04ac0950e22 0xa3439083370766) (w 0x18140778627051e 0x24405580e70222 0x1b0c09a80030d86 0x16c36140ab8006)) (q (w 0xb44bc40e78006 0x15fc088831f0022 0xe2419b858d0c0a 0xa44147828d10e6) (w 0x1c3404a80ab0e1e 0x2ac38783cb01ce 0x17e088805e8157 0x1c72055c0ab0e25))) (q (q (w 0xa3402d870d0806 0x1b0c37a8107051e 0x1b72073c3cb0006 0x1b0c04a84bd03da) (w 0x9e409841358006 0x1b7405d895b15ca 0x57c04a84bd0022 0x24409a822d0462)) (q (w 0x2ac32480e70e1e 0x2ae38980030d86 0x1b741808bb50d4d 0x16c25e80110e1a) (w 0x3fc147828d00f6 0x1b0c37a80ab0cd6 0x39e04a87130006 0x119c38e87d90e41)))) (q (q (q (w 0xa4149828d07ea 0xc361805b0e1a 0x4d604a84bd0dba 0x57611781c50e39) (w 0x1a9c02082db0b06 0xa3402d870d026a 0x2ac33580ff051e 0x1c4c00186c30dea)) (q (w 0x39c04a8719081a 0x27cc13a885881cf 0xa2c0b680de826b 0x1c720b5c55d09ce) (w 0x5b6147828d0f2e 0x15742f5882f0511 0x6cc2c1802d0376 0x51c0be816d0fde))) (q (q (w 0x19ac07f828f051a 0x1c3438986f50156 0x1b74073802900b6 0xc3618095097a) (w 0x160c03d815c812b 0x1a9c16d83010082 0x3fc02d870d012a 0xa3438980ab0cd6)) (q (w 0xc36186f5051e 0x25605e87f88007 0x10ec3af84810bbd 0x13a409540ab866a) (w 0xdc05280dc81cf 0x5762b886ee8257 0x6ec3e58233172d 0x5f43f781b3005a)))))) (q (q (q (q (q (w 0x5b60a381a1005e 0x25600880950051 0x25604a802b0999 0x1ec2ae801f0405) (w 0x25a44c285a1005a 0x51c0d0802f17a2 0x1334595801f866a 0x2540b68b8102ba)) (q (w 0x25602d84bd0052 0xcd40e283e101e5 0x13345b18645053e 0x1a1c5b484b900c2) (w 0x154c00184bd0dce 0x37428987af115e 0x35c56c8b811626 0x254012805b097a))) (q (q (w 0x214421e84b0812b 0x8e443340f38f8a 0x23c161415d81ee 0x15320b6c41306b6) (w 0x3de07b845b0f62 0x299c1fd84831005 0x6ce11e807d01f2 0x291a0dfc53f16a5)) (q (w 0xb420e0c0110172 0x4428683eb06b6 0x80e1e482d083bf 0xe6444382a50805) (w 0x2d8c5b48b8106b6 0xb7c0308b91099a 0xbbc00881c103be 0x706014801103be)))) (q (q (q (w 0x243a0efc31315d5 0xa400882ed0406 0x440e088f70382 0x243c26887c68383) (w 0x6ca13ac1c10022 0x2d4c1ec84cd0766 0x2341e9855f0cce 0x2da41ad8063011e)) (q (w 0x70413a84bd0022 0x44235813a8367 0x274c47b413b8052 0x9a40898a7c8383) (w 0x9d60d98171119e 0x20fc09986ab0d89 0x98c134888f0142 0x8cc0d981c504ea))) (q (q (w 0x1adc09840a18dee 0x9d60be89031202 0x28633680a10e61 0x1322146c7870e0d) (w 0x44146833506b6 0xe1401280a10366 0x2f401482750022 0x13e414540a18022)) (q (w 0x37c03d8202851b 0x13d42788341060a 0xa6c0be81b30a6a 0xa3e0088029127e) (w 0x4cc4f7802b08ad 0x71433e828f035a 0xa6c49f812f08ba 0x940d981710022))))) (q (q (q (q (w 0xa3e050802902fa 0x1c2c37b80fd1681 0xb7c1c286690e0e 0x3f4147828c81fb) (w 0x5c40be80250022 0x23dc01481b30142 0x441c281c10022 0xacc14040a18052)) (q (w 0x1c1a07ec35d0732 0x1f0453341c182ba 0xa3e1778408851b 0xc42092c1250455) (w 0x27fc11283810032 0xc2738549135e 0xa4640189448457 0xa4e08787cd1799))) (q (q (w 0xc1ee83db1365 0x14dc208836a8537 0x764099809307da 0x21443e282210446) (w 0x24c03482d28567 0x2c451b42c38bb6 0xd741ca40b1825e 0xfb41a880b10b12)) (q (w 0xe426e40b18586 0xfea161c003007e 0x128c42b42c78786 0xd8c26542d78942) (w 0x47453a869685db 0x26c13a411d822e 0xc064ff89af005a 0x1b5431c819d0521)))) (q (q (q (w 0x88443880da8523 0xf640e58760860b 0x24c0f78b368623 0x15c449543138052) (w 0x1e8404780b103de 0x7be047805b0162 0x2d8c2b880bd02d9 0x5b602d81ef0022)) (q (w 0x3dc13480a104c9 0x43402886390272 0x1d84398808d0cfa 0x10dc16f8203004a) (w 0x23dc487893f00aa 0x440b686d5017a 0x146008835b0366 0x2861ae844d0895))) (q (q (w 0x115c0e040f780a2 0x19f402a8639004a 0xa0403d808d00c6 0x75c1f680f70e62) (w 0x5b436a805106ba 0x18e403e815c80a3 0x440f9805081ef 0x15cc0494051949a)) (q (w 0x18c0d0892a821b 0x3ec398413980d2 0x20ec2ea861305de 0x1ebc47d802d036a) (w 0x4c414a81790aa6 0x8c4119821302be 0x9207dc707045a 0x102c1bc80fb0272))))))))) (q (q (q (q (q (q (q (q (w 0x1a4031809b09b2 0x2f4377867d00d6 0x2e438387ab0cb6 0x3ee05e8b630166) (w 0x7aa09cc0bd16c5 0x102c1d68813061e 0x18c0bf84ab0502 0x39a0aec06b00d2)) (q (w 0x1cc435a8037007a 0x16543c583111026 0x14443d780930b16 0x5743a18087135e) (w 0x26c1dd869b005a 0x2e433e806b00d2 0xc09c80fb0daa 0x204c229873081cf))) (q (q (w 0xbbc14e415d8622 0x5743a1828101fa 0x1ebc2ca80930f16 0x18c04d80e701ba) (w 0x2e433e806b00d2 0x4e407d86d50efa 0x43405980b91596 0x1a605e8b6300d2)) (q (w 0xf643c5828d0ec1 0x1ae31c878b047a 0x1ac33e80f90ec1 0x19431c8379093e) (w 0x1a41e982d3011a 0x228c2c3406b86be 0x1e2c36a8707041e 0xd7c03483d307b2)))) (q (q (q (w 0x1b5403587610e86 0x2ce598876080d7 0x1ac1af80691146 0xac1f6809280d7) (w 0x1ac0f884d90ec2 0x7cc4ae81d680d7 0x1a41af83d700d6 0x2d8c035c06b020a)) (q (w 0x248416883d281cf 0x3ee036806900ca 0xf640ec84270521 0x196c3838761020e) (w 0x7b407d87431146 0x1a403680e711fe 0x1a44fa88fe81cf 0x51411840fb81ce))) (q (q (w 0x1e2c10786d50056 0xd6c3a1806701ce 0x8fc43040fd84d2 0x48c3c58b6705ae) (w 0x1cc41618103037a 0xf8c4fc85691102 0x1d8407e83d907c2 0x9a432d8b25029e)) (q (w 0x9841858ae502f6 0x943b7869b04ce 0xd6c38380e700aa 0x3ec1aa812f0582) (w 0x1ac0828069127e 0xc2c05940698006 0x250a034c0e700d2 0x2d8a059c3850186))))) (q (q (q (q (w 0x1612034c06b00d2 0x234058406b828e 0x20d459883fa8187 0x3ee3b08b6701cf) (w 0x14207ec0691015 0x40e07e86ef00d2 0x1a40458011032d 0x41e07e86ef016e)) (q (w 0x16842ae860d0e0d 0x125413480f501f6 0x41c36a801103e6 0x18e403487610206) (w 0x3d607e86ef016e 0xa6a07dc13705e9 0x12d41fd81fb0592 0x1ebc3e285950966))) (q (q (w 0x36c4c283050a22 0x14602887fa81fb 0x11a2002c0030009 0xc1f241078006) (w 0x48e0018296821b 0x15aa09cc0031101 0xc28f414f8006 0x57e00184dc82bb)) (q (w 0x279a051c0030145 0xc15741798006 0x6d6001825482f7 0x14f20dec00313f5) (w 0xc4d241c18006 0x7be001837083af 0x55a101c00315a5 0xc14f41578006)))) (q (q (q (w 0x84e001832e841f 0x19c2005c0030015 0xc15d42318006 0xa06001837e84ab) (w 0x6ba0aac00302a9 0xc07041af8006 0xe00183b081c3 0x165404b80c707f5)) (q (w 0x264428887af0a02 0x3fc11c807d171a 0x2fe05f80c0818f 0x1d2a060c08f05b9) (w 0x1e40b1428d874a 0x27fc195885282c7 0xd641e940b38166 0x4e60af81388523))) (q (q (w 0x12142594295918e 0xf740f742978476 0xfec1ff82cb000e 0x140c4248099012e) (w 0x88418280190a8e 0x7be03e80f90d5a 0xffc00380a50005 0x26406d852f07f6)) (q (w 0x3e428184f11092 0x13ec28b400380fa 0x3e404b837300ee 0xa540e0400783f6) (w 0x29400683dd0592 0x36c29783fb07fe 0x13fc28287af0b42 0x12d411181fb000e)))))) (q (q (q (q (q (w 0xc2f285471196 0xecc07c807d03de 0x1e47887348007 0x3602180490c0d) (w 0x1de36d80ff0ccd 0x892052c33507a1 0x23406840f980f6 0x7f416685b881a3)) (q (w 0x1654144828b17a2 0x65451040ff8aa6 0x7be099821e832b 0x72422381b5130d) (w 0x57c07041fb839a 0xc6418d800f058a 0x4ba007c12b0782 0xd7422040e1856e))) (q (q (w 0x1de03b86e48257 0x6dc0dc816506d9 0x6de2fb843e82cb 0x3bc2478a870201) (w 0x87e0888a868373 0x3ae024806701d5 0x2c2083c107153d 0x48c2d7429580f6)) (q (w 0x1cc03882cf05fa 0xffc1fd88d9096a 0x21242ee80970132 0x8842a3885f0a06) (w 0x8f4049802903b2 0x7640f140718766 0x1ce09b87cf044a 0x165204bc9110049)))) (q (q (q (w 0x2664a282f1019a 0xa22066c12d0df9 0x2c4b0412384da 0x93406280a8825b) (w 0xd94273895101be 0x12cc1868a670bce 0x89c1a384cb093e 0x166203fc07f0486)) (q (w 0x1ec418040a98566 0x920f1c025175e 0xc0404b422784ea 0x162c14b838a812f) (w 0x9213ac7c510a2 0x154c0ab416982d2 0x1d220abc50309e2 0x2140af42898fae))) (q (q (w 0x5960b28a20810b 0x3c2092c1d10249 0x72c39a40f1810e 0x2df44ff41d1953e) (w 0x51c0ca8164852f 0x53e1d5814e82cb 0x4a0cac0030c45 0xa6e03d80870162)) (q (w 0x8214fc08f02c9 0xa7c016808f170e 0x27cc5ad4021828e 0x3fc23d408f8736) (w 0x59401240ff866a 0xabe1f68b02853f 0x83c1e183bf0bd1 0x21ac15780251626))))) (q (q (q (q (w 0x1b9c34386e5066a 0x9215dc4c301ae 0xaec5a142c5855e 0xb1629c82c48577) (w 0xaec39286e310d6 0x2a7c0078bd08577 0x14442cc857d01b6 0x1b9419a829b0566)) (q (w 0x1a1c37986bf0832 0xaec26180110dce 0x3e5a180110ff6 0x1444105824d01b5) (w 0x8ec14d82b30aae 0x3c37187570d92 0x3e3fd80110576 0x166416342bb80b6))) (q (q (w 0x23c14d82b301fa 0x1bcc35f84190dca 0x4415d800f0dce 0x93410540fd8986) (w 0x2f1c15980db0aae 0x1d242248013042a 0x1d4c37183ed0536 0x1b2443587570476)) (q (w 0x4400782bb01fa 0x35c0db400f9392 0xea4312400f801e 0x6de0d1828a81fb) (w 0xa0c270808502d5 0x8400981b7039a 0x1684012855d028e 0x9c40628a9f041e)))) (q (q (q (w 0x191404e833504e6 0x1a1c377809500c2 0x212450640218dce 0x124c042c55b035e) (w 0xeec03086450042 0xcd437986e7089a 0x8637786df0dca 0x352042c3350109)) (q (w 0x5ec0af85a1007a 0x256062809d153e 0x8044c283af0379 0xb8c1d7814e818b) (w 0x5ec01b85e912d2 0x27f42708095018a 0xa2c1398271039a 0x18432280850416))) (q (q (w 0xeec01086bf0832 0x1a1c373844d001e 0x1b7c37283350de6 0x171407f40218dde) (w 0x8625e8020806f 0x75c16f858314ad 0x35c58981c5009e 0x13e19a86870dce)) (q (w 0x4c14d80a91419 0x14c35f8419012b 0xcd40278025055e 0x3c37986e50dde) (w 0x26ba027c02107da 0x155c288820b049a 0x3fe11d82b3018b 0x53e0108161001d))))))) (q (q (q (q (q (q (w 0x197c0afc3ef0921 0x48c01b4161813e 0x8d447e40378aa6 0x16dc28c826b03b6) (w 0xdc0fd81c9039a 0x144c3d7839d115e 0x5844d789850402 0x1a7c36c878b066a)) (q (w 0xa9c22684230eee 0x586034800e8247 0x1574451820b0c85 0xd1c04d809f049a) (w 0x2f4409489850b42 0x48c1d18161066a 0x3c1f6811f0026 0x53c08f801301e2))) (q (q (w 0x13c01083ed001e 0x4a616287608247 0xa6c15980c50025 0x4a43658515023e) (w 0x3c02781230eca 0x18a2027c02107da 0x14c00983a300fe 0x1c9c39a800f0776)) (q (w 0x10c2010c021009e 0x16c010404f8656 0x157c043827480ff 0x4c1d181cb0b32) (w 0x143417783d9026a 0x1fc5b484cd05de 0x840d8800f0042 0x1fe56c8021801e)))) (q (q (q (w 0x13cc053813313c1 0x25a42d082a504a6 0x4c1d18a0d078e 0x35c017805314ba) (w 0x1cf438586db001e 0x8437b87070dfa 0x59c053402f80fe 0x168415282510a92)) (q (w 0xe8c5068961130a 0x1b0408f829b0026 0x1cf403f83ed005e 0x1bf438586db001e) (w 0x15cc13e402f8042 0xbc177807f002e 0x103a010c00f0042 0x155a017c3ed0ae6))) (q (q (w 0x2e42029c20b0566 0xd0c191407f87de 0x123c01040a7856a 0x7443c5402181ae) (w 0x105c4c340c58396 0x840144123882a 0x4d60108b088253 0x940a7c1470305)) (q (w 0xd641e8802d1626 0x53a0b0c6df01ae 0x187c06f8025005a 0x29a420283d0829f) (w 0x51e0a38165005a 0x9402081c503ad 0x139c0a7807b028e 0x2d6c50680930b42))))) (q (q (q (q (w 0x1bbc19a81610026 0x1b9c34386df0dca 0x4d400781290042 0x26c04f8158828f) (w 0x24c1898405003e 0x30400983a31602 0x14e4189401f9606 0x3c00f80251602)) (q (w 0x51c09a81290042 0x35c247802116e2 0x30604180de803f 0x4a07fc08701fd) (w 0x1ec159414785a6 0x53e5e880b10b32 0x25420c86bf1656 0x1afc20c86ef066a))) (q (q (w 0x7c09a81290dbe 0xc141268052812b 0x24c05881d900f6 0x2c420acc0e30476) (w 0x2540ac801301fe 0x7c09a8129001e 0x7e0108b710042 0x1de03b84c11645)) (q (w 0x7e01080d7003e 0x25608b8bdd0d35 0x88a08bc05b003d 0xf6409983fb0a82) (w 0x1a8c16a82911236 0xe6c11d896d00f6 0x5664f980e306b2 0x58608b80211621)))) (q (q (q (w 0x217c23985dd1491 0x16644d4828b141a 0x24c15981d90aae 0x21c11d80ff0dde) (w 0x840ac801302c2 0x4a409a8117003e 0x1dc0108b71001e 0x502007c0d70042)) (q (w 0x188a007c00f0042 0x7e36f8335085e 0x2da437780778dd6 0x73c14940ff801e) (w 0xf9c0a880470c02 0x16c286841907b2 0x3fc59a82ef08be 0x3c008840d0dde))) (q (q (w 0x3fe01484cd097a 0x2a8423d819105fd 0x10ec11f82410506 0x18c430e8635022f) (w 0x2b62094c2430c72 0x16c00f40ff81fe 0x4d640287fd003f 0x4d435f84190329)) (q (w 0x266c34386e7017e 0x1b9400787fd0dc6 0x27642178b1e817f 0x20143fe805b0512) (w 0x4d62618753001e 0xe6c2038b75072d 0x1f1405184b50b56 0x155c03d80830f4e)))))) (q (q (q (q (q (w 0xac410588fd0aa6 0x1d4c21d81350ea2 0x20143fe802701fe 0x1a441268251001e) (w 0xac447e40838986 0x4b2051c751095e 0xaac144821513b2 0x4c051805b03f2)) (q (w 0x94412686910106 0x35c40280bf0986 0x1542041c0ff001e 0x1b7c3778005007a) (w 0x102c226828f0a42 0x1b94322809d023e 0x1024451807b05be 0x26c1dd835905a6))) (q (q (w 0x3641e3409d8d0e 0x1b94051c3a3066a 0x16c36f82ab0dde 0x1bcc04e80130dd6) (w 0x2fe00780ff0106 0xd1c11888a30c89 0xe8c52481210bce 0x1bbc21d86e5010e)) (q (w 0x4c05f86bf0832 0x3c37986eb013a 0x27604d808301fe 0x3c05fc02b1691) (w 0x1ec043814681b3 0x48635c864311fa 0x4d636c880f0c79 0x165410580571419)))) (q (q (q (w 0x1af42c7886d0aba 0x8ec2ce41478746 0x51c17786d305ce 0x167c36541518746) (w 0x4c09a815101e2 0x228c1ea8291068e 0x93406c812107de 0x274260809f04a2)) (q (w 0x3c06b809b0106 0x7c375408381fe 0x7e37986ef1692 0xebc4578849020d) (w 0x16742ac855b0756 0x27619a843b0416 0x188c59580c70005 0xe37986870dce))) (q (q (w 0x1b8a063c33f09a5 0x106437286bf0006 0xe0078083003e 0x7e3d982490609) (w 0x130c17082b10332 0x20c0078003017e 0x35e0aa865e8007 0x41e3c580a50ec9)) (q (w 0x1552090c3591225 0x2f4454f839b07b2 0x139c19980da826b 0x1e2c3b281350b42) (w 0x1b9409a86ee82a3 0x1654090807b003e 0x486071823b062e 0x1ebc06d807b1225))))) (q (q (q (q (w 0xd6407181510242 0x22fc00f4121862e 0x20c06c86f30db2 0x11b45e8877c82a3) (w 0x16540a88b490746 0x36c28887af0b16 0x3c090801301e2 0x3fc00180d90106)) (q (w 0xf641f780d68243 0x27e43b2869f0eee 0x1cd410e8013135e 0x7a06bc6f30db2) (w 0x87411d86df0316 0x3c400f415181c6 0x3fc36286df1782 0xa2c10289fc81e3))) (q (q (w 0x1bbc2b18b050416 0x1b9c34386bf0832 0x1ebc2a985110f8a 0xf640e586ca82ab) (w 0x36c3d7859513f2 0x56411d801e82b3 0x3fc00780db02aa 0x72a00fc44d0776)) (q (w 0x20e406e4155941e 0x1b2c0aa85a109ce 0x3c4177801f010e 0x48406b81510026) (w 0xc06c8083001e 0x1e44009401f81fe 0x2c4408f81d90476 0x7c2058b090126)))) (q (q (q (w 0x3c041800301b2 0x26c4db400381fe 0xc4e4401f81b6 0x4c11480a28107) (w 0xd6445140a38dee 0x26c04f86470146 0xa94198409f8db6 0x1ec08f83990802)) (q (w 0x165427387a701b6 0x27c1ac81350b42 0x1bdc38380ff0106 0x28e001870b001e) (w 0x2e1d1800b1309 0x27c00580a30025 0x3fc37b87070e7a 0x1c0c38586db0d12))) (q (q (w 0xc37e8083001e 0x27c409583148017 0x27e00b838505de 0x27c1ba834513f1) (w 0x2c00b82ef03d6 0x20c007800301fe 0xe35880030282 0xa944da8047144d)) (q (w 0xa2a005c323064a 0x1d0436f400f839a 0x3e11b800e808f 0xf4a01ec03d0181) (w 0x7d422740838ae6 0x27e15282b705b6 0xe541cb834f01c1 0x7e3fb801e8147)))))))) (q (q (q (q (q (q (w 0xcb42d0802d01a9 0xa441ec837b07f6 0x1ec4f9839b0d46 0x7a060c35912da) (w 0x7e17781550746 0xa7206ac9e50e69 0x2c1ba834306a6 0xbbc0aa85950f4e)) (q (w 0xd1c1ec80b28017 0x88c0fb81c08167 0x6409b803b044a 0x139c2a480db01be) (w 0x35e45c83a88033 0x1cd400380d511d9 0x12d206cc7310e5a 0x12419c40db847a))) (q (q (w 0xbe2070c2ef01d6 0xcd454f82ab0246 0x47a075c3a1073a 0x4a078c135057a) (w 0x882075c13501d6 0x3ea07fc367069a 0x232a090c58f0a92 0x18a400380810d66)) (q (w 0x48e155812c800f 0x8f404080ff1195 0x48c34c86350f02 0x1e9c3e280d9023a) (w 0x16542cc854910da 0x4c2e183ff0b42 0x188c06d86f281b3 0x3fe0be802481b7)))) (q (q (q (w 0x92025c1a10095 0x12401240438086 0x4760a180248093 0x92096c1d30049) (w 0x6844ed41439112 0x5260d0814882a3 0x920acca130049 0x222c012416193da)) (q (w 0x59e574802482cb 0x2cd20b5c1a11709 0x33c012417b8342 0x5f60d0852c819f) (w 0x920c1c1a10825 0x154012418b908e 0x64653d802480ab 0x920cac3f50049))) (q (q (w 0x19ec01241999592 0x6c60ff8024835f 0x92064c0c90049 0x79c01241b7842e) (w 0x67e0cf80248383 0x92093c1270049 0x58c012407980f2 0x73643d802482c7)) (q (w 0x92035c06b0049 0x34012405f80be 0x3860708024801b 0x920d0c1a1034d) (w 0x6e40094025824a 0xea447c82f4824b 0x1bcc311835701b6 0x202403f8490834f))))) (q (q (q (q (w 0x29242f2884902aa 0x19a4339821d0026 0x13dc40086790876 0x1fe00186810cfa) (w 0x4940bc83650b2d 0x21b44248bd107f2 0x12d42ee85e51122 0xfbc31f41798876)) (q (w 0x19bc04e855504de 0x5e41cd83a3024a 0x19b45cc88010986 0x113433e84f700fe) (w 0x19cc33a86610cce 0xd2433486790d02 0x1f4a03fc2190006 0x6ec39d4179881a))) (q (q (w 0x5e400841d18266 0x1842d381be82f3 0x1b9437586ef0dbe 0x5e65b48179097a) (w 0x2e10e800b0025 0x2a0c59587e501b5 0x17206dc6e5043e 0xcac39d8111029a)) (q (w 0xfec50681bb1506 0x17942ae88490516 0x4c1758a490bce 0x31c300800b01b6) (w 0x106436d86e502f2 0x1bac379843b0432 0x1765d4807f0092 0x1b6c419851d0aad)))) (q (q (q (w 0x1bcc21d82190832 0xcac23d40db826e 0x178c15288af064e 0xbac52488c90fba) (w 0x36c0dc8125021e 0x10ec02e8137038a 0x1bbc37986db0832 0xc10c86e50dd6)) (q (w 0x272202ec31702f2 0xe8c0e3410f835e 0x87400586f90c06 0x1892005c43b1392) (w 0x4dc005812509be 0x1bf4383843b021e 0x1fc0bc87030e16 0x8c09581648017))) (q (q (w 0x63a011c44d011a 0x23942ca829d054a 0xe8c177815504fe 0x4444df8220821f) (w 0x2d642f3864f0a92 0x31c524826f0492 0x130c11d843b0b3a 0x43c40287530746)) (q (w 0x5e426180230026 0x1fc024800b00ba 0x3843a6410f9692 0x38603f810f01de) (w 0x2014087c43b0a39 0x4ae10c821d116a 0x5541d185f51009 0x156c424812b0026)))))) (q (q (q (q (w 0x3d411d88330aae 0x17403f81790986 0x10fa095c0e10016 0x71429989c5009e) (w 0x4ac3b08a410f5a 0x384005823b0432 0x16d42ae8284809f 0x1004328842904de)) (q (w 0x10fc177817b147a 0x1d8452087ad038a 0x38402785a90eba 0x17403f82190476) (w 0x8c4c9404f8016 0x1fc0bc80490ffa 0x2d844474023809e 0x197c216826f054a))) (q (q (w 0x5ec2da8a3d0802 0x7143fe896305de 0x8c57a85a90f16 0x2c02787650f02) (w 0x2e03f821900ba 0x1c1c37b853f0c49 0xa2a011c7030dfa 0x15742a487e303a2)) (q (w 0x29242ce85e70492 0x8ec49180130746 0x2e41af84c8809f 0x10c006837700bb) (w 0x10ec063804f005a 0x248c06c400d8476 0x1fc10c8179009f 0x2c39683350986)))) (q (w 0x364016805c81b3 0x1dc006872d066a 0x1fc00581790046 0x20142b08b1e801b) (w 0x8c11d800d1686 0xd8016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1523743),(2,218255339896838),(3,68629021978475125401546493945832914999),(4,12215115830),(5,1058472370162319415),(6,4766935765495729057660239882862624),(7,11806425149669825126432),(8,1785971),(9,1753174),(10,119309226369078),(11,1058466318552809536),(12,8782565639842110285384908540207126),(13,15168135282),(15,4766908537161725260207902129643542),(16,129208119935007),(18,8671005642624953622574),(19,14631256171),(20,1917043),(21,15436537953),(23,1058472920723660914),(24,7600878292668978028559),(25,130568453148416927244681254),(27,560805281397808215825753889620395223695392),(30,10551893424771143294983),(33,87420906364974),(35,927843784329928762),(36,113810124955694),(37,86871083442223),(39,21011528248653882057424104771114239678403645464608),(40,14631493744),(41,4685536234389827135951622015025174),(42,1058448728715903022),(43,927841585306673206),(44,57128054056024804384047118),(45,1695927),(47,716158662750642222),(48,12483534963),(52,1794160),(53,1040432129907769390),(55,968376734893424754),(56,4746383458970722347661785047441430),(57,7261870192064704909931283600498710),(58,710640149700285549333606301718),(60,118210050646062),(63,1058472368752803895),(65,8671010167118389461106),(66,53337727782238280354887999100576595997),(71,1040445325859037242),(73,1917106),(74,1360122824748253219),(75,5801351034983334026245465115451414),(76,20106906153539448682002546451022028822),(78,1349348909755311244205035061926935494247505952),(79,6774896802114429387439021291331615),(80,1058464123825045618),(81,8523382169133892862102),(82,542281209981927381692559122446),(83,1040445326933696657),(84,106696226521751309313826838),(85,2454456322406842629050850762940448),(88,127008022642802),(89,2620638406831602814324314530653114042662772750),(95,1884343),(96,571994494771501847447356047391),(97,127008022716530),(98,12987435622747251335200),(99,34155991763765507513384977),(100,8486344540505536135214),(101,463043376060961994285355622414),(102,1058445978594336832),(103,716158112994869294),(104,127008291610783),(105,279803768576604373966018437152),(106,113255671062606),(107,299612924825390815511258259481),(109,460548153169448542503459741728),(113,986406528108871734),(115,12987489698379715059800),(116,871610736541923756916582121486),(117,33618463044419340643590562003483323048448003530784),(120,36391977384961342078740374310208454688),(121,127243907144476693860114454),(122,1302640),(123,33852837827537478504202271),(124,1396198901304148006),(125,93696215596118192817561625),(126,12618117929805699088439),(127,129205167022126),(128,1277985),(129,1761392),(130,1917115),(131,66196436796887293468336142),(132,4464630027627306311705),(133,1179681),(134,30226576990133590396829724),(135,1042382087290700146190479450150),(137,103366643867802),(138,11437274089914821189654),(139,61146942257474661218891827075759939618),(141,247723820377620494),(142,127004935774254),(143,124259512541298),(144,103669853607938883508887577),(145,18943588268311194510422012578471624736),(146,704545),(147,8523413693228484124718),(148,111229661451813623857389625),(150,97318121644078),(151,14228750536),(152,12081004712),(154,871575984278145038657843224608),(156,30226244885683268952866822),(157,13758709875),(158,31435871731116696058249230),(159,10847144912192706764806),(160,15704997952),(161,1062978718233223214),(163,313094008879944621460635212745380939137056),(164,1040455772025569327),(165,11806425149670160719904),(167,314456632491787706380785083905768782487584),(168,1058470170803519535),(170,871580820129416288927610495008),(171,4784070647042639330752900292227786498428289034),(172,1040428282355720238),(173,117661569327182),(174,1769969634775760968),(175,14698127474),(176,8670987648019868377134),(177,1040434328931033134),(178,932332544376094766),(179,103366643785774),(180,1058472918575366190),(181,1035946124346056751),(182,14429905008),(183,932342989803372650),(185,64473683330876377718920003313610309666),(186,10994736881380184383498),(187,986403777719517217),(188,1058472368752451639),(189,8670987648569691291695),(190,1053945127477592111),(191,1017933926738837618),(192,15704932439),(193,1035946125621125167),(194,117659959279639),(196,91277921235013572783104045),(197,1058449279075696686),(198,1360181098931675150),(200,129207784284206),(201,1035927976296505391),(202,1062978719843835950),(203,842273745968218226),(204,129205234262062),(205,1058472916629209118),(206,100063075033111),(207,100616521916462),(208,71032915284523648157630511),(209,102258943934521),(211,931034284138204776992843710519),(216,1058448727104962606),(217,14429347855),(218,4021867640762111950892),(219,12550340654),(220,1761313),(222,15052993577442286829597),(224,129205166604334),(225,981851246267523162),(229,12987052816778924843040),(230,8671005645374336647214),(234,279794095952431733781381193750),(235,8782530966035846037480816169443342),(239,569514684466311547505743290383),(240,849263441162063704976221536281),(241,4766829272729370187430001906024479),(242,411078048925822023393198867443441444667426),(244,102816485367922),(247,1396207697464320050),(248,12282388594),(249,12550824050),(250,14832853192),(257,1012721392360838498943123038222),(259,1053959973032108121),(260,113811467223155),(261,11806461178467179749408),(262,12987543773460409483296),(264,299615645461927812931042795552),(265,15053052125886106181711),(269,113254932553775),(275,1058448727105191982),(276,1035945575864393792),(277,71946777681972486200700469567958466566),(279,1072111387911702669827462397966),(290,128655343976476),(298,8782530970267713599941270992846879),(301,1917111),(314,1042382087327481035551121268758),(315,102815746965618),(319,1058466322848489614),(320,2292159902540046377447467346436130),(326,31133418915283602346598425),(330,127008022347799),(331,26296202859673312393682958),(332,20106906193156853304402915175497547814),(335,1040432129304018990),(336,2271889873847502041422045460684834),(337,120410617741466),(340,10588940058399664103456),(342,8080642292014457733263),(345,127247965455200005283831830),(351,70730646931632093518160014),(353,1751943688910815247),(361,986406526230118514),(364,1277980),(368,119859251167286),(370,128657491673142),(371,128658296356969),(372,542281211494767571218427666464),(373,963872582959571002),(374,1058472920119418994),(377,36574175471421784959795225),(379,124259243876466),(381,13245271208861257801798),(387,1053962173465280654),(388,15705260056),(389,120409074057373),(400,12214345785),(404,1053962723153895575),(413,86867928883230),(420,100066161795102),(421,100615985537169),(424,124259244089458),(428,120410953375858),(431,14698569842),(432,53175407729985312266331972087153311776),(437,134155586650226),(446,1058470171474780360),(448,11437373169657520111647),(450,1058466322848104590),(468,12618117929805699014681),(474,12214255649),(476,118211728785558),(482,436899197472727065),(500,995410979054829682),(502,129208120270962),(504,2398324453952106733582),(505,4665484102188652763256395961466894),(510,1040455772965273766),(515,194621209395299),(516,986406529451376754),(517,15705358563),(518,15436898419),(524,102266795671609),(530,120960977428594),(531,12214730809),(533,31435871654537908059422734),(537,279805884528870633537433624608),(539,115462613713011),(543,14631256160),(555,1035927977369919527),(556,124259109585010),(557,86441110935733452277014553),(561,986407080079966322),(567,1053944573225000983),(568,118761685926043),(574,8671010163818981802098),(580,120410080764018),(583,1294369),(587,15168397426),(594,1035941168288301088),(595,729175),(596,124256962101362),(598,111225640025567413313937456),(611,12618009843414642122777),(612,542281211494560396289652293646),(613,1099007517198532722),(614,12483190880),(623,4464580488031405129753),(624,14315123789751604543522),(626,1396215943734378518),(627,3547423),(629,195611453197918226425913270297),(630,927828391099752463),(633,3547439),(635,102265185525790),(638,117660227362905),(643,69520835123291595051753504),(646,14765744330),(650,12214599737),(653,124807254859944),(654,1042382087290659613793833115686),(656,1783488131715776570),(657,35188063330327),(658,3186983),(659,927828392173494287),(660,10884029392041627942946),(661,3186987),(665,34154552733070276633559054),(667,1058473471284396146),(672,2892087),(673,12550856818),(676,3547447),(679,13872496542763753201720),(686,3547457),(687,102266796138550),(689,1837531327244222522),(690,827043686533867342118183862342),(694,3252579),(699,124257364795506),(700,767611684168065468537604784168),(701,819742001720664094),(703,3481935),(704,3514703),(708,1777869),(709,3449175),(712,113647513509919432215298102),(713,11806208973589243494429),(718,36573843362462369485094944),(722,103366957998188231465033759),(724,6510092321),(735,14508844018487257410486286),(737,1753177),(741,106391301806169801298804766),(749,1917146),(756,24181431311140196295327758),(758,8634058125577939419334),(761,463043376061025054576750100511),(762,299615645461891771489036132384),(775,1035907085978312785),(795,15436537920),(817,100616052662426),(857,1022573837773095336522956595222),(858,1035941171509780551),(859,102816485294234),(862,846820507706706249576388157522),(913,14206428078128464511811598),(923,279794095989347741577211330592),(926,113256207884352),(938,111229661834623443360555056),(943,279805582297415733729571758112),(949,86865781137438),(962,7932924208287813410846),(969,819754099772031030),(970,9664077871),(972,1916979),(974,19647258394225192691089440),(975,827014072463315075702471385119),(979,3383655),(980,7261672152790878712977948169396254),(982,126451421356128),(983,3383583),(986,15435874393),(990,8486047271590759768153),(994,3449209),(997,19647110820264355939172366),(1004,299615645646426784365235789894),(1006,36573843430029008950460454),(1008,3383599),(1009,11437526296992653131814),(1014,36574286124865180886564896),(1021,14631256176),(1022,14631256184),(1023,11142297321521979711530),(1026,126458468450406),(1031,26296534923593984359268377),(1033,1058466873409683663),(1037,120409073991837),(1042,129207784661197),(1049,11806425149669892284448),(1055,19647258394216945615552526),(1056,117659958239255),(1058,102816283861146),(1060,3514721),(1064,3449143),(1071,3383607),(1073,11843201539279130247199),(1074,19647073926779507122053142),(1075,195611453197918226425913270294),(1077,15705260218),(1078,3383639),(1082,7600878300365559554063),(1086,117659958714422),(1095,19647258394225192422604814),(1096,3383631),(1105,120410617389210),(1107,13208413754460270542886),(1108,19647110820264355939139598),(1110,14508844000472858901004302),(1111,3481969),(1119,466999),(1122,127558851551271),(1126,23878056036510077672480790),(1127,19647258394225192691040270),(1128,4362543159),(1129,12617998506),(1134,87421509361679),(1136,31435871654542306642878486),(1151,120960977617083),(1154,87421577265242),(1155,1058466323049865370),(1160,10551893420373096783894),(1161,1035946125889749142),(1164,3449191),(1169,120410952949902),(1176,981870487184056384),(1179,1035858154019414040),(1181,34156139369260889183739936),(1183,129207314784410),(1188,13577312604388730609711),(1191,102815075917981),(1196,16926990841650492131688462),(1199,34155733486843123370377230),(1201,1072087206259336866963938205728),(1204,29319698112917294823981070),(1209,102816619479190),(1212,986376289995956366),(1213,29319698112943136233275424),(1219,13577312604388730871887),(1233,34156139369260888311283782),(1238,111225344855148633803726895),(1239,10551929453568162258970),(1245,128657491869774),(1250,34155991687204313848217632),(1252,14631256128),(1254,827042477460455760500823244872),(1257,130305953980587),(1264,91281500151093737711550502),(1268,279803768724178326555694850080),(1271,127008761258150),(1273,127008090284239),(1275,1062970472500002995),(1279,10551929453568162258958),(1285,34156139369260888915304480),(1286,12987052816778589241376),(1293,571996609764109550677863374870),(1295,113647623771502378138214455),(1303,1058470171944542378),(1304,1058448728111824942),(1309,120410684514446),(1312,1035927976296177703),(1314,108202698242195238399959087),(1316,113643491624268673533354039),(1317,74051170959814380025741344),(1318,15705260144),(1322,26296202859679909463449614),(1323,12322934001327489499150),(1325,279805884750272098667825020966),(1326,927828388952268815),(1327,986391134678106271),(1334,837755296960430113),(1342,927841584031473721),(1344,119853277724761),(1352,990912328102273183),(1356,120410080772283),(1359,12987016787981905813536),(1370,1491001),(1386,120410080764061),(1388,12483190848),(1394,102816485359770),(1397,8486430115490425069607),(1399,15704998003),(1400,8485749997727039873047),(1402,1035927977906790439),(1408,128656686399566),(1412,15704998008),(1413,128655343992862),(1414,15705260152),(1415,128658297274470),(1430,1035894442332856384),(1431,1585380325042389024),(1435,15704998000),(1436,128658297012326),(1438,1040449725315760209),(1440,279803768576604378913216659487),(1441,119860593377358),(1444,1884256),(1446,102264246001680),(1449,12483190808),(1451,15704997912),(1453,117660227149882),(1457,12483190896),(1459,14362214489),(1460,12483231859),(1464,15704997984),(1465,15704342561),(1469,113257818472505),(1472,113262180851790),(1475,116010759012502),(1480,10604478497),(1482,16926990787607296603275286),(1484,927828391167139870),(1489,1441251940679155744),(1492,12482723873),(1501,100061397123095),(1502,34154552728566677006180377),(1503,34155991687204313848209440),(1504,113261912113209),(1506,96722736381093845670412320),(1508,279798327561762288056119066655),(1512,12987016787981637378080),(1518,11142342363015744405542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ce431785c301ad 0x345a440238556 0x402006c07f01ea 0x3bc4e4801712f2) (w 0x1c9c3d6802280bb 0x8ec2d4875d0ec2 0x340dc812500ba 0x3603f800b02f2)) (q (w 0xd7c264802d009d 0x1d9439a8335120a 0x2c26187fd0f16 0x1bcc10c807f02f2) (w 0x1c2c3b285a9001a 0xe8c091400d801a 0x272407886f90047 0x1cf437b843b026e))) (q (q (w 0x1a2438186fd0e0e 0x93c39b404f8db6 0x71409b80db0ffe 0x17641985530fc2) (w 0x201419a81350419 0x156c424805d0e5a 0x3400581791066 0x13c11d807f01ea)) (q (w 0x1de006800b02f2 0x1dc3ae805d0ec1 0x2c0bc804f0476 0x142ba404f801a) (w 0x16cc17d85810aca 0x229c261801d007e 0x10ec09b8a5b027a 0x1c1c39e86f70452)))) (q (q (q (w 0x1b6c34487030dfa 0x6e409285a9000b 0x1134005800d009e 0xe7c1d38138803b) (w 0x1f74044803905f6 0xaac470842b148a 0x290439387ad038a 0x1a4c3ac875d0ec2)) (q (w 0x494002823b003a 0x113410c804f0372 0x2f42002c00d0016 0x160c2d085cf01d6) (w 0x11343fe84c312c6 0x7143c087350de6 0x1d942d4870b0f16 0x2c00680050e16))) (q (q (w 0x8a407e400582f2 0x20cc2ae80328017 0x184536400d8876 0x2ca019c4bd003b) (w 0xe1448383d5005a 0xe64d7809b05de 0x12400880b90709 0x1425e80210cce)) (q (w 0x1ec1ec8098807f 0x170c5a9801307a6 0x2e40688a3b019e 0xa2c0e78b4d0086) (w 0x18425d8645010a 0x1bbc36f86670022 0x1b9437986db0832 0x12f4010844d0dce))))) (q (q (q (q (w 0xfe002803f0432 0x1b6a027c0d10021 0x7625e803f003a 0xbbc1ff8b3d0025) (w 0x21436f808f02aa 0x1bcc373844d0dca 0x9d201fc55b1092 0xfc32240778102)) (q (w 0x20cc00880610976 0x86436d84190dde 0xcc25e8005003a 0x30c0cd401d95b2) (w 0xce002801d0042 0x4c4176806d0951 0xfb40c88127023a 0x14010819b0066))) (q (q (w 0x1b41b5403f803a 0x1f14259849f0996 0x20cc019855716b6 0x86436d84190dde) (w 0x1400e83ed007e 0xfb40bd89c88067 0x27bc0ec81ee80ff 0x127c2a4812f06d6)) (q (w 0x1fb42d0802f104a 0x1bdc39e8bd11392 0xe8c1f6870700fe 0xfc06180130dfa) (w 0x1400e80210336 0x1e7203fc219156a 0x71439b8249049e 0xbf41b7810c8113)))) (q (q (q (w 0xffc0e585930966 0x217c42485530bba 0x292c1b5408f8a8e 0x23c3f181d90492) (w 0x2243b7876116ce 0x4bc16089ef0266 0xfb41dd802f104a 0x66c01f80c30026)) (q (w 0xcc002801d0042 0x14da047c07f0476 0x155c09987c5143e 0x1fec21f88330112) (w 0x4c03f823b011e 0x840cd803f0186 0xce0198005003a 0xbc412813307f9))) (q (q (w 0x1e2c37987fd0112 0xfc002801d07da 0xb0c0d5407f8e16 0x27bc3f0813302e6) (w 0x20945e0812f006e 0x1fc3fe81a1005e 0x1ddc3c58765038a 0xcc379870b0d3e)) (q (w 0x7401f83ed0846 0x392017c219000a 0x20c0a88067079e 0xfbc080403387da) (w 0x840cd80170066 0x74002803f01de 0x10e429b4005805e 0x144e440218266)))))) (q (q (q (q (q (w 0x4040af843e800b 0x1400e802f0b52 0x7608c8094800b 0xd82017c00515dd) (w 0x10c2f3855d0a92 0x31c00986011492 0x2ce4205843b023e 0x2c2437786db005e)) (q (w 0x24c0ec86ed004e 0x199c10c8419000a 0x69c00940338006 0x2c442f886d0f8a) (w 0xa1c03d85530aae 0x1458486db00a6 0x2c201bc2190832 0x14049802f00ca))) (q (q (w 0x19405c8164807f 0x14a2021c0030cce 0x3c14585790392 0x1684102855d0a92) (w 0x1b7c0238bd10fda 0xdc01f8b5b0086 0x76420c80330846 0x1b940498b09004e)) (q (w 0x1bb437386870432 0xbc37786db000a 0xacc2378012801f 0x20cc3758557007e) (w 0x864379841901b6 0x1b6c377800f000a 0x17a007cba9005e 0x16741378245015e)))) (q (q (q (w 0x17406382070c22 0x8ec1738b73023e 0x13044358b391616 0x5045848b71166e) (w 0xbc00780050816 0x203c5ab40278006 0x13040af865904de 0x4c04981d9001e)) (q (w 0x140a0886b007e 0x9c2608b73005e 0x13da002c00f000a 0x16c004400f8006) (w 0x1402d8664804f 0x9e00280270006 0xc1a017c0050011 0x142af4033857e))) (q (q (w 0x1d742e18210806f 0x29c025403f8ec2 0xbbc28681f504fe 0x19cc0cd802a8087) (w 0x3c00280030cca 0x6ac462831c801f 0x3c0018b0a8097 0x3e027802a8007)) (q (w 0x2e414f8b8705d1 0x11c05586eb0116 0x4427e8b81033e 0x4c0138b69097a) (w 0x2d8c0018037001e 0xbe0178002801f 0x2f42007c00f0999 0x16842e78833095a))))) (q (q (q (q (w 0x11c322822f010a 0x12e45c081b30dce 0x2da425e80610976 0x9c0078ad9038a) (w 0xde01780030122 0x34a023c0271701 0x11c25e84fd0346 0x2d8c56c8037001e)) (q (w 0xac017400f899a 0xbc0358002806f 0xb82017c00f006e 0xac01bc00501c6) (w 0x8c3854047801e 0x1a2437b873d0e06 0x10ca011c0270db6 0x1bcc17586eb0876))) (q (q (w 0x10cc21d869e809f 0x14e19a85c30246 0x157445781290295 0x13042d0859b01a6) (w 0x14c3c0820d0746 0x8c2838335009e 0x4c013802f001e 0x2440584023808e)) (q (w 0x8c0078003006e 0x11e1f68496806f 0x3c01181411392 0x14e0138b00809f) (w 0xfb401384971685 0x792013c00f00a6 0x740fe826d0496 0x10542ae84f30296)))) (q (q (q (w 0x2f4421981a30b42 0x9c19a84a701a6 0x4c0118423000a 0xbc02781c5006e) (w 0x7407a8002803b 0x2dc2011cb49003b 0x11c21f4027803a 0x3c00e8023004e)) (q (w 0x40200ec10b001f 0x3c1da80030696 0x5140984003800a 0xe001801c800b) (w 0x6cc101400f848e 0x173c11481bd09ce 0x261c4d1893b075e 0x1bdc37f86891416))) (q (q (w 0x1b045c88647165a 0x1c1c334870b0dfa 0x119c40d82df05de 0x3fc206819508ca) (w 0x5c0e6401d8006 0x7631b801d0006 0x11d425184a10501 0x1f14457854f0eaa)) (q (w 0x2f1421d85570ab2 0x1cd434687290e4e 0x6542338a7d0e62 0x295a011c003081a) (w 0xaac44880130366 0x10ec4c389a30b8a 0x153c2508212804f 0x22443e282030636))))))) (q (q (q (q (q (q (w 0x154c2ab81b30f5e 0x14540f18bc50026 0x19cc3ac86930ca2 0xc5c880270d96) (w 0x9c05e80c8804f 0xb7c17780690046 0x2e440ca846708ca 0x7407f840d1036)) (q (w 0x2145e240238006 0xbe32b823b004f 0x1e043b3872d0eba 0x2e4403480230da2) (w 0x1034232881b05de 0x7407f844d0776 0xbbc24440238006 0xb40e640378006))) (q (q (w 0x2f142a987af0406 0x1b14336868d0c96 0x11e00180371782 0xaac1cd84630025) (w 0x10ec3ec8a0b054a 0x109c0f18742809f 0xc36a81030cfa 0x8ec01382d880a7)) (q (w 0xc22683bb01c6 0xe8c155897a804f 0x50c16f80270026 0x13c19a8467082e) (w 0x3fc40d81c10006 0xba013c00300a6 0x9c36887810ece 0x101c02380531692)))) (q (q (q (w 0x14842b18b910ada 0x3fc22683bb1036 0x3c0018023003a 0x274c4fb401d817e) (w 0x2b5418583ef1146 0x8e00180b504f6 0xa013c1e90005 0x7cc001402f81fe)) (q (w 0x13e05e8002808f 0xa02ec0bb0005 0x964001405f84ba 0x19e056800280c3) (w 0xa035c0b70005 0x98c001407f84be 0x21613280028107 0xa044c2610005))) (q (q (w 0x99c001408f84f6 0x25600781748123 0xa04cc1ed0005 0x9e400140a784ae) (w 0x2be47f8002815b 0xa058c2770005 0x58400140b392e6 0x2de40d8002816b)) (q (w 0xa05cca990005 0x59c00140bb95ca 0x31e2128002817b 0xa064c16b0005) (w 0x5f400140cf8226 0x366469800281af 0xa06dc18b0005 0xca4001405580aa))))) (q (q (q (q (w 0x396548800281c3 0xa075c1950005 0x28c400140f18332 0x3fe2a1800281fb) (w 0xa085c51b0005 0x32c001410d832e 0x44e00781e08197 0xa08ec5f30005)) (q (w 0x6c4001411f85ee 0x4962bb80028247 0xa082c1050005 0x1adc001401b8036) (w 0x4a60db8002824f 0xa095c94f0005 0x1bc001412f94be 0x1e603c800280df))) (q (q (w 0xa09ac1630005 0x734001413d82d2 0x50e11380028283 0xa0a2c00f0455) (w 0x25c001414d908a 0x3e00780188007 0x1cd200cc01d0209 0xe8c34087810b4a)) (q (w 0x7600986bd10fa 0x4204bc02f0051 0xbc08241518032 0x14e029870682bf) (w 0x5440b0c15f0161 0xbc02f809282c7 0x11c03f416582c6 0x374016814082cf)))) (q (q (q (w 0x1134023816e8283 0x5a600c81630022 0x5a40b380610125 0x5940b180190022) (w 0x24c454f86f680c3 0x3c4134808f0416 0x5043d785530b2a 0x9c03f408f8136)) (q (w 0x3f4012810b0f26 0x96017802d0062 0x17a406e83bf0551 0x15c36486c5004a) (w 0x9605a809b011e 0x19a404e826901e1 0x19d433686790692 0x14c22680250cca))) (q (q (w 0x1840b180190252 0x123c00c85db02a2 0x54407f40199692 0x2b405e40198032) (w 0x133c06d40258262 0x1034014805d01d6 0x582013c0110032 0xbe00c802700ba)) (q (w 0x9c00c806b0245 0x1e402480328063 0xce00c802f0062 0xc24024c1130751) (w 0x26ec5878b0d0556 0x9c03c801305ca 0x640188033005e 0xbe0958100804f)))))) (q (q (q (q (q (w 0x64013803181de 0x22c0764019817e 0x51401e8bc0804f 0xce04385490702) (w 0x1c2a01ec5910da9 0x154049400b8016 0x15602e801080a7 0x186063835f07d1)) (q (w 0x1e2a03cc14d1721 0x1fe36a87070416 0x23e0298097008d 0x56409682090099) (w 0x49c0a18019004a 0x2c40148053011e 0x218c1434025811e 0x440278024809b))) (q (q (w 0x9402785da80a7 0x9600c8053027a 0x2c401281350031 0x66012806b02be) (w 0x1cd2012c1c5119d 0xc2768a5d028e 0x52c334808713fe 0x742c7855d09ce)) (q (w 0x1d7c36240038026 0x4c00186d110fa 0x6cc01280cc8007 0xf4c17783470006) (w 0x133c2688b4908be 0x1e40b88269081a 0x6b2001c019014e 0x1343f080130366)))) (q (q (q (w 0x1fc38384270aa6 0xc33e86d508ae 0x6413480a700f2 0x1044af400382e2) (w 0x2bac24387a90746 0x1e9c4f0801d15ea 0x16842ca84f310da 0x244c0098b49018a)) (q (w 0x241c05782df07b2 0x1b403280b902ee 0xc0b880190112 0xe014801100d2) (w 0x2f740d487ff03bd 0x148c391401d838a 0x1c0c3608a5d026e 0x41a012c0190cd2))) (q (q (w 0x8ec042804100da 0x52c41982691782 0x28bc00e87e10aa6 0x45a00ec40d0022) (w 0x9545e488cf0b9e 0x1b4436c86c510ea 0x113400e86850d9a 0x7142068011145e)) (q (w 0x15ec09b8298803b 0x7433c86650d02 0x445178025038a 0x7620680030032) (w 0x1f84134855300fd 0x115c29381ad0106 0x640088a2f003a 0x189200ec40d0006))))) (q (q (q (q (w 0x64360813709d6 0x19a438186f7156a 0x10340018011145e 0x8ec49b8532804b) (w 0x13600c81c507e2 0x2bd4447826901b1 0x13600c81c5009a 0x6940208bbd0c51)) (q (w 0xc0088a2f009a 0x64012801d081a 0x11ec02b8b48809b 0x21d40eb843b0b9e) (w 0x13436686d10db2 0x10340018011145e 0x940e2801d0232 0x4dc006401d8032))) (q (q (w 0x19e433286810af6 0x3600c8025003a 0x115c38380f70e61 0x28bc006867d0daa) (w 0xc00c840d0022 0x1b4048400d8052 0xc006801102ee 0x36039838e8007)) (q (w 0xe001804f0021 0xa8a00ec39b0b95 0x10d415b839108e2 0x28c03d80f30872) (w 0x21242ab8011003a 0x6433488330ab6 0x61408481d4803b 0x7433780258c36)))) (q (q (q (w 0x1f840d481710276 0x20cc29985530266 0x19f40e283490d02 0x19b400c80030cd2) (w 0x1f84448804a803b 0x20cc5df85530872 0x10c00e404b838a 0xc01480190022)) (q (w 0x19a40128680803b 0x6433e81b30cde 0xcd4317401d803a 0x6403e86390096) (w 0x12cc16682a0804b 0x120c0ee87c501e6 0x22a44ac8511038a 0x108c01280df0236))) (q (q (w 0xfc431e40258032 0x64012878b038a 0x4ec02f811c804b 0x92026c011127e) (w 0xfc4314402591a2 0x7400c80250436 0x11cc3cf40258006 0x219c07981330872)) (q (w 0x1c2c3838019117e 0x37c289857f0a22 0x27c03180a2809f 0x10e425984350736) (w 0x444ac80f30906 0x144c2bf85110f8a 0x4ec456813301be 0x7400c85bf02e2)))))))) (q (q (q (q (q (q (q (w 0x148c02788bf0006 0x9438586f7003a 0x424312404f8006 0x1cf4506405394aa) (w 0x4c45f805280af 0x74012870b009e 0x21c06a8274804b 0x6cc14580130aae)) (q (w 0x297410d87351782 0x6400e80250082 0x960218010803b 0x7400180290032) (w 0x1ec19088a8803b 0x440e2804d0146 0x404a40438032 0x1384292852b027e))) (q (q (w 0x16fc0a9823f030e 0x210446688a9107e 0x108c36a81c50086 0x1b343428015089a) (w 0x6436286d90d82 0xa4332801910ea 0xa4012801d0006 0x292000c0030032)) (q (w 0x1bdc37e801306b6 0x5b40d980990196 0x2e2001c0190026 0xb7c04d83d509a2) (w 0xcd40208b4112d2 0x561c380190b86 0x1bdc00ec0990195 0x8c05b40258032)))) (q (q (q (w 0xf8419e81388047 0x10e0628a0d07c6 0x16842ae8b7b1065 0x9401a803b0086) (w 0x1ca434686f70e6a 0x8c16c8019002a 0x13b400e86fc802b 0x40018019002a)) (q (w 0x1e12001c01100d2 0x2e640d9804b0132 0x19a433680190ce6 0x56001867d0002) (w 0x1a041d1876b01a5 0x19a433e866d0ce6 0x6400180150cde 0x761d180aa802b))) (q (q (w 0x1a02012c03f0ec9 0x4064866f003a 0x19b400a86790032 0xc33980030cfa) (w 0x105c4a4876e8007 0x16c0014015882a 0x212000c48f0002 0x444095400388ba)) (q (w 0x4bc02c8088803b 0xfe036802d0077 0x244a018c0310001 0x404680d106b6) (w 0x2ad435987ec8087 0x28341d185951776 0x1bf4360873d0e16 0x1b143e280068097))))) (q (q (q (q (w 0x34c2a985570e6a 0x7142538ab51746 0x1b2c03b862e800f 0x2e8c00385570eca) (w 0x3d402581c5094e 0x42003c0190002 0x1e00380130086 0x404682ad1245)) (q (w 0x632021c0070022 0x1684097879509e6 0x554036802d008a 0x640148437070a) (w 0x10c00980070002 0x10e00886fd0e16 0xa421b803f0709 0x3d40e280010032))) (q (q (w 0x10c00880010032 0x1e0008055000e 0x2cc05d80ad0009 0x404c80cf0116) (w 0x9a002c0070c6e 0x6404c803b005a 0x71407a40278002 0x1c0008019004e)) (q (w 0x402a8011000a 0x3bc33140018062 0x2bac08a8628800b 0x36155800c800f) (w 0xfcc365828d0c41 0x184001401192b2 0x10241698065023e 0xfb408f40038002)))) (q (q (q (w 0x2a0402080e8804f 0x141c19a80d30676 0x156c44888491692 0x9c25288330aa6) (w 0x123c55a80190006 0x1f2a001c0010206 0x141c069833b0082 0x9c25281c51692)) (q (w 0x40c2478ab50032 0xe001809b0002 0x139c019887501bd 0x4cc152838d0b1e) (w 0xfb40cd847d0292 0x9e00980010032 0x149c36a8457052d 0x64c28380d30cfa))) (q (q (w 0x9c2478ab5094a 0xc00981850b86 0x1a001c48f0032 0x22a442f88750082) (w 0x9e41981c50aa6 0x6e00083ed0035 0xa6339833b01a5 0xe001800101fd)) (q (w 0x7143c582b30da9 0x10448888a90a22 0x18d2016c0010032 0x214400c8239001a) (w 0x1b42006c9190b16 0x343658621051a 0x3600c89110a22 0x189438181210015)))))) (q (q (q (q (q (w 0x24c0ec84e48017 0x1444428807d0006 0x1bdc360866908b6 0xc624780190c4a) (w 0x2ad400082950059 0xee3cc81d48067 0x1b1403e803f8e62 0xce00c80330c52)) (q (w 0x1b12016cab50059 0x6140168629007e 0x123c00c80030066 0x384169402d8062) (w 0x9c57885328067 0x64020802d0206 0x9e2478031156a 0x401380e30bb5))) (q (q (w 0xcc2ed40278006 0x29f403e8b950136 0x9c31486c515d6 0x123c00c80030002) (w 0x42013c02d0062 0x104006818103b2 0x360c280130032 0x151c42f803502ad)) (q (w 0x29f40ad8007052e 0x1a3431486c515d6 0x4c0c2800d0e52 0xc00c802d004e) (w 0x40a003c031091e 0x19b424780190052 0x186c01886650472 0xec33e400d800e)))) (q (q (q (w 0x186c332800d030a 0xc2478031000e 0xe001825b0032 0x5fc16981d901f1) (w 0x53c252400780ba 0xecc0dc86f70206 0x2ad431286fd0e16 0x35a006c6c10002)) (q (w 0x400c810100ce 0x88c01084b48023 0x163c43685490bba 0xfb450d82a5098e) (w 0x2a402b4021874a 0x84008870b0dfa 0x2eec55a870b0016 0x437e800d0026))) (q (q (w 0x1b0431280190006 0x8cc08084a48017 0x22c086822d00ce 0x7c4001812507da) (w 0x2c12d80010016 0x3602e806e8017 0x1b62010c0010185 0xb343de81b50312)) (q (w 0x1d544e287b506d2 0x714597833501a6 0x156445785530fc2 0x9e419855b1092) (w 0x1d743b287ad0a39 0x400c86cb1482 0xa401385068053 0x20cc2ab844d0042))))) (q (q (q (q (w 0xc00c81030372 0x1e2a010cab50016 0x1b5431c86b50092 0x64c0008507004e) (w 0x6c0c985a90032 0x2ad4226800b0032 0xea010c0210026 0x18bc36580278102)) (q (w 0xb7c07285da805b 0xb340ae856f139a 0x27141ec830306d2 0xcd44f489ad17a2) (w 0x154c44881c5070e 0x22bc00a855b1092 0x560dc88330ab2 0x1b2c018c2950075))) (q (q (w 0x640dc80010c5e 0x18a401886c48067 0xc2118033002a 0x2ad401080190016) (w 0xc600081030372 0x2400381370029 0x102c01485db0a0e 0x154c2ab885f0062)) (q (w 0x40dc81031066 0x8400c800b0006 0x9c3624007956a 0x5601680d30c52) (w 0x1dbc01180710cb5 0x18e40ce8a4d0f16 0x170c00a86d50ec2 0x2ad400380130022)))) (q (q (q (w 0x2c00180190042 0x6c0c18018800f 0x4401580248023 0x1c00580190036) (w 0x12005c00704b6 0xc005810100ce 0x40504003800e 0x160008003008e)) (q (w 0x1bec00b80750071 0x1b0437e83c5074a 0x61400986690c4a 0x1e000800301fe) (w 0x11641be82b50291 0x407f801907da 0x4dc409874e8017 0xd1c11183d9077a))) (q (q (w 0x21241c5803d07f6 0x156c42f886d0f8a 0x4600985530aae 0xf1400f81c309bd) (w 0x18e43c5877d08ae 0x44419867d0daa 0x170c0c280130326 0x4023800a802b)) (q (w 0x1c55a80148017 0x2c00080ff0032 0xbca002c0050006 0x1c1c381870b026e) (w 0x176a003c6250d82 0x5633486fd0182 0xcac1ec80c70bd9 0x156c42483ff07f6))))))) (q (q (q (q (w 0x162400a88330066 0xe6c15c80190206 0xc07f8ab513e6 0x12d200ac0050002) (w 0x3c21d83b30bce 0x1bf4381870b00fa 0x6433486250d82 0x3e00080ff156a)) (q (w 0x217c1dc807b0441 0x154c0ec80e306b2 0x3c41980930bb6 0x407f8ab50032) (w 0x40c00a840b06a2 0x602007c001000a 0x140098001008e 0x412002c48f001e))) (q (q (w 0x1ba005c0030016 0x64003801300d6 0x2c00080ff000a 0x14cc46e8864800f) (w 0x3e0e28af500d6 0x1d3c1ef801d0cad 0xffc2fa83fb0c1e 0x156c424800f0766)) (q (w 0x43a007c0191066 0x3c31e8635026e 0x1444198b490aae 0x2c0028019001a) (w 0x1c00080ff156a 0xc0008036801b 0x3ec2a080e6801f 0x1e543be878b003a)))) (q (q (w 0x2040088ba31066 0x140078007156a 0x6400581930b86 0xc07f800d0026) (w 0x17d431a40038002 0x170c001863d0c72 0x3fc55a800b0032 0x2400680070002)) (w 0x41400080ff000a 0x3bc01780048003 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h55 h59 h61 h67 h73 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538730 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1303 18),Z2488,Z3902⟩,⟨Z522,(R Z1547 u96 96),(R u61 Z2918 61),(R Z3979 u124 124)⟩,⟨Z789,(R u34 Z1918 34),Z3434,(R Z4072 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2160 98),Z3686,(R Z4156 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),(R Z3923 u76 76)⟩,⟨Z622,(R u98 Z1742 98),Z2968,Z4017⟩,⟨(R u18 Z894 18),Z1997,Z3495,(R Z4099 u124 124)⟩,⟨Z1129,Z2228,Z3764,Z1129⟩⟩,⟨⟨Z320,Z1412,Z2664,Z3943⟩,⟨Z677,Z1799,(R u63 (R u61 Z3139 61) 63),(R Z4035 u96 96)⟩,⟨Z948,Z2041,Z3572,Z4119⟩,⟨Z1189,Z2285,Z3817,Z1189⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1496 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨(R (R Z750 u31 31) u47 47),Z1854,Z3321,Z4054⟩,⟨(R u82 Z999 82),Z2117,Z3632,(R (R Z4137 u112 112) u120 120)⟩,⟨(R Z1260 u9 9),Z2342,Z3861,(R Z1260 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1316 82),Z2525,Z3907⟩,⟨Z532,(R (R Z1630 u31 31) u64 64),(R u61 Z2931 61),(R Z3987 u96 96)⟩,⟨Z794,(R u98 Z1936 98),Z3449,(R Z4076 u96 96)⟩,⟨(R u18 Z1083 18),(R (R Z2191 u47 47) u59 59),Z3716,(R Z4162 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1388 u95 95),(R (R Z2616 u55 55) u59 59),(R Z3928 u76 76)⟩,⟨(R Z643 u9 9),Z1752,(R u126 Z2998 126),Z4022⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),Z3506,Z4106⟩,⟨(R (R Z1153 u31 31) u55 55),Z2233,Z3773,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z346,(R u61 Z1454 61),Z2683,Z3947⟩,⟨Z692,(R u34 Z1811 34),(R u128 (R u126 Z3215 126) 128),Z4040⟩,⟨(R (R Z964 u67 67) u81 81),Z2065,Z3579,(R Z4124 u112 112)⟩,⟨Z1197,Z2307,Z3829,Z1197⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1500,(R Z2778 u62 62),(R Z3966 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),Z1880,Z3327,Z4058⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),Z3639,Z4142⟩,⟨Z1268,Z2362,Z3865,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1328 82),Z2541,Z3913⟩,⟨Z557,(R u34 (R u1 Z1668 1) 34),Z2947,Z3997⟩,⟨Z805,(R u98 Z1943 98),Z3463,Z4083⟩,⟨(R u18 Z1094 18),Z2211,Z3745,(R u18 Z1094 18)⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z3932 u76 76)⟩,⟨(R u73 Z650 73),Z1770,(R (R Z3093 u59 59) u64 64),Z4026⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2016,Z3539,(R Z4110 u120 120)⟩,⟨(R Z1176 u95 95),Z2241,Z3789,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u61 Z1466 61),(R u61 Z2708 61),(R Z3952 u112 112)⟩,⟨Z709,(R u98 Z1826 98),(R u128 (R u126 Z3219 126) 128),Z4044⟩,⟨(R u18 Z971 18),Z2093,Z3613,Z4128⟩,⟨Z1211,(R (R Z2323 u111 111) u125 125),Z3833,Z1211⟩⟩,⟨⟨Z471,Z1512,Z2872,Z3971⟩,⟨Z778,(R (R Z1900 u69 69) u97 97),Z3337,Z4062⟩,⟨Z1023,(R u34 Z2135 34),Z3651,(R Z4146 u120 120)⟩,⟨(R u73 Z1277 73),(R u126 Z2374 126),Z3872,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1341,(R u34 (R u18 Z2561 18) 34),(R Z3918 u76 76)⟩,⟨Z590,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1979 u47 47) u55 55),Z3488,Z4091⟩,⟨(R u82 Z1108 82),(R (R Z2222 u111 111) u123 123),Z3760,(R u82 Z1108 82)⟩⟩,⟨⟨Z316,Z1400,Z2647,(R (R Z3936 u76 76) u120 120)⟩,⟨(R u73 Z657 73),Z1789,(R u63 (R u61 Z3135 61) 63),(R Z4030 u120 120)⟩,⟨Z936,Z2021,Z3553,(R Z4115 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3800,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z401,Z1479,Z2733,Z3956⟩,⟨Z735,(R u98 Z1837 98),(R u126 Z3223 126),(R Z4048 u124 124)⟩,⟨(R u18 Z983 18),Z2102,Z3617,(R Z4133 u112 112)⟩,⟨Z1235,Z2329,Z3849,Z1235⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R u126 Z1535 126),(R (R Z2883 u55 55) u64 64),Z3975⟩,⟨Z784,(R u34 Z1910 34),Z3399,(R Z4068 u96 96)⟩,⟨Z1053,(R u98 Z2151 98),Z3672,(R Z4150 u124 124)⟩,⟨(R u18 Z1293 18),(R (R Z2456 u47 47) u64 64),Z3896,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u18 Z1305 18),Z2499,(R Z3903 u96 96)⟩,⟨Z529,Z1617,(R u61 Z2919 61),Z3981⟩,⟨Z790,(R u34 Z1922 34),Z3437,(R Z4073 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2163 98),Z3688,(R Z4158 u120 120)⟩⟩,⟨⟨Z247,(R (R Z1366 u31 31) u59 59),Z2594,(R Z3924 u76 76)⟩,⟨Z632,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2969,Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3496,Z4103⟩,⟨Z1135,Z2229,Z3765,Z1135⟩⟩,⟨⟨Z334,Z1413,Z2665,Z3944⟩,⟨Z678,(R u34 Z1800 34),(R u63 (R u61 Z3140 61) 63),Z4036⟩,⟨Z950,Z2044,Z3575,(R Z4120 u120 120)⟩,⟨Z1190,(R u61 Z2286 61),Z3823,Z1190⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1497 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3963⟩,⟨Z761,Z1856,Z3324,Z4055⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3633,(R Z4138 u112 112)⟩,⟨Z1262,Z2344,Z3862,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R (R Z2537 u81 81) u97 97),Z3908⟩,⟨(R u73 Z550 73),(R (R Z1631 u31 31) u64 64),Z2932,Z3989⟩,⟨Z795,(R u98 Z1937 98),Z3452,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 Z1087 18),(R (R Z2193 u47 47) u59 59),Z3719,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R Z3929 u76 76)⟩,⟨(R u73 Z645 73),Z1763,(R Z3015 u124 124),Z4023⟩,⟨(R u82 Z910 82),Z2011,Z3517,Z4107⟩,⟨(R (R Z1154 u31 31) u55 55),Z2235,Z3774,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u61 Z1456 61),(R (R Z2699 u120 120) u124 124),Z3949⟩,⟨Z694,(R u34 Z1812 34),(R u128 (R u126 Z3216 126) 128),(R Z4041 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),Z2076,Z3593,Z4125⟩,⟨Z1199,Z2309,Z3830,Z1199⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1501,(R u126 Z2787 126),Z3967⟩,⟨(R (R Z775 u95 95) u111 111),Z1881,Z3328,Z4059⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),Z3641,Z4143⟩,⟨(R u73 Z1271 73),(R u126 Z2363 126),Z3866,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),(R Z3914 u120 120)⟩,⟨Z571,(R u34 (R u1 Z1669 1) 34),Z2948,(R Z3999 u112 112)⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u98 Z1948 98),Z3464,(R Z4085 u112 112)⟩,⟨(R u18 Z1095 18),(R (R Z2217 u111 111) u123 123),Z3756,(R u18 Z1095 18)⟩⟩,⟨⟨Z310,Z1394,(R (R Z2642 u119 119) u123 123),(R Z3933 u76 76)⟩,⟨(R u73 Z651 73),Z1777,(R (R Z3094 u59 59) u64 64),Z4027⟩,⟨Z917,Z2017,Z3540,Z4111⟩,⟨(R (R Z1177 u95 95) u119 119),Z2242,Z3791,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z362,(R u61 Z1467 61),(R u61 Z2709 61),Z3953⟩,⟨Z720,(R u98 Z1827 98),(R u126 Z3220 126),Z4045⟩,⟨(R u18 Z972 18),Z2096,Z3614,(R Z4129 u120 120)⟩,⟨Z1214,(R (R Z2325 u111 111) u125 125),Z3842,Z1214⟩⟩,⟨⟨Z472,Z1514,Z2878,(R Z3972 u112 112)⟩,⟨Z780,(R (R Z1901 u69 69) u97 97),Z3339,(R Z4063 u124 124)⟩,⟨Z1025,(R u34 Z2137 34),Z3661,Z4147⟩,⟨(R u73 Z1280 73),(R Z2377 u112 112),Z3875,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1349,(R u98 (R u82 Z2577 82) 98),(R Z3919 u76 76)⟩,⟨Z618,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1982 u47 47) u55 55),Z3489,Z4093⟩,⟨(R u82 Z1109 82),Z2223,Z3761,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,Z1401,Z2652,(R Z3937 u76 76)⟩,⟨Z660,(R (R Z1794 u67 67) u97 97),(R u63 (R u61 Z3136 61) 63),Z4031⟩,⟨Z938,Z2025,Z3559,Z4116⟩,⟨Z1182,Z2276,Z3810,Z1182⟩⟩,⟨⟨Z403,Z1481,Z2736,(R Z3957 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),(R u126 (R Z3228 u125 125) 126),(R Z4050 u96 96)⟩,⟨(R u18 Z985 18),(R u73 Z2103 73),Z3618,(R Z4134 u112 112)⟩,⟨Z1236,Z2330,Z3854,Z1236⟩⟩,⟨⟨Z512,(R u126 Z1536 126),(R (R Z2884 u55 55) u64 64),Z3976⟩,⟨Z785,(R u34 Z1911 34),Z3418,(R Z4069 u96 96)⟩,⟨Z1058,(R u98 Z2154 98),Z3680,Z4153⟩,⟨(R u18 Z1297 18),(R (R Z2458 u47 47) u64 64),Z3897,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u18 Z1306 18),Z2511,Z3904⟩,⟨Z530,(R (R Z1628 u31 31) u64 64),Z2922,Z3983⟩,⟨Z792,Z1929,Z3439,(R Z4074 u96 96)⟩,⟨Z1076,Z2166,Z3704,Z4159⟩⟩,⟨⟨Z256,(R (R Z1367 u31 31) u59 59),Z2604,(R (R Z3925 u76 76) u96 96)⟩,⟨Z633,Z1746,(R Z2990 u62 62),(R Z4019 u96 96)⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),Z3498,Z4104⟩,⟨Z1141,Z2230,Z3769,Z1141⟩⟩,⟨⟨Z335,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2670,Z3945⟩,⟨Z681,(R u34 Z1801 34),(R (R u61 Z3149 61) u62 62),Z4038⟩,⟨Z952,(R (R Z2063 u112 112) u120 120),Z3577,Z4121⟩,⟨Z1191,(R u61 Z2295 61),Z3826,Z1191⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1498 u125 125),(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨(R Z772 u111 111),Z1867,Z3325,(R Z4056 u112 112)⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),Z3635,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1265,(R Z2354 u62 62),Z3863,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),(R (R Z2538 u81 81) u97 97),(R Z3909 u112 112)⟩,⟨(R u73 Z551 73),(R u34 (R u1 Z1663 1) 34),(R Z2936 u59 59),Z3993⟩,⟨Z796,(R u98 Z1938 98),Z3460,Z4079⟩,⟨(R u18 Z1088 18),(R (R Z2195 u47 47) u59 59),Z3721,(R Z4165 u124 124)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R Z3930 u76 76)⟩,⟨Z647,Z1764,Z3091,Z4024⟩,⟨(R u82 Z912 82),Z2013,Z3525,Z4108⟩,⟨(R (R Z1155 u31 31) u55 55),Z2236,Z3784,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u61 Z1457 61),Z2700,Z3950⟩,⟨Z695,(R u34 Z1813 34),(R u128 (R u126 Z3217 126) 128),Z4042⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2089 u9 9),Z3594,Z4126⟩,⟨Z1200,Z2311,Z3831,Z1200⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1502,(R u126 Z2788 126),Z3969⟩,⟨(R (R Z776 u95 95) u111 111),Z1886,Z3333,Z4060⟩,⟨(R u82 Z1011 82),(R u34 Z2132 34),Z3642,Z4144⟩,⟨(R u73 Z1273 73),Z2364,Z3868,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z572,(R u34 Z1723 34),Z2958,Z4002⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1955,Z3465,Z4087⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3758,(R u82 Z1103 82)⟩⟩,⟨⟨Z314,Z1395,(R (R Z2645 u119 119) u123 123),(R Z3934 u76 76)⟩,⟨Z654,Z1778,(R (R Z3096 u59 59) u64 64),Z4028⟩,⟨Z922,Z2019,Z3542,(R Z4112 u124 124)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2272 u76 76) u112 112) u124 124),Z3792,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z377,(R Z1468 u31 31),(R u61 Z2720 61),Z3954⟩,⟨Z722,(R u98 Z1828 98),(R u126 Z3221 126),(R Z4046 u120 120)⟩,⟨(R u18 Z981 18),(R u73 Z2097 73),Z3615,Z4130⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2326 u111 111) u125 125),Z3847,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z1525 u62 62),(R (R Z2880 u55 55) u64 64),Z3973⟩,⟨Z781,(R (R Z1903 u69 69) u97 97),Z3341,(R Z4065 u96 96)⟩,⟨Z1048,(R u98 Z2145 98),Z3665,Z4148⟩,⟨Z1288,Z2446,Z3881,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1355,(R u98 (R u82 Z2583 82) 98),(R Z3920 u76 76)⟩,⟨Z620,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1983 u47 47) u55 55),Z3491,(R Z4095 u120 120)⟩,⟨(R u82 Z1113 82),Z2224,Z3762,(R u82 Z1113 82)⟩⟩,⟨⟨Z318,Z1404,Z2653,(R (R Z3938 u76 76) u124 124)⟩,⟨(R u73 Z663 73),(R (R Z1795 u67 67) u97 97),(R u63 (R u61 Z3137 61) 63),(R Z4032 u124 124)⟩,⟨Z940,Z2028,Z3560,Z4117⟩,⟨Z1184,(R u61 Z2282 61),Z3813,Z1184⟩⟩,⟨⟨Z404,Z1490,Z2745,Z3958⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1841 98),Z3317,Z4051⟩,⟨(R u82 Z997 82),(R u73 Z2106 73),Z3619,(R Z4135 u112 112)⟩,⟨Z1239,Z2331,Z3858,Z1239⟩⟩,⟨⟨Z518,(R u126 Z1545 126),Z2912,(R Z3977 u120 120)⟩,⟨Z786,(R u34 Z1916 34),Z3420,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1064,(R u98 Z2157 98),Z3683,(R Z4154 u120 120)⟩,⟨(R u18 Z1299 18),(R (R Z2459 u47 47) u64 64),Z3900,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u18 Z1308 18),Z2513,Z3906⟩,⟨Z531,(R (R Z1629 u31 31) u64 64),(R u61 Z2929 61),Z3985⟩,⟨Z793,(R u98 Z1932 98),Z3445,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u18 Z1081 18),Z2170,Z3706,(R Z4160 u124 124)⟩⟩,⟨⟨Z289,Z1375,(R (R Z2615 u55 55) u59 59),(R Z3926 u76 76)⟩,⟨Z634,Z1751,(R u126 Z2997 126),Z4020⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z3500,(R Z4105 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2231,Z3771,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z336,Z1447,Z2671,(R Z3946 u96 96)⟩,⟨Z690,(R u34 Z1810 34),(R u128 (R u126 Z3214 126) 128),Z4039⟩,⟨Z961,Z2064,Z3578,(R Z4122 u124 124)⟩,⟨Z1192,(R u61 Z2296 61),Z3828,Z1192⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1499 u95 95) u125 125),Z2753,Z3965⟩,⟨(R (R Z773 u95 95) u111 111),Z1877,Z3326,Z4057⟩,⟨(R u82 Z1008 82),(R u34 Z2125 34),Z3637,Z4141⟩,⟨(R u73 Z1267 73),(R u126 Z2361 126),Z3864,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),(R (R Z2539 u81 81) u97 97),Z3912⟩,⟨(R u73 Z554 73),(R u34 (R u1 Z1666 1) 34),Z2946,Z3995⟩,⟨Z797,(R u98 Z1942 98),Z3462,Z4081⟩,⟨(R u18 Z1089 18),(R (R Z2196 u47 47) u59 59),Z3724,(R u18 Z1089 18)⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),Z2636,(R (R Z3931 u76 76) u112 112)⟩,⟨Z648,Z1768,(R (R Z3092 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u82 Z914 82),Z2014,Z3536,Z4109⟩,⟨Z1167,Z2240,Z3787,Z1167⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u61 Z1465 61),(R u61 Z2705 61),Z3951⟩,⟨Z703,(R u34 Z1815 34),(R u128 (R u126 Z3218 126) 128),Z4043⟩,⟨Z970,Z2091,Z3602,Z4127⟩,⟨Z1202,Z2320,Z3832,Z1202⟩⟩,⟨⟨(R u73 Z455 73),Z1503,(R Z2802 u120 120),Z3970⟩,⟨Z777,Z1892,Z3335,(R Z4061 u120 120)⟩,⟨(R u82 Z1012 82),(R u34 Z2134 34),Z3644,(R Z4145 u120 120)⟩,⟨Z1274,(R u126 Z2365 126),Z3869,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),(R Z3916 u124 124)⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3467,Z4088⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3759,(R u82 Z1107 82)⟩⟩,⟨⟨Z315,Z1399,(R (R Z2646 u119 119) u123 123),(R Z3935 u76 76)⟩,⟨(R u73 Z656 73),Z1780,(R Z3097 u64 64),Z4029⟩,⟨Z935,Z2020,Z3543,Z4114⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2274 u76 76) u112 112) u124 124),Z3794,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z378,Z1478,Z2732,Z3955⟩,⟨Z724,(R u98 Z1836 98),(R u126 Z3222 126),Z4047⟩,⟨(R u18 Z982 18),(R u73 Z2100 73),Z3616,(R Z4131 u124 124)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2328 u111 111) u125 125),Z3848,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u126 Z1533 126),(R (R Z2881 u55 55) u64 64),Z3974⟩,⟨Z783,Z1905,Z3395,(R Z4067 u96 96)⟩,⟨Z1051,(R u98 Z2148 98),Z3670,(R Z4149 u124 124)⟩,⟨(R u18 Z1290 18),Z2453,(R Z3895 u76 76),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3922 u76 76)⟩,⟨Z621,(R u98 Z1739 98),Z2965,(R Z4013 u124 124)⟩,⟨(R u18 Z891 18),(R (R Z1984 u47 47) u55 55),Z3493,Z4097⟩,⟨(R u82 Z1115 82),Z2226,Z3763,(R u82 Z1115 82)⟩⟩,⟨⟨Z319,Z1407,Z2655,Z3940⟩,⟨Z671,(R (R Z1796 u67 67) u97 97),(R u63 (R u61 Z3138 61) 63),Z4034⟩,⟨Z941,Z2031,Z3561,Z4118⟩,⟨Z1187,(R u61 Z2284 61),Z3816,Z1187⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1495 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,Z3318,Z4053⟩,⟨(R u82 Z998 82),(R u73 Z2109 73),Z3620,(R Z4136 u112 112)⟩,⟨Z1248,Z2333,Z3860,Z1248⟩⟩,⟨⟨Z519,(R u126 Z1546 126),(R u61 Z2917 61),Z3978⟩,⟨Z787,(R u34 Z1917 34),Z3432,(R Z4071 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2158 98),Z3684,Z4155⟩,⟨(R u18 Z1302 18),(R (R Z2460 u47 47) u64 64),Z3901,(R u18 Z1302 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
