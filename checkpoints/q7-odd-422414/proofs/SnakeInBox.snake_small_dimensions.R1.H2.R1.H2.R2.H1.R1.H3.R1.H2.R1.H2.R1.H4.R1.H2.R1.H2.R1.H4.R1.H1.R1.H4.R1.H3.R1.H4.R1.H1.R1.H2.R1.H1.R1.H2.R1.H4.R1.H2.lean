import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138554169589866) (lf 155655) (lf 155655)) (lf 63225878470707) (lf 15101255833) (lf 3482023)) (node (lf 14161240211) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3359055)) (node (lf 120409073868947) (lf 14027399367) (lf 1925227) (lf 3309941)) (node (lf 1384489) (lf 62127843434569) (lf 2007157) (lf 117658348077086))) (node (node (lf 13355835527) (lf 4094074931) (lf 1794139) (lf 3178789)) (node (lf 47832446984211) (lf 139100906021021) (lf 106390194929471084095471648) (lf 3391835)) (node (lf 18144022421519) (lf 129207314784459) (lf 62129722712109) (lf 3441023)) (node (lf 7181000715) (lf 63227757764691) (lf 139104933028053) (lf 131953610063926))) (node (node (lf 11476787339) (lf 12282388631) (lf 120960977551514) (lf 3162419)) (node (lf 118208171532423) (lf 178126521466952) (lf 1612345848116297798) (lf 3359079)) (node (lf 53328528793629) (lf 7315529805) (lf 139104127393965) (lf 1982578)) (node (lf 12684992683) (lf 133605092909203) (lf 14020102025498824769596) (lf 126457662455886))) (node (node (lf 9961593097067773902854) (lf 33539064487963) (lf 123709890977949) (lf 3506497)) (node (lf 50031738740763) (lf 127007486189767) (lf 66528037642281) (lf 3244397)) (node (lf 1417385) (lf 44535523106831) (lf 132506722107568) (lf 138548666662936)) (node (lf 401453) (lf 1761367) (lf 1056893) (lf 133055537627226)))) (node (node (node (node (lf 1204363) (lf 136355683172466) (lf 1204363) (lf 1204363)) (lf 11289920813158069854226) (lf 16711950549) (lf 3211535)) (node (lf 117108525703317) (lf 4094124061) (lf 6510338127) (lf 3211601)) (node (lf 1286173) (lf 15638077641) (lf 1630362445917274154) (lf 3424633)) (node (lf 401449) (lf 12396716465226540220488) (lf 68727329415253) (lf 128653464518686))) (node (node (lf 92919001325703) (lf 7852236853) (lf 50033349713947) (lf 3309861)) (node (lf 47832446984199) (lf 1135011022429913260) (lf 1859683) (lf 3195229)) (node (lf 10551960966121102950414) (lf 120410416439435) (lf 68727060930605) (lf 1245208)) (node (lf 129204227498123) (lf 63227757748243) (lf 1117027414004367540) (lf 117660227125306))) (node (node (lf 13624500363) (lf 450613) (lf 53332555817037) (lf 3424567)) (node (lf 7895918115861830975622) (lf 14228750536) (lf 128108608643271) (lf 3539303)) (node (lf 2214830105) (lf 15906480331) (lf 1974385) (lf 86871619387416)) (node (lf 15906250925) (lf 1089990970819895442) (lf 139104127525053) (lf 136353267253326))) (node (node (lf 1204243) (lf 1414163272303001642) (lf 121510733389981) (lf 3195205)) (node (lf 85232590831888008332066826) (lf 127008023109831) (lf 136905372803303) (lf 3375473)) (node (lf 1368103) (lf 12322848423588720590862) (lf 1666395641519816786) (lf 113260167282716)) (node (lf 925745) (lf 1540282755446259734) (lf 8657969249) (lf 128657893703776)))) (node (node (node (lf 2617368583) (lf 133602810945683) (lf 15101141145) (lf 3293467)) (node (lf 17044108140563) (lf 68723570860061) (lf 6376087583) (lf 3293523)) (node (lf 6936696433977169445004) (lf 50033081278475) (lf 129207851638955) (lf 3375485)) (node (lf 15637749927) (lf 132505178595529) (lf 13724918087124272185396) (lf 138549069316126))) (node (node (lf 5033287691) (lf 16443154581) (lf 12765570287405265141786) (lf 3309863)) (node (lf 87421443301511) (lf 12483739806) (lf 194621209395299) (lf 3408225)) (node (lf 10805829787) (lf 981897982156300426) (lf 139104396091627) (lf 1523770)) (node (lf 1417261) (lf 120410953392339) (lf 1693423836756607080) (lf 128655343566906))) (node (node (lf 1171471) (lf 434201) (lf 68725987057749) (lf 3391803)) (node (lf 17044376608787) (lf 56630687899719) (lf 127558852821158) (lf 3342697)) (node (lf 88521357631641) (lf 14027432077) (lf 13577380161132188991568) (lf 117657945423896)) (node (lf 3288686607) (lf 7852499029) (lf 139104060407996) (lf 128657222615126))) (node (node (lf 3422773267) (lf 12685107379) (lf 139103322218701) (lf 3162439)) (node (lf 102814874558611) (lf 963883583378350214) (lf 136904835915945) (lf 3506545)) (node (lf 6912663591) (lf 114363102478534) (lf 134706483716307) (lf 128653330300956)) (node (lf 16107577516) (lf 14430036119) (lf 3187075) (lf 138553498501216)))) (node (node (node (lf 4765048839) (lf 1089971177462849682) (lf 1117015867253227672) (lf 3440927)) (node (lf 47830836387863) (lf 103916399665309) (lf 1843297) (lf 3473751)) (node (lf 8117414155484147122316) (lf 12175328519691929477130) (lf 1062978719843958954) (lf 3539325)) (node (lf 7181017131) (lf 1008921229322191048) (lf 136905641320661) (lf 119858981978166))) (node (node (lf 10403029131) (lf 3691307031) (lf 120410684874907) (lf 3408175)) (node (lf 118209782161559) (lf 401441) (lf 16242262243) (lf 3539297)) (node (lf 720663361889681550) (lf 5436448843) (lf 139104127639725) (lf 1835104)) (node (lf 4094042157) (lf 120410819158163) (lf 68727329366109) (lf 138550948364346))) (node (node (lf 2080497671) (lf 991257) (lf 105181121531399715324264476) (lf 3350935)) (node (lf 32437673615379) (lf 56630687883271) (lf 66528037642343) (lf 3457387)) (node (lf 88521290514584) (lf 8707854109071898132620) (lf 132507057856721) (lf 128653061865496)) (node (lf 166029477363726) (lf 1810645) (lf 25636634718) (lf 123159932829786))) (node (node (lf 10403111059) (lf 103916399648923) (lf 139103053652125) (lf 3162443)) (node (lf 120409073885339) (lf 5436416071) (lf 136904835670185) (lf 3424627)) (node (lf 127004935774343) (lf 113813011087502) (lf 134156727894226) (lf 138548935098396)) (node (lf 63225610018867) (lf 16711868629) (lf 3293443) (lf 136354877866086))))) (node (node (node (node (node (lf 141838208024582) (lf 133057014022256) (lf 141838208024582) (lf 141838208024582)) (lf 63225610002451) (lf 16711868617) (lf 3514795)) (node (lf 14161436819) (lf 1548349) (lf 9298167940976408625308) (lf 3457359)) (node (lf 120409073868939) (lf 1646791) (lf 59930564976683) (lf 3342709)) (node (lf 3288670247) (lf 62128917192783) (lf 68727597867123) (lf 119857371365406))) (node (node (lf 11208417415) (lf 7852171315) (lf 51133398278219) (lf 3195173)) (node (lf 30238650327047) (lf 139100905971869) (lf 12987084341976450596896) (lf 3473755)) (node (lf 17044242358287) (lf 120410282221707) (lf 68726792478797) (lf 3473791)) (node (lf 58827831861259) (lf 63227623530515) (lf 139104933028021) (lf 136351656640566))) (node (node (lf 13624270987) (lf 100617327796375) (lf 120410617757850) (lf 3277107)) (node (lf 118209782210711) (lf 1679561) (lf 1612345848116297766) (lf 3424615)) (node (lf 2214846489) (lf 7315628109) (lf 1080994218401956012) (lf 2031736)) (node (lf 15906218155) (lf 133605361344659) (lf 14020102025498287898684) (lf 128656685744206))) (node (node (lf 113810124955787) (lf 33539064422427) (lf 139103053766869) (lf 3522881)) (node (lf 50031738707987) (lf 113812943986823) (lf 13282160193960348811304) (lf 3309933)) (node (lf 1482921) (lf 43435743043599) (lf 1990771) (lf 86871887822876)) (node (lf 7583703085) (lf 47834326425623) (lf 8658034801) (lf 136354072559706)))) (node (node (node (node (lf 9799024774) (lf 138554706460786) (lf 9799024774) (lf 9799024774)) (lf 11289920815357093109778) (lf 15101239449) (lf 3211543)) (node (lf 954862087250813074) (lf 8389107771) (lf 6510338079) (lf 3260753)) (node (lf 85837127663781805736280084) (lf 1908937) (lf 1630361895557480490) (lf 3449251)) (node (lf 7046832169) (lf 123709085573325) (lf 68727329415221) (lf 131951999451166))) (node (node (lf 1138699) (lf 12685058227) (lf 12765570287955625001034) (lf 3326245)) (node (lf 84023517546404981246148614) (lf 1532087) (lf 63229100089443) (lf 3244381)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 13429734148749316948012) (lf 1277980)) (node (lf 129205167022219) (lf 63228026183699) (lf 1135041812513849524) (lf 119859250413626))) (node (node (lf 7453250302387237781643) (lf 450601) (lf 68725987057755) (lf 3522871)) (node (lf 1677893641) (lf 1630279) (lf 128108608643239) (lf 3178857)) (node (lf 53328528777241) (lf 13758980237) (lf 62129722695761) (lf 100065759117336)) (node (lf 15906349229) (lf 1744981) (lf 139104597410012) (lf 138552290541646))) (node (node (lf 1812127763) (lf 1414163272303001626) (lf 139103053766813) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 118211393151111) (lf 132506789404873) (lf 3408241)) (node (lf 3691323431) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 7583703085) (lf 12617996332616565440534) (lf 1056881) (lf 131956428636256)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 16711950489) (lf 3375389)) (node (lf 47830433718291) (lf 8389107765) (lf 6376054863) (lf 3359063)) (node (lf 8117288054694580748428) (lf 58829979607051) (lf 129758144512202) (lf 3391869)) (node (lf 15637815465) (lf 132506252353743) (lf 13724936101522781667380) (lf 102266795671606))) (node (node (lf 2885902347) (lf 1499191) (lf 121510733439179) (lf 3162411)) (node (lf 118208171548823) (lf 499761) (lf 133606435250403) (lf 3440993)) (node (lf 10805829783) (lf 1053955576194228362) (lf 132507057873101) (lf 1687630)) (node (lf 3288703019) (lf 133605092925651) (lf 16712114409) (lf 131953878499386))) (node (node (lf 2080497675) (lf 991285) (lf 68725987057741) (lf 3473723)) (node (lf 32437673631771) (lf 56630687948871) (lf 127558852591782) (lf 3359083)) (node (lf 123705863954589) (lf 15906611405) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 3288653839) (lf 1745107) (lf 1139544861982818492) (lf 133055269191766))) (node (node (lf 5570256915) (lf 12685107371) (lf 123709890863261) (lf 3211591)) (node (lf 120407060603027) (lf 1035941177416278150) (lf 136905372803273) (lf 3539313)) (node (lf 6912532487) (lf 936862535504150670) (lf 134706483716275) (lf 131951865233436)) (node (lf 16107577512) (lf 118211661586583) (lf 3195139) (lf 128658296356966)))) (node (node (node (lf 13355786375) (lf 1089973376486105234) (lf 1117010369560772760) (lf 3473695)) (node (lf 47832447000599) (lf 139100906021045) (lf 53332555735073) (lf 3490135)) (node (lf 8117414157133615890572) (lf 120410416455883) (lf 129207784521898) (lf 3359103)) (node (lf 58827831877675) (lf 1080987069898653896) (lf 136905641320629) (lf 123157516910646))) (node (node (lf 11476770955) (lf 30239992635415) (lf 120960977617098) (lf 3457327)) (node (lf 118208171532435) (lf 1441222253529661472) (lf 1892455) (lf 3162467)) (node (lf 1318945) (lf 6241755211) (lf 130307900154029) (lf 1884262)) (node (lf 7315267629) (lf 133604958691475) (lf 68727329235005) (lf 117661569302606))) (node (node (lf 43432789794823) (lf 11511308763640348606488) (lf 123709890978005) (lf 3375425)) (node (lf 50029859659795) (lf 12027664488512367419398) (lf 62129454243913) (lf 3506539)) (node (lf 123156108132504) (lf 1695823) (lf 132506990739664) (lf 131951596797976)) (node (lf 166029477330958) (lf 2007253) (lf 8658067577) (lf 126458467762266))) (node (node (lf 12013723795) (lf 12550824107) (lf 9298167940976811344076) (lf 3244363)) (node (lf 120407194820755) (lf 7047028807) (lf 1080992019110232232) (lf 3178869)) (node (lf 127005875298439) (lf 1712209) (lf 134156727894194) (lf 100066161770526)) (node (lf 63225878454323) (lf 14430150809) (lf 3326211) (lf 138553901154406))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 63225878437907) (lf 14430052505) (lf 3547567)) (node (lf 29139004497941) (lf 4094124085) (lf 6510338139) (lf 3490127)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 1630362445917470794) (lf 3252619)) (node (lf 335911) (lf 62128917192781) (lf 66528306159701) (lf 123155906297886))) (node (node (lf 13355901063) (lf 499765) (lf 51133398278171) (lf 3227941)) (node (lf 47830836371463) (lf 139100905906333) (lf 15101304993) (lf 3490139)) (node (lf 10551960966121102983190) (lf 129206375243915) (lf 68726792478765) (lf 3506559)) (node (lf 10994736881380184383498) (lf 63228026216531) (lf 139104664330421) (lf 138550679928886))) (node (node (lf 11476885643) (lf 12282290327) (lf 1810525) (lf 3309875)) (node (lf 118209782145159) (lf 1745097) (lf 1612345848116068390) (lf 3457383)) (node (lf 53328528793625) (lf 14027432139) (lf 1135037413930401964) (lf 2064508)) (node (lf 12685025453) (lf 981902380739747986) (lf 139104664527069) (lf 131955220676686))) (node (node (lf 113810124955783) (lf 32439015923739) (lf 121510733455517) (lf 3547567)) (node (lf 50031738707979) (lf 127008023060679) (lf 13282196222757367775272) (lf 3342701)) (node (lf 1482925) (lf 12322848423588720623686) (lf 64329148424243) (lf 100066027552796)) (node (lf 401449) (lf 1540282755446358086) (lf 8658034785) (lf 138553095848026)))) (node (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 16711852185) (lf 3162395)) (node (lf 954862087519248530) (lf 68723570860085) (lf 6376087639) (lf 3342673)) (node (lf 103914654638235) (lf 1663051) (lf 130307900334283) (lf 3187075)) (node (lf 860201) (lf 132505178595533) (lf 68727597867093) (lf 133051511095326))) (node (node (lf 1812062219) (lf 16443154611) (lf 12765570287955625000986) (lf 3162407)) (node (lf 87421443301523) (lf 1532063) (lf 194620672491619) (lf 3318163)) (node (lf 88521357615255) (lf 129207314768011) (lf 13429788191944845393964) (lf 1294366)) (node (lf 102266125508746) (lf 12470512451469814947858) (lf 1135043461982617780) (lf 123157785346106))) (node (node (lf 94568470126730) (lf 450585) (lf 53332555816989) (lf 3211577)) (node (lf 720660063086346376) (lf 47834058006599) (lf 127008828350631) (lf 3211625)) (node (lf 6509830173) (lf 14832771277) (lf 62129722695729) (lf 102264782405656)) (node (lf 15906218125) (lf 6241820755) (lf 139104597409980) (lf 119861129461846))) (node (node (lf 3422740499) (lf 1414163272302936090) (lf 139103322218709) (lf 3293509)) (node (lf 102815008792731) (lf 127007486173319) (lf 132506789404841) (lf 3457393)) (node (lf 6912548903) (lf 114912858300615) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 7583703081) (lf 14430134471) (lf 1056865) (lf 133055940280416)))) (node (node (node (lf 2617434119) (lf 133603213598867) (lf 16711753881) (lf 3359007)) (node (lf 17044108140551) (lf 8389107757) (lf 6376054815) (lf 3408215)) (node (lf 8117414157133615939732) (lf 12175256455500821782538) (lf 129758144512170) (lf 3416479)) (node (lf 1400875) (lf 132506252353741) (lf 13724936103172250435636) (lf 113261912113206))) (node (node (lf 5033385995) (lf 3691405351) (lf 121510733439131) (lf 3309867)) (node (lf 100615582834823) (lf 499745) (lf 15705358563) (lf 3490145)) (node (lf 10805829775) (lf 1053962173263995018) (lf 132507057873069) (lf 1753174)) (node (lf 4094009387) (lf 118211795902611) (lf 16712106216) (lf 133053390143546))) (node (node (lf 43432789794827) (lf 335897) (lf 68725987057693) (lf 3506491)) (node (lf 50029859676187) (lf 47834057990151) (lf 127008761233574) (lf 3391851)) (node (lf 123705863954585) (lf 14832738445) (lf 13577380161132188794928) (lf 123155503644696)) (node (lf 2886000655) (lf 14832804051) (lf 1139544861982818492) (lf 136353804124246))) (node (node (lf 5570453523) (lf 12685107355) (lf 139103322218653) (lf 3342663)) (node (lf 102814874558603) (lf 1035945575462789254) (lf 136905372803241) (lf 3359091)) (node (lf 10847144912192706764806) (lf 114363102478478) (lf 134706483585203) (lf 133051376877596)) (node (lf 1466419) (lf 118211594469526) (lf 3227907) (lf 131956831289446)))) (node (node (node (lf 10134610055) (lf 1482805) (lf 1117015867253129368) (lf 3490079)) (node (lf 30238650327059) (lf 103916399599773) (lf 12987084341976450695248) (lf 3539287)) (node (lf 1302559) (lf 129206509478091) (lf 1941613) (lf 3383707)) (node (lf 3959775243) (lf 1728595) (lf 139104664576213) (lf 126456051843126))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 990912328639266970) (lf 3506479)) (node (lf 118209782145171) (lf 630857) (lf 57731273482279) (lf 3309923)) (node (lf 18144022470681) (lf 7315497035) (lf 139104396091597) (lf 1917034)) (node (lf 7315365933) (lf 133605361377491) (lf 14020102025498824900700) (lf 119860592590926))) (node (node (lf 5301723143) (lf 1531963) (lf 123709890977997) (lf 3408193)) (node (lf 32437673615371) (lf 12027736546106405347334) (lf 62129454243881) (lf 3539307)) (node (lf 368681) (lf 44535523139655) (lf 132506990739632) (lf 133051108442136)) (node (lf 166029074677774) (lf 16443482325) (lf 8658067569) (lf 128657491050586))) (node (node (lf 14161207443) (lf 12550824091) (lf 8265136760400524181660) (lf 3293515)) (node (lf 120407194820747) (lf 7047094345) (lf 1117020816129196200) (lf 3228021)) (node (lf 100066833784966) (lf 53331750412365) (lf 134156727763122) (lf 102265185058846)) (node (lf 63225475784723) (lf 15101255881) (lf 3350935) (lf 131957099724906))))) (node (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 11289668611578937106450) (lf 16711868569) (lf 3383707)) (node (lf 46731190542357) (lf 4094124077) (lf 6510338135) (lf 3539279)) (node (lf 8043618172539877081226) (lf 1712329) (lf 1630362445917470762) (lf 3375481)) (node (lf 7046766631) (lf 62128917192777) (lf 66528306159669) (lf 126454441230366))) (node (node (lf 13356032135) (lf 958517) (lf 51133398212635) (lf 3260709)) (node (lf 47832447049751) (lf 851282596235411612) (lf 123709823778976) (lf 3178845)) (node (lf 10551960966121102983182) (lf 129207314800843) (lf 68727060930637) (lf 3539327)) (node (lf 129205167038635) (lf 50033618214931) (lf 1135043461982863540) (lf 113262180548666))) (node (node (lf 13624369291) (lf 100617260679318) (lf 53332555817045) (lf 3326259)) (node (lf 6715326495144419672198) (lf 1745101) (lf 1612345298024710182) (lf 3506535)) (node (lf 6509830175) (lf 14832738507) (lf 1135039063399170220) (lf 85772107743256)) (node (lf 11879686285) (lf 1089988771796639890) (lf 139104664527037) (lf 133054732320846))) (node (node (lf 86871016292486) (lf 11584825526706189451290) (lf 139103053766861) (lf 3178821)) (node (lf 85231410240267290920763402) (lf 127007083520135) (lf 13282196226605859799080) (lf 3285391)) (node (lf 12081004712) (lf 12322848423588720623630) (lf 63228563054643) (lf 102265050841116)) (node (lf 7583703081) (lf 1540282755446358038) (lf 1056889) (lf 126458870415456)))) (node (node (node (lf 1543626759) (lf 133603213615283) (lf 16711950537) (lf 3244315)) (node (lf 1237015) (lf 68723570860077) (lf 6376087631) (lf 3162451)) (node (lf 103914386186389) (lf 58829979639883) (lf 130307900137643) (lf 3219847)) (node (lf 11879653543) (lf 123709085573321) (lf 68727597867061) (lf 136350046027806))) (node (node (lf 2885804043) (lf 16443220149) (lf 12765570287955624935450) (lf 3211559)) (node (lf 118207768879251) (lf 1499295) (lf 194621209362531) (lf 3375457)) (node (lf 88521357615247) (lf 1053962173398221003) (lf 13429788193594314162220) (lf 1490998)) (node (lf 128654404575370) (lf 12470512453668838203410) (lf 2039929) (lf 126456320278586))) (node (node (lf 112161729912970) (lf 991287) (lf 68725718605853) (lf 3359035)) (node (lf 1269787) (lf 56630151028807) (lf 127558852821190) (lf 3309929)) (node (lf 6509830169) (lf 15906513101) (lf 62129722499121) (lf 113259898847256)) (node (lf 3288686631) (lf 7852433491) (lf 139104597278908) (lf 123159664394326))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 123709890928797) (lf 3342661)) (node (lf 120407194837147) (lf 127008023044231) (lf 136904835915977) (lf 3482023)) (node (lf 3691307015) (lf 113813078204559) (lf 1666395090623021106) (lf 126454307012636)) (node (lf 11879678120) (lf 14430134423) (lf 3162371) (lf 136354475212896)))) (node (node (node (lf 4764917767) (lf 837769598330101906) (lf 1008923978503880856) (lf 3408159)) (node (lf 30238650343447) (lf 8389107741) (lf 6375989279) (lf 3424599)) (node (lf 8117414157133615939724) (lf 12175328513094859710474) (lf 129758144315562) (lf 3506557)) (node (lf 3959791659) (lf 132506252353737) (lf 139104933028083) (lf 117659958689846))) (node (node (lf 5033517067) (lf 3691405335) (lf 121510733373595) (lf 3359023)) (node (lf 118207768879239) (lf 4094042145) (lf 16242229475) (lf 3514795)) (node (lf 10671579287) (lf 1679437) (lf 139104127639757) (lf 1785946)) (node (lf 7315234859) (lf 133605361361107) (lf 2072701) (lf 136351925076026))) (node (node (lf 5301723147) (lf 991273) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 50031738724379) (lf 56630151012359) (lf 1908841) (lf 3441003)) (node (lf 123705863938201) (lf 15906480269) (lf 13577380161131920359472) (lf 126454038577176)) (node (lf 166029477363750) (lf 16443416787) (lf 1056863) (lf 138552827412566))) (node (node (lf 10403094675) (lf 103916399648939) (lf 139103053717661) (lf 3375433)) (node (lf 120407060603019) (lf 1646665) (lf 132506789159081) (lf 3391859)) (node (lf 127005875314855) (lf 114363102445710) (lf 133605898215603) (lf 136349911810076)) (node (lf 32439284441139) (lf 15101255893) (lf 3260675) (lf 133056342933606)))) (node (node (node (lf 11208351879) (lf 434227) (lf 1117015867118911640) (lf 3522847)) (node (lf 47830836371475) (lf 139100906021037) (lf 12987084341976450695200) (lf 3359067)) (node (lf 18144022454287) (lf 113813212455051) (lf 68727060930667) (lf 3408255)) (node (lf 7181131819) (lf 50033618231379) (lf 139104664576181) (lf 128655075131446))) (node (node (lf 10403045515) (lf 12282388647) (lf 120960977617050) (lf 3522863)) (node (lf 100615985488007) (lf 696393) (lf 57731273252903) (lf 3342691)) (node (lf 2214846493) (lf 6241787981) (lf 139104396091565) (lf 1966192)) (node (lf 11879686315) (lf 120410953375891) (lf 14020102025498824900668) (lf 123159127523406))) (node (node (lf 5301854223) (lf 33539064487979) (lf 139103322218715) (lf 3473729)) (node (lf 50029859659787) (lf 118211393167559) (lf 66527500755017) (lf 3178861)) (node (lf 160532187676712) (lf 44535523139599) (lf 132506990543024) (lf 136349643374616)) (node (lf 1450033) (lf 14832803989) (lf 8658067553) (lf 131956025983066))) (node (node (lf 12013756563) (lf 12550758555) (lf 9298167940976811344028) (lf 3342667)) (node (lf 120409073901723) (lf 12101532530700077023240) (lf 1117024664621220008) (lf 3277173)) (node (lf 126455112851590) (lf 53331750412361) (lf 133605831098546) (lf 113260301500446)) (node (lf 32439284424723) (lf 16711950551) (lf 3449251) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203e1c1848906c9 0xdd2408c3070591 0xc041ba481386f6 0x1c74360481586f2) (w 0x1c7430a46c18cb6 0x205e38e865a8c2b 0x51c40cc0e10249 0x1f8c3c787b7090a)) (q (w 0x207602080669037 0x1862331c6050cc5 0x1c2240fc6c30e16 0x3843d648218e16) (w 0x209625984ce9047 0xb22413c3c10015 0x1c7431b4829880a 0x20b638586b29057))) (q (q (w 0x122c25147098e12 0x13642d8482f828e 0x20ce30a86ae9063 0x1c6c2ec48358252) (w 0x1c7435748378c0e 0x20ee38e871a9073 0x128c41ec5d90d5e 0x193e38e864e907f)) (q (w 0x131c362c6010d89 0x176441d87069083 0x205c31b483b9062 0x210e193843a8c6f) (w 0x2042422c19109fd 0x211e1bb8811868a 0x187a18fc31f0591 0x1c1437048498c0a)))) (q (q (q (w 0x75a425c52d0c4a 0x20ac374484d82e2 0x214639285d8909f 0x187c2ec86050e4d) (w 0x18ec377861a8c3f 0x51c053881890a7 0xa243b94855890e 0x2166070812690af)) (q (w 0x211c1bc485b828e 0x21760cf81d8908f 0x2a42fc1470e71 0x1c343204861842a) (w 0x19060af82090c42 0x79e0f384e10aa5 0x1732270c853024d 0x196a431c1c10386))) (q (q (w 0x14c42ad48658c9e 0x21a61e9881090cf 0x21ae220843f094e 0x1ac2436c5970af9) (w 0x1ad2437c7130e2a 0x21ce33088718d6e 0x1bbc34148758942 0x21de2f687848d07)) (q (w 0x1a1243cc5ed0ea9 0x18f631e86858d6e 0x19722ffc5ff0c91 0x1e0a324c7130e2a) (w 0x3dc005487b891a 0x3d4005487d81e6 0x1c7434f40f181e2 0x195243fc6af01eb))))) (q (q (q (q (w 0x1c5432848818c06 0x1a92441c6170ca3 0x17b43d648819102 0x221e2f087f0910b) (w 0x1c42444c5ed0fb1 0x17f4337488b81ea 0xb22446c62b0582 0xba41b8488f871e)) (q (w 0x223e22e888e9123 0x1762449c3bf0015 0x11b416447218e42 0xc6c220489588e2) (w 0xfec414489788ce 0x2266300863a9053 0x1f3a44dc0630015 0x1c4244ec4890926))) (q (q (w 0xe2c164489f9056 0x1e4424a87d69143 0x1dfc24a87ba8faf 0x125c24987809147) (w 0x3f400548a39146 0x7d413548a581f6 0x22a63858696914f 0x22b61f488ab8c32)) (q (w 0x1bca349c71d0d25 0x1c8a457c5570c0a 0x18ee2ec863b0dde 0x181431f48b183b6) (w 0x1e5c12787d49167 0x22de23382c8916b 0x1c4a45cc6930d5d 0x180c30e48bb8e2a)))) (q (q (q (w 0x22f612787ee8c3b 0x1c3c31148bf8f36 0x1282326c15f0c9a 0xb02301c6030d6a) (w 0x17f431548c18cce 0xca422045fd82be 0x21ce43982ba8c57 0x57a461c07f0015)) (q (w 0xca4005484b9096 0x231e2cb857a918b 0x1a02464c4b30a29 0x232e35786818e3a) (w 0x1a82466c3971129 0x234634a88cf8e2a 0x1f52469c5e70f1d 0x1a0c30d48d58bce))) (q (q (w 0x177c2ed87ee91af 0x17b42f387ee91b3 0xdc4021806691b7 0xd1c16448dd86ee) (w 0x4a246fc4a706e2 0xe2c46f48e1915a 0x21ee43d878091bf 0x21ec24a84910f99)) (q (w 0x238e194843a90f7 0x239614582890ef1 0x176415d88170e35 0x1dba473c297102f) (w 0x1f8a474c7af0512 0x1312475c78f0922 0x125c3e448ed89b2 0x12543ea48ef8f1e)))))) (q (q (q (q (q (w 0x193412d48f18f1e 0x1936255878884b7 0x4a2479c4ab0fd1 0x158247ac1db10a6) (w 0x13f247bc18f0322 0x23e62af855d0612 0x1ebc3c380d30edd 0x1c9635b872491f7)) (q (w 0x158230fc61f0251 0xe6a47ec3070616 0xddc1bc8307068a 0x240630086ec91ff) (w 0x240e02385170971 0x1db43f8844f0fb1 0x7040e58516920b 0x24261a78546920f))) (q (q (w 0xdda369c71d0da5 0x67c136490b85da 0x1c2c37c490d8522 0x1bd638e86f48df3) (w 0x15842ae834f0a89 0x243e27e85608e3b 0x1f6a488c4850e6d 0x1cb2489c79902e2)) (q (w 0x1b4c38849158916 0x24661d882c8922f 0x226a48ac9150e71 0x2ec005489b80ca) (w 0xdec1bb491b8182 0x247e0df8166923b 0x1884490c70d0bdd 0x684491c15f0006)))) (q (q (q (w 0x1c5437b49258332 0x249e37a87068def 0x1ffa494c19f03b9 0x18dc15d492b849e) (w 0x17bc001492d83b2 0xc0417a45ef8be2 0x1bae45d86ea8be3 0x15b2497c02506ed)) (q (w 0x17c41ba49318b06 0x1c5431c45f186f2 0x934127875e8c73 0x2196432826c9267) (w 0x1e5249ac19f0f6d 0x1f2249bc79b0912 0x10fa49cc7ef0912 0xe44164493b81fe))) (q (q (w 0x18163028656927b 0x131a32bc24d0ea1 0x1224399493f82e2 0x114023851a9283) (w 0x251619383789287 0x251e02080430a35 0x1eee3df84870f75 0x197a4a4c5310a29)) (q (w 0x244439c46018c02 0x25362c085ca9297 0x172a300c6010dd9 0x63c0bf46ed8a62) (w 0x254602281ac929f 0x10ec45bc463116d 0x1ccc244873892a7 0x1eee44e87ba92ab))))) (q (q (q (q (w 0x227608083bf0885 0x25362b4851d1299 0x194c4abc6ef0db1 0x174411785ca8ca7) (w 0x172c11785a892b3 0x804135495b8ba2 0x257e0cf850892bb 0x194e284865304d9)) (q (w 0x85a4b0c7150da9 0xf5c1e349638456 0x259e1c8837692cb 0x9a24b4c51d0ba1) (w 0x213c0ec496b8c0a 0x18e631c86d4909f 0x174236ac1df0ac1 0x1c34347496d87ba))) (q (q (w 0x1c3433c468f8cce 0x25be2c187ca8cf3 0x110a447c45b111d 0x123439b4971864e) (w 0x25d60f4873e92e7 0x15ea4bbc51f0b85 0xfdc16449798b5a 0xbca4bdc3f505be)) (q (w 0x110a179c3f50606 0x147c2aa497d877a 0x1b0e38586c292ff 0xb22385c2e906f1) (w 0xf64164498188ba 0x26161a683071307 0xb224c3c2df06e1 0x64c27e49898636)))) (q (q (q (w 0xb2227ec55b0abe 0xff4164498b87b6 0xbac1fa498d87ee 0x26460a984a6931f) (w 0xb224c9c40f0591 0xf5416449958606 0x266616c8924932f 0x7c24c0c45b1301)) (q (w 0x14120f8c1f302c2 0x255c28441f3929a 0x26760e585429337 0x26862e5899f8b9e) (w 0x15524d1c38f1141 0x227c2e149a5909e 0x175c0cf851f03b2 0x227e1c983708baf))) (q (q (w 0x1cda31fc8af0c7d 0x170a457c733091e 0x199a303c6070e22 0x199e16080031242) (w 0x7de0fb81ff1245 0xb22490c22f0b59 0x135c2da49a7872e 0x26ae24987329353)) (q (w 0x1cd2446c88d02bd 0xc1c25349ab9356 0x26be14185d0935b 0xbc24d8c3db0b95) (w 0x21cc24f49b38606 0x11fc1638480936b 0x120635b86f088ff 0x1bc623383210881))))))) (q (q (q (q (q (q (w 0x10fc4dbc3dd0af1 0xc9c1b849b9876e 0x26f618183f49377 0x26fe05e80c50015) (w 0x27062218347087d 0x9e603f82790209 0x270e24a80990249 0x20124e2c7150c2d)) (q (w 0x17b42f387eb07fe 0x20f641e849e938f 0x10ac4e4c8cf0e3d 0x177c22589cb8bb2) (w 0x220c13649cd890a 0x10ec0238332939f 0x72c0b349d1887e 0x8b42ba85a893a7))) (q (q (w 0x275e1a9854493ab 0x276628582650add 0x181e21586070d3d 0x1a7e26b85810b61) (w 0x15824edc51f0a09 0x22e425149dd89d2 0x271435048b987d2 0xe9c1cf86668d43)) (q (w 0x104420582c8873f 0x264e2048992938b 0x10ba4d3c395134d 0x275a4efc30f01aa) (w 0x275e2b0855b0392 0x278635286b710a1 0x10ac36c86ef0d45 0x128a36cc30f0a16)))) (q (q (q (w 0x34c09246ef9066 0x279617483f493c7 0x279e1bb801f11b9 0x27a6023803f06e9) (w 0xc5c2fd86590cfd 0x14dc28949eb8006 0x1ad24f7c31d13db 0xe1c2a844818902)) (q (w 0x7d42be46b589b6 0x20b424f49f18b02 0x1bbc09246978d2e 0x20b61c185508ddf) (w 0x29c456c8ad0249 0x5dc27684d093e7 0x27de1bf84a293eb 0x1c962ec87250d35))) (q (q (w 0x1ac424f49f987d2 0x27f638f85d893f7 0x20f24ffc1c30359 0x112c41e4a0188aa) (w 0x1c4c38a871e9407 0x1c562de87138bb2 0x16fa337c66f0581 0x19242e1471f8e22)) (q (w 0x281e0318378940b 0x28262a381c30a35 0x1c6e38d88390939 0x27e234dc6b70d35) (w 0x240d64839814e 0x1c9a505c21713f3 0x17641378a0d8c0a 0x2846195800a941f))))) (q (q (q (q (w 0x20f2325c6650c95 0x841b84665829e 0x741bc4a1386ea 0x284a50ac98f05d6) (w 0x284c17a4a178726 0xe0c2aa4a1986e2 0x287605381249437 0x1ace35988a907cd)) (q (w 0x287e278817709a1 0x28862cd820d0af5 0xbc2335c66b0581 0x133c511c4d1004e) (w 0x289e17684d4944b 0x2116267884509a9 0xdda514c277042d 0x165c2e54a2b803e))) (q (q (w 0x28be070826e945b 0x268c518c31d1431 0x117421d4a338592 0x64427d4a358642) (w 0x166c106857c946f 0x28ee070842e9473 0x28f61fa80b9083d 0x10ea336c66d0581)) (q (w 0x12a42bc4a3f8642 0x15fc11685ac9483 0x1c242d845ad8af2 0x290e38085908e13) (w 0x1304263818709cd 0x29160df81ac830f 0x59a38dc71b0bb1 0x1a3c1604a4789ea)))) (q (q (q (w 0x1a9635b86a48d1f 0x176235bc1030885 0x141984a0d941a 0x292e23185ca9493) (w 0x145428980490661 0x2836506826a949b 0x1674527c46d0b95 0x17644e4842c94a3)) (q (w 0x294e1ec84a69393 0x203a52ac8950b95 0x7040d6480f85a6 0x1ec005427784ee) (w 0x2966274855a94af 0x20c24e3c5eb138d 0x17b441748318bc6 0x20662488818905f))) (q (q (w 0x22e242dc48b10b5 0x17b44da48b9890e 0x280e2428a02936b 0x237a377c48b0ddd) (w 0x178447348df8586 0x17e62fc800291cf 0xa2fdc5fb0005 0x17d400145f38be6)) (q (w 0xe2fb80028beb 0x57a2fbc62102bd 0x18940af46218c46 0x1896313815e8c47) (w 0xb020afc62902bd 0x19dc17f42c18cd2 0x189e39385d885ff 0x1aea2ecc7230bb1)))))) (q (q (q (q (q (w 0x1c3433846298e1a 0x1836386860c8cd3 0x18ca316c70d0c59 0x1c3c35446338e1a) (w 0x17ce38785f28ce3 0xb02310c70f0c41 0x1c1437e42c18e1e 0x17d638285f48cef)) (q (w 0x19aa311c7050c45 0x1b9c345466b8e0a 0xe37380028d17 0x1842312c6e70c49) (w 0x1ab433e46118d5a 0x1a4635686908cfb 0x19b22fcc6ad0bf1 0x1964323466d8d5a))) (q (q (w 0x17ee32c85fa8c8f 0x287232cc3d713a9 0x11448146a9892a 0x1aee2ef8a028d5b) (w 0x243a373c4951071 0x1bf62a281c902c2 0x1912382c3530abd 0xc8c220470d8bf2)) (q (w 0x1c8e18d8a188e1f 0x26da393c53d09f9 0xf5c2bf483987aa 0x235c09349038af6) (w 0x10c19a48d786d6 0x26de1bb8371121f 0x156c2b081c90a89 0x267e4cf8a4e93ab)))) (q (q (q (w 0x4a4052809f0bf5 0x287614a85fc9407 0x293e14586010575 0xaea520c39d1481) (w 0x1f41e24a5b940a 0x297604183c480fb 0x1afa52fc4a90afd 0xe742be4a618bf6)) (q (w 0x1902532c1f514c7 0x95c4914a6784ae 0x7d41ce8a5e94d3 0x275e27489d694bf) (w 0x158428e81df14b5 0x7ba52dc4e90ab6 0x157c2e884ed038a 0xfd2535c53d0ab6))) (q (q (w 0xbbc1fa4a6d8782 0x214430e812494df 0x29ce38885c094e3 0x181e28f830f0c0d) (w 0x10c00282f506ed 0x170253bc33514eb 0x70c2a345658aca 0x29ee504851294f3)) (q (w 0x293253ec66d0d9d 0x19b43714a7f8a62 0x1b342714a818a56 0x14144ab86989507) (w 0xc3c16984ab07ca 0x284c0054699874a 0x2a1e21c89e9150b 0x14a629485271119))))) (q (q (q (q (w 0x10fa544c5a11341 0x33c2204a8b819e 0x172a547c30d151b 0xc9c53d4a918b42) (w 0x2a4e2748a2494f7 0x22a117c22f0ba1 0x1de08d811700ee 0x144a54ac02107e9)) (q (w 0x6dc2974a97868e 0x5344da4a998a0a 0xeb634783ac9537 0x12724e5c30f1395) (w 0xe0c38d4a9d90e2 0x138e0c684e28e37 0xb2254fc5fb0ce9 0x1744550c47708f2))) (q (q (w 0x2a962fe86e49547 0x256c4d8c3d91361 0x2aa61bd84fc954f 0x133a295c6e10a55) (w 0x2ab61728aab89d6 0x2a0a557c4a90ad5 0xb942674a838582 0xc14180855a9563)) (q (w 0x157c184855c9567 0x2ade25985ac956b 0xb541f4800f06d5 0x2ae6259851285ab) (w 0x15e22c9c2270b25 0x5dc2694abb8766 0x2aee2ce8aba957b 0x15ea2c9c5930b61)))) (q (q (q (w 0xcec1b24abf8b3e 0x1bc1d74ac1867e 0xcca1d7c3e507d2 0x138c2d84ac38692) (w 0x2b16079800a89c7 0x1aae33586ab08ad 0x2b1e29983210a25 0xb22537c0c514dd)) (q (w 0xcec2824ac9955a 0x17f43684acb8686 0x2b3e437849e959b 0x9142694ad18b82) (w 0x91617284eb137a 0x17ba569c8390b59 0xcb42204ad58056 0x2b66116816695af))) (q (q (w 0x2b6e26a830509a1 0x127a56ec2750ba1 0xa2454d46b38d66 0x2ae41a38a4c9537) (w 0xc2c4334adf8966 0x2041e34ae1860e 0xc8451a8ae38882 0x129a572c2c708ba)) (q (w 0x33c4534ae7934e 0x205a574c43f0afa 0xb4c1f24aeb8516 0x2bbe1ce83e495db) (w 0x163c2c682570a51 0x2752578c5c30b82 0x1102579c2c309d6 0xccc2204af5861a)))))))) (q (q (q (q (q (q (q (w 0x27441e380090102 0xa6c14f816695ef 0x2bee2fe870295f3 0x2bf623484650591) (w 0x144c28d835314f1 0x2bfe2c085b494f3 0x128435888bb0b82 0x296e2748a5b06f6)) (q (w 0x2142580c2050ad9 0x29f427246038c06 0x128443785c294fb 0x5f2437c4550522) (w 0x14f42e54b03804e 0xe7418681f2960b 0x133a0f9c43f0882 0xb22581c4d11606))) (q (q (w 0x27c1f54b078642 0x14cc2894b098752 0x100c1fc82c89617 0x146c29d8950961b) (w 0x13bc267453b8a26 0x2ac62778ab092a3 0x2892587c4510939 0xb22588c4cf0606)) (q (w 0x1bba589c415081a 0x14cc2ad46ef8132 0x2b8e571843a962b 0x2c5e29c89070ba1) (w 0xaea58cc0f3087d 0x8144914b1b8516 0x2c7e0fa8246963b 0x27b2590c5a30b69)))) (q (q (q (w 0xa6c2e749ed8642 0x14dc56e4b238b46 0x17ec33f46f18de2 0x1c8437c856895bb) (w 0x2c9e26b84c4964b 0x1742594c03f0015 0x2cb629c8b2b854a 0x155a597c1bf03dd)) (q (w 0xc3428c4a4f949e 0x2cce14589b49663 0x2c52576c3a515d9 0x1c945764b15934e) (w 0x2cd645b8a2c8e4b 0x2bca52dc28b14b5 0x72c2e74b37860e 0x2cee28e85cc9673))) (q (q (w 0x2cf61a983490875 0x2c3259fc4671459 0xb225a0c3bd167a 0x83c2be4b43869a) (w 0x2d0459f4b458b36 0x15040b34b3f961a 0x2b7656e83189683 0x28b25a3c53f0b99)) (q (w 0x22dc5a4c2c90a7a 0x29742bd4b4b876e 0x18a42fb4a5d8af2 0x2d3e29982c8969b) (w 0x28625a8c2e9099d 0x210a5a9c3710606 0xc6c5714b5587a6 0x2d6618e82c896af))))) (q (q (q (q (w 0x27ac33a82bd05b9 0x5c01a806b0bf6 0xf9c1f2842b085a 0x230433c831696b7) (w 0x15bc1118594862f 0x168416446798ad2 0x2d7e054892296bb 0x2d861ee83d71085)) (q (w 0x2d5a544ca890591 0x2a441644b63858e 0x2bf42204a91916e 0x162c0fc856a96cb) (w 0xf9400b82dc96cf 0x14dc4ad4b6987ce 0xe945ad4b6b8592 0x2db6020837496b7))) (q (q (w 0x2d525b7c32b0a36 0xb841b84b5587b2 0x2c2e18e8b0a96e3 0x210c2208081150d) (w 0x160c2e04a87864e 0x2dd6162847c96e7 0x2dde0f581ed0bf9 0x19025bcc0a70251)) (q (w 0x40c0054b7b843e 0xdd25bfc10116fb 0xb2c2604b81861a 0x2e1600f817c9707) (w 0x260a521c66d1485 0x2bec2c84b87868e 0x2e26182837095f7 0x110a5c5c5990af1)))) (q (q (q (w 0x156a080c3c30202 0x13a44488b8d8692 0xc741b84b8f871a 0x24f61c6893c9723) (w 0xe445c9c4f313a9 0xe444c34b958592 0x28c61618a30972f 0xb225ccc3b70af1)) (q (w 0x2e6e2988ae11362 0xba4448890f06ed 0x2e760538818921f 0x2e7e16182df136d) (w 0x275237ec3490df9 0x1bf427e4b8d971a 0x2e864f4800a8dfb 0x2d6a4cbc347132d))) (q (q (w 0x127c357869301ea 0x2d6e32182068d27 0x128a5d1c66d0e01 0x135c4ea4ba58902) (w 0xdd4165831b0982 0x5ec51344c186ee 0x2c661e18b18944f 0x2e9e0bd82ed09a5)) (q (w 0x21125d4c3d30791 0x128a5d5c4cf0616 0x14f44ad47098e12 0xb844a84bad858e) (w 0x2ebe0c7817c92a3 0x26725d8c34f0591 0x26762e785cb069e 0x155a5d9c4f10b69)))))) (q (q (q (q (q (w 0xe941f34bb58902 0x2ee61d283e4976f 0x2daa440c88104d9 0x2b844db4b6b912a) (w 0x19ba5ddc2c30606 0x2ef611182070c8e 0x172a5dfc3530b99 0x103c44a4bc1930a)) (q (w 0x9b25e2c4a71787 0xd4c2ad4bc78c0a 0xe2c4c94bc98592 0x2f362fc87009797) (w 0x14f42e585b30ab5 0x2f461ed85aa979f 0x14a62c7858d0a51 0x10b25e9c34b009d))) (q (q (w 0x12cc4224bd581ae 0x17dc31981a497af 0x1d9422a87a497b3 0x2cce2258b3297b7) (w 0x26d25eec3c30885 0x110a5efc29708aa 0xdbe1df83f506de 0x2c6a5f0c2590f45)) (q (w 0x146a43ac44b10ea 0x10e41bc4be38966 0x211a5f2c98f05d6 0x263c1758be787a6) (w 0x28165028b1a97d3 0x2fae06c80dd0bf5 0x2fb614982270b81 0x2fbe0f081e50bed)))) (q (q (q (w 0x2fc614588651635 0x2fce06d80df0bf1 0x2fd6239846f0591 0x57a5fbc44d1535) (w 0x2eba5fcc1e103ca 0xf044f24baf803e 0x2ff64e2815897f7 0x2ffe1ed83d30af1)) (q (w 0xf4c1e24c018966 0x301611585ce9807 0x10ea603c03113d5 0x2382604c4410102) (w 0x2c544c948e18132 0xf4c03e4c0b8812 0x10c446883e480fb 0x1064162841c91a3))) (q (q (w 0x10765d185928833 0x28225d1c5ed10a1 0xb22504cab90966 0x30045888c0d8616) (w 0x166c2bd4c0f8966 0x29044ed4c11841e 0x304e0e2855e9483 0x1d52594c0791651)) (q (w 0x305612688bf080e 0x10fa60bc06706e9 0x1b0c2614c19916e 0x261401f843c9837) (w 0x3076194837106f2 0x2232026c1c70099 0xe441b845898b12 0x3086311867a983f))))) (q (q (q (q (w 0x213a31fc63f03b5 0x10fa427c97f033e 0xaea611c2c907b2 0xf545a1486590ca) (w 0x85a5a1c4430882 0x30962bf8579045a 0xdda613c1c302cd 0x14942df486990d2)) (q (w 0x30ae1de857e9853 0xef42bc822d0afd 0x30be0da8922985b 0xef461682170afd) (w 0x308e4e08c22985b 0x133c26a819102f9 0x2f9e5f383f49863 0x1e6a530ca610961))) (q (q (w 0xf4c4c74c15982a 0x2fe40ce85f89867 0x146c4ff8512986b 0x18e631c850893ff) (w 0x134a44dc89b12a9 0x26f46114c378616 0x226e44d89149847 0x121c44d80bb0e69)) (q (w 0x135261cc9150e72 0xdbc39a4c3b85d2 0x121c4a5889b01f6 0x30e448a89550e72) (w 0x1d3c203893886df 0x2f9449b824d049e 0xabc39c84890016 0xdbc4a5813901fa)))) (q (q (q (w 0x13ec2da489b922a 0x1c8c0b18231071a 0x3342068b13011a 0x6e176801b05c6) (w 0xddc1bc83451625 0x22d432b801b011b 0x3f400587bb01de 0x121c3cb894b0272)) (q (w 0x226c48a82af0e72 0x121c32b401b86de 0x226e48a80b10e72 0xde41ba83011685) (w 0x24de19480fd116b 0x2c05f889b0f2d 0x252c48a87bb126e 0x6c1b78739090e))) (q (q (w 0x30449b800a817f 0x252c39c836f1282 0x6e00d8915017e 0x2ec05686570f2d) (w 0x6c07d82af0272 0x121c4a5891506de 0xba4618401b8e72 0x24544528910817f)) (q (w 0x5b449140fb8e72 0xd4c23e436f82e6 0x15a232bc5cf0b9a 0x8b42da47bb8956) (w 0x2f94488489b8436 0x6c48a812d01f6 0x147428b40fb8e72 0xca445a412d861a))))))) (q (q (q (q (q (q (w 0xefc5f4800b1223 0x18cc2fb49379846 0x15b637b856c9273 0xca422183f306f1) (w 0x22cc0eb43f381f6 0x2c1f9894a9283 0x2ee48a80bb0182 0x1862f9860900c1)) (q (w 0x3ec05d89371295 0x1c2c43489e48177 0x18dc0eb40fb85d2 0x1826186850a87e7) (w 0x135205dc0bb12a9 0x154a010c01f0042 0xf4c164463789ae 0x225e44b82c890d3))) (q (q (w 0x2ea49bc8e50e61 0x6e00d8915026a 0x2ee077846b0881 0x6e243801b0e69) (w 0x1adc1e383d50881 0x6e00d8738922b 0x248a4a5c37b1701 0xf1a4aac197033a)) (q (w 0x5c43f34be587aa 0x259e17189669873 0x30f616483b71831 0x242a61fc4e909a1) (w 0xb8461b4c4180ca 0x310e1708894986f 0x129a5a7c8fd169d 0x1f72622c01b1796)))) (q (q (q (w 0x18bc0ba4c478956 0xc0c17a4c498be6 0x312e255856a85eb 0x16d2626c4f30ab5) (w 0x31462cb8c4f981a 0xd1c1158a290a31 0x146629b85cb0b9a 0x20c28c8bff18a1)) (q (w 0x14662cb857b0af2 0x146a514cbff189d 0xbc2628c5150692 0x145b78c3107da) (w 0xd3c29984fb035a 0x85c0b281630586 0x314e0418c5104f6 0x314c28983250359))) (q (q (w 0x9ec10b81650b6a 0x15e40418a2918a2 0x17c3964a298af6 0x228a62ac73318a7) (w 0x187a451c01b07fe 0x30e43cd4c5780be 0x316605383e69873 0x316e190845d0881)) (q (w 0x1e9c3bf80d30ed1 0x1e2c069877298bb 0x115424f4c5f8f66 0x318e2f5880698c3) (w 0xdaa632c38306cd 0x319e3e287f505a6 0x20b2634c1e90aa5 0x25ac313482d8bd2))))) (q (q (q (q (w 0x18d2635c28b12d7 0xf541e44c6d8bf2 0x18a42584c6f886a 0x31ce56d82f098e3) (w 0x134263ac4b309a9 0xb2c26a4c778966 0xf561ea83c498f3 0x172a2d4c96d0b51)) (q (w 0x196421a896d9672 0x2ce629c8514886b 0x1de22d3c5a90b4d 0x15822d4c44b089a) (w 0x14c42ae4c7b934e 0x17f435f84ae98fb 0x32061e082f298ff 0x1f92641c3b50591))) (q (q (w 0x16a62d4876b08aa 0x16b24b7c96f0f8d 0x165c2e64c8597fe 0x1a5e34b8bb6990f) (w 0x150a644c4ab0f39 0x1604531454386a6 0x16a62d4890494c7 0x173a482c51f0f11)) (q (w 0x11f22a1c5cd0a86 0x2a841a68895116e 0xc2c51b4c8b87ba 0x3dc2204a378b6a) (w 0xa942e64c8d865a 0x32461638398991f 0x154a649c3830941 0x325e0f48c9589b2)))) (q (q (q (w 0x1344267830111ed 0x15cc25b4c9989ee 0xb144d38af29937 0x14c411786ec993b) (w 0x173464585d0845f 0x327e274855c9917 0x1732650c0470209 0x1992651c5a30536)) (q (w 0x14c42e646658bda 0x329e2d185ca994b 0x10fa654c30f085d 0x6c5994cab81f2) (w 0xa8c2e74b338932 0x32be5868c02995b 0x141a658c4670b95 0x112c3c14cb3833e))) (q (q (w 0xc2c1818824996b 0x58427f8b02996f 0xbc400383c49973 0x32f6196800a9977) (w 0xb2265fc63d03b5 0x6b2660c53309d6 0x13bc1644cc38556 0x331e1938374998b)) (q (w 0x2032664cc090015 0x236646c87f10bca 0x1762443c5ed110d 0x1542420c4ab1082) (w 0x1a945ea4ccb8dd2 0x2e43c04ccd873a 0x334616189c4999f 0x2d3a669c39318a9)))))) (q (q (q (q (q (w 0x2d3e38e85b507b6 0x29f238ec4f50e39 0xabc3be42cd859a 0x217c3964a7d8556) (w 0x335e29b85d099ab 0x33663d083830f29 0x268a435c46110d5 0x17c3ca4cdb87ee)) (q (w 0x46c01c804e99bb 0x16941644039822a 0x173c1a7898a809f 0x45618389851916) (w 0x1f208dc3fd1301 0x204637407d87de 0xf601e8bd28b4b 0x2c6a4c5c59d1495))) (q (q (w 0x124451d4a4b8bc2 0x25fe2ee897e9477 0x2dca58dc3911899 0x17744bb4b738bb6) (w 0x2f4e24a8c5892ef 0x277a5dbc48d176d 0x121c58749df891e 0x21662488858890f)) (q (w 0x2c22576c48f15d9 0xc1c5dd4b09892a 0x2de624a8b78961f 0x324a5d1c48b1745) (w 0x178c64b4bbb8bd2 0x237e16388de98b3 0x2f7a392c48f0e49 0x58438e4bdf829a)))) (q (q (q (w 0xb3616982cc8e3b 0x1b6241dc5e31075 0x124c16a46d9891e 0x1c8e161872285ab) (w 0x293a38dc5e90e35 0x121443a4a4f8bba 0x234624688d090eb 0x31a25f6c5e117d9)) (q (w 0x12544704c698bd2 0x1c262f2870891c3 0x1a4a501c4951405 0x17a435a4693890a) (w 0x121e2ef84868d6b 0x3192246c48d1771 0x12245dd4bb98912 0x2fde2428bf69777))) (q (q (w 0x1c6a5f8c5e117e1 0x123c4e5471b8912 0x21be2ef886e9397 0x2baa43ac5ed10e9) (w 0x17846354aeb8bc2 0x1a66249869898cb 0x213a378c4670de1 0x17b452d484f8bba)) (q (w 0x31ae144881694b7 0x10de02384370669 0x2a524bcc90312f1 0x1c0824a95803a) (w 0x9542fb4c6f800a 0x325e222843e9927 0x288e41284b31445 0x22d266fc4ab0985))))) (q (q (q (q (w 0xb4c3fd4ce1864e 0x2b6c27f4ce38f96 0x22dc3874ce589a2 0xc42fc4ce7987a) (w 0x33ae1bd8a8699d3 0x145428980490359 0x2ae40248a4499db 0x2b342724a459192)) (q (w 0x33c6168839e99df 0x33ce28a8c510a8d 0x135267ac2a70b9d 0xcac2f84c7398e6) (w 0xc3c2854cf7800a 0x156c1ab89d499f3 0x333e667874899f7 0x2d1e29f85a7168d))) (q (q (w 0x264a67ec4731319 0xc245c44cff8636 0xef42bc430989f6 0x340607c84409713) (w 0x25fa681c32d0d6d 0x19ba375c9770dd6 0x745944d0596ee 0x341e2d385cc9653)) (q (w 0x169632c85a50b9d 0x260e1fa83031305 0x110a684c2ef09a5 0xe7464b4d0b861a) (w 0x176c3898b72992f 0x10b453185c09a1b 0x20dc352871114c7 0xb4c3bf4d0f90a2)))) (q (q (q (w 0x29ce41b8a729a23 0x344e022804912f9 0x34563e081710f29 0x1cbc68bc1710e75) (w 0x346e069876a9a33 0x217268ec12710b2 0x2c0a31cc19f0c72 0x165c2da4d1f89d2)) (q (w 0x348e0cf873c9a43 0x1f6a329c19f0ca5 0xc3c3ec4d258956 0x38468d4d278f7e) (w 0x29c04b87509a37 0x34ae2f286029a53 0x20fa696c14b0e51 0x3843b14d2f8bca))) (q (q (w 0x2643d44d3181ae 0x1e5a3d4c74d0efa 0x34a6694874b0132 0x1ce24efc8cf13bd) (w 0x214c42c4d33828a 0x25043134d3583b2 0x1e8c0b887f89283 0x308e1de8c229a6f)) (q (w 0x1cc1e6833f0ccd 0xc2c5c34d3985f2 0x34ee1de843f12fa 0x20d65dd805f1069) (w 0x30ba46bc49711ad 0x34f60ed81d7005e 0x2ce2107c20f157d 0x7a415d4b39834e))))))))) (q (q (q (q (q (q (q (q (w 0x35060ff823c9a7f 0x1efa1abc3570a8d 0x17c47a4d4380be 0x17ac2f388049a8b) (w 0x352623989c49a8f 0xda26a5c3db0835 0x22042174d4d85a6 0x353e228866c9103)) (q (w 0x1c0a50ec2931439 0xbc0d24d5196ee 0x114c228866e9aa7 0x89c6a885909aab) (w 0x75c6a981da8b23 0x353e2298d4e9aa3 0x163e2c1858f18fd 0x5d263fc18d19dd))) (q (q (w 0x33be0eb81d90022 0x33ba6a9c051198d 0x2e02677c5f70c5a 0x255c2834b8180a2) (w 0x35660c78b029aaf 0x142a6adc3271425 0x193c369826d151e 0x2a060dd8a80951f)) (q (w 0x16d26aec0dd0bdd 0x188c2954d5f89d2 0x189a6b0c4530a57 0x1c8c5ca4bc7978e) (w 0x359618e85169ac7 0xc8428b4d678a66 0x240c1e24d698a66 0x140c2174d6b8afe)))) (q (q (q (w 0x233c53145038b86 0xe2c3914a639176 0xb1c22e8b569adb 0x35be05185ee96af) (w 0x31f26b8c38b1389 0xe146824d7389da 0x35d655a88b69a0b 0x16526bbc4151541)) (q (w 0x13cc63d4595879e 0x35ee2048ae69af3 0x25726bec5970b9d 0x29626bfc65b0c9e) (w 0xbec2734d8186f6 0xb22263c4c3098e 0x360e2af88fd06a6 0x36160ee81230479))) (q (q (w 0x17dc6aec0d91ab9 0x35be04e8d6e9b0f 0x25aa6c4c45d1325 0x11cc4c9496b833e) (w 0x168449e4d8b894e 0x15ac2ca856e9b1b 0x18a438184ad0b2b 0x9246c7c5f70bfa)) (q (w 0x364e25985189b23 0x57c25685870ad5 0x14c2fc45878d7a 0x65c0eb4d9580b2) (w 0x366604182169b2f 0x13926cdc59d0b9d 0x6f42aa855305fa 0x14c42af41b98372))))) (q (q (q (q (w 0x1e06694878089cb 0x57a6c1c3d91b05 0x14dc4c94d9d9b2a 0x112c0708a629b3f) (w 0x31ce2598c7294c7 0x146c4a380451169 0x368e6a78bf89b43 0x229e07088a714c5)) (q (w 0x145a531c5991731 0x9a25ccc1bf0392 0x1c45bd4da5833e 0x212a6d3c26d04d2) (w 0xc2c5504da984ae 0x2afa6d5cd211afa 0x36b62598abf841a 0x14ba552caa50a5d))) (q (q (w 0xc341b94daf867a 0x81438185949b63 0x142a6d9c36f0bfa 0x36d625589fd12c2) (w 0x17f46dbc6d1098d 0x36ee0dd852a9b73 0x7a45754dbd8686 0x370602f88589b7f)) (q (w 0x32526e1cd9517f1 0x14226e2c5e70566 0x36242534b819702 0x2d3e5a7855c9b8f) (w 0x82a6e4c24f0ec9 0x112c3f1420b8e1a 0x2fcc0af470d901a 0x17d430780ea9b97)))) (q (q (q (w 0x4a442981dc81d7 0x82e038820a9b9b 0x1cda6e7c0a70e5d 0xec08c4dd18896) (w 0x375622585c09ba7 0x24fa6ebc4b318a1 0x9242fb4dd985a6 0x72c0e28c9e9bb7)) (q (w 0x377e1c1873e9bbb 0x1645f94de18e66 0xf6418584169bc7 0x112c5394de58b6a) (w 0x337666e877a94e7 0x24cc5f0cbe10e95 0x34a404d87489bcf 0x17c0944de987c2))) (q (q (w 0x205a6f6c0991bd7 0x165c52e4def83d2 0x359629b8d649be3 0x144a6f9c0a70f41) (w 0xcec4f54df596b2 0x37e62f687389bef 0x20f2458c1711161 0x17cc3054dfb889a)) (q (w 0x93c3a140ab8156 0x1a6c21283e68c17 0x1096428883d14e2 0x37f60b882d31081) (w 0x1d0c6ffc24f0e5d 0x1242878ac29c03 0x286e0f48a1a9587 0x120650d84811775)))))) (q (q (q (q (q (w 0x2ed61c18bb51775 0x1e426e8cdd10e89 0x17bc36f4cb5996a 0x1f3e2f687ce9c07) (w 0x3532702c0e114e1 0x283265fc171197e 0x35c3b44e0783ea 0xbe41d74e098f7a)) (q (w 0x18740e888589c17 0xa2c4288aeb178e 0x35745f74e0d81c2 0xaec0e8826c9c1f) (w 0x1e62708c6610caa 0x10ba3e6c7cd014e 0x180c4678e138672 0x355270ac44913fa))) (q (q (w 0x1c0834e17943a 0x2fc44034107800a 0x386e07087309c33 0x1ffa70ec0e10f25) (w 0x13b42b04935926a 0x38866e087309c3f 0x36545f9809f14e1 0x18b40ba4e2380b2)) (q (w 0x8745fc462d97de 0x38362f08e0c9c4b 0x31e26f7c5eb1bdd 0x8045064c798952) (w 0x17d430780e69c4f 0x183e0a6872a81cf 0x1422714c37f0939 0x147c3e2496992d2)))) (q (q (q (w 0x37243bb4e2b8f86 0x1e5412787c89b93 0x38be23585d09c5b 0x1da2718c37f107d) (w 0xe942b74e33829a 0x5346354e358402 0x112c3ee4c6b8bda 0x3942fc4e379002)) (q (w 0x1441b94e3981c6 0x38f61d086669c77 0x33c61f38cf107d1 0x19bc2c9c4df0b25) (w 0x388c2fd84470e02 0x48404f86bb107a 0x1c1c02c805319e2 0x33c639088a9106e))) (q (q (w 0x20f424e811f1c25 0x1abc4678cf10892 0x28ba08fc83713fa 0x14f452c4a2f833e) (w 0x37c189843099e3 0x388e0c9891e9c27 0x1fca71fc17119bd 0x17e2720c7c315da)) (q (w 0x348c3984e438152 0x391e0a0872a9c8b 0x2432724c17d19c9 0x20343bb878f01a6) (w 0x391c3964e4b8f6e 0x1ecc0cf87fc9c8f 0x1d14427873e9c9b 0x1e42427c7310e7a))))) (q (q (q (q (w 0x1df2727c7b910b2 0x278a728c7a700be 0x34c3954e538282 0x65428e89a49cab) (w 0x395e3888976934b 0x1d6a72ccde50b9d 0x53c3a44e5b829e 0x37043a44e5d828e)) (q (w 0x397e3a787530e9a 0x1fd2212c0990849 0x34b43954e6185a6 0x2f8c0e18ab89a5b) (w 0x399622a87769cc7 0x399e3b484550f95 0x170a732ce651019 0x22a734c7cb1c56))) (q (q (w 0x446088811707be 0x34845ff84f9082d 0x315c62e8a7087bf 0x39ae1e8841c89f3) (w 0x33da736c53119d9 0x15dc53c4947928e 0x20fa737c4410886 0x393c3f24e718706)) (q (w 0x133626683f49c9f 0x39ce3dc80e10fc9 0x1cda73ac0e10e6d 0x39e60928e779c36) (w 0x10f2725ce4b0ffd 0xba45d54e7b81ee 0x1ee40cf88009cfb 0x30de4f38c369cff)))) (q (q (q (w 0x22cc0ee8033024d 0x14c42886270c3a 0x3a0e0d5851a9d03 0x256e27e82c512b5) (w 0x17c72880e10f79 0x107a742c129024a 0x28da743c3f50606 0xba44234a378b2e)) (q (w 0x28f61658a3c9d13 0x1c6c41b85b91995 0x332e1c184d91076 0x57a745c9e71875) (w 0xe1c73541e383c6 0x20f441d8707070a 0x39ae26c88371a5e 0x9601283f11365))) (q (q (w 0x26ce3b380d50f55 0x5fa746c3e70e69 0x36543224e8f804e 0x12ac0f94e918412) (w 0x3a4e28f871483e7 0x3a560bb819309a1 0x762542cc091509 0x29e457144e189c2)) (q (w 0x1f7a74bc2c70642 0xd1c21b4e9992ee 0x7360e68356886f 0x35321abc2331bd1) (w 0x122c7294d4d8926 0x37a62488e128917 0x27da6a2c4971a89 0x178c64a49f78912))))))) (q (q (q (q (q (q (w 0x384e2f28e28992b 0x2d1a4cfc46d133d 0xb146bc4b4782ca 0x37b62498dec9af3) (w 0x20d24f9c49513e5 0x5740dc48358912 0x6e62ef8a7282bb 0x1a5a539c49718ad)) (q (w 0x124c6fe4697890a 0x37f62f2849c98af 0x229a260ccc70981 0x17ac57848a7890a) (w 0x37ee2428dfa95e3 0x384a4fbc5e513ed 0x177c6ea44898912 0x123e2478ca89bab))) (q (q (w 0x2ed24cfc59d133d 0x17ac50d4bb58bd2 0x6e624281b89437 0x3a5a240c5eb0901) (w 0x177c4534485958e 0x5060a08dfa914f 0x2a52648c2c51921 0x16c43a14ca99752)) (q (w 0x384e28f87e89bf7 0x2b8a688cd110f0d 0x1caa714c4a71022 0x2b9a09ec729027a) (w 0x72c6794e538816 0x1dbc06b87da9d2f 0x3a7622f84a69d37 0x2d6a74fc51f0e89)))) (q (q (q (w 0x391c39c40038006 0x1eb4500876696b7 0x29945ea4e478f72 0x299632780f504d6) (w 0xef451aca351319 0x3a8e1de843a9d43 0x1cf2752c0d304d5 0xe4c7454ea78956)) (q (w 0x32741644e8b85d2 0x18bc00081749d53 0x283a000c6210c82 0x4f43964621833e) (w 0x2cee59d8c94827b 0x1f8a54fca9f05b5 0x346c3c14eab889a 0x35c2474ead9a62))) (q (q (w 0x15f41ed8e869d5f 0x3a1e1e08213017a 0x15f2758c14f0e99 0x260c241824107ba) (w 0x28745fc881687bb 0x3ace41e8d551a9e 0x302275ac3271811 0x14a275bc32714f2)) (q (w 0x20ec64a8557070e 0x1d1441b86e909b2 0x14a60f4873b04ae 0x1cfa75cc0f716c9) (w 0x96439445298a52 0x316428e85d29d77 0x1dbc0a087da8ba7 0xb7c44b41418f0e))))) (q (q (q (q (w 0x160422285d2912f 0x20dc41d883d0dd2 0xfcc15d45d38506 0x174e2e98dee87e7) (w 0x11041ce84450d65 0x2e942ab46b38886 0x14a42e9873a974b 0x174e1578cd48a53)) (q (w 0x14a62948ebd8932 0x1cfa75fc32713fd 0x29c466745298a52 0x51c3bf4ccf811e) (w 0x3b0e235843e9d83 0x1d0a762c1470f0d 0xa1c2fe45298a52 0x3b2623587769d8f))) (q (q (w 0x3b2e10983c30afd 0x822766c3270be1 0xb443334209850a 0x2edc24680a5013e) (w 0x2db60248b6c8ccf 0x16c412b84df1d65 0x1c84410858304a6 0xc3450387909d9f)) (q (w 0x36d433382cb19c6 0x202c71b87fb091a 0x214434d802b1cfe 0x2162503c449088e) (w 0x3b4e3c68ed1823e 0x199e57686670efd 0x3b563e08dc10f0d 0xb2c4db86670f5e)))) (q (q (q (w 0x3b4c3da4ed7891a 0xabc5d68ed70fee 0x111c224837b140e 0x1aec41e8d2f088a) (w 0x1a6c30e802b0e6a 0x1fde29482ab10a2 0x2a940de8427178d 0x95c2558cb30a16)) (q (w 0x202c71b87fb04a6 0x27f44b087b91cfe 0x281e41e84490d76 0x333c3a680e10e91) (w 0xf8406180b904b2 0x38de41487488187 0xdd2769c8290e99 0x397c255819f0c12))) (q (q (w 0x216402888290eb2 0xabc12c8e371da6 0x2584428861d175a 0xdec41e844513fa) (w 0x14a42a48a071a5e 0x96441487568c13 0x20a43ae4e37975a 0x38dc3048bad04b2)) (q (w 0x152441e8445140e 0x182615587f70a52 0x1dd43fbcb2d1cd9 0x1fdc0a047759016) (w 0x1dd4246866719c6 0x11241bd82af16de 0x1a6c2228447089a 0x214435d883d1a5e)))))) (q (q (q (q (q (w 0x50639a84b70056 0x30c226cba905e5 0x24697837b16de 0xaac3048141096e) (w 0x9643a440c38a52 0x182612c874c8283 0x23c05c81411c0a 0x1fde35d87448eeb)) (q (w 0x1a241cf82d50711 0xf9c17c84230582 0x393a16ac73507d2 0x1e221cfc791023e) (w 0x164c46046899da2 0x29404f85ef0df6 0x28bc3c8459394fa 0x109c4b446fb9002))) (q (q (w 0x67c4b58a0f0506 0x1bec3448427888a 0x1814428861d0b26 0x1aec4fe89610c4e) (w 0x112422387211042 0x1e1a2c9c2af107a 0x164c3d787f3145e 0xb541578d6b03ea)) (q (w 0x20f469784470892 0x189c342869b0c0a 0x242a4873510a2 0x1a2625a85630056) (w 0xb22213c1f5084d 0x1d3420286fb8e4e 0x1cf2393c7b904b2 0x15844a78247084e)))) (q (q (q (w 0x1c9c3fb86fb0616 0x20f4697877506f6 0x27f44b085290d76 0x12d4213c2af17fe) (w 0x14a415580c30d12 0x24f45cf86fa8187 0xe7e157839e8d13 0xdec376869f10cd)) (q (w 0x20f46978821088a 0x14a43fb869f8e42 0xbe45de40c38186 0xe94246856f164a) (w 0x1c8437c88510d36 0x1d341fd87269043 0xdec41082590e6a 0x128c35d84470892))) (q (q (w 0x20dc3578233093e 0x1ebc3d884ab00d2 0x1c9e294800b0f6a 0x39043338de90efd) (w 0x1f1a333c3a515da 0x199e333878d1b82 0x14424688590f19 0x20864db85f10596)) (q (w 0x1cd441086671da9 0x15844a782468ccf 0x20c1da86fb0616 0x1dd460b844d05e6) (w 0xabc5d683350cce 0x1114223844906f6 0x1524503849f0946 0x187441b86af0a52))))) (q (q (q (q (w 0x1c9c42886a50d36 0x1fea1dac2ab0186 0x47c501439f873e 0xb4c25f877f1d02) (w 0x1b3427188510c3a 0xb2c160866f136e 0xf9416182f70b62 0x15ec1ce86fb0b02)) (q (w 0x2c109857f1206 0x152439a82af073e 0x18742b184b50a52 0x111c22484a306f6) (w 0x1a6c35d86af093e 0xed441b870710a2 0x16b208fc2ab0186 0x26f2160c00b0782))) (q (q (w 0x1dd416086fb104e 0xdec08f82af17fe 0x12d406185290946 0xaac41b86af076a) (w 0x25240e08b46823f 0x12dc3fb82c19cda 0xbde294811f0556 0x214435d861d073d)) (q (w 0x14a439a85630d3e 0xe7e17b811f0556 0x1014299838d09f9 0x2f474382f31052) (w 0xbdc005839f0782 0x30c2948499023e 0xb1c1c686fa8187 0x30e0618736823f)))) (q (q (q (w 0x20fc222837b12b5 0x67c283851d107a 0x1f7425589fd12c2 0x1eac76787e50582) (w 0x1f843ed8529096e 0x3acc3488e0a85ef 0x114412981e517f2 0x1a6c41f883d15d6)) (q (w 0x27c491439f90a2 0x138e02c8053089b 0x199e4a481c11cd9 0x35d2348c58315a1) (w 0xb1437e45c98b92 0x1b3641f837b078e 0x1b341d88c0d13a9 0x14a406180090646))) (q (q (w 0x2002366c83f06f6 0x1bf67678e7f1b6a 0x292c393c2531b45 0x202a3bac7af0ff6) (w 0x1dd437e87b5073e 0x20f439a83e505f2 0x214434d865b107e 0xc343668893106e)) (q (w 0x111421f8441073a 0x30c1558421107a 0xb4c76787c68d9b 0xf9467182f90eea) (w 0x10fc220839d064e 0x20fc32d869b088a 0x1cd441b8851107a 0x11041df8cbc8dfb)))))))) (q (q (q (q (q (q (q (w 0x111441e47b5887e 0x1b3437e87b51043 0x1d62366c0c30556 0x7ce3ab875d03e6) (w 0x1bf604780b91d19 0x30123dac8f702fd 0x224e10d8827845a 0x1bf43da82470106)) (q (w 0x10fc1ce825903e6 0x20f441f844506f6 0x1be4428869b0186 0xb044fe89610e42) (w 0xaac29486cd096e 0x1cd4169877483e7 0x338c1cf87a68d9b 0xf9417c86cd118a))) (q (q (w 0x20f441f865b0d36 0x1cd4210883710a2 0xe741e183bd0556 0x7cc2b1843f0882) (w 0x292a1cfc8210186 0x13dc36a46fd83be 0x14fc1418167102e 0x91c32c85cb0b9e)) (q (w 0xf9c0478ce70f6a 0xef4428869b0e6a 0x12d455f843f073a 0x20fc34f837b0016) (w 0x7cc1cf843f0786 0x7ce41085290186 0x1f921cfc93d06e1 0x281c3ed87e11d9e)))) (q (q (q (w 0x13de29485490556 0x67c73f8a010ee1 0x126472388e5178e 0x1b5606780f70d3f) (w 0x1b5400580f30d3d 0x7cc27b8b7f019e 0x12dc4a181f289ef 0x6cc32044f789ee)) (q (w 0x1dd63da82468d3f 0x1e403f883f06f6 0x13dc00585290fc3 0xed417b44f783e6) (w 0x56c01c42f78556 0x12dc16082f68073 0xbde155852909ee 0xa9c3368e25102d))) (q (q (w 0x173c17c853f0506 0x25941e583e50b96 0x3dc21d8ae3073a 0x111439a800b008e) (w 0x20fc19f88510d36 0xbdc29481f3107a 0x1dd21dac2ab09ee 0xed2336c07900fe)) (q (w 0xed629481f30fc2 0x253e023803f0be1 0x91a4adc259199d 0x77c40b82830b4a) (w 0x256c18587b50ac2 0xec416483e1019e 0x2eb44528ba113a2 0x20fc222837b0cda))))) (q (q (q (q (w 0xbdc1da81f3107a 0xaac160852909ee 0xbde29484b709ee 0x164c3d786210fe5) (w 0x35ac01581f505aa 0x12d42b185490016 0x1a0c45480cf1c2a 0x20f4223883f0bb2)) (q (w 0xb5639a87210e6e 0xed603f80810afd 0x7cc29484b505aa 0x1cda16ac2ab05ee) (w 0xb5417b82ab084e 0x2df40f942d5896a 0x1b54005442785aa 0x196421a8cf489ef))) (q (q (w 0xe741f3808f048e 0x2c02380f70876 0x22a41bd84450f6a 0x2afc390883f107a) (w 0x109c39a84f7096a 0x14a40f982f705aa 0x11c410843a884f 0xed421383bd0016)) (q (w 0x7cc17b84b505aa 0x38c43668aee85ab 0x198c2228e670876 0x1c84313883d1152) (w 0x10ea213ccf70e6a 0x14cc21383bd07ba 0x11407b85170a62 0xaac0058047007e)))) (q (q (q (w 0xb5429481f30932 0x14a43f080c305ee 0x53c39440c383e6 0x1e24247877e83e7) (w 0x30e75e80c285ab 0x1d0a17bc83908f5 0xea471e43dd8186 0x194414588a6884f)) (q (w 0x13de05e8c22886b 0x33d22c9c4950e69 0x164c39645a592da 0x1cd2310c2af0b27) (w 0x12543e8465992e6 0xbb425b466d8f12 0x14193894513fe 0x1b5618d8a128d9b))) (q (q (w 0x1b523dac98d0035 0x188400d87b50716 0x1e1c24b87c08dab 0x1cb424b87328fa3) (w 0x1f1236ac6d50fc3 0x1b52410c78b092e 0x125c3a746d5855e 0x3e408c48a58e92)) (q (w 0x145c5cc81ac92b7 0x124439b49658abe 0x1b5636a89698e5a 0x1c61983c9131d) (w 0x281e0038ca88793 0x295236ac2af0da9 0x91a577c2c30a6e 0x2dfe61d8b7d8aee)))))) (q (q (q (q (q (w 0x36922ebc8e50bad 0xbd41b948e591ca 0x11041db803f1346 0x2e7e194801b11c6) (w 0x118402885d70fad 0x2e7c2f8844508be 0x2c0f4801b0652 0x1cd424a8a7d0f16)) (q (w 0x12d476586d50cda 0x19b636a800a8baf 0x175e4d582af0bad 0xc9c0058b2917b9) (w 0x271406447d78daa 0x18c00d8d6d0daa 0x1b5476687d70012 0xabc03347d78bae))) (q (q (w 0x2ca62eb86d51d9a 0x151c0b0817f048d 0x145c2bb845f173f 0x251c02084430882) (w 0x35b43eb8b29129e 0x1b5400d8ecd064e 0xb222ebc9ab0bae 0x117422d85ad0806)) (q (w 0x6c462843b08be 0x1f5e1de8ecb0daa 0x15fc3eb824105e5 0x1f2a3ebc3bd0daa) (w 0x12d2462c791092e 0x175c1de87d7146a 0x10c1bb45d78036 0x1d4c24887488faf)))) (q (q (q (w 0x175e2eb89688923 0xe2c4d183b312f5 0x84c1e0857e8767 0x175e15785d6946b) (w 0x245600481031229 0xc6c1fe8c8312f5 0x302422e87b492f7 0x2f41df82f312f6)) (q (w 0x164c36a801b0cda 0x268c1ba466d92d2 0x238c22083b1007e 0x1ed600d845f0652) (w 0x23bc20082591149 0x19b43da801b114b 0x164c3da88a30b26 0x268c4f448a38cda))) (q (q (w 0x238c22083b10036 0x25ee33683290b26 0x6c4d189870591 0x117433683290b26) (w 0x25ee00d897b08b6 0x2634191c3230875 0x1f1a594c01b07de 0x125c3e147c7892e)) (q (w 0x1f1c3c644978f12 0x19b459485928f8f 0x1eec49388309653 0x6c1ff88ef0b06) (w 0x1b5459482f3073a 0x228c46288210b26 0x1f4424b85d70f8e 0x46c00d449792f6))))) (q (q (q (q (w 0x29ea24bc593092e 0x6c3da8b6f0716 0x19b43f085d7096e 0x125e4b48593092e) (w 0x175e163834915c5 0x50224bc2af092d 0x27144788735092a 0x6c1c987231326)) (q (w 0x12420a0c87b092e 0xffc20088eb04b2 0xabc0a0897b0036 0x1c3a248c9ab0283) (w 0xffc452449581fa 0xabc0a084910036 0xca44f484408283 0x26fc53644919992))) (q (q (w 0x3a2a24bc4b90016 0x2e4424b8845055e 0x10c1ff83fd131a 0x6c44882e906ee) (w 0x1f8431081410daa 0xc8e19189d08283 0x2a9a0a0c2af0281 0x125e1ff898d069e)) (q (w 0x1f82310c3b11345 0x164c00d814119b6 0x65428b4141855e 0x1b5618d898c8cdb) (w 0x1c3e1fb89a30035 0xdc23dac6d50035 0x1f843da843b07da 0x1f8400d870f0b26)))) (q (q (q (w 0x1ed619489148e1f 0x2632387c70f0b25 0x1c3c4b447bb863a 0xd5e1ab87808e1f) (w 0xe4c1c5899f1345 0x6c08d870e8f03 0x271439445938b26 0x22441a3890e8e1f)) (q (w 0x164e2c989688f8f 0x5045f047d18262 0x6c20087e19266 0xfdc7508b6a9043) (w 0x21ee0a08dfe908b 0x228e16383b713a1 0x1962452c1490e55 0x1419a46599042))) (q (q (w 0xf4c3e8843e918b 0x129c0aa88210836 0x6c32c89810b26 0x110409783748cb3) (w 0x310400547d18b26 0x3f456b4821896a 0x1964208801a91d7 0x308c4d546598fc2)) (q (w 0x22bc2c981310266 0x1e5c24987948267 0x124c3a847978282 0x129400d44938e9e) (w 0x1d461ff8734894b 0x1f8632c801b12e6 0x1f842528cff0fa1 0x4ce32c801b0266))))))) (q (q (q (q (q (q (w 0x1e5a3e8c4e91621 0x19641ff8493049a 0x124e00d859302aa 0x13a4268818f0e39) (w 0x33fc571471d9a3e 0x129420483ff0926 0x1f84099801b0cb2 0x1f8400d86591b8e)) (q (w 0x22bc00d8cdb0267 0xcca249c9730e6a 0x21ec3a144a5868a 0x1e5e12687288cb3) (w 0x26ac00d83ff0cb1 0x5043cb872e8fc3 0x1e5e12687608283 0x311243dc9811145))) (q (q (w 0x6c32c8493111e 0x5040aa87e10266 0x263200dc5930036 0xd3c28941338642) (w 0x124e45287288283 0x164e2f185db100d 0x1f72197c347065d 0x177440245e39d32)) (q (w 0x4fc39546598bb6 0x1dfc4e587888fc3 0x34cc3c248a58f06 0x22c2457ce5d0eaa) (w 0x1e243cf87f300be 0x3b043df48ef8036 0x24560a387e891e3 0x25da493c06d0c81)))) (q (q (q (w 0x1e141458a3b1116 0x1fac3ec87e91a4e 0x25a60a387829117 0x22024b9c9150f11) (w 0xc3c00d80d70522 0x26ae0a7875892f7 0x6241e7852515f5 0xa2c5f68dd50b86)) (q (w 0x3d4187842b1666 0x127c35888bb0d5e 0xa2c2f143cf8036 0x1c5e54e87168bc7) (w 0x6c3ef85e30706 0x1ef44788b328bc7 0x20f2536c4990f96 0x1c5c4bb4a9d8036))) (q (q (w 0xa2c0a3878b0706 0x126454e89730036 0x1c5e465849e8933 0x25ce00d8e071a1d) (w 0x2cba4bdc19f12f5 0x3843964ad789ea 0xb0c162847a95f7 0x142c52f842a9653)) (q (w 0x193c187819f1b4a 0x297e00d86d301ea 0x157a0f9c1f30e71 0x1a842474b338dfa) (w 0x5c431d81dc8d43 0x148c1d6463b8036 0x25a43ec43ad8912 0x12cc1a982f69743))))) (q (q (q (q (w 0xd3438242f795be 0x16341d685c28e0b 0x6e445d887101c6 0x27f442888a512e6) (w 0x38e00d87890ac6 0x13f20dcc4a915a5 0x11ec1d6c34d06a6 0xd1c5cc87048b1b)) (q (w 0x2ef61458e6895a7 0x181a5eec28b12e5 0x122457846078036 0x12263f487fd0ffe) (w 0x1c424b9c0e112e5 0x229a5f0c97714be 0x301630b88a78ca2 0x20d60a280971069))) (q (q (w 0x2032482c9050f15 0xabc6f345938b26 0x2f72606c3ff0802 0x17842228c0d1a62) (w 0x1f8c12c8752981b 0x33f420083ff181a 0x29b41578e2c981b 0x2ef2536cd8303be)) (q (w 0x11143df8a6d0e26 0x221c1ec847b069a 0x1c4e00d8c0d05ee 0x29b63ff824f0f3d) (w 0x2cc09c805110ba 0x38a60bc2af02a2 0x305c3c787850516 0x2f7445980cf01c2)))) (q (q (q (w 0x6c44383e10c4e 0x107c17b847f088a 0x360c0ef87131652 0xf64606847b069a) (w 0x20142c7850a81c7 0x1494187819f03ca 0x170c2448c170a3e 0x21c445980cf0b82)) (q (w 0x2f7414589611176 0x221c4fe88510c4e 0x222a244c01b0976 0x1c4c07184890932) (w 0xbdc443847f088a 0x303459483d9083e 0x10d40a389fa81c7 0x1e62244c7ef0f1e))) (q (q (w 0x25a41578499849e 0x11146c181df136a 0x1cda389c01b0fc6 0x53c56740e381c6) (w 0x221c3df874f177a 0x384c3f5488b8036 0x1fac5f087e892d3 0x297c72b8e5a93f7)) (q (w 0x21d21e7c563079e 0x1d641c181e9029e 0xa2c4fd83cf0ffa 0xf3c2f187d8879f) (w 0x16bc20389d71116 0xd3422282f701c6 0x303444383d908f6 0xf3e1578c1481c7)))))) (q (q (q (q (q (w 0x1cfa2f1c1ad0a2d 0x1fba1e7c3cf0e36 0xf3a43ac8050e36 0x1e121e7c44509fa) (w 0x6c244488b92e6 0x222e145888a8913 0x332c4fe84350f15 0x13f444586bb1d8a)) (q (w 0xf3c00d88870912 0xd4c1a684450e66 0xf6423d8b290e6e 0x1aea071c0e3181a) (w 0x38c39c840703e6 0x7a43ef43cf981a 0x26d40ef8d83086b 0x1d4c3ec814f0516))) (q (q (w 0x11ec1a68445079e 0x38c2038c0d07b2 0xe0c3ef40e38036 0x5143c543cf8f7a) (w 0x6c41e871b0eb6 0x222e18789da8913 0x25ce3ec8dc10f09 0x1dc2071c0e30e89)) (q (w 0x233c00d89cb17aa 0x1f224fdc01b13fa 0x179c3f14acf8bce 0x2f7600d8836977b) (w 0x2f8600d883d0fb1 0x1fa2332c6650e9d 0x3abc3b649ab9356 0x35c1448880981b)))) (q (q (q (w 0x1fa43b68d27033e 0x14c455a4c178036 0xd4c55d847c9883 0x2dd2622cadf0966) (w 0xe0c3c54b758586 0x94c2fb4c838efe 0x1db44f08bd49953 0x11d439c49e18036)) (q (w 0x32f60a6876a97ab 0x37ea664c3fd1129 0x135c26485790b02 0x26141ec86fb0ab6) (w 0x38cc4fd839d07ea 0x236c41b883d0e0e 0x111460b847d06a6 0xf645ba841f0166))) (q (q (w 0x2d6c00d80e31992 0x332460b88db107a 0x107e00d844501c6 0xeb65ba8c450759) (w 0x1f643b582890e25 0x332423e83ad083e 0x107e07183d9130a 0x20a4389c2590ea9)) (q (w 0x107c23a84790fde 0x7cc41e49fb81c6 0x6c22288db1052 0x38c4fd847508f2) (w 0x30343df441f883e 0x27f466488cf0fd2 0x27ee071801b088a 0x38cc38d814d0ee5))))) (q (q (q (q (w 0x2fda606c01b107a 0x2fde3b887fd03d2 0x351c2228c0d13f5 0x27c450649fb883e) (w 0x35c144839d1076 0x1db43f589e10fce 0x303400d8d470fde 0x351c22289fb188a)) (q (w 0x27860718cc9083e 0x1dac3ef81e91535 0x111466489e10fb2 0x278600d841f01c6) (w 0x19924f8c0e317aa 0x20f44148e5b0e36 0x107c6a384450036 0x27c407189e108f2))) (q (q (w 0x35c0cf8880883f 0xffc3f4876d1a4e 0x7146c146658036 0x12d4463822b054e) (w 0x165c32b825d14b2 0x11f41a9834d01c6 0x220620f83ff07b2 0x181452f8e0904d9)) (q (w 0x27860cf86b90d5e 0x127471983831cb5 0x27c600d85ed093e 0x22044f889e117ed) (w 0x195c1418665080e 0x107c1ff859707b2 0x2992332c44501c6 0x1c1423e488181ae)))) (q (q (q (w 0x1dac0a589b503be 0x195c14187d9088a 0xffc071859707b2 0x6c20f84070ea6) (w 0x111421ac9b5086a 0x165c1ec86570506 0x1d4c3b5814b01c6 0xffc33287d9080e)) (q (w 0x38c550801b083e 0x1952332c41f0806 0x8ac136857d199a 0x145c4838167032a) (w 0xa0c2cb886709ea 0xbfa32ac01b01ae 0x19bc1c082cf09b6 0x271c15d8b770196))) (q (q (w 0x21404386550fd6 0x299432d86130216 0x1db43f380d70292 0x165c1ff87bf0eaa) (w 0x21600d8283080e 0x139427a890703dd 0x6c440408790ce 0x7a40a789b48197)) (q (w 0x1abc06587470ee6 0x165c042808713e2 0x21600d8283080e 0x1dac0a582830869) (w 0x2143ec84070ea6 0xcdc1a68353068e 0x165c1ec865708fa 0x11140718665188a)))))))))) (q (q (q (q (q (q (w 0x2a8400d841f07fe 0x216071841f0806 0x2032043c01b102d 0x27f2065c5e10bce) (w 0xab439840e393be 0x52630487b68217 0x29020a5c2ab1bcd 0x3a4c4e589610b02)) (q (w 0x1cc20a7c30f13fa 0x10040a542cf810a 0x53a0a5c47f059e 0x19642c9414f8036) (w 0xcde2f0874485ff 0x34fa1c0c5e10fc9 0xffc0a5441f8c92 0x11cc754414b88fe))) (q (q (w 0x214085443588de 0x1d1435d87388217 0x49c350873c88ff 0x10d423f45938036) (w 0x26144eb447f8296 0x1956127879a8c27 0x6c32cc83d117d 0xe0421a8be08ccb)) (q (w 0xe060a5844508fe 0x1e3c23fc24f0ef5 0x335240bc1470d43 0x10d43988881855a) (w 0xe060a58381010a 0x10d63d389cb0f61 0x52a48ac9cb1229 0x32c33249c799fa)))) (q (q (q (w 0x22924efc2ab0ccb 0x277c15688f1122a 0x16b41ce8435138e 0x20e404284450196) (w 0x2e4a452c381096a 0x11ce2398bf5134e 0x6c443883d1829 0x52c4528473088a)) (q (w 0x33541c084b51072 0x20e40a588a508e6 0xaac0858381096a 0x163a085c737059e) (w 0x1c4444585bd03ce 0x1a8c07a890112ae 0xc3c303842b052a 0x37f20f3c01b0a3e))) (q (q (w 0x6c1c186db10e2 0xe040dc888a8703 0x79c1ce8cfd0f5a 0x1ec43dc87b30f6e) (w 0x32c25d84450f4e 0x79e47886648373 0x1fc43f4814f0fd5 0xe0440b883c8703)) (q (w 0x32c22282ad03ce 0x52c08581b919fa 0x6e4155801b010a 0x32e042814b0216) (w 0x25fa0dcc3830ff9 0x21c43748bbb056e 0x79e1c186db0da6 0x1fac445891712ed))))) (q (q (q (q (w 0x1cb215bc7f10fd2 0x79c37543818b26 0x1eb444581e90706 0x1e9c3d887b90f66) (w 0x1e54126874e83cf 0xda418781b888e7 0x12020dcc01b06d6 0x17c3c8878b120a)) (q (w 0x127c35786810372 0xfd409d82cb182a 0x221c23980c70222 0x18f40ec40c78036) (w 0x25d462a8c150372 0x5840be84d30596 0xa042d98195035e 0x31c00482150afa))) (q (q (w 0xaac23982ad01e2 0x101c5a283ff088a 0xe02063cb0d06aa 0x11140678cd518aa) (w 0x1e24445878a81e3 0x21243698deb0f22 0x305424f86b90d5e 0x11cc07881110276)) (q (w 0xaac1fa808f0182 0xd54063800705de 0x221c5a28407161a 0x32c1ff84a903ce) (w 0x1114042810b0296 0x20d43ac40c18036 0x1e24063c79f0ffa 0x127a078c6d90fd2)))) (q (q (q (w 0x6be00d87e91356 0x127a1c0c9690fe1 0xc3c28283811cba 0x3d44ab86af035e) (w 0x33c076842d0d46 0x3c207ac01b110e 0x3d414082ad032a 0x15dc155840708e6)) (q (w 0x12a40f380c1073a 0x42c0a580cb07fe 0xb52060c445010a 0x1baa063c48f018e) (w 0x1f0c3e281e91bc2 0x201a078c7bf0f96 0x2bfc56840f59a7e 0x127c35c866301ea))) (q (q (w 0x13c414182ad1cba 0x11cc15b801b080e 0xaac1418887080e 0x30414e829902ce) (w 0x52c1ff84a903ce 0x32c22280850216 0x12042038eb08183 0x1ee43d987ad0a3e)) (q (w 0x25da07ac7a70f62 0x7a45da41af883e 0x6c43984a083cf 0xa7650f81668533) (w 0x1e2c3ad80971bd5 0x6e215bc01b0f42 0x4ec0288c150e2e 0x9ec43081110096)))))) (q (q (q (q (q (w 0xfb42bf821504fa 0xaac2398c310596 0x6c2038c11110e 0x127c43f80c68097) (w 0x33c0768c151cba 0x56a063c01b08e6 0xaac0638111055a 0x221c222804b000e)) (q (w 0x101c608835507fe 0x212469f82b68097 0x397424f86b90cc6 0x101c44382ad182a) (w 0xa0c155801b01e2 0x20e423d80f50096 0x111406583ff0182 0x42c197814b010a))) (q (q (w 0x25c394404b8e6e 0xbfc22284348183 0x1f1462c87c0818f 0x32e3e587c91c56) (w 0x272c47781e90ff9 0xaac41b86e90196 0x31c15682ff088a 0x12d441c85ad073a)) (q (w 0x6c042810b0096 0x7a44588798818f 0xab43c182ab00be 0x6c3ed87df05fe) (w 0x21406387bd0f56 0x53a063c04b0216 0x1e9c3d884450bba 0x31a065c7b90f66)))) (q (q (q (w 0x178463140ed87fe 0x20f415688f081e3 0x3d600d80f10f7e 0x305415684070911) (w 0x32c22280f501e2 0x42c0768085018e 0x21408580cb0556 0x22c402f8782818f)) (q (w 0x6c1558799055a 0x2143d587bd03d2 0x1f7c3f285dd0fb6 0x12e085804b018e) (w 0x1632063c1471775 0x271c17b8b2907b2 0x31c3bd40cb8096 0x31e3ca87a10f36))) (q (q (w 0x31c12788750f91 0x214443882ad088a 0x32c167801b11b2 0x31e16782ab138e) (w 0x1c142ad8ad70a2d 0x11ec1a38353069a 0x34540f489408197 0x1e82076c01b0f8a)) (q (w 0x3052078c7f502e2 0x65407684070912 0x221c22282ad0a2e 0xd1c1a980c70196) (w 0xbdc1ec847b059e 0x1dd2065c04b138e 0x83451c800500fa 0x2e6427a8167035a))))) (q (q (q (q (w 0xd1c382855b0a2e 0xf6423d834d06a6 0x32c4e382f7018e 0x111438d404b8096) (w 0x1eb402587a70f66 0x32c15589c7010a 0x1f600d87208097 0x1d0a042ccc90095)) (q (w 0x38c3c740c78bce 0x32e00d87770ffe 0x111446d8a9d0f7d 0x21416782ad16b6) (w 0x111412780ca81c7 0x21416788db055a 0x32e397873701c6 0x11c4071ccb70591))) (q (q (w 0x12c2598c451576 0x3d6127880481db 0x1e743d084d903cd 0x38b430587a30f36) (w 0x11141ec847d075a 0x21406580ed0096 0x1dcc0a687ea8197 0x42e307873881db)) (q (w 0x1962042c0850196 0x21423a88db088a 0x2202065c01b0096 0x51c3c7411188ea) (w 0x444167414b8fde 0x21602580850196 0xa62065c01b1391 0x25d42f68d2d1bc2)))) (w 0x1118e72 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(13,95),(16,127008760782983),(18,13826056343),(28,4543804506497413293108950467805332),(30,13624508557),(37,9298253509369731408078),(38,97317249196170),(39,1139545409590984885),(48,2877827193384122531846),(59,544757697290793403921059741836),(62,3440768),(66,74962366929142210520268982),(67,70372771102752),(70,1121510119957536910),(85,25993897478173524536410118),(93,1139531115805270173),(95,8523413693780991590534),(96,83566574952471),(97,614087779472288341232139903070),(99,2031745),(101,576511335945879578),(113,1094503917571178700),(115,17530531315172179787726854),(117,27202970889757340920266758),(118,1080987066341130273),(120,1080990366620844071),(122,136355548889143),(125,1040449725315334286),(128,1094495119531794579),(131,981886983952621703),(133,15033663521),(136,72543814246050067708084284),(138,16980254908),(141,123709890978007),(143,76473708761179823164465352),(150,129204025663563),(153,1058469622188794059),(158,86871888822305),(160,1058470171273437386),(164,136351925338170),(165,1117015863494377505),(174,911232676960712175905661231149),(175,222104838832168),(195,891425031574052344718489616454),(215,38690238422652148917960736),(230,138554573168781),(241,1819516375354712104),(248,1966257),(249,15033630753),(251,17833685210871661313736710),(260,92487031332919954129707026),(261,34456525915544701768908806),(263,1139544311555645621),(279,1139543212648267957),(290,8892371093253520957623),(301,4427461800660425834520),(315,103915862712458),(316,6973675491067398676618),(334,9187519004478375624876),(352,76473708765689471985008826),(358,297137346941367964621597106216),(359,8966113035201688486074),(377,8486470663288824971398),(378,126458200121478),(388,8855486620551492485288),(395,32039633624114613744893962),(399,954876934080757899),(401,8634067138824709456011),(411,2064513),(427,7896026205551489114135),(439,3800263490556664102922),(448,9298240005718076661856),(463,1085484072322023622),(471,846853145309238580850876645446),(473,8966131047950527881366),(474,133605830647955),(484,8929206034605582499975),(487,8855419053355559501905),(490,995415378779332754),(494,74961887142613322904117342),(495,626472924476808986263375126680),(505,4722636725238385393696),(524,136354475983000),(526,7626502961104250170341420549374024),(530,316941969976580766386052390937),(531,34759827421229969580310534),(539,128657693171867),(550,215417284494804797527227973638),(575,100066162319390),(576,4169450602750603288608),(578,76171255918323485374070989),(579,12987070831177098764368),(581,10551974491763392094230),(582,1540294300586926150),(583,12765628834750780792858),(584,8117553795113699328134),(585,10470228001),(586,990912328303370379),(587,9335142496116680614097),(588,119858982232154),(594,1053957225595887754),(608,7261726632732959085979889155498082),(611,891425031574052344718489354278),(614,8523418197380820164758),(624,28411527837543640338743310),(625,26296055236182226260647951),(626,1139543212648169648),(635,8966104026351018393747),(636,4178636939805184104236677517795350),(638,9150670557827942711496),(641,517286689427102108695301729244003095109658),(652,9335174031210683580598),(660,74962256289190917616443486),(661,33853944816841031007174696),(669,8670987640872774353051),(673,9335151511563211866284),(690,940873120095320660024565923891),(694,1878064824006098994),(707,8195009592078595304595239553302568),(708,309520375144662246738926862376),(712,4427745561526441508913),(714,921139219441970303187357696050),(722,9335151500564874297500),(723,9150688575525389566132),(724,1135030266030686301),(726,9298276039463033012434),(740,9335137990317962666160),(745,15033884705),(747,8929291605748087439565),(748,28455207006),(753,8707921659766498492554),(759,213856219643910),(760,8486466158039661658246),(761,216055242899462),(762,218254266155014),(763,213308745809960),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(768,3023169),(769,4722803383716721328160),(770,3547451),(772,102264782921786),(773,2031671),(774,3186971),(776,3318043),(777,9298280541963685781725),(778,3383583),(782,3514655),(783,4722789838828884639758),(784,8302021239699354034383),(785,218256548134952),(786,220455571390504),(787,28992077918),(788,3187043),(789,990912328437547147),(790,30829600882747125929402374),(793,3186987),(795,13577853047339735679024),(796,3984978645767281836046),(797,576517380843585550),(799,38689795660247136882442254),(800,34456378341592113233592338),(803,3350835),(804,3121473),(805,3547447),(806,8633787858466026315806),(807,3383611),(808,3416379),(809,3984978645767349035034),(810,123157517115488),(811,76473561110659443088392348),(817,3547457),(819,9335137998015013822650),(820,3187015),(821,218258695880776),(822,129758144315435),(823,224306009833544),(824,3219805),(827,3252597),(828,921139219441970303187357958226),(830,3318091),(833,3481935),(834,3514703),(836,5132063720829772909830683879964879),(837,3285329),(839,186372858675272),(840,2596457950851484390714305753350176),(841,21269980672137193424543189719942021152),(843,316947410253454002461937500182),(844,34760602292582301121044559),(845,3514711),(847,282266651374322594358569009170),(848,136351656951838),(850,3514715),(852,10551929453568162258970),(853,37480131907821365445066780),(854,1090000867430719627),(857,4442347877523953975022446889402390),(858,13577312604388663763017),(859,986403780672577675),(861,68725987041312),(864,2941249),(865,3449191),(866,3481959),(870,73148683042801838890008711),(873,3383659),(874,1013430327111704779),(883,576508585757302815),(886,1139544862318485724),(887,316941969718276779521580679193),(888,1139539913039519931),(890,3383667),(891,3416435),(892,3449203),(893,76473708761179823500034248),(894,1441249195926708256),(898,132505983885488),(900,36574286156395327020204064),(901,1040449725315760270),(902,9298276025712023183453),(903,15101165592),(905,123155503849568),(906,4722929496601989464156),(910,76171514199766513923932342),(911,15200693646216236204092),(913,8486488679886492393677),(914,4722884453457749270607),(915,4612231007314855395377),(936,16711950422),(960,9335147004664445804751),(971,138548666662967),(980,7896044219949998620695),(986,8929210537655454359691),(989,1058469621920293067),(995,70730683838633239379574991),(998,8043744286519219970071),(999,123159664664662),(1000,9187564043226314358990),(1003,936862535571259531),(1008,10469253151),(1019,138544975405088),(1031,100949475365906288218857546),(1032,14228791499),(1033,113813010628689),(1034,113813011112078),(1036,10551947470165694996502),(1037,708176663915671796788658708502),(1038,94018848546950),(1039,2941215),(1040,70730536206127803474788490),(1041,8264979067335235330075),(1042,1094503917638443206),(1043,139102986346675),(1044,14430077081),(1045,3383599),(1046,13577312604388730871887),(1047,193520556703775),(1048,1693419988130340967),(1049,2892063),(1052,133605831188693),(1053,544999334170386526),(1055,576514084926259232),(1056,38689869460746878073749542),(1057,1058466873409683663),(1058,76473708734155477426561224),(1059,116562125701262),(1060,3547423),(1061,37480722275684918531293224),(1062,1360143716006101034),(1063,76171182126821591346446350),(1064,28723642462),(1065,2482463),(1066,86441775180671684450902047),(1067,1080949679992578107),(1068,10551947470165694996494),(1069,10551974509357457203214),(1070,1360145915297792014),(1071,15032655903),(1072,1094477525801844870),(1073,139104596893867),(1074,38687840102695747849551898),(1075,1139543212648366288),(1076,14161641672),(1077,1013430323420307610),(1078,1139547611231568050),(1079,309517654397566396361548759069),(1080,3514721),(1083,123155906568222),(1084,123155503915032),(1085,73450877631245545411035336),(1086,120407060603014),(1089,2580767),(1090,123157785616442),(1092,123159933100122),(1094,3099395317540793450536),(1095,1013431426891784399),(1096,1040449725382910154),(1097,9335142493365619548306),(1098,139103322218696),(1099,76472638732920062094139546),(1100,3481903),(1101,9187568547373012902034),(1102,986406529451647123),(1103,1085491219147604166),(1104,1013426478418354376),(1105,8966171583096624423118),(1107,1032515439619671655611281924127),(1108,3449175),(1109,2810143),(1110,28412966809682179250143254),(1111,123155906756641),(1112,4722830405312002261006),(1113,3547439),(1114,986402131404865678),(1115,139103053766856),(1116,38689205287875585987837974),(1117,3416445),(1118,136354475016247),(1119,136354475720800),(1120,213310893555784),(1121,98416693690502),(1122,1053962173263995015),(1123,1139547611231699122),(1124,1094504467595583658),(1125,2892111),(1126,1139543211977187537),(1127,3416411),(1128,3357699279667662995482),(1129,136350046101534),(1130,136353804197974),(1131,23879015370781403396653070),(1133,16644833409),(1134,936862535235387526),(1135,1013423729370775712),(1136,3210048738393644539918),(1137,990912328639307915),(1138,11585690271164783878194),(1139,563001633689305117),(1140,1035930179346415677),(1141,1058466873409265803),(1142,13208413754460270542886),(1144,1008919576832491553),(1145,8634085096041432768608),(1146,28411527819529241829228558),(1147,132505111175335),(1148,9150670557827942449320),(1149,8486340030308973068315),(1150,16174882992),(1151,1080987069764386958),(1152,3481969),(1153,133605831123122),(1154,8855491084563197567006),(1155,129206173802669),(1156,1135039063399211180),(1157,1040445877024571527),(1158,11585118287070851473434),(1159,70730683825120790760251596),(1160,986402128183541899),(1161,1035947773277192231),(1164,986406530055766216),(1165,118208171532426),(1166,113812742193233),(1167,98967926169768),(1168,1135043461982617789),(1169,1918659564040838266886),(1170,3947837442596651810822),(1171,34456378341592113233592343),(1172,1360145915297710094),(1173,136355146186807),(1174,4722636725238385344526),(1175,936862532081139847),(1176,13651153631026661179442),(1177,16644243511),(1178,1117021362931564587),(1179,138550948626493),(1180,164380478373928),(1181,990912328639144095),(1182,132505379938511),(1183,1612345298024710199),(1184,576512432571498534),(1185,129207784136843),(1186,1058466322848465038),(1187,8671005666816961405067),(1188,1139543212648317098),(1189,113808983597131),(1190,111834973357709642949214290),(1191,8486466158036507517062),(1192,1121523315976560841),(1193,1139531116342493384),(1194,2176950011520534855686),(1195,3481963),(1196,139104060407989),(1197,66499000599488434212601996),(1198,11585073225236054728730),(1199,1630362445917274171),(1200,3416427),(1201,851282596369686674),(1202,72846488553444473883279498),(1203,1085481323139809415),(1205,4722848419710847377458),(1206,139104597278893),(1207,9298248997517256466510),(1208,1058466323049865370),(1209,708169410360627974136431861792),(1210,1966129),(1211,14020088508102268911676),(1212,9298276039463032750258),(1213,37782879880570134352846877),(1214,1094495120404332698),(1215,13577366650333239574576),(1216,123709890977992),(1217,995413729243398294),(1218,1810641),(1219,968388282987135177),(1220,986404880519880904),(1221,1139544312226996437),(1222,15101255884),(1223,968389382498336903),(1224,1013430876397363357),(1225,16711950540),(1226,14228750535),(1227,121510196502728),(1228,264950301456979708518854885394),(1229,1914089222441615402),(1230,9335151511563212128465),(1231,76473524289237686672859340),(1232,9335151511563212128460),(1233,123709286916303),(1234,71635164175162867347488782),(1235,132506252378321),(1236,16712106089),(1238,123709823721632),(1239,139104060407869),(1240,16980476117),(1241,8043618171433854951451),(1242,3579091739246187642912),(1243,8634058125577939419334),(1244,1094498968963555482),(1245,1058466322915647686),(1246,118211594494102),(1247,118209782145162),(1248,120410617782426),(1249,10551929440923711389721),(1250,15101165721),(1254,563003285842837578),(1255,1292566082363932698),(1256,8634067138824709456076),(1257,130304812941480),(1258,9298244509318241714380),(1259,76171514199766513923891408),(1260,7505387856700126030729720984199195),(1261,13356005721448725102666),(1262,1121528813870252208),(1265,86441664356061815668711446),(1266,1040449725517127830),(1267,936862535235461278),(1268,114363102093451),(1269,32039412254177976394006534),(1270,1139539913509396685),(1271,1139539913509298381),(1273,3210048751038095417370),(1274,1085494518957400233),(1275,12987052816778052313120),(1276,102266125508755),(1278,27918336094),(1279,1058470170803519626),(1280,4722929486155688968221),(1281,123623216985036756824997898),(1282,316950432973831391612175253536),(1283,1089990971020664967),(1284,76171292834334579537576138),(1285,6863008549520195027115),(1286,4722789854223926706202),(1287,4722789853673566847002),(1288,1058459725509836934),(1289,114363102478471),(1290,968389382498762887),(1291,1085491219147604103),(1292,8486466158589753508040),(1293,1657386792527863887),(1294,224858516987944),(1295,1121523315976364201),(1296,1121529913046130869),(1297,73450914556265487358607560),(1298,8560329705974331457736),(1299,1040455772629557383),(1300,9187577560622870315190),(1301,936862535235461255),(1302,1139547611231781084),(1303,11585037213481465954335),(1304,8671005660219488985293),(1305,71032878418060948539039944),(1306,1094498968694874259),(1307,9335174031211019157671),(1308,1121529911972389045),(1309,12765561280205473407007),(1310,614085967264501865862003089479),(1311,1058466873409683661),(1313,36272091640008665385730100),(1314,8966180598543021457585),(1315,1121528814004240556),(1316,981897982156300423),(1317,1441220604195110944),(1318,8707921672962785788108),(1319,37783101295536165739692064),(1320,1139544312227045589),(1321,123709354016928),(1322,1139544861982859464),(1323,98416425255046),(1324,1121528814205984976),(1325,5050916748228279694519476251222048),(1326,9003105606939157643476),(1328,4206335084793312657414),(1329,1121529913046425813),(1331,36574212144214308915871762),(1332,4464346277208798609414),(1333,9335137995815588069581),(1334,136355146809450),(1335,1040449725516931207),(1336,4722789838828884672534),(1337,576504185160458262),(1338,69521130771167260804972683),(1339,4746653365566915466453483746058440),(1340,9298240006267967611082),(1341,76171182131347190535807180),(1342,12281397278),(1343,76473450479738995181469900),(1344,33853944816845430664527921),(1345,33853797224878442478633000),(1346,8117553795113699328138),(1347,1058466873409667279),(1348,76473745650166570851860680),(1349,120960977616923),(1350,120960977551387),(1351,1022604971449958754996294475818),(1352,9335174027361318961352),(1353,75264524642109967228846280),(1354,118211594018951),(1355,1062978719844114637),(1356,7383693401798483610300883088785451),(1358,70375254491168),(1359,25994783138088232987738118),(1360,139103053611165),(1361,1139540461520126109),(1362,37480832969660159670714408),(1363,1139547061408858332),(1364,9150670557827942645841),(1365,1085494518957547718),(1366,1085494518957662409),(1367,1666456664482406450),(1368,1121523315976626377),(1369,132506990485703),(1370,132506990485680),(1371,76171477315286115515269330),(1372,1094504467595583690),(1373,1139544311555875029),(1374,1044962120432017577),(1375,1139544311555612853),(1376,12322848430735546228806),(1377,130305953980587),(1378,986374640459923590),(1379,1085496717980950733),(1380,8892371099301170544844),(1381,1630361895557636173),(1382,198465338834984),(1383,136353267327054),(1384,316950433269001833483577294880),(1385,1085496717645291693),(1386,213864339881990),(1388,134702188298408),(1389,127008761258150),(1390,32039854976035745423245318),(1391,73450951463264434129682638),(1392,139104396075209),(1393,8929215044004330766538),(1394,8929282601297611768013),(1395,1085491220020101280),(1396,777500098112323837167787278395),(1397,563001634427633696),(1398,12618090917005437362255),(1399,1139544861915750605),(1400,114852565094405882478395452),(1401,9298244509318174605513),(1402,120960977158219),(1403,599233709292125307270466224332),(1404,139100906021032),(1405,86867525984283),(1406,121510733349021),(1407,16712007797),(1408,13651113095329265180691),(1409,1044962122311057576),(1410,1139544862318362829),(1411,1058466323184050376),(1412,12618090908207934595091),(1413,1085496717980852429),(1414,16711868620),(1415,1139543211507310793),(1416,1044962122311319758),(1417,16711778457),(1418,8892389116998885998797),(1419,1139539913106604205),(1420,1094495670428213395),(1421,1121528814205788361),(1422,284744042610167870445854998534),(1423,100616455241779),(1424,139104932921525),(1425,1139547609687875765),(1426,4722888963654916227154),(1427,1612416766616059942),(1428,1135030266232520905),(1429,1139540462862180509),(1430,1139539913106366621),(1431,11879669928),(1432,1062978719843696715),(1433,96722957962777731638190112),(1434,9335174031210750632136),(1435,1135039612953878729),(1436,1139539913509134509),(1437,911200342474988358849300062256),(1438,130306826453197),(1439,1139547611231641815),(1440,1139541011611418792),(1441,986403230916870298),(1443,9335169527061702738093),(1444,76473745663681218024734920),(1445,76473745663681217957617864),(1446,195166803951656),(1447,9298280541963551113388),(1448,1044962122311327951),(1449,1035945575999725770),(1450,129207314849999),(1451,8929237562002467578061),(1452,1058462474557808840),(1453,123155906789409),(1454,1139547611365736648),(1455,215418191484335433024773701642),(1456,1103511116020621519),(1457,8929215044004330725581),(1458,986399382491603098),(1459,13651153627726985224245),(1460,846849518089057877544720253000),(1461,76473708765686172778922184),(1462,114363102224523),(1463,1058470171206344843),(1464,1040445877025063113),(1465,14020088512500852293692),(1466,1008927827197239452),(1467,224857711607857),(1468,10551929453568162258958),(1469,4206100871226155401234),(1470,8966140052949014200470),(1471,601708682491827883464031781014),(1472,109415461452963107158966287),(1473,1612398074985767010),(1474,100066833784975),(1475,14832722120),(1476,1099011914909573335),(1477,1121529913046376658),(1478,9298244509318241714379),(1479,9187564043225576104141),(1480,1058460275534569670),(1482,76171514199766512648708300),(1483,1085485721589465289),(1484,129206173704365),(1485,139104396075212),(1486,86441553801713007995387935),(1487,5111761502976419162642285142917254),(1488,1008926173902356513),(1489,28723388447),(1490,316946806048821131826218532896),(1491,1044962121035997319),(1492,133055538421906),(1493,1117024664487215302),(1494,9335169527061703000269),(1495,100067437764751),(1496,130306356682952),(1497,136905574113449),(1499,1540294300586926102),(1500,12322934001327489499150),(1501,12987016787981905813536),(1502,136354072633434),(1503,1139544860976062652),(1504,139104597410001),(1505,139104932864221),(1506,1139547610023592096),(1507,4722789854223926640666),(1508,8892375600151817486536),(1509,136904298864847),(1510,205060126621702),(1511,9335174030110165172429),(1512,138554908754100),(1513,1540278906819895327),(1515,74962367014719950362837190),(1516,32038674276311596202786826),(1517,9297978754050212732982),(1518,3383424),(1519,563003286043885597),(1521,1094503917571096746),(1522,1089992620221554834),(1523,968387732626915470),(1524,968387729405624455),(1525,1842004685268148230),(1526,208915598639157),(1527,26038665265),(1528,4611951757196500664346),(1529,1824007878944710662),(1530,123709890822301),(1532,27112407089),(1533,8966158069548157419667),(1534,1013422077150216348),(1535,16309305557),(1536,133606435250389),(1537,119861130453138),(1538,710651029405472784137509625887),(1539,32039412254177976394047494),(1540,120960977551507),(1541,1121528814138884321),(1542,8855364982674320793692),(1543,8966176092743230144716),(1544,1121529913046163637),(1545,1085497266528559277),(1546,123159732207712),(1548,1139531116342476954),(1549,1896072624640639014),(1550,986403781008212107),(1551,1085481323207401670),(1552,181972664418344),(1553,1094495120403939478),(1554,8966135548799832473746),(1555,130304208887976),(1556,114852675792886373519163437),(1557,1094498968963571890),(1558,73450582456316567458594962),(1559,18438037404183536125165574),(1560,1040455772025569414),(1561,968391031765778567),(1562,2176950014819271065606),(1563,8523332624589249888414),(1564,1035951071812124711),(1565,1040455773166624934),(1566,9335146996416699236506),(1567,1121528813870399654),(1568,1139543212648112304),(1569,9335092956520846581959),(1571,8634058074443668545626),(1572,30829600828698431366184966),(1573,13651113095330943262770),(1574,1121528814205796553),(1575,136905573957836),(1576,129207784546474),(1577,10603847695),(1578,13825720335),(1579,38689869460746877604061239),(1580,1657391190910009447),(1581,1058469622188712090),(1582,7600896314770914394139),(1583,8855274911783164182555),(1584,106390195055573523063111709),(1586,563001634427650090),(1587,6774919088359350094984720541106190),(1588,1657386792527921249),(1589,436900844861259805),(1590,164378196393990),(1591,837756402579759239),(1592,213862662881379),(1593,73450914551752541345202310),(1594,1094503917571063974),(1595,1094503917638443174),(1596,127004733890631),(1597,1085495068646342832),(1598,1139543212648366256),(1599,4427691511731091570732),(1600,73450730012249808406995078),(1601,8855364983771751915550),(1602,1135043461848514770),(1603,1139547611231781052),(1604,8486321992267675230262),(1605,1139540462124204220),(1606,1058466873409249419),(1607,1139544861982433437),(1608,123159598211278),(1609,213308745809945),(1610,13577348635934797389872),(1611,120406858768467),(1612,1085494518957547689),(1613,134705611301043),(1614,9298244509318174744777),(1615,1121528814205984944),(1616,7490215850328657715346),(1617,1139547610761617589),(1618,1139544862318485692),(1619,1139547610761887925),(1620,213313376321576),(1621,990912328639144093),(1622,1139544860908757149),(1623,1121516168144322706),(1624,1139544861982810317),(1625,1630362445917470779),(1626,9298140884736309698590),(1627,133606435250377),(1628,74962256293718161576345773),(1629,65894353330339971014918343),(1630,981870487184031777),(1631,255044061059643080644877484046),(1632,8892398125847945208020),(1633,100616858067082),(1634,1121524415823773900),(1635,1058466322915647630),(1640,15101141145),(1641,1085491219281461263),(1642,15033679905),(1643,1139539913106628796),(1644,8855364996965891448886),(1646,927841589400092687),(1647,13208386729564038815782),(1648,1058466322848104590),(1650,9150666051479267508390),(1651,9335146996416430424203),(1652,1823999081979174918),(1653,1058466873409658961),(1654,1062978719843827884),(1655,747746613329252432615513079848),(1656,9335174030110903369933),(1657,9298240006267967209642),(1659,8671005660219421343883),(1660,13355924648408021327914),(1661,9298244509318241714317),(1663,1121520016971915467),(1664,990912328102273181),(1665,1058466323049701515),(1666,34155733450810477590773809),(1667,9335169527061367193780),(1668,1044962121572728967),(1669,120410617364555),(1670,4612231017210527318076),(1672,8486430102296889712670),(1673,1094495120404078731),(1674,1035941176207327271),(1675,15435489319),(1676,15436529703),(1677,981870484633411611),(1678,708167594684214036332414230542),(1679,9187564043226314096808),(1680,139104933011688),(1681,15703957547),(1682,8486484121854260568154),(1683,8265123242997524987979),(1684,963870386016215063),(1685,4464548966684787605536),(1687,544988887534665760),(1690,27505239328229385457360910),(1691,1117019163639873575),(1692,28110587830386968389304326),(1693,1094502817254269082),(1694,747734221765796387574675292166),(1695,1441222257086529568),(1696,11437247068317056942099),(1697,1008919572671356943),(1698,2914801757321091604502),(1699,16644964481),(1700,123709890470041),(1701,1117027412125221016),(1702,12322888959833724805134),(1703,1824026575072108616),(1704,91284894117785883143143462),(1705,1058466322915647503),(1706,1837537373954220104),(1707,1914089222441812010),(1708,8560329705972183736487),(1709,1058466322915647623),(1710,1751932692720738310),(1711,136905574195431),(1712,2535578531972398459317549885915176),(1713,41875732783973988844894913459260096719),(1714,1139539912234213546),(1715,1085496716705767594),(1716,1085496717511073962),(1717,8966135553199758000274),(1718,8486515704233438339277),(1719,1751930493697449994),(1720,123709085573273),(1721,9335137998015349260457),(1723,1139547609754738841),(1724,1121528813467541680),(1725,1121528813467697312),(1726,1139547611231649980),(1727,11843327642267988451354),(1728,1121528814205984849),(1729,132505983910064),(1730,767614100285683726121861111835),(1731,17833574498879822037737478),(1732,136904298963163),(1733,1121520016233332893),(1734,9335174032310597722319),(1735,61479310120983581885907971940762877992),(1736,61479310120983581885907973590030319656),(1737,9335174031210683621558),(1738,222653185146895),(1739,1360119526280503334),(1740,950361788171845811),(1741,1139544311153205436),(1742,1918659564041710747663),(1743,1139547610829119713),(1744,8670987648569691422859),(1746,1414189110893436978),(1747,777460801270952860481057275944),(1748,37481165011069980727738412),(1749,1139547611231387805),(1750,9335147005214604058805),(1751,13429788193594314154028),(1752,936862535235256395),(1753,4125806661722910735585412702219999988033052682),(1754,38689869460746878073782314),(1755,1010267275345448851108805279782),(1756,7261399777570449922909246547361830),(1757,33853944816841031007215656),(1758,33853944816850376856051752),(1759,563012082136997920),(1760,10551947481162623221791),(1761,234214120738668559),(1762,13577348635934797389885),(1764,136351656935452),(1765,27504981055796855435386886),(1766,28411306458600357314609166),(1767,100061396852759),(1768,138553095626845),(1769,66497856824778177679360139),(1770,14020088509750865256508),(1771,1094503917571121322),(1772,13208332681419566997559),(1773,213308947136552),(1774,1121528813870096557),(1775,131947905556559),(1776,131955220553809),(1777,1824007878944710671),(1778,9187577550176570228888),(1779,16644489368),(1781,10551960991959693385750),(1782,10551929466762301792281),(1783,62128715694112),(1784,76473745663672971553325268),(1785,8855256872091256086551),(1786,8707921672962383143112),(1787,32039965665507386935296006),(1788,1835137),(1791,1491065),(1792,2031798),(1793,200662080110598),(1794,38689094625413994817773590),(1798,4612109406824099479583),(1799,2176950014818465832966),(1800,129359785335496606721720335),(1802,38689205319406831163146266),(1803,4612122918723365871656),(1804,623994319481344947579693301786),(1805,102260688543771),(1806,6863008500583537827867),(1807,1085494517749383337),(1808,10552375329725635362847),(1809,128105185681579),(1811,38689869402176441069002778),(1812,73148314112430563275735200),(1813,8855491110951476633678),(1814,136353267761230),(1815,1139540462795194525),(1818,111829881506892948957519927),(1820,1824007880823758854),(1821,936862535504150543),(1823,13208386729564038815799),(1825,14942254543110431457290),(1826,15704997931),(1828,74962256293718160368271494),(1829,777502516148493539412584661112),(1830,1080992565912535083),(1831,708177872841491411418101317646),(1832,927843788423381007),(1833,1085491220019675289),(1834,85765866643483),(1836,76473745668175471400419480),(1837,1080947480969617441),(1840,8855473044873370263623),(1841,1094503917571096749),(1842,9298275991627162722397),(1843,9298086840441269624910),(1844,7707939643711617773674649356976188),(1845,2596455474971368998528150712074272),(1846,9335137998015013798060),(1847,623995230898868868974619549850),(1848,4722875442960160907296),(1849,9298140900131283918875),(1850,119850727104539),(1851,119859249930267),(1852,86446239720583333241151510),(1853,8117553796212875042955),(1854,9150666051479267893455),(1855,1135035761441079339),(1857,1058470170803527819),(1858,5801308950768048777618012655312918),(1860,1040449725651345550),(1861,72846304045480686862852254),(1863,126457193234599),(1864,34456378341592112360996879),(1866,1040455771018895529),(1867,76171182140359338062487722),(1869,8486484144393913065499),(1870,1139534415481405600),(1871,138546049294443),(1872,1094503917168582871),(1873,1094495670428688586),(1874,11584825526706189361181),(1875,128650578813027),(1877,9150566911255912357917),(1878,981871590654828571),(1880,837753100084658209),(1882,1058466873409659027),(1883,76171182131347190535807123),(1884,986399382491603083),(1885,1245305),(1887,8670987648569691291786),(1889,1139531116342124698),(1890,1035914782559707169),(1891,1842005786659029032),(1892,9335169515515353694236),(1893,1094498968963309715)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4440b384f51a41 0x195c141829b053e 0x165c167844507b2 0x101c025808507fe) (w 0x11e45864111810a 0xaac02580850222 0x1f84396404b859e 0x4464b787c8810b)) (q (w 0x4a2092c01b0249 0x6c1f241298036 0x6e600d84a2829f 0x49a0f3c01b093d) (w 0x6c09541278036 0xa6600d842e8257 0x128215bc01b0855 0x6c24e42cf8036))) (q (q (w 0xbde00d83e885ab 0xf9a17fc01b07d5 0x6c218432f8036 0xd9e00d836686ab) (w 0xd921b4c01b06d1 0x6c1b543658036 0xeb600d861e86d7 0x239a1f2c01b11e9)) (q (w 0x6c4da43e78036 0xfae00d89e287d3 0x27f220fc01b0c4d 0x6c428442b8036) (w 0x10be00d85d8885b 0xeba218c01b141d 0x6c53843af8036 0x11ce00d8ac0886b)))) (q (q (q (w 0x21ba23dc01b14b5 0x6c5b4447d8036 0x127600d8c668913 0x20fa24fc01b15d5) (w 0x6c63244a18036 0x15de00d8bde8947 0x2c922c6c01b1081 0x6c384458f8036)) (q (w 0x16f600d86028b27 0x1c522ecc01b1075 0x6c68e46038036 0x183e00d8d0c8c0f) (w 0x34ba30fc01b1419 0x6c69546278036 0x140e00d85028c7b 0x36fa32cc01b12d5))) (q (q (w 0x6c6da46658036 0x1a8e00d89408d03 0x32fa36cc01b1161 0x6c70a46db8036) (w 0x1c2600d8bc68dd7 0x383238ac01b18d5 0x6c21247178036 0x1c6e00d8dee884b)) (q (w 0x39aa390c01b1c4d 0x6c27047758036 0x205e00d8dcc89c3 0x318241ac01b1cf1) (w 0x6c27c48378036 0x20ee00d8e8489f3 0x2e9241ec01b1401 0x6c348483f8036))))) (q (q (q (q (w 0x30e00d80c28d23 0x14a2420c01b15a1 0x6c73845298036 0x21be00d88ac90a3) (w 0x37aa439c01b1c09 0x6c35948758036 0x6e00d83dc8d67 0x327c6af853f17a1)) (q (w 0x21fe352842c87bb 0x157c50c834914ed 0x26443748818726 0x103c5a48336910f) (w 0x229634d82f69117 0xd5e69483570ef5 0xffc1c98cff16a5 0x22c61568158915b))) (q (q (w 0x236629a8b990abd 0x222e3a084091115 0x1eba473c8ab05fd 0x1f72477c76f0522) (w 0x2f0c19b48f5833e 0x1564526488b9116 0xc6c4484559872a 0x245e1ca8cf0922b)) (q (w 0x15524a0c65b1495 0x1abc37482cf0686 0x11241674969870a 0x34c093496b86fa) (w 0x1400480c892df 0x185435781b89357 0x271e43a8383136b 0x30ba4e4c18503ad)))) (q (q (q (w 0x1ac0198015030a 0x4a409381db03b2 0x272e11288491166 0x304a1dfc3bf13c9) (w 0x232c16749df8a7e 0x29640e489dc93c3 0x14d629a8c9e93c7 0x27c60cf8a4b0a59)) (q (w 0x188a4fdc9c919dd 0x272c15d462384aa 0x9240af49cb8cc6 0x65c0ce89fd8bf2) (w 0x76c0ec816b02de 0x212420f4a019166 0x145a507c12b141b 0x1c445784a41869e))) (q (q (w 0x296e2f0828b17ba 0x13fa52fc8bb0855 0x67c2184a6582c6 0x6e4465836894e3) (w 0xa5c69f43698706 0xc1c18189ba852f 0x2a6e2f484249197 0xd5207fc0ff0881)) (q (w 0xe4c4f14ac1919e 0x2b5e1d280ca95a3 0xd52575c69b0919 0x12ac3ff4af1874a) (w 0x2d162748c0a964b 0xcc25b4ce030a5d 0x21240934b93868e 0x17ac3f54b998d0e)))))) (q (q (q (q (q (w 0xffc6fc4ba58bda 0x225453582c8976b 0xe4c1fb83fd0df6 0xcdc5da88db1a8e) (w 0x2f1e2f387b6976b 0x1f9a404c5e71011 0x17ac4014bd58bda 0x2f8662189b697bf)) (q (w 0x24f41648a591461 0x17b43f44b1b9636 0x304e2f687ec97ef 0x1cfa60bc2010f65) (w 0x220c3544c2f8bd6 0x21dc1ab81289887 0x103c5d24c4599aa 0x4d40ac4c619a8e))) (q (q (w 0x129c18182c5108e 0x104419b845f060e 0x31962f387fe98c7 0x18e45e382a112b5) (w 0x19c0b180070116 0x1440ef833703de 0x1044631899118ca 0x211c47e840f08be)) (q (w 0xc0c4dd851d058a 0x14fc01e8329061a 0xcdc183830b0ab6 0x2124622403d98c2) (w 0x221436e82ad0556 0x2f5425586390a0a 0x35f425c8c1312a2 0x147447e81df176a)))) (q (q (q (w 0x14419b830b0ab6 0xc341628c61108e 0xc0c18389bb17ee 0x18e601e88db082a) (w 0x236c31c85c50b69 0xcdc183855b007a 0x16d22e2c30b18c2 0xf446d85c50b8e)) (q (w 0xcdc630830b0ab6 0x31841cf8b0f060e 0xf619b82c50606 0x9d42e2c6531109) (w 0xa0c4d8851d061a 0xf4c60c80cf0b9e 0x2fdc1ed8337116e 0xf418d82c90812))) (q (q (w 0x4bc0ac4275864e 0x129c4e28377021a 0x173c13a88db0726 0xf4c60c88b707b6) (w 0xcdc01e831b0592 0x4340988158825f 0x173c46d84a7138a 0x1712098c33707b6)) (q (w 0x21e213acbf71276 0x9d466a8877110e 0x4c42048b130f9e 0x33c09782cb06da) (w 0x173c28e8c190506 0xb241ed89b107a6 0xcdc01e8bb5116e 0x4be193831b061a))))) (q (q (q (q (w 0x4bc6a389931749 0x209c2bd412f8636 0x3fc24a8821054e 0x2bbc086854102b2) (w 0x129c59a85971afa 0x30244d18ae30592 0x104c22f84090882 0xf45da8d47174a)) (q (w 0xf1a07fc12f066e 0x254c60483d31696 0xcdc01e8bb5116e 0x1242086c0ff025e) (w 0x236c1c9845f142e 0xcdc09780ff021a 0x23842f3875e81ff 0x29ac46989c50e6a))) (q (q (w 0x4ec0288bb500c6 0xf419b8895094e 0x1e3a086c8db0726 0x102c3af88e1026a) (w 0x4be2f3813b00a2 0xd640ab804d0abd 0x2254164841b0a7a 0x179c09787d4809b)) (q (w 0x2ed450c810d009a 0x129c1ba889f0596 0xe4c01e8337112a 0x245c164404d91b6) (w 0x4361c984091432 0x24f4097c3db1abd 0x9d600b8bcc8263 0x37e21acc8ab065d)))) (q (q (q (w 0xcdc5da803d021a 0x2e92026cc2f009a 0x2e6c1648d470812 0x13401e8337063a) (w 0x43408f8a76821b 0xcdc46d8d470726 0x13407f803d176a 0x12465c38bce86db)) (q (w 0xdb44c98337007a 0x22842f5873f009a 0x12561b6803d0812 0x123433c809304e9) (w 0xe9445486f9176e 0x141428e89b08127 0x304c25580930dae 0xcd43aa802b0af2))) (q (q (w 0xf2c1ed83d3081a 0xcdc2db8811071a 0x2e941b685e7061a 0x3fc4448bb50f9e) (w 0x1fa425a804d17aa 0x24e24a85ed021a 0x24c53a8bcf0669 0x12545d28b87021a)) (q (w 0xf45da833706da 0xb22049c04d01fe 0x4c452c853d025e 0xf419b88db174a) (w 0x179c3bb412f8126 0x35c07088d302a6 0x9d615088b08263 0x23421b6c3370b9e))))))) (q (q (q (q (q (q (w 0x1cd45e383a50262 0x4c432943cb86da 0x14746328495978e 0x20242e7828314a2) (w 0x10c1bb82cb0796 0xcd46a3839314a6 0x43407f8bbd058e 0x2ed4026830d0816)) (q (w 0xf6419b812f0812 0x15f42e7827107b6 0x294c16583cb1012 0x2ef4021839306ee) (w 0x102c08683351a8e 0xf6c1ec83d30812 0x3fc5da8337058e 0x10e097804d061a))) (q (q (w 0x2e1c6a38a6b066d 0x351c20d8393138a 0x24c026803d176a 0x1eca1e5c043025e) (w 0x17ac3b945418bd6 0xe9406b88d08b8b 0x194e2f587de8c73 0x3844c885eb0f15)) (q (w 0xe9431c88d10b8a 0x4bc01e88a08b8b 0x17142a040438086 0x133c16582750e6a) (w 0x174425c8bdf0b66 0xd243298a2d0b96 0x129c0868993122e 0xf2c2098043170e)))) (q (q (q (w 0x1341868093025e 0xcdc5da803d01fe 0xbd44628b52807b 0x2da2021c9b7161a) (w 0x3192026c1a30336 0x2b3a049cdf91326 0x3fe6fc803d1326 0x37e42f389930ff1)) (q (w 0x37e420480c6821b 0x4bc4d38df8825f 0x2f1c098826a825f 0x141436e82710c0a) (w 0x4bc5298bff0952 0xf44e88bbd061e 0x294428e809301fe 0x7d41ec85cf0506))) (q (q (w 0xb1c5cd83db0afa 0xf4c6fc8409066e 0x1d7c04d87a284eb 0xdb45e343cb8bce) (w 0x1a5446783550262 0x4bc529840b07b6 0xe9404980ff061e 0xfdc46a82750e82)) (q (w 0xf4c5cd89d1177a 0xcdc01e83d9058e 0x1252098cdf90812 0x173c28e82830556) (w 0x4bc52983db154e 0x2edc1e58093061e 0x235407f81310816 0x2ef413a874107ee))))) (q (q (q (q (w 0xf641e98b9b13a2 0x37e42048337007a 0x6dc1364093858e 0xc2c58840ff837a) (w 0x2bda098c2c9131a 0x111415b427588be 0x1a5428e88cf154e 0xc3c5768699074a)) (q (w 0x43446a8275177a 0x2b3c6fc8337131a 0x2eb2086cc65007a 0x12e4098427588e2) (w 0xcdc13a8b9b021a 0x37e43a08093007a 0x24e6fc8993007b 0x24c238812f179d))) (q (q (w 0xf66fc803d066e 0xf42b1888b018d 0x1dda01ecc2f1bf2 0x2e641b3409381aa) (w 0x3562798560818f 0x306418680cf11ad 0x14fc595410d8876 0x4c642e873c825f)) (q (w 0x1cc213ac3471425 0x22dc2e742b79a36 0xdb61d282fe866f 0x29321e5c5311915) (w 0x174224ac513068a 0x14fc4a48ad30382 0x171622282ce8a83 0xc065128301099d)))) (q (q (q (w 0xcba2f3c901085d 0x17743e546398132 0x19e60a189c28ca7 0xdaa34ac69b05fd) (w 0x1a66342812b07c6 0x4aa2b6c56d0855 0xd8c17f46d780be 0x10ba36ec3550256)) (q (w 0x2fd4729478f9336 0x2d406647cf99a2 0x112c0f340298052 0x1f564ab842e819b) (w 0x147c2ee8bdd0e3d 0xb145aa8a888e3f 0x6e2231c463058e 0x168c2a148098706))) (q (q (w 0x14746e2454382ca 0x11b42758c7a9023 0x55c3e74821912a 0x21de11a84c68f9f) (w 0x219c29889850ba1 0x21e625c84b709da 0xd523c7c30f0f1d 0x297c2e14885861e)) (q (w 0x22261a38370910f 0xdc2445ce4503b9 0xce418a489f930a 0x3c0cd89229143) (w 0x10d4093826d005e 0x10ac328842d0c3a 0x177c22a85bc9163 0x19b6186866c918b)))))) (q (q (q (q (q (w 0x234616988a50859 0x180a443c28b110d 0xff442248d38b06 0x10ec650843e908b) (w 0x236e01e842a91ab 0x1eda3eac7d50a15 0x28ec3b348e1849e 0x1eca3b5c7630ed6)) (q (w 0x14aa48bc7df01c2 0x14fc47c493b8686 0x80421848f982c2 0x26460f481d692b7) (w 0x286a4cdc5331635 0x70428a46018c02 0xa146d34a3b8ba2 0x79400a8d5d17de))) (q (q (w 0xeb40ee812703c2 0x2124459819f10ba 0x294e01e841f0c0a 0x92c1438d87024d) (w 0x21c42480a30492 0x297e01e841f075a 0x35bc13582850bed 0x35746ed4a758246)) (q (w 0x18140fb8a75086a 0x16c0fbc03d083e 0xa1c1258a7580aa 0x2f7432d82bb14be) (w 0x2d843764a5f807a 0x29de1c8893d116e 0x21ca567c3271b41 0x180469f4ad3812e)))) (q (q (q (w 0x13940c988668c03 0x2c6e193881495db 0x2cae23a8157094d 0x2daa5a5c1df1ae5) (w 0x2652205c40b0822 0xdaa208c5b50b42 0x239c5bc499580be 0x26146c148e7814e)) (q (w 0x2da660d807c96c3 0x7c25b5cde10e71 0x1f9a0e4c1c9189a 0x19246ea41f191e6) (w 0x325c19746498576 0x23ce03e88a9153a 0xdb24bfc1e912fd 0x2f2c5e2436d85a6))) (q (q (w 0x29061a28a409733 0x3265868b130191 0x10b25d2cc4b0ee1 0x22964528bb5807a) (w 0x1f125dec1e9100d 0x32d43c24bc783d2 0x1ef40f48648979b 0x19263e287cb0f7e)) (q (w 0x1e425eac05f0f0d 0x2f7e3dc877912de 0x1db2506ca0d10b1 0x1fa43f887bf12f6) (w 0x25ee2d487ad0fb2 0x357a5fac2fd18fd 0x269c20b4bf78b36 0x357c4ee83db11fa))))) (q (q (q (q (w 0x253e002894e9827 0x306e1bc834506ed 0x28aa329c6530f89 0x1f920bfc17f1d1e) (w 0x9ac14c876b0522 0x181c30b8651119e 0x2c3c44a476b9a36 0x28ae1c98e9d094e)) (q (w 0x2d8a617c7e10f15 0x23f41644c4588ce 0x318602c89249897 0xcde16285a1066d) (w 0x306616283b11831 0x3a741ed84971c51 0x125e197873487b7 0x30ac1de84cd0969))) (q (q (w 0x16741db857c899b 0x31960f48e4c98c7 0x2c52455c8ab05ed 0x165c2bc4b15858e) (w 0x267e163899e98cf 0x2eb241bc5df106d 0x17ac69f4bad88ce 0x3362ef80cc98d7)) (q (w 0x30a404c5e91011 0xd4c2eb40c38bca 0xc8e47183228baf 0x25a214bc5eb052d) (w 0x47441d45eb8bd2 0x12164f684849077 0x210241fc5e9107d 0x17740d748418bbe)))) (q (q (q (w 0x17762f68600835f 0x2372205c4130815 0x5142124601800a 0x238e3298e68884b) (w 0x1a4241ec5df1079 0x17a44e346918bb6 0x271e5bf89e492d3 0x30324f8c1b713e1)) (q (w 0x17b454e4b7f807a 0x192632986488bdb 0x30a329c03d0575 0x5941ee40c38b5e) (w 0xda62f4836887bb 0x221a2edc5db11a5 0x17a442845e18bc2 0x21161ff88448bd3))) (q (q (w 0x2a6a2acc3930ab1 0x13c425a4145828a 0x221e56a85f690a3 0x234e2e78353190d) (w 0x224254dc31b17f9 0x2b565c38891930a 0x17425fec3230015 0x847444c0d8692)) (q (w 0x2ec41ba4c7f817e 0xa3c6144bb1902a 0xf4c5cd89d09853 0x2b9e74e8ae7072a) (w 0x1eb2650c0990ea5 0x7c45b44cb58942 0x20d23f6c7e70fda 0x16f241acbb50c3a)))))))) (q (q (q (q (q (q (q (w 0x3ac43d64b69979a 0x312600a8c48997f 0x216e1458c0510b5 0x156a602c5471499) (w 0x14cc24a855f1c46 0xe6470f4cc998a2 0x1ef407087a69997 0x3844424ccd8efe)) (q (w 0x1f7c42d87b2910b 0x26cc093485b900e 0x8542bf46078c0e 0x216c3f542158782) (w 0x82e10f820a90b7 0x274c51649b3847a 0x45c5ad49d39afa 0x23843c941178276))) (q (q (w 0x336e07a87a0999f 0x49a671ccc914fd 0x25d42704cef8c3a 0x72c5164cf598aa) (w 0x93c3f14cfd9afa 0x26d64da81269a1b 0x1e125b4cb690f09 0x112c3e54d0f9a86)) (q (w 0x1e2c02f87c49a3b 0x34ae2cf8cac9a53 0x1ef2696c2590ec1 0xb4c0a74d1d9a3a) (w 0x11045f284429a5f 0x28161458a0497cb 0x309e2898c270a35 0x1f12698c3291d71)))) (q (q (q (w 0x29c3c34d339cc2 0x26145e44d3f8f3a 0xe0c3d94bc987b2 0x166c5108a289a87) (w 0x35ce1908b0c9a8f 0x15f26bacd47184d 0x59c2cf882710d2 0x21a64ba80868b3f)) (q (w 0x79c0dc837f1aa9 0x24f43eb8b969b07 0x3e443547d785be 0x368e2748bc89b43) (w 0x1cbc39d86db0e65 0x11c42368cc49b6b 0x321e643874088db 0x1da2247c87f091d))) (q (q (w 0x187434c487f8512 0x36fe6e784348d33 0x27ca6e2c19f0e11 0x9343a94dc79a66) (w 0x375670e87989b9b 0x236c5da86991581 0x155234cc05f061e 0x2c544c64ac183d2)) (q (w 0x376e0a18728962b 0x378630a86af03cd 0x1c226f4c97d0095 0x32026f5c0d70512) (w 0x365c2fb4c81800e 0x365e124824b17de 0x37be0ce80570c75 0x130a6a0c0a11a81))))) (q (q (q (q (w 0x1cc20c2c18d030a 0x294c39e4df98556 0x158c11984b314a7 0xabc39682ab0e62) (w 0x1cc41198a529bf7 0x294e157872d0556 0x18da51dc5391475 0x14744e584d10de6)) (q (w 0x33b439f897502ee 0xaac01e8e6d02ce 0x1a8a31bc2af0e5a 0x2ad456d897502d2) (w 0xd1c41c81950592 0x14e451d88c9148a 0xf452986371cc6 0x37ec55f82ab0ac6))) (q (q (w 0x1444238c548c6f 0x33540a1870e8de7 0xa2c496470f8e5a 0x18dc39e8745033e) (w 0x1cc401e84410642 0x375c39e46378556 0xaac3988195033e 0x1cdc06786369073)) (q (w 0x1cc441c8d3509c2 0x1386157872d0556 0x18de64f834f13b9 0x35241cc2c71335) (w 0x24f206ac2c9127a 0x12cc1da48c996aa 0x11de23b8d9a9337 0x1a8a522cac71991)))) (q (q (q (w 0xa2c0cf8659046a 0x177e2ef860294a7 0x180e3d884ab0f5d 0x213255acc890f3d) (w 0x2eb45cd4c89833e 0x2d5446582c89993 0x366e342836a9a6b 0x2b726ebc6350349)) (q (w 0x29fa19cc0350672 0x347a53fc531152e 0x2a5e61f8c9f031e 0x165c58989931bc9) (w 0x144c4d2851a95bb 0x37ee3e78728934b 0x300407141438286 0x37f61e5886681c7))) (q (q (w 0xd525c1c4d71705 0x155a702c3a501c2 0x308418a45e78bce 0x1d72610c33d037a) (w 0x1d763c687d30cf2 0x2c4a3c6cbcb1b15 0x8b41158827177e 0x234e2cb88d28fa7)) (q (w 0x284a13ac98504e9 0x9d42e5834f0692 0x1f4c10d8b130b2e 0x25d427047d3800e) (w 0x13246af86f319aa 0xabc2da8a5d096a 0x138618e831b058e 0x1bce3d6849f0fe1)))))) (q (q (q (q (q (w 0x1f943c880e10861 0x1ee25dfc49f1cfe 0x38263d58e078d76 0x33545dfc6f3177e) (w 0x13842d9855b12ea 0x284c18d831d0692 0x1f4c0fa82af007a 0x138605a82470556)) (q (w 0xaac66a803d177d 0x382e73f84308ab7 0x382c5f88a4f1c99 0x15d42da8cb509ae) (w 0x156c5a1843b019e 0xaac3e981f5007a 0x33541bd80b5048e 0xc222adc975055e))) (q (q (w 0x326c0d685b502c2 0x156c4ff85171572 0x13841a2893d069e 0x2d412382ab000a) (w 0x27fa184c2c70586 0x77c5df44e1863a 0xd241a5855f022e 0x289c27d838d1426)) (q (w 0x41c161803d0972 0x290450944fb8556 0x6b42da84fb063a 0x58c0b2822d0456) (w 0x1c184821b16c6 0x1f4c0fa8005055e 0x2c4c15580b5048e 0x2d413a8b12816b)))) (q (q (q (w 0x9c00f808c816b 0x19943f8408d816a 0xc263d680b58fd6 0xb2c17b809914f9) (w 0x245c33c875a89f7 0x35744e1455b8f16 0x15d415787848aeb 0x95438d82870bee)) (q (w 0x343aa87eb04a2 0x1f4e44982468aeb 0x11141bb8d7d004e 0xf42508a9d06f6) (w 0x12841bd892f000e 0x7c3e94893807a 0x11144498d7d003a 0x1c01e8283153a))) (q (q (w 0x361c4e147d38556 0x1e2c0f281e104a2 0x224e38d80870eb6 0x1d844e18d5d1925) (w 0x89414587d30f22 0x15d41578893050e 0x23439a800d1bf2 0x15d601e8bb50c3a)) (q (w 0xdda3e9c4e9174d 0x2e8c1bd869b09f6 0x4a4028803d0942 0x1d343d687a90efa) (w 0x13ee04682ab0e6a 0x15f2527c7d30e7d 0x306c16483b70b32 0x13bc176801d0482))))) (q (q (q (q (w 0x1bbc3ad4241974e 0x1d12377c78b0fd6 0x386253ec7310cca 0x33c53e87b31c9a) (w 0x10341ec88af087e 0xb241db84631326 0x10ea231c9750556 0x118c13a831b16fa)) (q (w 0x1f4c2778a270482 0xabc176817b18ea 0x179c39f4241974e 0xdec26b803d08c7) (w 0xbb43e989751376 0x289c12084b9174e 0x26fc4e383c88483 0x26da4e3c17b000a))) (q (q (w 0x23420b82c70736 0x271c5d384ef05da 0x1cf21cdc7d30482 0x196c73f86d313b6) (w 0xa0c15d892d149e 0x22c4ba8cfd0232 0xf4123820d02ce 0x41c51384a909e2)) (q (w 0x9d420482410556 0xabc46f81590276 0x14420980070fa6 0x284c1a5830d1216) (w 0x31d41cd89931796 0x745d382ed02f6 0x31d41cd8bcb1216 0x1bba0acc2ed02f6)))) (q (q (q (w 0x22ba13ac78b122e 0x25d423142bb855e 0x1f4c5d3803d09ae 0x9d439a439b86f6) (w 0x9d40f485e684eb 0x16540478b1e84eb 0x118e2d7875d024a 0x118c68d8aa31ce5)) (q (w 0x118c311874888c7 0xd0429686e10cee 0x292c2a982870a3a 0x198c37486f709f6) (w 0x10ac14182250c3a 0x1c6c5da841f17ba 0x140425484ef03d2 0x22bc13a8a270972))) (q (q (w 0x5ec0ac82af011a 0x135c12089c70556 0x9d601e87d3174e 0x156c1d2809906b1) (w 0x200c3ef878b0eb6 0x564157808d04ea 0x9044e382ab0e6a 0x2e444c942418fa6)) (q (w 0x56425c839b0482 0x270a0acc2ed144e 0x9063b087911ce6 0x35e444084091465) (w 0xa2c525889303be 0x198c5da861d001a 0x264a13ac03d083e 0x285c1c9840f0922))))))) (q (q (q (q (q (q (w 0x264c5c38c0c86b3 0x2f2c1418a13081e 0x9d412083591126 0xf40068bb50c3a) (w 0x906209873502b2 0x9043d488350ef9 0x1e3409e42418826 0xabc20982410276)) (q (w 0x35b44c9424187fe 0xffc155824102b2 0x91c1ef889a8483 0x7244f3801d03de) (w 0x35417184f312ce 0xaac0038b950592 0x12d43918241011a 0x7260ac8a13064e))) (q (q (w 0x23542da82a3148d 0x22dc2d089df07a6 0xb141558007066e 0x1a0440042758392) (w 0xd663fd880b1cfe 0x13ea00ec01d125d 0x187433185451666 0x86c216841f02ca)) (q (w 0xaac003803d06b2 0xc34391808d0576 0x9040ac8a13064e 0x12d41238a6304ea) (w 0x13d40bf81c9003a 0x284c1938275171a 0x21ca0e4c2af02b2 0x1f943c887610132)))) (q (q (q (w 0x1e1c38b87da8437 0xb1c5cd804284eb 0x1eaa1accb0f082e 0x1d343d6877d084a) (w 0x187a1cdc241007a 0x89c0fa85f71aba 0x17842df8247179a 0x157c27a851d02fe)) (q (w 0x77c0f281e10ac2 0xa2c5ee80870e22 0x741ac839b0436 0x23415d81c9055e) (w 0xf400682ab0e6a 0x1cb200ec24102b2 0x7d42d487310ed6 0x41c04582470226))) (q (q (w 0x12d451682ab1442 0xd241a582bb1752 0x56c186831b1722 0x265c0288065003e) (w 0x284c58684070806 0xbac4c78c3317d2 0x564003801d018a 0xe34586401d8482)) (q (w 0x128439c401f803a 0xdec00f808d0576 0x76120803d003a 0xd245168a7d10b5) (w 0x23fc0288b0d132e 0xabc39683bd0806 0x3144c782eb0556 0x9042ba837b1426))))) (q (q (q (q (w 0x26241e4401f803a 0x30cc1bd8a13003e 0x9042ba8403018a 0x7601e84a1003a) (w 0x1ce200fc0c517d1 0x23200ec241003a 0x90400e82bb080e 0x22e48385e2803b)) (q (w 0x263a046c1e9107d 0x2db428b4107818a 0x153c2f041138656 0x239a0acc49f0b7a) (w 0x24c20bfc2cb00a2 0x3a5c28a41c9873a 0x9066b884a68437 0x18c48d8bfb0015))) (q (q (w 0x18dc586406580ca 0xbae6ac84d08577 0x2fc5c2802317d1 0x306c164434b9876) (w 0x1f1c65b8b8686b3 0x261402582e906e2 0x118e46c81ac8737 0x12461c68d67063a)) (q (w 0x319c2bd83c112c5 0x19474444d18b2e 0x13462688d7c80cb 0xfd21acc2e906b1) (w 0x15e42be84c900f6 0x123c3df44f58b66 0x153c2c9448f8fd2 0x9446c344fb8a9a)))) (q (q (q (w 0x153e1bd8d5a8a8b 0x156e66889811ca5 0x3afa2bacd891af5 0x255c5c04623959e) (w 0x340233bc42f075a 0x14fc2e846ef88d6 0xdfc3374723853e 0x25ac54e84a1088e)) (q (w 0xd523aec42d10e2 0x1a9406d843500de 0x27841b3476b885a 0x110c21f830d088a) (w 0x1abc2e2843a8f53 0x49c0638615061a 0x212a063c7a9019e 0x2b0c2e843418682))) (q (q (w 0x1ea6441896e8b8b 0xf2a3e3c3831189 0x27c36e47d39882 0x89c38f46dd874e) (w 0x1392113cb77143a 0xb8460f47d38fa6 0x64c0c784d29007 0x26341c58b908327)) (q (w 0x202e14185d48717 0xaa2095c0e10255 0xc344ec48359bba 0x3b0c235839d0882) (w 0x7f41d1856e907f 0x1b7c37085ef0cd6 0x62c2a6852f154a 0xbec01880130376)))))) (q (q (q (q (q (w 0x22cc66f81dd0d46 0x1bdc21786c5083e 0x12ac3ea833d0856 0xe8e2c1871e83fb) (w 0x2cea215c2c50fad 0x2aa2a6c2830566 0x2b1c607466b840a 0x31d43a046e18966)) (q (w 0x111c22488c08faf 0x216e46987408893 0x1d0228cc5190e81 0x229c3a048819856) (w 0x1dfc4da87be9127 0x1d6c04d87a09137 0x17962f281b8914f 0x76a457c45f17c1))) (q (q (w 0x186c44c816b0312 0x11bc4d38d8a91a7 0x117c5158ae688df 0x80c0fc892491b3) (w 0x1441bb8c5491bf 0x242e1658db091ff 0xdd248dc45f087d 0x15fc3a0492f8726)) (q (w 0x21ee43d87408aff 0xe7425485670afd 0x24c637c8d8e8acf 0x134a4b1cadf0e81) (w 0x21b43a043038606 0x4ae02f812a90db 0xc0a4c4c04b1459 0x33bc216430389de)))) (q (q (q (w 0x263e6408740885b 0x21a457c471115d 0xf43d98857185e 0x32c3888564932f) (w 0x159601e8bdd0c3e 0x10b601e805f0859 0x1f2c3de87170f4d 0xf42f349c3885a)) (q (w 0x271e6ed872c8bcf 0xf41d285830b1d 0x384145826a93b3 0x37c188835493c3) (w 0x1b7606d86dc93cf 0x285e1948afd1cf5 0x1d02515c4b31a8d 0x8343a043bd877a))) (q (q (w 0x8461088740841b 0x1d022cdc59b0e81 0x15e43a0457b8af6 0x15f62be87408af3) (w 0x16aa259c4b30e81 0x21843a045ab8ac6 0x12e62b184b890c3 0x1d022b9c5730e81)) (q (w 0x158c10c45718ae2 0x6e601e81b88433 0x1d020f3c03d03cd 0x16743a045978b2e) (w 0x16c601e85b08b3b 0x1d021dbc3b70e81 0x158c1e343bb8776 0xf0e1e18740878f))))) (q (q (q (q (w 0x15521e0c3c10e81 0xf42a84555807a 0x170e01e85c28aa3 0x16fa2a9c03d0aa5) (w 0xf416745bf807a 0xb5601e82d4859f 0x1d022e0c03d0b81 0x84c3a045998b32)) (q (w 0x155e01e85568427 0x1ab21d6c03d0759 0x25f43a046ad8ac6 0x12de2b184b692fb) (w 0x1d0245cc03d1171 0x16b43a049b99372 0x28b651687408b5b 0x1d02519ca390e81))) (q (q (w 0xf43734a3994a2 0x267e4cf87408dcf 0x1d02523cab70e81 0x20943a04a4f9576) (w 0x294601e8bdc904b 0x1f220fc03d083d 0xf4217407d807a 0x10c601e8430885f)) (q (w 0x1d02481c9030e81 0xf421a498b9316 0x298e55c8740886b 0x1d0254ec56315ed) (w 0x2ba43a04aa3967e 0x2ae62b18ae2956f 0x1d0252eca5d0e81 0x158c57241018202)))) (q (q (q (w 0x1c9601e87249577 0x1d02553c563154d 0x2ffc3a04ac397ae 0x2b8e600874095bf) (w 0x1a4a572cb190e81 0xf44964693807a 0x2b9e6168740925b 0x1282514ca290e81)) (q (w 0x28243a044a1807a 0x2ba660887409413 0x107257bcc3d0e81 0x303c3a0441d807a) (w 0x169e2b185a69633 0x163a2c6c03d0b19 0x231c3a0458f807a 0x25e64bc8740918f))) (q (q (w 0x1d02511ca230e81 0x339c3a04b1f9712 0x16f601e85bc9667 0x341a59dc563168d) (w 0x34843a04b3f8ac6 0x2d8e6128740968f 0x1d025b6cd130e81 0xf430f4b35966a)) (q (w 0x2dde69d87408c3f 0x1d025becc230e81 0x158c5e8420f841e 0x140e01e85029703) (w 0x21a32cc03d0cb1 0x35f43a04087807a 0x2e266d58740970b 0x1d025dfcdad0e81))))))))) (q (q (q (q (q (q (q (q (w 0x28843a04abf957e 0x2f2e6b587409443 0x2d5a5e8cd930e81 0xf40ae4b578ac6) (w 0x2f5e5f1874082bb 0x1a8a340c03d0d01 0xf470846a3807a 0x1b6601e86d897bb)) (q (w 0x1baa539c03d14e5 0xf438446eb807a 0x1a5e01e86968e13 0x10925f0c03d18ad) (w 0xf43904425807a 0x1dd601e87748e43 0x1d025f1cea10e81 0xf7c3a04be99cde))) (q (q (w 0x28de51b874087bf 0x121227cc03d09f1 0xf429444858ac6 0x28d651a87408a53) (w 0xfca5fdcecb0e81 0x158c16043f3807a 0x21ce01e88728583 0x175a359c03d0d65)) (q (w 0x158c5d645d78ac6 0x281e2b18a06975b 0x1d021e4c5630791 0x158c36643b38766) (w 0x6e01e801a8d9b 0x1ed227bc4f70e81 0xed43a047b58ac6 0x12e0258740876b)))) (q (q (q (w 0x1d0231dc03d0c75 0x3a8c3a048a39146 0x32e01e80ca97ff 0x18fa088c5630221) (w 0x158c1ee463f807a 0x25ae01e896a87bb 0x2b5a4e5c03d1395 0x37c43a04ad7807a)) (q (w 0x303e63387409803 0x256a5a4cb490e81 0xf4458495b807a 0x2b4e01e8ad29163) (w 0x2342608cc770e81 0xf43ea48d1807a 0x1e3e01e878e8fab 0x23ca43cc56310f1))) (q (q (w 0xf450748f3807a 0x2fde5fb8740941f 0x2ea260fc5631889 0x158c1ed4ba98ac6) (w 0xf42b187ec87b7 0x133626687408fdb 0x15b2205c5630815 0x318c3a0456d807a)) (q (w 0x309601e8c289847 0x2f925c5cb8b0e81 0xf44da4be58ac6 0x30a667e8740936b) (w 0x1d02615c03d1b7d 0x34ac3a04c2d9bd2 0x274e4e987409867 0x37aa434c03d10d1))))) (q (q (q (q (w 0xf45024c3d807a 0x29c601e8a70940b 0x360a506c03d1419 0xf45b44c41807a) (w 0x85610a874096d3 0x37822cfc59f0e81 0x35d43a04c45807a 0x318e01e8dee98af)) (q (w 0x1d021cdc39b0e81 0x11dc3a044d189a2 0x319e65b874088ef 0x371256ecadd0e81) (w 0x266c3a04c75807a 0x38e07187409337 0x123a032c0650e81 0xf40ac448f807a))) (q (q (w 0x1d7601e875c82b3 0x2b024d2c03d1349 0x32143a04ac1807a 0x1e063c0874098ef) (w 0x3322529c03d14a5 0x13d43a045638ac6 0x19de01e867689eb 0x1daa063c03d018d)) (q (w 0xf4432476b807a 0x31ce639874090cb 0x1d020fec03d03f9 0xf444d46e18dc2) (w 0x226e4c48740807b 0x194a3a0ca2b0e81 0x17dc14382670366 0x198c1258249046e)))) (q (q (q (w 0x215c3d942678c0a 0x262675587ee90af 0x9b2515cdd10bd9 0x35c22782910a06) (w 0x113e0228dd28523 0x17442e7853d009d 0x10bc2558d56809f 0x32063e087c30a07)) (q (w 0x255c3c78d250a0d 0x16343d7478f885e 0x19346594c858f62 0x15b2649c7870f12) (w 0x18140fd8da50452 0x136466f4229883e 0x15545fa85529937 0x2476028891c97eb))) (q (q (w 0x1ec43d78e3f0f25 0x32de1c38d04996b 0x1e9a664c6ff0b29 0x33463d987ad0bd2) (w 0x2ae266fc20114e1 0x339e163832108ce 0x33be21d83d31571 0x33f65db88a900f9)) (q (w 0x37c093803115e1 0x17b417c84490bde 0x33f404f80a50c4e 0x34165da86a50c3a) (w 0x15e2683c07f0af9 0xc845ff4d13873a 0x33a60078ce89a37 0x16f2680c3211a01)))))) (q (q (q (q (q (w 0x16e42de4d218896 0xbf40c68e169a4b 0x21c2a985ed0aaa 0x1722695ca510dd2) (w 0x17266148c87038a 0x17243054d3b8a7e 0xdec62645c98a7e 0x14fc6264d478b7a)) (q (w 0x22dc6a38738989b 0x42c29f844508be 0x25b26a3c46b08be 0x7142ae8d470b66) (w 0x157629f8d470ba2 0x1814134824f1269 0xa7c141841f0402 0x333c2e4855d1676))) (q (q (w 0x157459d829f0466 0x17242ae85630b92 0x59414f8b3e8abb 0x172602886d88ac7) (w 0x1eb24b6c9a70abd 0x2f1259fc767029a 0x233609d8d7b119a 0x42c0f98d77025d)) (q (w 0x233630588cd0c16 0xa9429f84750ba1 0x347e0b08d1e9a8f 0x31360978c4d1541) (w 0x11146abc5bd0e71 0x351c4668c4d06f6 0x2acc5554c4d825e 0x3136626860a9557)))) (q (q (q (w 0x1bfc36888770b29 0x92412586250bfa 0x6c42db85490dff 0x21de03e86f90d86) (w 0x21da6a3c5411735 0x12dc6a385af1d4e 0x14fc2b18cce90ef 0x356443b873a9ab3)) (q (w 0xa2439048778466 0x1bfa6acce9b0ede 0x35c0ca8949188e 0xa244ae8269049e) (w 0x12dc0d885b70a92 0x1b0c20f86050402 0x21dc6ac807d0df2 0x1dc206bc55d189a))) (q (q (w 0x351c5d24c478956 0x2e9629f85cd0b02 0x25241278c470dfd 0x356406b8ba50382) (w 0x80403e86c30df2 0x16dc2a484b710ee 0x35e2ae8c4d0362 0x21c6e481df193d)) (q (w 0x16045578d1e8383 0x21de29f85cd1676 0x80443b8ddd0c15 0x1f437c80d70466) (w 0x17441cb8b7490ef 0x29646ee84b91bfa 0xe5e29f8d1f09d2 0xe5c2b18877199d))))) (q (q (q (q (w 0x157429f823301ae 0x26240e040d7989a 0x157411985bd049e 0x157c1bd8c4d119a) (w 0x70645e853f11f2 0x261429f89df190d 0x70606b81c11852 0x71406b8c871c01)) (q (w 0x706119853f0382 0x1c141cbc1df010d 0x158e35782ce8abb 0x23e2382cbc31851) (w 0x35c0e087051042 0x77c46680868e0b 0x7144b647058e0a 0x14fc51c87050ba2))) (q (q (w 0x182a0e0c0d70382 0x70414180d7190e 0x28343bd40d78a7e 0x7ca0e0c7930f32) (w 0x1dba0e2c49308ea 0x154a249c7e7029a 0x31ac0f4865f1202 0xed403d8b7c8e0b)) (q (w 0xb2203dcae71102 0x2b1c298898b1556 0x2b8459a43b58966 0x219c59448218a62) (w 0x21de4c28bc91816 0x22f61d083d10b1d 0x2d02244c3a50911 0x256a466c5d10a86)))) (q (q (q (w 0xa1c6c740e581ca 0x25b663c856e91f3 0x1fba4c4ccbf19a1 0x1a545da498b8e1a) (w 0x2b5c2dd856c8d2b 0x16ee10083a50e42 0x277e4bb88bb11b5 0x692555c51f0a05)) (q (w 0x11145dd4aaf836e 0xf2606283c895cf 0xc7e215831f073d 0xcba215c37b0aa9) (w 0x1cd4594c07d1152 0xfbe1f7839d011e 0x2ed25a0c4610481 0xe7434a4b758c3a))) (q (q (w 0x1e144828d2a974b 0xb3a482c78b0f22 0x16f2605c7391ba2 0x10cc1ea4c479ba2) (w 0x31361bd84a087ab 0xfc61f883fb108d 0x283e62a8a0f0e59 0x2b72522cb0b1489)) (q (w 0xf442c84c7988ce 0x164638f89df010e 0x2c3238fc3ed05e9 0x2c2c07149df971e) (w 0x2d541cf4cbf8966 0x12cc56380e296ab 0xc9c1748b549a57 0x2e6c5c78aa696ab))))))) (q (q (q (q (q (q (w 0x1b0c03e4b8f8a62 0x59c2788b469a8f 0x2f626acc29f0536 0x12cc3114bd9836a) (w 0xc9c46589529acf 0x250c22048cb877a 0x32fc3704d6b865a 0x252448f84e48dc3)) (q (w 0x139625989f5177e 0x2c3248fc1651985 0x3a925dfc597160a 0xfdc4234cc38512) (w 0x2cbc2af484785d2 0x31441ca8cc11adb 0x2b8c63382c91586 0x1f5c25988250322))) (q (q (w 0x35c62d98a28872b 0xe5641284b3072a 0x2e2a6bac7d702f6 0x31440714d798776) (w 0xb0c5044d7d8966 0x2afc4818cc109fe 0x298c613820d1442 0x6442598d7d0092)) (q (w 0x2afe1ca87d7104a 0x15ea5d5c4b31755 0x360e259823f0b66 0x8fc272891f12f1) (w 0x12cc6c18bab0ab2 0x2afc1ca88250fae 0x240c109800a847f 0x268c15788dc8ab3)))) (q (q (q (w 0x8fc5eb8c510662 0x35d41ca8abf0ab2 0xcac511423f8966 0x339427f80270016) (w 0x9e259854702c2 0x32ea195c53701c5 0x2934161839587da 0x12cc11f832b1472)) (q (w 0x15661708b5889ff 0x13fc2e882770afd 0x298c024855912c6 0x8fc259832b1472) (w 0x16cc51142779afa 0xe542bc8a4707fe 0xcae13b823f0966 0x12cc2ac8a4d0586))) (q (q (w 0x12cc56f8a63047e 0x58c1068b02872b 0x5dc10b44ff8966 0x12cc60884ff184e) (w 0xcae571832a89ff 0x2c0c5e582ab13f1 0x31ec52e818f15b2 0x2b6c18282e51412)) (q (w 0x9dc11f84b30586 0x35f41ca81c30a1e 0x239c39741c395c6 0x4d409d82778e5a) (w 0xb2c27082ab094e 0xb241a78b6f06a6 0x14425982e90e6a 0x8fc0e1832b1762))))) (q (q (q (q (w 0x2b8c6be83950a1e 0xe74430857e826b 0xbb45b7813509c2 0x70c164832b069e) (w 0x12cc11f839515c6 0x15406f8126826b 0x8fe0258bbe8387 0x29ec19381411ab5)) (q (w 0x110460481048283 0xcae2198982820b 0x254a1cacbd51a29 0x25f2219c2c90762) (w 0x24644c1450f864e 0x247e4e781248ab3 0x2de411e802d0415 0x82e424864b0d52))) (q (q (w 0x2d1a4b1c599082d 0x30021efc3df10a2 0x1b9c39a485195be 0xefa4c1c2cb05d2) (w 0x79455243bf817a 0x38a4e7c1bb03d2 0x35b24fcc4b313da 0x31445618533092a)) (q (w 0x5e41de8d710966 0x20943eb83f502f6 0x319c57180e31d12 0x5e625982ef0042) (w 0x33b416185411971 0x226c0058215146a 0x14dc531831d064a 0x5e425989f901c6)))) (q (q (q (w 0x125656f8a46864b 0x13fa2a0c4b30782 0x392227fc21714ca 0xd2427f897902c6) (w 0x150425980e30586 0x2c1a48e8302f2 0x150407184b30a66 0x269448b44ff82f2)) (q (w 0x2dac4ba8cf518aa 0x12cc09a82a9022e 0x214c30342a98e5a 0x192402f81dd0c0f) (w 0x8c408b844f126e 0x15ec0b485811242 0xaa40b1820d19ca 0x14cc27f82af0e5a))) (q (q (w 0xd3c5b7803b185a 0x1240d481ab14c6 0x5e42a0800b008a 0x38c6288195058e) (w 0x59a01dc1350966 0x1162598a1f1442 0x11461883ed16c5 0x5e400481a90356)) (q (w 0xec25980e318a2 0x5845054045864a 0x15fc608821102fa 0xf0410a8a3509ea) (w 0x5e401d80450016 0xc9425980e318a2 0x2df446188808077 0x38c628803b16da)))))) (q (q (q (q (q (w 0x336a01dc4b302f2 0x116528865b18d6 0x5f620f805f1395 0x6a602e80570bdd) (w 0x6ae21680331add 0x83639a808f01f5 0x8463ae82550bf9 0xaa60948de30249)) (q (w 0xe62192c4df0b61 0x26a44164399860e 0x8ba227c51d0b8e 0x351c261422f94fe) (w 0x13fe6b7844889eb 0x17b430e837f0386 0x338a2a0cbb50942 0x2fec005422f845e))) (q (q (w 0xbbe17787d68b8f 0xbba324c40119a9 0x39f2011c1790046 0x7444b74179880e) (w 0x2ed44cb87090c3a 0x215c3b987b30f16 0xd3466342ef985e 0x263c25a8d351086)) (q (w 0x20403f80791102 0x194c0c48da680f3 0x26ea03fc6630c0a 0x1a8a040cce102fe) (w 0x10bc44c89291b86 0x1d7625587fc82ff 0x122e24588831985 0x4e402882b91401)))) (q (q (q (w 0x108c69747738276 0x2ed4342869b06ca 0x108e3e287f51a66 0x902108c2510421) (w 0x33e2416c1571a92 0x2d1a429c30f1532 0x91c51b88c70996 0x215e30a81268997)) (q (w 0x13e2237c46f1af5 0xb2c0a744f9823a 0x1cd41ce832906f2 0xef403e88a9007e) (w 0x1f4454814e9107 0xb2c1ce897d0e6a 0xca422183b7073e 0x1cc45ba896e873f))) (q (q (w 0x230e042872d0e56 0x2486329826303b1 0x187433188b3024e 0x33524bccbb5083e) (w 0x1cc24cbc08508c2 0x25d4155890512f2 0x28245f48b9e920b 0x14402089050a2e)) (q (w 0xfbc002846b1222 0x11042218997073e 0x10616182af0652 0xaac461c0511185) (w 0x10615780411222 0x393473f81af0e79 0x11140288975125a 0x44c45a83290882))))) (q (q (q (q (w 0x34c4164893706a6 0xaac0208b331686 0x110c1db8997073e 0x10615783290882) (w 0x24421cfc2e10c01 0x110402084611186 0x10615782ab0652 0x220c46a898506e9)) (q (w 0xabc02080f7007e 0x10619480090556 0x5439a8ba5142d 0x30ec56d872b0032) (w 0x2fe40b480d30bf2 0x18c42e89290e5a 0x107c459802b00a2 0x7ec10280cf116a))) (q (q (w 0x1cf4145865918ea 0xca402084b90e8a 0xf4c60e40198e62 0x62015c2e9063e) (w 0x66020802b0f6a 0x241f0894f17c9 0x21218fc0410652 0x15620a1ccd50286)) (q (w 0x34c422089370aba 0x1cb40a18129011e 0xfc0318bb50c3a 0xc7c39a8b9700a2) (w 0x1fba2acc3290032 0x2c341fd81b90e26 0x285c0858bb510e2 0xdec49e838d0762)))) (q (q (q (w 0x1cd45cb892f06ea 0x15641948019063e 0x11f439540198556 0x147439c87450e62) (w 0x1ab4042892f06f6 0x2f9407b803f13d2 0xabc25b802b0f6a 0xca40048019159e)) (q (w 0x21200cc8690082 0x6649b8019055e 0xdc2015c0d30e11 0x34c416f810b860e) (w 0xca40048be50652 0x222a18fc0f70082 0xc7c00c447d80a2 0x225c08540198556))) (q (q (w 0x2f942208c19116e 0x6402083290012 0xb7c1838376863f 0xa0c4344559916e) (w 0x2ec449e8c8b0abb 0xec404289e9102a 0xabc19485590876 0xc7c01f80f70032)) (q (w 0x106194804119de 0xfc0208815116d 0x6600c8329063e 0x1063c882970ec5) (w 0x180214bc00505e9 0x18c5ad8d31060e 0x271a14bc2971222 0x4ec48880631682)))))))) (q (q (q (q (q (q (q (w 0x24440318085052e 0x2604447839e852f 0x244403183290882 0x34c4170810a863f) (w 0xca414b831f16b6 0x3352085c91100c6 0x4f214bc91100c6 0x4f6230845d138a)) (q (w 0x4f421e8621094d 0xca409d810b052e 0xeb2085c91100c6 0x6439687351b9e) (w 0x2444031810b00a2 0x18ac4c0888f130e 0xdec6ab413d8652 0xca4220844506e2))) (q (q (w 0x224438f810b027a 0x4f619480050882 0x107c4598d1908f9 0x1adc4b8843d1122) (w 0x244400c8329027a 0x227c1658276827b 0x42c488806300a2 0xe7409e80190e6a)) (q (w 0x18e19484430882 0x158a085c0a70759 0x2045bc837b0c2a 0x12dc4c28bfe8103) (w 0xca45678cc719ee 0x1e4209ec063007e 0x9de3c28763118a 0x1cf468c858d0e75)))) (q (q (q (w 0xde42f882cb00f6 0xfc00c8329000a 0x4f425a80630206 0x4f6101823c8207) (w 0x18c07e80f70109 0x18c07e872c852f 0x1cd40678c2a863f 0xfc19481030e16)) (q (w 0xc7c14b801900c6 0x6475a800a8033 0x18e1b082f6807f 0x10fa081c51d0aa9) (w 0x44c2484297877a 0x154a089c38d0a66 0x294435186e9097a 0x5560aa855a863f))) (q (q (w 0x17da194c1b316f5 0x94c043829504ae 0x10f638b8736873f 0x344a177cc5f05dd) (w 0x11764188d2f0b02 0x31d4038825306dd 0xcc135447d8cb2 0x8dc21a449184d2)) (q (w 0x35fc32944bd8c3e 0xa3c07f85c28aab 0xa3e2598b6281ff 0x1e422acc1470ef9) (w 0xad4134455b828e 0x158e100841f0c0a 0x31a300c44b0d2d 0x7f428146218706))))) (q (q (q (q (w 0xb4c6cd8bb483fb 0x1a5e60b87a08c57 0x202235bc4070e91 0xf745a7470b8d5e) (w 0x27dc27f43dd89d2 0x13fe30e88710386 0x13e1518aa1009d 0xdf41b3833b0b79)) (q (w 0x1ae2389cbb50d0a 0x17bc22447b59396 0x220e2598b02902b 0x3ea445c1b70a55) (w 0x2bf468d43f187e2 0x227e1e08d069123 0x230e20382af1c01 0x230c0f983ff1bcd))) (q (q (w 0x216c58648c3855e 0x241625a85ac918b 0x1eb2488cec50fcd 0x230c32445598ab2) (w 0x1fc2324c8c3138e 0x26f4164455b8ab6 0x24b6145860e9187 0x1c824a7cead0e41)) (q (w 0x16642be4987856a 0x271c4168084932f 0x2be057898e9353 0xa024f4c5830b61) (w 0x17a43ad42198432 0x19242038c150e9e 0x282e29b8a2c9413 0x1a8c490802d06dd)))) (q (q (q (w 0x107c4598a510cb6 0x7a44e5841e942f 0x11c21c8334946b 0x65c11a82688873) (w 0x28040d485f71b2e 0xae41258249056a 0x15044394a019166 0xbdc17c81b8946f)) (q (w 0x36c21a4a639aaa 0x44009858c94cb 0xaf615e831494f7 0x272218ac2010479) (w 0x23443ed49c98312 0x8f40fa856694ff 0x1f8a2b3c1711bb2 0xa1c4fd4a99976e))) (q (q (w 0x2b3e235876c957f 0x18a56ccc3302cd 0x12845da83ad0d36 0x344464188b880c7) (w 0x2e8c6828aea95c7 0x2cce0d185ee95d7 0x4c2f68d390941 0xcbc21a83ad005a)) (q (w 0x2e2a5a0cbb50d36 0x2d0417b4b43876e 0x2ed4468869b0f7e 0x1f0403187e69683) (w 0x18043dc4b419682 0x19a422446018f56 0x1a6c24682f90912 0x12265da85ed0942)))))) (q (q (q (q (q (w 0xeba334c4450bd9 0x11cc228837f0d1e 0x17b425088a90d06 0x1eb21d7c07d085e) (w 0xd431546018c02 0x34bc2138055024e 0x22a4341847306fe 0x17b425080a51092)) (q (w 0x234420f807d085e 0x80c491403585a6 0x8041d287aa88e7 0x1a3e41187d88d07) (w 0x1bac5788c07024d 0x208e5da86a50c3a 0x2a625a7c0cf1369 0xc5254cc8a9049e))) (q (q (w 0xd43fa4315814e 0xd43d34b598bd2 0x1fd25b1c7350efa 0x1f6a5b6c7c10bd2) (w 0x2bac3ef4b6f8912 0x1e945ce87b89717 0xa2c2c84b9d8fca 0x1e445e681588b23)) (q (w 0xbc616182f082b3 0x105458985371669 0x2cd60f0807e882b 0x76a5cfc25317dd) (w 0xa625d1c1dd18ca 0x7ba1afc5bd06be 0x1f4c65285a702c6 0x59a0b1c5311676)))) (q (q (q (w 0xa8c15286531696 0x1e8a0b1c1630506 0x13fc3d24b3b8a82 0x10d41af898b0896) (w 0x13fe5da861d024e 0x17cc317824f02e9 0x26524c5c1e5002a 0x19f42fc8319002e)) (q (w 0xc660ee82650b0e 0xc3c2c3c76b0bdd 0x18740e1879f1182 0x111c4fb8a37176a) (w 0x21c44b5835f1676 0x1874093805b086a 0x1874710435f976a 0x4740a1467d976a))) (q (q (w 0x10b233ec67d146f 0xa2c4ae4b3b81c2 0x1cda5a5c7a3101a 0x3154506467d8cfa) (w 0x2eae08e87a7174b 0x2b5c04f8df715e1 0x14c02c80fb0e6a 0x2834352808f00a2)) (q (w 0x2ede0708bb510e6 0x19f45d585010e62 0x365412b815e9757 0x7ec5f4c28717ab) (w 0x18145178c75040a 0x1f243e1841f141a 0x19f408e87a7199a 0x1cd42448738982f))))) (q (q (q (q (w 0x2834047805101f6 0x19f439884bb10e6 0x24ba60ecbab182e 0x233c0288af1061a) (w 0x3a2c39a88db141a 0x305c60e873101c2 0x2eae08e8bab0972 0x2b565c78ae115a9)) (q (w 0x1cca570c87117b9 0x1c5c3a2467d8cfa 0x2b660978ad8971f 0xf40dc828315c1) (w 0xf63df837b022a 0xf2a0dcc4ed1579 0x29ac48743cb8cce 0x167c0e589b089db))) (q (q (w 0x13b41c6893d022a 0x6e4587839b197e 0xe441e541cb85d2 0x26da1cdc4e50966) (w 0xa2463a43cb9112 0x3842f687e90eda 0xf2c17084e59542 0x26da276c445115e)) (q (w 0xa1c534459f94d6 0x1ddc5388c750442 0x74404348898ee2 0x14c4448289187a) (w 0x27c05280e1141a 0xb2c39a80e110de 0x72c1cd84ed0b3e 0x72e5d5867d0e62)))) (q (q (q (w 0x11dc1418d2310c9 0x387c53581df0592 0x72c027812f02ce 0x384276859f05c2) (w 0x2eac33e839b0e62 0x11de22284e48397 0x173c1418c750e79 0xe4449e859d08ee)) (q (w 0x1cc407081cb0726 0x72e5d5867d0736 0x72c1c8c11d0561 0xe6e06687ac8397) (w 0x72e0e58b8f0e61 0x1cd439780a710e5 0x5a4028892888ef 0x115a26ac4d506ee))) (q (q (w 0x18bc0fa86711986 0x5fc0b48175048e 0x67c119825304ae 0x50c0e5873689cb) (w 0xe0c31341cb823a 0x167e3d687b309db 0x2e92338c253157d 0x19f639b8731023a)) (q (w 0x14407d84890e69 0x12ec5068873011e 0x67c4fd486f86b6 0x2edc12982871113) (w 0x198c4598c6b03d2 0x8cc1ad84bb083e 0x19f40e587430e7e 0x243e70087370e62))))))) (q (q (q (q (q (q (w 0x1162174c2e90715 0x1afc25689d9117a 0x2942f785fb0d4e 0x1b7444289e70256) (w 0x212425d87330e86 0xd5419d869b083e 0x2b5c1d28bb50d4a 0x51c07086490e6a)) (q (w 0x1cdc4878731027e 0x76401b89ea8257 0x484052809f10ba 0xd5419d81e919fa) (w 0x2ed456b88b30d4a 0x192439a83a5083e 0x1cfc39880e106b6 0xde0e5890f0256))) (q (q (w 0x1cda095c82d138d 0xc5c2c34037806e 0xe141c384470892 0x189c2f6805900a6) (w 0xd6c3db87ad146a 0x1b7c4f843178a02 0x2fd44fd85ef0dd6 0xa1c11281e90fde)) (q (w 0x107c45986630e36 0x27c5348a510dd2 0x14c047803b0e6a 0x21cc112828700b2) (w 0xc5c070871b141a 0x141a18bc2330976 0x17f42a584af036a 0x19bc20e8c6b0c52)))) (q (q (q (w 0x198c38389611182 0x95c1c28387088e 0x294446d86bb04a6 0x1ec425085ed083e) (w 0xd5625d87b70f5a 0x272414382850001 0x31ac51781e90d46 0x198c4598605126a)) (q (w 0x8cc25d87ff083e 0x3ec22687348003 0x95c1438051011e 0x164029887304a6) (w 0x438d81e912f2 0x72c39f831706aa 0x1cd2000c67d006e 0xa1c028884709c6))) (q (q (w 0x25e4439825304ae 0x1cc43a1871b03d2 0x19f40e580010e7e 0x22c2000ce010e6e) (w 0xe1c04f866f1d8e 0x128443986eb088e 0x94c12b879f0bda 0xc5e070824f117e)) (q (w 0x31cc5eb8c511491 0x76c0ec8169032a 0x7a402f841f1166 0x4d425988f10fd6) (w 0xd560a38649023a 0xd5439e86990e65 0x1cd40e5873101c2 0x1cdc00080370c92))))) (q (q (q (q (w 0x72e42f8000806f 0x40e5811d1351 0x31544b74001806e 0xde20f8849023a) (w 0x37406c898b0631 0x22cc1d68bb50d0a 0x10b40f081e5083e 0x1ccc3a181cb8e26)) (q (w 0x1cc462a89790e72 0x12ec08e88db0dee 0xc6600085010842 0xd561be8453059d) (w 0x9441bec5fd1881 0x183a20ec25b0717 0x1ee43b3893708aa 0x72e0e587ca8893))) (q (q (w 0x94c3078d610b7d 0x7840e5828b0b06 0x22cc331892103ca 0x72e5288711083e) (w 0x1f2c6ae8b9f093d 0x16fa226c05f00b2 0x160c129860f1276 0x7940f087f10516)) (q (w 0x198c22689210396 0x2944388841f1166 0x1156235872a8397 0x1e9222cc04f02cd) (w 0x152e24f84e3849e 0x10b446d86f70395 0x1bc2c28b008397 0x35742f7866f086a)))) (q (q (q (w 0xa1c37b85f70bfa 0xe141c3805900a6 0x1c6c46d825304ae 0x20322c3c627146a) (w 0x28d233ec8050cca 0x1b763f5869980be 0x1c9c4e547138f7e 0x128420f85ed06fe)) (q (w 0x1ee43db811d1ca2 0x1eb418c8001076a 0xc343438bb8876b 0x1a1e0f489a51396) (w 0x1ecc1c1811d1ca2 0xc6425987ad076a 0x7846ae8ca8876b 0x10b44bc80a503ca))) (q (q (w 0x211e02f80630e4f 0xc64442cd2b0001 0x20141c18686917b 0x211c39a468780be) (w 0x243e4fc80009183 0x230425983bd0929 0x12cc0008687121e 0xed645e83b50632)) (q (w 0xeb40f581ed14e9 0x1c9c539449594be 0x22f436e468780be 0x250c5bb43b5876a) (w 0x22041218a571822 0xee259803b0046 0x1efc3e48b6b0c4d 0x90e18c83b5110a)))))) (q (q (q (q (q (w 0xc9c2988a7712c9 0x135c2c943198032 0x2a1c01f837b174e 0x2bf449b8690876b) (w 0xed62c183b5088a 0xc641da83190e89 0x1d0c39c83271006 0x2d3a1dac2430002)) (q (w 0x2b122c9c05106f6 0x1443bb88b50d9a 0xc9c0f48a350e2a 0x1fbc40287b70032) (w 0xed412180010dbb 0x189c02888128e4f 0x1b32409c7b3146a 0xdec6a945938b26))) (q (q (w 0x1cfc0f4862712f2 0xed439383271026 0x1db2393c0010486 0xa2445a86cd158a) (w 0x1fac51a871b00a2 0xc9c1da87270f5a 0xed600082430032 0x33c53b8c431695)) (q (w 0x1ddc57e8b65150e 0x80439a80a70916 0x1edc3d187ef16aa 0x41938803076a) (w 0x93c3c9448b8486 0x29dc45b8a868d9b 0x204e14584e28e4f 0x1a46409869109c5)))) (q (q (q (w 0x2a1c01f85930881 0x1b343938691088a 0x41938803076a 0xed445f848b0486) (w 0x164e1bd86268917 0x1b7432a8669150e 0x412183b50916 0x90e00082431ace)) (q (w 0x2b1c6b486ad08c5 0x26342208cc1134e 0xed608d8b1507ee 0x31ac32d805f10ad) (w 0x110440680cf0516 0xed4402811b108a 0x90c3e487b70266 0x1c6c17741338002))) (q (q (w 0xfde2008eba876b 0x31ea099c2430266 0x117c2758937072e 0xe5e4c0845b08c2) (w 0x312a231c42d0e65 0x33c0ef843f07a6 0x1ccc02f842d12f2 0x4cc55d8731072e)) (q (w 0x1eca099c2430002 0x4cc1cbc7a70d32 0x17c4ba89788917 0x4ce399848b0266) (w 0x1b82245c5b70cf9 0x189e00081330076 0x116c53c83d5148d 0x58467643d58966))))) (q (q (q (w 0x1f5c56d8ce5004e 0x27fc005832102f6 0x9e2598bfb0076 0x189c4fc83d51ad6) (w 0x4121803b17f6 0xa3a01dc1330966 0x12cc4dc83b71336 0x47401d82b08267)) (q (w 0x26044478b708077 0xba45ab8d3487ab 0xe3c17683931586 0xc9c1ea8a87007e) (w 0xee00082430076 0xfa121c28b16e5 0x217c01d42e995fa 0x2aec08e870e871f))) (q (q (w 0xe3c000803b0c92 0x38044fc802688b7 0x2142308c8d146e 0x408e803b071e) (w 0x17b43d6402788b6 0x17c43f403b888a 0x15840ef8979010e 0x22dc55684eb0602)) (q (w 0x17c5ef43018972 0x1814725860f0f96 0x4745da841f0c3a 0xec1808937071f) (w 0xee22280270002 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019715812147231),(1,17531416866987303042629638),(12,14698537099),(13,1117019163707097185),(14,136903090692231),(15,968387731620216967),(16,127008760782983),(17,1058472920454586482),(18,13826056343),(19,1117021915707818015),(20,6752269527285920596103),(21,270248416054075421),(26,34760417780096770853044255),(27,927773960979079197),(28,4543804506497413293108950467805332),(29,337600155664735258728226986076905419309087),(30,5132004290035447312656178134384666),(31,1058466873409659014),(32,96723363439837994205577246),(33,75264266383184937218597068),(34,1117024661197520928),(37,995415378846400626),(38,2515296122368783587787465577086982),(39,1139543210299138205),(48,2877827193384122531846),(49,3579060206900091281430),(50,8523364152535822884978),(59,544757697290793403921059741836),(60,69521315270104604231188594),(61,8338914727845095194738),(62,420),(63,1072090530620873365907048841248),(64,2620635682577669083426277507141292302430101518),(66,10604478497),(67,4026925088),(69,8707921659766699933834),(70,508963939007725600),(73,9150287688078612226075),(85,25993897478173524536410118),(87,8486470661086244921458),(90,9298240000211928178720),(93,1139531115805270173),(95,8523413693780991590534),(96,83566574952471),(97,1035928528602734689),(99,542281209391555010140188172302),(100,9187397369902893514886),(101,50583642456090),(102,1585335794821455904),(106,9187564032779678744752),(107,139104395567159),(113,129208120082546),(114,4243160996958571937803),(115,17530531315172179787726854),(117,27202970889757340920266758),(118,1080987066341130273),(120,1080990366620844071),(122,136355548889143),(125,1040449725315334286),(127,114859537981668596111482906),(128,986399381619105906),(129,1657454962584191024),(130,66499000662538279307149450),(131,968389382498607239),(133,391843406298734606),(134,42041298039091981039655947453574930446),(136,9298276019114752237646),(137,1085496716705767610),(138,16980254908),(139,67707963312575267686416417),(141,123709890978007),(143,76473708761179823164465352),(146,1288047087694594070),(147,1288047087694594062),(148,1288047087694561294),(149,1013423726216323105),(150,129204025663563),(151,1139543211641249949),(152,1360215734286155790),(153,71032915284526946693070962),(154,1058472921126355058),(158,11437499269896189689875),(160,76171182131347190535807111),(161,132501754617887),(162,4169401059855831392281),(164,136351925338170),(165,1117015863494377505),(167,188022327492678),(170,1085491219952558233),(172,5111721883150107646282532538023966),(174,111234457600773039487164461),(175,222104838832168),(177,6490997545790706143305672766152736),(188,8855477611153751400601),(190,43433930784799),(191,32340942624702301068320786),(194,196819494387753),(195,891425031574052344718489616454),(201,127006882013353),(212,213860313350159),(213,117570950790807954502443031),(215,4612194984015327363104),(220,1085494517078352041),(224,65893320177534707198853134),(225,10551947481160811274251),(226,139103053217825),(228,13651540942794041221170),(229,23021148751836733640543863891166125663255666098207),(230,138554573168781),(241,1819516375354712104),(243,193520556802080),(248,8634112177563386011744),(249,15033630753),(251,1196798353319429846262175928238086),(254,37480943641132247355310118),(260,92487031332919954129707026),(261,71946777681972486200700469567958466566),(262,1040445322906222615),(263,1139534963089514610),(264,3579078221299406077977),(265,100617327632498),(266,1017931725836279922),(268,465521978768795551508016021619),(269,9298240006267967348906),(275,15089999664377422553128),(276,517972786523103285),(279,9335137998015014060238),(287,76473745654661374050680946),(288,1013430876330262681),(289,14020088512500852293691),(290,8892371093253520957623),(301,4427461800660425834520),(307,130880534912427423506317335),(314,69521278119894782356971552),(315,76170591488721168286089246),(316,6973675491067398676618),(327,71032915243979706371031154),(328,940939013525403961419945697309),(331,990912328974418034),(332,1558296054712582170),(334,9187519004478375624876),(340,14943150779228091572246),(347,981886983817388059),(349,1121528813870309552),(350,12175256455500754657290),(352,76473708761182573218447475),(358,297137346941367964621597106216),(359,1585320401323032608),(362,193520556802128),(372,8670956116774759932038),(373,1044962122311057585),(375,1080966175754780784),(376,963883583713894534),(377,8486470663288824971398),(378,126458200121478),(379,188022327394326),(383,1540278906820018198),(385,136904701452454),(388,9298240000217968279584),(394,93695994163116321102151711),(395,337598992448158062511399517691664534863903),(396,9335137998014544208058),(399,4169450606049607680042),(401,1053963273782313099),(402,1693419988130259017),(404,34456378337087414027485202),(405,8154447287109207810198),(407,188022327492630),(411,1139547609620979900),(412,32039854998553744164143110),(416,37480722275687667310362664),(421,8523413693780991590568),(426,12987070831176561827872),(427,963870386419859479),(428,8523364152535823220878),(431,470992006632982652573970021221136905527322),(434,1504246261309063238),(435,1504246261309063182),(436,4169401053257620783118),(437,1504245711217672206),(438,103367400792108542871592982),(439,3800263490556664102922),(446,871547570167794833951163744288),(448,9298240005718076661856),(453,871547570167794829552848732185),(455,343045836670769238334624592382799001157663),(456,12483739679),(458,69520835506141546326319119),(459,8855364999162297057311),(460,123159329751244),(461,106393737105170645528297504),(463,1747465383017054240),(465,4612231017211802509372),(470,17594266599438),(471,309519467786277807756434522144),(473,8302003222002040750194),(474,8855274911783163756576),(475,120410819158130),(477,117112149532786),(478,120410953375858),(479,8523382168583600005267),(480,118211661160562),(481,120410684416114),(483,963886882650996851),(484,8043748803868984664179),(485,8634071641874446803142),(487,8855419053355559501905),(490,8523409193480704614602),(493,76473598008652290116026483),(494,9298280541963484004467),(495,626472924144758580236770279538),(498,1771058585456223633422),(499,68722698223645),(500,436899745416740896),(501,10551803340134145040406),(503,1728663),(504,1040449725315358862),(505,270242368740180000),(507,15101255801),(517,1139539913441747059),(520,1139547610493321415),(522,9335174026811562729586),(524,136354475983000),(526,58488567412871683661016211408264953888),(527,432),(529,594280739692173385789124304976),(530,436899197472727065),(531,34759827421229969580310534),(533,1657439569421631536),(534,43432857034778),(535,424),(536,32438948806682),(537,9335038907826619105480),(538,17594266632214),(539,128657693171867),(540,1053958324973297819),(542,981853442203189279),(548,76169189527145128001282106),(550,623984043943919607761648967695),(551,911200342659676513351532027983),(554,139103053766684),(556,9335137978769936285853),(558,7627032830268672713277070407032911),(561,113251845398554),(566,9335174025712856998109),(567,1121528813467205789),(569,284742833684348255816680292358),(571,7896026168711608270879),(573,616566985867709923647262515232),(574,299613832073036245456367443978),(575,100066162319390),(576,4169450602750603288608),(578,8670987648570161209459),(579,12987070831177098764368),(580,34760380886610822994444320),(581,9150665993198036803616),(582,1540294300586926150),(583,70730425516595134570651674),(584,1414163272303001611),(585,1035951070067343393),(586,34155069255419537026965526),(587,188030850318358),(588,119858982232154),(590,827016490278240978391219650574),(591,68723436552224),(592,6510215200),(593,68723436568618),(594,1053957225595887754),(601,129208120270962),(603,15436898419),(604,15705333875),(606,2213875031461878554650),(608,7261726632732959085979889155498082),(611,891425031574052344718489354278),(613,76473745650138530486337650),(614,70730241089731879131857010),(616,626472923849592661209804882034),(618,747785607533317614725862613051),(624,8670987641972487307402),(625,138550679928953),(626,1924951349887928423271877718563098230508202557112810881030),(630,544997683829006368),(634,57181517660198),(635,8080642278820318175346),(636,7600896313663080882198),(637,36574286196934320937377824),(638,9150670557827942711496),(639,3858371965182265778337327209261927597938565146),(641,517973337956999210),(647,8670956121173276180594),(652,9335174026812032729202),(660,1117024664419754081),(661,33853944816841031007174696),(666,9187564045425672847533),(669,8670987640872774353051),(672,29319808788890781904789527),(673,9335174029561348718773),(674,17833279332955296104652806),(677,9297978734806208741408),(678,111230510555992018222112829),(679,1058466322847948881),(680,1657386792527921232),(681,1657386792527921200),(682,34758831188952051725107226),(683,1657386792259289136),(684,1008908581716049953),(685,1135030262003892257),(686,16107675680),(689,517946396431958049),(690,37783175028475312430604314),(691,886458763679773548575596142614),(694,63779392602162),(696,134705409843314),(697,134705409581170),(698,1121528813467689120),(699,68725986689053),(700,134155586912370),(701,134155586650226),(702,134154512908402),(703,124258908258418),(707,36574249303439573898231839),(708,309520375144662246738926862376),(710,517972787932479526),(711,63779392733266),(712,37783359595007339110293536),(713,114907086069792),(714,921139219441970303187357696050),(715,139104933027954),(716,136905641074802),(717,136905640812658),(718,139104664330354),(719,72543814155958828807962656),(722,9335151500564874297500),(723,9150688572223633391731),(724,1135030266030686301),(725,1135041810500321395),(726,9298276030116244635762),(728,206716307144808),(733,37783175023969513712836634),(734,53332488618016),(735,1711436585663037500),(736,1711436585662906428),(737,1711436585126035516),(738,9335043406478376927403),(739,8338914710249687531634),(740,78621994049584),(745,15033884705),(747,1067473522573025395),(748,66528239034471),(749,563016481593196636),(750,4169450602749730717728),(751,563013732344275036),(752,68726725247035),(753,8707921659766498492554),(754,1585333595798110240),(755,62129386946608),(756,62128917176352),(757,15200626076826045120544),(758,6510313504),(759,213856219643910),(760,8486466158039661658246),(761,216055242899462),(762,218254266155014),(763,213308745809960),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(768,5111721883151140672952361902407702),(769,8634112156672665083962),(770,3547451),(771,91584174453979592094113806),(772,102264782921786),(773,2031671),(774,3186971),(775,563016481593065532),(776,3318043),(777,9298280541963685781725),(778,3383583),(782,3514655),(783,32989308665882),(784,542281209981927381692559122446),(785,1058470171944542394),(786,220455571390504),(788,3187043),(789,463918595677175822),(790,30829600882747125929402374),(793,3186987),(795,1121528813870227632),(796,1540278906819698713),(797,56628540162062),(798,544988887400448032),(799,4169432579003291844622),(800,34456378341592113233592338),(803,3350835),(804,1761313),(805,3547447),(806,8633787858466026315806),(807,3383611),(808,3416379),(809,175925887369248),(810,123157517115488),(811,76473561110659443088392348),(812,58827899101234),(817,3547457),(818,68727060520992),(819,9335137998015013822650),(820,14831853600),(821,2332690047940347501533734184763398),(822,129758143275051),(823,224306009833544),(824,747752357497823571624841314346),(827,515045622238861879591110434838),(828,1288077324264357913),(832,517972787932512298),(833,65893319875754501448589363),(834,3514703),(835,4464503922439961706527),(836,5132063720829772909830683879964879),(837,3285329),(839,8265123232001669980187),(841,2332739578539458082276755456507936),(842,47834259308566),(843,8855274924974552252467),(844,62127708831775),(845,3514711),(847,282266651374322594358569009170),(848,136351656951838),(849,3221569574),(850,3514715),(852,10551929453568162258970),(853,37480131907821365445066780),(854,1062974317032202355),(857,66196141802114400741752854),(858,13577312604388663763017),(859,1121514515318685720),(861,68725987041312),(864,2941249),(865,3449191),(866,3481959),(873,3383659),(874,1013430327111704779),(875,1288072926217846806),(876,56628540211214),(877,31133049948876931300982798),(880,8892389116448727548018),(883,47833453879327),(885,436899196801646618),(886,1139544862318485724),(887,1139531115805499549),(888,1139539913039519931),(889,9298167921727169232928),(890,3383667),(891,3416435),(892,3449203),(893,76473708761179823500034248),(894,1441249195926708256),(895,61484056214735868180431193447038640172),(898,508966138500579360),(900,32989308600346),(901,1855545175393820704),(902,9298276025712023183453),(905,8855446074953256140831),(906,53330273763357),(907,562999985160060959),(909,7583793184),(910,76171514199766513923932342),(911,126457998794886),(912,517946946456313882),(913,1139543211641364653),(914,517970588104056911),(915,9335137998014544208072),(928,1121525515335147634),(936,16711950422),(942,8855491060922825105507),(949,409868250168680467),(953,1072104134504741746658267897874),(954,37481165033591828967596064),(960,9335106467318923386994),(966,1121520016166224029),(967,69521277926230652866912298),(971,138548666662967),(980,11621714496409299034126),(986,1589797058888589326),(989,1058469621920293067),(995,4612194978516896579613),(998,8043744286519219970071),(999,132506251927705),(1000,9187564043226314358990),(1001,1139543212648005808),(1002,58830449360938),(1008,10469253151),(1014,70730646958599258543751206),(1019,138544975405088),(1028,1585329197751590944),(1029,1139544861982818365),(1031,100949475365906288218857546),(1032,13577871057889954422845),(1034,29319882629919617180581894),(1035,1549697656571709014030),(1036,10551947470165694996502),(1037,708176663915671796788658708502),(1038,94018848546950),(1039,2941215),(1040,9335174030111171895410),(1041,156547503022194906266844678020992598163462),(1042,1058473471284658290),(1043,139102986346675),(1044,14430077081),(1045,3383599),(1046,123708950945945),(1047,193520556703775),(1048,1693419988130340967),(1049,2892063),(1050,76171514199764861837590708),(1051,1585335794820972573),(1052,9187564045424532250829),(1053,86446239810705903323439126),(1054,68725986557981),(1055,503678055741790088286143465109240276279323),(1056,4612208489316651335712),(1057,1058466873409683663),(1059,36573585103549434438090783),(1060,3547423),(1061,37480722275684918531293224),(1062,1360143716006101034),(1063,76171182126821591346446350),(1064,9335174021863693795442),(1065,7383693401798483610300884095459404),(1066,86441775180671684450902047),(1068,10551947470165694996494),(1069,1139547608681250930),(1070,1360145915297792014),(1071,15032655903),(1072,842271545871089778),(1073,139104596893867),(1074,2213875027614258954266),(1075,1139543212648366288),(1076,16106618912),(1077,1013430323420307610),(1078,1139547609016713330),(1079,571990864304198780211976994847),(1080,3514721),(1081,409860003831472150),(1082,1288072926284996630),(1083,9187564045425740325082),(1084,9335137993614417010803),(1085,70730462468694406227099762),(1086,120407060603014),(1087,927827290380279867),(1088,1017933926738837618),(1089,8671014676762847412338),(1091,5128429063863818928134),(1092,747748126257445910474561814572),(1093,33853944816841031007166504),(1094,3099395317540793450536),(1096,71032472544650382047158386),(1097,1032479775902164654429017956383),(1098,139103322218696),(1099,76472638732920062094139546),(1100,3481903),(1101,76473745632143375913828466),(1102,986406529451647123),(1103,1098996516981465202),(1104,12175256457150223441930),(1105,8634067138824910782578),(1106,5839044630),(1107,8855256894083166822423),(1108,3449175),(1109,157785757630486),(1110,9187564042676491477199),(1111,76473192207307015183794383),(1112,2170366398229017461856369264246802),(1113,3547439),(1115,139103053766856),(1116,3579060207452397240342),(1117,3416445),(1119,136354475720800),(1120,64681995898341097082191903),(1121,968390482211733654),(1122,1139547609352339570),(1123,1139547610090455154),(1124,1085496717511106767),(1125,9335110967620418527346),(1126,626472924366164548418509701288),(1127,3416411),(1128,56630687948822),(1129,157783609909262),(1130,66499000698567076326113426),(1131,23879015370781403396653070),(1132,1139543211977171104),(1133,416),(1134,936862535235387526),(1135,34760565164878382554742790),(1136,136351924568119),(1137,940910601039015841510602686524),(1138,11585690271164783878194),(1139,26297162157928485549760526),(1140,1035930179346415677),(1141,1058466873409265803),(1142,13208413754460270542886),(1143,8486340029207381065789),(1144,1008919576832491553),(1145,8080367511959551344662),(1146,1053962165612404779),(1147,132505111175335),(1148,503638508511097502809358146676074482122792),(1149,8486340030308973068315),(1150,16174882992),(1151,114362498138127),(1152,3481969),(1153,124259109585010),(1154,76171477274750968814780530),(1155,129206173802669),(1156,1135039063399211180),(1157,936862531476611143),(1158,11585118287070851473434),(1160,1035951070201561121),(1161,1035947773277192231),(1162,8523382168583667310797),(1163,8855419042361449373723),(1164,986406530055766216),(1165,1139534415481421978),(1166,113812741693455),(1167,18136064199188913963876374),(1168,96725207668329622987300878),(1169,1918659564040838266886),(1170,3947837442596651810822),(1171,34456378341592113233592343),(1172,1360145915297710094),(1173,136355146186807),(1174,563016481593065531),(1175,1085491219147604110),(1176,69953138594112420575669741950050074664),(1177,16644243511),(1178,1117021362931564587),(1179,138550948626493),(1180,164380478373928),(1182,132505379938511),(1183,1612345298024710199),(1184,1855551769913196576),(1186,1058466322848465038),(1187,8671005666816961405067),(1188,1139543212648317098),(1189,113808983597131),(1190,111834973357709642949214290),(1191,65892287042749350055206967),(1192,1121523315976560841),(1193,1139531116342493384),(1194,2176950011520534855686),(1195,3481963),(1196,139104060407989),(1197,517946396431958042),(1198,11585073225236054728730),(1199,1630362445917274171),(1200,3416427),(1201,75264672184530761503932530),(1203,1085481323139809415),(1204,4169401053255070638102),(1205,12986944727088460570656),(1206,111834161457776018038775858),(1207,10551803340134145040398),(1208,1058466323049865370),(1209,708169410360627974136431861792),(1210,1966129),(1211,14020088508102268911676),(1212,265738768441663502),(1213,623992510225402357358705999968),(1214,986406529451376754),(1215,1657393389933256784),(1216,123709890977992),(1217,1040445326731173919),(1218,1810641),(1219,517946396431884314),(1220,8855446074959296921658),(1221,36573769399831393044938762),(1223,8486470661086043594866),(1224,166033839439910),(1225,16711950540),(1226,1504245711217672223),(1227,1121513419297931378),(1228,264950301456979708518854885394),(1230,9335151511563212128465),(1231,9335133493865563725938),(1232,9335151511563212128460),(1233,123709286916303),(1236,123708950954017),(1237,963857191877664907),(1238,123709823721632),(1239,139104060407869),(1241,6287829244992428595538186706436102),(1242,3579028655864109285390),(1244,1017933926604423282),(1245,1058466322915647686),(1246,118211594494102),(1247,118209782145162),(1248,120410617782426),(1249,76170370343981555338436634),(1250,15101165721),(1251,10604445729),(1252,20267221033),(1253,1950085029078229006),(1254,563003285842837578),(1255,558506282278354993),(1256,8634067138824709456076),(1257,9335174018562608398450),(1258,9298244509318241714380),(1259,76171514199766513923891408),(1261,13356005721448725102666),(1262,1121528813870252208),(1263,1121528813870309583),(1264,11585118278274758623263),(1265,1121528813870252205),(1266,1040449725517127830),(1268,1693422187489157224),(1270,1139539913509396685),(1271,1139539913509298381),(1273,3210048751038095417370),(1274,1085494518957400233),(1275,12987052816778052313120),(1277,91277662759918509840760874),(1278,2029340028483095576582),(1279,1058470170803519626),(1280,130877804884378707606904850),(1281,123623216985036756824997898),(1282,4612172457768638611488),(1283,981902925864427635),(1284,75264487717090574567129112),(1285,9335174026811630264434),(1286,409860003831472142),(1287,113260301074454),(1288,1058459725509836934),(1289,114363102478471),(1290,968389382498762887),(1291,2089234281818564469141735863443474),(1292,8486466158589753508040),(1293,1657386792527863887),(1294,224858516987944),(1295,1121523315976364201),(1296,1121520564311597170),(1297,71032952232058840738758770),(1298,8560329705974331457736),(1299,1040455772629557383),(1300,9187577556224219463794),(1301,138553095626784),(1302,1139547610761887858),(1303,11585037213481465954335),(1304,8671005660219488985293),(1305,1121511768218574962),(1306,62124554706958),(1307,16173506591),(1308,1139540463198052466),(1309,1139539913509404845),(1310,614085967264501865862003089479),(1311,1058466873409683661),(1312,129206643695786),(1313,36272091640008665385730100),(1314,1085496717980836020),(1315,76171477279255118197964914),(1317,1441220604195110944),(1318,8707921672962785788108),(1319,1139534964968824946),(1320,413),(1321,563008781253271600),(1322,1139544861982859464),(1324,1121528814205984976),(1325,4612231016110881308731),(1326,9003029041347177382002),(1327,2914851306263915266079),(1328,4206335084793312657414),(1329,8276094731445308140653526317793302),(1330,409845160357314579),(1331,36574212144214308915871762),(1334,136355146809450),(1335,1040449725516931207),(1336,58827831918618),(1337,43432857034774),(1339,9335137998014544224463),(1340,9298240006267967611082),(1341,517972787932028935),(1342,138550948274208),(1343,8486484108109022879766),(1344,33853944816845430664527921),(1345,33853797224878442478633000),(1346,8117553795113699328138),(1347,1058466873409667279),(1348,76473745650166570851860680),(1349,120960977616923),(1350,120960977551387),(1351,1022604971449958754996294475818),(1352,9335174027361318961352),(1353,75264524642109967228846280),(1354,118211594018951),(1355,9187564045975429071030),(1356,127248593081348227099713558),(1357,68010157959583909962563740),(1358,579422437386274564424498511987),(1359,25994783138088232987738118),(1360,139103053611165),(1361,1139547609620996210),(1362,37480832969660159670714408),(1363,1139547061006073971),(1364,9150670557827942645841),(1365,4612203994514123972650),(1366,1085494518957662409),(1367,10994750418568285085706),(1368,1121523315976626377),(1369,132506990485703),(1370,8634112154473641828406),(1371,777500097263769101223275757627),(1372,8117553798412569755763),(1373,8670983144970533838963),(1374,1044962120432017577),(1375,747746613587538378143910199338),(1376,202317723697232),(1379,1085496717980950733),(1380,8892371099301170544844),(1381,1630361895557636173),(1382,198465338834984),(1383,9335061429124296605724),(1384,9187564043226247192749),(1385,3357573164031870754841),(1386,76473450479741743759220851),(1387,517964540790104090),(1388,9335137989764784038002),(1389,127008761258150),(1390,9335174019114646208626),(1391,15168348274),(1393,4868347819559981494851483379941398),(1394,990912325082046578),(1395,12987503185538090393632),(1396,1121520564580032626),(1397,36574249231378683204468767),(1398,1139543212648169641),(1399,1139544861915750605),(1400,12765664862997775466522),(1401,9298244509318174605513),(1402,120960977158219),(1403,9335038901779036323954),(1404,139100906021032),(1405,86867525984283),(1406,121510733349021),(1407,16712007797),(1409,1044962122311057576),(1410,1139544862318362829),(1411,1058466323184050376),(1412,12618090908207934595091),(1413,1085496717980852429),(1414,16711868620),(1415,1139543211507310793),(1416,1044962122311319758),(1417,16711778457),(1419,1139539913106604205),(1420,8671010163818982113394),(1421,1058466322848489614),(1422,284744042610167870445854998534),(1423,1099002568590942322),(1424,139104932921525),(1425,1139547609687875765),(1426,9150638968851158327395),(1427,1612416766616059942),(1428,5839142934),(1429,1139534414742790297),(1430,1139539913106366621),(1431,11879669928),(1432,1062978719843696715),(1433,14352048806944638648326),(1434,1072090530620873365907384385568),(1435,1135039612953878729),(1436,1139539913509134509),(1437,409871000759697439),(1438,130306826453197),(1439,1008908581581832225),(1440,69521499696975553566597142),(1441,1121520566727778418),(1442,1121528814138876129),(1443,139104932921458),(1444,76473745654662473360932978),(1445,777502516148259315945191202842),(1446,195166803951656),(1448,1044962122311327951),(1449,1035945575999725770),(1450,8892389116448727556303),(1451,8302021239149329752179),(1452,594280736334798407080234713119),(1453,123155906789409),(1454,1139547611365736648),(1455,215418191484335433024773701642),(1456,16175046832),(1457,4340945742698523348576107563008032),(1458,986399382491603098),(1459,13651153627726985224245),(1460,76170591758938245439946782),(1461,131956429406289),(1462,8855473096551423549472),(1463,569518308771654481190960349216),(1466,287),(1468,10551929453568162258958),(1469,4206100871226155401234),(1470,986406526230118514),(1471,1080977170736357468),(1472,138554908246131),(1473,1612416773058781282),(1474,1139547609687883890),(1475,14832722120),(1476,1139547607540146290),(1477,4868318083307778626483172476715039),(1478,9298244509318241714379),(1480,1058460275534569670),(1481,995415378242396298),(1482,76171514199766512648708300),(1483,1085485721589465289),(1484,1139547610023583904),(1485,139104396075212),(1486,5801393134317497750423480742182943),(1488,1008926173902356513),(1489,11142914413086481104910),(1492,119860928594035),(1494,9335169526510470668403),(1495,100067437764751),(1496,1067469673812541582),(1497,136905574113449),(1498,428),(1501,12987016787981905813536),(1502,138554572242993),(1503,9335174030110165229682),(1504,139104597410001),(1505,139104932864221),(1506,1139547610023592096),(1507,131955220398129),(1508,132506722214088),(1509,8338910223695174844530),(1510,9298167939323516395550),(1511,9335174030110165172429),(1512,9335174026812368273522),(1513,1540278906819895327),(1514,4464346277209671090191),(1516,32038784983802034270830602),(1517,9297978754050212732982),(1520,4243233078744013463607),(1521,1058469622188793970),(1522,8080637785666051260531),(1523,968387732626915470),(1524,36572256811860492497862671),(1525,1842004685268148230),(1526,208915598639157),(1527,26038665265),(1528,4611951757196500664346),(1529,1824007878944710662),(1530,911160140858078926697694363692),(1531,1121528813870030962),(1532,27112407089),(1533,1017933924591100018),(1534,8634067138824708964486),(1535,990912328974811250),(1536,76473745587107379573063794),(1537,119861130453138),(1538,623994324019996184319509495980),(1539,32039412254177976394047494),(1540,120960977551507),(1541,12987642858157554401312),(1542,1139531665762771132),(1543,1139547610090717298),(1545,9187564043225508741272),(1546,123159732207712),(1548,1139531116678127770),(1549,113813212414094),(1551,9335038907277064642675),(1552,269898132273184108093777444874),(1553,1139531116543623282),(1554,14020088509751536082989),(1555,1058470170803470504),(1556,1139547609687761010),(1560,1040455772025569414),(1561,1139531664151781490),(1562,2176950014819271065606),(1563,8523332624589249888414),(1564,1035951071812124711),(1565,1040455773166624934),(1567,1121528813870399654),(1568,15054128499941815476256),(1570,157786428899360),(1571,1135026959375007776),(1572,30829600828698431701794826),(1574,14026547232),(1575,136905573957836),(1576,129207784546474),(1577,10603847695),(1578,13825720335),(1579,9187537018878160076914),(1580,1657391190910009447),(1581,1058469622188712090),(1582,7600896314770914394139),(1583,8855274911783164182555),(1584,32340684329751772506767375),(1585,463914196288331787),(1588,1657386792527921249),(1589,175929444237344),(1590,164378196393990),(1591,837756402579759239),(1592,213862662881379),(1594,58827899101210),(1595,1135043460707532914),(1596,9335174019114981834866),(1598,1139543212648366256),(1599,8523413693781327339702),(1600,70730646877534465519370282),(1601,8855364983771751915550),(1602,70730646787462470421659686),(1603,1139547610761625714),(1604,11142315362309506523184),(1607,1139544861982433437),(1608,123159598211278),(1609,896339319089276680710371368990),(1610,13577348635934797389872),(1611,120406858768467),(1612,1085494518957547689),(1613,108203325485551235583762470),(1614,9298244509318174744777),(1615,1121528814205984944),(1616,8043465012764586795031),(1617,1139547610761617589),(1619,1139547610761887925),(1621,990912328639144093),(1622,1139544860908757149),(1623,1121516168144322706),(1624,1139544861982810317),(1625,1630362445917470779),(1626,886435798775119776134854410298),(1627,4169401056007138213937),(1630,981870487184031777),(1631,1085496718316396658),(1633,1414162721943052317),(1634,1121524415823773900),(1636,990463861641951598581708652594),(1637,596756922666705236044943851689),(1638,8043708259925788049435),(1639,136351925583930),(1640,8855446074959296151584),(1641,1085491219281461263),(1642,15033679905),(1643,1139539913106628796),(1644,8855364996965891448886),(1645,136355549462640),(1646,927841589400092687),(1647,517972784979566618),(1648,1058466322848104590),(1651,9335110967620351402099),(1652,1823999082314743823),(1653,1058466873409658961),(1654,1062978719843827884),(1655,990912328907702387),(1656,9335174030110903369933),(1657,9298240006267967209642),(1660,13355924648408021327914),(1661,9298244509318241714317),(1662,63228026216470),(1663,1121520016971915467),(1664,8670960626971792859293),(1665,1058466323049701515),(1668,1044962121572728967),(1669,120410617364555),(1670,136354072313911),(1671,1008919576832638991),(1672,8486430102296889712670),(1674,1035941176207327271),(1675,15435489319),(1676,15436529703),(1678,9298140911124588765262),(1679,9187564043226314096813),(1680,563003285842821152),(1682,4612212999513684181024),(1683,8265123242997524987979),(1684,1080977170870697999),(1686,138548666663033),(1687,1540287703248683087),(1689,8855473096552094556231),(1690,129207314800844),(1691,1117019163639873575),(1693,9335174030110097776754),(1694,747734221765796387574675292166),(1695,8486322015906839584791),(1696,11437373171306787553299),(1697,8855274878243026100282),(1698,2914801757321091604502),(1701,1117027412125221016),(1702,12322888959833724805134),(1703,1824026575072108616),(1704,91284894117785883143143462),(1706,1837537373954220104),(1708,9335174024610526486642),(1709,1058466322915647623),(1710,1751932692720738310),(1711,136905574195431),(1713,41875732783973988844894913459260096719),(1714,1139539912234213546),(1716,1085496717511073962),(1719,1751930493697449994),(1721,1121525514530119883),(1723,1139547609754738841),(1724,1121520566324584562),(1725,1121528813467697312),(1728,1121528814205984849),(1730,767614100285683726121861111835),(1731,17833574498879822037737478),(1733,1121520016233332893),(1734,9335174032310597722319),(1735,61479310120983581885907971940762877992),(1736,61479310120983581885907973590030319656),(1738,222653185146895),(1739,1747562685635420198),(1740,950361788171845811),(1742,1918659564041710747663),(1743,1139547610829119713),(1744,1013430325232271517),(1745,1121528813870358728),(1746,1414189110893436978),(1748,37481165011069980727738412),(1751,13429788193594314154028),(1753,4125806661722910735585412702219999988033052682),(1754,69520835506102512187211790),(1755,1010267275345448851108805279782),(1756,7261399777570449922909246547361830),(1757,33853944816841031007215656),(1758,33853944816850376856051752),(1760,10551947481162623221791),(1761,234214120738668559),(1763,4868347819558284349343113641451546),(1764,136351656935452),(1765,27504981055796855435386886),(1766,119856968712247),(1768,138553095626845),(1770,8043618185727237677083),(1771,14905446625006609326090),(1772,13208332681419566997559),(1773,10200817695),(1774,1121528813870096557),(1775,131947905556559),(1778,9187577550176570228888),(1779,16644489368),(1782,10551929466762301792281),(1785,8855256872091256086551),(1786,8707921672962383143112),(1789,132506251927576),(1790,9335137998015416565948),(1791,1491065),(1792,2031798),(1793,200662080110598),(1794,104576326557677776622018591),(1795,9297996736012726255648),(1796,9298140900129472200736),(1799,2176950014818465832966),(1805,102260688543771),(1813,8855491110951476633678),(1814,136353267761230),(1815,1139540462795194525),(1818,111829881506892948957519927),(1820,1824007880823758854),(1821,936862535504150543),(1823,13208386729564038815799),(1825,14942254543110431457290),(1829,777502516148493539412584661112),(1830,1080992565912535083),(1831,708177872841491411418101317646),(1834,85765866643483),(1836,76473745668175471400419480),(1837,1080947480969617441),(1842,9298275991627162722397),(1843,9298086840441269624910),(1846,9335137998015013798060),(1849,9298140900131283918875),(1850,119850727104539),(1851,119859249930267),(1854,9150666051479267893455),(1855,1135035761441079339),(1864,34456378341592112360996879),(1866,1040455771018895529),(1869,8486484144393913065499),(1870,1139534415481405600),(1871,138546049294443),(1875,128650578813027),(1883,76171182131347190535807123),(1884,986399382491603083),(1885,1245305),(1889,1139531116342124698),(1892,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb43d983830c79 0x1db2180c7a70f6e 0x10b40698c5f1776 0x17b43df445b823a) (w 0xc0452886af08b6 0x1e9201dc4450076 0x34c4ae8b4b0c1e 0xc0620f86051b92)) (q (w 0x24a222dc1e70f59 0x116c0f387e91a1e 0x294420f86af1166 0x12e408e8adb02d2) (w 0x401d8afd004e 0x24b43f8403b888a 0x52c5ad814708d6 0x474222803b0ab2))) (q (q (w 0x784443403b8002 0x21c0bd800b03ca 0x23c04f80a5048e 0x13e410e88270506) (w 0xf5c39a85a50b9e 0x52e00083b10772 0x27440a58ac91539 0x9c25c8001175a)) (q (w 0xec64c589288297 0x10b402f80dd01b2 0x22cc25d8e670396 0x34c63a43b9883e) (w 0x13e41dc87e90eda 0xe3c04386051c96 0x1cc40a58937083e 0x9c0008421023a)))) (q (q (q (w 0x2a721c7c5490076 0x4bc22c82c5155a 0x31221dcc4b9175a 0x37406c885d0306) (w 0x10b402f8a731252 0x22cc11984bb0396 0x541d64183883e 0x11346ae817f002b)) (q (w 0x128c3848bef040a 0x67c145849f04a6 0x1d0c0c187c30f96 0xe3c1dc85490842) (w 0x401d84b913ea 0x330a0c1c731004e 0x1edc3d187770402 0x2eb448c89d08397))) (q (q (w 0xc041278bda871f 0x18140e589370892 0x2ab41c74301883e 0xd844b7438f8972) (w 0x53c7168ccf1b92 0xe741c787350942 0x22fc1808bad13a2 0x1a6c30e803b0002)) (q (w 0xc060138183176a 0x2034100828b0cb1 0x9c53687b70f46 0x3644c543618306) (w 0x29cc494842d01ba 0x152c20f88b300be 0x38b45368361199e 0xec00084bb071e))))) (q (q (q (q (w 0x332a1c7c0270306 0xa0c043816703be 0xb141eb804f0b9e 0x2eb409789d1153a) (w 0x333c4238654809f 0x1cd40278e2d06c2 0x40c18301071e 0x76201dc03b004e)) (q (w 0x17c0f4870b1056 0x1f243f78805126a 0x4be2cf87a6809f 0x3640f483b10ff9) (w 0x10b4539897901ba 0x107c45984bb00be 0xb162c387c48307 0x343c51a41838306))) (q (q (w 0x4bc0c187eb0603 0xec013811d009e 0x13e2288a808077 0xee08e8cd50075) (w 0xeb2097c44503cd 0x14246ca8925014a 0x5d20c1c9cf17f2 0x1646ca8d3d0c62)) (q (w 0x60c04389cb06c3 0x3024186825704a6 0x8cc45984bb0b6e 0xbf4541418380d2) (w 0x160c22885b104ae 0xcfc39a81830f72 0x17b425083bf088a 0x12ec3d687b10016)))) (q (q (q (w 0x1c1c20f85490032 0x60e25c8a2714a2 0x289c00c83bf0015 0x25e41b08086871f) (w 0x2941d084e486c3 0x2c24452814f011e 0x16dc39e84d50596 0x22cc25c84210976)) (q (w 0x2ed434d841f0c0a 0x16fc17e8a808763 0x160c24f84510b62 0x1c4438388010516) (w 0x5fa1dfc33f14a2 0x95c12983610c5a 0x229405283d7833e 0xefc26a82cb1612))) (q (q (w 0x79c1bd833f0762 0x22cc2a484bb0942 0x1a6c52886af083e 0x25840c18233176a) (w 0xe3c39a874311b6 0x401384b90076 0x60e3a18dff0e72 0x8943db8935157d)) (q (w 0xb2c1d0814e8763 0xdec1c383770d56 0x1abc25081e70bd6 0xe865da869b14a2) (w 0x1441d088890fd1 0x19944bc82870512 0x7a438d82250e62 0x108425d82330e7e)))))) (q (q (q (q (q (w 0x107c45987350002 0x12e401d81831cfa 0x47466a8e01004e 0x228c51e810c8077) (w 0xef412288b700be 0xef44df89e48307 0xbb40dc42458032 0x6e65728ad90016)) (q (w 0xbb606982890979 0x1d1a1d0cae517f9 0x34c12c8b7d0172 0xec000842d019e) (w 0x31d21dfc7310e86 0x1f0c62e844990fe 0x1cc4013811d077e 0xa5c357812e877f))) (q (q (w 0xefc43e812f94a2 0xec00083bd14de 0x343c3d4890c877f 0x113608e876d01a6) (w 0x134c0478169102d 0x67c27582e5137a 0x11341d08afd1a1e 0x1fa43df81830fe2)) (q (w 0x4741de8a6f077e 0x1cc401d8001004e 0x1ccc3a187311182 0x377c06341838e72) (w 0x7a443242e580be 0x21fc3e2819f077f 0x47417287c318ba 0xef423583a0889b)))) (q (q (q (w 0xef4537844d08b3 0x7a4338871a88b7 0x1f0c3e288b3033e 0x1cd425ec847083e) (w 0x9c00084bb08b6 0xa2c3e5445b8466 0x212445d887511c6 0x23c0f386b90d62)) (q (w 0xe842228afd137a 0x1cd41de8a6f089a 0x9c25d845b097a 0x8cc3a1803b0002) (w 0xc02226c1830e62 0x11343894301823a 0x60e08e8cd50306 0xe42226c0a30251))) (q (q (w 0x33c47941838306 0xf5c39e445b886a 0x107c45982330976 0x1cc422d80a5013e) (w 0x41228735004e 0x7840cf807e87af 0x60c1eb8738897b 0xd8201dc03b0e86)) (q (w 0x1ff40f4825704a6 0xea0c1c41f1166 0x2ada01dce010ba6 0x29c22d4361876e) (w 0x25453943d78e6a 0x94424f8bf90bf2 0x1f3c1dc875f101a 0x37406c877708c2))))) (q (q (q (q (w 0x1edc3e4842d01a6 0x52a26ac4b913ea 0xec000845f0772 0x52e01384b913ea) (w 0x10b43e780d30ef1 0x160c08887b90ec2 0x294438385b104b2 0x32741fb8a2509ae)) (q (w 0xec25c84d50296 0x20120a5c001004e 0x4a21dcc7c90d32 0x248226ac11d18aa) (w 0x3154272c1271c1e 0x94c26a80a509f3 0x196c08e83f70e6a 0x22cc5da861d14a2))) (q (q (w 0x52c1cb83b9083e 0x19943e5414b8076 0x474694805f07ef 0x133626682468ac3) (w 0x174446a8279017a 0x29bc1918b3d08b2 0x117c1de829713a2 0x26fc10984cc84f3)) (q (w 0x46c19183a111aa 0x1cc2191c3bd14de 0x135412980a509f2 0x196c30e88b30e86) (w 0x4745288bb5083e 0x9c08e82790e6a 0x9e6000814b0076 0x106c3e780370e55)))) (q (q (q (w 0xc8c64e887b0e62 0xa2c03f4037823a 0x7a45de81e11c9a 0xdc1cb856112f2) (w 0xec0138279083e 0xde000814b0466 0x23641ed899d1d39 0x3dc252414b88be)) (q (w 0x1184253886b19de 0x9c000811d010a 0xdc324813b0076 0x43c014816684f3) (w 0xd3c00585d1054a 0x21ac164841b01ee 0x4ec74e89ad1866 0x2142308ae50c92))) (q (q (w 0xdec62a884e8053 0x4ec39f84a703d2 0x11844518029146e 0xec01b8279010a) (w 0xa6013811d0002 0x258412c895f0eb1 0x271446d87430e62 0xe3c677830d183e)) (q (w 0x2a9c28e80270972 0x401d845f0052 0x135c4f48d2c806f 0x3de38389d5138a) (w 0x6418d8067125d 0x294407b8742821f 0x289c01b8393021e 0xec01480270972))))))) (q (q (q (q (q (q (w 0x29f207bc11d0002 0xde07b873f006e 0xdec5608e9f0e79 0x1f8423080f7894e) (w 0x4ec0a58a370e7e 0x9c01b8a510dd2 0x41201bc0010076 0x117c00c810f9536)) (q (w 0x117c00c81b911b2 0xa401b811d0076 0xd840a441b98002 0xc6c4e282c91a96) (w 0x260400c8937020a 0x1ca20a4c41f0c0a 0xedc21f80cf0cf2 0x18740a487cf0836))) (q (q (w 0x26041228735176a 0xdc01381b9193a 0xa401d811d0002 0x106c1708c368293) (w 0x3a744cf810f105a 0xec013845f0f02 0xa408e82450032 0x43e0a48001006e)) (q (w 0x24dc0a4811d0769 0xa2c59a41b9821e 0x201c7268245893e 0x1d3213cc41f0f66) (w 0x39fc4fd42a5905a 0x9641528665050e 0x31ac0f482250762 0x107c32d88b304f2)))) (q (q (q (w 0x6e411984bb14a2 0xdc014803b004e 0x3a72087c10f0292 0x1ba407b41498f02) (w 0x118409d814914a2 0x43c3f08a370e7e 0x9c0008029006e 0x608e82b10076)) (q (w 0x1f62013c6d517fd 0x10b42244029891e 0x1f646938af0806f 0x1dac0068e028077) (w 0xc3c0e180c310a6 0x1ec43c9860312d6 0x1eac3d387b70f5a 0x2ed430e8a510d5e))) (q (q (w 0x1f746e087c281ef 0x3202087cbb50c3a 0x67c27e851d0f1e 0x6c0038ba9137a) (w 0x13200dc4a106f6 0x33e43b5850500b6 0x1efc0148acb141a 0x7c43ec868f1a4e)) (q (w 0x43c41d808f0036 0x2ed430e85490b6e 0x205200dc4b7045e 0x2834246805305f2) (w 0x12842f68bb50d36 0x1f6c01a87bc8053 0x2d0404f80a50052 0xea014c0010e6a))))) (q (q (q (q (w 0x1a9408780290d1e 0x12dc1178735176a 0x236c4b0801b0002 0x37541af401b8002) (w 0x6c3cc879b0f2a 0x236c352896101ee 0x425b822f176a 0xb0200dc5490b6e)) (q (w 0xaa014c001096e 0x19a4220402b8512 0xccc21680cf006b 0x1eb43c980c3000a) (w 0x11f201dc7a70f6e 0x1ddc0f089290566 0x34c06e89790ee2 0x474216805f11f6))) (q (q (w 0x3de20f88b30002 0x4743e18c5d006d 0xa401d803781ee 0x3de000801b175a) (w 0x17bc3ff822917dd 0x265400280170186 0x25e4220830d0666 0x17c06780dd01b2)) (q (w 0x2ed43428a73085a 0x12ac4a68502821f 0x43c3e187c1033e 0x27441ce807d0df2) (w 0x24a40b984e4821f 0x1fa43f38d0f0452 0x11ac4e8839d021e 0x294432d811d01ee)))) (q (q (q (w 0x107c4598bb50c3a 0x6c5d680290076 0x99445840f78002 0xa0c28e850304ae) (w 0x7ec2c085cf0b96 0xe742b78569040a 0x2ad401b846b13a2 0x3dc3ce87a30f3e)) (q (w 0xa403e86f90076 0x182c000801b175a 0xde5cb84328037 0x1f54282876b0099) (w 0xee4398a0d001e 0xc34026cc4d06e9 0x1bac02889610076 0x38450684ab11b6))) (q (q (w 0x43f187f90ffe 0xcd402640f78a92 0x1360028967023e 0x13402888590e6d) (w 0x3dc0618bb50c3a 0xa400d85b70002 0x164c1ba410f8e62 0x1bac4b0803b061a)) (q (w 0x2ad40e0805111b6 0x43c3cc8dd50f3e 0x408e873901ee 0xa400d85490b6e) (w 0x804517403b8e62 0x462087c41f0c0a 0x93c07b40898112 0xec014801b0b6e)))))) (q (q (q (q (q (w 0x337c3f440f78e62 0xa401d80f70d1e 0x24d43ea403b8e62 0x3b2422040f78ffe) (w 0x61a08cc0cf01a6 0x1b2c33d82cb057a 0xc42f785f506f2 0x49c052809f00a2)) (q (w 0xdc39a8119086a 0x10841ad8549061a 0x1f43618bb50c3a 0x1fe43ff84ab01ee) (w 0x2aa07bcbad0002 0xf84061800d04b2 0xddc02881290e5e 0x36460c893d112e))) (q (q (w 0x2ed430e80cf01ba 0x7e00f80c28233 0x330c08fc2590cd5 0x1d942358aa68293) (w 0x14140d1851d0292 0x14400f8ab50faa 0x46421a8127001e 0x18145da861d07c2)) (q (w 0x1a0416e4119883e 0x115c0cd814f057e 0x1a9c2fb8675073a 0x34c6ae8beb087e) (w 0x5262228421019e 0x2a942fb8b330a11 0x27c0a488b1050e 0x116c1298257014a)))) (q (q (q (w 0x1cd425081e7067e 0xd6c2a485b70232 0x2ed434d8a510d5e 0x111454241198e7a) (w 0xc3425081e706f6 0x294435780190232 0x446d8961049e 0xa4398803b01ee)) (q (w 0x67c3ea40f78036 0x1db201bc037061a 0x46606780d3107e 0xa1c19e86e30a5d) (w 0x31d46598d950faa 0xdc39a809f033e 0x25843f485490b6e 0x1874093843511b6))) (q (q (w 0x1be44b08119176a 0x7c43f4807d11b6 0x1cc401d8bad01ee 0x6e000801b0052) (w 0x47466684ed122d 0xa421682c48053 0x1efa014c01b0772 0x187408e802912e6)) (q (w 0x27c4114029976a 0xbc2f78266806f 0x14a43d1895b013a 0x206c0708a0d001e) (w 0x187420f811d0fc6 0x1c54355403b976a 0x16141868cb71c0a 0x20c4509838704a6))))) (q (q (q (q (w 0xdec19f8b8b16de 0xf2439a84a103ce 0x294438386af0186 0x3de1ad8bb50d4a) (w 0x316414282871b51 0x37543d086eb008a 0x2944374879d0f32 0xec07b824f0002)) (q (w 0xcec603403b8002 0x3c56b8e05013e 0x169c116824681ef 0x5a4141854d0a3a) (w 0xb2c476871b18b2 0x1b0c52886e917ce 0x1cd432a805100fa 0x2834439808f01ee))) (q (q (w 0x1a3c3f787e70fd6 0xa41ad803b0fb2 0x16dc0008bb50d4a 0xa639885010036) (w 0x2aa01dcb590e69 0x139406e80d904a2 0x345398d29085a 0x196c08e82330186)) (q (w 0x22cc5da861d14a2 0x38041f087c5083e 0x52600087c50076 0x1cc400d87430b0e) (w 0x68e25b862282e7 0x15441bd8455150d 0xac39f873b09b2 0x144c28d851d032a)))) (q (q (q (w 0x29443748173064e 0xa43a184b70e62 0x18aa0dcc0010036 0xe7418686950246) (w 0x1db42358ec30882 0x8b616980cf01a6 0x9960dc801b0e25 0xdec3b6846b150d)) (q (w 0x14740ca85510056 0x99419385130a36 0x1fac52884d90dd2 0x1d0c0dc87ad0fce) (w 0xa400d8001096e 0x400d85288053 0x1ffc08787a28373 0xc5c08f410f8fc6))) (q (q (w 0x21cc53d8a2f00a6 0x1e7c3ce87990382 0x336c20f8605023a 0xa40dc8ccf021e) (w 0x43c127801b0002 0x43e01481b9199e 0x1484142820506dd 0x316438d8a2f00a6)) (q (w 0x1f9c3f58a0d1936 0x1f643f487ad0fde 0x1b0c52886e9021e 0xa420f860500fa) (w 0x1fca087c0010036 0x4294411f9112 0x10ec18d89a08373 0x15ac2b78581073a)))))))) (q (q (q (q (q (q (q (w 0x72c255820108d6 0x1be43fc87ff0f46 0x70620f860500fa 0x30820e5c24f0f39) (w 0x5b43ea828500a6 0x333c6ff81c084cb 0x6c01481730372 0x1c6a0b9c10f0002)) (q (w 0x1ba462c819f04ca 0x49c180835b14a2 0x1f9c3f581191936 0x7c43f487ad0fde) (w 0x2584087842102e6 0x236c30e86c30df2 0x6c0148bb500fa 0x1aec3d5401b8002))) (q (q (w 0x43e35d880c8053 0x95c44541738fc6 0x94c2df8beb0e12 0x160c1aa8c410516) (w 0x1abc2a487f70fca 0x1f2a0dcca510e22 0x340dc8d1d0486 0x1c4470481730186)) (q (w 0x37043df41b994a2 0x2ed430e87d90f5a 0x1a9407084fe8383 0x5cc7168499176a) (w 0x40e08e090372 0x81c0e441738036 0x10b4067806b087e 0x3144ff832b14e6)))) (q (q (q (w 0x12dc11980c3000a 0x31041298647199e 0x1ee43d787a716c6 0x2944357811d0f6e) (w 0x400d807d0df2 0x2fb464b856c800b 0xe2c12d858b03f6 0x62421681e1019e)) (q (w 0x1abc40687c9093e 0x6e61198a510e22 0x127c2e0804f0b7d 0x1d142c183550516) (w 0x1abc2a4850113ee 0x36ea027ca510e22 0x17042df825708a6 0x706145849f04a6))) (q (q (w 0x6e402787cb0222 0x294438885490a02 0x29cc0d58bee809f 0x127c10082490946) (w 0x36ea088c80d0f46 0x6ae12985bf04ae 0x138c2c183550516 0x13c71681110a96)) (q (w 0x1c443578549000a 0x5cc563801b14a2 0x1600084b70a02 0x17042df82571b79) (w 0x160c145849f04a6 0x13e3d687ef0fe2 0x6c5288711000a 0x1592002c5490a02))))) (q (q (q (q (w 0x20343f1870d01c2 0x1edc406828b0c46 0x1aec0d187aa8223 0x7c27141738f72) (w 0x393c57580510e6a 0x2ed430e811d0fca 0x68c2c181c08347 0x5cc3118a510e22)) (q (w 0x428084b70222 0x6c5288711009e 0x1600285490a02 0x1762027c01b0e89) (w 0x1ecc3dc87af0b06 0x188c0d141118f6e 0x203440385e90f96 0x19943ef4173896e))) (q (q (w 0x19940a441a38e2e 0x122c25b80c30282 0x408881730346 0x336a0a4c01b000a) (w 0x6e62c181cb0bb2 0x3adc0a080190015 0x122c0a481b88283 0x6c000811102e6)) (q (w 0x6c0028309000a 0x16f42918388800b 0x1a2c6a78c410bb6 0x52632186450c8e) (w 0x1d40a488e1040d 0x1be412983250ad6 0x1f42a488710e0e 0x160c5da858f14a2)))) (q (q (q (w 0x1ee43d786030222 0x141a03ac7b70f62 0x5fa088c19b0a4a 0x3640fd814986de) (w 0x24d463a865901ba 0x236c4b081110ffe 0xa2c3fc87ff0956 0x6c0028075009e)) (q (w 0x114c0d541118002 0x294424f85ed0e22 0x361c63a41738516 0x95c2df81bb02e6) (w 0x294424f871104a6 0xa2c2a480c3001a 0x6ae192888c8337 0x94c12b8c250f3a))) (q (q (w 0x1c442298451049e 0x29442f681730e0e 0x4442c1819b0b06 0x1403a8549009e) (w 0x3552027c0010036 0x25dc113851f0d6a 0x1ba43fc87ff100a 0x1ff2088ca510e22)) (q (w 0x6ac3fa417389f6 0x11440dd81730746 0x94c2f685bf08a6 0x127c0c481110b06) (w 0x1c1c38887450516 0x403a804f14a2 0x2232027c0050036 0x6245658075879a)))))) (q (q (q (q (q (w 0x183c1298325184a 0x163c383871112c2 0x294446d828b093e 0x1fbc3f387f10b06) (w 0x13c0f887e90f5a 0x16000801b000a 0x97c2838daf0fa9 0x17f437287030b2a)) (q (w 0x1f437c8285050e 0x49c67487d48037 0x814130825f086a 0x17f40af87030b2a) (w 0x2ed430e8285050e 0x1caa027c07d0df2 0x1412c87290f9e 0x44639887430512))) (q (q (w 0x6cc017800f1639 0xac1f5896f1986 0x18145da861d0e56 0x95c1298087083e) (w 0x44412c8dfb02e7 0x4463a180050e62 0x32542ab81bd0681 0x136412982570566)) (q (w 0x1d0c2058eba8337 0x108c56b41ab800a 0x6e648b87df105a 0x1cec0dc84d90aad) (w 0x52c1bd84010e6a 0x1ca439581571656 0x294437482590566 0x7a43ad41c18512)))) (q (q (q (w 0x1cd40f481b88393 0x2cac0a5837b0802 0x9640e4817302ae 0x1cc40d581c1010e) (w 0x40888743000a 0x118401f40058e8a 0x1ebc2ec87b28297 0x199429541738b06)) (q (w 0x183c1a182530312 0x294438885bf0376 0x127c3a185830516 0x163c19280748357) (w 0x6ac28f87f50956 0x94c2df83430376 0x183c38387110312 0xa2c2c18a51093e))) (q (q (w 0x4088874302e6 0x7ec4584005800a 0x1d621a861f00da 0x1c6a088c8110ba1) (w 0x294437485010336 0x6ae49e837682e7 0x6e61428287142d 0xa5c091839d092d)) (q (w 0x94c22284e5087e 0x33c061800d03ce 0x187452886af0cb6 0x107c4598bb50d36) (w 0x53c1688388801b 0x346ff41bb9a5e 0x246c761876c801b 0x72622f8ace8383))))) (q (q (q (q (w 0x18e43958dfb0e71 0x7041ce83bd0e6a 0x33c0028001001a 0x365da869b01a6) (w 0x280c1ce868d0375 0x111419f8123087e 0x1cd425081e711e6 0x294435780cf025e)) (q (w 0x15245da869b0c3a 0x18e439a41bb8ff6 0x1d8421f8297073a 0x6ec3f887cf08c2) (w 0x374069800d0ef2 0x1cc43a18bb50d36 0x40028e77019e 0x29412984e4801b))) (q (q (w 0x4bc39a88f30246 0x2ed430e8a510cb6 0x1cc43a1841f1166 0x4be0028e77019e) (w 0x1c6c0f4819f0371 0x8b43df83270fd2 0x110406c87eb0fce 0x6e606780d30392)) (q (w 0x6e443581570e51 0x1cd431c80011caa 0x7041ce8005077a 0x2ed434d80cf01a6) (w 0x3473b8731025e 0x18ac09188d0801b 0x360068744825f 0xe0c1b481231171)))) (q (q (q (w 0x446141811082af 0x6e625a8a4f0d11 0x1540f681eb03ed 0x1b40a4405594be) (w 0x29c40298285050e 0x1f0c093819f18ea 0x10d4216861d0f82 0x44c5cd41bb976a)) (q (w 0x2aa20e4c1b90383 0x7de06185e512ce 0x219c37d830511fd 0x14c439c83931472) (w 0x7de028853103ee 0x1caa026c04d0185 0x1ca43e7819f0056 0x7dc02687390e7a))) (q (q (w 0x187404c812700a2 0x29445da84350d5e 0x47423181c90e6a 0xae00080051bfe) (w 0x10b4635819b0f81 0x1ba432d811d1a52 0x2dd4093804d94a2 0x40dd419b8a02)) (q (w 0x1d0c01580010336 0x187a0cdc00d0e62 0x15e40fa850d1016 0xb241ce859d0afa) (w 0xddc16582e3029e 0x11141bd8a311426 0x7c39a81e70bca 0x2ed434d8a510d5e))))))) (q (q (q (q (q (q (w 0x14400f41bb8186 0x7e5da861d024e 0x29c40c187750ff9 0x1cd45e5809f03ea) (w 0x1c0dd84b5003e 0x14421a82330186 0x66c5da861d024e 0x1439887430056)) (q (w 0x1f9a00fc00d0002 0x1eec1ba40c382e6 0x14439f80c30766 0xa1c12b89268187) (w 0x1fa438d8a71050a 0x44408f41738466 0x1c6c0f48285050e 0x1cfc0b983fd112a))) (q (q (w 0x294437482330186 0x30e047841f1166 0x446142828714cd 0x5ce38d828517d1) (w 0x30c39a809f0e7e 0x10d430e8127003e 0xac0028001176a 0x66c00687310e86)) (q (w 0x7e3a287431bfe 0xef4015c1070015 0x822061cbfb0032 0x36545388c750c8a) (w 0x31d20cdc7ff0307 0x66c39e8a710222 0x27c5da861d024e 0x12d40618735086a)))) (q (q (q (w 0x1bea088c2330632 0x15e4005859d12ce 0x44608884628377 0x49c280804d0e85) (w 0x187a026cbb50c3a 0x220459e81f5135e 0x22dc02684b50666 0xef44de8953008e)) (q (w 0xac21a808f16fa 0x26f403c8953008e 0x10d404783bd16fa 0x2ed430e812700a2) (w 0x1cec22e873e8057 0x1343a18733096a 0x2ed434d8a510e0e 0x136088802b0e6a))) (q (q (w 0x254c165839d029d 0x1a6c1938b1b128a 0x1e639a8051176a 0x1ff20a7c2330335) (w 0x1e40a781730306 0xac39a809f009a 0x2ed421a861d024e 0x1cc43a282330222)) (q (w 0x7c00680050002 0x230c19084b48057 0xfec1de807b17fe 0x1ddc39a875f08d6) (w 0x1e8c17680a7012e 0x7c6678dff011e 0x40158435000a 0x2244414404d801a))))) (q (q (q (q (w 0xef403d89bd096a 0x25c3bc87350ec2 0x1ee43d282ed014e 0xac21a808f009a) (w 0x7c00680050002 0x17942228cea801b 0x27c194401f83ce 0x10d4384861f0312)) (q (w 0x1b45bd402b893e 0x187c0f281e1009b 0x39dc119849f086a 0x1400687310516) (w 0x4461278dd480f3 0x53e03c8743085a 0xdec1d98d210f59 0xfec164831d06ea))) (q (q (w 0x1eac3c980970e9a 0x5ce0478be705be 0x964036802f0155 0xa2c127861f0e12) (w 0x3c0a78e2d02e6 0x44421a812700a2 0xf8403c8bb50c3a 0x4463a18005001a)) (q (w 0xe7a0a7c7cf0c11 0x2fcc2f7815f03da 0x1cd45ea8129014a 0x37c1298bb50c3a) (w 0xa5404340db81b6 0x53c48b80db03d6 0x294435787ab0736 0x4443a18e75056e)))) (q (q (q (w 0x74438440db801a 0x49c398828b093e 0x345da861d01b6 0x37e03c8cce81b7) (w 0x31d46ea80e11a19 0x3453680df0516 0xe7a03cc07901b6 0x14c6ca85ef17f2)) (q (w 0xce41b540db84a6 0xcb448240df9a9a 0x3aec3bb800b08ca 0x25f414b80b9018a) (w 0x33c1de84f716fa 0x48c05280de8173 0x1a143e48b4105a6 0xd206fc7f9176a))) (q (q (w 0x108428080df064e 0xd63f780d9019e 0xd406fc9351669 0x107c24f87350466) (w 0x16dc14580d30172 0x1f2419380de806b 0x1184220830d025e 0x8cc3fc8777006a)) (q (w 0x107c24f8735019e 0x16dc14580d30172 0x48c05284e4806b 0x16b41ce832e81bf) (w 0x14467084b51372 0x2ed434d85b7075a 0x94c343873301be 0x196c30e88b3006a)))))) (q (q (q (q (q (w 0x1cd45288bb5083e 0x406780d30172 0x1cc403c80050b6e 0x6cc20e4035801a) (w 0x9ac525821f0312 0x1854328865b0d5e 0xa2c092891f0c2e 0xc3402f88d68173)) (q (w 0x31bc57e82cb17fe 0x2df417989bd07ea 0x8cc1ad80b9011e 0x210205cc3bd023a) (w 0x210c44f84450b02 0x41c25a800b0a1e 0x2e43e480190186 0x12d205cc3bd0516))) (q (q (w 0x9ac0fa888117c6 0x9c3e440df8ca2 0x185c093811b00be 0xa2c05c87ef01be) (w 0x94c036869e804f 0x10d430f87090312 0xa2c1198027093e 0x9c0158734804f)) (q (w 0x8cc398828b006a 0x1e400680050002 0x1430587a2800b 0x49a002c0051bfe) (w 0x224c32e400d988a 0x49406786b2804f 0xd642f80048057 0x1cda000c0010e75)))) (q (q (q (w 0x192439a80010e4a 0x376a03cc733000a 0x2b5c222813b0482 0x39dc39b86490e6a) (w 0x1e601a800500f2 0x2e614c812d0b85 0x20c42dc82b91929 0xdec15c855681bf)) (q (w 0x136409d8475094e 0x474042873f0e8a 0x1d0c51b8a510dd2 0x41e00280350002) (w 0x94c16886e70c81 0x95c4f08a5b01fe 0x1c4406583a70e62 0x37c20f860514a2))) (q (q (w 0x294438386e90e6a 0x28dc083873f0c92 0x403c87431c36 0x34ba03cc737000a) (w 0x18ac186843b073a 0x1cd416982f70242 0x11845da869b0c92 0x47404280010e66)) (q (w 0x4ac03c8005006a 0x1408e8035010a 0x162998b0c8003 0xc1c6fe403594b2) (w 0x31f40ef80870506 0x1284379407990ce 0x3244164863703be 0xe2065c37b060e))))) (q (q (q (q (w 0x21dc5898b810462 0x21c14189371abe 0x277452c81df0a66 0x47403c80cb13c6) (w 0x76a01cc00109d2 0x56c62a80770c0e 0x329c0b38ddd080e 0xd341a881df031e)) (q (w 0xb1c31b8cf10a7a 0x30fc0b4811d161a 0x23dc0f740df8002 0x32c07fc9e313ba) (w 0x12e461f87d101be 0x25ea01cc0010072 0x32e2d4893707d2 0x12cc06fca4501c5))) (q (q (w 0x13a45a341078e82 0x46e2cd85b48223 0x46c41a80770195 0x77c67d89d702b6) (w 0x41c4ea82c713ba 0xac203bc4e90222 0x2a4c065c573048e 0x64c0c78d5f004a)) (q (w 0x1dc203811b02ce 0x4744f18af313ba 0x4088810709d2 0x1ce40888c46804b) (w 0x401c802506f6 0xe62508738804b 0x1e9a012c02516d6 0x16c22640779a86)))) (q (q (q (w 0x17bc16b899480b7 0x25ac0e188530dbe 0x1abc30e868512c2 0x2ed418788db0ed6) (w 0x1e9c30187b114a2 0x6c03a41218f5e 0x12ac3618961030a 0x1f043e1807d11b6)) (q (w 0x38421680010b5e 0x15242db822f0242 0x112c2b2401b896e 0x381c07087450516) (w 0x12d4428401b8036 0x8fc2f684450dda 0x33203ac7450b2e 0x1d414588930d62))) (q (q (w 0x4012801b0e62 0x142af401b8e6e 0x1d605e898e800b 0x367205ecb3b072d) (w 0x9440488255050e 0x196c203874f18d6 0x1f145288873141a 0x1282090c397017a)) (q (w 0x484000407780ee 0xb4424641218036 0x27c2fd866f16da 0x1bac2238031001e) (w 0x17b47028873141a 0x1a6c352807701c2 0x940908735176a 0x1a643ef41218036))))))))) (q (q (q (q (q (q (q (q (w 0x48600d81210f7a 0x292a095ca0b1619 0x1f2c013c28b004e 0x2cec3e281e90256) (w 0x17a4403412d8096 0x2c4c3a7412f8d76 0x2cec3e58a0b084a 0x1cd435d85ed088a)) (q (w 0x6c0008731025a 0x1344f0412d8242 0x7ac42486051032 0x25dc502871903da) (w 0x1f2c68e828b1c56 0x2d1a026c7c30f8a 0x1474141870509ae 0x1f14026889b170a))) (q (q (w 0xe5c119804b017a 0x214409787ca809b 0x4b425a804d0d76 0x48400d8001004a) (w 0x270a00dc7390e6e 0x924272404d81c2 0x1ef43cc805b00be 0x2ed430e8a510cb6)) (q (w 0x3824026841f1166 0x1cfa026c4b7045e 0x248a02dc04d0bd2 0x2741428287005e) (w 0x1e54125895d12b6 0x2834070800f00b6 0x16e20f860510e6 0x16c05ec3cf0941)))) (q (q (q (w 0x6c012804d19a2 0x16e11f8a2a809b 0x1114096c5311459 0x215435d85ed0f4a) (w 0x53e3e68a7e825f 0x1cd45da861d025e 0x1aec3e5405b80b6 0x56e2038734825f)) (q (w 0x21cc56980a70e9e 0x1cc402d87bd0f2a 0x134000801b004a 0x1e9402a880680b7) (w 0x21cc50686bb001e 0x12c0958055825e 0x16c05e807708ee 0x13600d8001009a))) (q (q (w 0xbda02dc23f1c0d 0x16c39a82d3014e 0x1e9c3c98bb50d36 0x15043e5405b8f5e) (w 0x134443986bb0f4a 0x16e02d84b50096 0x2ed430e88511739 0x16c05ec7350d76)) (q (w 0x101c3a9405b896a 0x53c39a412f849a 0x16c3de8799025e 0x12c268805480b7) (w 0x2f402d8077096a 0x13443f24055896a 0x12542c884450f9a 0x1e643ef87dd0b7a))))) (q (q (q (q (w 0x1dc02a83cf0f7a 0x13425a812100b6 0x6c01280010b5e 0x100c6d1401b8e72) (w 0x946b98440804b 0x1560bd8d08809b 0xb2c45b83ed0219 0xdec5c6405b9562)) (q (w 0xfb405ec0c70876 0x133c02d802509d2 0x59a012c4e90972 0x165c69d805b9766) (w 0x1ae4417410d97ee 0x4841bd80348243 0x33c02f81271092 0x17c0124035809a))) (q (q (w 0x12e43e84025806a 0xf7201ac4e900f2 0x17c4bc807983be 0x1cc400d8025006a) (w 0x2a3401e40258002 0x2c3445b8cf1068a 0x15443e403d8806 0xaea026c4e9009a)) (q (w 0x67c1f9812183be 0x12e43e18c3f02d2 0xa2c23d8e67009a 0x292a01ec03d0f96) (w 0x196c3e5804d80f2 0x9401e8a51006a 0x1cc4000801b023a 0x16cc29b8cb0804b)))) (q (q (q (w 0x317c0064035961a 0xf608e844508d6 0x248203cca790881 0x294432d805f12ea) (w 0x94398841f1166 0x2fac620412f885a 0x18e4038063014a 0x59c29b84111579)) (q (w 0xcb42208b170d5a 0x35cc604414f9642 0x53c50f8c2682e7 0x2c840b9800b065a) (w 0x22da01ac03500aa 0xfdc01a80558806 0xa0c38d40358f8a 0x1f1445b8a89119a))) (q (q (w 0x12e455884b9143e 0xd63e2803507ee 0x2a74596850d0539 0x174455c85a30bae) (w 0x1f2c23583370b9e 0x31ac141828b10fe 0x1f1401a8a510cb6 0x6c0008025025e)) (q (w 0x360406340258e62 0xef4586805f167a 0x4be02f8620806b 0x41de803505c9) (w 0x309c19080e2806b 0x53e2598a1f1442 0x2f451285711abd 0x13a4086805f0c26)))))) (q (q (q (q (q (w 0x53c0868b37029e 0x17c51a873e817b 0x9401a8001017a 0x29bc43e40358036) (w 0x250205ec3bd052e 0x12a431b8a8f03be 0x2cdc1458a930592 0x111473388a3017a)) (q (w 0x4343e5847b033e 0xfa205ec14f0f86 0x5ce222846b10fe 0x147459084d70e09) (w 0x2e1451681670506 0x2ecc0f481731852 0x16443e541738b2e 0x1f0c05e87c502e6))) (q (q (w 0x1cc4012814f006a 0x9600d80010b5e 0x252473681bf0fa5 0x23ec00640358cce) (w 0x154000400d823a 0x5c2a280aa80ab 0x110400bc30d132a 0x37406c81e503c2)) (q (w 0x29cc4bc8685019e 0xf8402a8bb5085a 0x15602f87310466 0x18ac3f981751251) (w 0x18bc3348441061a 0x36405281e50be6 0x25e445980cf01ba 0x1cd420f842d14e6)))) (q (q (q (w 0x8cc02f803500aa 0x1caa02ac731096e 0x8cc00b40ab95fa 0x2ac22080d901ba) (w 0x33c06981e503c2 0x10b453989790d0a 0xf84201805f176a 0x5e00d87310002)) (q (w 0x18aa055cc410ff5 0x2ac22280bd95ea 0x37450180d38bda 0x187402f842d019e) (w 0x1cd45288bb50d5e 0x6c3988055002e 0x11ac0064017804a 0x2542a2400d888a))) (q (q (w 0x7a40f281e10eb6 0x17c2168a7312f2 0x5c1cb8001080e 0x1ccc01280170076) (w 0xc3401e8440802f 0x49c24e80cf00c6 0x187452886af0bd2 0x32201dcbb50d0a)) (q (w 0x4745be89c1018a 0x1bf43a2403d877a 0x39fa002c37b000a 0x7d4135826f0516) (w 0x2a8c00284b50afe 0x194432d82e5077a 0x33c09386170c2a 0xef403a80c7007a))))) (q (q (q (q (w 0x2d1a002c73100be 0x344518b4909e6 0x19a405e400d9042 0x2fac069803b001a) (w 0x29cc35780cf014a 0x1439a8a51085a 0x94000805f0e62 0x16399801b002e)) (q (w 0x1c6c1418b8910fd 0x160028738801b 0x294432d804d0e89 0x160028390802f) (w 0x1f1200dc4a30ff5 0x1282012c7cb0cca 0xee4c183ad123a 0xd62015c8330055))) (q (q (w 0xac00f403d87f2 0x3264441401f864e 0xae56382c909d6 0x1565aa88391a69) (w 0x38a031c5810ad9 0x1aec3ef407593de 0x296203875a812b 0x2f65398d150479)) (q (w 0x3160fd828d0cb1 0x1b41108e91024d 0x29c463a84350c3a 0x111404040c7976a) (w 0x25c40288441073a 0x2a7a040cce1064e 0x32605380a3013a 0x237a069caab03f9)))) (q (q (q (w 0x17fc1d6823d00b2 0x266406940e380fa 0x321426e820303f2 0x1ebc0b88cb5047a) (w 0x1b0c2ff87b10f26 0x1644d940d380fa 0x375a0a7c02d02e2 0x1b6401981b30bf2)) (q (w 0x27405181230c76 0x4940a7812882e7 0x1e9a092c8490c96 0x53e3d787ab06da) (w 0x1cd439780a7141d 0x38243d641758c92 0x60e1d289cc82f7 0x245418d834d17fd))) (q (q (w 0x14c455989ba8313 0x2e20c7ca770e4e 0x23bc74d826d032a 0x9ba05cc7db0f5e) (w 0x18140fd82290852 0xcb45f2419b883e 0x2eea0dfc00901fa 0x159c34a41c39ba2)) (q (w 0x318c6a08a610152 0x14040b882d31bb2 0x1f4361841f0c96 0x7ae35d83ae8393) (w 0x15ba01ec4030079 0x356c00541ed895a 0x231c6cc8c0e83ef 0xe7468587d483f7))))))) (q (q (q (q (q (q (w 0x81e03e86f90ade 0x1d1439582910e6d 0x886699893e8413 0x412113c51d1661) (w 0x1cd2082c01919fe 0x38d425942298c92 0xbc4198422d8952 0x9a2118c9ff1862)) (q (w 0x4396423f92aa 0x90671c815e8003 0x20a2121cd411401 0x12c449f4247863a) (w 0x4ac551804a84a3 0x28c41a68a0a8097 0x35040548d3c84a7 0x97c12bc171047a))) (q (q (w 0x96e11982b084b3 0x1b64426802f17b1 0x95c6c742618f5e 0x8941308201050e) (w 0x22cc0f4871b0496 0x1f437c841f0c96 0x2c3439a873f04cb 0x16bc28084b713de)) (q (w 0x195a133c60b0b6e 0x165c38d82831712 0x232c1fc873f04d7 0xa0c56e8b8484df) (w 0x94c39f82798e36 0x99e305826704de 0x1cd2137c2331411 0x16bc126826f04ca)))) (q (q (q (w 0x2a42f7426f8b6e 0x101c39a828d9a82 0x365c631824d0eb6 0x3c43e28697047a) (w 0x8cc13787f50f66 0x9be20f864b1166 0x9e41418537190d 0x8843fa42918e36)) (q (w 0x12c39a82910443 0x99c13785190952 0x1f436185010466 0x10441bb42678c16) (w 0x2b042a9837b09ae 0x1440ca85150a3a 0x27bc0f486d9109a 0x9a40cb8d8e84df))) (q (q (w 0x9bc3d78201052f 0x140415a824b0492 0x22cc52886e90b6e 0x1f437c841f0c0a) (w 0x182c2d784b704ce 0x2c4c0f9426f8e7e 0xa760b884f48533 0x182c13782530531)) (q (w 0x203a137c2670c92 0x1eb43d38a1b044e 0x65c5af823c854b 0x92415282011a82) (w 0x213401781950496 0x7a425b81710db2 0x92c1248296854b 0xa943d78201056a))))) (q (q (q (q (w 0x16dc30585af0a02 0x90c3e242978452 0xa5c3d982a581e2 0x22cc52886e90466) (w 0x1a1420f86050c96 0x8a403e86f9176a 0x18214bc26f04ce 0xb64017811d1a82)) (q (w 0x1b6442688f10f4e 0x22cc0b88dd9127e 0x1f4361841f0c96 0x35dc51642b78452) (w 0x1f0450d81f30a3a 0x7a415b87e70926 0x14642548a510dd2 0x12a4110860b0466))) (q (q (w 0x8a413782970a32 0x8cc03e86c304ce 0x104c4e342218c16 0x92c124826084cf) (w 0x22cc3d981e90e36 0x9943a84261883e 0x104c3ad426f8b5e 0x16dc280826f049a)) (q (w 0x17ba137c60b0442 0x1b646a0823d001e 0x65c6c785f702e2 0x92c124849104d2) (w 0x80411481e9056a 0x1cc45cc82a5052f 0x8cc137813b0452 0x8842db85af0a02)))) (q (q (q (w 0x1be420f86050c96 0x264a137c60b00fa 0x9bc152c59715de 0x1e42110c60b0442) (w 0x1d82137c78b0cca 0x1994126826502b6 0xa2c43442bb8b5e 0xaec15fc807057b)) (q (w 0x182c28082610442 0x17840ca82268583 0x1e145e684a3139a 0x2e841d285bb01c2) (w 0x386100855b0452 0x7342f08445022d 0x33c28a821b0a3a 0xa2c2518721032a))) (q (q (w 0x8842ac82010ab6 0x201a08bc2c1096e 0x107c302864b052e 0x1dca0e6c07d0df2) (w 0x89e114808f0142 0x17bc35f83a903d9 0x5bc0f6c5fd0bee 0x8f4125824902e2)) (q (w 0x12440cb80cf044e 0x73414584a30e42 0x1be408b87310402 0x107c03e864b0c0a) (w 0x16bc28082c10452 0x261a08bc2210c16 0x264a162c7911ce6 0x1cda168c6491576)))))) (q (q (q (q (q (w 0xb14145872115f6 0x45c110873105a2 0x54c3c642c58c16 0x2a424885ee85a3) (w 0xb5e6cb823d1a82 0x1d32162c2c50581 0x8f216cc24d0826 0x1c8406782271a2e)) (q (w 0xb6410081cd0516 0x107c32582c1058a 0x182c2d78501022e 0x17a43e541178442) (w 0xb063f881cd900e 0x70e40381c30f95 0x1b64165805106f1 0x1b0c3fd8bbd127e))) (q (q (w 0x12a415e82c580fa 0x9841108623064e 0x7240ad42d98a02 0x9343fa87c50eb6) (w 0x88416c82c10cca 0x14043058261022e 0x1cd412382c48583 0x97c31482570962)) (q (w 0x92c6cb82490ec2 0x5c44c8824d0e36 0x14043fd8807177a 0x91e20f864b1166) (w 0x91c04ac6650129 0x294435781c2848f 0x112c29585e08387 0x7840f2824906aa)))) (q (q (q (w 0x199424f87c50fbe 0x98416082470386 0x14041848a510d5e 0x21a20e1c1170442) (w 0x95e1688247926e 0x1fec3e581c90ea1 0x70c1308257057a 0x182c110850104b6)) (q (w 0x95e66a81c3822e 0xb2c15c85c906f1 0x1cec03e86c3127e 0x70c31183270952) (w 0x264428e866c84c3 0x1e9c0b88a1b101e 0x1ba43d687af0f66 0x1a1420f88b314a2))) (q (q (w 0x8a413082c1976a 0x7243e542c58386 0x31c415b42d18ff6 0x14040b882b91b2e) (w 0x984162841f1166 0xbda15bc1170386 0x92c50082cd0142 0x286c24385570a4e)) (q (w 0x1fd43e081e90706 0xb1416882b70fce 0x45c11085af04c2 0x1ba435781c30452) (w 0x1a6c20f860514a2 0x942130c60b176a 0x365c03086290026 0xae442686d9033a))))) (q (q (q (q (w 0x22cc11481711a82 0x1f4361841f0c96 0x140439d8013823a 0x70c08b873106b6) (w 0x8a4160806184ae 0x72400942518386 0xb52009c2290a02 0x1f6c3e083830896)) (q (w 0x294435780130fea 0x1f9c0e487be856f 0x18412882d1056e 0x45c110825704c2) (w 0x1cea030c1c30452 0x99c110c7310026 0x182c03081c3022e 0x1aa4067808080c3))) (q (q (w 0x70e4f78b9a822f 0x5c40298d6f1b2d 0x1fec72787e510e6 0x1aec3c242518f22) (w 0x4243068d6f01d2 0x124411e85f700d6 0x7941248721129e 0x127c145817103c2)) (q (w 0x804311825104ea 0x192c42488b30e62 0x12dc0e1841f0c0a 0x188c014410980c2) (w 0x12dc0e187ad0f72 0x674072425180c2 0x1cd46a080a90bde 0x365c1268761080e)))) (q (q (q (w 0x1fec3f28171047a 0x80420f864b1166 0x1f6441e80e881cb 0x3a435d8c1481d3) (w 0x1ac2f780a90e6a 0x73c2fb823d0c1a 0x79412487210922 0x127c14584a303c2)) (q (w 0x944100862301ca 0x12dc0e18109023a 0x181432580610466 0x962084c60b083e) (w 0x21c42682250496 0x94620f864b1166 0x1840898b9b0e89 0x135c254829c84af))) (q (q (w 0x103451485b50eae 0x127c0ef80d50b32 0x44c3988257049a 0x182c03082330212) (w 0x1d3404d86008213 0x3842ac409b8e6a 0x60c3d540e1896e 0xa620c1c7ad0f72)) (q (w 0x182c03081090226 0x95e08989928213 0x42630580610212 0x8f212cc49f0f2d) (w 0x3102130cd97051a 0x9d66a080a90bf6 0x15c1bf84271a5d 0x18ac1aa836500ba)))))))) (q (q (q (q (w 0x1ebc3d387b905a6 0x1a6c3428a510d5e 0x6a46cb405d976a 0x1fec0b8862b1a82) (w 0x390c11e428d8f96 0x6740e78bf91a82 0xa34251849f0492 0x107c32588b30402)) (q (w 0xa7402e87ac853b 0x1cd40df89ff061a 0x4243058ac7161a 0x96c03084b7006a) (w 0x184435d80e880bb 0x1c845fc823d00d6 0x127c124819d039e 0x80407284a30516))) (q (q (w 0x47420f864b0e62 0x38e4054873480d7 0x9243908bf9080e 0xa2c24f823d0eaa) (w 0x1f6461c8201049a 0x17403587ad0fe2 0x107c325823304b6 0x18425b80350c16)) (q (w 0x28040b88d4080bb 0x1814325891111e2 0x3452035c229083e 0x8f424d81d506ce) (w 0x33c28e82270bc2 0xa2c0ca87210a2a 0x27fc186828d0946 0x1cc4100806b037e)))) (q (q (q (w 0x107c32588b30466 0x8a43248bb50d0a 0x18408484b7006a 0x39c56b406b80ba) (w 0x112c18880a90142 0x1eac3dc8183029e 0x90448940e78f4e 0x8f4125824902de)) (q (w 0x65c39080cf044e 0x80407284a30516 0x51c03580e101ce 0x107c3258233029a) (w 0x1741148bb50d36 0x18408484b7006a 0x30e4121406b8c16 0x8a403587ad0f7e))) (w 0x1814325823300ba 0x2ec109083e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522142),(1,17531416866987303042629638),(2,1008919578711162911),(6,626472923111245460618579763232),(9,71030258480441889980342305),(10,175657979733983239),(11,76171514199764856870494240),(12,14698537099),(13,9298194897142962077738),(14,136903090692231),(15,4766908537161725260207902129643542),(16,127008760782983),(17,1058472920454586482),(18,9298239990315115569184),(19,309519467786282295960818417695),(20,8043618154394042187808),(21,596758131850869347945742254194),(26,1139543212648317114),(27,156547503022194906266844678020992598204422),(28,15033040928),(29,69823103471670753166090262),(30,1121523315238363278),(31,1058466873409659014),(32,96723363439837994205577246),(33,75264266383184937218597068),(34,1117024661197520928),(37,9335174026811294728306),(38,6490995070212859009376104816795680),(39,20605468108577185647608628124340977695),(42,9187564045425673199823),(45,1121530463137464492),(46,8671005665715569975351),(48,1080993118621745207),(49,134697892593714),(50,8523364152535822884978),(58,9335110974218226491506),(59,8855364999164914516000),(60,76171182131347190535766170),(61,8338914727845095194738),(62,420),(63,1072090530620873365907048841248),(64,4766908537162942745316768503562271),(66,10604478497),(67,4026925088),(68,66498779238543056822280332),(69,8707921659766699933834),(70,508963939007725600),(73,9150287688078612226075),(74,8855419008825338322976),(77,41875225666782609493293474889108742176),(82,1121528263039909912),(85,1010265466827191288830571962400),(87,8486470661086244921458),(90,9298240000211928178720),(92,517286693199902678962199380812900195942492),(93,1139531115805270173),(94,6288116491816483679071803713773590),(95,8523413693780991590534),(96,83566574952471),(97,8338914727846504489074),(98,563013182521040949),(99,34458333727990772299718682),(100,23576710133417695275835402),(101,74055082110966301847634034),(102,1585335794821455904),(105,4746653355894327899029282692218902),(106,9187564032779678744752),(107,139104395567159),(109,37783396119155231135227910),(111,8892389116449197031538),(113,2332742040212665789989130447609878),(114,623997043918586796017883504695),(116,46859830650949141874880985027179593738),(117,27202970889757340920266758),(118,1080987066341130273),(120,1080990366620844071),(122,136355548889143),(123,470969905621178990970224987483604441554959),(125,1040449725315334286),(127,1121528813870252199),(128,986399381619105906),(129,1657454962584191024),(130,616562149759026494353374953628),(131,1121528814138876018),(132,1058472370162319415),(133,391843406298734606),(134,9335174030110903459954),(135,9298275971834409869344),(136,1139547611097522290),(137,1085496716705767610),(138,16980254908),(139,5801351044659167882822575827714079),(140,4126130632636845968780883073984488857063907355),(141,136904768397426),(143,6125867125758188055375005291511852),(144,1121528813870309425),(146,1072090532207288853195393327126),(147,1288047087694594062),(148,1288047087694561294),(149,9335174026811630346354),(150,9335174030111171903602),(151,66196436765371994835517471),(152,1360215734286155790),(153,71032915284526946693070962),(154,1058472921126355058),(158,11437499269896189689875),(160,9298240006267967594703),(161,132501754617887),(162,4169401059855831392281),(164,2170472861072396022579906656485386),(165,8670983144970063683718),(170,1085491219952558233),(171,279803768539710888565767659547),(172,5111721883150107646282532538023966),(173,16711360598),(174,111234457600773039487164461),(175,222104838832168),(177,6490997545790706143305672766152736),(185,32040334510305874335195159),(186,7600878300364150136858),(188,8855477611153751400601),(189,9298167939325395157024),(190,43433930784799),(191,32340942624702301068320786),(194,196819494387753),(195,891425031574052344718489616454),(196,8523382168583600185458),(199,1139543212648259791),(201,127006882013353),(205,34760565327021164353462314),(209,8855419008822787964959),(212,213860313350159),(213,1085484072321990798),(215,4612194984015327363104),(220,5132063720829772909830683879923826),(221,2821381867769768285201828621824797949308256370),(223,8670956120620299018355),(224,1139543212648161466),(225,1139543212648317135),(226,139103053217825),(228,71028598223926865468809271),(229,126456051998822),(230,9298239990318202888224),(241,1819516375354712104),(243,193520556802080),(245,37783138157502965400256544),(246,503637012845616318142613956946020192567302),(248,8634112177563386011744),(249,15033630753),(251,8670956117324985417866),(253,76473745587089785239273586),(254,37480943641132247355310118),(259,66194370739048437453832234),(260,940939013525975979599879561275),(261,71946777681972486200700469567958466566),(262,1040445322906222615),(263,1139534963089514610),(264,3579078221299406077977),(265,100617327632498),(266,1017931725836279922),(268,465521978768795551508016021619),(269,9298240006267967348906),(272,71032878242390319923912737),(275,130872086731485829698691095),(276,704545),(278,916146661986501892092209881143),(279,9335137998015014060238),(280,39050758172415139412712453092930568326),(287,777444480735463047443096158214),(290,130870832172744832287326240),(291,1135039059976224800),(296,3800421124791033266208),(297,626472924181679089984504176754),(299,9187564045425270448314),(300,9297843592732258730016),(301,12483543095),(304,767614101466315886383549693962),(306,38219077714048012317306156213068029984),(307,136904298446881),(309,626472923775796676061612089376),(311,9298239963925561212958),(314,3925353125847526679901291024209511546639015946),(315,76170591488721168286089246),(316,76473745533056480751525920),(327,71032915243979706371031154),(328,76473745627637570484445216),(331,503670081529677506407584347698820245020705),(332,136904231714849),(334,5111736734802215074905370086793248),(338,1139547610694819954),(340,14943150779228091572246),(349,41875732756724796627552593963787935776),(350,131949784424480),(351,1135039055009374240),(359,1585320401323032608),(360,5111749121459520320472487589011511),(363,6369444229648090833511619439771686),(372,8670956116774759932038),(373,1044962122311057585),(375,1080966175754780784),(378,126458200121478),(379,188022327394326),(383,1540278906820018198),(385,136904701452454),(388,9298240000217968279584),(394,93695994163116321102151711),(399,4169450606049607680042),(407,188022327492630),(411,1139547609620979900),(421,8523413693780991590568),(427,963870386419859479),(439,3800263490556664102922),(446,871547570167794833951163744288),(448,9298240005718076661856),(456,12483739679),(458,69520835506141546326319119),(460,123159329751244),(470,17594266599438),(477,117112149532786),(478,120410953375858),(479,4169234409074412748826),(480,118211661160562),(481,120410684416114),(483,963886882650996851),(485,8634071641874446803142),(490,8523409193480704614602),(491,8080637727935046090783),(495,626472924144758580236770279538),(498,1771058585456223633422),(499,68722698223645),(500,436899745416740896),(503,1728663),(504,1040449725315358862),(520,1139547610493321415),(522,9335174026811562729586),(524,136354475983000),(527,432),(533,1657439569421631536),(534,43432857034778),(535,424),(536,32438948806682),(538,17594266632214),(539,128657693171867),(540,1053958324973297819),(542,981853442203189279),(551,911200342659676513351532027983),(557,8080110801279542091798),(566,9335174025712856998109),(567,1121528813467205789),(569,284742833684348255816680292358),(573,616566985867709923647262515232),(575,100066162319390),(576,4169450602750603288608),(578,8670987648570161209459),(580,34760380886610822994444320),(584,1414163272303001611),(591,68723436552224),(592,6510215200),(593,68723436568618),(601,129208120270962),(603,15436898419),(604,15705333875),(606,1072090532354871815184824279072),(608,7261726632732959085979889155498082),(611,891425031574052344718489354278),(613,76473745650138530486337650),(624,8670987641972487307402),(641,517973337956999210),(652,9335174026812032729202),(666,9187564045425672847533),(669,8670987640872774353051),(673,9335174029561348718773),(679,1058466322847948881),(681,1657386792527921200),(682,34758831188952051725107226),(686,16107675680),(689,517946396431958049),(691,886458763679773548575596142614),(698,1121528813467689120),(699,68725986689053),(701,134155586650226),(702,134154512908402),(703,124258908258418),(708,309520375144662246738926862376),(710,517972787932479526),(711,63779392733266),(714,921139219441970303187357696050),(715,139104933027954),(716,136905641074802),(724,1135030266030686301),(725,1135041810500321395),(734,53332488618016),(735,1711436585663037500),(736,1711436585662906428),(738,9335043406478376927403),(739,8338914710249687531634),(747,1067473522573025395),(750,4169450602749730717728),(751,563013732344275036),(753,8707921659766498492554),(755,62129386946608),(757,15200626076826045120544),(758,6510313504),(759,213856219643910),(760,8486466158039661658246),(761,216055242899462),(763,213308745809960),(765,224851335921670),(766,224853617901608),(767,3449143),(769,8634112156672665083962),(770,3547451),(773,2031671),(774,3186971),(778,3383583),(782,3514655),(785,1058470171944542394),(786,220455571390504),(793,3186987),(795,1121528813870227632),(797,56628540162062),(799,4169432579003291844622),(804,1761313),(805,3547447),(806,8633787858466026315806),(807,3383611),(808,3416379),(809,175925887369248),(812,58827899101234),(817,3547457),(818,68727060520992),(820,14831853600),(827,515045622238861879591110434838),(832,517972787932512298),(833,65893319875754501448589363),(839,8265123232001669980187),(841,2332739578539458082276755456507936),(843,8855274924974552252467),(844,62127708831775),(845,3514711),(848,136351656951838),(849,3221569574),(850,3514715),(852,10551929453568162258970),(857,66196141802114400741752854),(858,13577312604388663763017),(859,1121514515318685720),(861,68725987041312),(864,2941249),(865,3449191),(866,3481959),(873,3383659),(875,1288072926217846806),(876,56628540211214),(877,31133049948876931300982798),(880,8892389116448727548018),(887,1139531115805499549),(888,1139539913039519931),(890,3383667),(891,3416435),(892,3449203),(895,61484056214735868180431193447038640172),(898,508966138500579360),(900,32989308600346),(901,1855545175393820704),(907,562999985160060959),(909,7583793184),(910,76171514199766513923932342),(911,126457998794886),(912,517946946456313882),(913,1139543211641364653),(914,517970588104056911),(928,1121525515335147634),(942,8855491060922825105507),(960,9335106467318923386994),(971,138548666662967),(986,1589797058888589326),(995,4612194978516896579613),(999,132506251927705),(1000,9187564043226314358990),(1001,1139543212648005808),(1002,58830449360938),(1014,70730646958599258543751206),(1028,1585329197751590944),(1035,1549697656571709014030),(1038,94018848546950),(1039,2941215),(1041,156547503022194906266844678020992598163462),(1042,1058473471284658290),(1043,139102986346675),(1044,14430077081),(1051,1585335794820972573),(1052,9187564045424532250829),(1060,3547423),(1061,37480722275684918531293224),(1062,1360143716006101034),(1064,9335174021863693795442),(1068,10551947470165694996494),(1069,1139547608681250930),(1070,1360145915297792014),(1072,842271545871089778),(1073,139104596893867),(1075,1139543212648366288),(1078,1139547609016713330),(1079,571990864304198780211976994847),(1080,3514721),(1082,1288072926284996630),(1084,9335137993614417010803),(1088,1017933926738837618),(1089,8671014676762847412338),(1098,139103322218696),(1100,3481903),(1102,986406529451647123),(1104,12175256457150223441930),(1107,8855256894083166822423),(1108,3449175),(1109,157785757630486),(1110,9187564042676491477199),(1111,76473192207307015183794383),(1113,3547439),(1115,139103053766856),(1117,3416445),(1119,136354475720800),(1121,968390482211733654),(1122,1139547609352339570),(1123,1139547610090455154),(1124,1085496717511106767),(1125,9335110967620418527346),(1127,3416411),(1129,157783609909262),(1133,416),(1134,936862535235387526),(1138,11585690271164783878194),(1139,26297162157928485549760526),(1140,1035930179346415677),(1141,1058466873409265803),(1144,1008919576832491553),(1146,1053962165612404779),(1148,503638508511097502809358146676074482122792),(1150,16174882992),(1152,3481969),(1153,124259109585010),(1155,129206173802669),(1156,1135039063399211180),(1157,936862531476611143),(1161,1035947773277192231),(1162,8523382168583667310797),(1163,8855419042361449373723),(1169,1918659564040838266886),(1170,3947837442596651810822),(1172,1360145915297710094),(1173,136355146186807),(1176,69953138594112420575669741950050074664),(1177,16644243511),(1179,138550948626493),(1180,164380478373928),(1182,132505379938511),(1183,1612345298024710199),(1187,8671005666816961405067),(1188,1139543212648317098),(1189,113808983597131),(1191,65892287042749350055206967),(1192,1121523315976560841),(1193,1139531116342493384),(1195,3481963),(1196,139104060407989),(1197,517946396431958042),(1200,3416427),(1201,75264672184530761503932530),(1204,4169401053255070638102),(1206,111834161457776018038775858),(1208,1058466323049865370),(1210,1966129),(1212,265738768441663502),(1215,1657393389933256784),(1216,123709890977992),(1218,1810641),(1220,8855446074959296921658),(1224,166033839439910),(1225,16711950540),(1227,1121513419297931378),(1231,9335133493865563725938),(1233,123709286916303),(1236,123708950954017),(1237,963857191877664907),(1242,3579028655864109285390),(1244,1017933926604423282),(1248,120410617782426),(1251,10604445729),(1252,20267221033),(1253,1950085029078229006),(1255,558506282278354993),(1257,9335174018562608398450),(1261,13356005721448725102666),(1262,1121528813870252208),(1263,1121528813870309583),(1265,1121528813870252205),(1266,1040449725517127830),(1270,1139539913509396685),(1271,1139539913509298381),(1273,3210048751038095417370),(1274,1085494518957400233),(1278,2029340028483095576582),(1279,1058470170803519626),(1283,981902925864427635),(1285,9335174026811630264434),(1288,1058459725509836934),(1289,114363102478471),(1290,968389382498762887),(1291,2089234281818564469141735863443474),(1292,8486466158589753508040),(1293,1657386792527863887),(1294,224858516987944),(1295,1121523315976364201),(1296,1121520564311597170),(1297,71032952232058840738758770),(1300,9187577556224219463794),(1302,1139547610761887858),(1305,1121511768218574962),(1306,62124554706958),(1309,1139539913509404845),(1311,1058466873409683661),(1312,129206643695786),(1313,36272091640008665385730100),(1314,1085496717980836020),(1315,76171477279255118197964914),(1317,1441220604195110944),(1318,8707921672962785788108),(1319,1139534964968824946),(1320,413),(1321,563008781253271600),(1322,1139544861982859464),(1324,1121528814205984976),(1326,9003029041347177382002),(1328,4206335084793312657414),(1329,8276094731445308140653526317793302),(1330,409845160357314579),(1334,136355146809450),(1336,58827831918618),(1337,43432857034774),(1341,517972787932028935),(1348,76473745650166570851860680),(1349,120960977616923),(1352,9335174027361318961352),(1354,118211594018951),(1355,9187564045975429071030),(1356,127248593081348227099713558),(1360,139103053611165),(1361,1139547609620996210),(1365,4612203994514123972650),(1367,10994750418568285085706),(1370,8634112154473641828406),(1372,8117553798412569755763),(1375,747746613587538378143910199338),(1376,202317723697232),(1379,1085496717980950733),(1382,198465338834984),(1384,9187564043226247192749),(1386,76473450479741743759220851),(1389,127008761258150),(1390,9335174019114646208626),(1391,15168348274),(1393,4868347819559981494851483379941398),(1394,990912325082046578),(1395,12987503185538090393632),(1396,1121520564580032626),(1398,1139543212648169641),(1400,12765664862997775466522),(1403,9335038901779036323954),(1404,139100906021032),(1407,16712007797),(1409,1044962122311057576),(1410,1139544862318362829),(1411,1058466323184050376),(1412,12618090908207934595091),(1413,1085496717980852429),(1414,16711868620),(1415,1139543211507310793),(1416,1044962122311319758),(1417,16711778457),(1419,1139539913106604205),(1420,8671010163818982113394),(1421,1058466322848489614),(1423,1099002568590942322),(1424,139104932921525),(1425,1139547609687875765),(1426,9150638968851158327395),(1427,1612416766616059942),(1428,5839142934),(1431,11879669928),(1435,1135039612953878729),(1436,1139539913509134509),(1438,130306826453197),(1439,1008908581581832225),(1441,1121520566727778418),(1442,1121528814138876129),(1443,139104932921458),(1444,76473745654662473360932978),(1446,195166803951656),(1448,1044962122311327951),(1449,1035945575999725770),(1451,8302021239149329752179),(1454,1139547611365736648),(1456,16175046832),(1458,986399382491603098),(1459,13651153627726985224245),(1460,76170591758938245439946782),(1461,131956429406289),(1468,10551929453568162258958),(1470,986406526230118514),(1471,1080977170736357468),(1473,1612416773058781282),(1474,1139547609687883890),(1475,14832722120),(1476,1139547607540146290),(1478,9298244509318241714379),(1480,1058460275534569670),(1481,995415378242396298),(1482,76171514199766512648708300),(1485,139104396075212),(1488,1008926173902356513),(1489,11142914413086481104910),(1495,100067437764751),(1496,1067469673812541582),(1497,136905574113449),(1498,428),(1502,138554572242993),(1503,9335174030110165229682),(1504,139104597410001),(1505,139104932864221),(1506,1139547610023592096),(1507,131955220398129),(1508,132506722214088),(1509,8338910223695174844530),(1511,9335174030110165172429),(1512,9335174026812368273522),(1513,1540278906819895327),(1520,4243233078744013463607),(1527,26038665265),(1528,4611951757196500664346),(1529,1824007878944710662),(1530,911160140858078926697694363692),(1531,1121528813870030962),(1532,27112407089),(1536,76473745587107379573063794),(1537,119861130453138),(1538,623994324019996184319509495980),(1541,12987642858157554401312),(1542,1139531665762771132),(1543,1139547610090717298),(1545,9187564043225508741272),(1549,113813212414094),(1551,9335038907277064642675),(1553,1139531116543623282),(1555,1058470170803470504),(1556,1139547609687761010),(1560,1040455772025569414),(1562,2176950014819271065606),(1564,1035951071812124711),(1565,1040455773166624934),(1574,14026547232),(1575,136905573957836),(1576,129207784546474),(1577,10603847695),(1578,13825720335),(1579,9187537018878160076914),(1581,1058469622188712090),(1584,32340684329751772506767375),(1585,463914196288331787),(1588,1657386792527921249),(1589,175929444237344),(1590,164378196393990),(1594,58827899101210),(1595,1135043460707532914),(1596,9335174019114981834866),(1599,8523413693781327339702),(1601,8855364983771751915550),(1603,1139547610761625714),(1604,11142315362309506523184),(1607,1139544861982433437),(1608,123159598211278),(1609,896339319089276680710371368990),(1614,9298244509318174744777),(1615,1121528814205984944),(1616,8043465012764586795031),(1617,1139547610761617589),(1621,990912328639144093),(1622,1139544860908757149),(1623,1121516168144322706),(1625,1630362445917470779),(1626,886435798775119776134854410298),(1630,981870487184031777),(1631,1085496718316396658),(1634,1121524415823773900),(1636,990463861641951598581708652594),(1639,136351925583930),(1641,1085491219281461263),(1642,15033679905),(1643,1139539913106628796),(1644,8855364996965891448886),(1645,136355549462640),(1646,927841589400092687),(1647,517972784979566618),(1648,1058466322848104590),(1651,9335110967620351402099),(1654,1062978719843827884),(1655,990912328907702387),(1657,9298240006267967209642),(1660,13355924648408021327914),(1662,63228026216470),(1664,8670960626971792859293),(1665,1058466323049701515),(1671,1008919576832638991),(1672,8486430102296889712670),(1676,15436529703),(1679,9187564043226314096813),(1682,4612212999513684181024),(1684,1080977170870697999),(1689,8855473096552094556231),(1690,129207314800844),(1691,1117019163639873575),(1694,747734221765796387574675292166),(1695,8486322015906839584791),(1696,11437373171306787553299),(1698,2914801757321091604502),(1701,1117027412125221016),(1704,91284894117785883143143462),(1708,9335174024610526486642),(1710,1751932692720738310),(1711,136905574195431),(1713,41875732783973988844894913459260096719),(1714,1139539912234213546),(1716,1085496717511073962),(1719,1751930493697449994),(1724,1121520566324584562),(1725,1121528813467697312),(1730,767614100285683726121861111835),(1733,1121520016233332893),(1734,9335174032310597722319),(1735,61479310120983581885907971940762877992),(1736,61479310120983581885907973590030319656),(1738,222653185146895),(1739,1747562685635420198),(1743,1139547610829119713),(1744,1013430325232271517),(1745,1121528813870358728),(1746,1414189110893436978),(1753,4125806661722910735585412702219999988033052682),(1754,69520835506102512187211790),(1755,1010267275345448851108805279782),(1756,7261399777570449922909246547361830),(1761,234214120738668559),(1763,4868347819558284349343113641451546),(1765,27504981055796855435386886),(1766,119856968712247),(1772,13208332681419566997559),(1774,1121528813870096557),(1778,9187577550176570228888),(1779,16644489368),(1782,10551929466762301792281),(1785,8855256872091256086551),(1786,8707921672962383143112),(1792,2031798),(1794,104576326557677776622018591),(1796,9298140900129472200736),(1814,136353267761230),(1815,1139540462795194525),(1818,111829881506892948957519927),(1820,1824007880823758854),(1821,936862535504150543),(1823,13208386729564038815799),(1830,1080992565912535083),(1836,76473745668175471400419480),(1837,1080947480969617441),(1842,9298275991627162722397),(1849,9298140900131283918875),(1854,9150666051479267893455),(1855,1135035761441079339),(1866,1040455771018895529),(1869,8486484144393913065499),(1875,128650578813027),(1884,986399382491603083),(1889,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd458681371381 0xef4254893f0596 0xac403e86c300f6 0x101c3ab406b8466) (w 0x1d12035c06b049a 0x1aec39b404b8096 0x42402e806b0096 0x7aa025c7390c16)) (q (w 0x1ebc3d387b905a6 0x2ac3f3406b8f5a 0x78439981c90bfa 0xb4424f824b0492) (w 0x42452886af00d6 0x12e025873500ba 0xa0c04381df16c1 0x12c2988a2d190e))) (q (q (w 0x12e02e860b00c2 0x1ae3d78dd90f4d 0x17415882210095 0x6fc4ff404b8466) (w 0x1cd414e830d04b6 0x18401a804b07fe 0x182c0848731096e 0x12440e7826080bb)) (q (w 0x394145849f0946 0x8041ff873500ba 0x22cc32586050e62 0x182c25b8035083e) (w 0x4b201ac04b00c2 0x72439d405d9786 0x1cc41ff87350e66 0x12c084860b006a)))) (q (q (q (w 0x1e9c39287aa806b 0x5c411e40ab8f5e 0x192c4a78e9b044e 0x1c840678201083e) (w 0x2ac072828b08de 0x8a408484b7045e 0x12c01a813b0aea 0x28a2055c60b00c2)) (q (w 0x1ee425485c10b02 0x17449b822900d6 0x29443888d7b088a 0x8cc237807d0d86) (w 0x12c03080350276 0x1ae30581090156 0x1ac16880130171 0x2ed438886050d4a))) (q (q (w 0x2142228a51083e 0x2ac02e846f1af6 0xd409d82290aea 0x182c03081090096) (w 0xd61ea803e8027 0x92c12482871261 0x2d92025c71b00fa 0x5bc11e405d81de)) (q (w 0x65c0f640618152 0xb2c618406b8922 0x2ae04780b105ee 0x2c6143884b17e9) (w 0x2e63f1810f0fdd 0x2c32070c3211631 0x2c3430540e593de 0x42623c8cac81cf))))) (q (q (q (q (w 0xa8c58985370b99 0x23ac045410f8b46 0x14dc23383210ba2 0x2c4c126875a8117) (w 0x8cc58184d718d2 0x2c42096ca510dd2 0x1474096413789e2 0x4dc58184ef1522)) (q (w 0x4c30582330c46 0x1d6c2278958825b 0x9342228e590e9e 0x34d452885ed0dd2) (w 0x39c0b385a31626 0x536305825b0116 0x182c1268b130e99 0x80457f856a829f))) (q (q (w 0x1f437c814f0307 0x65e009860b09e2 0x2a442b584ef15fd 0x5340a785390402) (w 0x12a403e81970df2 0x96c04580e7025a 0x2c32073c60b0026 0xd1c51d412d8a6e)) (q (w 0x4b46768513149a 0x7a42a9412d81ca 0x2c4c4538cfc829b 0x2c0c26b814d0fbe) (w 0x65e52886e90466 0x13c40cec411099d 0x6fc28e8196837f 0x182c0cbcced0a6e)))) (q (q (q (w 0x218a0e4c7350026 0x14541a384ef16ba 0x14e451d8c271606 0x7240e7c16502c2) (w 0x182c0098233025a 0x19a42e5412d81ce 0x7262d18b0d0a6e 0x182c12684070e99)) (q (w 0x173455082a683d7 0x8042b585810b96 0x2c34161853703d6 0x182c03e86f90392) (w 0x2e1c48341c98952 0x15ac2c085cb0b9a 0x2c340f582c30402 0x1f40e486f90a72))) (q (q (w 0x37320e4c4a90c16 0x1cd40a7822d1626 0x39c09680130392 0x53e305807d0df2) (w 0x163a0f5c66912b1 0x60c3d583a515fe 0x14dc0f5816709e2 0x12a403e86f9029e)) (q (w 0x182c00981c90e6a 0x36420a7c0e7025a 0x12ec28082010496 0x1eac38584888307) (w 0x1f437c81830f66 0x16bc00984bb14a2 0x6c439a85b70c16 0x39c09681c9029e)))))) (q (q (q (q (q (w 0x1fac100804a81cf 0x12ec28080e70f5a 0x182c00985b70b5e 0x219c1bd80388097) (w 0x4c305804b09d2 0x396c08781668073 0x28ec28e8c6901da 0x294445b8a910dd2)) (q (w 0x6fc58184d709de 0x8a2025c649090a 0x73c3058013032e 0x4c30582330096) (w 0xa64305404b8072 0x39e01c864919ce 0x4c59f822d1979 0x42414c40ed8452))) (q (q (w 0x1a0c2c741098b46 0x43e03e86f90ad6 0x2ecc0b38539191d 0x3b4084810f0b02) (w 0x12a403e86f901ce 0x8a4009860b0096 0x121414c404b8072 0x1245c940ed8c92)) (q (w 0x31444f7851312b2 0x6fa024c2990a6e 0x2c4a084c13713de 0x59c51d81c5068e) (w 0x3b40248109184e 0xe432480130c16 0x8b437b88da8093 0x1eb402480e70fb2)))) (q (q (q (w 0xe411480130096 0x2c4c045810e8093 0x16046c687d10952 0x219c5e08cd503e6) (w 0x8a402484e90a62 0x4c30580390c92 0x264c29b8cec8073 0x28ec2368b028093)) (q (w 0x2562024c04902c2 0x3bc153404b9b3e 0x264c62d8cd704b6 0x182c01c845f0096) (w 0x2c5c19089928097 0x182c01c845f0096 0x182c4c980388097 0x182c1ff80388117))) (q (q (w 0x12a4087873481cf 0x14dc2e585810096 0x182c024808b08e2 0x39c01c82330026) (w 0x1262a38cec8073 0x2c343e8404b8072 0x4c305804b00aa 0xc8429d80788097)) (q (w 0x12e01c804b158e 0x15bc067839d0885 0x1f437c820112b6 0x39e002877c8117) (w 0x12a40ca85110115 0x6419385e281db 0x292c61a84a281df 0x9440488070b16))))) (q (q (q (q (w 0x2944357865b0612 0x15ac20f864b00c2 0x1be4100856f0752 0x92c11f410980fa) (w 0x107c30282b50492 0x2c4c4c4410f8402 0xea4087412d8c16 0x80408480610ade)) (q (w 0x192c37c80ef025a 0x151c254841f00fa 0xe40258b0d0e6a 0xe6452c41098c16) (w 0x261407f8302821f 0x43c2868cef1792 0x424586805509d2 0x3fe009860b0096))) (q (q (w 0x39c3e3805d0ecd 0x1ecc3d687b90f4e 0x3ae459f803901da 0x3bc0ca81ad0116) (w 0xb0c02584a90a2e 0x1e9a02ec0ff0642 0x15bc34b82011436 0x294403e86e90df2)) (q (w 0x192448a839d0612 0x14742eb8909167a 0xe4009823300ba 0x12e07f804b0952) (w 0x28fc55c83ed0325 0x35a431b8da3165e 0xb0c16383210096 0x12e009860b01fe)))) (q (q (q (w 0x1c6c125824911f1 0xaf4100880700bb 0x12ec280807d0df2 0x112c349408b8b5e) (w 0x4c045873081cf 0x9a2045c0390c16 0xad4124824b00d6 0x192c30286f900c2)) (q (w 0x804114841f00fa 0x1404045873100d7 0x26a076c0130976 0x112c23d409b9626) (w 0x1d4c073875481df 0x1cd45898797049a 0x14041ad89df1072 0x3b402580390976))) (q (q (w 0x842073c0130c16 0x3fe3b0825903c2 0x101c39a822d0fa1 0x1f9403e86f901fe) (w 0x4c3dc87f10f96 0x3b402580390c16 0x1c5c3ec40e781ce 0xa43d640ff8f0a)) (q (w 0x294432d804c8053 0x182c00980e70052 0xa6076804b0072 0x1cc425d850100d5) (w 0xa600980290097 0x20e401c80550135 0x4c30580ed13be 0x1ae5898796809b))))))) (q (q (q (q (q (q (w 0x3bc3a980890b51 0x38d43ec408988f6 0x196c06786f50112 0xa2c1268a4b0aaa) (w 0x368c254804d00d6 0x347c0ef81c70e6a 0x277c41c8307127a 0x1544f185351bba)) (q (w 0x4c305823301da 0x732026c0290072 0xe40268731057a 0x15601c8731016a) (w 0x278c64885ab1abd 0x4c305804d00aa 0xe601481650072 0x92c030849103d9))) (q (q (w 0x181437c82b50492 0x140420f807d0c96 0x12ec39882010452 0x4c01c80290362) (w 0x4c5a2808a8053 0x4a014c60b0052 0x3822014c0290096 0x4c305802917a2)) (q (w 0xa1405840398466 0x2ef438d824b0bd6 0x12e52886e9100e 0x5041848039012a) (w 0x2f442d784bb0a02 0x8cc009860b0966 0x9241be40398052 0x12c24f81e103ca)))) (q (q (q (w 0x29443578077004a 0x12ec28080390612 0x182c0148bd10b5e 0x315a012c2330026) (w 0xffc0a0813701c2 0x12cc5e88025026a 0xa411980130c16 0x35e427082c8804b)) (q (w 0xb1c02440398012 0x2f2c10b83c502ca 0x5044a88039051e 0x1e2025c4b317a2) (w 0x122026c32d01fa 0xb24277888302c2 0x4cc02689ff0642 0x3012024c4b317a2))) (q (q (w 0xf1410b82c702ca 0x136259828f1796 0x13400380090461 0x12415840078966) (w 0x94324804b000e 0x8cc009860b17a2 0x1d0406f40078052 0x182c01484b3000e)) (q (w 0x1d743fa40078026 0x18941018cc88013 0x6d453d8013924a 0x31ac1248ba31322) (w 0x1ecc0b884d909ba 0x1ebc3018cb50f62 0x22cc528865b0466 0x1f437c86c3083e))))) (q (q (q (q (w 0x9940ad4025800e 0x16bc00387fd0eb2 0x1c127824d0ffe 0x19641598c888053) (w 0x38bc48940498402 0x57c0b7851d1c72 0x7a4125899117ea 0x1243fa81cb11d2)) (q (w 0x19641418285050e 0x804014819f19be 0x29443748233004a 0x962db841f1166) (w 0x24942b782230b1d 0x2a4050899107c6 0x34c0b8893f09ba 0x180c65a87b10f66))) (q (q (w 0x107c45982330f5e 0x1c03e86f90d86 0x1ff412782968053 0x1be420f86050c96) (w 0xa42db800700fa 0x158a025c0250452 0xa4025804d833e 0x1e9a012c0250452)) (q (w 0xd8c1bd805106e6 0x25fc5d182cb061a 0x1ee40b8893f13b6 0x1ebc30187b10f66) (w 0x107c4598a510dd2 0x236c4b0807d0d86 0x29b2014c025000e 0x1c11987fd0576)))) (q (q (q (w 0x6a025c029004a 0x6e100819f0092 0xa2c0b882d70451 0x6c40087f30096) (w 0x181401280290402 0x1c20f88b30c96 0xa660f8a88804b 0x307c025c4890f55)) (q (w 0x1dc1ad8c7f0e6a 0x333c58982c70976 0x15420987ac80ab 0xa545fa4055999e) (w 0x1543dc80618a3e 0x93c12682490e9a 0x1ec43d981e90e36 0x9425d84b90466))) (q (q (w 0x1560038a510dd2 0x1ae09c80ab0e69 0x1be4100805d0ff9 0x18c2e6405d80fa) (w 0xb428e85ef00e6 0x21742fb8bf502de 0x1ba40f4824b1322 0x67c20f88b314a2)) (q (w 0xa1c142828319be 0x3b0a031c2010cb2 0x1cfa03bc337078e 0x1762d7805d00c6) (w 0x29b407a824f00c5 0x12ec2db805d0466 0x17602a8007004a 0x18e3fe86651001)))))) (q (q (q (q (q (w 0x1f2c0a8817900d5 0x8cc184870b04b2 0x2ed434d80250972 0x33c30288e504b6) (w 0x144528880719be 0x67c2518bbd10ba 0x15402e80630402 0x96003841f1166)) (q (w 0x182c035c4130ec1 0x67c251824d004a 0x154100805d00c6 0x13439e4025800e) (w 0x94026c731000e 0x7ec1158542804b 0x940038233118e 0x21c45738a2c80ab))) (q (q (w 0x31ac2ee86610a3a 0x111428e848080bb 0x1741418b85190e 0xa543748bf480bb) (w 0x7a438d8a510492 0xb1c0324089849e 0x8cc1c84065961a 0x1c6c141885a8117)) (q (w 0x9244e7409584f2 0xcf46438283010e 0x3934659850b0a3a 0x236c4b080950ffa) (w 0x16dc39882b100ca 0x12d425480250466 0x196003860b00aa 0x1e143c5805d0efd)))) (q (q (q (w 0x1745c4876c8137 0x1c6c00682830512 0x2ec2228b7e801b 0x14743ef830d145a) (w 0x1f146598cf90faa 0x343fe87eb1c9a 0x19404d88db12c2 0x12a401287310116)) (q (w 0x36003860b00aa 0x4e402889750261 0x4ec11983ef0562 0x21b463a80cf1166) (w 0x321c1418da503ea 0x236c4b08cb30a3a 0x181439e80550952 0x1cc4003800d083e))) (q (q (w 0x363a280250c16 0x294a02ac4070f2d 0x201c3fe805d92ea 0x1cf402e800c80cb) (w 0x2e12006c0070e62 0x9420788950aba 0x1aa02ec60b001a 0x343988665049a)) (q (w 0x1cc415f805d0c16 0x147452a405d80ba 0x2f141bd8ac1081e 0x4ec012860b0b2e) (w 0x1740068a510dd2 0x294c39e400d8e7e 0x3439881e90e8a 0x1cc40068065000e))))) (q (q (q (q (w 0x6a4494400d800e 0x19645f781ff046a 0x92420f88b3010e 0x216c5868adc804b) (w 0x231c0fd822b104e 0x19656684e680bb 0x1ae0cc81e11099 0x14f45898b0d1825)) (q (w 0x22e2748a9705d6 0xc54055c15b0eb1 0x192c45981710092 0x5bc49140b1883e) (w 0x36406e8d85050e 0x1fcc0cf8a710cb2 0x107c32588b30162 0xacc24840b18402))) (q (q (w 0x2a46a082510bde 0x1d646cb84070e6a 0x22cc0b88049047a 0x80420f86050c96) (w 0x1dc3ed4049849a 0x4e471c80b3015a 0x1a8c0a880510022 0xacc474815f10ba)) (q (w 0x19640678283050e 0x1fcc3ab819f14e2 0x92c058872d0092 0x1c1008249049a) (w 0x182c398841f1166 0x1c11984b500ba 0x12e45a340118c16 0x8cc00884e90116)))) (q (q (q (w 0x46305800d000e 0x42024c06b0dfd 0x31e4600404d809a 0x231c0fd83d3104e) (w 0x8cc25a804d181e 0x44324860b000e 0xb0c5e48b0480bb 0x1dc4c9829880ef)) (q (w 0x174274804d0b2e 0x46006860b0022 0x1cc2026c24b1b71 0x4420f88b30036) (w 0x11ba00dc0070e7a 0x2c9c5c6405d82a6 0x24f40d583750596 0xd242038a1880ef))) (q (q (w 0x2c4c161838d0abe 0x2c60088744815b 0x17b2059c93d1ac5 0x5c4631827514c6) (w 0x1fa43f987c30bfa 0x1a6c20f864b0d5e 0x127c0f281e1176a 0x170205aca510492)) (q (w 0x15ec3df858114c6 0x7d411b85fd004a 0x1cd405980b50cb2 0x12d4119807b1686) (w 0x345da869b0d5e 0x1c44145801b0c16 0x92424f81e503c2 0x1c0088a510162)))))))) (q (q (q (q (q (q (q (w 0x2b43ac401b8e62 0x2b435d875480f7 0x24a4306802d01d2 0x19640ff823517de) (w 0x107c459807b18ea 0x127c0ef824d0516 0x1aec3ee402d8492 0x1aec3de407b8fd2)) (q (w 0xb403d80250f7e 0x182c058828b0036 0x4743988007001a 0x554394401b84b6) (w 0x1741044025801a 0x182c12680250e7a 0x34398825b0036 0x107c3028a510e22))) (q (q (w 0x1c0088bb50d4a 0x1fec15c8c888037 0x9415c8a52804b 0x107c459873d0e62) (w 0x6e00d80070022 0x2772012cb430165 0x294c3a2402d989a 0x32cc28e8c9f03be)) (q (w 0x1cf446d89610e62 0x34119871d0952 0x182c00d80070022 0x2e345d78374800f) (w 0x1e12006c4e913ba 0x463c5877d02b2 0x171a00dc0070e5d 0x22dc014405d8032)))) (q (q (q (w 0x4a442c8ca08053 0x2c61dd8996815b 0x2059c37b1215 0x6a05ac01b055e) (w 0xa1455f40bb855e 0x7a420f871b1166 0x1fac06ec19f01a7 0x53206fc0070fd2)) (q (w 0x17dc36f84dd0a5a 0xa1c02c80530bde 0x28d403485eb050a 0x1f7c00581e90e36) (w 0x29443748e050fb6 0xa1c1318a1681c3 0x1c6c5788069050a 0x1e1c3c1800b03d2))) (q (q (w 0x3843ec40e78f16 0x233c18680e71c0a 0x1cd44a388db13fe 0x742db89ef161a) (w 0x188c28080b50036 0x1d12070c731096e 0x12dc31180e78346 0x1cc4070801101d3)) (q (w 0x9aa070c4b70c46 0x2d414888cb07f2 0x3be2868b5281db 0xba40958a2d10a2) (w 0x1284185844506f6 0x1fac1778b470bda 0x6c070801d01da 0x6541df40ed816a))))) (q (q (q (q (w 0x24dc2418b3d0a2e 0x2c44b880cf01e6 0x1cfc00582130786 0x7400c8327007e) (w 0x39c13740b1816a 0x1cdc013874481cf 0x1cc439c81e90162 0x1cfc07080ed0036)) (q (w 0x19c58d40278e5a 0x2c600c803f116e 0x2c3401e881d1ac9 0x164091803681c3) (w 0x1eb43d58a3519fa 0xde1ad87b30efa 0xc343a48e050ea5 0x363c28b8b1304aa))) (q (q (w 0x65412f851d1aca 0x1bdc37480d317ea 0x29441428287119e 0x1c38d81e911b6) (w 0x16dc25d85010b5e 0x7407087350162 0x1f7a076c0b50036 0x1e2c3f580f390de)) (q (w 0x38439a803701da 0x2d400d801d0162 0xc2201bc0270a02 0x7401f84450bda) (w 0xfe01b80b50036 0x68c184886f0fc9 0x1cc401f8037004e 0xde01b873104de)))) (q (q (q (w 0x288401c8a11184d 0xdc2598a1f12a2 0x2d400d801d004e 0x9c4f78992804f) (w 0x1cc201bc4b7016a 0x1cc4137803701d2 0xa940134037806e 0x91a01bc037016a)) (q (w 0x2d400d801d0296 0x1cc201cc037004e 0xde01b803901ce 0xdc39880ed0e7d) (w 0x7419380348073 0x3da01ac0b50036 0x28d421a88db119e 0x68c4038e730fca))) (q (q (w 0xd6c01c873104de 0x2d41ff87350a02 0x4d40138037006a 0x9e0138037006a) (w 0x9e01389a919aa 0x365400187010b29 0x894001c05900a6 0x236c38d8a350dee)) (q (w 0x1c301800b00d2 0x7439f80270b5e 0xd600c801b016a 0x2c0cf80690291) (w 0xa1c029811f0e7a 0x1c6c4bc88b3050a 0x1cfc0f48007083e 0x9c00d8019003a)))))) (q (q (q (q (q (w 0xd62db8035016a 0xa2428e8e2f0ec5 0x2584141877d1926 0x9c46d871b006a) (w 0x1a463040358e7e 0x2c51a81851556 0x1ec43d786030f72 0x1c6c112807d0d86)) (q (w 0x39fc1b786a2806f 0x199408f806900a6 0xdc0058979050e 0x107c38d88b3044a) (w 0x1df201bc1e9000e 0x9c01a803704de 0x6c05a801d0e7e 0x1b42b740378032))) (q (q (w 0x8940018a650756 0x236c38d8a350dee 0x1ecc3be86030f56 0x9c05a85af000e) (w 0x208c17c82da8073 0x1fb426285e70fba 0x1a8c26e819f04c6 0x1f4361836f02be)) (q (w 0x1646ca85f30ce6 0x244055403f80a6 0x3645388435013e 0x47a048c0b5040a) (w 0x25e41128287007e 0xd6c00381e90e36 0x9b201fc41f1166 0x2448b89c9009e)))) (q (q (q (w 0x24401f8e4d0ffa 0x236c20f86511166 0xe401380b50b5e 0x2462db803f806e) (w 0x5b437b83131b65 0x236c3ea8225050e 0x7a40cf80870d46 0x1e1c32687830f12)) (q (w 0x16dc01c80910f16 0xdc01380b50b5e 0x1ad41c285888073 0x61422581990bbe) (w 0x147c4bf871b044a 0x1ebc30187ab1556 0x1b0c0d187b10f66 0x1f4184803f0dd2))) (q (q (w 0xdc008802714a2 0x7402e40118072 0xe625a80b5006f 0x5ec60783d304d5) (w 0xfe25a80b50f66 0x9ac72689170861 0x12d446381f515be 0x17605a8039007e)) (q (w 0x24673980c700c5 0xe401f81a300ba 0xdc00d4039800e 0xe201bc4b5016a) (w 0x1cb400d80270022 0xe611280608023 0xe43dc80290095 0x28d4028803d0e6a))))) (q (q (q (q (w 0x1ecc3d68c6b03d2 0x12ec2d7835b0f62 0x254452886e90cb6 0x39fa01fc0b50972) (w 0x144069803d0052 0x1cfc0f4866512f2 0x12e44a884bb000e 0x23d4069404b816a)) (q (w 0x3cc25d800710de 0x12ec01f80df0096 0xf404a87b8807f 0x31ac0f480510072) (w 0x16bc3d887b3146a 0x2944374865b0976 0x25473f404b816a 0x25e402880d3007a))) (q (q (w 0x12ec00381e90cca 0xfc025873f016a 0x21b201fc0270022 0x6400582130786) (w 0x26141e5405d803a 0x59c5a38c290992 0x2ecc02e8c0f1466 0x3743c440618b2e)) (q (w 0x12ec01f877d0f16 0x4601380070022 0x13a01fc0270e79 0x22cc0cf84ab1392) (w 0x30341ba404f883e 0x1444d188950592 0x1c6c1418409146a 0x25600880b5081e)))) (q (q (q (w 0x1c6c031804f0ff5 0x9c05a85af0cca 0x18e39f80950e62 0x1cc45258e7f01a5) (w 0x12ec528865b03d2 0x1c39f809500c6 0xffc52e4063804e 0x2562cb899f096a)) (q (w 0xfbc60180830995 0x17404a83ff00c2 0x9c031803680c3 0x20e73980c6806f) (w 0x1c39886650121 0x9c008806300c2 0x1cfc01b80b50036 0x2d45728104806f))) (q (q (w 0x7400c89810016 0x24605a840f0036 0x18c01b80270095 0xbf41e88a42806f) (w 0x14242df833b043e 0x6bc6d2897f0e0a 0x240401f819f0a3e 0x197c32786d31176)) (q (w 0xa2c525865b0cba 0x9c03085af0e8a 0x4403180b50036 0x2fc201fc1e9006e) (w 0x393448b880712ea 0x1840488037007e 0x9c00d80b500c6 0x12ec01a40378022))))))) (q (q (q (q (q (q (w 0x1e2c003826f01a6 0x1df40138789033e 0x8142b74035806e 0x66c1d286f706de) (w 0x236c35185210626 0x193428186810e6a 0x4405a878707fe 0x1e240cf878b03d2)) (q (w 0xd43c1877d004e 0x12ec0694035806e 0x67c3c58007006a 0xdc3be80270f12) (w 0xd4030826e806b 0x2d400880370efa 0x3354008c0270036 0x1d12008c0111352))) (q (q (w 0x10f425b80110386 0x9e25b86230e62 0x1cd43ac809908b5 0x11145e78b0d1626) (w 0x1fa425085ed06f6 0x2643408756806b 0x1cd45a9845b061a 0xdec5e78b0d1626)) (q (w 0x442f684a1088a 0x13c3844037816a 0xdc3f381f10232 0x258437b8035033e) (w 0x16dc01385af11b6 0xd639880b50022 0x10a01bc0270e79 0x1284222837b179e)))) (q (q (q (w 0xfe05a80110bda 0x1a3c021c04f18e9 0x16bc01b803f0fce 0x1cc405a85b7004e) (w 0x2c342f84035806a 0xde00e838d00ce 0xdc18686810e75 0x77c4bc4037833e)) (q (w 0x130428e80510abe 0x1f436184ab0a06 0x546ae403f833e 0x5fc5f78c751b2a) (w 0x31424f828b17f2 0x2c034803f0ff6 0x1cc439e819f006e 0x2d4008801b003a))) (q (q (w 0x5600c8035004e 0x1fea01bc07b1001 0x2d42d78e730086 0x540bd8037087a) (w 0x67200ac035004e 0x13a40c78c1f0972 0x20e45cd402793be 0x37746c685d4806b)) (q (w 0x287c0b3853f13c6 0x2c3c5e480350972 0x277c2748b21004e 0x2d400b8730804f) (w 0x6c0088015004e 0x7040084015816a 0x2d2449e83ca802f 0x12d46078adf0e3e))))) (q (q (q (q (w 0x7402e8b0f002e 0x5e00880b50036 0x2b439a40278e8a 0x1fc58983f903a2) (w 0x127c0ef81e101aa 0x107c30e80270516 0x2d40088007176a 0x440898d350e62)) (q (w 0x30c0124027802a 0x1c0414025896a 0x107c01b819f048a 0x5c0138025000e) (w 0x2d400d8011002a 0x2cf452c40258e62 0x15f42cc8b95127a 0x2c08682130786))) (q (q (w 0x2002013c01d0032 0xde0038e73018e 0x127c07f81df0059 0x9c0888731006e) (w 0x440128cbf0036 0xdd200ac015016a 0x543964025971a 0x12e474a81ee802b)) (q (w 0x9e5688b4513ba 0xe4c1ff82f511b9 0x6c00e8011002a 0x2d400d8027016a) (w 0x9e00880150726 0xb600882570169 0xa2c24f84bd0fb9 0x1cc4003841f0e2e)))) (q (q (q (w 0x5c01688ad0e8a 0x9c0088015016a 0x19c4d580ca800f 0x59c4fa81771766) (w 0x104c4c983491762 0x2b4452c840917ee 0x74013800713be 0x541c980b50036)) (q (w 0x3354003c72d0022 0x1e05d80071352 0x274a008c9631abd 0x1ca200ac3df1bca) (w 0x99c66a40179bda 0x1200ec0b50037 0x41ff8005800e 0x2ed430e8016804f))) (q (q (w 0x9c39a80070e66 0x1cb400280010826 0x1e92000c0bb003a 0x97400040058d76) (w 0x1fe4555880c800f 0xa6c0004017900a 0x9e0d38000803b 0x2016c8610001)) (q (w 0xa04000403781f2 0x10e1508000807f 0x2025c0070349 0xab4000404f8556) (w 0x18613d800080bb 0x2031c27d0001 0x9c4000406784fe 0x1fe139800080f7)))))) (q (q (q (q (q (w 0x2041c29f0001 0x40400040918de2 0x2ae59180008133 0x2056cae90001) (w 0x32ac00040b19946 0x2ee6818000816b 0x2061c0071aa1 0x1c07540c5841e)) (q (w 0x32e57c8000818f 0x2069cb390001 0x85400040d59b42 0x376391800081b3) (w 0x206fc007155d 0x356400040e79a02 0x3ae44e800081d3 0x82a076c6ef0001))) (q (q (w 0x86400040f3800e 0x3de00381728003 0xa07cc0070249 0x11ac2e24003800e) (w 0x15ba003c04301da 0x274036806f156a 0x1b61de8c768087 0x1e92076cb250ff1)) (q (w 0x61a07ec79d1556 0x3fe6b780c90d96 0x12ac0128b8306ed 0x1e7c07e87a08203) (w 0x49c007843481fb 0xe52007cbb50c3a 0x7a44c881d9109a 0x5c12780fc820b)))) (q (q (q (w 0x3dc093401794da 0x86c01f40f7875a 0x7a4426873a8213 0x40348d3c821b) (w 0x44e0ca81d5021f 0x894141824b021a 0x107c4e580590e36 0x4360f4842f1132)) (q (w 0xc7c25f8b090005 0x7a452886e9029a 0x46621788991322 0x57c1b7809f0551) (w 0x22644c88119037a 0x14c38d8225085e 0x44c0f4841f1396 0x1e640b387350302))) (q (q (w 0x27bc67080d3161a 0x164086879d0f2a 0x12dc0be89cb00a2 0x107c2db8e010b5e) (w 0x1bdc5da869b0c3a 0xa0c217889911b6 0x27e0f4871b044a 0x6d408cc9390185)) (q (w 0x5c4426824b023b 0x140404f87870ef6 0x1c6c112842f1132 0x1c4103409f83d2) (w 0x421a8799032a 0xc034804314ca 0x272c0868ab50f3e 0x107c2db8e010b5e))))) (q (q (q (q (w 0x89414188db0dee 0xe04f81e90e36 0x92c0ca8a7b021d 0x1e240b8884d0db2) (w 0x27c00187870ef6 0x1c6c0f48283044a 0x37a001c42f1132 0x21a04fc1b71272)) (q (w 0xc39f40df9a7a 0xa546e587da8007 0x8e43fd8141086a 0x1c6c351884d020a) (w 0x28d402c82490496 0x416217889903d2 0x92451a80590226 0x7a438d824b0506))) (q (q (w 0x1cbc2178899096e 0xbc319804a821b 0x76c14a82930bee 0x7a438d824b1322) (w 0x1e1c3bd879102e2 0x14042178899021a 0x1fcc01c87fa821b 0x6540348000821f)) (q (w 0x43c0b8884d1a7a 0x272c141824900b2 0x107c0f4871b0496 0x10bc44c8a510dd2) (w 0x1440598cdc8227 0x25fc4ed81d50b1a 0x2ad407e879f146a 0x2584089879d0f4a)))) (q (q (q (w 0x2ce52886e911b6 0xc3407ece3b0efd 0xb2c1bd835d03b6 0x16344bf81e913b6) (w 0x1e243c881710c9a 0x226405987870ef6 0x294421789610dd2 0x2ce2d7810d11b6)) (q (w 0x243fe806b0099 0xc059873e809b 0x65408440039c02 0x346411e899103ea) (w 0x1cbc11484b7014e 0x1f42ff842f1132 0x1cf2035c73f0e5a 0x92c1018059124a))) (q (q (w 0x9244c8823d03b6 0x8a405381e91a32 0x17fc21788990e5e 0x6c00140b380fa) (w 0x7f42c640039c02 0x2492084c92b0037 0x3dc02180a303ca 0x2ed430e83ad0db2)) (q (w 0x43603e82490df2 0x93c0da80ed0dfd 0x42408681d1010e 0x1be421786c50a92) (w 0x93c3fc40ed80fa 0x44e5228b9a8213 0x152439e84ab0091 0x10bc36288990b5e))))))))) (q (q (q (q (q (q (q (q (w 0x16dc39d807d0df2 0x12dc70081130e5e 0x93c40640498006 0x2ed430e80f68227) (w 0x6842fd8db681ef 0x18ec02180a30316 0x1f437c83ad0db2 0x10bc36281710986)) (q (w 0x149401889228087 0x18ec28187d514f6 0x29c58687348063 0x17fc0b8823d023f) (w 0x634263412580fa 0x302a096c1710986 0xddc098c37b19a6 0x37a099c05119c2))) (q (q (w 0x1642f7824b17de 0x140407b889900a6 0x10bc09281f90406 0x3804522873b02e2) (w 0x37e39684b70006 0x10e07b84ab0085 0x1b3c096cea70259 0xb1c09282031b2a)) (q (w 0x1b142d7854900ee 0x4e60288171085e 0x87c0c289250061 0x3fc21a823d00e2) (w 0x12ac71f858d05f6 0x14c09c87c30f96 0x5c4021805900be 0x10bc36285af0a92)))) (q (q (q (w 0x1cec018c07d0bfe 0x62c0cc806481ff 0x163a032c6d90c76 0x1194692843f073a) (w 0x2da43c282770a0a 0xde41bd8cd3061a 0x255c36280770202 0x19343c88789085e)) (q (w 0x1de62a80510f0e 0xb2c17d8b6700ca 0x19340b88e3f127e 0x3fc3c387890f22) (w 0x10bc03e86c50df2 0x16bc024854901be 0x12639780031c02 0x12206fc9390095))) (q (q (w 0xe39680030286 0x6546f38c511051 0x5c425b89750d46 0x1140f48d3c8093) (w 0x1aa4125823d00e2 0x12439a8cdb014e 0x87407b817100b2 0x22645da861d0006)) (q (w 0x140403e85ff085e 0xf6462740498212 0x2c429b85a30156 0x33ca024c0030092) (w 0x794351407182ca 0x12dc08240b182d6 0x12403881950e7e 0x2642024c003096e))))) (q (q (q (q (w 0x7a438d824b023a 0x1e1c3c5817100e3 0x2264001821d0092 0x1263978501085e) (w 0x380207fc2fb0191 0x38a080c01d0a86 0x68426e86990192 0x10bc3628e3f05f6)) (q (w 0x336c084c1710b1a 0x37a00bca6d002e 0x4340da810900a6 0x226438d824b1322) (w 0x16bc0268171085e 0x8740b88101002e 0x5e21786c51132 0xa0c08785430ff1))) (q (q (w 0x1fd40f4871b049e 0x5e52886e9002e 0x80c11e806f0add 0x264436c8a7b124a) (w 0x5c471f84dd03d2 0x1e1c3c587890c9a 0x1b1444c821d002e 0x1f437c85ff085e)) (q (w 0x5e00180490e5e 0x762024c1710d45 0x12a026c42f1132 0x194a025c03318da) (w 0x4940fa803f0506 0x12dc024819518a2 0x492037ca510cb6 0x87425b8b0b08e6)))) (q (q (q (w 0x79402980590006 0x1bc28080f703c2 0x2f206fc0170e76 0x2fbc6ca8d6f0406) (w 0x87403780df17f2 0x14c03e85ff0006 0x1be280873b01ee 0x2f612582950231)) (q (w 0x10bc44c8171010e 0x4f206fc5010226 0x7844918109813a 0x14c03780df03ca) (w 0xc10e80f700b2 0x1f42ff81710a02 0x122037c72d0e76 0x25243e9819503be))) (q (q (w 0x12dc39d806f003a 0x30a037c0170006 0x1bc39740c38c6a 0x17ec368812c80df) (w 0x5c42a4810900b2 0x1ada017c02f0b5e 0xb2c03b40df849a 0x1b6401787890b1a)) (q (w 0x17fc21786c50092 0x380439d817100fa 0x10a03bc01700de 0x152410e81091b86) (w 0x10e0b8807d0bfe 0x19340f281e11b71 0x38042d780770086 0x5c2a48003043a)))))) (q (q (q (q (q (w 0x5c4037842f0d8a 0xbc39640438e76 0x1de07686a0805f 0x1b1402486d9005e) (w 0x5c403e85ff085e 0x2d84055402f8b6e 0x16dc017807703be 0xc39d81710086)) (q (w 0x5e397806f002e 0xbe00b81430e59 0x10e017806b002d 0x31440e28b131c01) (w 0x7425b803f104e 0x10e00b80430006 0x10c0ca89750091 0x10e39d802f0e5e))) (q (q (w 0x12602180b3002d 0x276c4bf894b0efd 0x1e24326879117c2 0x2944374873f0092) (w 0x8a4017842f12ae 0x10c39d86d900a2 0x5c15c80170e5e 0xc01780430202)) (q (w 0x5e06d87428007 0x3c585811f0226 0x10d404e850101ee 0x36c20387c8805f) (w 0x1cd401787cb0e9e 0x3c0538097013a 0x10b439d80f7086a 0x12dc2808003019e)))) (q (q (q (w 0x159c17f402f8e5a 0xbe017872e8087 0x4141258293013d 0x1fec3fa871b0112) (w 0x2ec46fa40498a02 0x100c58683f9063a 0xa540f480c280d7 0x44c0228cdb1b2a)) (q (w 0x10bc44c850100d6 0x49c0288435013a 0x2ed430e86a90e6a 0x34f2035c171019e) (w 0x31ac037c1e90496 0x5c40358d290492 0x49c04e80530092 0x33c25b8435001e))) (q (q (w 0x196c5da861d0006 0xbc217889914a2 0x31ac0f480bc8093 0x1e443c581710492) (w 0x196c28080490f0e 0xbc217889914a2 0x19c4a4402f8e5e 0x8e469e4049896e)) (q (w 0x7a4035c24b0492 0x39203bc7f518d6 0x924037409f896e 0x5c404f8cdb008a) (w 0x294432d800f00ee 0x1cd404e842f1132 0xbc0248435014e 0x10b43998003019e))))) (q (q (q (q (w 0x76a007c003019e 0x3c396402f92ea 0x137c064400f8e5e 0x1cf471f858d0e86) (w 0x10bc362803102e2 0x163426d80c88063 0x1160b8873d1c7e 0x2449f80ff0985)) (q (w 0x1140b8842f0d8a 0x10b421786c50062 0x18740938053086a 0x3c39d80cf176a) (w 0x3fc2c640098006 0x2d413b40319c7e 0x11c21b8439066a 0x192022c37b0726))) (q (q (w 0x1f437c8b6708fe 0x38fc0b8858d05f6 0xdda023c42f0d8a 0x1161bc8c1b008a) (w 0x344439a80df0d41 0x15240238051008a 0x163416587910c9a 0x1163c381710f12)) (q (w 0xc341b1837b01f9 0x7a44ed897f0db2 0x163416580450f16 0x1e24326879102e2) (w 0x1ba400180090f0e 0x3c217895714a2 0x1b14018873c8013 0x14c39d8171085e)))) (q (q (q (w 0x33c21a842d024e 0x4a018c41f1092 0x1be453d824f031a 0x66403e86c31c7e) (w 0x4e0b882490036 0x76c0f4824f00c9 0x107c45982490026 0x1f43618e3f05f6)) (q (w 0x1e2432681710b1a 0x242db80310f0e 0x26397800f0006 0x1f145e3806b0e35) (w 0x23c04e873501f6 0x16402884350d52 0x107c459884900be 0x4e01e8e7c801f))) (q (q (w 0x38c01f81810195 0x192c11e81f5032a 0x78c0eb401b883e 0x365410f801b0162) (w 0x22cc3258109047a 0x10ac33b401b883e 0x27f2018ca510dd2 0xfe0b5805900a6)) (q (w 0x148401f8073065d 0x6c0e981d50062 0x48c0678bb50d36 0x12e400987350e7e) (w 0x6e004800f00a2 0xc6367815d02bd 0x1ef400080070ed1 0x3654154806901a2))))))) (q (q (q (q (q (q (w 0x92414185430062 0x38b4127871b0496 0x2944374805f0f8a 0x48c067841f1092) (w 0x1f745f980308003 0x92c4a880290492 0x1ff4536824f0e36 0x3c00080130036)) (q (w 0x14425c80090976 0x652886e900b2 0x1e25c808b0c15 0x212421a86a90419) (w 0x1c000400f883e 0x8405f40018012 0x22cc01740078026 0x4e1d68239083e))) (q (q (w 0x249200dc23903b5 0x79411c81dd0492 0x22cc051809d0036 0x439e83ad083e) (w 0x38b2000c72f0e5a 0x8dc498402194e6 0x7840f2824f0492 0x14042db817d00fa)) (q (w 0x2401084bb1c5a 0x2902014c0010e5a 0x21e418382c900fe 0x29645e081ef0b42) (w 0x14c4014808b193e 0xa6004800101ae 0xa4009c0130e59 0x42c39a402998aa)))) (q (q (q (w 0x3840488a06805f 0x2f4a01fc03d161a 0x1ba40188d950752 0x294412582490d36) (w 0x1cfc022c71b176a 0xfc39a8035005e 0x2400084bb0b5e 0x6a01ac0290e5a)) (q (w 0x7a41d6841f1166 0xfc4499403f99b6 0x2b5401f8051008f 0xa439680090002) (w 0x1cb4017803f806a 0x11612780448093 0x2425d804919b6 0xfc39a80350e5a))) (q (q (w 0x1f8c0b180928093 0x107c21a8663049e 0x1cd40538049031e 0x1cb40148035007e) (w 0x639780090002 0x1af45fc84ad16cd 0x7a407a402997e6 0x6a01ace2d02fa)) (q (w 0x107c1d688b30242 0x6cc025403f805e 0x15ba024c1db03ba 0x6541ce81dd0476) (w 0x2b1c6b489c10952 0x1f437c841f1166 0x12c41489328097 0x93c01487e28097))))) (q (q (q (q (w 0x6c067804b0226 0x187445986f9024e 0x2ed420f807d0146 0xbc28084bb075a) (w 0x4c0008009007e 0xa662a872d0027 0x29201fc24917dd 0x1cd404b801b03d2)) (q (w 0xeb45da861d16f2 0xd462a841f1166 0x12e438e860a8037 0xa400080090036) (w 0x8ec024401b8e5a 0x2794254839d0ade 0x28c0938735000e 0x1be4047809d014e))) (q (q (w 0x1f41d6861d1166 0xa62808bb5083e 0xa425c8007005d 0x6c01e8046800f) (w 0x1cfa014c0510012 0x12ec0148735008a 0x1e004801b000e 0x31c2f7803f07cd)) (q (w 0x2c2417f83a50fca 0x338401482cb0e6a 0x21c406781230266 0x1c5da800f0d36) (w 0x14400480010036 0x3e009805900a6 0x3994005854f059d 0xd2a009c019003e)))) (q (q (q (w 0xa661d8b510322 0x1cd4053845b117d 0x12e438e84b90052 0xf4c54589f2805f) (w 0xddc4c082c90596 0xbc1c98c9d16ae 0x1cd405383ad00a2 0x5a017c4b90052)) (q (w 0xbc3a2873714ca 0x1c38e83ad00b2 0xa439a80a70002 0x2400d800f0972) (w 0x6027872f0e5a 0x1cf2003c01d0a85 0x16bc38d81e90072 0x92004ca510dd2))) (q (q (w 0x25b4584400f8262 0x5bc06382030752 0x1340ed803302d2 0x29c4788d0f0dae) (w 0x22cc5da869b0c3a 0x8a403e86f9083e 0x99c67e8ba0802f 0x5a00dc229014e)) (q (w 0x51c397873f03d2 0x108439580d5027e 0x5e000813f0276 0x5c54c801b0001) (w 0x8a439780a700fa 0x5e00081430002 0xc06781750001 0x2001c04f002e)))))) (q (q (q (q (q (w 0x26a4001401799aa 0x17439680170002 0xe16980428003 0x2c1a00bc32701d5) (w 0x4dc4418c5709de 0x76010872c8037 0x2df446180671ad1 0x165c00a4021877a)) (q (w 0x1ccc0608a72802b 0x13c39689c70e5e 0x2f0c58289928053 0x288a017c0010b2e) (w 0x30140b382c309e2 0x9e25980ad004e 0xa2019c0010549 0x2e44657402980ba))) (q (q (w 0x232c1e0898507da 0x231201ac0010256 0x401a886d00f6 0xd6014804f1bce) (w 0xf4c20b830b168d 0x45407740398002 0xe4436807b190e 0x40278bd10a32)) (q (w 0x1d201ac0350052 0x379a01cc0010966 0x379a01ac04f006a 0xce02780350066) (w 0x458680e910b5 0xfe0278de6806b 0x3e420f4035806a 0x11603d885a8087)))) (q (q (q (w 0x165c58f809504d5 0xd425a8a4f0e7e 0x13c6f380010066 0x13c4ef8de6806b) (w 0xf2a023c029006a 0x2efc6078aa307da 0x1260008a4f127a 0x22040dd8a950059)) (q (w 0x1240dc8019077a 0x12d452780d9127a 0xa40008035008e 0x1c00a40358066) (w 0xe7459440478002 0x11c4c9804510da 0x13c01a83570e6a 0x13c6f380330002))) (q (q (w 0x1140008110808b 0x2bdc0318c22808f 0x1062024c0010592 0x7ba025c035008e) (w 0x13617088fd0326 0xf4c2e7807b0af9 0x374026841b1a96 0x11c0258781115e)) (q (w 0xa401a80330002 0x2b400a4047808a 0x11401a8001005e 0xfc0198047096a) (w 0x1ed40664015938e 0x9343aa8753005f 0x2c340c483ff00aa 0xce01e80510002))))) (q (q (q (q (w 0x1e643cd802f0f49 0x6241ff804f0066 0xf40288001161a 0x1d24126877a805f) (w 0x13c39f81e9005e 0x502017c0150052 0x147c04440338966 0x9343b087590eb6)) (q (w 0x12ec027872f006b 0x401480150066 0x1d8435d8752807b 0x1e6a01fc24d0eaa) (w 0x1d2c3d08799028a 0x1cd43968135007e 0x13c00a802f007a 0x243d2402f8002))) (q (q (w 0x13c01780350f42 0x42004c4bb002a 0x4a2008c00113be 0x134c02882cb1156) (w 0x441c9800d004a 0x2cdc4ef873509d2 0x1cb40008cbf009e 0x13c00489df06ae)) (q (w 0x2852004c0150052 0x2640fb400d877a 0x400c83271192 0x93402187568023) (w 0x1cea00ac0c10002 0x9620f800101f2 0x2402780150e5d 0x3400540098e5a)))) (q (q (q (w 0x400c8327002e 0x160028798801b 0x271c02780091bcd 0x4bc3f3400980ba) (w 0x1f0200ac7870f82 0x420f8a7301f2 0x34dc00f8c38802f 0x185435780128053)) (q (w 0x40214013806e 0xd62038008805f 0xd437080330035 0x12cc0278bd11686) (w 0x2ec016401b8002 0x12cc1de88810046 0x18c48140238002 0x55c4da402d9372))) (q (q (w 0x1e8466e879519b2 0xb2c00e80a70f36 0x2b6c0b38191104a 0x34c4f680c50092) (w 0x4259872d0072 0x15da01cc0230e6a 0x1e6c3d287a103d2 0xcc00e80a70eca)) (q (w 0x1cd4000872d0072 0xb4015401d8046 0x37ca015c0010966 0x25d45b583e50c7e) (w 0x20940b484d718aa 0x2c16482e715b6 0xf0c03c832d0642 0x740198a47006e)))))))) (q (q (q (q (q (w 0x1cd4016802b0072 0x1cb4259801b0046 0x105200ec001009e 0x24fa011c0090002) (w 0x34443c580410d82 0xf92015c0a71a7e 0x30e468787eb03d2 0x207c49f402d8f0a)) (q (w 0x34a469987f516f2 0x15dc3e540338f16 0xde4b481e90ed2 0x29840f480570db5) (w 0x1e143c5877f1906 0x34fc05080a90056 0x371a015c001014e 0x1acc0678ae3006e))) (q (q (w 0xac0168b130642 0xd439a85010012 0x28d2015c01d0046 0xac3bd87a119ba) (w 0x6cc1248b4c8057 0x234c40b8d450962 0x3c401980a716f2 0x43c58d290f8a)) (q (w 0xde23480e68067 0x2401580399626 0x145c48081028057 0x20408b80670c36) (w 0x25d439c872d064e 0x284c1bd80350e6a 0x404c80190016 0x1cbc39f802b064e)))) (q (q (q (w 0x1fec41b876e8057 0x22a436186af0006 0x21d430c86150bfe 0x1cd40088733014e) (w 0xe40044003806a 0xb4c34e82f68073 0xc3f387bf01f2 0x4400080a70072)) (q (w 0x8c39680350e6a 0x1cbc00e804f0056 0x79c6874003809e 0x21244388041024e) (w 0x24fc36486c70cc6 0x12a405b83f50596 0x1114067806d0016 0xdc51f89c112a6))) (q (q (w 0x5441484050642 0xef439f80af0176 0x7400180090002 0x93c69b8d448023) (w 0x1cd405381e91c5a 0x4439a80330d42 0x1cbc001801d0a02 0x226412480708023)) (q (w 0x45c402861b002b 0x22fc0538501003e 0x3439a80a70052 0x2341bd8a12803f) (w 0x1e843ce800b09b2 0x1a8400f879b0f46 0x4419380190132 0x46001801d0002))))) (q (q (w 0x2c05b83fb0041 0x41de80af0176 0x29c00b400b8012 0x74008800b0e6a) (w 0x2e39780030d42 0x2640408013022d 0x1ce40538001064e 0x1cb40068735031e)) (w 0x1cbc00180110016 0x3809e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1058469072432513056),(2,9298140897930448912416),(3,1139547611030438069),(4,152),(7,479159448195188721950607297722892134121487),(10,15680241427688819310624),(13,136904970133723),(18,1035858153012715542),(19,41875732781498411034668041114144301170),(22,4868347825001918953393396067336214),(23,463901000336662550),(24,1000366777345719348529937678376),(25,39881505337842624211356447292533432352),(26,2040023),(29,69823103471670753166090262),(39,183),(45,1121530463137464492),(46,159),(48,1466539),(62,420),(65,16980091053),(66,10604478497),(67,4026925088),(68,4612194984565754224672),(77,5132066196407250982686719008309278),(92,9298276029017134923808),(101,16980091048),(107,139104395567159),(121,8782565635006296249892509514383366),(131,1121528814138876018),(141,136904768397426),(154,1058472921126355058),(155,9187519004480456212649),(175,222104838832168),(276,704545),(297,626472924181679089984504176754),(340,14943150779228091572246),(448,9298240005718076661856),(470,17594266599438),(491,8080637727935046090783),(500,436899745416740896),(527,432),(535,424),(538,17594266632214),(601,129208120270962),(703,124258908258418),(715,139104933027954),(716,136905641074802),(734,53332488618016),(773,2031671),(782,3514655),(999,132506251927705),(1089,8671014676762847412338),(1104,12175256457150223441930),(1108,3449175),(1133,416),(1139,26297162157928485549760526),(1192,1121523315976560841),(1200,3416427),(1210,1966129),(1218,1810641),(1236,123708950954017),(1261,13356005721448725102666),(1285,9335174026811630264434),(1294,224858516987944),(1300,9187577556224219463794),(1302,1139547610761887858),(1320,413),(1329,8276094731445308140653526317793302),(1337,43432857034774),(1398,1139543212648169641),(1417,16711778457),(1496,1067469673812541582),(1497,136905574113449),(1498,428),(1512,9335174026812368273522),(1529,1824007878944710662),(1556,1139547609687761010),(1576,129207784546474),(1577,10603847695),(1578,13825720335),(1589,175929444237344),(1603,1139547610761625714),(1634,1121524415823773900),(1642,15033679905),(1733,1121520016233332893),(1754,69520835506102512187211790),(1786,8707921672962383143112),(1792,2031798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x4dc6288cc51105 0x28a42cc8035004e 0x2e0008bd10966 0x239c006c0050f35) (w 0x144165857f073a 0x31445d8837100c2 0x37d41648349069e 0xd439a800b12a2)) (q (w 0x12cc5e88a290b32 0x2e00080030e5a 0x29c0f483e90059 0xa0c39787350066) (w 0x14dc04d8445190e 0x101c58982531416 0x2c28080090002 0x4e053802e8023))) (q (q (w 0x1645f9803118d5 0x92c12487db0fea 0xeb421a865b0dd2 0x16bc0538a51005e) (w 0x1f9a002c0050e6a 0x1cd4002879b0026 0x10bc0b88014800b 0x143bd87870f16)) (q (w 0x14040058011006a 0x29c01d40058006 0x1cbc002860a8017 0x3412780b8800b) (w 0x160278004801b 0x28b4065898515d9 0x38042988001190e 0x40834011800a)))) (q (q (q (w 0x1cd405380248027 0x140098015806a 0x32002c72d0e5e 0x13c00280110006) (w 0x400d81348007 0x362098008800b 0xe0278e010006 0xdec6da401199aa)) (q (w 0x362c3998c5312ea 0x8a409d89a9000a 0x2402780110f9e 0x3802001c003010a) (w 0x1faa001c003009e 0x161c087f10112 0x1cbc39c803507ad 0x321c1a98b128023))) (q (q (w 0x2ecc0b38c290106 0x400480070b2e 0x29cc00587ca800f 0x22844ed4009814e) (w 0x12bc2de87dd0fbe 0x1afc33f8a630552 0x2414a8a1d02be 0x14c07981d3010e)) (q (w 0x1abc454861d00b2 0xeb4125824912c2 0x1f45da841f14e6 0x1cd405388db14a2) (w 0x1c25d8001006a 0xc00380050006 0x16a002c4bb0022 0x13a408d859701ae))))) (q (w 0x3c62a40018002 0x29441d686af00a2 0x401a8735014e 0x44001800509d2) (w 0x3804396872f002a 0x3802000ccd5009e 0x1740278001001a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1248,(R u108 Z2256 108),Z3335⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),Z2379,Z3680⟩,⟨Z663,(R u98 Z1826 98),Z2700,Z3848⟩,⟨Z970,Z2017,Z2965,Z3970⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1293 18),Z2276,Z3488⟩,⟨Z528,Z1536,Z2459,Z3735⟩,⟨Z729,Z1886,Z2757,Z3883⟩,⟨(R u23 Z1039 23),Z2067,Z3003,Z4046⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1379 95),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨Z556,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z781,(R u34 Z1917 34),Z2799,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z1107 82),Z2106,(R Z3200 u61 61),Z4108⟩⟩,⟨⟨(R Z322 u8 8),Z1453,Z2359,Z3618⟩,⟨Z634,Z1778,Z2665,Z3813⟩,⟨(R u82 Z906 82),Z1965,(R (R Z2910 u119 119) u128 128),Z3939⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2170,(R u63 (R u32 Z3268 32) 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4165,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1259 u17 17),(R u108 Z2261 108),Z3384⟩,⟨Z498,(R u32 Z1503 32),(R u63 Z2390 63),Z3690⟩,⟨Z671,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R u28 (R u18 Z981 18) 28),(R Z2034 u8 8),Z2971,Z3976⟩⟩,⟨⟨Z175,(R u18 Z1306 18),Z2294,Z3495⟩,⟨Z532,(R Z1548 u96 96),Z2488,Z3743⟩,⟨(R Z749 u31 31),Z1893,Z2768,(R (R Z3895 u8 8) u72 72)⟩,⟨Z1059,Z2080,(R Z3015 u114 114),Z4054⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u28 Z1395 28) 32),Z2331,Z3575⟩,⟨Z560,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2623,Z3792⟩,⟨(R u32 Z789 32),(R u98 Z1937 98),Z2859,Z3919⟩,⟨(R u82 Z1115 82),(R Z2115 u97 97),Z3223,Z4112⟩⟩,⟨⟨Z406,(R (R Z1469 u31 31) u61 61),Z2364,Z3633⟩,⟨Z640,Z1789,Z2678,Z3826⟩,⟨Z917,(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61),Z3949⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z2195 u44 44) u59 59),(R u63 Z3272 63),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1271,(R u108 Z2267 108),Z3447⟩,⟨Z513,Z1510,(R u63 Z2398 63),Z3704⟩,⟨Z718,Z1867,Z2745,Z3873⟩,⟨(R u82 Z1000 82),Z2043,(R Z2989 u50 50),Z3980⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1334 82),(R Z2302 u61 61),Z3505⟩,⟨Z543,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3759⟩,⟨(R u95 Z753 95),(R Z1900 u97 97),Z2781,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1076,Z2091,(R (R Z3092 u44 44) u59 59),Z4060⟩⟩,⟨⟨Z300,(R u32 (R u28 Z1406 28) 32),Z2341,Z3591⟩,⟨Z619,Z1754,(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨Z804,(R u98 Z1944 98),(R Z2880 u55 55),Z3929⟩,⟨(R u23 Z1132 23),(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128),Z4119⟩⟩,⟨⟨(R u1 Z423 1),(R u95 Z1474 95),Z2369,Z3642⟩,⟨Z650,(R Z1794 u97 97),Z2682,Z3831⟩,⟨(R u23 Z935 23),(R (R Z2005 u111 111) u119 119),Z2946,Z3956⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R u108 Z2205 108),Z3318,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1285 u81 81),(R u108 Z2272 108),Z3463⟩,⟨Z519,Z1532,Z2435,Z3721⟩,⟨Z722,(R Z1877 u33 33),(R Z2751 u125 125),Z3879⟩,⟨(R u23 Z1027 23),(R Z2059 u72 72),Z2994,Z4040⟩⟩,⟨⟨(R u65 Z225 65),(R u28 Z1349 28),Z2320,Z3538⟩,⟨Z548,(R u32 (R u28 Z1623 28) 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3764⟩,⟨(R Z772 u111 111),(R u34 Z1906 34),Z2788,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z1087 18),Z2097,Z3194,Z4064⟩⟩,⟨⟨(R u23 Z317 23),(R u32 (R u28 Z1413 28) 32),Z2355,Z3613⟩,⟨Z630,Z1766,Z2652,Z3806⟩,⟨(R (R Z824 u72 72) u96 96),Z1955,Z2897,Z3935⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4124⟩⟩,⟨⟨(R u65 Z443 65),Z1479,Z2375,Z3661⟩,⟨Z654,(R u34 Z1800 34),Z2693,Z3837⟩,⟨Z953,(R (R Z2010 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3960⟩,⟨Z1239,(R u108 Z2252 108),Z3325,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4162,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1251,(R u108 Z2257 108),Z3337⟩,⟨(R u65 Z452 65),Z1500,Z2381,Z3684⟩,⟨Z664,(R u108 (R u98 Z1827 98) 108),Z2710,Z3849⟩,⟨(R u18 Z971 18),Z2019,Z2966,Z3971⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2281,Z3489⟩,⟨Z529,Z1545,(R Z2460 u44 44),Z3738⟩,⟨Z735,Z1887,Z2761,Z3884⟩,⟨Z1043,Z2074,Z3004,Z4048⟩⟩,⟨⟨(R u65 Z233 65),Z1381,(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨Z557,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨(R u32 Z783 32),(R u34 Z1922 34),(R Z2802 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z1109 82),Z2109,(R Z3201 u61 61),Z4109⟩⟩,⟨⟨Z341,Z1455,Z2361,Z3619⟩,⟨Z637,Z1779,(R Z2670 u50 50),Z3816⟩,⟨(R u82 Z907 82),Z1971,Z2912,Z3940⟩,⟨(R u23 Z1186 23),Z2185,(R u63 Z3269 63),Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4166,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1260 u17 17),(R u108 Z2262 108),Z3424⟩,⟨(R Z509 u66 66),(R u32 Z1504 32),(R u63 Z2392 63),Z3692⟩,⟨Z694,(R u108 (R u98 Z1839 98) 108),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u18 Z983 18),Z2039,Z2972,Z3977⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R Z2297 u61 61),Z3496⟩,⟨Z536,(R u127 (R u95 Z1592 95) 127),Z2499,Z3745⟩,⟨(R Z750 u31 31),Z1894,(R Z2776 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1069,Z2083,(R Z3016 u114 114),Z4055⟩⟩,⟨⟨Z244,(R u32 (R u28 Z1399 28) 32),Z2332,Z3579⟩,⟨(R u28 Z579 28),Z1746,Z2624,Z3793⟩,⟨Z790,(R u98 Z1938 98),Z2871,Z3923⟩,⟨(R u82 Z1120 82),Z2117,(R (R Z3224 u125 125) u128 128),Z4113⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2365,Z3635⟩,⟨Z643,Z1790,Z2679,Z3827⟩,⟨(R u23 Z922 23),(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R u32 Z1197 32),(R Z2196 u59 59),(R u63 (R u32 Z3273 32) 63),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,(R u108 Z2268 108),Z3451⟩,⟨Z516,(R u32 Z1513 32),(R u63 Z2399 63),Z3716⟩,⟨Z719,Z1872,(R (R Z2747 u119 119) u125 125),Z3874⟩,⟨(R u82 Z1009 82),Z2045,(R Z2990 u50 50),Z4034⟩⟩,⟨⟨(R u1 Z211 1),Z1341,Z2307,Z3517⟩,⟨Z545,(R u32 (R u28 Z1617 28) 32),Z2525,Z3760⟩,⟨(R u95 Z756 95),(R Z1901 u97 97),Z2782,(R (R Z3906 u8 8) u72 72)⟩,⟨(R u18 Z1077 18),Z2093,(R u108 Z3111 108),Z4061⟩⟩,⟨⟨(R u23 Z314 23),(R u32 (R u28 Z1407 28) 32),Z2343,Z3594⟩,⟨Z621,Z1763,(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z807,(R u98 Z1948 98),(R Z2881 u55 55),Z3930⟩,⟨(R u23 Z1135 23),(R u108 (R u98 Z2145 98) 108),(R Z3228 u125 125),Z4121⟩⟩,⟨⟨(R u1 Z424 1),(R u95 Z1475 95),Z2370,Z3644⟩,⟨Z651,(R Z1795 u97 97),Z2690,Z3832⟩,⟨(R u23 Z936 23),(R Z2006 u111 111),Z2947,Z3957⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z2211,Z3319,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1286 u81 81),(R u108 Z2273 108),Z3464⟩,⟨Z522,Z1533,Z2450,Z3722⟩,⟨Z723,Z1880,(R (R Z2752 u119 119) u125 125),Z3880⟩,⟨Z1032,(R Z2063 u72 72),Z2995,Z4041⟩⟩,⟨⟨(R u65 Z226 65),Z1355,(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨Z551,(R u32 (R Z1630 u31 31) 32),Z2594,Z3765⟩,⟨Z777,(R u34 Z1910 34),Z2789,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z1089 18),Z2100,Z3196,Z4103⟩⟩,⟨⟨Z318,(R u28 Z1418 28),Z2356,Z3614⟩,⟨Z631,(R Z1768 u33 33),Z2653,Z3808⟩,⟨(R (R Z828 u72 72) u96 96),Z1958,(R (R Z2906 u119 119) u128 128),Z3936⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),(R u63 Z3265 63),Z4127⟩⟩,⟨⟨(R u65 Z446 65),(R u95 Z1484 95),Z2376,Z3665⟩,⟨Z657,(R u34 Z1802 34),(R Z2696 u114 114),Z3842⟩,⟨Z963,Z2011,(R (R Z2960 u123 123) u125 125),Z3964⟩,⟨Z1242,(R u108 Z2253 108),Z3327,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1254,(R u108 Z2258 108),Z3339⟩,⟨Z471,(R u32 Z1501 32),(R u63 Z2385 63),Z3686⟩,⟨Z665,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R u28 (R u18 Z972 18) 28),Z2025,Z2968,Z3972⟩⟩,⟨⟨(R u65 Z129 65),(R u28 (R u18 Z1299 18) 28),Z2283,Z3491⟩,⟨Z530,Z1546,(R u108 Z2474 108),Z3739⟩,⟨(R Z747 u31 31),Z1888,Z2762,Z3885⟩,⟨(R Z1048 u17 17),Z2076,Z3010,Z4049⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1384 95),Z2329,Z3560⟩,⟨Z558,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z784,(R u98 Z1932 98),(R Z2804 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1113 82),(R Z2112 u97 97),Z3220,Z4110⟩⟩,⟨⟨Z344,Z1464,Z2362,Z3620⟩,⟨Z638,Z1780,(R Z2671 u50 50),Z3817⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),Z2922,Z3944⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z2191 u44 44) u59 59),(R u63 Z3270 63),Z4132⟩⟩⟩,⟨⟨⟨⟨Z88,Z4167,Z88,Z88⟩,Z1265,(R u108 Z2265 108),Z3441⟩,⟨(R Z510 u66 66),Z1507,(R u63 Z2394 63),Z3696⟩,⟨Z700,Z1852,Z2732,Z3866⟩,⟨(R u28 (R u18 Z985 18) 28),Z2040,Z2977,Z3978⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R Z2299 u61 61),Z3498⟩,⟨Z539,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3756⟩,⟨Z751,Z1898,(R Z2778 u50 50),(R (R Z3897 u8 8) u72 72)⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2088 u33 33),(R Z3017 u114 114),Z4056⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u32 (R u28 Z1400 28) 32),Z2333,Z3582⟩,⟨(R Z612 u92 92),Z1751,Z2636,Z3794⟩,⟨(R u32 Z793 32),(R u98 Z1942 98),Z2872,Z3924⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128),Z4114⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2367,Z3639⟩,⟨Z647,Z1791,Z2680,Z3829⟩,⟨(R u23 Z924 23),Z1985,(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R u32 Z1200 32),(R u108 Z2198 108),(R u63 (R u32 Z3274 32) 63),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1280,(R u108 Z2269 108),Z3460⟩,⟨Z517,(R u32 Z1515 32),(R u63 Z2401 63),Z3718⟩,⟨Z720,(R Z1874 u33 33),(R (R Z2748 u119 119) u125 125),Z3875⟩,⟨Z1023,Z2051,(R Z2991 u50 50),Z4038⟩⟩,⟨⟨(R u1 Z212 1),(R u28 Z1343 28),Z2309,Z3524⟩,⟨Z546,(R u32 (R u28 Z1618 28) 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u95 Z758 95),(R Z1903 u97 97),Z2783,(R (R Z3907 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),Z2094,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4062⟩⟩,⟨⟨Z315,(R u32 (R u28 Z1411 28) 32),Z2345,Z3595⟩,⟨Z622,Z1764,(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z810,(R u98 Z1949 98),(R Z2883 u55 55),Z3931⟩,⟨(R u23 Z1141 23),(R u98 Z2148 98),(R Z3229 u128 128),Z4122⟩⟩,⟨⟨(R u1 Z426 1),(R u95 Z1476 95),Z2371,Z3651⟩,⟨Z652,(R Z1796 u97 97),Z2691,Z3833⟩,⟨(R Z941 u17 17),(R (R Z2008 u111 111) u119 119),Z2948,Z3958⟩,⟨Z1235,(R (R Z2222 u111 111) u123 123),Z3321,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1288,(R u108 Z2274 108),Z3465⟩,⟨Z524,Z1534,(R Z2456 u44 44),Z3724⟩,⟨Z724,Z1881,Z2753,Z3881⟩,⟨(R u23 Z1037 23),Z2064,Z2997,Z4044⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3542⟩,⟨Z554,(R u34 Z1719 34),Z2598,Z3773⟩,⟨Z778,(R u34 Z1911 34),Z2793,(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z1094 18),Z2102,(R Z3198 u61 61),Z4104⟩⟩,⟨⟨(R u23 Z319 23),Z1447,Z2357,Z3615⟩,⟨Z632,(R Z1769 u33 33),Z2654,Z3809⟩,⟨(R u18 Z890 18),Z1959,(R (R Z2907 u119 119) u128 128),Z3937⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3266 63),Z4128⟩⟩,⟨⟨(R u65 Z447 65),(R u95 Z1485 95),Z2377,Z3668⟩,⟨Z659,(R u34 Z1811 34),(R Z2697 u114 114),Z3845⟩,⟨(R (R Z964 u81 81) u87 87),Z2013,(R (R Z2961 u123 123) u125 125),Z3965⟩,⟨Z1245,(R u108 Z2254 108),Z3328,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1256 u17 17),(R u108 Z2259 108),Z3341⟩,⟨Z472,(R u32 Z1502 32),(R u63 Z2388 63),Z3688⟩,⟨Z670,(R u108 (R u98 Z1836 98) 108),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R u18 Z974 18),Z2028,Z2969,Z3975⟩⟩,⟨⟨(R u65 Z130 65),(R u28 (R u18 Z1303 18) 28),Z2285,Z3493⟩,⟨Z531,(R Z1547 u96 96),(R (R Z2485 u111 111) u128 128),Z3742⟩,⟨(R Z748 u31 31),Z1892,Z2767,Z3886⟩,⟨Z1058,Z2077,(R Z3013 u114 114),Z4053⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1391 u92 92) u123 123),Z2330,Z3561⟩,⟨Z559,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R u32 Z787 32),(R u98 Z1936 98),(R Z2805 u114 114),Z3918⟩,⟨(R u82 Z1114 82),(R Z2114 u97 97),Z3221,Z4111⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z1468 u31 31),Z2363,Z3632⟩,⟨Z639,Z1782,(R Z2673 u50 50),Z3823⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1982 u55 55),Z2932,Z3945⟩,⟨(R u23 Z1189 23),(R (R Z2193 u44 44) u59 59),(R u63 (R u32 Z3271 32) 63),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1268,(R u108 Z2266 108),Z3445⟩,⟨Z512,Z1509,(R u63 Z2396 63),Z3697⟩,⟨Z703,Z1866,Z2736,Z3868⟩,⟨(R u82 Z997 82),Z2042,Z2978,Z3979⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1332 82),(R Z2300 u61 61),Z3500⟩,⟨Z542,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3758⟩,⟨Z752,(R Z1899 u97 97),(R Z2779 u50 50),(R (R Z3901 u8 8) u72 72)⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2089 u33 33),Z3071,Z4059⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u32 (R u28 Z1401 28) 32),Z2339,Z3589⟩,⟨Z618,Z1752,(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R u32 Z796 32),(R u98 Z1943 98),Z2875,Z3928⟩,⟨(R u23 Z1130 23),(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),Z2368,Z3641⟩,⟨Z648,Z1792,Z2681,Z3830⟩,⟨(R u23 Z934 23),Z1997,(R (R Z2938 u59 59) u61 61),Z3955⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R u108 Z2200 108),Z3317,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1282 u81 81),(R u108 Z2271 108),Z3462⟩,⟨Z518,(R u32 Z1516 32),(R u63 Z2402 63),Z3719⟩,⟨Z721,(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3878⟩,⟨(R u23 Z1025 23),Z2054,Z2992,Z4039⟩⟩,⟨⟨(R u1 Z213 1),(R u28 Z1344 28),Z2311,Z3536⟩,⟨Z547,(R u32 Z1620 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨(R u95 Z762 95),Z1905,Z2787,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z1083 18),Z2096,Z3177,Z4063⟩⟩,⟨⟨(R u23 Z316 23),(R u32 (R u28 Z1412 28) 32),Z2354,Z3596⟩,⟨Z628,Z1765,Z2647,Z3805⟩,⟨Z816,(R u98 Z1950 98),(R Z2884 u55 55),Z3934⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2151 98),(R u63 Z3235 63),Z4123⟩⟩,⟨⟨(R u65 Z437 65),Z1478,Z2374,Z3652⟩,⟨Z653,Z1799,Z2692,Z3835⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),Z2958,Z3959⟩,⟨Z1236,(R u108 Z2250 108),Z3323,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u28 (R u18 Z1290 18) 28),(R u108 Z2275 108),Z3467⟩,⟨Z525,Z1535,(R Z2458 u44 44),Z3733⟩,⟨Z726,Z1882,Z2755,Z3882⟩,⟨(R u23 Z1038 23),Z2065,Z2998,Z4045⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1378 95),(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨Z555,(R u34 Z1720 34),Z2604,Z3774⟩,⟨(R u32 Z780 32),(R u34 Z1916 34),Z2794,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u82 Z1103 82),Z2103,(R Z3199 u61 61),Z4105⟩⟩,⟨⟨(R u23 Z320 23),Z1452,Z2358,Z3617⟩,⟨Z633,Z1777,Z2655,Z3810⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1962,(R (R Z2909 u119 119) u128 128),Z3938⟩,⟨Z1182,(R u98 Z2161 98),(R u63 Z3267 63),Z4129⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1487 95),Z2378,Z3670⟩,⟨Z660,(R Z1824 u44 44),(R Z2699 u114 114),Z3847⟩,⟨(R (R Z966 u81 81) u87 87),Z2016,(R (R Z2964 u123 123) u125 125),Z3969⟩,⟨Z1247,(R u108 Z2255 108),Z3333,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
