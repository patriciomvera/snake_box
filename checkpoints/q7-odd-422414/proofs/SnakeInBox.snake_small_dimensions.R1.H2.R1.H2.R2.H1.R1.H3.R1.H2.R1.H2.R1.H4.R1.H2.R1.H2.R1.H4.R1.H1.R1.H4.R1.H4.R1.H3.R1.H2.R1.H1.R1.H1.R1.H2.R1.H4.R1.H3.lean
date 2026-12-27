import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1640041 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16980484301) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 126456052375686) (lf 105563317338136) (lf 126456052375686) (lf 126456052375686)) (node (lf 105565532897432) (lf 16643981390) (lf 105565532897432) (lf 105565532897432)) (lf 62128917192783)) (node (node (lf 15944059559947) (lf 2007157) (lf 15944059559947) (lf 15944059559947)) (node (lf 1941693) (lf 704542) (lf 1941693) (lf 1941693)) (node (lf 12953559227) (lf 136354877866086) (lf 12953559227) (lf 12953559227)) (lf 136903761928345)) (node (node (lf 30238650343447) (lf 139104597410012) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 13087719478) (lf 132504104607919) (lf 132504104607919)) (lf 1728707) (lf 128658297348290)) (node (node (lf 35736342749213) (lf 3211529) (lf 35736342749213) (lf 35736342749213)) (node (lf 30790016974886) (lf 12885688384) (lf 30790016974886) (lf 30790016974886)) (lf 15638012041) (lf 58830516477995))) (node (node (node (lf 106662426919046) (lf 132507057856721) (lf 106662426919046) (lf 106662426919046)) (node (lf 32438747488267) (lf 136349643374616) (lf 32438747488267) (lf 32438747488267)) (node (lf 32989308665882) (lf 16643981398) (lf 32989308665882) (lf 32989308665882)) (lf 132505178579089)) (node (node (lf 43432789811215) (lf 138555110105330) (lf 43432789811215) (lf 43432789811215)) (node (lf 26391433527310) (lf 16912449566) (lf 26391433527310) (lf 26391433527310)) (node (lf 16980123837) (lf 138554169589866) (lf 16980123837) (lf 16980123837)) (lf 1728715)) (node (node (lf 100615582834835) (lf 1024121) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607889) (lf 136351656640566) (lf 132504104607889) (lf 132504104607889)) (lf 116561924391106) (lf 57181517660198)) (node (node (lf 106113677861009) (lf 3342701) (lf 106113677861009) (lf 106113677861009)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (lf 15772262603) (lf 129758144512170))) (node (node (node (lf 11208351879) (lf 132506722107568) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 10469769244) (lf 12550758539) (lf 12550758539)) (node (lf 102816351084699) (lf 15704342624) (lf 102816351084699) (lf 102816351084699)) (lf 16443416787)) (node (node (lf 114909770817679) (lf 136905641238713) (lf 114909770817679) (lf 114909770817679)) (node (lf 96768768688270) (lf 16643981347) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557171361) (lf 136355683172466) (lf 106115557171361) (lf 106115557171361)) (lf 16980353229)) (node (node (lf 6789122479188201341064) (lf 991345) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 63225878470707) (lf 12483035194) (lf 63225878470707) (lf 63225878470707)) (lf 109964519030918) (lf 127558852591782)) (node (node (lf 1368103) (lf 105562780467216) (lf 1368103) (lf 1368103)) (node (lf 101167352037526) (lf 786499) (lf 101167352037526) (lf 101167352037526)) (lf 14027432139) (lf 13429788193594314358860))) (node (node (node (lf 2730307288387953983499) (lf 134156727894226) (lf 2730307288387953983499) (lf 2730307288387953983499)) (node (lf 1548459) (lf 12214255646) (lf 1548459) (lf 1548459)) (node (lf 1548349) (lf 16912449632) (lf 1548349) (lf 1548349)) (lf 16443482325)) (node (node (lf 12013723795) (lf 136904768684216) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622097) (lf 131953073193006) (lf 35737416622097) (lf 35737416622097)) (lf 106115489988768) (lf 6510288977)) (node (node (lf 837755303000948874) (lf 925761) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 133053390700723) (lf 12885450816) (lf 133053390700723) (lf 133053390700723)) (lf 15638012103) (lf 132506789404873)) (node (node (lf 127005875364007) (lf 136349106503696) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288719513) (lf 16644595832) (lf 106115288719513) (lf 106115288719513)) (lf 15906611405) (lf 16980484331)))) (node (node (node (node (lf 1138823) (lf 1974385) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 10201251864) (lf 2751782921) (lf 2751782921)) (node (lf 136351858475160) (lf 16912449614) (lf 136351858475160) (lf 136351858475160)) (lf 53331750412305)) (node (node (lf 918820095555379338) (lf 139104933028083) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1062952877965000844) (lf 786462) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 139101174472891) (lf 138553901154406) (lf 139101174472891) (lf 139101174472891)) (lf 1810643)) (node (node (lf 47830836387863) (lf 139104597409980) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460881) (lf 12214517814) (lf 12953460881) (lf 12953460881)) (lf 1859779) (lf 133056343859394)) (node (node (lf 88521223381137) (lf 3178789) (lf 88521223381137) (lf 88521223381137)) (node (lf 30790016974870) (lf 12885729344) (lf 30790016974870) (lf 30790016974870)) (lf 1663051) (lf 59380809351210))) (node (node (node (lf 2617319431) (lf 132506990739664) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (node (lf 32989308600346) (lf 16912449622) (lf 32989308600346) (lf 32989308600346)) (lf 132505178546321)) (node (node (lf 43433863553039) (lf 136355885498580) (lf 43433863553039) (lf 43433863553039)) (node (lf 26391433494542) (lf 12885426211) (lf 26391433494542) (lf 26391433494542)) (node (lf 139101174472861) (lf 133057014022256) (lf 139101174472861) (lf 139101174472861)) (lf 1663131)) (node (node (lf 100615582834823) (lf 1024113) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (lf 1630279) (lf 128108608643239)) (node (node (lf 88521156264080) (lf 3187075) (lf 88521156264080) (lf 88521156264080)) (node (lf 100617327796375) (lf 133053792796736) (lf 100617327796375) (lf 100617327796375)) (lf 15772246155) (lf 129758144315562))) (node (node (node (lf 11208417415) (lf 1990771) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 131951865233436) (lf 15772115115) (lf 15772115115)) (node (lf 103366643826858) (lf 16107044960) (lf 103366643826858) (lf 103366643826858)) (lf 14832836821)) (node (node (lf 114909770817677) (lf 136905574121688) (lf 114909770817677) (lf 114909770817677)) (node (lf 96768768655502) (lf 105564793733166) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115288670369) (lf 138554706460786) (lf 106115288670369) (lf 106115288670369)) (lf 16980353181)) (node (node (lf 7969822190145161576584) (lf 991329) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816619585683) (lf 131953878499386) (lf 102816619585683) (lf 102816619585683)) (lf 4899528713) (lf 127008761233574)) (node (node (lf 30239724216359) (lf 9664315408) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515577) (lf 1597536) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 139104396091627))) (node (node (node (lf 10403045515) (lf 134156727894194) (lf 10403045515) (lf 10403045515)) (node (lf 1941675) (lf 12885426206) (lf 1941675) (lf 1941675)) (node (lf 35738222026781) (lf 16107044965) (lf 35738222026781) (lf 35738222026781)) (lf 48384350666774)) (node (node (lf 12013756563) (lf 2072701) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688721) (lf 136351119769646) (lf 62125695688721) (lf 62125695688721)) (lf 106115221553312) (lf 1859683)) (node (node (lf 121506840682651) (lf 794689) (lf 121506840682651) (lf 121506840682651)) (node (lf 133053122240658) (lf 13087801408) (lf 133053122240658) (lf 133053122240658)) (lf 14564335817) (lf 136904835915977)) (node (node (lf 127005875298439) (lf 138548129792016) (lf 127005875298439) (lf 127005875298439)) (node (lf 136902151184567) (lf 16913031292) (lf 136902151184567) (lf 136902151184567)) (lf 43985767317518) (lf 139104396091597)))) (node (node (node (node (lf 1204359) (lf 7584194609) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 10201333784) (lf 3825606697) (lf 3825606697)) (node (lf 1531963) (lf 786518) (lf 1531963) (lf 1531963)) (lf 62127843434513)) (node (node (lf 1171471) (lf 136905641320661) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 16107044894) (lf 1433647) (lf 1433647)) (node (lf 16980091067) (lf 131957099724906) (lf 16980091067) (lf 16980091067)) (lf 1810635)) (node (node (lf 47832447000599) (lf 139104597278908) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174817457) (lf 12214599734) (lf 16174817457) (lf 16174817457)) (lf 1679555) (lf 133056612294850)) (node (node (lf 106113677893785) (lf 3195173) (lf 106113677893785) (lf 106113677893785)) (node (lf 30790016876566) (lf 126456722931776) (lf 30790016876566) (lf 30790016876566)) (lf 58829174317131) (lf 58830449360938))) (node (node (node (lf 11208302727) (lf 132506990739632) (lf 11208302727) (lf 11208302727)) (node (lf 12550791339) (lf 105563585773596) (lf 12550791339) (lf 12550791339)) (node (lf 32438948806682) (lf 827488) (lf 32438948806682) (lf 32438948806682)) (lf 114912656949392)) (node (node (lf 43433863667727) (lf 138554908754132) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841342136334) (lf 786467) (lf 25841342136334) (lf 25841342136334)) (node (lf 16980091037) (lf 136355548954736) (lf 16980091037) (lf 16980091037)) (lf 120960373571738)) (node (node (lf 1253401) (lf 1024097) (lf 1253401) (lf 1253401)) (node (lf 32439284441139) (lf 105565599039546) (lf 32439284441139) (lf 32439284441139)) (lf 56630687948871) (lf 127558852821190)) (node (node (lf 105563922071696) (lf 3219847) (lf 105563922071696) (lf 105563922071696)) (node (lf 101167352135846) (lf 136352327729216) (lf 101167352135846) (lf 101167352135846)) (lf 1053954476615417994) (lf 129207784521898))) (node (node (node (lf 13356032135) (lf 63779392733234) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422538) (lf 136349911810076) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 103366643826842) (lf 16241279072) (lf 103366643826842) (lf 103366643826842)) (lf 16443449557)) (node (node (lf 114910844690577) (lf 136905574121656) (lf 114910844690577) (lf 114910844690577)) (node (lf 1450033) (lf 13087653934) (lf 1450033) (lf 1450033)) (node (lf 106115490054320) (lf 138555109113976) (lf 106115490054320) (lf 106115490054320)) (lf 139103053717661)) (node (node (lf 32437673631771) (lf 991297) (lf 32437673631771) (lf 32437673631771)) (node (lf 133603213631667) (lf 136351925076026) (lf 133603213631667) (lf 133603213631667)) (lf 14027399367) (lf 1908841)) (node (node (lf 30239724199943) (lf 9664462864) (lf 30239724199943) (lf 30239724199943)) (node (lf 31339772813337) (lf 16107044931) (lf 31339772813337) (lf 31339772813337)) (lf 14832771277) (lf 16175177963))) (node (node (node (lf 11476787339) (lf 134156727763122) (lf 11476787339) (lf 11476787339)) (node (lf 1548465) (lf 1597470) (lf 1548465) (lf 1548465)) (node (lf 33539064504349) (lf 16643981413) (lf 33539064504349) (lf 33539064504349)) (lf 53332287348761)) (node (node (lf 14161436819) (lf 139104664527069) (lf 14161436819) (lf 14161436819)) (node (lf 12953460911) (lf 138550143057966) (lf 12953460911) (lf 12953460911)) (lf 1630403) (lf 63229100089443)) (node (node (lf 121506840682637) (lf 3162371) (lf 121506840682637) (lf 121506840682637)) (node (lf 133053390676114) (lf 12885540928) (lf 133053390676114) (lf 133053390676114)) (lf 15638077641) (lf 136905372803273)) (node (node (lf 100067236438150) (lf 10200793112) (lf 100067236438150) (lf 100067236438150)) (node (lf 136901614297241) (lf 786510) (lf 136901614297241) (lf 136901614297241)) (lf 43985767284750) (lf 16980517101)))) (node (node (node (node (lf 1597579) (lf 508966138500743216) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 32989308665898) (lf 16107044950) (lf 32989308665898) (lf 32989308665898)) (lf 62128917192721)) (node (node (lf 25840603766799) (lf 139104933028053) (lf 25840603766799) (lf 25840603766799)) (node (lf 26391433527334) (lf 16643981342) (lf 26391433527334) (lf 26391433527334)) (node (lf 12953559197) (lf 136355146301546) (lf 12953559197) (lf 12953559197)) (lf 1810587)) (node (node (lf 47832447049751) (lf 139104060407996) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686353) (lf 131953610063926) (lf 16174686353) (lf 16174686353)) (lf 1745101) (lf 893029)) (node (node (lf 106113677893777) (lf 3326245) (lf 106113677893777) (lf 106113677893777)) (node (lf 30239925518358) (lf 128655746220096) (lf 30239925518358) (lf 30239925518358)) (lf 58829174300683) (lf 129758144512202))) (node (node (node (lf 10134610055) (lf 132506990543024) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 10469621788) (lf 15772016811) (lf 15772016811)) (node (lf 103916399648939) (lf 15435874400) (lf 103916399648939) (lf 103916399648939)) (lf 1089987672217763986)) (node (node (lf 2951695242168969052168) (lf 136905641238745) (lf 2951695242168969052168) (lf 2951695242168969052168)) (node (lf 96768768688294) (lf 16107044899) (lf 96768768688294) (lf 96768768688294)) (node (lf 292766964886405152) (lf 138554572243056) (lf 292766964886405152) (lf 292766964886405152)) (lf 16980353237)) (node (node (lf 119307817394327) (lf 1024065) (lf 119307817394327) (lf 119307817394327)) (node (lf 32439284424723) (lf 12482887738) (lf 32439284424723) (lf 32439284424723)) (lf 47834057990151) (lf 127558852821158)) (node (node (lf 1315106070263562274) (lf 9663922192) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 101167352135830) (lf 138551351017536) (lf 101167352135830) (lf 101167352135830)) (lf 1679437) (lf 1941613))) (node (node (node (lf 9740205152083657170950) (lf 134706483716275) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450155) (lf 138548935098396) (lf 1450155) (lf 1450155)) (node (lf 103366643761306) (lf 16643981408) (lf 103366643761306) (lf 103366643761306)) (lf 14564368533)) (node (node (lf 12013707411) (lf 136905573990584) (lf 12013707411) (lf 12013707411)) (node (lf 26941189333009) (lf 11677728814) (lf 26941189333009) (lf 26941189333009)) (lf 106115490054304) (lf 139103053652125)) (node (node (lf 12550627467) (lf 925793) (lf 12550627467) (lf 12550627467)) (node (lf 102266796662930) (lf 138550948364346) (lf 102266796662930) (lf 102266796662930)) (lf 14564270279) (lf 136905372803303)) (node (node (lf 56628540203047) (lf 131951059927056) (lf 56628540203047) (lf 56628540203047)) (node (lf 31339772715033) (lf 16107724912) (lf 31339772715033) (lf 31339772715033)) (lf 15906513101) (lf 139104127639757))) (node (node (node (lf 11476885643) (lf 133605831098546) (lf 11476885643) (lf 11476885643)) (node (lf 1941681) (lf 639006) (lf 1941681) (lf 1941681)) (node (lf 68723570860061) (lf 131956831289446) (lf 68723570860061) (lf 68723570860061)) (lf 136903762026649)) (node (node (lf 116558702747794) (lf 139104127525053) (lf 116558702747794) (lf 116558702747794)) (node (lf 16174686383) (lf 105565330604086) (lf 16174686383) (lf 16174686383)) (lf 1663171) (lf 133606435250403)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 1499191) (lf 12885606464) (lf 1499191) (lf 1499191)) (lf 15638143177) (lf 136355080093896)) (node (node (lf 126455515504774) (lf 100065759117336) (lf 126455515504774) (lf 126455515504774)) (node (lf 136902151184537) (lf 16107044942) (lf 136902151184537) (lf 136902151184537)) (lf 1712209) (lf 16175177933)))))
set_option maxRecDepth 65536 in
private def p1640041 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee13a80bb056d 0x2a219bc15b0291 0x50c0f34339804e 0x22c054433b827e) (w 0x26404d8242867b 0xd060f9820a867f 0xb421a1c2230439 0xc621a2c2cd04b6)) (q (w 0x27c09c424f849e 0x5221a3c129048e 0x4a409c43498362 0x1bc12f82668697) (w 0x99e111823684bf 0x48409a80970225 0xd3e0918114869b 0x7e08a801f0225))) (q (q (w 0x7a21a8c0c10269 0x75c1974353837e 0x92418b43558646 0x94c1534249849a) (w 0x95c18b43578546 0x94c176425184a2 0x95418b42ed85c2 0xb2212ac2ed04b6)) (q (w 0x4e2176c2c504a6 0xbfa18bc129018a 0x94c190435982fa 0x5740ef435b861e) (w 0xcb20efc20f041a 0x946128831304a6 0x34e02480d301dd 0xcb60ad815f0421)))) (q (q (q (w 0xd7604c80a103d5 0xd7e08f808b0215 0x8521b0c0d10211 0x2d4054436381a2) (w 0xd9e04580ac86cb 0x4131826b04b9 0x32c071400180de 0xb5404582ba84bb)) (q (w 0x9ae03b80ac84c7 0x912070c0d101c1 0x7cc12043698232 0xd260d7834886d7) (w 0x2c21b6c04101c5 0x63a1b7c099013a 0x664123418f8322 0x29e04580a686e3))) (q (q (w 0x33606680cf0001 0x9021b9c121022d 0x96c17743758446 0x28412042ef849a) (w 0x5540e84377848a 0x75c108415582ba 0xdee032813686f3 0xdea1bec0470335)) (q (w 0x4c03f437f8256 0x66a1c0c0ed01de 0x540a843838086 0xada1c2c1cd039e) (w 0x95c15b4387849a 0xe2e1a483748713 0x5ea1c6c0fb0699 0xa40be438f8052))))) (q (q (q (q (w 0xe4e02380e28723 0x4d21cac253056d 0x75c10543978232 0x3bc00980ec8733) (w 0x70e0a181c28737 0x54201bc037007d 0x4fc0b6403f827a 0x5060a0818e827b)) (q (w 0x1ba0a8c1c703e1 0x702037c26d04ca 0xbdc004416d8286 0x5e60bc820e831f) (w 0x64610d8191043d 0x4e20e0c0a10489 0x6141c741f1824e 0x1ee03d80f0843f))) (q (q (w 0x5ea132c07103a1 0x48c123426d82c6 0xe3e079839685ef 0x221cbc09b03d9) (w 0x27409b439d8022 0x48409c439f8276 0x7d410643a1818a 0xe9611582408747)) (q (w 0x6d60da81b70291 0x83212fc25f04d1 0x73a134c20f02ba 0x91a0acc1d302b2) (w 0x24c0f643a7824a 0x48404981168753 0xe960fd83a48757 0x79a1d6c0c90275)))) (q (q (q (w 0x3ec09a4397872e 0x73400a807c875f 0x7740a44015839e 0x7340ab838480fb) (w 0x6840cf814882af 0x73607f813a833f 0x64e0c98175066d 0xcde0fc835d048d)) (q (w 0xe9a1c2c0ff0471 0xec06d43a783f2 0xec608980db822e 0xece0fc812d048d) (w 0x1ea100c201048d 0x7041ba407b8096 0x7f412141c18446 0xede0908134876b))) (q (q (w 0x5221dcc1d700fd 0x7e412143bb844e 0x8e407e8014877b 0x51c1d243bf83ae) (w 0xf0606580ec874b 0xeea11ec23d0465 0x4a4123824503f6 0x83a1ddc2b503ba)) (q (w 0x5221e1c1fd018a 0x4a40ba82430332 0xad40ae82090776 0xad6062820c8413) (w 0x8ce12081930465 0xad21ddc14d0721 0x27c12142b583fa 0xaf61c382bc878b)))))) (q (q (q (q (q (w 0x8261e182090569 0x824159825b056d 0x8261c482b9057a 0x82610483950575) (w 0x8b215ac0b50269 0x8b611a8195832a 0x7b215cc1bb0391 0x2fc05842bb837e)) (q (w 0x7c606181f0857b 0xee08b803b0225 0x78a1c3c09d041d 0x1c40e943898116) (w 0xf0e03880aa872b 0x221e3c1710319 0x1e407843c98072 0xb4404583108797))) (q (q (w 0xf3e0ea81c8879b 0x7221e8c0c5076d 0x22c08343d3837a 0x8be117824087ab) (w 0x41a1e0c0710781 0x8400043d78196 0x860de82148003 0x91210ac1dd0415)) (q (w 0x6a40f6810f0346 0x86c10c803d01ae 0xb413741ed8446 0x9c139426f8056) (w 0xea2137c26f053e 0x86401e80d70352 0x15414741a98436 0xa4a147c2cf053e)))) (q (q (q (w 0xa7e16982a500aa 0xa6a1d4c1f503d1 0xe721ecc2dd005a 0xec05880af0036) (w 0x664115401b822e 0xfa01dc2470486 0x53416f403f82b2 0x52c0e9419985ca)) (q (w 0xf6e09283b0873b 0x8a611483710455 0x61e0c1818705fd 0x90a048c091022d) (w 0xac0be422b8446 0x78e0dd81e286e3 0xf2400780130165 0x4e1a48246801f))) (q (q (w 0x8321eec1230269 0xd2412043df83ae 0xe1e0fe838687c3 0x5221f1c25b0545) (w 0x3ec1db418b8316 0xc64129833487cb 0x93c17042498492 0x5fc0be424f85de)) (q (w 0xcd6094813485df 0x7405743e7817a 0x3b401c80dc803b 0x74059403981e2) (w 0x2ce02a8108803b 0x50c0e243e9823e 0x5340c18370838b 0xc002805886e3))))) (q (q (q (q (w 0xfae081813480b3 0xfb6181818304f5 0x1fa1f7c09b015d 0xc8a06ec0dd000a) (w 0x8d21f8c303029a 0x61417e43f383ae 0xfc0e9418584ea 0x74e0b581ea807f)) (q (w 0x91a1f2c0c507c9 0x8a41da43f583fa 0x26c089422983fa 0xfe605e83b687ef) (w 0x8e21fdc1a7022d 0xea0adc15d02b6 0x65411c415d813e 0x7ec0c643fd846a))) (q (q (w 0x8a1ffc20d0422 0x91c051805d0066 0xe5c0fe8095041e 0x8e003813f028a) (w 0xce0a481fb0025 0x88c11381c30046 0x3c4025806a8047 0x2560de838880bb)) (q (w 0x4d200ac1d70029 0x2aa051c129018a 0x88c11a4145804e 0x100603b80e0846b) (w 0x28c10682310769 0x100e0fe8129018a 0xa0e02380410505 0xb0a202c0d101c5)))) (q (q (q (w 0x10e141827f0086 0x9fe16480770641 0x39a141c04701c9 0xb405542c3808e) (w 0xa8c02383048643 0x44c07480ae880f 0x5360a6817c81d3 0x102616f825b0609)) (q (w 0x35a205c24d0609 0x95c182440d807a 0x10461348348881f 0x20210ec1a30439) (w 0x103c18340118022 0x2ce08d80b28103 0x912097c0b5025d 0x8f413442458446))) (q (q (w 0xc1211ec1dd065a 0x202184c30904a6 0xc2c20483090806 0x1cc06643098816) (w 0x2b2039c08900ea 0x7dc1c5432d805a 0x7b20fbc1a1033e 0x95c18341bf837e)) (q (w 0x10260f9820e83db 0x7aa150c0430541 0x1f2205c097013e 0x1f6107821103fe) (w 0x3a0c4c1890315 0x1e41e580ed003a 0x761348012801f 0x8d4122815f0369))))))) (q (q (q (q (q (q (w 0x264009415f84ce 0x97c0a8418b84d2 0x76c0d0823882a3 0x26c08b41b581fa) (w 0x28404e83de83b7 0xfcc10b81ce83ff 0x43e08780ae839f 0x52c1f8835503a1)) (q (w 0x39c0be814d00e2 0x11c18183ed0052 0x93412b82cb04f6 0xaa210bc0cb00d2) (w 0x92410b8235849a 0x85c07f834c842f 0x60413b42178492 0xdca0c0c18704e6))) (q (q (w 0xcba0c3c3b7012e 0x85c126825707ca 0x73a10bc249049e 0x43c1a841cf83ae) (w 0x6541c2410f8182 0xc3c0e781d707e6 0xc4c08782b700ee 0xc6407380710496)) (q (w 0x32c15182c5008e 0x3cc1c9410f8492 0xb1415180cb021e 0x43e1278217069a) (w 0x93c08780ff0491 0x92c1f28312821f 0x85c08782490632 0x92c189410f849e)))) (q (q (q (w 0x10c022827c832b 0x85e04983a8839f 0xdda12fc12507ed 0x9ce092809b07f6) (w 0x45206dc09b01b5 0xdd208ac247034e 0x76a10ec223043a 0x25c00e41db824a)) (q (w 0x45e09281db022e 0x69c0edc12507e9 0xb6c174827d822e 0xc4a15bc25b04ae) (w 0xb841a6c25904fa 0xd5608782b705e6 0x9c21bac25f0229 0x6321bbc2dd0056))) (q (q (w 0x636134820f02ea 0xc121e5c0c707bd 0xade1aa824f056e 0xc441a0814b05dd) (w 0xc3c19e81d703a2 0x2e4055807100ee 0xbf416282750626 0x9bc1a2825b04b2)) (q (w 0x2e615b8209049e 0x7cc18a80cb0439 0x22c18883610212 0xc4c08d80550216) (w 0x96416282a30522 0x18c127834504b6 0x95415b82090172 0x22604480cc8173))))) (q (q (q (q (w 0xc8407380ad016e 0x53c0eb81d100e2 0xdc40be82e50296 0xb6415582e3008e) (w 0xb7414d802b0306 0x9c412a825705d2 0xafc17083090412 0x87615b80b9059a)) (q (w 0x5f40cc81fd0795 0x5f612b82e90372 0x39c05680850111 0x74403883210506) (w 0x52c0a7819903ae 0xb741ec817d06fa 0x93c12a825705d2 0xb3410e829b008e))) (q (q (w 0xaac16c82e1057e 0xc2410480b905c6 0x4b40114085856e 0x8e411b81dd03ae) (w 0xfd4127402381fa 0x93c0d9812d0113 0x13c1dc82388173 0x3f407780ed0736)) (q (w 0x2e40598290809f 0x13c06582b7068a 0x95412d82590626 0x2ce12d82a3010a) (w 0x102205cc1f704cd 0x7ec11740c7818e 0x8c0d0819f07fe 0xecc173833d016a)))) (q (q (q (w 0xb3416d806d0366 0xb8412b82e9049e 0x2cc1ec808504aa 0x72011c2b70412) (w 0xb9c0f980c7006a 0x434084808b0232 0x8c031828d00aa 0xadc16682db0412)) (q (w 0xba402780cb049e 0x95405982e104ae 0x9a41e34023810a 0xd60f981eb0812) (w 0x8e05980230535 0x97a031c3c301e1 0x24c1d8406d81b6 0x4940484085837e))) (q (q (w 0x1440cb80368123 0xe6c078800d00a6 0xf1c107400d8096 0x77411c403784d2) (w 0x14a028c19f0292 0x6d40b0838101d6 0x8e411b82270292 0x802029c0fd033e)) (q (w 0xe2059c12d036e 0x4b4059805302be 0x1fc01c40b381fa 0x7f413483df0716) (w 0x98c193407f81fa 0xbcc1a6824e818f 0xe6c00440db84b6 0x7f400e401f803e)))))) (q (q (q (q (q (w 0x15e02b809081d7 0x4ba048c2590625 0x14411e811b01e6 0x6c40d783490522) (w 0xc42028c2f30366 0xc54045822306d6 0xa4402a83610216 0x1440448119025a)) (q (w 0x93c12a82590626 0x2260fe809080a3 0x93c0d9812d048e 0xb1402880610522) (w 0x4241e080aa80a3 0x964189807f016a 0xa44006811b00aa 0x93c12a80b301fa))) (q (q (w 0xbf4028802d05e6 0x82412d80db05a2 0xf0405640518046 0x55c1df4061820e) (w 0x88c139822a8123 0x46e04c81e881b7 0x4b610c840d0435 0x4be0a1813f072d)) (q (w 0xf8a048c1d70121 0x7fc1da405180a2 0x8cc1a0414f8446 0x2120abc1d703e6) (w 0x6e40a64085824a 0xb7c0cc80470336 0xb9414d82dd07b2 0x14415982e1057e)))) (q (q (q (w 0x586038839c82bf 0x88400a81bb06c5 0x214166415782ae 0xbac00a81c502ae) (w 0x95412b82e9029e 0xb8415f815f049e 0x91a042c05105b6 0x79c08d8157834a)) (q (w 0x1fc05a833c82bf 0xacc08280b3001a 0xb32006c0fd05b6 0x8c1ec800d04fa) (w 0x95412782b305b6 0xb8412b82e9010a 0x3602882e700a2 0x3f405c81c302bd))) (q (q (w 0x93c16d800d03e6 0x144170825705d2 0x242006c08504aa 0x95c174814f038a) (w 0x14416d82e1049e 0x5ac19b407f801a 0x1ec07880ed0792 0xb6c0da834901fa)) (q (w 0x14c0b4833680f7 0x6d416d834900f6 0x214006807f049e 0x3612a802300a2) (w 0xf74011c0970761 0xc2416182a480a3 0xb1c03b82d301a2 0x534183405384ae))))) (q (q (q (q (w 0x4dc034826f0302 0xcac18f80530246 0x14e12b840305fe 0x34418482c3054d) (w 0x1ee12982ed05aa 0x32403fc26f0155 0x1ec042c3dd016a 0x14c128827f0662)) (q (w 0x14e104800d04a6 0x1dc05382050129 0x1ee2018313058a 0x1fa053c40701cd) (w 0xf7409b80b500d2 0x1dc03d82d10246 0x344053407b858a 0xb4203fc2c500ee))) (q (q (w 0x1ec128807f010a 0xb1418a830f00ee 0x82400680530622 0x48c036803a80a7) (w 0x1ee094822880db 0x14c07f807f84a2 0x8b41c24053801a 0x21603b81bd079e)) (q (w 0xb2c19183330652 0x29e12480ff049a 0xb1418a8085061d 0x92407f80a70622) (w 0x14e104800d00a6 0x4e409b80ff02b9 0xe5405640858246 0x100c19340a78296)))) (q (q (q (w 0x432059c329064a 0x22c068837f053e 0x3fc20182c705a6 0x3f609582288173) (w 0x1540a083690215 0x3f402c8295035a 0xc00283a5027a 0x1c40ac803f0692)) (q (w 0x344184804701ce 0xb5417c825104c6 0x82405c83570592 0x95c129824d0166) (w 0xe00681c500a6 0xbec1248091065d 0xcc2002c24d04ae 0x14001832b0806))) (q (q (w 0x714006825704a6 0x154086400380a6 0xdfc14882a3007f 0x166068808b01fe) (w 0xa8c07e803f0521 0x344045805904a2 0x244189403f862a 0x16618c82490496)) (q (w 0xc4416282d1007e 0x824006800305e6 0x2aa001c053038a 0x60405a835902c2) (w 0x9bc07f840307ba 0x14042806900da 0x14c001820904ae 0x142002c00d038a)))))))) (q (q (q (q (q (q (q (w 0x94201fc12301fe 0x164091803f0452 0x14c001800505e6 0x4b2001c00d038a) (w 0x4a409b40058446 0x98c1968356807f 0xbb403b83270602 0x5b4002835b04a6)) (q (w 0xfa028c0030412 0x14e18b825101fe 0xd5c0c180a70721 0x94c180826304f2) (w 0x2cc002820904de 0x1612b823b04a6 0x4740b280b702a1 0x42c1c481e50152))) (q (q (w 0x98c13c835700aa 0xc0418e82b1052a 0x166104826f05aa 0x67c09481b10489) (w 0x6ec02c80ff04ce 0x19403480050286 0x95c12980b300a6 0x8ec001800d00a2)) (q (w 0x25c0d38372800b 0x1460918139068e 0x3140fe818d03b5 0x27c0d382f680a7) (w 0x1b61ee8059830e 0x31402980690271 0x36c12840538246 0x14029c12300a6)))) (q (q (q (w 0x732002c003001a 0xe7c0064085818a 0x2b40eb82648123 0xe440a5830907e2) (w 0x9ec1f682a904de 0xca4045808500d2 0x93412482d70606 0x2160028209001a)) (q (w 0x29e12b824d065d 0x2e6169808b0649 0x2160028085014d 0x31412480ff076d) (w 0x29c0428005001a 0x7341244005800a 0x9d4015833c810b 0xc5c04280b50192))) (q (q (w 0x59c00c408585a2 0x2dc03a8001019a 0x2a4056811d019e 0x9bc02a810b021a) (w 0x1a414882750546 0xbc4156830d00ca 0x942000c08b05fa 0xd2c094809f0456)) (q (w 0x6618882d10002 0x6403ac24b0631 0xb4400080850626 0xbf40018209001a) (w 0x600282c50622 0x14418c83a10329 0x660008005001a 0x3400080530005))))) (q (q (q (q (w 0x14608783048007 0x1400080190006 0xe07c803e8003 0x3400080f90669) (w 0xc92002c00d018a 0x4a4006401984ae 0x95c19e82d2807f 0x6401f8135016a)) (q (w 0xc034826f000a 0x3400080f90412 0x1603483ac8007 0xb5c027808b07ad) (w 0x94c12682490166 0x82409d81350232 0x407c82030006 0x6600680c5001a))) (q (q (w 0x29a01fc08b00c1 0xeda001c0030032 0x3400080c501f2 0x15c1e440198006) (w 0x34c091801f0096 0x95c0c7401f81f2 0x34c025801f000e 0x1a4137806301f2)) (q (w 0x48c1ee8137016a 0x3400080f90412 0x7b2003c0190006 0x484001401f821e) (w 0x7c09b404b801a 0xc00c80070096 0xe006800101f2 0xfc08c82b50679)))) (q (q (q (w 0x6613a802b000f 0xfa00fc0510275 0x4d4034811904de 0xb4406180f90276) (w 0x3e416880190622 0x417e8311001a 0x7a00cc0030412 0xe7a00fc00d07ba)) (q (w 0x43a015c00d01f2 0x7c182802b00b2 0x407c80030032 0x26409a4001801a) (w 0xd72001c0c5006a 0x4d400cc1f5006e 0x1a400080c5003f 0x32015c00d0122))) (q (q (w 0x4740374037866a 0x5c03982610212 0x2a4005808302a6 0xa7c1c8802f0156) (w 0xbd41498277054a 0xbfc16382af0636 0xdc05a825705a6 0x9bc032805f009a)) (q (w 0x1a401581810412 0xac053800d0122 0x2ac05a801e8017 0x47c085810900e6) (w 0xab418680030632 0xa4416882c505e2 0x7440ea82068007 0x52c0f5830f03de)))))) (q (q (q (q (q (w 0x58c043807100ee 0x87c05480ab0722 0xc18980bb030a 0xa4413a82a300aa) (w 0x2c17e82c505a2 0x244032806904de 0xe00682090002 0x1a4099818b0069)) (q (w 0x92409781f3062e 0x3400180ff0002 0x3400180ff04a2 0xec415d81de8007) (w 0xeac04981f50356 0x3141db80ff0242 0x2e001800d0002 0x4d41d581ab0815))) (q (q (w 0x43c04040178242 0x6ac1d3840b0272 0x409083ab034e 0xe0058003001a) (w 0x3e4002809d0031 0x1600680010006 0x3bc1cd80490011 0x3c402e83c88013)) (q (w 0x5ec08482ce8017 0x5ec147401984de 0x4fc00480cb0032 0x2641ae81d302c6) (w 0x1408c81810142 0x4ec034826f00ca 0xc07c8209013a 0xc4a00cc00d0002)))) (q (q (q (w 0x4a400c801f80ea 0x2a002c00d000a 0x74c09f80090786 0x9bc04b809f0816) (w 0xdec09a8069016a 0x41048005026e 0x5c006800301f2 0x3400180f90002)) (q (w 0xe03881448003 0xc2a002c05b048d 0x7c2004c28b033a 0x22c194400b80ce) (w 0x4a41de400d85ae 0xe0406e8038802f 0xae06f81ce8033 0x542017c40300f5))) (q (q (w 0xfc41c14037838e 0x2f409a403f8516 0x8fc2084049824e 0xb3404a82ea8097) (w 0xa82026c2e705ca 0x5d40bc402b8056 0x9a2027c1730816 0x96c174405183e6)) (q (w 0x94c180405384ae 0x94c188405785fa 0x414104808b018e 0xbf4126830280b3) (w 0x7e053801e80b7 0x93419584030665 0xac14c405d84ae 0x31403e402b8086))))) (q (q (q (q (w 0x17e1c9829c8087 0x18605780110161 0x176129805d0661 0x7e4205809d02ad) (w 0x8c405f801880c7 0x6610783990416 0x2fc10483770679 0x6240098269016a)) (q (w 0xb8402982db0032 0x9541278243044e 0x2fc0004019859a 0x4c134815b0202) (w 0x3dc01b406585b6 0x1004026828101ea 0x13c05f82090002 0x854172814902de))) (q (q (w 0xafc032820f0732 0xbac15582db0476 0x91c170805304ae 0x9541278243044e) (w 0x641734037859a 0x4c1348063006e 0x93c170805305b6 0x6612a824f0456)) (q (w 0xb6c00c81a7022d 0x93c12382e100a6 0x34401082e68033 0x88c0c482eb006a) (w 0x93c12a8221044e 0x86170805305b6 0x415e8011015d 0x9040c982370202)))) (q (q (q (w 0x26416d80df0042 0xb9409282cd013a 0x954170805303fe 0xf82008c24f0032) (w 0x14c04e826905b6 0x86127801905c2 0xd403883d305cd 0x8c40c482eb0072)) (q (w 0xafc01082270446 0x83417281d50022 0x26404e812503fe 0xb6c00c82e100a6) (w 0x641c38255049e 0x4612782e100a6 0x83c10a809d0025 0xc4c179824f04aa))) (q (q (w 0x66008825b04b2 0x9540eb83bb061d 0x640bf82590626 0x9d417e82a3060a) (w 0xd12010c01104b6 0xc440d38117067a 0x2fc03182470412 0x8410680b5013a)) (q (w 0xbcc12782750052 0xbf415182590626 0x89c0c4801104b6 0x6412c831305e6) (w 0x4412d8255049e 0x90404e804a8033 0xbcc18980190486 0x93c008825b04b2))))))) (q (q (q (q (q (q (w 0x6606883928023 0x93c008808905c1 0x840fe80528043 0x4a008c24f0022) (w 0x6a010c1f30676 0x6e0468121017a 0xec2014c1210021 0xb2a01ac09f0456)) (q (w 0x1fc12440378806 0x484074404b8022 0x1361fc80bd011a 0xa8a010c0510041) (w 0x1aa027c2a504ae 0xf741cf809f000a 0xc2a002c125030e 0xc641548009007e))) (q (q (w 0xf7406180048013 0xfe0e583fc800b 0x14612483e5003d 0x1406a80fb0095) (w 0x16028804d0002 0x4841ba404b871a 0x160258249000a 0x942025c1fd04a1)) (q (w 0x2f4094804b003a 0x12e124825305f2 0xd7408581e10651 0xf1c02a81c902f6) (w 0xc8c0ea817f0062 0x83c16b82970552 0x16c1268269041a 0x940388079003e)))) (q (q (q (w 0x264050836f015e 0xf9c024813b0232 0x1402580fb075e 0x5341824031817a) (w 0x96012817f05fa 0xc3c012820f0329 0x3c050836f0632 0x2f407d83af07ce)) (q (w 0x944007c03105e6 0x92409480ea804b 0xc417980bd0093 0x102a007c00f004a) (w 0x61409383af04da 0xc4c07d839f00d6 0xa8c10482fd005a 0xc62012c00f0002))) (q (q (w 0x4d4148812907d2 0xa8c01280c30016 0xc4400282d101f6 0x3c10482d107aa) (w 0x1c1884031800a 0x9d41518027004a 0x82408c83af0186 0x3c00282d101f6)) (q (w 0x9d405d8144800f 0x46c1a9803e804b 0x15418c835f0622 0xa4409480990142) (w 0x94061800b026a 0xc4c00282d10412 0x3b4038800f0702 0x3ec00380310196))))) (q (q (q (q (w 0xfa415140078546 0x7fc14883810196 0x28c09a8319024e 0x141688007018a) (w 0x22003c0fb001e 0x314051813503fe 0x3c003824d0002 0xc01c400981f6)) (q (w 0x27c061822b04ee 0x7c09483af016a 0x82400382570012 0xe07d8005001e) (w 0xc00482570549 0x161288003800e 0x14003c0c50091 0x1a004c00305e6))) (q (q (w 0x24129800505f2 0x94c16840038006 0x16a002c0c700b2 0xf12003c0570806) (w 0x17400840098446 0x3e11182188017 0xb12003c0070021 0xa8a012c2c704ae)) (q (w 0x67c1c24031846a 0x10141c783608073 0xf7c0bb8378807f 0x9dc01382a48093) (w 0x94c12680b28097 0x2c18a404d8022 0xa2420182868017 0x934145825304ae)))) (q (q (q (w 0x44c065805e80a3 0xc16080f3011a 0x48c18481350036 0x38c012401b817a) (w 0xc015834f0196 0x26c01d80ff005e 0xf6c04b813501e6 0xa12015c0030246)) (q (w 0xe4c027403b80a2 0x26c08a4051804a 0xf6c01581110246 0x88c1f5402b8006) (w 0x48c001833f012e 0x600d800080a7 0x3cc081840300a1 0x14c08980cb00da))) (q (q (w 0xc24091802b0002 0x95c1e640018006 0x82400284030172 0x9e42018276800b) (w 0xce413a825304ae 0x13200dc209000a 0x32015c31104ae 0x4400282d1049a)) (q (w 0x16015808b014a 0x42006c25d0225 0xd409c404d8742 0x13400f82510246) (w 0x21c0088003000a 0x44000801e806b 0xc8a028c005009b 0x42029c30f049a)))))) (q (q (q (q (q (w 0x15e028800507a2 0x15c07981310019 0xd404380050022 0xbb41268036800b) (w 0x360088003058a 0x3400280470611 0x361ab800580a2 0x3420180050061)) (q (w 0x42002c01100a2 0x934165400d8076 0xd60088003058a 0xd5a01bc0c50021) (w 0x4420180a50036 0x6e06480b50002 0x8a01dc037003d 0x36400480110006))) (q (q (w 0x4400182510012 0x78a004c03b006e 0xe4c1ab402383de 0xc20182ed0612) (w 0x4409a80f30196 0x78c00740378012 0x7bc02680d7007a 0x944001802b0456)) (q (w 0x406c400f8022 0x140018037001e 0xdb401a400f8022 0x92407f800d0062) (w 0x32c008813501e6 0x1a004c00f0012 0x442018357005a 0xc4016805a801f)))) (q (q (q (w 0xb52007c00f006f 0x41a01dc2d104a6 0x32c0048119000a 0x4409184030076) (w 0x7fc029403b8012 0xd4124836700ee 0xb4412682d6807b 0xa60148008808f)) (q (w 0xec014803d008d 0x3e0158009001e 0x3c0088129003d 0x8c10640098012) (w 0xc0eb8015018a 0xdc056400f8022 0x924007805300ee 0xd405280050056))) (q (q (w 0x14135835a801f 0xbe200ac00305da 0x42011c2f304a6 0xb41ab40298252) (w 0x8c0fe8012805b 0x4e00884030052 0xde0aa80710159 0xc2401b814d06b5)) (q (w 0x1c002817f0026 0x4e00780110806 0x3c00884030029 0x7641b28210802b) (w 0x4e00a8013000a 0x440078213005d 0x8c0c88032802b 0x78c00884030052))))) (q (q (q (q (w 0x1400980150016 0x4e007802b0012 0x74008801b001d 0xa4016801303de) (w 0x4400784030046 0x95c1684007800e 0x95c148400f85a6 0x95c02540138526)) (q (w 0x56027802704ea 0x2a200dc0c30021 0x1c002801b002a 0x68c1224005816a) (w 0x101400540158686 0xc2402280150037 0x3fc0068375001e 0x44002813501e6))) (q (q (w 0xc01280070012 0x4409480070022 0x140038250800b 0xbea002c007003e) (w 0x4d2003c2f3049a 0x3140fa81c30236 0x75c1188149044a 0x100c003800503ba)) (q (w 0x3141d140098022 0x1400480158022 0x5c41ae81348013 0x31400a80430462) (w 0x1400481470022 0x260088403000e 0x1409a80990751 0x75415c8011018a)))) (q (q (q (w 0xf7c0298077002a 0xd400281f5018a 0x2a013c0110806 0x85c0d4804701c2) (w 0x1dc01380f30572 0x541ef81d500a6 0xd400480c503ea 0x1400880030806)) (q (w 0x13c07980188013 0xc240128063026a 0x4a4000800f0006 0x1400b82230016) (w 0x6004801f0022 0x4401480c50041 0x412880050492 0x304011801c8003))) (q (q (w 0x44000820904a2 0x8aa002c25103fa 0x394005807107de 0x2f40078055007e) (w 0x3fc006804101e6 0x94000820907ce 0x4400180050806 0x6cc0e0801a8013)) (q (w 0x13400780090026 0x3cc07f800d0082 0x824001802507ce 0x4400284030002) (w 0x440028403009e 0x924002c0110252 0x3e00280308013 0x182009c005003d))))))))) (q (q (q (w 0x410480c10006 0x7fc09a40158022 0x3402080e501e6 0x540eb80490072) (w 0x2bc038800f0012 0x4400082090182 0x7c0028007006a 0xc0964007800a)) (q (w 0xd441068231011a 0x26c1ef816d0132 0x2400980110182 0x1c0008209011e) (w 0x23420280468007 0x3fc006804101e6 0x824003809906a2 0x2401a80110002))) (w 0xc0054001800a 0x1401880130002 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640041 : (runProg 5 (evenMask 217) (s1640041,get4 s1640041 0) p1640041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h64 h86 h95 h109 h111 h123 h125 h128 h143
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1640041 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 Z2799 86),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z967 u81 81) u84 84),Z3925,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z4112 u103 103),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2019⟩,⟨⟨Z249,Z2965,Z249,Z249⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z3970 u79 79) u107 107),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u86 Z1528 86),Z4156,(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2269⟩,⟨⟨Z518,(R (R Z3224 u125 125) u128 128),Z518,Z518⟩,⟨Z1217,Z4037,Z1217,Z1217⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z780,Z3352,Z780,Z780⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z4070 u112 112),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,(R u98 Z1841 98),Z2719⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2897,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1037,Z3938,Z1037,Z1037⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z4122 u107 107),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,Z2053⟩,⟨⟨Z309,(R (R Z3013 u90 90) u114 114),Z309,Z309⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z3980 u79 79),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u86 Z1541 86),Z4161,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u111 (R u109 Z2313 109) 111)⟩,⟨⟨Z541,(R u64 (R u63 Z3265 63) 64),Z541,Z541⟩,⟨Z1228,Z4048,Z1228,Z1228⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨Z820,Z3817,Z820,Z820⟩,⟨Z1369,Z4075,Z1369,Z1369⟩,(R u109 Z1886 109),(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2910 u119 119) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R Z3952 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1490,(R Z4136 u112 112),Z1490,Z1490⟩,(R u98 Z2151 98)⟩,⟨⟨Z388,Z3112,Z388,Z388⟩,⟨(R (R Z1179 u95 95) u119 119),Z4013,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1644,Z4165,Z1644,Z1644⟩,(R u109 Z2363 109)⟩,⟨⟨Z612,(R u64 (R u63 Z3269 63) 64),Z612,Z612⟩,⟨Z1248,(R Z4056 u112 112),Z1248,Z1248⟩,(R (R Z1794 u103 103) u107 107),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z917,Z3903,Z917,Z917⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4085 u112 112),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z1932 98),(R Z2779 u22 22)⟩⟩,⟨⟨⟨(R Z218 u133 133),(R (R Z2959 u123 123) u125 125),(R Z218 u133 133),(R Z218 u133 133)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z3964 u79 79),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1500,(R Z4140 u112 112),Z1500,Z1500⟩,(R u98 Z2160 98)⟩,⟨⟨(R u65 Z446 65),(R (R Z3122 u123 123) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,Z4030,Z1190,Z1190⟩,(R (R Z1656 u95 95) u128 128),(R u64 Z2452 64)⟩,⟨⟨(R Z665 u79 79),(R u64 (R u63 Z3273 63) 64),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z4065,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u98 Z1828 98),Z2679⟩,⟨⟨Z961,Z3916,Z961,Z961⟩,⟨Z1426,Z4100,Z1426,Z1426⟩,(R u98 Z1948 98),(R u86 Z2788 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z973 18),(R Z3929 u107 107),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z4113 u103 103),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2020⟩,⟨⟨(R Z295 u66 66),Z2992,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u86 Z1126 86),(R (R Z3972 u79 79) u112 112),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1530,Z4157,Z1530,Z1530⟩,(R u111 (R u109 Z2303 109) 111)⟩,⟨⟨Z519,(R (R Z3225 u125 125) u128 128),Z519,Z519⟩,⟨(R u86 Z1222 86),(R Z4039 u107 107),(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z814,Z3488,Z814,Z814⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z4071,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,Z1852,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2906 u119 119) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z3939,Z1038,Z1038⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z4123 u107 107),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,Z2056⟩,⟨⟨Z310,(R (R Z3015 u90 90) u114 114),Z310,Z310⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z3987,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1542,Z4162,Z1542,Z1542⟩,(R u111 (R u109 Z2317 109) 111)⟩,⟨⟨Z546,(R u64 (R u63 Z3266 63) 64),Z546,Z546⟩,⟨Z1235,Z4049,Z1235,Z1235⟩,Z1746,Z2624⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z3866,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1381,Z4076,Z1381,Z1381⟩,(R u109 Z1898 109),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2912,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),Z3957,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4137 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2154 98)⟩,⟨⟨Z394,(R (R Z3118 u123 123) u128 128),Z394,Z394⟩,⟨(R (R Z1180 u95 95) u119 119),Z4019,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1649,Z4166,Z1649,Z1649⟩,(R u109 Z2365 109)⟩,⟨⟨Z616,(R u64 (R u63 Z3270 63) 64),Z616,Z616⟩,⟨Z1273,Z4061,Z1273,Z1273⟩,(R u34 Z1803 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z922,(R Z3906 u103 103),Z922,Z922⟩,⟨Z1394,(R Z4086 u112 112),Z1394,Z1394⟩,(R u98 Z1936 98),Z2781⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2960 u123 123) u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z3966 u79 79),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1503,Z4145,Z1503,Z1503⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z449 65),Z3177,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1192,Z4032,Z1192,Z1192⟩,(R (R Z1657 u95 95) u128 128),Z2488⟩,⟨⟨Z701,(R u64 (R u63 Z3274 63) 64),Z701,Z701⟩,⟨(R (R Z1285 u81 81) u90 90),Z4066,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u98 Z1836 98),Z2681⟩,⟨⟨Z963,Z3917,Z963,Z963⟩,⟨Z1427,Z4102,Z1427,Z1427⟩,(R (R (R Z1982 u47 47) u55 55) u167 167),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z2874 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z981 18),(R Z3931 u112 112),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1447,(R (R Z4115 u107 107) u112 112),Z1447,Z1447⟩,Z2021⟩,⟨⟨Z300,Z2994,Z300,Z300⟩,⟨Z1129,(R Z3977 u79 79),Z1129,Z1129⟩,⟨(R u86 Z1535 86),Z4158,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u111 (R u109 Z2304 109) 111)⟩,⟨⟨Z522,(R (R Z3226 u125 125) u128 128),Z522,Z522⟩,⟨(R u86 Z1223 86),(R Z4041 u112 112),(R u86 Z1223 86),(R u86 Z1223 86)⟩,(R u98 Z1731 98),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨Z815,Z3489,Z815,Z815⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z4073,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,Z1855,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2907 u119 119) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1051 86),Z3946,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z4133 u112 112),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,(R (R Z2059 u103 103) u112 112)⟩,⟨⟨Z320,(R (R Z3016 u90 90) u114 114),Z320,Z320⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z3999 u112 112),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R u86 Z1546 86),Z4163,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R u109 Z2327 109) u125 125)⟩,⟨⟨Z565,(R u64 (R u63 Z3267 63) 64),Z565,Z565⟩,⟨Z1236,Z4050,Z1236,Z1236⟩,Z1763,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R (R Z827 u79 79) u112 112),Z3868,(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1389 u95 95) u123 123),Z4077,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R Z1901 u103 103),(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1075 u81 81),Z3959,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4138 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u98 Z2157 98)⟩,⟨⟨Z399,(R (R Z3119 u123 123) u128 128),Z399,Z399⟩,⟨Z1182,Z4021,Z1182,Z1182⟩,⟨(R (R Z1654 u95 95) u128 128),Z4167,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2374⟩,⟨⟨Z621,(R u64 (R u63 Z3271 63) 64),Z621,Z621⟩,⟨Z1274,Z4063,Z1274,Z1274⟩,(R u98 Z1826 98),Z2647⟩,⟨⟨Z934,(R Z3909 u112 112),Z934,Z934⟩,⟨Z1397,Z4095,Z1397,Z1397⟩,(R u98 Z1942 98),(R u86 Z2783 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2961 u123 123) u125 125),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z3968 u79 79),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1506,Z4149,Z1506,Z1506⟩,Z2230⟩,⟨⟨(R u65 Z452 65),Z3220,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1210 86),Z4033,(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u98 (R u65 Z1689 65) 98),Z2499⟩,⟨⟨Z712,Z3317,Z712,Z712⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4067 u103 103),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u98 Z1837 98),Z2690⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z3919 u79 79),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1430,(R (R Z4105 u103 103) u112 112),Z1430,Z1430⟩,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u86 Z2794 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z2882 u55 55) u184 184),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z3936,Z1023,Z1023⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z4120 u107 107),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩,Z2031⟩,⟨⟨Z308,Z3003,Z308,Z308⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z3979 u79 79),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u86 Z1540 86),Z4160,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u111 (R u109 Z2306 109) 111)⟩,⟨⟨Z531,(R (R Z3227 u125 125) u128 128),Z531,Z531⟩,⟨(R u86 Z1224 86),Z4046,(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z817,Z3496,Z817,Z817⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z4074,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,Z1868,(R (R Z2747 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2909 u119 119) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1053 86),(R Z3949 u103 103),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1478,(R Z4135 u112 112),Z1478,Z1478⟩,(R Z2114 u107 107)⟩,⟨⟨(R Z378 u136 136),Z3111,(R Z378 u136 136),(R Z378 u136 136)⟩,⟨(R (R Z1177 u95 95) u119 119),Z4009,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1627 u31 31) u160 160),Z4164,(R (R Z1627 u31 31) u160 160),(R (R Z1627 u31 31) u160 160)⟩,(R u109 Z2361 109)⟩,⟨⟨Z598,(R u64 (R u63 Z3268 63) 64),Z598,Z598⟩,⟨Z1247,(R Z4053 u103 103),Z1247,Z1247⟩,Z1764,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z3897 u79 79),(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1390 u95 95) u123 123),Z4078,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z1905,Z2753⟩⟩,⟨⟨⟨(R Z165 u2 2),Z2947,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z3960,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4139 u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u98 Z2158 98)⟩,⟨⟨(R u65 Z440 65),(R (R Z3120 u123 123) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1188,(R Z4025 u112 112),Z1188,Z1188⟩,(R (R Z1655 u95 95) u128 128),Z2375⟩,⟨⟨(R u109 Z664 109),(R u64 (R u63 Z3272 63) 64),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1282 u81 81) u90 90),Z4064,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u98 Z1827 98),Z2678⟩,⟨⟨Z935,Z3914,Z935,Z935⟩,⟨Z1402,Z4096,Z1402,Z1402⟩,(R u98 Z1943 98),Z2787⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z2964 u123 123) u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z3969 u79 79) u103 103),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1510,Z4154,Z1510,Z1510⟩,Z2265⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3223,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1212 86),Z4035,(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u98 (R u65 Z1692 65) 98),Z2525⟩,⟨⟨Z777,Z3328,Z777,Z777⟩,⟨Z1341,(R Z4068 u107 107),Z1341,Z1341⟩,(R u98 Z1839 98),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z3923,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1439,(R Z4110 u103 103),Z1439,Z1439⟩,Z2011,(R u86 Z2795 86)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640041 ok1640041)
