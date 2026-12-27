import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 101717107875993) (lf 3211559) (lf 17314234378)) (node (lf 118208171548823) (lf 129207314784459) (lf 85771570872336) (lf 118208171548823)) (node (lf 2214830097) (lf 729113) (lf 2214830097) (lf 2214830097)) (node (lf 1360113478899417102) (lf 15906726093) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 110512261177481) (lf 103366643826842) (lf 3440961) (lf 110512261177481)) (node (lf 7969822190145161560200) (lf 183623811153934) (lf 86871887822876) (lf 7969822190145161560200)) (node (lf 1482925) (lf 1810525) (lf 1482925) (lf 1482925)) (node (lf 97318457376912) (lf 2007157) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 11745353871) (lf 175925887369248) (lf 3359063) (lf 11745353871)) (node (lf 1286173) (lf 133055538430163) (lf 126456051843126) (lf 1286173)) (node (lf 1035927981531660455) (lf 193520221224992) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4094074901) (lf 2007261) (lf 4094074901) (lf 4094074901))) (node (node (lf 5570256915) (lf 5436416071) (lf 3506535) (lf 5570256915)) (node (lf 88521357582479) (lf 1540279456911376406) (lf 1982578) (lf 88521357582479)) (node (lf 1400875) (lf 127008761233574) (lf 1400875) (lf 1400875)) (node (lf 101717107859607) (lf 3383707) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 1237135) (lf 101716906541208) (lf 3457327) (lf 1237135)) (node (lf 12282224791) (lf 6241755211) (lf 119856431841296) (lf 12282224791)) (node (lf 270361) (lf 119311240331416) (lf 270361) (lf 270361)) (node (lf 96768768688294) (lf 7852679251) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 95118293082253) (lf 4094124085) (lf 3547567) (lf 95118293082253)) (node (lf 32437673631771) (lf 663625) (lf 1277980) (lf 32437673631771)) (node (lf 1324087980348211239) (lf 6241820701) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 11289920815357093109778) (lf 16443662517) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 6493974569610265067656) (lf 1679561) (lf 3539287) (lf 6493974569610265067656)) (node (lf 121506572230805) (lf 7852433429) (lf 119859250413626) (lf 121506572230805)) (node (lf 2751782921) (lf 194621209395299) (lf 2751782921) (lf 2751782921)) (node (lf 12148170901) (lf 134156258083004) (lf 12148170901) (lf 12148170901))) (node (node (lf 117108525703317) (lf 5973286921) (lf 3482023) (lf 117108525703317)) (node (lf 87971601760398) (lf 118761685926038) (lf 87971601760398) (lf 87971601760398)) (node (lf 102266259734699) (lf 15638249672) (lf 102266259734699) (lf 102266259734699)) (node (lf 828762948696850582) (lf 3490073) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1630359) (lf 4094124059) (lf 3309875) (lf 1630359)) (node (lf 84628054252200188107210772) (lf 15906480331) (lf 86871619387416) (lf 84628054252200188107210772)) (node (lf 88521357598865) (lf 6241869851) (lf 88521357598865) (lf 88521357598865)) (node (lf 1450033) (lf 134706483716307) (lf 1450033) (lf 1450033))) (node (node (lf 25840603766799) (lf 12685107381) (lf 3293509) (lf 25840603766799)) (node (lf 50031738740763) (lf 47834460741651) (lf 119857371365406) (lf 50031738740763)) (node (lf 127005338443943) (lf 121510733455517) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213631667) (lf 206715971371064) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674638256168252850312) (lf 1630279) (lf 3440993) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 14295916693) (lf 128657222615126) (lf 8117414157133615939724)) (node (lf 11879653543) (lf 16242262243) (lf 11879653543) (lf 11879653543)) (node (lf 16443187381) (lf 3285391) (lf 16443187381) (lf 16443187381))) (node (node (lf 30238650343447) (lf 15638012103) (lf 3375481) (lf 30238650343447)) (node (lf 2214846493) (lf 1777753) (lf 2214846493) (lf 2214846493)) (node (lf 11879686315) (lf 130307900334283) (lf 11879686315) (lf 11879686315)) (node (lf 3825655861) (lf 3473695) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 10268844169) (lf 103916399648923) (lf 3506487) (lf 10268844169)) (node (lf 6789122479188201341064) (lf 14027432077) (lf 119856968712216) (lf 6789122479188201341064)) (node (lf 88521156264080) (lf 120960977617098) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318524526737) (lf 134156727894226) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 3154239499) (lf 851282596235411612) (lf 3457359) (lf 3154239499)) (node (lf 120409073901723) (lf 133605361361107) (lf 1425454) (lf 120409073901723)) (node (lf 12282355879) (lf 14832803997) (lf 12282355879) (lf 12282355879)) (node (lf 3825639475) (lf 942139) (lf 3825639475) (lf 3825639475))) (node (node (lf 1812127763) (lf 14430052551) (lf 3162467) (lf 1812127763)) (node (lf 1288047087694594070) (lf 14832803989) (lf 1785946) (lf 1288047087694594070)) (node (lf 15637815465) (lf 127008828350631) (lf 15637815465) (lf 15637815465)) (node (lf 1396146674501730326) (lf 3449251) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 47830836371475) (lf 15638012041) (lf 3187075) (lf 47830836371475)) (node (lf 2214846481) (lf 5973401673) (lf 2214846481) (lf 2214846481)) (node (lf 11879686285) (lf 129758144512202) (lf 11879686285) (lf 11879686285)) (node (lf 466997) (lf 3195173) (lf 466997) (lf 466997))))) (node (node (node (node (lf 1171593) (lf 101717040857256) (lf 3309863) (lf 1171593)) (node (lf 12282175639) (lf 14631403723) (lf 86871082516496) (lf 12282175639)) (node (lf 270365) (lf 119311441764505) (lf 270365) (lf 270365)) (node (lf 1360113478899384334) (lf 15906726061) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 1812062219) (lf 103366643761306) (lf 3473729) (lf 1812062219)) (node (lf 1269787) (lf 183623811121166) (lf 100066027552796) (lf 1269787)) (node (lf 12081004712) (lf 6241869909) (lf 12081004712) (lf 12081004712)) (node (lf 97318323159184) (lf 7852679221) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 82209907429036952849072136) (lf 175925618933792) (lf 3424599) (lf 82209907429036952849072136)) (node (lf 51131384569877) (lf 1744981) (lf 128655075131446) (lf 51131384569877)) (node (lf 1384489) (lf 193520221159456) (lf 1384489) (lf 1384489)) (node (lf 7852236853) (lf 2007229) (lf 7852236853) (lf 7852236853))) (node (node (lf 29139004497941) (lf 4899528713) (lf 3539303) (lf 29139004497941)) (node (lf 720663361889681550) (lf 1540278906820018198) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 102816082665643) (lf 1908841) (lf 102816082665643) (lf 102816082665643)) (node (lf 100617327796375) (lf 3326217) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 1368207) (lf 1531963) (lf 3506479) (lf 1368207)) (node (lf 14429708439) (lf 6241787981) (lf 128652524994576) (lf 14429708439)) (node (lf 270353) (lf 1794139) (lf 270353) (lf 270353)) (node (lf 96768768688270) (lf 7852679219) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 112710479126669) (lf 4094124061) (lf 3178821) (lf 112710479126669)) (node (lf 50029859676187) (lf 663569) (lf 100066161770526) (lf 50029859676187)) (node (lf 1324114368627277863) (lf 6241755165) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 102816619602099) (lf 134706416484532) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674566190327676371080) (lf 1745097) (lf 3244381) (lf 7674566190327676371080)) (node (lf 121506572230797) (lf 14564368595) (lf 128655343566906) (lf 121506572230797)) (node (lf 3288670217) (lf 133606435250403) (lf 3288670217) (lf 3288670217)) (node (lf 16443154611) (lf 3162371) (lf 16443154611) (lf 16443154611))) (node (node (lf 116560313417877) (lf 7047028745) (lf 3309941) (lf 116560313417877)) (node (lf 87421510402190) (lf 972895731106496662) (lf 87421510402190) (lf 87421510402190)) (node (lf 128654538801323) (lf 15638249640) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352037526) (lf 3522841) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1630375) (lf 3959840795) (lf 3326259) (lf 1630375)) (node (lf 84628054252200188107210760) (lf 13758980237) (lf 100065759117336) (lf 84628054252200188107210760)) (node (lf 88521223381137) (lf 6107586587) (lf 88521223381137) (lf 88521223381137)) (node (lf 3288719405) (lf 134706483716275) (lf 3288719405) (lf 3288719405))) (node (node (lf 2080514063) (lf 12685107373) (lf 3342661) (lf 2080514063)) (node (lf 102815008792731) (lf 12470512453668838203410) (lf 126454441230366) (lf 102815008792731)) (node (lf 12282306727) (lf 14832853197) (lf 12282306727) (lf 12282306727)) (node (lf 102266796671155) (lf 206715166064696) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 7674638256168252833928) (lf 5839069255) (lf 3490145) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 14832836821) (lf 1753174) (lf 8117414155484147122316)) (node (lf 12416524455) (lf 1892455) (lf 12416524455) (lf 12416524455)) (node (lf 1499191) (lf 3293443) (lf 1499191) (lf 1499191))) (node (node (lf 47830836387863) (lf 14564335817) (lf 3424633) (lf 47830836387863)) (node (lf 2214846489) (lf 5973401673) (lf 2214846489) (lf 2214846489)) (node (lf 12684992683) (lf 130307900334251) (lf 12684992683) (lf 12684992683)) (node (lf 3825655833) (lf 3490079) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 11342651529) (lf 103916399583387) (lf 3522871) (lf 11342651529)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 126454038577176) (lf 7969714099905612644488)) (node (lf 160532187676712) (lf 120960977617050) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524493969) (lf 134156727894194) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 3154370575) (lf 4094107697) (lf 3490127) (lf 3154370575)) (node (lf 102265185861787) (lf 133605361377491) (lf 102266795671606) (lf 102265185861787)) (node (lf 127005875364007) (lf 14832738461) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094074931) (lf 876635) (lf 4094074931) (lf 4094074931))) (node (node (lf 3422740499) (lf 15503794375) (lf 3342691) (lf 3422740499)) (node (lf 1288047087694594062) (lf 1761367) (lf 128658296356966) (lf 1288047087694594062)) (node (lf 15637881001) (lf 127558852821190) (lf 15637881001) (lf 15637881001)) (node (lf 1396146124410372118) (lf 3482023) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 47832447049751) (lf 8560262142083443769480) (lf 3219847) (lf 47832447049751)) (node (lf 270367) (lf 5973401625) (lf 270367) (lf 270367)) (node (lf 15906250925) (lf 129758144512170) (lf 15906250925) (lf 15906250925)) (node (lf 466985) (lf 3260709) (lf 466985) (lf 466985))))) (node (node (node (node (lf 1368201) (lf 101717040857240) (lf 3359023) (lf 1368201)) (node (lf 14429659287) (lf 15705145547) (lf 100065222246416) (lf 14429659287)) (node (lf 2214797329) (lf 119311441666201) (lf 2214797329) (lf 2214797329)) (node (lf 1360112928808026126) (lf 130307833036972) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 5033287691) (lf 102816283967642) (lf 3506497) (lf 5033287691)) (node (lf 17044376608787) (lf 183623408467982) (lf 119857237147676) (lf 17044376608787)) (node (lf 1368103) (lf 6241869901) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 1675403390463148084) (lf 1466419) (lf 1466419))) (node (node (lf 114909770817679) (lf 696397) (lf 3473751) (lf 114909770817679)) (node (lf 121506840682651) (lf 6241820755) (lf 1490998) (lf 121506840682651)) (node (lf 3288670247) (lf 193519952724000) (lf 3288670247) (lf 3288670247)) (node (lf 12416622771) (lf 1941725) (lf 12416622771) (lf 12416622771))) (node (node (lf 46731190542357) (lf 7047094345) (lf 3211625) (lf 46731190542357)) (node (lf 87971601793174) (lf 119311441748167) (lf 87971601793174) (lf 87971601793174)) (node (lf 129205167038635) (lf 7047274569) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 3457297) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1630351) (lf 4094124083) (lf 3522863) (lf 1630351)) (node (lf 14429905047) (lf 14027432139) (lf 1179664) (lf 14429905047)) (node (lf 88521357631641) (lf 6241869907) (lf 88521357631641) (lf 88521357631641)) (node (lf 96768768655502) (lf 7718199347) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 112161730035853) (lf 4094074909) (lf 3195205) (lf 112161730035853)) (node (lf 32437673615379) (lf 14027423944) (lf 102265185058846) (lf 32437673615379)) (node (lf 100617059377319) (lf 12839352759550854397980) (lf 100617059377319) (lf 100617059377319)) (node (lf 133602945179827) (lf 206715971502168) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638247921714299016) (lf 1745101) (lf 3318163) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 1523770) (lf 8117288054694580748428)) (node (lf 7046832169) (lf 15705358563) (lf 7046832169) (lf 7046832169)) (node (lf 12685090997) (lf 3187075) (lf 12685090997) (lf 12685090997))) (node (node (lf 1237015) (lf 14027399367) (lf 3342709) (lf 1237015)) (node (lf 1318945) (lf 118761685827734) (lf 1318945) (lf 1318945)) (node (lf 4094009387) (lf 15638003880) (lf 4094009387) (lf 4094009387)) (node (lf 100617260679318) (lf 3359007) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 891803995751956616) (lf 3959775259) (lf 3359031) (lf 891803995751956616)) (node (lf 119309428007061) (lf 14832771277) (lf 102264782405656) (lf 119309428007061)) (node (lf 88521290514584) (lf 121510733439131) (lf 88521290514584) (lf 88521290514584)) (node (lf 3288719401) (lf 134706483585203) (lf 3288719401) (lf 3288719401))) (node (node (lf 3154255887) (lf 12685107357) (lf 3342667) (lf 3154255887)) (node (lf 120407194837147) (lf 120410953392339) (lf 128653464518686) (lf 120407194837147)) (node (lf 127005875314855) (lf 121510733389981) (lf 127005875314855) (lf 127005875314855)) (node (lf 133053122248883) (lf 942187) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 1812111379) (lf 6912925767) (lf 3514795) (lf 1812111379)) (node (lf 8117414157133615890572) (lf 16443449557) (lf 126458467762266) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 1612345848116297766) (lf 15637749927) (lf 15637749927)) (node (lf 1396146674501828646) (lf 3326211) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 47832447000599) (lf 15638143177) (lf 3449251) (lf 47832447000599)) (node (lf 2214846489) (lf 729175) (lf 2214846489) (lf 2214846489)) (node (lf 11611234445) (lf 130307900137643) (lf 11611234445) (lf 11611234445)) (node (lf 466999) (lf 3522847) (lf 466999) (lf 466999)))) (node (node (node (lf 92919001391241) (lf 102816351084699) (lf 3350935) (lf 92919001391241)) (node (lf 7969822186296669536392) (lf 14832738445) (lf 128653061865496) (lf 7969822186296669536392)) (node (lf 1417385) (lf 120960977551514) (lf 1417385) (lf 1417385)) (node (lf 97318457409704) (lf 134156727763122) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 10671497359) (lf 175925887434800) (lf 3539279) (lf 10671497359)) (node (lf 119857371906203) (lf 119861130461395) (lf 117659958689846) (lf 119857371906203)) (node (lf 15503581351) (lf 995415378645057692) (lf 15503581351) (lf 15503581351)) (node (lf 7852171315) (lf 876603) (lf 7852171315) (lf 7852171315))) (node (node (lf 5570224147) (lf 15503909063) (lf 3424615) (lf 5570224147)) (node (lf 1288047087694561294) (lf 1540279456911474758) (lf 1884262) (lf 1288047087694561294)) (node (lf 15637749897) (lf 127558852821158) (lf 15637749897) (lf 15637749897)) (node (lf 101717107957927) (lf 3514795) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 10671562903) (lf 1663051) (lf 3383707) (lf 10671562903)) (node (lf 2214830105) (lf 729173) (lf 2214830105) (lf 2214830105)) (node (lf 1433647) (lf 129758144315562) (lf 1433647) (lf 1433647)) (node (lf 466969) (lf 3309861) (lf 466969) (lf 466969))))) (node (node (node (node (lf 1630345) (lf 101717040758936) (lf 3440943) (lf 1630345)) (node (lf 118209782161559) (lf 1679437) (lf 102264245534736) (lf 118209782161559)) (node (lf 2214797329) (lf 119311374647496) (lf 2214797329) (lf 2214797329)) (node (lf 97318524510375) (lf 1990771) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 2885902347) (lf 1548349) (lf 3522881) (lf 2885902347)) (node (lf 17044376608779) (lf 663629) (lf 128653330300956) (lf 17044376608779)) (node (lf 56628540203047) (lf 6241869853) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225610018867) (lf 16443662549) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 114910844559503) (lf 178126521466952) (lf 3490135) (lf 114910844559503)) (node (lf 103914386186389) (lf 7852499029) (lf 117660227125306) (lf 103914386186389)) (node (lf 3825541159) (lf 1859683) (lf 3825541159) (lf 3825541159)) (node (lf 12685058227) (lf 1941693) (lf 12685058227) (lf 12685058227))) (node (node (lf 99516339658901) (lf 7047159881) (lf 3285391) (lf 99516339658901)) (node (lf 87971601793166) (lf 118761685926086) (lf 87971601793166) (lf 87971601793166)) (node (lf 129205167055019) (lf 1621353597059530792) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135830) (lf 3424537) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1368215) (lf 4094124075) (lf 3277107) (lf 1368215)) (node (lf 1253401) (lf 14832738507) (lf 85772107743256) (lf 1253401)) (node (lf 88521357631633) (lf 6241869899) (lf 88521357631633) (lf 88521357631633)) (node (lf 96218677297294) (lf 63228563054643) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 1171471) (lf 4094009373) (lf 3227973) (lf 1171471)) (node (lf 32437673615371) (lf 1728595) (lf 117658348077086) (lf 32437673615371)) (node (lf 11745435815) (lf 14832853205) (lf 11745435815) (lf 11745435815)) (node (lf 133603213615283) (lf 206715971502136) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7674638256168252850316) (lf 14228750536) (lf 3375457) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 16443416787) (lf 126458199326806) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 16242229475) (lf 7046897705) (lf 7046897705)) (node (lf 12416622741) (lf 3260675) (lf 12416622741) (lf 12416622741))) (node (node (lf 17044108140563) (lf 14564270279) (lf 3252619) (lf 17044108140563)) (node (lf 18144022470681) (lf 118211594469526) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094042157) (lf 1925227) (lf 4094042157) (lf 4094042157)) (node (lf 1515577) (lf 3440927) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1188989886728962057) (lf 103916399648939) (lf 3424567) (lf 1188989886728962057)) (node (lf 119309428072601) (lf 15906513101) (lf 117657945423896) (lf 119309428072601)) (node (lf 88521290514576) (lf 120410684874907) (lf 88521290514576) (lf 88521290514576)) (node (lf 3288719377) (lf 133605898215603) (lf 3288719377) (lf 3288719377))) (node (node (lf 2080497675) (lf 12684992669) (lf 3359055) (lf 2080497675)) (node (lf 120409073885339) (lf 133605092925651) (lf 1294366) (lf 120409073885339)) (node (lf 15503532199) (lf 14832853149) (lf 15503532199) (lf 15503532199)) (node (lf 133053390684339) (lf 942171) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 3422724115) (lf 127008023060679) (lf 3539297) (lf 3422724115)) (node (lf 1302559) (lf 16443482325) (lf 128657491050586) (lf 1302559)) (node (lf 12416589993) (lf 1612345298024710182) (lf 12416589993) (lf 12416589993)) (node (lf 1396146674501828630) (lf 3350935) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 30238650327059) (lf 14564270217) (lf 3539321) (lf 30238650327059)) (node (lf 2214846481) (lf 5973401625) (lf 2214846481) (lf 2214846481)) (node (lf 12685025453) (lf 129207851638955) (lf 12685025453) (lf 12685025453)) (node (lf 3825655833) (lf 3178789) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 110511187435657) (lf 103366643826858) (lf 3375425) (lf 110511187435657)) (node (lf 7969822190145161576584) (lf 183623811153990) (lf 1245208) (lf 7969822190145161576584)) (node (lf 1482921) (lf 120410617757850) (lf 1482921) (lf 1482921)) (node (lf 97318457409680) (lf 133605831098546) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 11745239183) (lf 175925887434784) (lf 3342675) (lf 11745239183)) (node (lf 119859250970779) (lf 133055269994707) (lf 119858981978166) (lf 119859250970779)) (node (lf 15503646887) (lf 193520221225040) (lf 15503646887) (lf 15503646887)) (node (lf 4094107701) (lf 745531) (lf 4094107701) (lf 4094107701))) (node (node (lf 3422773267) (lf 1646665) (lf 3457383) (lf 3422773267)) (node (lf 1288046537603203086) (lf 1540279456911474710) (lf 1917034) (lf 1288046537603203086)) (node (lf 8560118009301034123400) (lf 127558852591782) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107957911) (lf 3547567) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 100615985504407) (lf 12175328519691929477130) (lf 83572547584016) (lf 100615985504407)) (node (lf 2214830097) (lf 729161) (lf 2214830097) (lf 2214830097)) (node (lf 26941189316623) (lf 129207784521898) (lf 26941189316623) (lf 26941189316623)) (node (lf 101717107974297) (lf 3326245) (lf 101717107974297) (lf 101717107974297))))))
set_option maxRecDepth 65536 in
private def p2568065 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a271c2bb05cd 0x11f41f644e584e6 0x364273c41f07db 0x13ae23a840689d3) (w 0x127a276c47d083d 0xf7c21344ef8602 0x117423a83ee884f 0x90c1ee842489e3)) (q (w 0x28c11044f387e6 0x13de23a847289eb 0x9cc18444f98842 0x13f61a5835a89f7) (w 0x101227fc305049d 0x11d4228450188fa 0x14161a2850388e6 0xec2283c3ed089d))) (q (q (w 0x117a239c3d908e6 0x13b4202445f87b6 0x14260aa836c89db 0xfd2285c28d09c9) (w 0x59c0c743f587be 0x143e0d8821e8a1b 0x144626c83270951 0x144e204846907e1)) (q (w 0xbb228ac22b0951 0xef42644517810a 0x7d40ea44c98776 0x9b413982ec8a33) (w 0x147628980da8a37 0x8fc06d822709e9 0xf841ed841f07e2 0x3721f0c4050812)))) (q (q (q (w 0x6ca202c0f500e2 0x4ec1ae44f5838a 0x114e22a84528a3f 0x11a421c4521884a) (w 0x102c22a843a8873 0xf661ec84168877 0x10ca291c5070685 0x14961ff824707ae)) (q (w 0x102227fc30309fd 0x108c0c183db87b6 0x105623e84148813 0x107a27cc4f90761) (w 0xf7420c4527882a 0x14ae1f981d90a53 0xfbc221c4750885 0x1102297c2e10a5b))) (q (q (w 0xf641f7444188fa 0xfcc29481da8a63 0xf7e1ef840c8a67 0x113a206c333049d) (w 0xf741f945358882 0x6a41e8840e87bb 0x10ac12343d187f6 0x46c1eb83fe87e7)) (q (w 0xfee290824087af 0x6221ffc0b901d5 0x59c1be453782ce 0x10de23e84368a73) (w 0x10e41f8447d889e 0x105e27584168a77 0x135a275c52f01b9 0x132626484cb077e))))) (q (q (q (q (w 0x372265c13b06bd 0x32403544d789e6 0x72403540c985b2 0x60c28980dc85b3) (w 0x81c08f82048a27 0x81e0cb8242840b 0x20429ec10d01c9 0x47409082028a7f)) (q (w 0x150e0ad827a8a83 0x15160e281cd0441 0xfdc2a3c4790795 0x9022a4c11b0002) (w 0x22a5c18109da 0xec21e5c3cd0796 0x49c1ab43cd83ee 0x153e0fa82428a9b))) (q (q (w 0xc64197c32f0819 0x154616a83aa881b 0x154e11f852703ad 0x15560b981770315) (w 0xec22abc1510315 0x65c24645598742 0xc7a2aec4b90ab7 0x11d422e455f8576)) (q (w 0x3c00982ee88bb 0x158e169824e8ac3 0xc6a2b2c26f05d1 0x4840d14567851e) (w 0x15ae08e82088ad3 0x67e0d0811d033d 0x10aa0d0c3a1075d 0x10ae12380010a8e)))) (q (q (q (w 0x7b22a3c3470735 0x6c4112456d8362 0x1496292811a8adf 0xd02010c021049d) (w 0xaec17443fb87f6 0xccc140831c8ae3 0x15d627f85168ae7 0xbba2bbc2f70681)) (q (w 0x149c12145658aca 0x46a2bdc1d70af3 0x6f41c583d187a2 0x138415d84d88afb) (w 0x1322bfc3b9077e 0xb7a14ec295053a 0xc7a2c0c0d90a5a 0x14c406e45678ace))) (q (q (w 0xe541d5458383ae 0x13e411f45858396 0x161e05c822089f3 0x2e418f83770449) (w 0x14d629a83448b13 0x141c1a2458b85c2 0xaac2c6c0db0a0f 0x155c0c7458f8066)) (q (w 0x16461c083788aaf 0xa7a2c9c1b10735 0x111a2cac34508fa 0x14c40eb45298a52) (w 0xb7c29680dc8b2f 0x141e28380d88a5b 0x1ec297c52f01b1 0x166e15483448b33)))))) (q (q (q (q (q (w 0xd72219c433048d 0x1154223459d8026 0x106e214841a888f 0xb9e173801105d1) (w 0x167e009801103d5 0x16860f2800f03cd 0x11aa2d1c07b01b1 0x91c1d28431089a)) (q (w 0x10be217824688d7 0xd822cec59d06b5 0x91a284c35b0a12 0xa0418c44318862) (w 0x169e01e80e88b4b 0xde22d4c07b03ad 0xcc06d45ab8506 0xf4e1e980008067))) (q (q (w 0x21eac3d50001 0xfdc08d4001879e 0xfde1fc811a879f 0x91a08dc3fd0235) (w 0x11d41f34247885a 0xf9623483e487cf 0xfaa1f4c45507d1 0x11e422c43eb8852)) (q (w 0xfde23d83f687f3 0x10ba123c47b048d 0x119c00043fd88de 0xf4e22683d28003) (w 0xf8a214c44d0861 0x107420943e3883a 0xf5620e83d48827 0x163a20ec2cf0b09)))) (q (q (q (w 0x8ac11f40f981f2 0x10be05e8220885b 0x894110817302d5 0x10461e984108863) (w 0x11361cd82cf073d 0x1156152853b01b5 0xf5222cc0b30441 0xdb2233c0dd00f2)) (q (w 0x6942a3446982b6 0x11d6039858088df 0xd9a23cc25d05dd 0xc6223dc3f708ca) (w 0x168a29dc2af04fa 0x3417745478146 0x53e0a783668b0b 0xd9e19c833b049d))) (q (q (w 0x145a2c7c109047d 0xd2c1bc451784ba 0xe9c15b83988b5b 0x16c604382ec8b5f) (w 0xa7a2d9c3a90735 0xf52144c28b0512 0x16d6151829f004a 0xb8402e82b3087e)) (q (w 0xa4414242b385ba 0xeb40a783b0887f 0xff4225832c829f 0xa7c012827e875b) (w 0xa4c02540258546 0xa7e15d82e684ff 0x148611f85210681 0xd8221ac5b50869))))) (q (q (q (q (w 0x16de09f85b584b6 0xd740f5825b08d1 0x2dc110425b86c2 0x16b414785aa88d3) (w 0x97417645ad8696 0x16ee0e381b48b73 0xbb22dec2250446 0xe2c0eb45bf84b2)) (q (w 0x170e12c85748b83 0x17161d481af0735 0x7922e3c2af05b9 0xcc412745c98362) (w 0x22c2dc4331866a 0x173604582ec8b97 0x13922e7c08d0b71 0x1642272c2d3052a))) (q (q (w 0x6d410f45918502 0x174e03880d88ba3 0x88214ac295049d 0x6c42d045d58362) (w 0x36c05384668b43 0x175e20e83c888cf 0xcf2281c5030681 0x1ec06e45d98496)) (q (w 0xb7c18980d88bb7 0x92412683068627 0x17760e381b2860f 0xd122efc3a10739) (w 0xb2c16045e185ea 0xd6c13a85088bc7 0x179603f80e886b7 0x179e13a815906d9)))) (q (q (q (w 0xd32284c34b0a11 0x17a60b3818d027a 0x130a2f5c08b01d5 0x59c11245ed8776) (w 0x17c6007818c8bdf 0x14822f9c34b06fd 0x602290c30103fa 0x2bc1ea44ed89da)) (q (w 0x6541e745f5815a 0xddc0c743cf8326 0x64c0ca811a8bef 0x88c0e382248237) (w 0x17e605b8222838f 0xb2e16a82cb0731 0x88a2fdc03f0319 0xd2c16545fd82ce))) (q (q (w 0x13ae03984ea8bff 0xa461bd82910505 0x11f4150460186fe 0x4c6098818888fb) (w 0xc6a301c0ab01b5 0x3c1764605865e 0x93c169831a8c0f 0xb3414a46098ace)) (q (w 0x6ca14ac31f063a 0x182e1cf83990396 0xe7a306c2bb073d 0x72e15d83990396) (w 0xe7a0b6c16d0a91 0xe6615d81cb0366 0x462307c13b03d5 0x95c1274611812e))))))) (q (q (q (q (q (q (w 0x9d413882ec8c27 0xdf418b82ee84e3 0x2c00683608c2b 0x186612b82ec8c2f) (w 0xd82138c27106d1 0x2240f543698022 0x187616682be8c37 0x187e12782b90c09)) (q (w 0x120a310c3a109f1 0xa8a311c0350076 0x11f41a2462584aa 0x189e03d82de88fb) (w 0xa92314c07b0b05 0x892315c4dd04aa 0x104074462d8172 0x2c0c4462f80fa))) (q (q (w 0x58c09146318316 0x18d604b80e88c67 0xd82281c5030761 0xd2c1ae46378696) (w 0x18ee0e6821e8c73 0x18f60ab81530311 0x156231fc1110b4d 0x8cc2e8455989ee)) (q (w 0x190616682bc8ba3 0xa1618f85670509 0x3aa321c38306f5 0x155411146458082) (w 0x71431d455582c6 0x2c31a86068c77 0x1fc10e81ed0026 0x191e12c83088c6b)))) (q (q (q (w 0x63a324c4370541 0x1912325c1ed043a 0x4e40f646458116 0x15140da82208c9b) (w 0x1946118821e8c9f 0xdfa300c1670c01 0x1040c7465382ce 0xc5618a86408cab)) (q (w 0x17c22fdc12f0bf5 0x9a400b45f18012 0x9a611a85f8802f 0xdb22fcc0b70635) (w 0x13f232bc15b04ea 0x60a27ec27504de 0x9241b646598876 0xbd418084968cb7))) (q (q (w 0x5640aa818c8cbb 0x3be07785d282ab 0x39e073800901c9 0x174e07d810b0905) (w 0x37232fc0670141 0x52400b46618076 0x52603e863e802f 0x148231fc08d0c99)) (q (w 0x242c245218212 0x198e190831a8c9b 0x19961ae85b506d9 0xba230dc1390c35) (w 0x21c0f342cf859e 0x199e0d58122810f 0x29605380a507a9 0x63a334c0b70639))))) (q (q (q (q (w 0x199c0f3466b807e 0x158a336c00f0266 0x9be17482ef04de 0x198a2b1c25d06bd) (w 0x4d43334663855e 0x7aa09ac1e703d6 0x954159466f811a 0x8f6204823c8567)) (q (w 0x125e03d8071092d 0x125c24980730979 0x60421d82a0892f 0x159c137831a8543) (w 0x9cc271426f8576 0xec152426d84da 0x76225ec2550877 0x191c177467180f6))) (q (q (w 0xd541d0846e8c8f 0xf6422e83af0a32 0x594321435589ee 0x190e0b2850e88df) (w 0x8fa339c28106f9 0x7aa33ac1f301e6 0x104c23646778cda 0x6760ab819c8827)) (q (w 0x15aa33cc1b10739 0x7f42c7456b8242 0x19ee05980e68b1f 0x183a2cdc2ff0b35) (w 0x19940ac815b0be2 0x199209dc51f0276 0xf2a0aac35d02aa 0x113415e451f815e)))) (q (q (q (w 0xef426842bd873e 0x1346056851e889b 0x12ba17fc2ff067d 0x5ec1be433f892e) (w 0x7d4251451f82e2 0x104620881a88c1f 0x4940bf818d0971 0x104233ec191005e)) (q (w 0x165c2d1405f80be 0xc342c0441180f6 0x165e12a854c861b 0x162a335c1670cd5) (w 0x94e12982f30552 0x612179c2ab0919 0x7f4249458b8076 0x1d424841fd83ea))) (q (q (w 0x198233fc2db092e 0x6f402f468180e6 0x1a161f081848d07 0x1a1e0cb80350a95) (w 0x8fc0cb81f50909 0xdd421f44858482 0x1a261da84e0887f 0x2ae25480ab09b1)) (q (w 0x10ce19583290865 0x105e0c284170a31 0x18921eac3d50865 0x7aa312c1270cb2) (w 0x90c092865983de 0x149c338468b8306 0xc36188830c8a4f 0x113c1fa84410625)))))) (q (q (q (q (q (w 0xc341a0431388ae 0x8cc321430d8626 0x7fc0d680868627 0x40c08584808c87) (w 0x1a3609f834c8903 0xaca17fc2a905fd 0xeca159c4370882 0x1362347c1f505ea)) (q (w 0xf3a348c4df0776 0xf407143f987f2 0x80c04f40e380fa 0x1a560b881228d27) (w 0xc9e19385230c05 0x148e25a83bd0959 0x12ee25d83bd0985 0x1242261c109093d))) (q (q (w 0x125234bc0fb0212 0xc3234cc499077e 0x123a039c07305ee 0x1282186c0f501e2) (w 0x3f6186849101fa 0xd02186c25509b9 0x2cc111469b89de 0x137c1de84cc8d3b)) (q (w 0x1a8612a84ea8d3f 0x1a82351c0090ad9 0xd6417746a18076 0x1a96126830886b3) (w 0x192622782ab0c91 0x1332226c44d098d 0x191c17444c78afe 0x154416783aa8c8f)))) (q (q (q (w 0x147628e8180859f 0x19322a8c0890b4d 0x74c33f45a78576 0xc9e07883268cff) (w 0x12520b8c17102d5 0x122224ac49d077a 0x14da244c487077e 0x114c1a24537825a)) (q (w 0x1aa615d83188d4f 0x134a1dcc3b90999 0x89c2a546ab85ea 0x6c415e46ad82c2) (w 0x1ac61da84de8d5f 0x128215bc2b70739 0xc6a359c10301f6 0xefc26c46b5866e))) (q (q (w 0x34a35cc4cd0d6f 0xa3c14140d38392 0x8e606082388d77 0x1af615783210631) (w 0x11fa169c2d305cd 0x18ca35fc10b0212 0x1b060c6818f02ae 0x6da361c01305d9)) (q (w 0x47c08e81e9026a 0xada08ec36d0cae 0x19fc19f4135874e 0x7a60938518836f) (w 0x137215bc0b901cd 0xb20f4c4c503d2 0x5e6025805102f2 0x138a19fc1e90971))))) (q (q (q (q (w 0x2417644e38c26 0xeec25a4657801a 0x3ec25a44b18962 0x19d403884e8896b) (w 0x192632483428ceb 0x36233fc1030949 0x16bc19e46c58a56 0x1b1e2d6834b0536)) (q (w 0x16fa2ecc2490bb1 0x181c2da45bf811a 0x197a12bc34b04ae 0x7aa27ac1b309ea) (w 0x7f4121465f8272 0x1b0e361856c8d93 0x88c11081af0c65 0x4fc046856c8c67))) (q (q (w 0x14fe059853e8d97 0xb4a366c0b30bd5 0x64431842d3859a 0xa6c14785388d9f) (w 0xa6e0fa8354851f 0x19e21aac0fb0d09 0x1312166c2cd05ae 0x95a16bc4dd024e)) (q (w 0x14ac330425789fa 0xeec08184a68a57 0x12fe2f684be8d0b 0xe402d82fd0855) (w 0x14640ec83650682 0x105414d84530306 0x107c21084250a02 0xa6e0fa81270486)))) (q (q (q (w 0x14921b2c6850cfd 0xd0417f822d05fa 0xbfe2108451047e 0xbb400386570539) (w 0xbc42be83b0800f 0x764036805b000e 0xbfc27b83d903d2 0x6442ad81950326)) (q (w 0x13740fa81270536 0x1adc14383210952 0x1b3c1214007898a 0xa6e08184a883d3) (w 0xcf414784b9000e 0x1ae434886c705a6 0x1c42e1849e800f 0x137425b81270a56))) (q (q (w 0x12c2147c4c503ea 0x16b4348429d81f6 0xe5c2c242d3878a 0x19ec366822101c2) (w 0x14e425c828f0166 0x1a442d5828306ce 0x1ae411a833b05a6 0x1a5a070c3c5000e)) (q (w 0x3b433d83670b86 0x1c35c833b01c2 0xf141418538800f 0xeec24c40e18676) (w 0x1b2c1a64283893a 0x1c26483c10b26 0xc2404686c2851f 0xbfe100812285a7)))))))) (q (q (q (q (q (q (q (w 0x17641698643010e 0xa3c18982cd0362 0x12da043c0070d72 0x174c311855b0a3a) (w 0x674002800b0092 0x16840b084b90ada 0x2cc06280cb011a 0x3842ea850f0146)) (q (w 0x1ae41898087046a 0x63a003c007051e 0x12e2043c1e30012 0x6dc25540c58316) (w 0x18a426040cb892e 0x36a070c4cf0966 0xa3415641b789ce 0x9c0a3816c83c7))) (q (q (w 0x36c0c1818100b2 0x6fc1fa83df01ba 0x9e21382430482 0x1bc048805501b1) (w 0x109c1ef868a80ab 0x1be0b3855680b3 0x104c0d441478972 0xf64338416d874a)) (q (w 0x744360418187de 0x19e20dfc5a10cf2 0xa3e16f83a1055e 0x79a166c2ab0c91) (w 0x14a417042d383fe 0xcf61fa80da8677 0x181413e80a308a9 0x28c06d43678632)))) (q (q (q (w 0xf1607986748783 0x87a0f4c16703d1 0x13cc06d43df846a 0x9e01d80268827) (w 0xe72215c14d08f5 0x47c0d78633062a 0xf8e1f18432862b 0x91415884350049)) (q (w 0x10dc22082b305ba 0xd1422783bf077a 0x7042a4402584aa 0x154048814b02de) (w 0xc6a02ac0930486 0x5dc09140bb8176 0x52e0e681890c7a 0xfb401980a30445))) (q (q (w 0x52c0c88243083e 0x12dc07b81ef0312 0x1b0401f848d0082 0xce32f81ab0272) (w 0x138401981670d61 0xbfa019c1390ada 0xcc0f6418983fe 0x15411f40338272)) (q (w 0xcc0ab85f080ab 0x2401941c18246 0x6fc157847483ff 0xed42a284e10146) (w 0x134c25b82fb01e6 0x143426f863f0112 0x77c0f081c103fe 0x6fe0c4849f0066))))) (q (q (q (q (w 0x87a0e0c4e9047d 0x77c0df81630296 0x7940a5c03303c2 0x21e01980870272) (w 0x52c344800f0b91 0x21c0b384df0066 0x136405884cc8067 0x84139804c810f)) (q (w 0x8442a54021849e 0x6dc12040b18a3a 0xec058820f042a 0x52e146827e8163) (w 0x19a20dbc53505bd 0x15e428c41bf866e 0x8d434e41df83ea 0x7fe1db84d883cb))) (q (q (w 0x8cc091420f89c2 0x5a120c231042b 0xd0c1a2826307c6 0x114c0c182a30086) (w 0x1094280843707ca 0x5e155841f0846 0x3aa021c23508b1 0xe2416f424580fa)) (q (w 0x9fe07680e884c7 0x65c0188409040d 0x65e10b83c88063 0x126a103c1670971) (w 0x126a146c4b301ea 0x135425984cf00e6 0x3b402485d280e7 0xaae0b3837a8547)))) (q (q (q (w 0xac61fa80d9096d 0xace0a985450245 0x15b217fc07505c1 0x1a8a1a1c0130022) (w 0x5cc159437b8016 0x79c0f685d50ade 0x4842e841738362 0x14e08a80528567)) (q (w 0x98a1dac2f50681 0xad430242638882 0x1ac427043b78496 0xf9612a85c687c7) (w 0x452122c0410489 0x13e027804d0032 0x10262c5803b07c1 0x702211c5a107c5))) (q (q (w 0xa3c1d8443583de 0x108417d844109ee 0x1244257823f083e 0x89c0f780fd086a) (w 0x22411a842307c6 0x15bc051808d0106 0xa3e03683e30a1e 0x132c1e4865b0709)) (q (w 0x16cc0b5834d062a 0xd0c08f81210752 0x1b040b5412187c6 0xf8c1bd842303c2) (w 0xa3c046821b0242 0x20e04184230ad6 0x20c2a286c10861 0x108c0f083e306f6)))))) (q (q (q (q (q (w 0x4862e282088107 0x5d41518409096d 0x8cc287816102e2 0x4e400281230972) (w 0x7bc34685c506f6 0x20c2b68153024a 0x8520b8c42307c6 0x4820bac50f0c76)) (q (w 0x5d434682bd0c6a 0x5cc0a981710172 0xf8c21180830ada 0xa7c35540838d3e) (w 0xd641a6412185e2 0x7b20b8c60d0576 0xef42454175811a 0x1aac0db41e1890e))) (q (q (w 0x5240f041b7889a 0x4240858523092a 0x8d423441e181f6 0x85415b86b2842b) (w 0xa72147c1e101da 0xa3c0f083650086 0xa3e12485c283c3 0x1ca018c0f70061)) (q (w 0xd400b4073851a 0x62e0b3818a802f 0x5a08ec2750239 0x9741a640178202) (w 0x1b415d860d05de 0xf8c2d180d909a6 0x1a0c1d8410183c2 0x8fa13ac0230b52)))) (q (q (q (w 0x197416f8449084e 0x7f411382db03c2 0xe7415782210106 0x1b411083e30786) (w 0x5b2146c04101d6 0x75c0de82c900ae 0x1d40fb83cd0122 0x112420d83eb05f6)) (q (w 0x48a0b6c44108e2 0xd7c1d4818d02b2 0x136c1ce8041027a 0xea4091429d87c6) (w 0x1041ce85e902b2 0x135409e836106be 0xabc12a829d0776 0x5b417082df04a2))) (q (q (w 0x7841c3816305f6 0x12fc03a83e30416 0x195214ec0830172 0x107c20a81d9024a) (w 0x87c11381f3047e 0xa0c25f8075053a 0x784041828d0172 0x894119816a8507)) (q (w 0x1a440b5c0b90b0e 0x9140b542838506 0x5ae34882830172 0x39a141c0b50a79) (w 0x5ac34f428d816a 0xb1c132852482d7 0xecc0a281bb0516 0x7640eb83410762))))) (q (q (q (q (w 0x110420d844f08e2 0xb6c0db82df0892 0x8fc121816f05ea 0x7d416f8449084e) (w 0xbd428141b785ea 0x78415781b684cb 0x12ec0b5852300f6 0xb6c35541b78106)) (q (w 0x8c0dd8548853b 0x189c0b7814500c2 0x168c2ed81d903ae 0xfd420d84410486) (w 0xec423b8471084e 0xe741d0829d09f2 0x7841f181f5036e 0x12ec0b5852300f6))) (q (q (w 0x7d426240618106 0x19820dbc08302df 0xfd42a341bb87ea 0xec411384770442) (w 0x12dc26282f509f2 0xe840f08083036e 0xf8c0b58061073a 0xa8e0c9842a853b)) (q (w 0x176a15bc0830989 0xfd420d847104ea 0x189c2c084490882 0xe1c15b807b05ea) (w 0x18410581e107c6 0x5ac25b829d055e 0x19c2030c08302de 0xb1c1a0416b8cfa)))) (q (q (q (w 0x5341eb846d074a 0x113c23883b30762 0x78412183e3070e 0x183421784c8829b) (w 0x5fc0958353069a 0xfdc1e8840103aa 0xf8c03084d3070e 0x1a440b8818c8257)) (q (w 0xbc09581950972 0x36406d806d00ee 0x6440a683ed082a 0x90c113822d045e) (w 0x18426981e1047e 0x30606b80c107c6 0xdc1a0859b07a9 0x114c06c80db00ee))) (q (q (w 0x30420f842507da 0xaec2ef403783c2 0x82c11584c909f2 0xf8c03084d303c2) (w 0x364036847880ef 0xe841d8847707ea 0xaec306839d069a 0x78403b8037097e)) (q (w 0xf8c041806109a6 0x18414f84d2806f 0xbc434880c187c6 0xaec23c4037806e) (w 0x161c158806d0257 0x24402b83d0829b 0x7640eb8495028a 0x148c095806d0102))))))) (q (q (q (q (q (q (w 0x106c121814d0976 0x8b4117842707d6 0xec427c8477044e 0xd3417883a100ee) (w 0xaec30680c1073a 0x18426981e1070e 0x6dc01b83e30106 0xeec25240378d22)) (q (w 0x15e2648043094e 0x18341a6808b0255 0xf8c03084d300ae 0x12ec080852280af) (w 0x40425140778106 0xfd403b82150942 0xbc41d083b108ee 0x134c15d80c1073a))) (q (q (w 0x6dc1f1808300c2 0xde348803700ae 0xc8417881e10a05 0x30401b80a30636) (w 0x1a4415d839d0742 0x7f41f1806109a6 0xaec060856709fe 0x134c01b80a30d22)) (q (w 0xde1f1808300c2 0x15e04181b10991 0x88a03bc0350919 0x55c2e440838782) (w 0x14aa060c12d0a6e 0xec25b410180e2 0x51612a82dc825b 0x15420a6c1f50aa5)))) (q (q (q (w 0x187418f4171821e 0x1ec259417f863a 0x1d424d41b78982 0x7860a282df0982) (w 0x26a07ac0f50d41 0x1a62115c0190222 0x189426e42758212 0xb7412a81b6853b)) (q (w 0x8d435941b785be 0xade09e818e8563 0x73e04f81cf0135 0xb261f181af006d) (w 0x93a081c103091d 0x83a18ac5ff09fa 0x67c0af405780ae 0x67e2f884b882bf))) (q (q (w 0x134a107c11f0ad1 0x3c1b4431f85ce 0x185c09e815486b3 0x96e09f825a82ab) (w 0xd761ae815b0cc9 0x57613c815d06d9 0x106c121816b0bb5 0xc7a0b5c42707ea)) (q (w 0x189a13cc2f105ea 0x3aa0b5c16b0892 0x22402081390c96 0x6cc2ee80d2863f) (w 0x6ce0fb810081a7 0xd8612a82f505c1 0xd9600780090a19 0xbfa1b4c1f703b1))))) (q (q (q (q (w 0x5441af42fb85f6 0x4f433542ff82b2 0xe9631b84e0870b 0x1a5c076867b04e9) (w 0x126213ac30b0206 0x40c0768275051a 0x183427041038d2e 0x127c03a84c484eb)) (q (w 0x123401a829c851b 0x16140754035898a 0xe3c1cf84e0853b 0x63a1c7c2af068e) (w 0x56c050439f8ac2 0x11fa0adc15d06da 0x12421b6c48301e6 0x3de1b6810501ee))) (q (q (w 0x1382082c2bb09c1 0x6bc27041ad835a 0xaee1d484e0835f 0x13821b6c39b09c1) (w 0xd2c270439b873a 0xe761c383aa8697 0x13821a8c38706a1 0xe5c27043938726)) (q (w 0xe461c884e0872f 0xb020dac3870369 0xe9c27042c1870e 0xae615c84e0874f) (w 0x138215fc387057d 0x6c42704395872a 0xea62af84e08363 0x13821a7c387069d)))) (q (q (q (w 0x16bc27043ab8ada 0xf0628484e08777 0x1382165c2cb09c1 0x72c27043998732) (w 0xf5630f84e08397 0x13821ebc3870c9d 0x1684270429f853e 0x100628784e087c7)) (q (w 0x1382204c5b309c1 0x15c427044238c16 0x9b613684e0885f 0x1382137c26f09c1) (w 0xaf427044318b8a 0x10d62f984e0857b 0x1382167c387059d 0xe1c08e4135826a))) (q (q (w 0x1e00384e0823b 0x138221bc6a909c1 0xc4c270444d8c66 0x11661c385ba8627) (w 0x1382234c4e309c1 0x5cc270446d8c72 0x11d61c385bc82e7 0x138223cc3870bc5)) (q (w 0xdec270412b8256 0xd0e1a184e086f7 0x5fa159c3870565 0x484270417f870e) (w 0x30606084e08243 0x138212bc25709c1 0x1abc2704315862a 0x11ee2d384e0870f)))))) (q (q (q (q (q (w 0xc2417282770029 0x143434843098c8e 0x18041cb821e88ff 0x10c40914483844e) (w 0x62c318834d02c6 0x122e120821e890f 0x6440b3848307f5 0xbc407686910316)) (q (w 0x11e4020808b01d2 0x181c32280b90ac2 0x5ec1e4418b8026 0x8640d7841d0246) (w 0xc8424381870916 0x181c2b084790316 0x2e409e8013025e 0x2e423f80410c8a))) (q (q (w 0xa12097c0410c8a 0x2fc0684187820a 0x37e29980de8317 0x1a9210cc3810ce5) (w 0x9b40f143fb8492 0x42c24441e3886e 0x16c0de83d084db 0xdb21e8c1d503b2)) (q (w 0x36220ec21d06e6 0x7240da447980da 0xada0e4c221019e 0x11fe0b382b78082) (w 0x12e423f835102a9 0x11fe0fa823e86a3 0x12e2026c04d0231 0xb040034483825e)))) (q (q (q (w 0xda2126c24d066a 0xd8c0d0407580ea 0xa4614884348343 0xb0616a83390791) (w 0xd0c32e808d05d9 0x14bc25b433585e2 0x111c1f2839a8673 0xd5c091846103a2)) (q (w 0x1b40f681250266 0x1cc26982550672 0x6c41c383470696 0x1a5c02b816507c6) (w 0x10741e4407383fe 0x7b4099812303a2 0xcd40398007011a 0xf8c10d81b10146))) (q (q (w 0x62402b816503fe 0x7fc02b816507c6 0xf642e083ae80e7 0x7cc295433589ee) (w 0x59433640f381e6 0x101c1c584728673 0xda60fa8185082e 0x3aa1f2c0b90bd5)) (q (w 0x10760458407807a 0xffc1dc44358172 0x11d2223c02f03fe 0x111c0964461862e) (w 0x4e42308560888f 0x111c25c81670a1a 0xee401786b103fe 0x194c09e834e88c3))))) (q (q (q (q (w 0x111c25c44738a1a 0xbc1dc846108e6 0x4540bc44478d62 0x12e208ac57509f6) (w 0x111c0458365025a 0x8640ff41798d62 0x5e41dc42198d62 0x15540e3812282f3)) (q (w 0x19da037c16700de 0x8cc0da8365811a 0x7bc1128223038e 0xd9414781fc888f) (w 0x15cc1db824f03de 0x1ac4223816503fe 0x118619c866e888f 0xe0c046859f0c29))) (q (q (w 0x5940ff86b10566 0xd940b744878d62 0xd9622381ef090e 0x93a223c4ed0485) (w 0x12261c083730776 0x7fc046807302e5 0x12dc079849e80e7 0x22c26282d70917)) (q (w 0x59c25c806d011a 0x123e0ff828f04ae 0x127c25b80710915 0x12e416b84c5051e) (w 0x122e0ff825702ce 0xbcc20581070d4d 0xbc01e8185091a 0x5440108118820f)))) (q (q (q (w 0x3a43668141005a 0xb5c24581070612 0x59c25c816502c2 0xa3c24f82570496) (w 0x7fc24782ed05e2 0x132010c24904b2 0x67402180e9005a 0x11840d8807306f6)) (q (w 0x146c17682770042 0x9241478259091e 0x860ff816502ce 0x54c1e482bb0245) (w 0x5cc1d580070436 0x1360b281ff08c2 0x144424680770599 0x10e02181490536))) (q (q (w 0x10c25b812d06a9 0x105c14e812c8087 0x5840d28395043a 0x41e07d84b680e7) (w 0x9e404b850301d2 0xde41c8864d05ce 0x1cc021827d061e 0x13640b083c90742)) (q (w 0x1c10281ef098a 0x1340b384b905ae 0x7bc230404383fe 0x107c23f823f098a) (w 0x4b4359860307da 0x12a40b384b9096e 0xf4343848c80e7 0x22c07280eb01da))))))))) (q (q (q (q (q (q (q (q (w 0x89c11a821b00e6 0x8160b384b902c2 0x4c138804302bd 0x17342e5822b0036) (w 0x1ac28182f109de 0xe9c1d081670a22 0x5941e482bb0246 0x814045804d02de)) (q (w 0x7fc244800709b2 0xfec32b401b8042 0x6a021c53f0d9a 0xe9c12780430536) (w 0x1c26c82050792 0x6e01081ff0912 0x149411d82fd0a05 0x8b4117851d0552))) (q (q (w 0x144403980ab064e 0xa1c1d081610952 0x48c0a183a7049e 0x4b40b283c90576) (w 0x12dc07d81670972 0x1c26c82050036 0x10e01081ff0912 0x44c176800d0091)) (q (w 0xbc42778085003a 0xc4419e8476803b 0xac00e85030762 0x58422381910ab6) (w 0xf8c0b7401d81f6 0x4b4021801d03de 0x93c091801b096e 0xf241d083a70576)))) (q (q (q (w 0x12e40b28007040a 0x7fc24484d902ce 0xc8c23540078042 0x6841b6401b864a) (w 0x49401b834b08da 0x13dc0eb81d9034a 0x4ac348401d87b2 0x93c18a86188043)) (q (w 0x92412e83c08087 0x841a583bb0086 0xd6c1cb82ee8043 0xf2a021c5b904ba) (w 0x9f423e404d8072 0x1ce119822280d7 0x168c01780a300dd 0x14c406c40ab8bb6))) (q (q (w 0x3ec0b5411383ae 0x48c333865082bf 0x59e19083b482cb 0xd7a0b5c375032d) (w 0x97409f85b9023a 0x6c434f41978042 0x5920d0c6b1006e 0x158408280070626)) (q (w 0x68404683ab0266 0x15ac11c832c840b 0xff40f585210896 0xf2415482a7044e) (w 0x130c1b881ad0b2a 0xb2c16a8135093e 0xa0412784ff0586 0x1034128801304fa))))) (q (q (q (q (w 0x159417782f1065e 0x1ae426383bf085e 0x6840468205099a 0x9f43598454826b) (w 0x94425b85f90146 0xffc1978605081a 0x8162c2856505de 0xb4029c43500a5)) (q (w 0x42423e826905e6 0x9dc24f816b033a 0xa3c167856b05e2 0xa04127851b0b7e) (w 0x5e40ff808d04fa 0xee40d581a10066 0x8741bf416b826a 0xad41a7816b063a))) (q (q (w 0x2341dc8179040a 0x5ae09a81ff0342 0xb402c80530ab9 0x9dc2b58457033a) (w 0x146c2df828f0d36 0xcdc19783330536 0x14e01984b90642 0x7ac029819702d5)) (q (w 0xee40bc81ff011a 0x121c0394053826a 0x4cc0ee81230672 0xee40d081ab00a6) (w 0x86408a4053826a 0xc40c2848d02c2 0xffc25b86b307c2 0x4c00582b505da)))) (q (q (q (w 0x12e40bc80050ac2 0x4940ff82150066 0x14c0f381ef03da 0x1604681350772) (w 0x8f420780390001 0x16c0de81930352 0x105428c81d907a2 0x5bc23f84f9083e)) (q (w 0x3a40a184b901da 0x8cc05e8123025e 0x87c11382350462 0x13140828007044a) (w 0x1584092820b000a 0x4c17682f10016 0x58410c4001801e 0xf6c24f81850aea))) (q (q (w 0x36c1b283f10202 0xc5c23984b901e2 0x5e400284c50146 0xda2018c4b703fe) (w 0x17bc23a84b902c2 0xffc10a84a90062 0xbc400081ff02f2 0x1584009800b05da)) (q (w 0x49400284c5001e 0x9d41bb83a88003 0xe92018c225000e 0x1c4079403984ba) (w 0x16e1ef80bc80a7 0x2f624f85110a41 0x12342ae80170909 0x2f404781490536)))))) (q (q (q (q (q (w 0x87c25c84a9044e 0x1402d812f0166 0x3c406d405b8062 0x9441ab846307ea) (w 0x3f40d940b389ba 0x2cc1778085093e 0x12a425c82d7025a 0x2dc1a384b70a1a)) (q (w 0x41413a858908f6 0x401c8005098a 0x16a000c0310146 0xd02000c001000e) (w 0x15740a484ef0a22 0xa6c00284c503be 0x79419f841908a6 0x12e416b8691000e))) (q (q (w 0x40d28005025e 0x20a018c1ff0d22 0x4b420c83dd01f6 0x69400284b9067e) (w 0xe7a02dc4b70002 0x20e30083970c9a 0x7fc003800100b6 0x75202dc0310d22)) (q (w 0x180c1f783d902de 0x16c11a84a90d66 0xc425b82d7025a 0x69400284c509b2) (w 0x1c00080830972 0xe2000c69103fe 0x4003c021001e 0x10aa000c69103fe)))) (q (q (q (w 0x49c03a40318386 0xd040de801a8073 0x98427b844f0762 0x141c20883ef07da) (w 0x3ec03d85a30b32 0x1ae200dc4c502de 0x8c06c40018002 0xfd41f58055080a)) (q (w 0xd040fa8457084e 0x21419084c5093e 0x9bc18d806d011a 0x3ec14f82f1020a) (w 0x244061834080ab 0xfbc1f683e7089e 0x7cc03883c501de 0x6c40ba405b81f6))) (q (q (w 0x66c0e5812280eb 0x13c1a684b90332 0xd9c1498281025a 0xccc0f1840d091a) (w 0xbbc128825d01f2 0x127c147808509fe 0x28c05b84a900b6 0x11ec06b80fb00aa)) (q (w 0x1d4262829f05e2 0x12da02ac1050ac2 0x15623d805507ca 0x130c07d853f096d) (w 0x154000405b8536 0x1d617b80f480ab 0x52a041c1050635 0x198c1a040b38032))))) (q (q (q (q (w 0x1094220845305be 0xd2c21140bd883e 0x3be07d84ac8187 0x3c612a82f709d5) (w 0x3ce24f830d05f5 0x3d60428019039d 0xe6a07cc069049d 0x9b207ec1d1038a)) (q (w 0x22c24082830a7e 0xa640244101807a 0x404074404980a2 0x9fa028c08b01da) (w 0x14404586bf007a 0x174c05984fe807b 0xf407684370d2e 0x1a5a028c47b053e))) (q (q (w 0xa7c0288331060a 0xcc2028c03d0d66 0xf434b86b3051e 0x2dc1dc80508167) (w 0xac2080c03d0d66 0x40406883b9007a 0x14407684ff0056 0x1a5c2e986b30166)) (q (w 0x9642a14051807a 0xac014824f0246 0xa432b804a8053 0x3d404d809f00d2) (w 0x174c042801900a2 0xf407686970d66 0xf42e940018002 0xa400c86968053)))) (q (q (q (w 0x55c34a4029807a 0x80a015c18d031e 0xf241ce839503da 0xac0ab819d02ee) (w 0x93400982970092 0xb9c32b82ed049e 0x27c04d8069051e 0xa400080ed01ea)) (q (w 0x1a5c04285d30d66 0xee40f1404b807a 0x33406a8235017e 0x139435980ed012a) (w 0x12c00084ff0532 0x1322028c03d0d2e 0x174c2fd816906fa 0x11c0a8801480d3))) (q (q (w 0x8dc14a812300d2 0x174c14b80c7046a 0x1acc076809900ce 0xde434840478d2e) (w 0xf241ce8391020a 0x14404c8067008e 0x1acc01480ed05ca 0x142c13984e5010a)) (q (w 0x418184ff052e 0x11e01e86970096 0xa64359805b0315 0x13fc28584e50632) (w 0x12c181804701da 0x146000803d0d2e 0x31c06983b90735 0x1a5c076859f0132))))))) (q (q (q (q (q (q (w 0x55c091405b8d66 0x8d411b805b039a 0xbbc02480510786 0xa407680470c9a) (w 0x174c27280850d66 0x1a5c02584ff0532 0x93a000c001007a 0x1b401040298aca)) (q (w 0x11e20d81d6807b 0x18c135828b08d5 0xd041e683b300ca 0x11c40488093068a) (w 0x106420a83e908a6 0xdc35881a503ae 0x12e2024c30103ee 0x155425c404b82c6))) (q (q (w 0x76c0d2838e80a3 0x113a02dc1270b2e 0x18e2bb826504c6 0x1142032c1550971) (w 0x11c2244067803a 0x1a603784b8808f 0x1be05584e703d1 0x6da042c07b0989)) (q (w 0x6042ed40918882 0x2561a5813a8127 0x11b42da80f902b5 0xed204cc3150696) (w 0x168a04dc14f058e 0x10841f7847f0422 0x11a2055c1f5003a 0x26c29240b38776)))) (q (q (q (w 0xaa415384f7089e 0x36c2c683ef07da 0xf3c1fb846509a2 0xbd401d835303f2) (w 0x164418a80b309a6 0x26e0c981950696 0x164405185b707a9 0x8a421540bf8696)) (q (w 0x13dc20f83b3047e 0x16341f783ed0552 0x64c04d80bf01b6 0x2cc26982f50162) (w 0xd2c1a98591062a 0x25425c803b0d72 0x57a04ac4cd0772 0x13140b780c3055e))) (q (q (w 0xd2c1cc84d305ea 0x2561dc80950d72 0x108204dc2b90185 0x1aca058c47f003a) (w 0x164404c40b3866e 0x1a4a05fc34b027e 0x13d400781370812 0xd2c2c883150132)) (q (w 0x3b435c8019017e 0x35c2e986b30d2e 0x1ac4007c3b9012a 0x25600781a08033) (w 0x26607783bd0969 0x134a055c07b0155 0x84405840bf84de 0x840d2806d0226))))) (q (q (q (q (w 0x8626281f5006e 0x8426980ab0975 0x3c04a8019099a 0x6600780d70132) (w 0x9ba010c44f0769 0x7ec0944095811a 0x117c11f84bd06ae 0x11141a484270872)) (q (w 0x51422d84030892 0x137418685f507a6 0xabc13e80ad015e 0x12a419b86b5063a) (w 0x28c04a812109a6 0x8441de81d30152 0x133404383b90032 0x1b403d80be812b))) (q (q (w 0x26630784a30aa6 0x109c055c47f0989 0x134c17a81b70892 0xcdc35a8083055e) (w 0x84c10880950132 0x28c04384cd0152 0x20e1dc801901ae 0x21e32f81390055)) (q (w 0x4e404381ad03d9 0x2560d682d2810f 0x2660e0820d0225 0xa041b882c10051) (w 0xcbc20682270176 0x10bc2b2847f069a 0xa608284c50732 0xfc1b0806d010d)))) (q (q (q (w 0x110c2f082f309ba 0x2a61f6844f07de 0xc6415786ab05b9 0x59c186862b04fa) (w 0xfbc221800509a6 0xfb422783f10872 0x11e404340ad81b6 0xbc01d84b90152)) (q (w 0x6400284d3015a 0x21e35c83b90106 0x4841da86bd0289 0x1b404c84cc8153) (w 0x107c0fa80298052 0x131406b80db07da 0x35c20f80288133 0x17da014c4c503ea))) (q (q (w 0x1594177840d0026 0xa41f680d900da 0x264017803b0972 0x1372009c1050732) (w 0x3641f7844306c2 0x6400984d3010a 0xee435c80870106 0x7d420884d28027)) (q (w 0xdc25d8399034a 0x109c2164029869a 0x21c0098028810b 0xee400c80830d72) (w 0x6601f84b88027 0x158a009c0fb0025 0xad43094029827e 0xfe27f82e905da)))))) (q (q (q (q (q (w 0x17a041c3070629 0x49c0ed81d90372 0xe424f40238046 0x17e0be81408073) (w 0x12e2043c1390971 0x10425c4099827a 0x2b60c784b88083 0x12e2057c19b0971)) (q (w 0x4c425c40b18bd2 0x2fe31784b88177 0x12e2061c6310971 0x186c25c40c78c02) (w 0x34622684b8819b 0x12e2069c5fd0971 0xcc25c40d58bde 0x35e15584b88067))) (q (q (w 0x12e206cc2450971 0x30425c40ef8bf6 0x3d618f84b88183 0x12e207cc3850971) (w 0xac25c40fb856e 0x1be03784b88057 0x12da073c0ed01cd 0x13bc1a241018026)) (q (w 0x3a4086810f05e6 0x113c1218191033e 0xddc20640e9883e 0x22c2b08565015a) (w 0x104266857f0732 0x10b4254410d8d72 0x1124220842701d2 0x94179814901e6)))) (q (q (q (w 0x1ae4090810d09a6 0x7d426684dd0082 0x3a608081d30772 0x3b408480bf0205) (w 0x118a05fc10101d2 0x2d42a684a9010a 0x15941a3860904a2 0xe6414f808b05de)) (q (w 0x1ae426681d30afe 0xe429480f2810b 0x94179814909ba 0x7d4090808509a6) (w 0x40435c84dd099a 0x38a012c0bf0772 0xa6c35c848d016a 0x40408581090206))) (q (q (w 0x192012c02501da 0xb1c1d640398696 0xed421683b10516 0x114c20f8471068a) (w 0xdb2042c419082a 0x14640d2820d0c42 0x16d409286ab010a 0x26c2c8824f04be)) (q (w 0x1c269834b0616 0x13340e980250772 0x1672042c6b903ea 0x48a04dc34b02ba) (w 0x27c0e7854102a6 0x27a05ac1d300fa 0x40c05a835d00fa 0x26c076834b0212))))) (q (q (q (q (w 0x4041800f096e 0x3e1dc8025010a 0x1ad406782d1057d 0x3c34f4025866e) (w 0x127a03ec4c5001f 0x5c40a485150b1e 0x7b40d6802a810b 0x21c0448041019a)) (q (w 0xae1dc807d0202 0x16203ec34b04b5 0x109c042855b00ee 0x3c2628089099a) (w 0xa9402683f280b3 0x9f4144805d058a 0x2a41b083b505ba 0x1ae426986ab061a))) (q (q (w 0x112422b859b000a 0x40426e8059087a 0xac1dc800f098a 0x3c03e84c48057) (w 0x2241dc802b0d3e 0xae080800f098a 0x4c25b80ed0aa1 0x136007802b098a)) (q (w 0x3fc25482830d71 0x13435f848d00fe 0xac2628013096e 0x10a408d400f801e) (w 0xae105800e8027 0x134c0c881790825 0x11d403780a30186 0x81c26284b702de)))) (q (q (q (w 0x81c13486b3001e 0x1bc269404d801e 0x131402a84b702de 0x9a43598059801e) (w 0xcc007804d040e 0x10fc2eb404d801e 0x6fc10a83370d6a 0x17600780b7046a)) (q (w 0x3a037c1af001d 0x81c007407d8462 0x21e05b800e810b 0x3a054c0b9001d) (w 0x87c00740b5843a 0x2e6111800e816f 0x3a05fc221001d 0x89400740cd846a))) (q (q (w 0x38e0d8800e819f 0x3a025c04b001d 0x86c00740e9842e 0x3fe1d5800e81e7) (w 0x3a058c0b1001d 0x31c007410187ae 0x146028800e818f 0x3a081c269001d)) (q (w 0x10c400741098802 0x346068800e8217 0x3a069c0d3001d 0xcc00740d581aa) (w 0x35e06b800e8067 0x3a086c147001d 0x11bc007410f8482 0x4560b9800e8227)))))))) (q (q (q (q (q (q (q (w 0x5b2090c475001d 0xdec00741258056 0x4be1a1800e8253 0x3a098c2b3001d) (w 0xf8c00741358592 0x306060800e8273 0x3a07ac0f5001d 0x3e4007413b870e)) (q (w 0x4f60e3800e81f3 0x3a0a0c313001d 0x18b400741438cf6 0x52e0e4800e828f) (w 0x3a0a9c483001d 0xffc007415586a2 0x1a6034800e82af 0x3a039c073001d))) (q (q (w 0x154007415b82ca 0x8e0158022801f 0x61a015c04d0d61 0x113a02ac275016a) (w 0x2462f082f50122 0x242057c0af01dd 0xa1415780af05e6 0x4d401b8123016a)) (q (w 0xac02a84d30096 0x2b202ac04d069a 0xac082847b0ac2 0x5bc208402b80aa) (w 0x2e4113814c8123 0x12dc048807b0146 0x134c01b81a5098a 0xae02a804d0056)))) (q (q (q (w 0x156015805d0d65 0xac02a81030d65 0x1ac2015c04d0342 0xac0ff404d810a) (w 0x41c015869100b2 0xac1a780c680ab 0x304087810880b3 0x15c02a808500b2)) (q (w 0x34a015c0550056 0x1ac405480d7078e 0x1560ff802b069e 0x197202bc04100d1) (w 0x166054815301b2 0x7f40f0806d008d 0xabc02080d902ae 0x15c0a984d3050a))) (q (q (w 0xdc26281a50152 0xac054805700b2 0x147c35d83c8808f 0x1bc1c981230706) (w 0x104086810f016e 0xac04280c3018e 0xbea02ac04700aa 0x11c3484057824a)) (q (w 0x3d4015404780aa 0x544091402b808e 0x4f402880c5015a 0x14605a8036808f) (w 0x15602580af0245 0x7fa02cc0d5006d 0xbfc0cf40698152 0x19a021c04304ba))))) (q (q (q (q (w 0x12fc03d85e103ea 0x19e26982f30962 0xa1402185d30056 0x3440328055072e) (w 0x214074804d00de 0x484021c0590056 0x1560218072809b 0x11c05d800d05fd)) (q (w 0x16403780550246 0x10e021802b009a 0x24a023c527047d 0x144021404d83ea) (w 0xbfc0d14055810a 0x3407c80c30262 0xac02a8099015a 0x14141d940598d62))) (q (q (w 0x45c05081fd0cba 0xbcc03383370192 0x2dc1c980390792 0x179c0bb817b0cae) (w 0xd7c091820306c6 0x34001820f05fe 0x19406180ad0032 0x16402a80430132)) (q (w 0x179c04f40438056 0x83c17f835f0406 0x24006800301ee 0x30c04c80ad0032) (w 0x154015804301da 0x4417f40098066 0x10403280eb0162 0x24015804b0246)))) (q (q (q (w 0x36004802b01f6 0x340aa80390269 0x3ea006c0090056 0x340aa803900a2) (w 0x612004c0090056 0x11c28084d302f2 0xb5c055816f083e 0x33435984b7098a)) (q (w 0x360b08009044e 0x3600681b5017d 0x3600681b5019d 0x153a008c0cd0049) (w 0x49c0c18501083e 0x12dc004803b0012 0x11413d401989ba 0x7c0e78259002a))) (q (q (w 0x14ac24f806d060a 0x134c1db824f00a6 0x17c1b5816f009a 0x15cc26e8127023e) (w 0x1ac401d80090ab6 0x64004800d03fe 0x1aca00ac4c5096e 0x1f40ff80b30296)) (q (w 0x3600a80ed001a 0xb8a00ac05b05c5 0x49c06f838d061a 0x110c03d800909ba) (w 0x28c26985a307de 0x66004803b001a 0x127c03684ff05d5 0x240b780530d8a)))))) (q (q (q (q (q (w 0x9f418b843b04a2 0x49c0c2816106fe 0xfc41ed843909ba 0x164400c817901b6) (w 0x340ff80a30012 0x1ac426284b7069e 0xbc42ac83ee801b 0x3cc28b80db0792)) (q (w 0xccc2b982190146 0x7fc24f803f0702 0xa8a00cc06d00e2 0x13dc19a83b104ce) (w 0x160c1f7838b034e 0xd4c00c80dd09ae 0x1ac425b816f0012 0xbe41514019801a))) (q (q (w 0xe2c0d383b1075e 0x13dc03d862909ae 0x134c0b785db07de 0x12dc00683530032) (w 0x2425b803b0012 0x474014400d898a 0x134c09f808d0b9e 0x7e02e81028033)) (q (w 0x46c03686590825 0x53c1c483a30a5a 0x29423283ef09ee 0x10cc123842908ce) (w 0xed42cd832b0652 0xddc039402586a6 0x96c0f5817f0312 0x1a0403680a3093e)))) (q (q (q (w 0x115c1fa866101b6 0x4b4355813f004a 0x12a4004801905b6 0x12dc0ff800d003e) (w 0x16002800c8033 0x12f40a281670a75 0x3621e844908ae 0x960fc822d047d)) (q (w 0xf4c012811b004d 0x198406d8079014e 0x12a4006842707ea 0x4b426986ab09ba) (w 0x6400481ff003e 0x1635884b7000a 0x3b435980870021 0x60ff80050002))) (q (q (w 0x160a386ad017d 0x272006c0e70001 0x13fc22c82d90202 0xedc00280030232) (w 0x3ac072801f0ae6 0x24045841d02f2 0x10742ad86b10002 0x4a001c0010012)) (q (w 0xcac19486c9004a 0x127c1298063017a 0x1dc1504005851a 0x140a4855b05e6) (w 0x1aac13e801f0952 0x5bc00184d302fe 0x4004812102c2 0xe000806903fe))))) (q (q (q (q (w 0x195c337801f0c21 0x5fa002c1ff0016 0x7fc00286ab00d6 0x39420382f3005e) (w 0xc000808901d6 0x32001c00100d2 0x6000800300d2 0x124a001c2550029)) (q (w 0x162c180e100ea 0x24a005c001001d 0x12dc09684c505ae 0x1122006c69703fa) (w 0xe9412882e10376 0x42c0898123026e 0x1974006834b096e 0x2400584d30196))) (q (q (w 0x96a006c6970002 0x46000834b06b2 0x127c26980f109b9 0x1a5c00784b7025a) (w 0x3400880010012 0xfbc00e84c4801b 0x4600080090cc2 0xc24d4013896e)) (q (w 0x110c1ec800903e6 0x1d4260400388ba 0x19841f780030926 0xf400840038012) (w 0x4200ac1fd0002 0x1a5c00a80cb03fa 0x1840d280048023 0x134c004803b0006)))) (q (q (q (w 0x34008800b0196 0x340d084b70d2e 0x2a404481148007 0x400340058002) (w 0xaf405a8290800f 0x185c1ac815701d6 0x15a006c0010696 0x4262849f061a)) (q (w 0x134c001800d0986 0x12425440118016 0x127c1468691003e 0x2c26984c3098a) (w 0xcec0eb40118022 0x440028002802b 0xdcc32083c8800b 0x56c08781d101fa))) (q (q (w 0x3fc0f381330412 0x504005813b0112 0x400880e30006 0xe00881a1000a) (w 0x13742ed84f10a99 0x1625b812d061a 0x144c1a481f107f1 0xb5c002807b0126)) (q (w 0x2400084b7025a 0x46000829e800b 0xfb420a80230b45 0x6603d80010012) (w 0xab404f804f022d 0x11b42da835d02b2 0x48c1ac8617026e 0x44c2c8810b005a))))))) (q (q (q (q (w 0xd2c003809b0106 0x8e00f80030002 0x4427f83330b49 0x460018001020a) (w 0x44262800509a5 0x4e2002c36f0046 0x40a080118312 0x4a002c0050006)) (q (w 0x134c262816f00f6 0x82009c4b7000e 0x6c04983110032 0x5bc26e82d709a6) (w 0x3c26286ab09b2 0x4c0048001096e 0x40084005800a 0x400281410006))) (q (q (w 0x7d42c14005820e 0x2401b81a50076 0x1400584d300f6 0x984018400f898a) (w 0x11c42f0868f0762 0x5420a819308a2 0x75c2bd8553003a 0xbd41a980010012)) (q (w 0x3e00784b68023 0x41c00780050341 0x14003800c800b 0x4040812a800f) (w 0x5c121400d8006 0x394088855b091a 0x5bc254801100da 0x23c004801f098a)))) (q (q (w 0x1c01b81a50006 0x1400684d30152 0x1202003c0070d22 0x1c07681430292) (w 0xa003c0050006 0x134a006c0050292 0x156c179800b006a 0x1e0038009001a)) (q (w 0x16c409d81410699 0x4bc09f85e5012e 0x2a410081230252 0x3fc08a81e7012a) (w 0x1400380e300fe 0x30002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568065 : (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) p2568065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h39 h55 h56 h59 h61 h67 h73 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1428,Z3500,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z545,Z1886,Z3896,Z545⟩,⟨(R u48 Z792 48),(R u60 (R u48 Z2242 48) 60),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u126 Z2787 126),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z186,(R (R Z1496 u95 95) u125 125),Z3616,Z186⟩,⟨Z617,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3940,Z617⟩,⟨(R u82 Z910 82),Z2329,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2965,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z343 67),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3716,(R u67 Z343 67)⟩,⟨Z671,(R (R Z2115 u73 73) u97 97),Z4044,Z671⟩,⟨(R Z965 u81 81),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u18 Z1305 18),(R u128 (R u126 Z3215 126) 128),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1800 34),Z3791,(R u1 Z424 1)⟩,⟨Z755,(R (R Z2195 u47 47) u59 59),(R (R Z4162 u56 56) u120 120),Z755⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z1023,Z1023⟩,⟨Z1375,Z3341,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1446 u96 96) u124 124),Z3540,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u67 Z555 67),(R u34 Z1910 34),Z3908,(R u67 Z555 67)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2275 u112 112) u124 124),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u61 Z2918 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z287,(R u32 Z1501 32),Z3620,Z287⟩,⟨Z621,(R u48 (R u39 Z2016 39) 48),(R (R Z3957 u56 56) u120 120),Z621⟩,⟨(R (R Z938 u3 3) u17 17),(R u48 Z2342 48),(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨(R Z1260 u17 17),(R u126 Z2998 126),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z400,(R u98 Z1735 98),Z3724,Z400⟩,⟨Z704,(R u34 Z2137 34),Z4055,Z704⟩,⟨(R u18 Z973 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u82 Z1322 82),(R u126 (R Z3228 u125 125) 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z498,(R u34 Z1814 34),Z3830,Z498⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1391 u123 123),Z3437,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u61 Z1457 61),Z3560,(R u67 (R u65 Z129 65) 67)⟩,⟨Z588,(R u98 Z1937 98),Z3919,Z588⟩,⟨Z808,(R u61 Z2286 61),Z808,Z808⟩,⟨Z1182,Z2946,Z1182,Z1182⟩⟩,⟨⟨Z308,(R u126 Z1533 126),Z3639,Z308⟩,⟨Z634,Z2068,Z3971,Z634⟩,⟨Z950,Z2362,Z950,Z950⟩,⟨Z1274,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1274,Z1274⟩⟩,⟨⟨Z404,Z1746,Z3760,Z404⟩,⟨Z721,(R u98 Z2152 98),Z4119,Z721⟩,⟨(R u82 Z997 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z3324,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z518,(R u98 Z1828 98),Z3858,Z518⟩,⟨(R u48 Z781 48),Z2223,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1103 82),Z2732,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1395 32),Z3464,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1479,Z3578,(R u67 Z172 67)⟩,⟨Z612,(R u98 Z1944 98),Z3930,Z612⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2323 u111 111) u125 125),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1211,(R (R Z2959 u123 123) u125 125),Z1211,Z1211⟩⟩,⟨⟨(R u39 Z316 39),(R Z1547 u96 96),Z3684,(R u39 Z316 39)⟩,⟨Z660,Z2096,(R (R Z4030 u56 56) u120 120),Z660⟩,⟨(R u67 Z960 67),(R u126 Z2374 126),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u18 Z1290 18),(R u63 (R u61 Z3137 61) 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u67 Z1781 67),Z3765,(R u1 Z417 1)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2161 98),(R (R Z4129 u56 56) u120 120),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2636,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3333,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z525,(R u98 Z1841 98),Z3866,Z525⟩,⟨(R u48 Z786 48),(R u60 Z2231 60),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1114 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z3489,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1442 u96 96) u124 124),Z3505,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u67 Z546 67),(R (R (R Z1900 u69 69) u97 97) u103 103),Z3897,(R u67 Z546 67)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2253,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u126 Z2788 126),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1497 u95 95) u125 125),Z3617,(R u1 Z205 1)⟩,⟨Z618,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3944,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2330 48),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u60 Z2969 60),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z378,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3719,Z378⟩,⟨Z690,Z2117,Z4045,Z690⟩,⟨Z970,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z970,Z970⟩,⟨(R u18 Z1306 18),(R u128 (R u126 Z3216 126) 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z471,(R u34 Z1803 34),Z3792,Z471⟩,⟨(R Z771 u95 95),(R (R Z2196 u47 47) u59 59),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1051,Z2647,Z1051,Z1051⟩,⟨Z1381,Z3359,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1447,Z3542,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u67 Z556 67),(R u34 Z1916 34),Z3913,(R u67 Z556 67)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2276,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u61 Z2919 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R u32 Z1503 32),Z3632,Z288⟩,⟨Z622,(R u48 (R u39 Z2020 39) 48),Z3964,Z622⟩,⟨(R (R Z940 u3 3) u17 17),(R u48 Z2344 48),(R (R Z940 u3 3) u17 17),(R (R Z940 u3 3) u17 17)⟩,⟨Z1262,(R (R Z3015 u114 114) u124 124),Z1262,Z1262⟩⟩,⟨⟨Z401,(R u98 Z1736 98),Z3745,Z401⟩,⟨Z706,(R u98 Z2145 98),Z4060,Z706⟩,⟨(R u18 Z982 18),Z2525,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u82 Z1323 82),Z3317,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 Z1815 34),Z3848,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2220 u123 123),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3439,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u61 Z1466 61),Z3561,(R u67 (R u65 Z130 65) 67)⟩,⟨Z590,(R u98 Z1938 98),Z3923,Z590⟩,⟨Z814,(R u61 Z2295 61),Z814,Z814⟩,⟨(R u32 Z1184 32),Z2947,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u39 Z309 39),(R u126 Z1535 126),Z3641,(R u39 Z309 39)⟩,⟨Z647,(R Z2089 u33 33),Z3975,Z647⟩,⟨(R u67 Z951 67),(R u126 Z2363 126),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z405,(R u39 Z1751 39),Z3762,Z405⟩,⟨Z722,(R u98 Z2154 98),(R (R Z4120 u56 56) u120 120),Z722⟩,⟨(R u82 Z998 82),Z2594,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1341,Z3325,Z1341,Z1341⟩⟩,⟨⟨Z519,(R u98 Z1836 98),Z3860,Z519⟩,⟨(R u32 Z783 32),(R u48 Z2228 48),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u82 Z1107 82),Z2733,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),Z3465,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1481,Z3579,(R u67 Z175 67)⟩,⟨Z613,(R u98 Z1948 98),Z3934,Z613⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2325 u111 111) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,(R (R Z2960 u123 123) u125 125),Z1214,Z1214⟩⟩,⟨⟨(R u39 Z320 39),(R u32 Z1617 32),Z3686,(R u39 Z320 39)⟩,⟨(R (R Z665 u69 69) u73 73),Z2102,Z4034,(R (R Z665 u69 69) u73 73)⟩,⟨Z961,(R u126 Z2375 126),Z961,Z961⟩,⟨(R u18 Z1293 18),(R u63 (R u61 Z3138 61) 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u67 Z1782 67),Z3774,(R u1 Z420 1)⟩,⟨(R (R Z748 u31 31) u47 47),Z2170,Z4153,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3335,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z531,Z1850,Z3868,Z531⟩,⟨(R u48 (R u32 Z787 32) 48),(R u60 Z2233 60),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3493,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1443 u96 96) u124 124),Z3536,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u67 Z547 67),(R (R (R Z1901 u69 69) u97 97) u103 103),Z3901,(R u67 Z547 67)⟩,⟨(R u32 Z794 32),Z2258,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2802 u114 114) u120 120),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),Z3618,(R u1 Z207 1)⟩,⟨Z619,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3951,Z619⟩,⟨Z917,(R u48 Z2331 48),Z917,Z917⟩,⟨Z1235,(R (R Z2990 u50 50) u62 62),Z1235,Z1235⟩⟩,⟨⟨Z388,(R u34 Z1723 34),Z3721,Z388⟩,⟨Z701,(R u34 Z2122 34),(R (R Z4046 u56 56) u120 120),Z701⟩,⟨(R u18 Z971 18),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),(R u128 (R u126 Z3217 126) 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z472,(R u34 Z1811 34),Z3794,Z472⟩,⟨(R (R Z773 u95 95) u111 111),Z2198,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1058,(R u60 Z2655 60),Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),Z3395,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u61 Z1454 61),Z3543,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u67 Z558 67),(R u98 Z1932 98),(R (R Z3914 u56 56) u120 120),(R u67 Z558 67)⟩,⟨Z804,(R u61 Z2282 61),Z804,Z804⟩,⟨(R (R Z1180 u95 95) u119 119),(R u61 Z2931 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1512 32),Z3633,(R (R Z298 u66 66) u69 69)⟩,⟨Z630,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3965,Z630⟩,⟨Z948,(R Z2354 u62 62),Z948,Z948⟩,⟨Z1265,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1265,Z1265⟩⟩,⟨⟨Z402,(R u98 Z1739 98),Z3756,Z402⟩,⟨Z719,(R u98 Z2148 98),(R (R Z4061 u56 56) u120 120),Z719⟩,⟨(R u18 Z983 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),Z3318,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z512,(R u98 Z1826 98),Z3849,Z512⟩,⟨Z777,(R (R Z2221 u111 111) u123 123),Z777,Z777⟩,⟨(R u18 Z1081 18),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3460,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u61 Z1467 61),Z3572,(R u67 Z139 67)⟩,⟨Z607,(R u98 Z1942 98),Z3924,Z607⟩,⟨(R (R Z826 u96 96) u112 112),Z2309,(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R u32 Z1187 32),Z2948,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u39 Z310 39),(R u126 Z1536 126),Z3670,(R u39 Z310 39)⟩,⟨Z648,Z2091,Z3976,Z648⟩,⟨Z952,Z2364,Z952,Z952⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 (R u61 Z3135 61) 63),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z411 1),(R u39 Z1763 39),Z3763,(R u1 Z411 1)⟩,⟨Z723,(R u98 Z2157 98),Z4127,Z723⟩,⟨(R u82 Z1000 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3327,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z522,(R u98 Z1839 98),Z3861,Z522⟩,⟨(R u48 Z784 48),(R u60 (R u48 Z2229 48) 60),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1108 82),Z2736,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3467,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨Z184,Z1490,Z3613,Z184⟩,⟨Z615,(R u98 Z1949 98),Z3935,Z615⟩,⟨(R u82 Z906 82),(R (R Z2326 u111 111) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2961 u123 123) u125 125),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z331 67),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3688,(R u67 Z331 67)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z2112 u73 73) u97 97),Z4039,(R (R Z666 u69 69) u73 73)⟩,⟨(R u67 Z962 67),(R Z2377 u112 112),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u18 Z1297 18),(R u63 (R u61 Z3139 61) 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u67 Z1792 67),Z3787,(R u1 Z421 1)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2191 u47 47) u59 59),(R (R Z4154 u56 56) u120 120),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1369,Z3337,Z1369,Z1369⟩⟩,⟨⟨(R u67 Z543 67),Z1852,Z3881,(R u67 Z543 67)⟩,⟨(R u48 Z790 48),(R u60 (R u48 Z2235 48) 60),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1129,(R (R Z2750 u119 119) u125 125),Z1129,Z1129⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3495,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1445 u96 96) u124 124),Z3539,(R u67 (R u65 Z118 65) 67)⟩,⟨Z548,Z1905,Z3902,Z548⟩,⟨(R u48 Z795 48),(R (R Z2270 u112 112) u124 124),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1156,Z2912,Z1156,Z1156⟩⟩,⟨⟨(R u1 Z211 1),Z1500,Z3619,(R u1 Z211 1)⟩,⟨Z620,(R u48 (R u39 Z2013 39) 48),Z3956,Z620⟩,⟨Z935,(R u48 Z2333 48),Z935,Z935⟩,⟨Z1239,(R u126 Z2997 126),Z1239,Z1239⟩⟩,⟨⟨Z389,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3722,Z389⟩,⟨Z703,(R u34 Z2134 34),Z4054,Z703⟩,⟨(R u18 Z972 18),Z2488,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),(R u128 (R u126 Z3218 126) 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z497,(R u34 Z1813 34),Z3823,Z497⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2670 u50 50) u56 56),Z1064,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),Z3434,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u61 Z1456 61),Z3559,(R u67 (R u65 Z128 65) 67)⟩,⟨Z565,(R u98 Z1936 98),Z3918,Z565⟩,⟨Z805,(R u61 Z2284 61),Z805,Z805⟩,⟨(R (R Z1181 u95 95) u119 119),Z2932,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u32 Z1514 32),Z3635,Z300⟩,⟨Z632,Z2064,Z3970,Z632⟩,⟨(R u67 Z949 67),(R u126 Z2361 126),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1268,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1268,Z1268⟩⟩,⟨⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3758,Z403⟩,⟨Z720,(R u98 Z2151 98),Z4118,Z720⟩,⟨(R u18 Z985 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u82 Z1328 82),Z3323,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z513,(R u98 Z1827 98),Z3854,Z513⟩,⟨Z778,(R (R Z2222 u111 111) u123 123),Z778,Z778⟩,⟨(R u18 Z1087 18),Z2700,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1394,Z3463,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1478,Z3575,(R (R Z165 u2 2) u3 3)⟩,⟨Z610,(R u98 Z1943 98),Z3929,Z610⟩,⟨(R (R Z827 u96 96) u112 112),Z2320,(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R u32 Z1190 32),Z2958,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u39 Z315 39),(R u126 Z1546 126),Z3680,(R u39 Z315 39)⟩,⟨Z654,Z2093,(R (R Z3977 u56 56) u120 120),Z654⟩,⟨(R u67 Z953 67),(R u126 Z2365 126),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 (R u61 Z3136 61) 63),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z414 1),Z1780,Z3764,(R u1 Z414 1)⟩,⟨Z724,(R u98 Z2160 98),Z4128,Z724⟩,⟨(R u82 Z1007 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3328,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z524,(R u98 Z1840 98),Z3864,Z524⟩,⟨(R u32 Z785 32),(R u48 Z2230 48),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u82 Z1113 82),Z2745,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u60 Z1404 60),Z3488,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1495 u95 95) u125 125),Z3614,Z185⟩,⟨Z616,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3936 u56 56) u120 120),Z616⟩,⟨(R u82 Z907 82),(R (R Z2328 u111 111) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2964 u123 123) u125 125),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z332 67),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3706,(R u67 Z332 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2114 u73 73) u97 97),Z4040,(R (R Z670 u69 69) u73 73)⟩,⟨(R u67 Z963 67),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u18 Z1299 18),(R u63 (R u61 Z3140 61) 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1799,Z3789,(R u1 Z423 1)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2193 u47 47) u59 59),(R (R Z4158 u56 56) u120 120),(R (R Z750 u31 31) u47 47)⟩,⟨Z1021,(R (R Z2645 u119 119) u123 123),Z1021,Z1021⟩,⟨Z1370,Z3339,Z1370,Z1370⟩⟩,⟨⟨Z544,(R Z1877 u33 33),Z3895,Z544⟩,⟨(R u32 Z791 32),(R u60 (R u48 Z2240 48) 60),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1135,(R (R Z2752 u119 119) u125 125),Z1135,Z1135⟩,⟨Z1423,Z3496,Z1423,Z1423⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568065 ok2568065)
